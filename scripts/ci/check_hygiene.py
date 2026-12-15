#!/usr/bin/env python3
"""Source hygiene checks for lean_dft (see docs/AGENTS.md §3).

Enforced (exit 1):
  * forbidden constructs: `sorry`, `native_decide`, `implemented_by`, `unsafe`,
    `axiom` declarations (bare or preceded by attributes, declaration modifiers,
    or `... in` command prefixes), `admit`;
  * a declaration name (with its namespace) defined in more than one file. Lean only notices such a clash when
    both files end up imported together, which a changed import can trigger long after the duplicate was written.
Reported by default and enforced by CI with --strict:
  * `set_option maxHeartbeats` without a comment giving the reason (same line, or a comment line directly above;
    recommended form `-- heartbeats: <reason>`);
  * files without a module docstring (`/-!`);
  * more than 40 Lean files directly in a library folder or more than 1000 lines in a Lean file.
"""
import os
from pathlib import Path
import re
import sys

ROOT = os.environ.get('HYGIENE_ROOT') or Path(__file__).resolve().parents[2]
LIBS = ['ForMathlib', 'QM', 'DFT']
MAX_FILES_PER_FOLDER = 40
MAX_LINES_PER_FILE = 1000
DECL_MODIFIERS = (
    'private', 'public', 'protected', 'meta',
    'noncomputable', 'unsafe', 'partial', 'nonrec',
)
FORBID = [
    (re.compile(r'\bsorry\b'), 'sorry'),
    (re.compile(r'\bnative_decide\b'), 'native_decide'),
    (re.compile(r'\bimplemented_by\b'), 'implemented_by'),
    (re.compile(r'^\s*(private\s+|protected\s+)?unsafe\b'), 'unsafe'),
    (re.compile(r'\badmit\b'), 'admit'),
]
DECL = re.compile(
    r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*'
    r'(theorem|lemma|def|abbrev|structure|instance\s+\w+|class)\s+([^\s:({\[]+)'
)
_MOD_OR_AXIOM_RE = re.compile(r'(' + '|'.join(DECL_MODIFIERS) + r'|axiom)')
_IN_KW_RE = re.compile(r'in(?=\s)')


def _is_ident_char(ch):
    return ch.isalnum() or ch in "_'?!′"


def scan_lean_line(line, block_depth=0, in_string=False):
    """Strip Lean line/nested-block comments and mask string, char, and guillemet contents."""
    out = []
    i = 0
    n = len(line)
    while i < n:
        if block_depth > 0:
            if line.startswith('/-', i):
                block_depth += 1
                i += 2
            elif line.startswith('-/', i):
                block_depth -= 1
                i += 2
                if block_depth == 0:
                    out.append(' ')
            else:
                i += 1
        elif in_string:
            if line[i] == '\\':
                i += 2
            elif line[i] == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                i += 1
        elif line.startswith('--', i):
            break
        elif line.startswith('/-', i):
            block_depth = 1
            i += 2
        elif line[i] == '"':
            in_string = True
            out.append('"')
            i += 1
        elif line[i] == '«':
            end = line.find('»', i + 1)
            out.append('«»')
            if end < 0:
                break
            i = end + 1
        elif line[i] == "'" and (i == 0 or not _is_ident_char(line[i - 1])):
            if i + 3 < n and line[i + 1] == '\\' and line[i + 3] == "'":
                out.append("''")
                i += 4
            elif i + 2 < n and line[i + 1] not in ("'", '\\', '\n') and line[i + 2] == "'":
                out.append("''")
                i += 3
            else:
                out.append("'")
                i += 1
        else:
            out.append(line[i])
            i += 1
    return ''.join(out), block_depth, in_string


def strip_comments(line, in_block):
    """Strip line and nested block comments from `line`, returning `(code, block_depth)`."""
    code, depth, _ = scan_lean_line(line, int(in_block), False)
    return code, depth


def _consume_attr(code, i, depth):
    n = len(code)
    while i < n and depth > 0:
        if code[i] == '[':
            depth += 1
        elif code[i] == ']':
            depth -= 1
        i += 1
    return i, depth


def _scan_decl_head(code, i):
    n = len(code)
    while i < n:
        while i < n and code[i].isspace():
            i += 1
        if code.startswith('@[', i):
            i, depth = _consume_attr(code, i + 2, 1)
            if depth > 0:
                return False, depth
            continue
        match = _MOD_OR_AXIOM_RE.match(code, i)
        if match and (match.end() == n or not _is_ident_char(code[match.end()])):
            if match.group(1) == 'axiom':
                return True, 0
            i = match.end()
            continue
        break
    return False, 0


def has_axiom_decl(code, attr_depth=0):
    """Return `(found, next_attr_depth)` for a bare or modified `axiom` declaration on `code`."""
    i = 0
    if attr_depth > 0:
        i, attr_depth = _consume_attr(code, 0, attr_depth)
        if attr_depth > 0:
            return False, attr_depth
    found, attr_depth = _scan_decl_head(code, i)
    if found or attr_depth > 0:
        return found, attr_depth
    for match in _IN_KW_RE.finditer(code, i):
        pos = match.start()
        if pos > 0 and (_is_ident_char(code[pos - 1]) or code[pos - 1] == '.'):
            continue
        found, attr_depth = _scan_decl_head(code, match.end())
        if found:
            return True, 0
        if attr_depth > 0:
            return False, attr_depth
    return False, 0


def check_root(root):
    """Run all hygiene checks under `root` and return a structured report dict."""
    root_str = os.fspath(root)
    errors, hb_missing, no_doc, size_violations = [], [], [], []
    nfiles = 0
    where = {}
    for lib in LIBS:
        for dp, _, fs in os.walk(os.path.join(root_str, lib)):
            lean_files = sorted(f for f in fs if f.endswith('.lean'))
            if len(lean_files) > MAX_FILES_PER_FOLDER:
                folder = os.path.relpath(dp, root_str)
                size_violations.append(
                    f'{folder}: {len(lean_files)} direct Lean files (limit {MAX_FILES_PER_FOLDER})')
            for f in lean_files:
                p = os.path.join(dp, f)
                rel = os.path.relpath(p, root_str)
                nfiles += 1
                with open(p, encoding='utf-8') as source:
                    lines = source.readlines()
                if len(lines) > MAX_LINES_PER_FILE:
                    size_violations.append(f'{rel}: {len(lines)} lines (limit {MAX_LINES_PER_FILE})')
                if not any(line.lstrip().startswith('/-!') for line in lines):
                    no_doc.append(rel)
                block_depth, in_string, attr_depth = 0, False, 0
                ns = []
                for k, raw in enumerate(lines, 1):
                    if raw.startswith('namespace '):
                        ns.append(raw.split()[1])
                    elif raw.startswith('end ') and ns and raw.split()[1:2] == [ns[-1]]:
                        ns.pop()
                    md = DECL.match(raw)
                    if md and not raw.lstrip().startswith('private'):
                        nm = md.group(2)
                        full = nm[7:] if nm.startswith('_root_.') else '.'.join(ns + [nm])
                        where.setdefault(full, []).append(f'{rel}:{k}')
                    code, block_depth, in_string = scan_lean_line(raw, block_depth, in_string)
                    for rx, what in FORBID:
                        if rx.search(code):
                            errors.append(f'{rel}:{k}: forbidden `{what}`')
                    is_axiom, attr_depth = has_axiom_decl(code, attr_depth)
                    if is_axiom:
                        errors.append(f'{rel}:{k}: forbidden `axiom declaration`')
                    if 'maxHeartbeats' in code and 'set_option' in code:
                        # justified = a comment on the same line, or a comment line directly above
                        # (recommended form: `-- heartbeats: <reason>`)
                        prev = (lines[k - 2] if k >= 2 else '').strip()
                        if '--' not in raw and not prev.startswith('--'):
                            hb_missing.append(f'{rel}:{k}')
    for full, locs in sorted(where.items()):
        if len({loc.rsplit(':', 1)[0] for loc in locs}) > 1:
            errors.append(f'duplicate declaration `{full}`: ' + ', '.join(locs))
    return {
        'nfiles': nfiles,
        'errors': errors,
        'hb_missing': hb_missing,
        'no_doc': no_doc,
        'size_violations': size_violations,
    }


def main(argv=None, root=None):
    args = sys.argv[1:] if argv is None else argv
    strict = '--strict' in args
    target = root if root is not None else (os.environ.get('HYGIENE_ROOT') or ROOT)
    report = check_root(target)
    errors = report['errors']
    hb_missing = report['hb_missing']
    no_doc = report['no_doc']
    size_violations = report['size_violations']
    for e in errors:
        print(e)
    for message in sorted(size_violations):
        print(message)
    if strict:
        for h in hb_missing:
            print(f'{h}: maxHeartbeats without a reason comment')
        for d in no_doc:
            print(f'{d}: no module docstring')
    print(f'hygiene: {report["nfiles"]} files; {len(errors)} forbidden construct(s)/duplicate(s); '
          f'{len(hb_missing)} unjustified maxHeartbeats; {len(no_doc)} file(s) without module docstring; '
          f'{len(size_violations)} size violation(s)')
    return 1 if errors or (strict and (hb_missing or no_doc or size_violations)) else 0


if __name__ == '__main__':
    sys.exit(main())
