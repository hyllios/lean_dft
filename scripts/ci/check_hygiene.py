#!/usr/bin/env python3
"""Source hygiene checks for lean_dft (see docs/AGENTS.md §3).

Enforced (exit 1):
  * forbidden constructs: `sorry`, `native_decide`, `implemented_by`, `unsafe`, `axiom` declarations, `admit`;
  * a declaration name (with its namespace) defined in more than one file. Lean only notices such a clash when
    both files end up imported together, which a changed import can trigger long after the duplicate was written.
Reported by default and enforced by CI with --strict:
  * `set_option maxHeartbeats` without a comment giving the reason (same line, or a comment line directly above;
    recommended form `-- heartbeats: <reason>`);
  * files without a module docstring (`/-!`);
  * more than 40 Lean files directly in a library folder or more than 1000 lines in a Lean file.
"""
import os, re, sys
from pathlib import Path

ROOT = os.environ.get('HYGIENE_ROOT') or Path(__file__).resolve().parents[2]
LIBS = ['ForMathlib', 'QM', 'DFT']
MAX_FILES_PER_FOLDER = 40
MAX_LINES_PER_FILE = 1000
strict = '--strict' in sys.argv
FORBID = [(re.compile(r'\bsorry\b'), 'sorry'), (re.compile(r'\bnative_decide\b'), 'native_decide'),
          (re.compile(r'\bimplemented_by\b'), 'implemented_by'), (re.compile(r'^\s*(private\s+|protected\s+)?unsafe\b'), 'unsafe'),
          (re.compile(r'^\s*axiom\s'), 'axiom declaration'), (re.compile(r'\badmit\b'), 'admit')]
def strip_comments(line, in_block):
    out, i = '', 0
    while i < len(line):
        if in_block:
            j = line.find('-/', i)
            if j < 0: return out, True
            in_block, i = False, j + 2
        else:
            if line.startswith('--', i): break
            if line.startswith('/-', i): in_block, i = True, i + 2; continue
            out += line[i]; i += 1
    return out, in_block
errors, hb_missing, no_doc, nfiles = [], [], [], 0
size_violations = []
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*'
                  r'(theorem|lemma|def|abbrev|structure|instance\s+\w+|class)\s+([^\s:({\[]+)')
where = {}
for lib in LIBS:
    for dp, _, fs in os.walk(os.path.join(ROOT, lib)):
        lean_files = sorted(f for f in fs if f.endswith('.lean'))
        if len(lean_files) > MAX_FILES_PER_FOLDER:
            folder = os.path.relpath(dp, ROOT)
            size_violations.append(
                f'{folder}: {len(lean_files)} direct Lean files (limit {MAX_FILES_PER_FOLDER})')
        for f in lean_files:
            p = os.path.join(dp, f); rel = os.path.relpath(p, ROOT); nfiles += 1
            with open(p, encoding='utf-8') as source:
                lines = source.readlines()
            if len(lines) > MAX_LINES_PER_FILE:
                size_violations.append(f'{rel}: {len(lines)} lines (limit {MAX_LINES_PER_FILE})')
            if not any(l.lstrip().startswith('/-!') for l in lines): no_doc.append(rel)
            in_block, ns = False, []
            for k, raw in enumerate(lines, 1):
                if raw.startswith('namespace '): ns.append(raw.split()[1])
                elif raw.startswith('end ') and ns and raw.split()[1:2] == [ns[-1]]: ns.pop()
                md = DECL.match(raw)
                if md and not raw.lstrip().startswith('private'):
                    nm = md.group(2)
                    full = nm[7:] if nm.startswith('_root_.') else '.'.join(ns + [nm])
                    where.setdefault(full, []).append(f'{rel}:{k}')
                code, in_block = strip_comments(raw, in_block)
                for rx, what in FORBID:
                    if rx.search(code): errors.append(f'{rel}:{k}: forbidden `{what}`')
                if 'maxHeartbeats' in code and 'set_option' in code:
                    # justified = a comment on the same line, or a comment line directly above
                    # (recommended form: `-- heartbeats: <reason>`)
                    prev = (lines[k - 2] if k >= 2 else '').strip()
                    if '--' not in raw and not prev.startswith('--'):
                        hb_missing.append(f'{rel}:{k}')
for full, locs in sorted(where.items()):
    if len({l.rsplit(':', 1)[0] for l in locs}) > 1:
        errors.append(f'duplicate declaration `{full}`: ' + ', '.join(locs))
for e in errors: print(e)
for message in sorted(size_violations): print(message)
if strict:
    for h in hb_missing: print(f'{h}: maxHeartbeats without a reason comment')
    for d in no_doc: print(f'{d}: no module docstring')
print(f'hygiene: {nfiles} files; {len(errors)} forbidden construct(s)/duplicate(s); '
      f'{len(hb_missing)} unjustified maxHeartbeats; {len(no_doc)} file(s) without module docstring; '
      f'{len(size_violations)} size violation(s)')
sys.exit(1 if errors or (strict and (hb_missing or no_doc or size_violations)) else 0)
