#!/usr/bin/env python3
"""Layering check for lean_dft.

Rules (see docs/ARCHITECTURE.md and docs/AGENTS.md):
  1. Library order ForMathlib <- QM <- DFT: a module may not import a library that comes after its own.
  2. External dependencies:
     - `ForMathlib` may import only `ForMathlib` and `Mathlib` (never `Physlib`, `QuantumInfo`,
       `PhyslibAlpha`—even modules in `PHYSLIB_ALPHA_ALLOWED`—or other external roots).
     - `QM` and `DFT` may import `Mathlib`, `Physlib`, and `QuantumInfo` (shipped in the pinned
       `Physlib` package), plus the explicitly approved `PHYSLIB_ALPHA_ALLOWED` modules.
       Other `PhyslibAlpha` modules and unlisted external roots are rejected.
  3. Folder DAG: let the folder of a module be its parent directory. The folder-level import graph must
     have no cycles (a folder may import itself and other folders, but never in a loop).
Exit code 1 on violations unless --report-only.
"""
import collections
import os
from pathlib import Path
import sys

LIBS = ['ForMathlib', 'QM', 'DFT']
# Unreviewed PhyslibAlpha modules that may be imported in QM/DFT, each by Miguel's explicit approval.
PHYSLIB_ALPHA_ALLOWED = {
    # Mixed-state compactness for molecular ensembles (approved 2026-12-09).
    'PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.Pairing',
    'PhyslibAlpha.ProbabilisticTheory.HilbertSpace.TraceClass.RankOne',
    # Sphere Fourier transform for the shell-overlap theorem (approved 2026-12-06).
    'PhyslibAlpha.Mathematics.Geometry.Sphere.Fourier',
    # The essential spectrum via singular sequences, for the HVZ theorem (approved 2026-12-01).
    'PhyslibAlpha.ProbabilisticTheory.HilbertSpace.Unbounded.EssentialSpectrum.Defs',
}
ALLOWED_IMPORT_ROOTS = {
    'ForMathlib': frozenset({'ForMathlib', 'Mathlib'}),
    'QM': frozenset({'ForMathlib', 'QM', 'Mathlib', 'Physlib', 'QuantumInfo'}),
    'DFT': frozenset({'ForMathlib', 'QM', 'DFT', 'Mathlib', 'Physlib', 'QuantumInfo'}),
}
ROOT = Path(__file__).resolve().parents[2]


def _normalize_module_token(segments):
    formatted = []
    for seg in segments:
        if not seg or '.' in seg or any(ch.isspace() for ch in seg):
            formatted.append(f'«{seg}»')
        else:
            formatted.append(seg)
    return '.'.join(formatted)


def _iter_header_tokens(text):
    """Yield `(raw, normalized)` tokens while skipping whitespace, `--`, and nested `/- ... -/`."""
    n = len(text)
    i = 0
    while i < n:
        ch = text[i]
        if ch.isspace():
            i += 1
        elif text.startswith('--', i):
            nl = text.find('\n', i + 2)
            if nl < 0:
                break
            i = nl + 1
        elif text.startswith('/-', i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith('/-', i):
                    depth += 1
                    i += 2
                elif text.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        else:
            start = i
            segments = []
            cur = []
            while (
                i < n
                and not text[i].isspace()
                and not text.startswith('--', i)
                and not text.startswith('/-', i)
            ):
                if text[i] == '«':
                    end = text.find('»', i + 1)
                    if end < 0:
                        cur.append(text[i + 1:])
                        i = n
                        break
                    cur.append(text[i + 1:end])
                    i = end + 1
                elif text[i] == '.':
                    segments.append(''.join(cur))
                    cur = []
                    i += 1
                else:
                    cur.append(text[i])
                    i += 1
            segments.append(''.join(cur))
            yield text[start:i], _normalize_module_token(segments)


def parse_imports(text):
    """Return normalized module names imported in a Lean 4 module header.

    Recognizes optional `module` followed by optional `prelude`, then zero or more
    `[public] [meta] import [all] <ident>` directives, stopping at the first non-header token.
    """
    tokens = _iter_header_tokens(text)
    peeked = next(tokens, None)

    def advance():
        nonlocal peeked
        tok = peeked
        peeked = next(tokens, None)
        return tok

    if peeked is not None and peeked[0] == 'module':
        advance()
    if peeked is not None and peeked[0] == 'prelude':
        advance()

    imps = []
    while peeked is not None:
        if peeked[0] == 'public':
            advance()
            if peeked is None:
                break
        if peeked[0] == 'meta':
            advance()
            if peeked is None:
                break
        if peeked[0] != 'import':
            break
        advance()
        if peeked is None:
            break
        if peeked[0] == 'all':
            advance()
            if peeked is None:
                break
        _, mod_name = advance()
        imps.append(mod_name)
    return imps


def _check_module_imports(mod_name, lib, imps, library_errors, external_errors):
    lm = LIBS.index(lib)
    allowed = ALLOWED_IMPORT_ROOTS[lib]
    for imp in imps:
        top = imp.split('.')[0]
        if top in LIBS:
            if LIBS.index(top) > lm:
                library_errors.append(f'library order: {mod_name} ({lib}) imports {imp} ({top})')
        elif lib == 'ForMathlib':
            if top not in allowed:
                external_errors.append(
                    f'external dependency: {mod_name} (ForMathlib) imports {imp} '
                    f'(allowed: ForMathlib, Mathlib)'
                )
        elif top == 'PhyslibAlpha':
            if imp not in PHYSLIB_ALPHA_ALLOWED:
                library_errors.append(f'{mod_name} imports unreviewed PhyslibAlpha module {imp}')
        elif top not in allowed:
            allowed_list = ', '.join(sorted(allowed))
            external_errors.append(
                f'external dependency: {mod_name} ({lib}) imports {imp} (allowed: {allowed_list})'
            )


def check_root(root):
    """Run all layering and external-dependency checks under `root` and return a report dict."""
    root_str = os.fspath(root)
    mods = {}
    root_mods = {}
    for lib in LIBS:
        root_file = os.path.join(root_str, f'{lib}.lean')
        if os.path.isfile(root_file):
            with open(root_file, encoding='utf-8') as src:
                root_mods[lib] = parse_imports(src.read())
        for dp, ds, fs in os.walk(os.path.join(root_str, lib)):
            ds.sort()
            for f in sorted(fs):
                if f.endswith('.lean'):
                    p = os.path.join(dp, f)
                    m = os.path.relpath(p, root_str)[:-5].replace(os.sep, '.')
                    with open(p, encoding='utf-8') as src:
                        mods[m] = parse_imports(src.read())

    library_errors = []
    external_errors = []
    for lib, imps in root_mods.items():
        _check_module_imports(lib, lib, imps, library_errors, external_errors)
    for m, imps in mods.items():
        _check_module_imports(m, m.split('.')[0], imps, library_errors, external_errors)

    def folder(m):
        return '.'.join(m.split('.')[:-1])

    edges = collections.defaultdict(set)
    witness = {}
    for m, imps in mods.items():
        for imp in imps:
            if imp in mods:
                a, b = folder(m), folder(imp)
                if a != b:
                    edges[a].add(b)
                    witness.setdefault((a, b), f'{m} -> {imp}')

    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100000))
    idx, low, stack, on_stack, comps, counter = {}, {}, [], set(), [], [0]

    def dfs(v):
        idx[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on_stack.add(v)
        for w in sorted(edges.get(v, ())):
            if w not in idx:
                dfs(w)
                low[v] = min(low[v], low[w])
            elif w in on_stack:
                low[v] = min(low[v], idx[w])
        if low[v] == idx[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack.discard(w)
                comp.append(w)
                if w == v:
                    break
            comps.append(comp)

    for v in sorted(set(edges) | {b for s in edges.values() for b in s}):
        if v not in idx:
            dfs(v)

    cycle_errors = []
    n_cycles = 0
    for comp in comps:
        if len(comp) > 1:
            n_cycles += 1
            cs = set(comp)
            cycle_errors.append('folder cycle: ' + ' , '.join(sorted(comp)))
            for (a, b), w in sorted(witness.items()):
                if a in cs and b in cs:
                    cycle_errors.append(f'      {w}')

    errors = library_errors + external_errors + cycle_errors
    return {
        'n_modules': len(mods),
        'n_cycles': n_cycles,
        'library_errors': library_errors,
        'external_errors': external_errors,
        'cycle_errors': cycle_errors,
        'errors': errors,
    }


def main(argv=None, root=None):
    args = sys.argv[1:] if argv is None else argv
    report_only = '--report-only' in args
    target = root if root is not None else (os.environ.get('LAYERS_ROOT') or ROOT)
    report = check_root(target)
    if report['errors']:
        print('\n'.join(report['errors']))
    print(
        f'layering: {report["n_modules"]} modules, {report["n_cycles"]} folder cycle(s), '
        f'{len(report["library_errors"])} library-order violation(s), '
        f'{len(report["external_errors"])} external-dependency violation(s)'
    )
    return 0 if (not report['errors'] or report_only) else 1


if __name__ == '__main__':
    sys.exit(main())
