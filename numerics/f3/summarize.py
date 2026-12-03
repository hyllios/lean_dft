import json, sys, collections, numpy as np
rows = [json.loads(l) for f in sys.argv[1:] for l in open(f)]
g = collections.OrderedDict()
for r in rows: g.setdefault((r['M'], r['N'], r['sys']), []).append(r)
print('%-3s%-3s%-18s%5s %6s %14s %14s %5s' % ('M', 'N', 'system', 'n', 'deg', 'failC', 'failR', 'bad'))
for (M, N, s), L in g.items():
    n = len(L)
    ok = [r for r in L if r['re'] < 1e-6]
    bad = n - len(ok)
    deg = sum(r['d'] > 1 for r in ok)
    fc = sum(r['rc'] > 1e-4 for r in ok); fr = sum(r['rr'] > 1e-4 for r in ok)
    def eb(k, n):
        p = k / n if n else 0; return '%.2f±%.2f' % (p, np.sqrt(max(p * (1 - p), 1 / n) / n) if n else 0)
    print('%-3d%-3d%-18s%5d %6d %14s %14s %5d' % (M, N, s, n, deg, eb(fc, len(ok)), eb(fr, len(ok)), bad))
