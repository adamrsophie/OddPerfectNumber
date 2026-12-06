# Untrusted helper script for the OddPerfect Lean library.
# Writes the 20 generated modules OddPerfect/IndexCoreScanData00.lean to 19: row certificates
# for the odd numbers x from 1 to 9999, read by the checker `OddPerfect.CoreScan.rowOK` of
# OddPerfect/IndexCoreScan.lean. A row for x holds the prime factorizations of x, of
# C = sigma(x^2) and of 2 x^2 - C, Pratt certificates for the primes from 200, and for every
# prime q that passes the necessary conditions on a special prime with index core x^2 an
# entry (q, p, f, W): a prime p whose exponent in N has no admissible value, with f the
# valuation of q^(p-1) - 1 at p and W the cap on the valuation of (a + 1)/2 at p.
# Before a row is written, `row_ok`, a second implementation of the Lean checker in this
# file, must accept it; corrupted rows must be refused (self test at the end of a run).
# Nothing here is trusted by the library: the Lean kernel evaluates the checker on every row.
# Run: python3 -I gen.py <outDir>. Deterministic; standard library only; about ten seconds.
import sys
TRIAL = 200          # primes below this bound are certified by trial division in the checker
def fac(n):
    f = []; d = 2
    while d * d <= n:
        if n % d == 0:
            k = 0
            while n % d == 0: n //= d; k += 1
            f.append((d, k))
        d += 1 if d == 2 else 2
    if n > 1: f.append((n, 1))
    return f
def val(n, p):
    v = 0
    while n % p == 0: n //= p; v += 1
    return v
_pr = {}
def primroot(p):
    if p in _pr: return _pr[p]
    fs = [r for r, _ in fac(p - 1)]
    a = 2
    while not all(pow(a, (p - 1) // r, p) != 1 for r in fs): a += 1
    _pr[p] = a
    return a
def pratt_entries(primes):
    """Flat Pratt certificate in dependency order for the given primes (those >= TRIAL)."""
    out = []; seen = set()
    def add(p):
        if p < TRIAL or p in seen: return
        seen.add(p)
        ff = fac(p - 1)
        for r, _ in ff: add(r)
        fs = []
        for r, k in ff: fs += [r] * k
        out.append((p, primroot(p), fs))
    for p in sorted(primes): add(p)
    return out
def lookup(l, p):
    for r, k in l:
        if r == p: return k
    return 0
def adm(e, t, q):
    return e % 2 == 0 and any(e + 1 == t * q ** j for j in range(e + 2))
def local_reject(q, p, fx, fC, supp):
    """Return (f, W) if the local exponent rule at p rejects (x, q), else None."""
    if p % 2 == 0 or p < 3 or p == q or p % q == 1: return None
    if q % p == 1: f = 0
    else:
        f = 1
        while pow(q, p - 1, p ** (f + 1)) == 1: f += 1
    W = max([val(s - 1, p) for s in supp if s != q and s % q != 1] + [0])
    c = lookup(fC, p); t = 2 * lookup(fx, p) + 1
    if not (q % p == 1 or q % p == p - 1) and adm(c, t, q): return None
    if any(adm(c + f + w, t, q) for w in range(W + 1)): return None
    return (f, W)
def make_row(x):
    fx = fac(x); D = x * x
    C = 1
    for p, k in fx: C *= (p ** (2 * k + 1) - 1) // (p - 1)
    if 2 * D <= C: return dict(fx=fx, fC=[], f2=[], pratt=pratt_entries([p for p, _ in fx]), rej=[])
    fC = fac(C); f2 = fac(2 * D - C)
    need = {p for p, _ in fx} | {p for p, _ in fC} | {p for p, _ in f2}
    supp = sorted({p for p, _ in fx} | {p for p, _ in fC})
    rej = []
    for q in sorted({p for p, _ in fC} | {p for p, _ in f2}):
        if q % 4 != 1 or x % q == 0 or D <= q or any((2 * k + 1) % q == 0 for _, k in fx): continue
        v = lookup(fC, q)
        if (C // q ** v) % q != (2 * D) % q: continue
        cands = supp + [p for p, _ in fac((q + 1) // 2) if p != 2 and p not in supp]
        got = None
        for p in cands:
            r = local_reject(q, p, fx, fC, supp)
            if r is not None: got = (q, p, r[0], r[1]); break
        if got is None: raise SystemExit('no rejection for x = %d q = %d' % (x, q))
        rej.append(got); need.add(got[1])
    return dict(fx=fx, fC=fC, f2=f2, pratt=pratt_entries(need), rej=rej)
# ---------------------------------------------------------------- mirror of the checker
def trial_prime(q): return q >= 2 and all(q % d != 0 for d in range(2, q))
def pratt_check(c):
    known = []
    for p, a, fs in c:
        pr = 1
        for r in fs: pr *= r
        if pr != p - 1: return None
        if not all(r in known or trial_prime(r) for r in fs): return None
        if pow(a, p - 1, p) != 1: return None
        if not all(pow(a, (p - 1) // r, p) != 1 for r in fs): return None
        known.append(p)
    return known
def sorted_lt(l): return all(l[i] < l[i + 1] for i in range(len(l) - 1))
def prod_pow(l):
    r = 1
    for p, k in l: r *= p ** k
    return r
def row_ok(x, row):
    fx, fC, f2, rej = row['fx'], row['fC'], row['f2'], row['rej']
    known = pratt_check(row['pratt'])
    if known is None: return False
    def prime_b(r): return r in known or (r < TRIAL and trial_prime(r))
    def fact_ok(l): return sorted_lt([p for p, _ in l]) and all(prime_b(p) and k >= 1 for p, k in l)
    if not (fact_ok(fx) and prod_pow(fx) == x): return False
    D = x * x; C = 1
    for p, k in fx: C *= (p ** (2 * k + 1) - 1) // (p - 1)
    if 2 * D <= C: return True
    if not (fact_ok(fC) and prod_pow(fC) == C and fact_ok(f2) and prod_pow(f2) == 2 * D - C): return False
    supp = [p for p, _ in fx] + [p for p, _ in fC]
    def local_b(q, p, f, W):
        if not (p % 2 == 1 and p >= 3 and prime_b(p) and p != q and p % q != 1): return False
        if q % p == 1:
            if f != 0: return False
        elif not (f >= 1 and pow(q, p - 1, p ** f) == 1 and pow(q, p - 1, p ** (f + 1)) != 1): return False
        if not all(s == q or s % q == 1 or (s - 1) % p ** (W + 1) != 0 for s in supp): return False
        c = lookup(fC, p); t = 2 * lookup(fx, p) + 1
        if not (q % p == 1 or q % p == p - 1 or not adm(c, t, q)): return False
        return all(not adm(c + f + w, t, q) for w in range(W + 1))
    def cand_ok(r):
        if r % 4 != 1 or x % r == 0 or D <= r or any((2 * k + 1) % r == 0 for _, k in fx): return True
        if (C // r ** lookup(fC, r)) % r != (2 * D) % r: return True
        for q, p, f, W in rej:
            if q == r: return local_b(q, p, f, W)
        return False
    return all(cand_ok(r) for r, _ in fC + f2)
def wrap(items, indent, width=100):
    """Join items with ', ' into lines of at most width characters."""
    lines = []; cur = ' ' * indent
    for k, it in enumerate(items):
        piece = it + (',' if k + 1 < len(items) else '')
        if len(cur) + len(piece) + (1 if cur.strip() else 0) > width and cur.strip():
            lines.append(cur); cur = ' ' * indent
        cur += (' ' if cur.strip() else '') + piece
    if cur.strip(): lines.append(cur)
    return lines
def lean_row(row):
    pl = lambda l: '[' + ', '.join('(%d, %d)' % t for t in l) + ']'
    pr = ['(%d, %d, [%s])' % (p, a, ', '.join(map(str, fs))) for p, a, fs in row['pratt']]
    rj = ['(%d, %d, %d, %d)' % t for t in row['rej']]
    out = ['  (' + pl(row['fx']) + ',']
    for part in (pl(row['fC']), pl(row['f2'])):
        out.append('    ' + part + ',')
    for items, close in ((pr, '],'), (rj, '])')):
        if items:
            ls = wrap(items, 5, 97); ls[0] = '    [' + ls[0][5:]; ls[-1] += close
        else:
            ls = ['    [' + close]
        out += ls
    assert all(len(l) <= 100 for l in out), out
    return '\n'.join(out)
BLOCK = 250
def module(k, rows):
    lo = 1 + 2 * BLOCK * k; hi = lo + 2 * BLOCK - 2
    xs = list(range(lo, hi + 1, 2))
    # five lists of 50 rows: one literal of 250 rows exceeds the elaborator's recursion depth
    body = ''.join('/-- Row certificates for the odd `x` from %d to %d. -/\n'
                   'def rows%d : List Row := [\n%s]\n\n'
                   % (xs[50 * i], xs[50 * i + 49], i,
                      ',\n'.join(lean_row(rows[x]) for x in xs[50 * i:50 * i + 50]))
                   for i in range(5))
    return ('import OddPerfect.IndexCoreScan\n\n'
            '/-! # The index core: row certificates for the odd numbers %d to %d\n\n'
            'Setting: N = q^a m^2 odd perfect, D the index core. Generated data: one row for\n'
            'every odd x from %d to %d, in the format of `OddPerfect.CoreScan.rowOK`; the\n'
            'block is checked by one kernel evaluation, which shows that D is not x^2 for\n'
            'these x. Generated by `scripts/IndexCoreScan/gen.py`. No published source was\n'
            'checked; novelty not verified. -/\n\n'
            'namespace OddPerfect.CoreScan.Data%02d\n\n'
            '%s'
            '/-- Row certificates for the odd `x` from %d to %d. -/\n'
            'def rows : List Row := rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4\n\n'
            '/-- The checker accepts every row of the block (kernel evaluation). -/\n'
            'theorem rows_ok : blockOK %d rows = true := by decide +kernel\n\n'
            '/-- The block holds %d rows. -/\n'
            'theorem rows_length : rows.length = %d := by decide +kernel\n\n'
            'end OddPerfect.CoreScan.Data%02d\n\n'
            '#print axioms OddPerfect.CoreScan.Data%02d.rows_ok\n'
            '#print axioms OddPerfect.CoreScan.Data%02d.rows_length\n'
            % (lo, hi, lo, hi, k, body, lo, hi, lo, BLOCK, BLOCK, k, k, k))
if __name__ == '__main__':
    import os
    if not __debug__:
        sys.exit('refused: run without -O; the checks of this script are assert statements')
    out = sys.argv[1]; os.makedirs(out, exist_ok=True)
    rows = {}; npr = nrej = 0
    for x in range(1, 10000, 2):
        row = make_row(x); assert row_ok(x, row), x
        rows[x] = row; npr += len(row['pratt']); nrej += len(row['rej'])
    bad = 0
    x = 1747; row = dict(rows[x]); row['rej'] = []; bad += not row_ok(x, row)
    x = 1747; row = dict(rows[x]); row['f2'] = row['f2'][:-1]; bad += not row_ok(x, row)
    x = 105; row = dict(rows[x]); row['fx'] = [(3, 1), (35, 1)]; bad += not row_ok(x, row)
    x = 1747; row = dict(rows[x]); row['pratt'] = row['pratt'][:-1]; bad += not row_ok(x, row)
    assert bad == 4, bad
    for k in range(20):
        with open(os.path.join(out, 'IndexCoreScanData%02d.lean' % k), 'w', encoding='utf8') as fh:
            fh.write(module(k, rows))
    print('rows', len(rows), 'pratt entries', npr, 'rejections', nrej, 'controls refused', bad,
          'of 4; modules 20')
