#!/usr/bin/env python3
"""Table data for the square rows at a special prime q with q - 1 = 3 * 2^k.

Usage: python3 gen.py Q LEVELS COST_PRIMES [AFTER] > OddPerfect/SquareRow<Name>Data.lean
  Q            the special prime (13, 97, 193 or 769)
  LEVELS       number of levels V; the table covers the levels 1 to V
  COST_PRIMES  comma separated primes used by the proof module for the rows without a
               forced prime (for example 7,19)
  AFTER        optional: the name part of another data module (for example Thirteen); the
               output imports it so that a build evaluates one table at a time (each
               evaluation holds several gigabytes); nothing of that module is used

For every level v the two roots of x^2 + x + 1 modulo q^v below q^v get a certificate in the
format of OddPerfect.SquareRowTable.certOK: 0 kept, 1 a root at the next level, 2 even,
4 base 2 Fermat witness, any other value a divisor. Divisors are searched below 100000. A
kept root is only a number that the tests did not remove; nothing here claims it is prime.
Before anything is written a second implementation of the checker must accept the table and
refuse two corrupted copies (a wrong digit; a kept root relabeled as a Fermat witness).
For a kept root the cofactor of q^v in x^2 + x + 1 is stripped of its prime factors up to
1000; if the rest is prime to q and its cube is not 1 modulo q, the root is listed with the
stripped part as a root with a forced prime. The output is deterministic.
"""
import sys
from math import gcd

LIMIT, BOUND, BLOCK = 100000, 1000, 128
NAMES = {13: 'Thirteen', 97: 'NinetySeven', 193: 'OneNinetyThree', 769: 'SevenSixtyNine',
         12289: 'Q12289', 786433: 'Q786433'}


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b'\0\0'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def classify(q, levels):
    primes = sieve(LIMIT)
    chunks = []
    for i in range(0, len(primes), 400):
        c = 1
        for p in primes[i:i + 400]:
            c *= p
        chunks.append(c)

    def small_factor(x):
        for i, c in enumerate(chunks):
            if gcd(x % c, c) > 1:
                for p in primes[i * 400:(i + 1) * 400]:
                    if x % p == 0:
                        return p
        return 0

    f = lambda x: x * x + x + 1
    r = min(x for x in range(q) if f(x) % q == 0)
    t = q
    entries, kept = [], []
    for v in range(1, levels + 1):
        d = r
        if v > 1:
            # the next digit by one Newton step: f(r + d t) = f(r) + d t (2 r + 1) mod t q
            d = -(f(r) // t) * pow(2 * r + 1, -1, q) % q
            assert f(r + d * t) % (t * q) == 0
            r, t = r + d * t, t * q
        codes = []
        for conj, x in enumerate((r, t - 1 - r)):
            if f(x) % (t * q) == 0:
                codes.append(1)
            elif x % 2 == 0 and x != 2:
                codes.append(2)
            else:
                s = small_factor(x)
                if s and s < x:
                    assert s not in (1, 2, 4)
                    codes.append(s)
                elif x != 2 and pow(2, x - 1, x) != 1:
                    codes.append(4)
                else:
                    codes.append(0)
                    rest = f(x) // t
                    for p in primes:
                        if p > BOUND:
                            break
                        while rest % p == 0:
                            rest //= p
                    forced = rest % q != 0 and pow(rest, 3, q) != 1
                    kept.append((v, conj, -(-t * t // (x * x)), f(x) // t // rest, forced, x))
        entries.append((d, codes[0], codes[1]))
    return entries, kept


def cert_ok(q, t, x, c):
    """Mirror of OddPerfect.SquareRowTable.certOK."""
    if c == 0:
        return True
    if c == 1:
        return (x * x + x + 1) % (t * q) == 0
    if c == 2:
        return x % 2 == 0 and x != 2
    if c == 4:
        return x != 2 and pow(2, x - 1, x) != 1
    return 1 < c < x and x % c == 0


def block_ok(q, entries):
    """Mirror of blockOK and keptRoots with no digits before the table."""
    t, r, kept = 1, 0, []
    for v, (d, c0, c1) in enumerate(entries, 1):
        r, t = r + d * t, t * q
        if not (d < q and (r * r + r + 1) % t == 0 and cert_ok(q, t, r, c0)
                and cert_ok(q, t, t - 1 - r, c1)):
            return False, []
        kept += [(v, x) for x, c in ((r, c0), (t - 1 - r, c1)) if c == 0]
    return True, kept


def forced_ok(q, bound, t, x, c):
    """Mirror of forcedOK."""
    f = x * x + x + 1
    if t * c == 0 or f % (t * c):
        return False
    w = f // (t * c)
    return w % q != 0 and pow(w, 3, q) != 1 and all(w % g for g in range(2, bound + 1))


def self_check(q, entries, kept):
    ok, found = block_ok(q, entries)
    assert ok and found == [(v, x) for v, c, w, s, fo, x in kept], 'the table is refused'
    for v, c, w, s, fo, x in kept:
        assert q ** (2 * v) <= w * x * x and not q ** (2 * v) <= (w - 1) * x * x
        assert pow(x, 3, q) == 1
        assert forced_ok(q, BOUND, q ** v, x, s) == fo
    # corrupted tables must be refused
    i = min(5, len(entries) - 1)
    d, c0, c1 = entries[i]
    bad = list(entries)
    bad[i] = ((d + 1) % q, c0, c1)
    assert not block_ok(q, bad)[0], 'a wrong digit is accepted'
    for j, (d, c0, c1) in enumerate(entries):
        if 0 in (c0, c1):
            bad = list(entries)
            bad[j] = (d, 4 if c0 == 0 else c0, 4 if c1 == 0 else c1)
            assert not block_ok(q, bad)[0], 'a kept root is accepted as a Fermat witness'


def wrap(items, first, cont):
    out, line = [], first
    for i, e in enumerate(items):
        piece = e + (', ' if i + 1 < len(items) else ']')
        if len(line) + len(piece.rstrip()) > 98:
            out.append(line.rstrip())
            line = cont
        line += piece
    out.append(line.rstrip())
    return out


def main():
    q, levels = int(sys.argv[1]), int(sys.argv[2])
    cost = [int(c) for c in sys.argv[3].split(',')]
    name = NAMES[q]
    after = sys.argv[4] if len(sys.argv) > 4 else ''
    if not __debug__:
        sys.exit('refused: run without -O; the checks of this script are assert statements')
    if levels < 1:
        sys.exit('refused: LEVELS must be positive')
    for c in cost:
        if c < 2 or any(c % d == 0 for d in range(2, int(c ** 0.5) + 1)):
            sys.exit('refused: the cost number %d is not prime' % c)
        if c == q or pow(c, 3, q) == 1:
            sys.exit('refused: the cost prime %d has cube 0 or 1 modulo %d' % (c, q))
    assert after == '' or after in NAMES.values() and after != name
    entries, kept = classify(q, levels)
    self_check(q, entries, kept)
    root = lambda v, conj: 'rootAt %d digs %d %s' % (q, v, 'true' if conj else 'false')
    nb = (len(entries) + BLOCK - 1) // BLOCK
    order = ['-- Build order only (one table evaluation at a time): nothing of the next import'
             ' is used.',
             'import OddPerfect.SquareRow%sData' % after] if after else []
    o = ['import OddPerfect.SquareRowTable'] + order + ['',
         '/-! # Square rows at the special prime %d: the table for the levels 1 to %d'
         % (q, levels),
         '',
         'Generated data in the format of `OddPerfect.SquareRowTable.blockOK`: for every level',
         'the next digit of one root of x^2 + x + 1 in base %d and a certificate for each of the'
         % q,
         'two roots. The module holds definitions and facts proved by kernel evaluation only. A',
         'kept root is a number that the tests of the table did not remove; it is not shown to',
         'be prime. Generated by `scripts/SquareRowTable/gen.py`. No published source was',
         'checked; novelty not verified. -/', '',
         'namespace OddPerfect.SquareRowTable.%s' % name, '']
    for b in range(nb):
        ch = entries[b * BLOCK:(b + 1) * BLOCK]
        o.append('/-- Table entries for the levels %d to %d. -/'
                 % (b * BLOCK + 1, b * BLOCK + len(ch)))
        o.append('def tab%d : List (ℕ × ℕ × ℕ) :=' % b)
        o += wrap(['(%d, %d, %d)' % e for e in ch], '  [', '   ')
        o.append('')
    o.append('/-- The table for the levels 1 to %d. -/' % levels)
    o.append('def tab : List (ℕ × ℕ × ℕ) :=')
    line = '  '
    for b in range(nb):
        piece = 'tab%d' % b + (' ++ ' if b + 1 < nb else '')
        if len(line) + len(piece.rstrip()) > 98:
            o.append(line.rstrip())
            line = '    '
        line += piece
    o += [line.rstrip(), '', '/-- The digits of the root in base %d. -/' % q,
          'def digs : List ℕ := tab.map (·.1)', '']

    def lst(title, nm, ty, items):
        o.append('/-- %s -/' % title)
        o.append('def %s : %s :=' % (nm, ty))
        if items:
            o.extend(wrap(items, '  [', '   '))
        else:
            o.append('  []')
        o.append('')
    lst('The kept roots with their levels.', 'kept', 'List (ℕ × ℕ)',
        ['(%d, %s)' % (v, root(v, c)) for v, c, w, s, fo, x in kept])
    lst('The kept roots with integer weights.', 'weights', 'List (ℕ × ℕ)',
        ['(%s, %d)' % (root(v, c), w) for v, c, w, s, fo, x in kept])
    lst('Kept roots with a forced prime: level, root and stripped part.', 'forced',
        'List (ℕ × ℕ × ℕ)',
        ['(%d, %s, %d)' % (v, root(v, c), s) for v, c, w, s, fo, x in kept if fo])
    lst('The kept roots without a forced prime.', 'inside', 'List (ℕ × ℕ)',
        ['(%d, %s)' % (v, root(v, c)) for v, c, w, s, fo, x in kept if not fo])
    lst('The weights of the kept roots without a forced prime.', 'insideWeights',
        'List (ℕ × ℕ)',
        ['(%s, %d)' % (root(v, c), w) for v, c, w, s, fo, x in kept if not fo])
    lst('Primes used for the cost of the rows without a factor %d.' % q, 'costPrimes', 'List ℕ',
        ['%d' % c for c in cost])
    wall = 1
    win = 1
    for v, c, w, s, fo, x in kept:
        wall *= w
        if not fo:
            win *= w
    facts = [
        ('tab_ok', 'The checker accepts the table (kernel evaluation).',
         'blockOK %d [] tab = true' % q),
        ('tab_length', 'The table holds %d levels.' % levels, 'tab.length = %d' % levels),
        ('tab_kept', 'The kept roots of the table.', 'keptRoots %d [] tab = kept' % q),
        ('weights_ok', 'Each kept root x at level v has %d^(2v) at most its weight times x^2.' % q,
         '∀ e ∈ kept, %d ^ (2 * e.1) ≤ weightOf weights e.2 * e.2 ^ 2' % q),
        ('weights_prod', 'The product of the weights.',
         '(weights.map (fun e => max 1 e.2)).prod = %d' % wall),
        ('forced_ok',
         'The forced prime check holds for the listed roots, with the bound %d.' % BOUND,
         '∀ e ∈ forced, forcedOK %d %d (%d ^ e.1) e.2.1 e.2.2 = true' % (q, BOUND, q)),
        ('kept_split', 'Every kept root has a forced prime or is listed in `inside`.',
         '∀ e ∈ kept, e ∈ inside ∨ e ∈ forced.map (fun f => (f.1, f.2.1))'),
        ('inside_ok', 'The weights of the kept roots without a forced prime.',
         '∀ e ∈ inside, %d ^ (2 * e.1) ≤ weightOf insideWeights e.2 * e.2 ^ 2' % q),
        ('inside_prod', 'The product of the weights of the kept roots without a forced prime.',
         '(insideWeights.map (fun e => max 1 e.2)).prod = %d' % win),
        ('kept_cube', 'The cube of a kept root is 1 modulo %d.' % q,
         '∀ e ∈ kept, e.2 ^ 3 %% %d = 1' % q),
        ('weights_cube', 'The cube of every root with a weight is 1 modulo %d.' % q,
         '∀ e ∈ weights, e.1 ^ 3 %% %d = 1' % q),
        ('weights_pos', 'The weights are positive.', '∀ e ∈ weights, 1 ≤ e.2'),
        ('inside_pos', 'The weights of the kept roots without a forced prime are positive.',
         '∀ e ∈ insideWeights, 1 ≤ e.2'),
        ('cost_ok', 'The cost primes are not kept roots without a forced prime, and their cubes '
                    'are not 1\nmodulo %d.' % q,
         '∀ t ∈ costPrimes, weightOf insideWeights t = 1 ∧ t ^ 3 %% %d ≠ 1' % q),
    ]
    for nm, doc, st in facts:
        o.append('/-- %s -/' % doc)
        one = 'theorem %s : %s := by decide +kernel' % (nm, st)
        if len(one) <= 100:
            o.append(one)
        else:
            o += ['theorem %s :' % nm, '    %s := by' % st, '  decide +kernel']
        o.append('')
    o += ['end OddPerfect.SquareRowTable.%s' % name, '']
    o += ['#print axioms OddPerfect.SquareRowTable.%s.%s' % (name, nm) for nm, _, _ in facts]
    text = '\n'.join(o) + '\n'
    long = [l for l in text.split('\n') if len(l) > 100]
    assert not long, long[:3]
    sys.stdout.write(text)


if __name__ == '__main__':
    main()
