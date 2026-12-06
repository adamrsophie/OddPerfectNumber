# Index core scan: row certificates for the odd squares up to 10^8

Untrusted helper scripts for the OddPerfect Lean library. Nothing here is trusted by the
library: the Lean kernel evaluates the checker `OddPerfect.CoreScan.rowOK`
(`OddPerfect/IndexCoreScan.lean`) on every row, and the soundness of the checker is a Lean
theorem (`OddPerfect.CoreScan.indexCore_ne_sq_of_rowOK`).

## What the data is

For an odd perfect number N = q^a m^2 with special prime q, the index core D is the product
over the primes p of N other than q of p^(t - 1), where t is the part of e_p + 1 prime to q.
D is an odd square x^2. The modules `OddPerfect/IndexCoreScanData00.lean` to `19` hold one
row for every odd x from 1 to 9999 (250 rows per module). A row lists

* the prime factorization of x, of C = sigma(x^2) and of 2 x^2 - C (the last two are empty
  when C >= 2 x^2, which already rules x out);
* Pratt certificates `(p, primitive root, prime factors of p - 1)` for the primes from 200
  on, in dependency order (smaller primes are tested by trial division in the checker);
* for every prime q that passes the necessary conditions on a special prime with index core
  x^2 an entry `(q, p, f, W)`: a prime p whose exponent in N has no admissible value, f the
  valuation of q^(p-1) - 1 at p (0 if p divides q - 1), and W a cap on the valuation of
  p in s - 1 over the primes s of x^2 C other than q that are not 1 modulo q.

The checker derives the candidates q itself from the certified factorizations of C and
2 x^2 - C; a row with a missing entry, a composite "prime" or a wrong product is refused.

Counts of the tracked data: 5000 rows, 5366 entries `(q, p, f, W)`, 19356 Pratt entries.

## Files

* `gen.py`: computes every row from scratch and writes the 20 modules. It contains a second
  implementation of the checker (`row_ok`) that must accept every row before it is written,
  and a self test with four corrupted rows that must be refused.
  `python3 -I gen.py <outDir>`; about ten seconds; deterministic; standard library only.
  The script refuses to run under `python3 -O`, because its checks are assert statements.
* `rebuild.sh`: runs `gen.py` and compares the result byte for byte with a checkout.
  `bash rebuild.sh <checkout> <outDir>`.

## Limits

The rows are necessary conditions on a hypothetical odd perfect number: they show that the
index core is not x^2 for odd x below 10^4, hence D > 10^8. Nothing else is excluded. The
choice of the rejection prime p is the first that works in a fixed order; other choices
exist. No published source was checked; novelty not verified.
