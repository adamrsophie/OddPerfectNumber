# Square row tables: roots of x^2 + x + 1 modulo powers of a special prime

Untrusted helper scripts for the OddPerfect Lean library. Nothing here is trusted by the
library: the Lean kernel evaluates the checker `OddPerfect.SquareRowTable.blockOK`
(`OddPerfect/SquareRowTable.lean`) on every table, and the soundness of the checker is a Lean
theorem (`OddPerfect.SquareRowTable.mem_keptRoots_of_blockOK`).

## What the data is

Let N = q^a m^2 be an odd perfect number with special prime q and q - 1 = 3 * 2^k (13, 97,
193, 769, ...). If m <= q^a, some prime p with p^2 exactly dividing N satisfies p < q^v,
where q^v is the exact power of q in p^2 + p + 1 (`OddPerfect/SpecialSquareRow.lean`). So p is
one of the two roots of x^2 + x + 1 modulo q^v below q^v. A table lists for every level v
from 1 to V

* the next base q digit of one root (the other root is q^v - 1 minus the first);
* one certificate for each of the two roots: 1 the root is also a root at the next level
  (so the power of q is not exact), 2 the root is even and not 2, 4 the root fails the
  Fermat test with base 2, any other value above 1 is a proper divisor, 0 the root is kept.

A kept root is a number that these tests did not remove. Nothing claims that it is prime.

The tracked modules:

| Module | q | Levels | Kept roots (levels) |
|---|---:|---:|---|
| `OddPerfect/SquareRowThirteenData.lean` | 13 | 1 to 2048 | 8 (1, 20, 31, 44, 80, 325, 480, 1090) |
| `OddPerfect/SquareRowNinetySevenData.lean` | 97 | 1 to 1024 | 4 (1, 110, 333, 822) |
| `OddPerfect/SquareRowOneNinetyThreeData.lean` | 193 | 1 to 1024 | 1 (810) |
| `OddPerfect/SquareRowSevenSixtyNineData.lean` | 769 | 1 to 1024 | 4 (5, 13, 99, 334) |
| `OddPerfect/SquareRowQ12289Data.lean` | 12289 | 1 to 512 | none |
| `OddPerfect/SquareRowQ786433Data.lean` | 786433 | 1 to 512 | none |

A data module other than the first imports the one before it in this list. Nothing of the
imported module is used: the import makes a build evaluate one table at a time, because each
evaluation holds several gigabytes of memory (5 to 8 measured).

Besides the table a module holds, for every kept root x at level v, an integer weight w with
q^(2v) <= w x^2, and for some kept roots a stripped part c such that the cofactor
(x^2 + x + 1) / (q^v c) is prime to q, has a cube different from 1 modulo q and has no
divisor from 2 to 1000. Such a cofactor has a prime factor above 1000 whose cube is not 1
modulo q (`OddPerfect.SquareRowTable.exists_prime_of_forcedOK`). Every fact of a data module
is proved by kernel evaluation (`decide +kernel`); the modules contain no other proof.

## Files

* `gen.py`: computes a table from scratch and prints the module.
  `python3 -I gen.py Q LEVELS COST_PRIMES [AFTER]`; standard library only; deterministic.
  AFTER names the data module to import for the build order. The script contains
  a second implementation of the checker that must accept the table before anything is
  printed, and a self test with corrupted tables (a wrong digit; every kept root relabeled
  as a Fermat witness) that must be refused. Divisors are searched below 100000.
  The script refuses, before any computation, a level count below 1, a cost number that
  is not prime, and a cost prime whose cube is 0 or 1 modulo Q (the Lean module would not
  compile with it). It also refuses to run under `python3 -O`, because its checks are
  assert statements.
* `rebuild.sh`: runs `gen.py` for the six tracked modules and compares the result byte for
  byte with a checkout. `bash rebuild.sh <checkout> <outDir>`.

## Limits

The tables cover the stated levels only. Levels above 2048 for q = 13, above 1024 for
q = 97, 193 and 769, and above 512 for q = 12289 and 786433 are not covered, and no special
prime is excluded by a table: the theorems built on them
(`OddPerfect/SpecialThirteenDeep.lean`, `OddPerfect/SpecialNinetySevenRow.lean`,
`OddPerfect/SpecialSquareRowMore.lean`, `OddPerfect/SpecialSquareRowLarge.lean`) say
that a row above the table exists when m <= q^a. The search bound 100000 for divisors and
the bound 1000 for the forced prime are choices of the generator; other choices give other
valid tables.
