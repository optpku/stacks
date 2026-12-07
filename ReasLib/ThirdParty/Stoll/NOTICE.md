# Arithmetic foundation provenance

Adapted from Michael Stoll, https://github.com/MichaelStollBayreuth/EllipticCurves,
commit 4c43c4089d2960904c0a4c1bb4668e827d80a62d, Apache-2.0 (full LICENSE in this directory).
Original author notices and exact source fragments are retained in each module.

The absorbed proof layer uses Mathlib carriers for S-integers, S-units, Selmer groups,
class groups, valuations and quotients. Changes extract narrower modules, establish
valuation membership and the S-unit-to-Selmer injection, and move general group
finite-generation/power-quotient results to GroupTheory and units data to Algebra.
The old PowerClasses path is a declaration-free public-import compatibility layer.

The exact selected scope is S-unit finiteness/rank, the Selmer exact sequence and
finiteness, arbitrary nonzero exponent, and number-field specializations. This is
not a proof of general abelian-variety Mordell-Weil: bad primes, geometric Kummer
and ramification/valuation comparisons, and field descent remain separate.
Same library sources compiled with private outputs on Lean 4.32 and 4.33rc1.
