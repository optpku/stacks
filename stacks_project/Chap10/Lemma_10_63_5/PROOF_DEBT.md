# API integration rationale: Lemma 10.63.5

The chapter recalls `associatedPrimesOfModule.finite`, matching the exact-annihilator `Ass(M)`
used by the source. The finite-module hypothesis is retained because Noetherianity alone does not
make associated-prime sets finite for arbitrary modules; the radical-owner theorem is available as
a separate Mathlib API rather than being silently substituted here.
