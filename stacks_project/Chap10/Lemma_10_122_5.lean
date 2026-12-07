module

public import ReasLib.RingTheory.QuasiFinite.FiniteType
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.122.5

For a finite-type algebra, quasi-finiteness at every target prime is equivalent
to finiteness of every residue-field fiber.

@stack 00PM
-/

universe u v

section

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable [Algebra.FiniteType R S]

/- Lemma 10.122.5: for a finite type ring map `R → S`, quasi-finiteness at
every prime of `S` is equivalent to finiteness of every residue-field fiber. -/
@[stacks 00PM]
#check @Algebra.FiniteType.forall_quasiFiniteAt_iff_finite_fibers

#check @Algebra.FiniteType.QuasiFinite.iff_quasiFinite
#check @Algebra.quasiFinite_iff

end
