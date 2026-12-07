module

public import ReasLib.Algebra.Module.IdealDuality
public import ReasLib.Algebra.Module.MatlisDuality.FinitelyGenerated

/-!
The identification `D(M / IM) = D(M)[I]` in Stacks, Lemma 47.6.4 (08Z0), is
provided by `Module.IdealDuality.dualQuotientToTorsion_bijective`, without Matlis
duality hypotheses.
-/

@[expose] public section

universe u v w

namespace LinearMap.IsInjectiveHull

/-- Restriction identifies the dual of the ideal-annihilated part of a finite module with
the quotient of its dual by the ideal, under finite Matlis duality hypotheses. -/
theorem quotientDualToDualTorsion_bijective
    (R : Type u) (E : Type v) (M : Type w) [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] [AddCommGroup E] [Module R E] [Module.Injective R E]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    {ι : IsLocalRing.ResidueField R →ₗ[R] E} (hι : ι.IsInjectiveHull) (I : Ideal R) :
    Function.Bijective (Module.IdealDuality.quotientDualToDualTorsion R E I M) := sorry

end LinearMap.IsInjectiveHull
