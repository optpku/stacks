module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Field
public import ReasLib.FieldTheory.Galois.Cohomology.BrauerVanishing
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Curve

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Action.ModuleCat

universe u

noncomputable section

namespace CategoryTheory.Action.ModuleCat.DiscreteModuleCat

/-- For a profinite group and a discrete integral module, homogeneous continuous-cochain
cohomology, after forgetting its topology, agrees with right-derived invariants.  This
comparison uses the existing two cohomology constructions and applies in every degree,
including degree zero.  It is stated as a proposition so that no comparison data is chosen
from an unproved existence statement. -/
theorem continuousCohomologyIsomorphicDerived
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (M : DiscreteModuleCat ℤ G) (q : ℕ) :
    IsIsomorphic
      ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj (continuousCohomology G M q))
      ((derivedCohomologyFunctor ℤ G q).obj M) := sorry

end CategoryTheory.Action.ModuleCat.DiscreteModuleCat

namespace GaloisCohomology

/-- For a transcendence-degree-one extension of an algebraically closed field, continuous
Galois cohomology of separable-closure units vanishes in every positive degree. -/
theorem unitsCohomology_isZero_of_trdeg_one
    {k : Type u} [Field k] [IsAlgClosed k] (K Ksep : Type u)
    [Field K] [Field Ksep] [Algebra k K] [Algebra K Ksep] [IsSepClosure K Ksep]
    (htr : Algebra.trdeg k K = 1) (q : ℕ) (hq : 1 ≤ q) :
    IsZero (DiscreteModuleCat.continuousCohomology
      (Gal(Ksep/K)) (unitsModule K Ksep) q) := sorry

end GaloisCohomology

namespace AlgebraicGeometry.Scheme.Etale.Small

/-- For a transcendence-degree-one extension of an algebraically closed field, small étale
cohomology of its spectrum with coefficients in the multiplicative-group sheaf vanishes in
every positive degree. -/
theorem etaleUnitsCohomology_isZero_of_trdeg_one
    {k : Type u} [Field k] [IsAlgClosed k] (K : Type u) [Field K] [Algebra k K]
    (htr : Algebra.trdeg k K = 1)
    [HasSheafify (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})]
    (q : ℕ) (hq : 1 ≤ q) :
    IsZero ((Sheaf.functorH (Spec (.of K)).smallEtaleTopology q).obj
      (unitsAddSheaf (Spec (.of K)))) := by
  obtain ⟨e⟩ := DiscreteModuleCat.continuousCohomologyIsomorphicDerived
    (Gal(SeparableClosure K / K)) (GaloisCohomology.unitsModule K (SeparableClosure K)) q
  have h := Functor.map_isZero (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ))
    (GaloisCohomology.unitsCohomology_isZero_of_trdeg_one
      K (SeparableClosure K) htr q hq)
  obtain ⟨eUnits⟩ := GaloisCohomology.etaleUnitsCohomologyIsomorphicGalois
    K (SeparableClosure K) q
  exact (Functor.map_isZero (forget₂ (ModuleCat ℤ) AddCommGrpCat)
    (h.of_iso e.symm)).of_iso eUnits

end AlgebraicGeometry.Scheme.Etale.Small

end
