module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Pullback
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Derived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.EtaleComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallToBig.Sections
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded

/-!
# Abelian and derived adjunctions for `a_X` on algebraic spaces, ph topology

Abelian direct image `a_{X,*} = ε_{X,*} ⋙ π_{X,*}` at `AddCommGrpCat.{u+1}`, the
canonical derived comparison `π_X⁻¹ K ⟶ Rε_{X,*}(a_X⁻¹ K)`, and the `D⁺`
adjunction `a_X⁻¹ ⊣ Ra_{X,*}` along `étale ≤ ph`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PhComparison

variable {S : Scheme.{u}}

/-- Inverse image `a_X⁻¹` preserves finite limits. -/
instance aInverseImage_preservesFiniteLimits (X : AlgebraicSpace S) :
    PreservesFiniteLimits (aInverseImage X) :=
  inferInstanceAs
    (PreservesFiniteLimits (etalePiInverseImage X ⋙ epsilonPullback X))

/-- Inverse image `a_X⁻¹` preserves finite colimits. -/
instance aInverseImage_preservesFiniteColimits (X : AlgebraicSpace S) :
    PreservesFiniteColimits (aInverseImage X) :=
  inferInstanceAs
    (PreservesFiniteColimits (etalePiInverseImage X ⋙ epsilonPullback X))

/-- Direct image `ε_{X,*}` on abelian sheaves from the big ph slice to the big étale slice. -/
abbrev epsilonPushforward (X : AlgebraicSpace S) :
    Sheaf (bigPhSite X) AddCommGrpCat.{u + 1} ⥤
      Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1} :=
  comparisonTopologyPushforwardAb etale_le_ph X

/-- `epsilonPushforward` is the abelian topology-comparison direct image along `etale_le_ph`. -/
theorem epsilonPushforward_eq (X : AlgebraicSpace S) :
    epsilonPushforward X = comparisonTopologyPushforwardAb etale_le_ph X := rfl

/-- The bounded-below right-derived functor of `ε_{X,*}` exists. -/
instance epsilonPushforward_hasRightDerivedFunctor (X : AlgebraicSpace S) :
    (epsilonPushforward X).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (bigPhSite X) AddCommGrpCat.{u + 1})) := by
  letI := (HomotopyCategory.Plus.localizerMorphism_derives
    (epsilonPushforward X).toBoundedBelowDerived).hasPointwiseRightDerivedFunctor
  exact Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- Direct image `a_{X,*}` on abelian sheaves from `(Spaces/X)_ph` to `X_étale`. -/
def aPushforward (X : AlgebraicSpace S) :
    Sheaf (bigPhSite X) AddCommGrpCat.{u + 1} ⥤
      Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1} :=
  epsilonPushforward X ⋙ etalePiPushforward X

/-- Direct image `a_{X,*}` is the composite `ε_{X,*} ⋙ π_{X,*}`. -/
theorem aPushforward_eq (X : AlgebraicSpace S) :
    aPushforward X = epsilonPushforward X ⋙ etalePiPushforward X := rfl

/-- Direct image `a_{X,*}` is additive. -/
instance aPushforward_additive (X : AlgebraicSpace S) : (aPushforward X).Additive :=
  inferInstanceAs ((epsilonPushforward X ⋙ etalePiPushforward X).Additive)

/-- Sheaf-level adjunction `a_X⁻¹ ⊣ a_{X,*}`. -/
def aAdjunction (X : AlgebraicSpace S) : aInverseImage X ⊣ aPushforward X :=
  (etalePiAdjunction X).comp
    (comparisonTopologyAdjunction AddCommGrpCat.{u + 1} etale_le_ph X)

/-- Sheaf-level `a_X⁻¹ ⊣ a_{X,*}` is the composite of `π_X⁻¹ ⊣ π_{X,*}` with
`ε_X⁻¹ ⊣ ε_{X,*}`. -/
theorem aAdjunction_eq (X : AlgebraicSpace S) :
    aAdjunction X =
      (etalePiAdjunction X).comp
        (comparisonTopologyAdjunction AddCommGrpCat.{u + 1} etale_le_ph X) := rfl

/-- The bounded-below right-derived functor of `a_{X,*}` exists. -/
instance aPushforward_hasRightDerivedFunctor (X : AlgebraicSpace S) :
    (aPushforward X).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso
        (Sheaf (bigPhSite X) AddCommGrpCat.{u + 1})) := by
  letI := (HomotopyCategory.Plus.localizerMorphism_derives
    (aPushforward X).toBoundedBelowDerived).hasPointwiseRightDerivedFunctor
  exact Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

/-- Bounded-below derived inverse image `a_X⁻¹` on `D⁺`. -/
def plusAInverseImage (X : AlgebraicSpace S) :
    DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) ⥤
      DerivedCategory.Plus (Sheaf (bigPhSite X) AddCommGrpCat.{u + 1}) :=
  Adjunction.Derived.Plus.left (ExactFunctor.of (aInverseImage X))

/-- Bounded-below derived direct image `Ra_{X,*}` on `D⁺`. -/
def plusAPushforward (X : AlgebraicSpace S) :
    DerivedCategory.Plus (Sheaf (bigPhSite X) AddCommGrpCat.{u + 1}) ⥤
      DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) :=
  Adjunction.Derived.Plus.right (aPushforward X)

/-- Derived direct image `Ra_{X,*}` is the bounded-below right-derived functor of abelian
`a_{X,*}`. -/
theorem plusAPushforward_eq (X : AlgebraicSpace S) :
    plusAPushforward X = Adjunction.Derived.Plus.right (aPushforward X) := rfl

/-- Bounded-below derived adjunction `a_X⁻¹ ⊣ Ra_{X,*}` on `D⁺`. -/
def plusAAdjunction (X : AlgebraicSpace S) :
    plusAInverseImage X ⊣ plusAPushforward X :=
  Adjunction.Derived.Plus.adjunction (ExactFunctor.of (aInverseImage X))
    (aPushforward X) (aAdjunction X)

/-- The `D⁺` adjunction `a_X⁻¹ ⊣ Ra_{X,*}` is the exact-left bounded-below derived adjunction of
abelian `a_X⁻¹ ⊣ a_{X,*}`. -/
theorem plusAAdjunction_eq (X : AlgebraicSpace S) :
    plusAAdjunction X =
      Adjunction.Derived.Plus.adjunction (ExactFunctor.of (aInverseImage X))
        (aPushforward X) (aAdjunction X) := rfl

/-- Bounded-below derived inverse image `π_X⁻¹` on `D⁺`. -/
abbrev piInverseImagePlus (X : AlgebraicSpace S) :
    DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) ⥤
      DerivedCategory.Plus (Sheaf (overEtaleTopology X) AddCommGrpCat.{u + 1}) :=
  ExactFunctor.Derived.Plus.functor (ExactFunctor.of (etalePiInverseImage X))

/-- Bounded-below derived inverse image `a_X⁻¹ = π_X⁻¹ ⋙ ε_X⁻¹` on `D⁺`. -/
abbrev aInverseAbPlus (X : AlgebraicSpace S) :
    DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}) ⥤
      DerivedCategory.Plus (Sheaf (bigPhSite X) AddCommGrpCat.{u + 1}) :=
  piInverseImagePlus X ⋙ Derived.Plus.pullback etale_le_ph X

/-- Derived inverse image `a_X⁻¹` is the composite of derived `π_X⁻¹` with topology-comparison
inverse image along `etale_le_ph`. -/
theorem aInverseAbPlus_eq (X : AlgebraicSpace S) :
    aInverseAbPlus X =
      piInverseImagePlus X ⋙ Derived.Plus.pullback etale_le_ph X := rfl

/-- The canonical derived comparison map `π_X⁻¹ K ⟶ Rε_{X,*}(a_X⁻¹ K)`. -/
def piInverseDerivedUnit (X : AlgebraicSpace S)
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :
    (piInverseImagePlus X).obj K ⟶
      (Derived.Plus.pushforward etale_le_ph X).obj ((aInverseAbPlus X).obj K) :=
  (Derived.Plus.unit etale_le_ph X).app ((piInverseImagePlus X).obj K)

/-- `piInverseDerivedUnit` is the bounded-below topology-comparison unit at `π_X⁻¹ K`. -/
theorem piInverseDerivedUnit_eq (X : AlgebraicSpace S)
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})) :
    piInverseDerivedUnit X K =
      (Derived.Plus.unit etale_le_ph X).app ((piInverseImagePlus X).obj K) := rfl

/-- The sheaf-level adjunction unit of `a_X⁻¹ ⊣ a_{X,*}` is an isomorphism on locally torsion
abelian sheaves. -/
theorem aAdjunction_unit_isIso {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) :
    IsIso ((aAdjunction X).unit.app F) := by
  let adj := AbelianSheaf.pullbackAdjunction.{u + 1, u, u + 1, u + 1, u + 1}
    (smallEtaleTopology X) (overEtaleTopology X) (relocalizationFunctor (𝟙 X))
  let e := (sheafToPresheaf (overEtaleTopology X) (Type (u + 1))).mapIso
    ((sheafCompose (overEtaleTopology X) (forget AddCommGrpCat.{u + 1})).mapIso
        (((etalePiAdjunction X).leftAdjointUniq adj).app F) ≪≫
      (AbelianSheaf.pullbackUnderlyingIso.{u + 1, u, u + 1, u + 1, u + 1}
        (smallEtaleTopology X) (overEtaleTopology X)
        (relocalizationFunctor (𝟙 X))).app F)
  have hπ : Presheaf.IsSheaf (bigPhSite X) ((etalePiInverseImage X).obj F).obj := by
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u + 1})
    exact (Presheaf.isSheaf_of_iso_iff e).mpr
      (inverseImage_isSheaf_ph
        ((sheafCompose (smallEtaleTopology X) (forget AddCommGrpCat.{u + 1})).obj F))
  have hε : IsIso ((comparisonTopologyAdjunction AddCommGrpCat.{u + 1}
      etale_le_ph X).unit.app ((etalePiInverseImage X).obj F)) :=
    comparisonTopology_unit_isIso_of_isSheaf _ etale_le_ph X _ hπ
  dsimp only [aAdjunction]
  rw [Adjunction.comp_unit_app]
  apply IsIso.comp_isIso'
  · exact etalePiAdjunction_unit_isIso X F
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ hε

/-- Higher direct images `R^q a_{X,*} (a_X⁻¹ F)` vanish for `0 < q` on locally torsion abelian
sheaves. -/
theorem aPushforward_rightDerived_aInverseImage_isZero {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    (hF : F.IsLocallyTorsion) (q : ℕ) (hq : 0 < q) :
    IsZero
      (((aPushforward X).rightDerived q).obj ((aInverseImage X).obj F)) := by
  exact IsZero.of_iso
    ((etalePiPushforward X).map_isZero
      (epsilon_rightDerived_aInverseImage_isZero F hF q hq))
    (Functor.RightDerived.postcompObjIso
      (epsilonPushforward X) (etalePiPushforward X) q ((aInverseImage X).obj F))

/-- The exact-derived presentation of `a_X⁻¹` on `D⁺` is isomorphic to the composite
`aInverseAbPlus`. -/
theorem plusAInverseImage_isIsomorphic_aInverseAbPlus (X : AlgebraicSpace S) :
    IsIsomorphic
      (plusAInverseImage X)
      (aInverseAbPlus X) := by
  exact ⟨ExactFunctor.Derived.Plus.compFunctorIso
    (ExactFunctor.of (etalePiInverseImage X))
    (comparisonTopologyPullbackAbExact etale_le_ph X)⟩


/-- For `K` in `D⁺(X_étale)` with torsion cohomology sheaves, the canonical map
`π_X⁻¹ K ⟶ Rε_{X,*}(a_X⁻¹ K)` is an isomorphism. -/
theorem piInverseDerivedUnit_isIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn
      (Sheaf.torsion (smallEtaleTopology X)) K) :
    IsIso (piInverseDerivedUnit X K) := sorry

/-- For `K` in `D⁺(X_étale)` with torsion cohomology sheaves, the derived
adjunction unit `K ⟶ Ra_{X,*}(a_X⁻¹ K)` is an isomorphism, where
`a_X : Sh((Spaces/X)_ph) ⟶ Sh(X_étale)` is the composite `π_X ∘ ε_X`. -/
theorem plusAAdjunction_unit_isIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}))
    (hK : DerivedCategory.Plus.cohomologyIn
      (Sheaf.torsion (smallEtaleTopology X)) K) :
    IsIso ((plusAAdjunction X).unit.app K) := by
  let L := ExactFunctor.of (etalePiInverseImage X)
  let R := ExactFunctor.of (etalePiPushforward X)
  let adjPi : piInverseImagePlus X ⊣ ExactFunctor.Derived.Plus.functor R :=
    (etalePiDerivedAdjunction X).restrictFullyFaithful
      (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι)
      (Functor.FullyFaithful.ofFullyFaithful DerivedCategory.Plus.ι)
      (ExactFunctor.Derived.Plus.compιIso L).symm
      (ExactFunctor.Derived.Plus.compιIso R).symm
  haveI : IsIso (adjPi.unit.app K) := by
    apply (isIso_iff_of_reflects_iso _ DerivedCategory.Plus.ι).mp
    dsimp only [adjPi]
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    apply IsIso.comp_isIso'
    · exact etalePiDerivedAdjunction_unit_app_isIso X K.obj
    · apply IsIso.comp_isIso'
      · exact ((etalePiPushforward X).mapDerivedCategory.mapIso
          ((ExactFunctor.Derived.Plus.compιIso L).symm.app K)).isIso_hom
      · exact ((ExactFunctor.Derived.Plus.compιIso R).symm.app _).isIso_hom
  haveI : IsIso ((Derived.Plus.adjunction etale_le_ph X).unit.app
      ((piInverseImagePlus X).obj K)) := piInverseDerivedUnit_isIso K hK
  let adjComp := adjPi.comp (Derived.Plus.adjunction etale_le_ph X)
  haveI : IsIso (adjComp.unit.app K) := by
    dsimp only [adjComp]
    rw [Adjunction.comp_unit_app]
    apply IsIso.comp_isIso'
    · assumption
    · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (piInverseDerivedUnit_isIso K hK)
  let e : plusAInverseImage X ≅ aInverseAbPlus X :=
    ExactFunctor.Derived.Plus.compFunctorIso L
      (comparisonTopologyPullbackAbExact etale_le_ph X)
  let adj := adjComp.ofNatIsoLeft e.symm
  haveI : IsIso (adj.unit.app K) := by
    change IsIso (adjComp.unit.app K ≫ _)
    apply IsIso.comp_isIso'
    · assumption
    · infer_instance
  rw [← Adjunction.unit_rightAdjointUniq_hom_app adj (plusAAdjunction X) K]
  apply IsIso.comp_isIso'
  · assumption
  · exact ((adj.rightAdjointUniq (plusAAdjunction X)).app _).isIso_hom


/-- The sheaf adjunction unit is invertible when local torsion is supplied as a fact. -/
instance aAdjunction_unit_isIso_of_fact {X : AlgebraicSpace S}
    (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1})
    [Fact F.IsLocallyTorsion] : IsIso ((aAdjunction X).unit.app F) :=
  aAdjunction_unit_isIso F (Fact.out : F.IsLocallyTorsion)

/-- The derived topology-comparison unit is invertible when torsion cohomology is supplied
as a fact. -/
instance piInverseDerivedUnit_isIso_of_fact {X : AlgebraicSpace S}
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}))
    [Fact (DerivedCategory.Plus.cohomologyIn
      (Sheaf.torsion (smallEtaleTopology X)) K)] :
    IsIso (piInverseDerivedUnit X K) :=
  piInverseDerivedUnit_isIso K (Fact.out : DerivedCategory.Plus.cohomologyIn
    (Sheaf.torsion (smallEtaleTopology X)) K)

/-- The derived adjunction unit is invertible when torsion cohomology is supplied as a fact. -/
instance plusAAdjunction_unit_isIso_of_fact {X : AlgebraicSpace S}
    (K : DerivedCategory.Plus (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u + 1}))
    [Fact (DerivedCategory.Plus.cohomologyIn
      (Sheaf.torsion (smallEtaleTopology X)) K)] :
    IsIso ((plusAAdjunction X).unit.app K) :=
  plusAAdjunction_unit_isIso K (Fact.out : DerivedCategory.Plus.cohomologyIn
    (Sheaf.torsion (smallEtaleTopology X)) K)

end AlgebraicGeometry.AlgebraicSpace.PhComparison

end

end
