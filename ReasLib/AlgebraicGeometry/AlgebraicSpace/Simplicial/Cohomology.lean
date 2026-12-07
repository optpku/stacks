module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.DeltaFunctor
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.GlobalSections

/-!
# Spaces-étale cohomology, stage pullback, and first-page targets

Bounded-below étale cohomology of an abelian sheaf on an algebraic space is
`H^n_étale(Y, -)`, realized as homology of `RΓ(Y_étale, -)` after placing the
sheaf in `D⁺`. For an augmentation `a : U ⟶ X`, the sheaf `F_n` is the
spaces-étale pullback of `F` along `a.app (op ⦋n⦌)`, and the first-page target
of the ph-hypercovering spectral sequence is `H^q_étale(U_p, F_p)`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open Functor DerivedCategory ZeroObject
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}}

/-- Spaces-étale cohomology `H^n_étale(Y, -)` of an abelian sheaf, as homology of
`RΓ(Y_étale, -)` after placing the sheaf in `D⁺` in degree `0`. -/
def plusCohomology (Y : AlgebraicSpace S) (n : ℤ) :
    Sheaf (spacesEtaleTopology Y) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  Plus.singleFunctor _ 0 ⋙ plusGlobalSections Y ⋙ Plus.homologyFunctor AddCommGrpCat.{u + 1} n

/-- `plusCohomology Y n` is the composite of `Plus.singleFunctor` in degree `0` with
`plusGlobalSections Y` and `Plus.homologyFunctor` in degree `n`. -/
theorem plusCohomology_eq (Y : AlgebraicSpace S) (n : ℤ) :
    plusCohomology Y n =
      Plus.singleFunctor _ 0 ⋙
        plusGlobalSections Y ⋙ Plus.homologyFunctor AddCommGrpCat.{u + 1} n := by
  rfl

/-- The existing Kan-extension construction of étale inverse image. -/
def etaleSheafPullback {Y Z : AlgebraicSpace S} (f : Z ⟶ Y) :
    Sheaf (spacesEtaleTopology Y) AddCommGrpCat.{u + 1} ⥤
      Sheaf (spacesEtaleTopology Z) AddCommGrpCat.{u + 1} :=
  sheafPullbackConstruction.sheafPullback (spacesEtalePullback f)
    AddCommGrpCat.{u + 1} (spacesEtaleTopology Y) (spacesEtaleTopology Z)

/-- Additivity of the explicit inverse image follows from its actual adjunction. -/
instance etaleSheafPullback_additive {Y Z : AlgebraicSpace S} (f : Z ⟶ Y) :
    (etaleSheafPullback f).Additive :=
  (sheafPullbackConstruction.sheafAdjunctionContinuous (spacesEtalePullback f)
    AddCommGrpCat.{u + 1} (spacesEtaleTopology Y) (spacesEtaleTopology Z)).left_adjoint_additive

/-- Derived global sections retain the canonical triangulated structure. -/
instance etalePlusGlobalSections_isTriangulated (Y : AlgebraicSpace S) :
    (RightDerived.Bounded.functor
      (Sheaf.Γ (spacesEtaleTopology Y) AddCommGrpCat.{u + 1})).IsTriangulated := by
  exact Functor.totalRightDerived_isTriangulated
    (Sheaf.Γ (spacesEtaleTopology Y) AddCommGrpCat.{u + 1}).toBoundedBelowDerived
    (HomotopyCategory.Plus.quasiIso
      (Sheaf (spacesEtaleTopology Y) AddCommGrpCat.{u + 1})) DerivedCategory.Plus.Qh

/-- The canonical cohomological delta functor of étale global sections. -/
abbrev etaleCohomologyDelta (Y : AlgebraicSpace S) :=
  RightDerived.Bounded.cohomological
    (Sheaf.Γ (spacesEtaleTopology Y) AddCommGrpCat.{u + 1})

set_option backward.isDefEq.respectTransparency false in
/-- The section of the base change of the terminal object is the graph of `f`. -/
def etaleTerminalPullbackSection {Y Z : AlgebraicSpace S} (f : Z ⟶ Y) :
    spacesEtaleSite.self Z ⟶ (spacesEtalePullback f).obj (spacesEtaleSite.self Y) :=
  MorphismProperty.Over.homMk (pullback.lift f (𝟙 Z)
    (by exact (Category.comp_id f).trans (Category.id_comp f).symm))
    (by exact pullback.lift_snd _ _ _) trivial

/-- Pullback on global sections, using the actual Kan-extension adjunction unit
and restriction along the graph of `f`. No inverse of a comparison is selected. -/
def etaleGlobalSectionsPullback {Y Z : AlgebraicSpace S} (f : Z ⟶ Y) :
    Sheaf.Γ (spacesEtaleTopology Y) AddCommGrpCat.{u + 1} ⟶
      etaleSheafPullback f ⋙ Sheaf.Γ (spacesEtaleTopology Z) AddCommGrpCat.{u + 1} :=
  (globalSectionsIsoSectionsSelf Y).hom ≫
    whiskerRight
      (sheafPullbackConstruction.sheafAdjunctionContinuous (spacesEtalePullback f)
        AddCommGrpCat.{u + 1} (spacesEtaleTopology Y) (spacesEtaleTopology Z)).unit
      ((sheafSections (spacesEtaleTopology Y) AddCommGrpCat.{u + 1}).obj
        (op (spacesEtaleSite.self Y))) ≫
    whiskerLeft (etaleSheafPullback f)
      ((sheafSections (spacesEtaleTopology Z) AddCommGrpCat.{u + 1}).map
        (etaleTerminalPullbackSection f).op) ≫
    whiskerLeft (etaleSheafPullback f) (globalSectionsIsoSectionsSelf Z).inv

set_option backward.isDefEq.respectTransparency false in
/-- A family of maps on étale cohomology is the canonical pullback if it
extends pullback on global sections and commutes with the canonical connecting
maps. Universality of the source cohomological delta functor fixes every degree.
This is a property of maps, not a choice of maps from an unproved existence theorem. -/
def IsEtaleCohomologyPullback {Y Z : AlgebraicSpace S} (f : Z ⟶ Y)
    (t : ∀ q : ℕ, plusCohomology Y q ⟶ etaleSheafPullback f ⋙ plusCohomology Z q) : Prop :=
  (RightDerived.Bounded.zero
      (Sheaf.Γ (spacesEtaleTopology Y) AddCommGrpCat.{u + 1}) ≫ t 0 =
    etaleGlobalSectionsPullback f ≫ whiskerLeft (etaleSheafPullback f)
      (RightDerived.Bounded.zero
        (Sheaf.Γ (spacesEtaleTopology Z) AddCommGrpCat.{u + 1}))) ∧
  ∀ (T : ShortComplex (Sheaf (spacesEtaleTopology Y) AddCommGrpCat.{u + 1}))
      (hT : T.ShortExact) (hfT : (T.map (etaleSheafPullback f)).ShortExact) (q : ℕ),
    (t q).app T.X₃ ≫ (etaleCohomologyDelta Z).δ hfT q =
      (etaleCohomologyDelta Y).δ hT q ≫ (t (q + 1)).app T.X₁

/-- Composition of the explicit inverse images, obtained from their actual
adjunctions and the base-change comparison of the site functors. -/
def etaleSheafPullbackComp {Y Z W : AlgebraicSpace S} (f : W ⟶ Z) (g : Z ⟶ Y) :
    etaleSheafPullback g ⋙ etaleSheafPullback f ≅ etaleSheafPullback (f ≫ g) :=
  Adjunction.leftAdjointUniq
    (((sheafPullbackConstruction.sheafAdjunctionContinuous (spacesEtalePullback g)
      AddCommGrpCat.{u + 1} (spacesEtaleTopology Y) (spacesEtaleTopology Z)).comp
      (sheafPullbackConstruction.sheafAdjunctionContinuous (spacesEtalePullback f)
        AddCommGrpCat.{u + 1} (spacesEtaleTopology Z) (spacesEtaleTopology W))).ofNatIsoRight
          (Functor.sheafPushforwardContinuousComp' (spacesEtalePullbackComp f g).symm
            AddCommGrpCat.{u + 1} (spacesEtaleTopology Y) (spacesEtaleTopology Z)
            (spacesEtaleTopology W)))
    (sheafPullbackConstruction.sheafAdjunctionContinuous (spacesEtalePullback (f ≫ g))
      AddCommGrpCat.{u + 1} (spacesEtaleTopology Y) (spacesEtaleTopology W))

variable {X : AlgebraicSpace S} {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

/-- The degree-`n` spaces-étale pullback of an abelian sheaf
on `X_étale` along the degree-`n` augmentation map `a.app (op ⦋n⦌)`. -/
def pullbackStage (n : ℕ) :
    Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1} ⥤
      Sheaf (spacesEtaleTopology (U.obj (op ⦋n⦌))) AddCommGrpCat.{u + 1} :=
  sheafPullbackConstruction.sheafPullback (spacesEtalePullback (a.app (op ⦋n⦌)))
    AddCommGrpCat.{u + 1} (spacesEtaleTopology X)
    (spacesEtaleTopology (U.obj (op ⦋n⦌)))

/-- `pullbackStage a n` is the Kan-extension sheaf pullback along
`spacesEtalePullback (a.app (op ⦋n⦌))`. -/
theorem pullbackStage_eq (n : ℕ) :
    pullbackStage a n =
      sheafPullbackConstruction.sheafPullback (spacesEtalePullback (a.app (op ⦋n⦌)))
        AddCommGrpCat.{u + 1} (spacesEtaleTopology X)
        (spacesEtaleTopology (U.obj (op ⦋n⦌))) := by
  rfl

/-- Nonnegative first-page target: `H^q_étale(U_n, F_n)`. -/
def pageOneFunctorNonneg (n : ℕ) (q : ℤ) :
    Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  pullbackStage a n ⋙ plusCohomology (U.obj (op ⦋n⦌)) q

/-- First-page target `F ↦ H^q_étale(U_p, F_p)`, vanishing for `p < 0`. -/
def pageOneFunctor (p q : ℤ) :
    Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 1} :=
  if 0 ≤ p then pageOneFunctorNonneg a p.toNat q else
    (const (Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1})).obj
      (0 : AddCommGrpCat.{u + 1})

/-- Nonnegative bidegrees of `pageOneFunctor` recover `pageOneFunctorNonneg`. -/
theorem pageOneFunctor_eq_of_nonneg (p q : ℤ) (hp : 0 ≤ p) :
    pageOneFunctor a p q = pageOneFunctorNonneg a p.toNat q := by
  simp only [pageOneFunctor, if_pos hp]

/-- First-page groups in negative Čech degree vanish. -/
theorem pageOneFunctor_neg
    (F : Sheaf (spacesEtaleTopology X) AddCommGrpCat.{u + 1}) {p : ℤ} (hp : p < 0)
    (q : ℤ) :
    IsZero ((pageOneFunctor a p q).obj F) := sorry

/-- The canonical coefficient comparison for the `i`th face in degree `p + 1`. -/
def pullbackStageFaceIso (p : ℕ) (i : Fin (p + 2)) :
    pullbackStage a p ⋙ etaleSheafPullback (U.δ i) ≅ pullbackStage a (p + 1) :=
  etaleSheafPullbackComp (U.δ i) (a.app (op ⦋p⦌)) ≪≫
    eqToIso (congrArg etaleSheafPullback (by
      have h := a.naturality (SimplexCategory.δ i).op
      change U.δ i ≫ a.app (op ⦋p⦌) = a.app (op ⦋p + 1⦌) ≫ 𝟙 X at h
      exact h.trans (Category.comp_id _)))

/-- In a nonnegative column the first-page functor is literally stage cohomology. -/
def pageOneNonnegIso (p : ℕ) (q : ℤ) :
    pageOneFunctor a p q ≅ pageOneFunctorNonneg a p q :=
  eqToIso (by simp [pageOneFunctor])

/-- Maps along individual faces, before taking their alternating sum. -/
abbrev EtaleCohomologyFaces :=
  ∀ (p : ℕ) (i : Fin (p + 2)) (q : ℕ),
    plusCohomology (U.obj (op ⦋p⦌)) q ⟶
      etaleSheafPullback (U.δ i) ⋙ plusCohomology (U.obj (op ⦋p + 1⦌)) q

/-- The alternating sum of face pullbacks on nonnegative first-page groups.
The face maps are parameters; their canonical delta-functor characterization
is required in the spectral-sequence conclusions. -/
def pageOneAlternatingFaces (t : EtaleCohomologyFaces (U := U)) (p q : ℕ) :
    pageOneFunctorNonneg a p q ⟶ pageOneFunctorNonneg a (p + 1) q :=
  ∑ i : Fin (p + 2), ((-1 : ℤ) ^ i.val) •
    (whiskerLeft (pullbackStage a p) (t p i q) ≫
      whiskerRight (pullbackStageFaceIso a p i).hom
        (plusCohomology (U.obj (op ⦋p + 1⦌)) q))

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
