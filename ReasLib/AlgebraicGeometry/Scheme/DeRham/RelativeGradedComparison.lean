module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.Topology.Sheaves.Stalks.Pullback

/-!
# Relative graded pieces for a smooth scheme morphism

The ringed-space layer constructs the comparison from the actual wedge-image
quotient.  This file is the scheme-facing facade: it fixes the inverse-image
model of the base forms and only asserts invertibility under an explicit
smoothness hypothesis on the scheme morphism.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.RingedSpace.DeRham
open AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X Y S : Scheme.{u}}

namespace RelativeGradedComparison

/-- The ringed-space morphisms underlying a scheme diagram. -/
abbrev schemeMap (f : X ⟶ Y) : X.toRingedSpace ⟶ Y.toRingedSpace :=
  f.toLRSHom.toShHom

/-- The literal inverse-image relative tensor complex for schemes. -/
abbrev inverseImageRelativeTensorComplex (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :=
  AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration.inverseImageRelativeTensorComplex
    (schemeMap f) (schemeMap b) k

/-- The actual canonical wedge comparison for schemes.

This is inherited from the ringed-space construction and therefore does not
take an arbitrary isomorphism as data. -/
def gradedComparison (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) :
    inverseImageRelativeTensorComplex f b k ⟶
      AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration.gradedPiece
        (schemeMap f) (schemeMap b) k :=
  AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration.inverseImageGradedComparison
    (schemeMap f) (schemeMap b) k

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical inverse-image stalk isomorphism identifies the stalk of the
adjoint structure map with the usual local-ring map of a scheme morphism. -/
theorem structureMap_stalk_factorization (f : X ⟶ Y) (x : X) :
    (TopCat.Sheaf.stalkPullbackIso f.base Y.sheaf x).hom ≫
      (TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (structureMap (schemeMap f)).hom = f.stalkMap x := by
  let g := structureMap (schemeMap f)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base
  let adj' := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map f.base) CommRingCat (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X)
  let e := TopCat.Sheaf.pullbackIso CommRingCat f.base
  have hm : adj'.homEquiv _ _ (e.inv.app Y.sheaf ≫ g) =
      RingedSpace.Hom.commRingSheafPushforwardMap (schemeMap f) := by
    rw [Adjunction.homEquiv_naturality_right]
    have he : adj'.homEquiv _ _ (e.inv.app Y.sheaf) = adj.unit.app Y.sheaf :=
      Adjunction.homEquiv_leftAdjointUniq_hom_app adj' adj Y.sheaf
    rw [he]
    exact (adj.homEquiv _ _).apply_symm_apply _
  have hp := congrArg (fun a => a.hom) hm
  change (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).homEquiv _ _
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
      ((TopCat.Presheaf.pullback CommRingCat f.base).obj Y.presheaf) ≫
      (e.inv.app Y.sheaf ≫ g).hom) = f.toLRSHom.toShHom.hom.c at hp
  rw [Adjunction.homEquiv_apply] at hp
  dsimp only [TopCat.Sheaf.stalkPullbackIso, TopCat.Sheaf.stalkPullbackComparison,
    TopCat.Sheaf.pullbackSheafifyStalkComparison,
    TopCat.Presheaf.SheafificationStalk.comparison]
  simp only [Category.assoc, ← Functor.map_comp]
  apply Y.presheaf.stalk_hom_ext
  intro U hU
  erw [TopCat.Presheaf.germ_stalkPullbackHom_assoc]
  erw [TopCat.Presheaf.stalkFunctor_map_germ]
  erw [PresheafedSpace.stalkMap_germ (schemeMap f).hom U x hU]
  have hU' := NatTrans.congr_app hp (Opposite.op U)
  change
    ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app
        Y.presheaf).app (Opposite.op U) ≫
      (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((TopCat.Presheaf.pullback CommRingCat f.base).obj Y.presheaf) ≫
        (e.inv.app Y.sheaf).hom ≫ g.hom).app
          (Opposite.op ((Opens.map f.base).obj U)) =
      f.toLRSHom.toShHom.hom.c.app (Opposite.op U) at hU'
  simpa [e, g, TopCat.Sheaf.forget, TopCat.Sheaf.pullbackPresheaf,
    SheafedSpace.sheaf, LocallyRingedSpace.toRingedSpace, schemeMap, Category.assoc] using
    congrArg (fun a => a ≫ X.presheaf.germ ((Opens.map f.base).obj U) x hU) hU'


/-- For a smooth scheme morphism, the actual inverse-image structure map is
formally smooth at each stalk. No finiteness assertion about the stalk map is needed. -/
theorem structureMap_stalk_formallySmooth (f : X ⟶ Y) (hf : Smooth f) (x : X) :
    (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (structureMap (schemeMap f)).hom).hom).FormallySmooth := by
  letI : Smooth f := hf
  apply (RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    (TopCat.Sheaf.stalkPullbackIso f.base Y.sheaf x).hom
    ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (structureMap (schemeMap f)).hom)).mp
  change ((TopCat.Sheaf.stalkPullbackIso f.base Y.sheaf x).hom ≫
    (TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (structureMap (schemeMap f)).hom).hom.FormallySmooth
  rw [structureMap_stalk_factorization]
  change x ∈ f.smoothLocus
  rw [f.smoothLocus_eq_top]
  trivial

/-- Smoothness supplies split exactness of the cotangent sequence at each stalk.
The section is proved to exist using projectivity, and is never chosen as data
for the wedge comparison. -/
theorem stalkwiseSplitCotangent_of_smooth
    (f : X ⟶ Y) (b : Y ⟶ S) (hf : Smooth f) :
    AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration.StalkwiseSplitCotangent
      (schemeMap f) (schemeMap b) := by
  intro x
  let R := (TopCat.Presheaf.stalkFunctor CommRingCat x).obj
    (coefficients (schemeMap f ≫ schemeMap b)).obj
  let A := (TopCat.Presheaf.stalkFunctor CommRingCat x).obj (coefficients (schemeMap f)).obj
  let B := (TopCat.Presheaf.stalkFunctor CommRingCat x).obj X.sheaf.obj
  let a := ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (baseRingMap (schemeMap f) (schemeMap b)).hom).hom
  let c := ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (structureMap (schemeMap f)).hom).hom
  letI : Algebra R A := a.toAlgebra
  letI : Algebra A B := c.toAlgebra
  letI : Algebra R B := (c.comp a).toAlgebra
  letI : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FormallySmooth A B := structureMap_stalk_formallySmooth f hf x
  change Function.Injective (KaehlerDifferential.mapBaseChange R A B) ∧
    ∃ s : KaehlerDifferential A B →ₗ[B] KaehlerDifferential R B,
      (KaehlerDifferential.map R A B B).comp s = LinearMap.id
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B z).mp hz
    have hw : w = 0 := Subsingleton.elim _ _
    rw [hw, map_zero]
  · exact Module.projective_lifting_property _ LinearMap.id
      (KaehlerDifferential.map_surjective R A B)

/-- Under smoothness of `f`, the canonical wedge comparison is invertible. -/
theorem gradedComparison_isIso_of_smooth
    (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) (hf : Smooth f) :
    IsIso (gradedComparison f b k) := by
  exact AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration.inverseImageGradedComparison_isIso
    (schemeMap f) (schemeMap b) k (stalkwiseSplitCotangent_of_smooth f b hf)

/-- The actual Iso obtained by inverting the specified canonical comparison. -/
def gradedIso_of_smooth
    (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) (hf : Smooth f) :
    inverseImageRelativeTensorComplex f b k ≅
      AlgebraicGeometry.RingedSpace.DeRham.RelativeFiltration.gradedPiece
        (schemeMap f) (schemeMap b) k :=
  letI := gradedComparison_isIso_of_smooth f b k hf
  asIso (gradedComparison f b k)

/-- The smooth isomorphism retains the specified canonical wedge map. -/
@[simp]
theorem gradedIso_of_smooth_hom
    (f : X ⟶ Y) (b : Y ⟶ S) (k : ℕ) (hf : Smooth f) :
    (gradedIso_of_smooth f b k hf).hom = gradedComparison f b k := rfl

end RelativeGradedComparison

end AlgebraicGeometry.Scheme.DeRham

