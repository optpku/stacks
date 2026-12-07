module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.BoundedAbove
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Monoidal
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Adjunction
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective
public import ReasLib.CategoryTheory.Iso.Explicit
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KProjective
import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.Universe
import Mathlib.Tactic.CrossRefAttribute

/-!
# Models for derived extension of scalars

@stack 064M

K-flat complexes compute derived extension of scalars.  The bounded-above termwise-flat
criterion is exposed separately so downstream code can stay at the model properties it naturally
has, without rebuilding derived-functor instances.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.ModuleCat.DerivedExtension

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The derived-extension comparison is invertible on a K-flat cochain model. -/
@[stacks 064M "K-flat model for derived extension of scalars"]
theorem counit_isIso_of_isKFlat
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : K.IsKFlatOver) :
    IsIso ((ModuleCat.derivedExtensionComplexCounit σ).app K) := sorry

/-- The cochain-level derived-extension counit as an isomorphism, from an explicit invertibility
certificate.  Keeping the certificate explicit avoids installing a proof-local `IsIso` instance
when a downstream comparison needs the inverse. -/
@[stacks 064M "derived-extension counit isomorphism"]
noncomputable def counitIso
    {R S : Type u} [CommRing R] [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (h : IsIso ((ModuleCat.derivedExtensionComplexCounit σ).app K)) :
    (ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  CategoryTheory.IsIso.toIso h

/-- The forward map of `counitIso` is the canonical derived-extension counit component. -/
@[simp, stacks 064M "derived-extension counit isomorphism forward map"]
theorem counitIso_hom
    {R S : Type u} [CommRing R] [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (h : IsIso ((ModuleCat.derivedExtensionComplexCounit σ).app K)) :
    (counitIso σ K h).hom = (ModuleCat.derivedExtensionComplexCounit σ).app K := rfl

/-- The derived-extension counit isomorphism is independent of the supplied invertibility proof. -/
@[stacks 064M "derived-extension counit isomorphism proof independence"]
theorem counitIso_eq
    {R S : Type u} [CommRing R] [CommRing S]
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (h₁ h₂ : IsIso ((ModuleCat.derivedExtensionComplexCounit σ).app K)) :
    counitIso σ K h₁ = counitIso σ K h₂ := by
  rfl

/-- The derived-extension counit as a concrete isomorphism on a K-flat cochain model. -/
@[stacks 064M "K-flat derived-extension counit isomorphism"]
noncomputable def counitIso_of_isKFlat
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : K.IsKFlatOver) :
    (ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  counitIso σ K (counit_isIso_of_isKFlat σ K hK)

/-- The forward map of the K-flat counit isomorphism is the canonical derived-extension
counit component. -/
@[simp, stacks 064M "K-flat derived-extension counit forward map"]
theorem counitIso_of_isKFlat_hom
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : K.IsKFlatOver) :
    (counitIso_of_isKFlat σ K hK).hom =
      (ModuleCat.derivedExtensionComplexCounit σ).app K := rfl

namespace BoundedAbove

/-- A bounded-above termwise-flat cochain complex computes derived extension of scalars. -/
@[stacks 064M "bounded-above flat model for derived extension of scalars"]
theorem counit_isIso_of_isTermwiseFlat
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : CochainComplex.minus (ModuleCat R) K)
    (hKflat : HomologicalComplex.IsTermwiseFlat K) :
    IsIso ((ModuleCat.derivedExtensionComplexCounit σ).app K) :=
  counit_isIso_of_isKFlat σ K
    ((CochainComplex.isKFlatOver_iff_isKFlat K).2
      (CochainComplex.isKFlat_of_boundedAbove_of_flat K hK hKflat))

/-- A bounded-above termwise finite-projective complex computes derived extension of scalars. -/
@[stacks 064M "bounded-above finite-projective model for derived extension of scalars"]
theorem counit_isIso_of_isTermwiseFiniteProjective
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : CochainComplex.minus (ModuleCat R) K)
    (hKfp : K.IsTermwiseFiniteProjective) :
    IsIso ((ModuleCat.derivedExtensionComplexCounit σ).app K) := by
  obtain ⟨n, hn⟩ := hK
  have hproj := @CochainComplex.isKProjective_of_projective _ _ _ K n hn
    hKfp.projectiveObject
  let F := ModuleCat.extendScalars σ
  have hcomp := @Functor.KProjective.computesAt _ _ _ _ _
    (Functor.Homotopy.toDerived F) K hproj
  have hiso := Functor.LeftDerived.ComputesAt.isIso_app
    (Functor.Homotopy.toDerived F)
    (HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ))
    DerivedCategory.Qh (ModuleCat.derivedExtensionOfScalars σ)
    (Functor.LeftDerived.Homotopy.counit F)
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).obj K)
    hcomp (Functor.LeftDerived.Homotopy.isLeftDerived F)
  dsimp only [ModuleCat.derivedExtensionComplexCounit,
    Functor.LeftDerived.Homotopy.cochainCounit, NatTrans.comp_app]
  rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff]
  exact hiso

/-- The derived-extension counit as a concrete isomorphism on a bounded-above termwise-flat
cochain model. -/
@[stacks 064M "bounded-above flat derived-extension counit isomorphism"]
noncomputable def counitIso_of_isTermwiseFlat
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : CochainComplex.minus (ModuleCat R) K)
    (hKflat : HomologicalComplex.IsTermwiseFlat K) :
    (ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  counitIso σ K (counit_isIso_of_isTermwiseFlat σ K hK hKflat)

/-- The forward map of the bounded-above flat counit isomorphism is the canonical
derived-extension counit component. -/
@[simp, stacks 064M "bounded-above flat derived-extension counit forward map"]
theorem counitIso_of_isTermwiseFlat_hom
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : CochainComplex.minus (ModuleCat R) K)
    (hKflat : HomologicalComplex.IsTermwiseFlat K) :
    (counitIso_of_isTermwiseFlat σ K hK hKflat).hom =
      (ModuleCat.derivedExtensionComplexCounit σ).app K := rfl

/-- The derived-extension counit as a concrete isomorphism on a bounded-above termwise
finite-projective cochain model. -/
@[stacks 064M "bounded-above finite-projective derived-extension counit isomorphism"]
noncomputable def counitIso_of_isTermwiseFiniteProjective
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : CochainComplex.minus (ModuleCat R) K)
    (hKfp : K.IsTermwiseFiniteProjective) :
    (ModuleCat.derivedExtensionOfScalars σ).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars σ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  counitIso σ K
    (counit_isIso_of_isTermwiseFiniteProjective σ K hK hKfp)

/-- The forward map of the bounded-above finite-projective counit isomorphism is the canonical
derived-extension counit component. -/
@[simp, stacks 064M "bounded-above finite-projective derived-extension counit forward map"]
theorem counitIso_of_isTermwiseFiniteProjective_hom
    (σ : R →+* S) (K : CochainComplex (ModuleCat R) ℤ)
    (hK : CochainComplex.minus (ModuleCat R) K)
    (hKfp : K.IsTermwiseFiniteProjective) :
    (counitIso_of_isTermwiseFiniteProjective σ K hK hKfp).hom =
      (ModuleCat.derivedExtensionComplexCounit σ).app K := rfl

end BoundedAbove

end CategoryTheory.ModuleCat.DerivedExtension

namespace CategoryTheory.ModuleCat.DerivedExtension.Independent

universe r s v wR wS

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]
variable [hR : HasDerivedCategory.{wR} (ModuleCat.{v} R)]
variable [hS : HasDerivedCategory.{wS} (ModuleCat.{max s v} S)]


variable (σ : R →+* S)
variable (hasLeftDerived :
  (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{r, s, v} σ)).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso (ModuleCat.{v} R) (ComplexShape.up ℤ)))


/-- Derived extension with the two derived-category instances and the existence witness
explicitly fixed. Target carriers have universe `max s v`. -/
abbrev functor : DerivedCategory (ModuleCat.{v} R) ⥤
    DerivedCategory (ModuleCat.{max s v} S) :=
  @Functor.LeftDerived.Homotopy.functor
    (ModuleCat.{v} R) _ _ hR (ModuleCat.{max s v} S) _ _ hS
    (ModuleCat.extendScalars σ) inferInstance hasLeftDerived

/-- The homotopy counit for exactly the specified witness. -/
abbrev homotopyCounit :
    (DerivedCategory.Qh : HomotopyCategory (ModuleCat.{v} R) (ComplexShape.up ℤ) ⥤ _) ⋙
        functor (hR := hR) (hS := hS) σ hasLeftDerived ⟶
      Functor.Homotopy.toDerived (ModuleCat.extendScalars.{r, s, v} σ) :=
  @Functor.LeftDerived.Homotopy.counit
    (ModuleCat.{v} R) _ _ hR (ModuleCat.{max s v} S) _ _ hS
    (ModuleCat.extendScalars σ) inferInstance hasLeftDerived

/-- The cochain counit for the same witness, using the generic homotopy construction. -/
abbrev cochainCounit :
    (DerivedCategory.Q : CochainComplex (ModuleCat.{v} R) ℤ ⥤ _) ⋙
        functor (hR := hR) (hS := hS) σ hasLeftDerived ⟶
      (ModuleCat.extendScalars.{r, s, v} σ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (ModuleCat.{max s v} S) ℤ ⥤ _) :=
  @Functor.LeftDerived.Homotopy.cochainCounit
    (ModuleCat.{v} R) _ _ hR (ModuleCat.{max s v} S) _ _ hS
    (ModuleCat.extendScalars σ) inferInstance hasLeftDerived

variable [Small.{v} R]

/-- K-projective inputs compute the specified homotopy counit. The pointwise certificate
comes from the actual cell augmentation, and the Kan certificate is Mathlib's native one. -/
theorem homotopyCounit_isIso_of_isKProjective
    (K : CochainComplex (ModuleCat.{v} R) ℤ) [K.IsKProjective] :
    IsIso ((homotopyCounit (hR := hR) (hS := hS) σ hasLeftDerived).app
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).obj K)) := by
  letI := hasLeftDerived
  let F := ModuleCat.extendScalars.{r, s, v} σ
  letI := Functor.ModuleCatCellModel.hasPointwiseLeftDerivedFunctor F
  exact Functor.KProjective.isIso_app (Functor.Homotopy.toDerived F)
    DerivedCategory.Qh (functor (hR := hR) (hS := hS) σ hasLeftDerived)
    (homotopyCounit (hR := hR) (hS := hS) σ hasLeftDerived) (by infer_instance) K

/-- K-projective inputs also compute the cochain counit of that very same witness. -/
theorem cochainCounit_isIso_of_isKProjective
    (K : CochainComplex (ModuleCat.{v} R) ℤ) [K.IsKProjective] :
    IsIso ((cochainCounit (hR := hR) (hS := hS) σ hasLeftDerived).app K) := by
  have hiso := homotopyCounit_isIso_of_isKProjective (hR := hR) (hS := hS) σ hasLeftDerived K
  dsimp only [cochainCounit, Functor.LeftDerived.Homotopy.cochainCounit,
    NatTrans.comp_app]
  rw [isIso_comp_left_iff, isIso_comp_left_iff, isIso_comp_right_iff]
  exact hiso

/-- Specialization to the specified cell replacement requires no K-flat certificate. -/
theorem cochainCounit_isIso_on_cellReplacement
    (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsIso ((cochainCounit (hR := hR) (hS := hS) σ hasLeftDerived).app
      (_root_.ModuleCat.CellReplacement.replacement K)) := by
  haveI := _root_.ModuleCat.CellReplacement.replacement_isKProjective K
  exact cochainCounit_isIso_of_isKProjective (hR := hR) (hS := hS) σ hasLeftDerived _

/-- The same cochain counit computes on the total tensor of two cell replacements. -/
theorem cochainCounit_isIso_on_tensor_cellReplacements
    (K L : CochainComplex (ModuleCat.{v} R) ℤ) :
    IsIso ((cochainCounit (hR := hR) (hS := hS) σ hasLeftDerived).app
      ((_root_.ModuleCat.UniverseTensor.cochain.{v} R).obj
        (_root_.ModuleCat.CellReplacement.replacement K,
          _root_.ModuleCat.CellReplacement.replacement L))) := by
  letI := _root_.ModuleCat.UniverseTensor.cochain_cellReplacements_isKProjective R K L
  exact cochainCounit_isIso_of_isKProjective (hR := hR) (hS := hS) σ hasLeftDerived _

end CategoryTheory.ModuleCat.DerivedExtension.Independent

namespace CategoryTheory.ModuleCat.DerivedExtension.Independent

/-- With the standard derived-category instances the explicit functor is the old entry,
with exactly the same existence witness. -/
theorem functor_standard_eq
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (h : (ModuleCat.extendScalarsToDerived.{u, u, u} σ).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))) :
    functor (hR := inferInstance) (hS := inferInstance) σ h =
      ModuleCat.derivedExtensionOfScalars σ (hasLeftDerived := h) := rfl

/-- The explicit homotopy counit specializes to the existing counit entry. -/
theorem homotopyCounit_standard_eq
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    (h : (ModuleCat.extendScalarsToDerived.{u, u, u} σ).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))) :
    homotopyCounit (hR := inferInstance) (hS := inferInstance) σ h =
      ModuleCat.derivedExtensionOfScalarsCounit σ (hasLeftDerived := h) := rfl

/-- The explicit cochain counit specializes to the existing cochain entry. -/
theorem cochainCounit_standard_eq
    {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) :
    cochainCounit (hR := inferInstance) (hS := inferInstance) σ
        (ModuleCat.derivedExtension_cell_hasLeftDerived.{u, u} σ) =
      ModuleCat.derivedExtensionComplexCounit.{u, u} σ := rfl

end CategoryTheory.ModuleCat.DerivedExtension.Independent
