module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts

@[expose] public section

/-!
# Derived extension of scalars

@stack 05S9
@stack 064M

For a map of commutative rings, this leaf packages extension of scalars as an additive functor
and applies the generic total-left-derived-functor construction.  The existence certificates are
supplied by the displayed unbounded cell model of `Functor.ModuleCatCellModel`.  Its public API is
owned directly by `ModuleCat`.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe uR uA v

namespace CategoryTheory.ModuleCat

section

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]

/-- The canonical extension-of-scalars functor from `K(R)` to `D(A)`. -/
@[stacks 05S9 "extension of scalars from the homotopy category"]
noncomputable abbrev extendScalarsToDerived (σ : R →+* A) :
    HomotopyCategory (ModuleCat.{v, uR} R) (up ℤ) ⥤
      DerivedCategory (ModuleCat.{max uA v, uA} A) :=
  Functor.Homotopy.toDerived (ModuleCat.extendScalars.{uR, uA, v} σ)

/-- Extension of scalars has a pointwise unbounded left derived functor: at every complex the
pointwise limit is the displayed cone of the cell-model derived functor, whose lift evaluates at
the specified K-projective cell augmentation of the arbitrary unbounded input.  The smallness of
`R` in the module universe is the standard condition making free `R`-modules available there; it
is automatic when `v` is at least the universe of `R`. -/
@[stacks 05S9 "pointwise existence of derived extension of scalars"]
instance extendScalarsToDerived_hasPointwiseLeftDerived [Small.{v} R] (σ : R →+* A) :
    (extendScalarsToDerived σ).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ)) :=
  Functor.ModuleCatCellModel.hasPointwiseLeftDerivedFunctor
    (ModuleCat.extendScalars.{uR, uA, v} σ)

/-- Extension of scalars along every map of commutative rings admits the
unbounded total left derived functor, obtained from the displayed pointwise limits. -/
@[stacks 05S9 "existence of derived extension of scalars"]
instance extendScalarsToDerived_hasLeftDerived [Small.{v} R] (σ : R →+* A) :
    (extendScalarsToDerived σ).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ)) :=
  Functor.ModuleCatCellModel.hasLeftDerivedFunctor (ModuleCat.extendScalars.{uR, uA, v} σ)

/-- The unbounded derived extension-of-scalars functor `D(R) ⥤ D(A)`. -/
@[stacks 064M "derived extension of scalars"]
noncomputable abbrev derivedExtensionOfScalars (σ : R →+* A)
    [hasLeftDerived : (extendScalarsToDerived σ).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))] :
    DerivedCategory (ModuleCat.{v, uR} R) ⥤ DerivedCategory (ModuleCat.{max uA v, uA} A) :=
  @Functor.LeftDerived.Homotopy.functor
    (ModuleCat.{v, uR} R) _ _ _ (ModuleCat.{max uA v, uA} A) _ _ _
    (ModuleCat.extendScalars.{uR, uA, v} σ) inferInstance hasLeftDerived

/-- The canonical counit of derived extension of scalars. -/
@[stacks 05S9 "counit of derived extension of scalars"]
noncomputable abbrev derivedExtensionOfScalarsCounit (σ : R →+* A)
    [hasLeftDerived : (extendScalarsToDerived σ).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))] :
    (DerivedCategory.Qh :
      HomotopyCategory (ModuleCat.{v, uR} R) (up ℤ) ⥤ DerivedCategory (ModuleCat.{v, uR} R)) ⋙
        derivedExtensionOfScalars σ (hasLeftDerived := hasLeftDerived) ⟶
      extendScalarsToDerived σ :=
  @Functor.LeftDerived.Homotopy.counit
    (ModuleCat.{v, uR} R) _ _ _ (ModuleCat.{max uA v, uA} A) _ _ _
    (ModuleCat.extendScalars.{uR, uA, v} σ) inferInstance hasLeftDerived

/-- Derived extension of scalars canonically commutes with integer shifts. -/
@[stacks 05SE "derived extension of scalars commutes with shift"]
noncomputable instance derivedExtensionOfScalars_commShift (σ : R →+* A)
    [hasLeftDerived : (extendScalarsToDerived σ).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))]
    [hasPointwiseLeftDerived : (extendScalarsToDerived σ).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))] :
    (derivedExtensionOfScalars σ (hasLeftDerived := hasLeftDerived)).CommShift ℤ :=
  Functor.totalLeftDerived_commShift (extendScalarsToDerived σ)
    (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))
    (DerivedCategory.Qh :
      HomotopyCategory (ModuleCat.{v, uR} R) (up ℤ) ⥤ DerivedCategory (ModuleCat.{v, uR} R))

/-- Derived extension of scalars is an exact functor between triangulated derived categories. -/
@[stacks 05SE "derived extension of scalars is triangulated"]
instance derivedExtensionOfScalars_isTriangulated (σ : R →+* A)
    [hasLeftDerived : (extendScalarsToDerived σ).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))]
    [hasPointwiseLeftDerived : (extendScalarsToDerived σ).HasPointwiseLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))] :
    (derivedExtensionOfScalars σ (hasLeftDerived := hasLeftDerived)).IsTriangulated := sorry

/-- An explicit left-derived model for extension of scalars along `σ`.  The model fixes the
localization to `DerivedCategory.Qh` and the quasi-isomorphisms of the source homotopy category. -/
@[stacks 05SA "explicit derived extension-of-scalars model"]
abbrev DerivedExtensionOfScalarsModel (σ : R →+* A) :=
  Functor.LeftDerived.Model
    (extendScalarsToDerived σ)
    (DerivedCategory.Qh :
      HomotopyCategory (ModuleCat.{v, uR} R) (up ℤ) ⥤
        DerivedCategory (ModuleCat.{v, uR} R))
    (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))

/-- The canonical explicit model whose concrete fields are the derived extension and its counit,
together with the universal property identifying it as a left-derived functor.  The universal
property is mathlib's native right-Kan-extension witness for `totalLeftDerived` and its counit,
so the model stores no separately admitted universal data. -/
@[stacks 05SA "canonical explicit derived extension-of-scalars model"]
noncomputable def derivedExtensionOfScalarsModel (σ : R →+* A)
    [hasLeftDerived : (extendScalarsToDerived σ).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{v, uR} R) (up ℤ))] :
    DerivedExtensionOfScalarsModel σ where
  functor := derivedExtensionOfScalars σ (hasLeftDerived := hasLeftDerived)
  counit := derivedExtensionOfScalarsCounit σ (hasLeftDerived := hasLeftDerived)
  isLeftDerived := inferInstance

variable {σ : R →+* A}

/-- The concrete derived extension functor carried by an explicit model. -/
@[stacks 05SA "derived extension functor from an explicit model"]
noncomputable abbrev derivedExtensionOfScalarsOfModel
    (M : DerivedExtensionOfScalarsModel σ) :
    DerivedCategory (ModuleCat.{v, uR} R) ⥤
      DerivedCategory (ModuleCat.{max uA v, uA} A) :=
  M.functor

/-- The localization counit carried by an explicit derived extension model. -/
@[stacks 05SA "derived extension model counit"]
abbrev derivedExtensionOfScalarsCounitOfModel
    (M : DerivedExtensionOfScalarsModel σ) :=
  M.counit

/-- The universal-property witness carried by an explicit derived extension model. -/
@[stacks 05SA "derived extension model universal property"]
abbrev derivedExtensionOfScalarsIsLeftDerivedOfModel
    (M : DerivedExtensionOfScalarsModel σ) :=
  M.isLeftDerived

end

section Coproducts

-- Normalize the existing module and abelian preadditive presentations in these comparisons.
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]

/-- Assemble null homotopies termwise to prove that a coproduct of K-projective complexes
is K-projective. The preadditive structure is pinned to the one in `IsKProjective`. -/
private theorem coproduct_isKProjective (I : Type v)
    (K : I → CochainComplex (ModuleCat.{v} R) ℤ)
    [∀ i, (K i).IsKProjective] : (∐ K).IsKProjective where
  nonempty_homotopy_zero f hL := by
    refine ⟨@HomotopyCategory.coproductHomotopy (ModuleCat.{v} R) _
      ModuleCat.abelian.toPreadditive ℤ (up ℤ) I inferInstance (Discrete.functor K)
      (colimit.cocone (Discrete.functor K)) (colimit.isColimit _) _ f 0 ?_⟩
    intro i
    letI : ((Discrete.functor K).obj i).IsKProjective := by
      change (K i.as).IsKProjective
      infer_instance
    simpa only [comp_zero] using
      CochainComplex.IsKProjective.homotopyZero
        ((colimit.cocone (Discrete.functor K)).ι.app i ≫ f) hL

/-- The specified cochain counit is invertible on a K-projective input. -/
private theorem cochainCounit_isIso [Small.{v} R] (σ : R →+* A)
    (P : CochainComplex (ModuleCat.{v} R) ℤ) [P.IsKProjective] :
    IsIso ((Functor.LeftDerived.Homotopy.cochainCounit
      (ModuleCat.extendScalars.{uR, uA, v} σ)).app P) := by
  let F := ModuleCat.extendScalars.{uR, uA, v} σ
  have hCounit : IsIso ((Functor.LeftDerived.Homotopy.counit F).app
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (up ℤ)).obj P)) :=
    Functor.ModuleCatCellModel.publicCounit_isIso_at_kProjective F P
  exact ((Functor.isoWhiskerRight
      (DerivedCategory.quotientCompQhIso (ModuleCat.{v} R))
      (Functor.LeftDerived.Homotopy.functor F)).symm.app P ≪≫
    (Functor.associator (HomotopyCategory.quotient (ModuleCat.{v} R) (up ℤ))
      DerivedCategory.Qh (Functor.LeftDerived.Homotopy.functor F)).symm.app P ≪≫
    @asIso _ _ _ _ ((Functor.LeftDerived.Homotopy.counit F).app
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (up ℤ)).obj P)) hCounit ≪≫
    (Functor.Homotopy.cochainIso F).app P).isIso_hom

variable {S T : Type uR} [CommRing S] [CommRing T]

/-- Derived extension of scalars preserves coproducts in every module universe containing
the coefficient rings. Coproducts of the displayed K-projective replacements compute both sides;
the comparison uses only the canonical counit, its proved invertibility on K-projectives, and
ordinary extension of scalars preserving colimits. No derived-adjunction certificate is used. -/
theorem derivedExtensionOfScalars_preservesCoproducts
    (σ : S →+* T) (I : Type (max uR v)) :
    PreservesColimitsOfShape (Discrete I) (derivedExtensionOfScalars.{uR, uR, max uR v} σ) := by
  classical
  let F := ModuleCat.extendScalars.{uR, uR, max uR v} σ
  let H := derivedExtensionOfScalars.{uR, uR, max uR v} σ
  let G := F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q
  let α := Functor.LeftDerived.Homotopy.cochainCounit F
  letI : HasExactColimitsOfShape (Discrete I) (ModuleCat.{max uR v} S) :=
    HasExactColimitsOfShape.domain_of_functor (Discrete I)
      (forget₂ (ModuleCat.{max uR v} S) AddCommGrpCat.{max uR v})
  letI : HasExactColimitsOfShape (Discrete I) (ModuleCat.{max uR v} T) :=
    HasExactColimitsOfShape.domain_of_functor (Discrete I)
      (forget₂ (ModuleCat.{max uR v} T) AddCommGrpCat.{max uR v})
  letI : F.IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{max uR v, uR, uR} σ).isLeftAdjoint
  letI : PreservesColimitsOfShape (Discrete I) (F.mapHomologicalComplex (up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun n ↦
      inferInstanceAs (PreservesColimitsOfShape (Discrete I)
        (HomologicalComplex.eval (ModuleCat.{max uR v} S) (up ℤ) n ⋙ F)))
  letI : ∀ K : I → CochainComplex (ModuleCat.{max uR v} T) ℤ,
      PreservesColimit (Discrete.functor K) DerivedCategory.Q :=
    fun K ↦ DerivedCategory.Coproduct.q_preservesCoproduct_of_exact K
  letI : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.Q (C := ModuleCat.{max uR v} T)) :=
    preservesColimitsOfShape_of_discrete _
  letI : ∀ X : I → DerivedCategory (ModuleCat.{max uR v} S),
      PreservesColimit (Discrete.functor X) H := by
    intro X
    let K₀ : I → CochainComplex (ModuleCat.{max uR v} S) ℤ :=
      fun i ↦ DerivedCategory.Q.objPreimage (X i)
    let K : I → CochainComplex (ModuleCat.{max uR v} S) ℤ :=
      fun i ↦ ModuleCat.CellReplacement.replacement (K₀ i)
    let eK : ∀ i, DerivedCategory.Q.obj (K i) ≅ X i := fun i ↦
      Localization.isoOfHom DerivedCategory.Q
        (HomologicalComplex.quasiIso (ModuleCat.{max uR v} S) (up ℤ))
        (ModuleCat.CellReplacement.augmentation (K₀ i))
        (ModuleCat.CellReplacement.augmentation_quasiIso (K₀ i)) ≪≫
      DerivedCategory.Q.objObjPreimageIso (X i)
    letI : ∀ i, (K i).IsKProjective := fun i ↦
      ModuleCat.CellReplacement.replacement_isKProjective (K₀ i)
    letI : (∐ K).IsKProjective := coproduct_isKProjective I K
    letI : ∀ i, IsIso (α.app (K i)) := fun i ↦ cochainCounit_isIso σ (K i)
    letI : IsIso (α.app (∐ K)) := cochainCounit_isIso σ (∐ K)
    letI : ∀ i : Discrete I,
        IsIso ((Functor.whiskerLeft (Discrete.functor K) α).app i) :=
      fun i ↦ cochainCounit_isIso σ (K i.as)
    letI : IsIso (Functor.whiskerLeft (Discrete.functor K) α) :=
      NatIso.isIso_of_isIso_app _
    let e := asIso (Functor.whiskerLeft (Discrete.functor K) α)
    let c := colimit.cocone (Discrete.functor K)
    let hc := colimit.isColimit (Discrete.functor K)
    have hG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
    have hH : IsColimit ((DerivedCategory.Q ⋙ H).mapCocone c) := by
      apply IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv e _).symm hG)
      refine Cocone.ext (asIso (α.app (∐ K))).symm ?_
      intro i
      change (α.app (K i.as) ≫ G.map (c.ι.app i)) ≫ inv (α.app (∐ K)) = _
      rw [← α.naturality]
      change (H.map (DerivedCategory.Q.map (c.ι.app i)) ≫ α.app (∐ K)) ≫
        inv (α.app (∐ K)) = _
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rfl
    letI : PreservesColimit (Discrete.functor K ⋙ DerivedCategory.Q) H :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves DerivedCategory.Q hc) hH
    exact preservesColimit_of_iso_diagram H
      (show Discrete.functor K ⋙ DerivedCategory.Q ≅ Discrete.functor X from
        Discrete.natIso fun i ↦ eK i.as)
  exact preservesColimitsOfShape_of_discrete _


end Coproducts

end CategoryTheory.ModuleCat

namespace DerivedTensorWithAlgebra

/- Scoped notation for the algebra-specialized derived extension object `K ⊗_R^L A`.
The canonical owner remains `CategoryTheory.ModuleCat.derivedExtensionOfScalars σ` for an
explicit ring homomorphism `σ`. -/
set_option quotPrecheck false in
scoped notation:70 K:70 " ⊗[" R:70 "]^L[" A:70 "]" =>
  (CategoryTheory.ModuleCat.derivedExtensionOfScalars (algebraMap R A)).obj K

end DerivedTensorWithAlgebra
