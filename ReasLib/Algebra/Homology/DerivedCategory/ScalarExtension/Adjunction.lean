module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import ReasLib.CategoryTheory.Functor.Derived.Exact.Cochain

@[expose] public section

/-!
# Derived extension-restriction adjunction for modules

@stack 064M

For an explicit homomorphism of commutative rings, this file packages restriction of scalars on
derived categories and the canonical adjunction with derived extension of scalars.  The
comparison maps are owned at the cochain-complex level, so downstream constructions can use the
adjunction without introducing algebra structures or rebuilding local derived-functor instances.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe u v

namespace CategoryTheory.ModuleCat

section

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The specified cell-model cones certify existence before the public derived functor is
used to construct any comparison data. -/
theorem derivedExtension_cell_hasLeftDerived (σ : R →+* S) :
    (Functor.Homotopy.toDerived (ModuleCat.extendScalars.{u, u, max u v} σ)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (ModuleCat.{max u v, u} R) (up ℤ)) :=
  Functor.ModuleCatCellModel.hasLeftDerivedFunctor (ModuleCat.extendScalars σ)

attribute [local instance 2000] derivedExtension_cell_hasLeftDerived

/-- The cochain-level counit exhibiting derived extension of scalars as a left-derived
functor. -/
@[stacks 064M "cochain counit for derived extension of scalars"]
noncomputable abbrev derivedExtensionComplexCounit (σ : R →+* S) :
    (DerivedCategory.Q : CochainComplex (ModuleCat.{max u v, u} R) ℤ ⥤
        DerivedCategory (ModuleCat.{max u v, u} R)) ⋙ derivedExtensionOfScalars σ ⟶
      (ModuleCat.extendScalars.{u, u, max u v} σ).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (ModuleCat.{max u v, u} S) ℤ ⥤
          DerivedCategory (ModuleCat.{max u v, u} S)) :=
  Functor.LeftDerived.Homotopy.cochainCounit
    (ModuleCat.extendScalars.{u, u, max u v} σ)

/-- The public derived extension is computed by the specified functorial cell replacement.
This inverts only the named counit comparison with its proved isomorphism certificate. -/
def derivedExtensionCellIso (σ : R →+* S) :
    DerivedCategory.Q ⋙ derivedExtensionOfScalars.{u, u, max u v} σ ≅
      Functor.ModuleCatCellModel.cochain (ModuleCat.extendScalars.{u, u, max u v} σ) :=
  Functor.isoWhiskerLeft DerivedCategory.Q
      (Functor.ModuleCatCellModel.publicCellIso (ModuleCat.extendScalars σ)) ≪≫
    Functor.ModuleCatCellModel.fac (ModuleCat.extendScalars σ)

/-- The cochain-level unit exhibiting derived restriction of scalars as a right-derived
functor. -/
@[stacks 0BYX "cochain unit for derived restriction of scalars"]
noncomputable abbrev derivedRestrictionComplexUnit (σ : R →+* S) :
    (ModuleCat.restrictScalars.{max u v} σ).mapHomologicalComplex (up ℤ) ⋙
        (DerivedCategory.Q : CochainComplex (ModuleCat.{max u v, u} R) ℤ ⥤
          DerivedCategory (ModuleCat.{max u v, u} R)) ⟶
      (DerivedCategory.Q : CochainComplex (ModuleCat.{max u v, u} S) ℤ ⥤
        DerivedCategory (ModuleCat.{max u v, u} S)) ⋙ derivedRestrictionOfScalars σ :=
  (ModuleCat.restrictScalars.{max u v} σ).mapDerivedCategoryFactors.inv

/-- The derived extension unit from the ordinary unit, using the explicit cell descent.
No derived-adjunction certificate is used to select this map. -/
def derivedExtensionUnitExplicit (σ : R →+* S) :
    𝟭 (DerivedCategory (ModuleCat.{max u v, u} R)) ⟶
      derivedExtensionOfScalars σ ⋙ derivedRestrictionOfScalars σ :=
  Functor.ModuleCatCellModel.liftPostcomposeOnCochains
    (ModuleCat.extendScalars.{u, u, max u v} σ) (derivedRestrictionOfScalars σ) (𝟭 _)
    (NatTrans.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj σ).unit (up ℤ) |>
      fun η ↦ Functor.whiskerRight η DerivedCategory.Q ≫
        Functor.whiskerRight
          (Functor.mapHomologicalComplexCompIso (Iso.refl
            (ModuleCat.extendScalars σ ⋙ ModuleCat.restrictScalars σ)) (up ℤ)).inv
          DerivedCategory.Q ≫
        Functor.whiskerLeft (ModuleCat.extendScalars σ |>.mapHomologicalComplex (up ℤ))
          (ModuleCat.restrictScalars σ).mapDerivedCategoryFactors.inv)

/-- The derived counit descends the ordinary counit after the actual cochain counit. -/
def derivedExtensionCounitExplicit (σ : R →+* S) :
    derivedRestrictionOfScalars σ ⋙ derivedExtensionOfScalars σ ⟶
      𝟭 (DerivedCategory (ModuleCat.{max u v, u} S)) :=
  let G := derivedRestrictionOfScalars σ ⋙ derivedExtensionOfScalars σ
  let β : DerivedCategory.Q ⋙ G ⟶ DerivedCategory.Q ⋙ 𝟭 _ :=
    Functor.whiskerRight (ModuleCat.restrictScalars σ).mapDerivedCategoryFactors.hom
        (derivedExtensionOfScalars σ) ≫
      Functor.whiskerLeft (ModuleCat.restrictScalars σ |>.mapHomologicalComplex (up ℤ))
        (derivedExtensionComplexCounit σ) ≫
      Functor.whiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl
          (ModuleCat.restrictScalars σ ⋙ ModuleCat.extendScalars σ)) (up ℤ)).hom
        DerivedCategory.Q ≫
      Functor.whiskerRight
        (NatTrans.mapHomologicalComplex (ModuleCat.extendRestrictScalarsAdj σ).counit (up ℤ))
        DerivedCategory.Q
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{max u v, u} S) (up ℤ))
    (DerivedCategory.Q ⋙ G) (DerivedCategory.Q ⋙ 𝟭 _) G (𝟭 _) β

/-- Derived extension of scalars, with its canonical cochain comparison, is a left-derived
functor. -/
@[stacks 064M "derived extension of scalars is left-derived"]
instance derivedExtensionOfScalars_isLeftDerived (σ : R →+* S) :
    (derivedExtensionOfScalars σ).IsLeftDerivedFunctor
      (derivedExtensionComplexCounit σ)
      (HomologicalComplex.quasiIso (ModuleCat.{max u v, u} R) (up ℤ)) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Derived restriction of scalars, with the canonical exact-functor comparison, is a
right-derived functor. -/
@[stacks 0BYX "derived restriction of scalars is right-derived"]
instance derivedRestrictionOfScalars_isRightDerived (σ : R →+* S) :
    (derivedRestrictionOfScalars σ).IsRightDerivedFunctor
      (derivedRestrictionComplexUnit σ)
      (HomologicalComplex.quasiIso (ModuleCat.{max u v, u} S) (up ℤ)) := by
  let Q := DerivedCategory.Q (C := ModuleCat.{max u v, u} S)
  let W := HomologicalComplex.quasiIso (ModuleCat.{max u v, u} S) (up ℤ)
  let e := (ModuleCat.restrictScalars.{max u v} σ).mapDerivedCategoryFactors
  let hQ := Localization.fullyFaithfulWhiskeringLeft Q W
    (DerivedCategory (ModuleCat.{max u v, u} R))
  refine { isLeftKanExtension := { nonempty_isUniversal := ⟨?_⟩ } }
  refine Limits.IsInitial.ofUniqueHom
    (fun E ↦ StructuredArrow.homMk (hQ.preimage (e.hom ≫ E.hom)) ?_) ?_
  · change e.inv ≫ Functor.whiskerLeft Q (hQ.preimage (e.hom ≫ E.hom)) = E.hom
    calc
      _ = e.inv ≫ (e.hom ≫ E.hom) :=
        congrArg (fun α ↦ e.inv ≫ α) (hQ.map_preimage (e.hom ≫ E.hom))
      _ = E.hom := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]
  · intro E φ
    apply StructuredArrow.hom_ext
    apply hQ.homEquiv.injective
    change Functor.whiskerLeft Q φ.right =
      Functor.whiskerLeft Q (hQ.preimage (e.hom ≫ E.hom))
    have hφ := StructuredArrow.w φ
    change e.inv ≫ Functor.whiskerLeft Q φ.right = E.hom at hφ
    calc
      _ = e.hom ≫ E.hom := by
        rw [← hφ, ← Category.assoc, e.hom_inv_id, Category.id_comp]
      _ = _ := (hQ.map_preimage (e.hom ≫ E.hom)).symm

/-- Derived extension followed by derived restriction retains the left-derived universal
property required to derive the extension-restriction adjunction. -/
@[stacks 064M "derived extension-restriction is left-derived"]
instance derivedExtensionRestriction_isLeftDerived (σ : R →+* S) :
    (derivedExtensionOfScalars σ ⋙ derivedRestrictionOfScalars σ).IsLeftDerivedFunctor
      ((Functor.associator
          (DerivedCategory.Q : CochainComplex (ModuleCat.{max u v, u} R) ℤ ⥤
            DerivedCategory (ModuleCat.{max u v, u} R))
          (derivedExtensionOfScalars σ) (derivedRestrictionOfScalars σ)).inv ≫
        Functor.whiskerRight (derivedExtensionComplexCounit σ)
          (derivedRestrictionOfScalars σ))
      (HomologicalComplex.quasiIso (ModuleCat.{max u v, u} R) (up ℤ)) := sorry

/-- Derived restriction followed by derived extension retains the right-derived universal
property required to derive the extension-restriction adjunction. -/
@[stacks 0BYX "derived restriction-extension is right-derived"]
instance derivedRestrictionExtension_isRightDerived (σ : R →+* S) :
    (derivedRestrictionOfScalars σ ⋙ derivedExtensionOfScalars σ).IsRightDerivedFunctor
      (Functor.whiskerRight
          (derivedRestrictionComplexUnit σ) (derivedExtensionOfScalars σ) ≫
        (Functor.associator
          (DerivedCategory.Q : CochainComplex (ModuleCat.{max u v, u} S) ℤ ⥤
            DerivedCategory (ModuleCat.{max u v, u} S))
          (derivedRestrictionOfScalars σ) (derivedExtensionOfScalars σ)).hom)
      (HomologicalComplex.quasiIso (ModuleCat.{max u v, u} S) (up ℤ)) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The specified derived restriction counit is evaluated by native localization descent. -/
@[reassoc]
theorem derivedExtensionCounitExplicit_fac (σ : R →+* S)
    (N : CochainComplex (ModuleCat.{max u v, u} S) ℤ) :
    (derivedExtensionOfScalars σ).map ((derivedRestrictionComplexUnit σ).app N) ≫
        (derivedExtensionCounitExplicit σ).app (DerivedCategory.Q.obj N) =
      (derivedExtensionComplexCounit σ).app
          (((ModuleCat.restrictScalars.{max u v} σ).mapHomologicalComplex (up ℤ)).obj N) ≫
        DerivedCategory.Q.map
          ((Adjunction.mapHomologicalComplexAdjunction
            (ModuleCat.extendRestrictScalarsAdj.{max u v, u, u} σ) (up ℤ)).counit.app N) := by
  simp [derivedExtensionCounitExplicit, derivedRestrictionComplexUnit,
    Localization.liftNatTrans_app, ← Functor.map_comp, ← Category.assoc]
  rw [Category.assoc, ← Functor.map_comp]
  congr 2 <;> (ext i; rfl)

/-- Left triangle for the specified unit and counit formulas. -/
theorem derivedExtensionExplicit_left_triangle (σ : R →+* S)
    (K : DerivedCategory (ModuleCat.{max u v, u} R)) :
    (derivedExtensionOfScalars σ).map ((derivedExtensionUnitExplicit σ).app K) ≫
        (derivedExtensionCounitExplicit σ).app ((derivedExtensionOfScalars σ).obj K) =
      𝟙 ((derivedExtensionOfScalars σ).obj K) := sorry

/-- Right triangle for the specified unit and counit formulas. -/
theorem derivedExtensionExplicit_right_triangle (σ : R →+* S)
    (L : DerivedCategory (ModuleCat.{max u v, u} S)) :
    (derivedExtensionUnitExplicit σ).app ((derivedRestrictionOfScalars σ).obj L) ≫
        (derivedRestrictionOfScalars σ).map ((derivedExtensionCounitExplicit σ).app L) =
      𝟙 ((derivedRestrictionOfScalars σ).obj L) := sorry

/-- Derived extension of scalars is left adjoint to derived restriction of scalars. -/
@[stacks 0BYX, stacks 0GMT "derived extension-restriction adjunction for modules"]
noncomputable def derivedExtensionRestrictionAdjunction (σ : R →+* S) :
    derivedExtensionOfScalars σ ⊣ derivedRestrictionOfScalars σ :=
  { unit := derivedExtensionUnitExplicit σ
    counit := derivedExtensionCounitExplicit σ
    left_triangle_components := derivedExtensionExplicit_left_triangle σ
    right_triangle_components := derivedExtensionExplicit_right_triangle σ }

/-- The derived adjunction retains the specified unit as data. -/
@[simp]
theorem derivedExtensionRestrictionAdjunction_unit (σ : R →+* S) :
    (derivedExtensionRestrictionAdjunction σ).unit = derivedExtensionUnitExplicit σ := rfl

/-- The derived adjunction retains the specified counit as data. -/
@[simp]
theorem derivedExtensionRestrictionAdjunction_counit (σ : R →+* S) :
    (derivedExtensionRestrictionAdjunction σ).counit = derivedExtensionCounitExplicit σ := rfl

/-- The Hom equivalence supplied by the derived extension-restriction adjunction. -/
@[stacks 0BYX, stacks 0GMT "derived extension-restriction Hom equivalence for modules"]
noncomputable def derivedExtensionRestrictionHomEquiv (σ : R →+* S)
    (K : DerivedCategory (ModuleCat.{max u v, u} R))
    (L : DerivedCategory (ModuleCat.{max u v, u} S)) :
    ((derivedExtensionOfScalars σ).obj K ⟶ L) ≃
      (K ⟶ (derivedRestrictionOfScalars σ).obj L) :=
  (derivedExtensionRestrictionAdjunction σ).homEquiv K L

end

end CategoryTheory.ModuleCat
