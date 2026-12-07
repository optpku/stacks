module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Dualizable
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.Exactness

/-!
# Trace of a finite locally free module sheaf

A finite locally free module `E` on a ringed space is dualizable, so evaluation against `dual E`
contracts `Hom(E, E ⊗ F)` onto `F`. Passing to `Ext` along internal Hom, the identity section,
and this sheaf-level contraction yields the generalized trace
`Ext^i(E, E ⊗ F) →+ Ext^i(𝒪_X, F)`.

The finite locally free duality used here is the ringed-space case of
`source/stacks-official-a04446e57ec1/tex/sites-modules.tex`, `example-dual` (Tag 0FNY).
The inverse in `sheaf` is certified by the finite-coordinate exact pairing and its proved
triangles through `finiteFreeExactPairing_tensorIsoIhom_hom_app`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.Abelian
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Trace

variable {X : RingedSpace.{u}}

/-- Internal Hom out of a finite locally free module preserves finite colimits. -/
instance ihom_preservesFiniteColimits (E : X.Modules) [E.IsFiniteLocallyFree] :
    PreservesFiniteColimits (ihom E) := sorry

/-- Evaluation contraction `(E ⊗ F) ⊗ dual E ⟶ F`. -/
def tensorDual (E F : X.Modules) : (E ⊗ F) ⊗ dual E ⟶ F :=
  (β_ (E ⊗ F) (dual E)).hom ≫ (α_ (dual E) E F).inv ≫
    Dual.evaluation E ▷ F ≫ (λ_ F).hom

/-- Sheaf-level generalized trace `Hom(E, E ⊗ F) ⟶ F`. -/
def sheafWithData (E F : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    (ihom E).obj (E ⊗ F) ⟶ F :=
  (((SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing E q).tensorIsoIhom).app
    (E ⊗ F)).inv ≫ tensorDual E F

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
set_option maxRecDepth 3000 in
/-- In the symmetric ringed-space module category, the explicit finite-coordinate
pairing has the canonical tensor/internal-Hom comparison. This is stated here rather than
as a theorem for arbitrary braided categories: the latter statement is false when the
braiding is not symmetric. -/
theorem finiteFreeExactPairing_tensorIsoIhom_hom_app
    (E F : X.Modules) (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    ((SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing E q).tensorIsoIhom).hom.app F =
      Dual.tensorComparison E F := by
  let p := SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing E q
  let H := RightInternalHom.ofBraidedClosed (C := X.Modules)
  apply H.uncurry_injective
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    p.tensorRightAdjunction (H.adj₂.adj E) F
  change H.uncurry ((p.tensorIsoIhom).hom.app F) = _ at h
  rw [h]
  change _ = (RightInternalHom.ofBraidedClosed (C := X.Modules)).uncurry _
  rw [RightInternalHom.ofBraidedClosed.uncurry]
  change (@CategoryTheory.tensorRightHomEquiv _ _ _ (F ⊗ dual E) E (dual E) F p).symm
    (𝟙 (F ⊗ dual E)) = _
  change (𝟙 (F ⊗ dual E) ▷ E) ≫ (α_ F (dual E) E).hom ≫
    F ◁ Dual.evaluation E ≫ (ρ_ F).hom = _
  rw [id_whiskerRight, Category.id_comp]
  have hu : 𝟙_ X.Modules ◁ (unitIsoSelf F).symm.hom ≫
      (ihom.ev (𝟙_ X.Modules)).app F = (λ_ F).hom := by
    have hunit := conjugateEquiv_counit (Adjunction.id (C := X.Modules))
      (ihom.adjunction (𝟙_ X.Modules)) (leftUnitorNatIso X.Modules).hom F
    change 𝟙_ X.Modules ◁ (unitIsoSelf F).symm.hom ≫ (ihom.ev (𝟙_ X.Modules)).app F =
      (λ_ F).hom ≫ 𝟙 F at hunit
    simpa only [Category.comp_id] using hunit
  simp only [Dual.tensorComparison, tensorHom_id,
    BraidedCategory.braiding_naturality_left_assoc, uncurry_natural_left,
    comp_eq, uncurry_curry, compTranspose_eq]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  change (α_ F (dual E) E).hom ≫ F ◁ Dual.evaluation E ≫ (ρ_ F).hom =
    (β_ E (F ⊗ dual E)).inv ≫ E ◁ (β_ F (dual E)).hom ≫
      (α_ E (dual E) F).inv ≫ (ihom.ev E).app (𝟙_ X.Modules) ▷ F ≫
        𝟙_ X.Modules ◁ (unitIsoSelf F).symm.hom ≫ (ihom.ev (𝟙_ X.Modules)).app F
  rw [hu]
  apply (cancel_epi (β_ E (F ⊗ dual E)).hom).1
  simp only [Iso.hom_inv_id_assoc]
  have hb : (β_ (𝟙_ X.Modules) F).hom ≫ (ρ_ F).hom = (λ_ F).hom := by
    rw [braiding_tensorUnit_left]
    simp
  rw [← hb]
  let e : E ⊗ dual E ⟶ 𝟙_ X.Modules := (ihom.ev E).app (𝟙_ X.Modules)
  change (β_ E (F ⊗ dual E)).hom ≫ (α_ F (dual E) E).hom ≫
      F ◁ ((β_ (dual E) E).hom ≫ e) ≫ (ρ_ F).hom =
    E ◁ (β_ F (dual E)).hom ≫ (α_ E (dual E) F).inv ≫
      e ▷ F ≫ (β_ (𝟙_ X.Modules) F).hom ≫ (ρ_ F).hom
  rw [BraidedCategory.braiding_naturality_left_assoc]
  simp only [whiskerLeft_comp, Category.assoc,
    BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom, Iso.inv_hom_id_assoc]
  simp only [← whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
    SymmetricCategory.symmetry_assoc,
    whiskerLeft_id, Category.id_comp]

/-- Finite local freeness makes the fixed tensor/internal-Hom comparison invertible.
Coordinates are eliminated only in this proposition. -/
instance tensorComparison_isIso (E F : X.Modules) [hE : E.IsFiniteLocallyFree] :
    IsIso (Dual.tensorComparison E F) := by
  obtain ⟨q, hfree, hfinite⟩ := hE.exists_data
  letI := hfree
  letI := hfinite
  rw [← finiteFreeExactPairing_tensorIsoIhom_hom_app E F q]
  exact ((SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing E q).tensorIsoIhom.app
    F).isIso_hom

/-- Sheaf-level generalized trace, using the unique inverse of the fixed comparison. -/
def sheaf (E F : X.Modules) [E.IsFiniteLocallyFree] :
    (ihom E).obj (E ⊗ F) ⟶ F :=
  inv (Dual.tensorComparison E (E ⊗ F)) ≫ tensorDual E F

/-- Sheaf-level endomorphism trace `Hom(E, E) ⟶ 𝟙_ X.Modules`. -/
def sheaf_end (E : X.Modules) [E.IsFiniteLocallyFree] :
    (ihom E).obj E ⟶ 𝟙_ X.Modules :=
  (ihom E).map (ρ_ E).inv ≫ sheaf E (𝟙_ X.Modules)

/-- The identity of `E` as a global section of `Hom(E, E)`. -/
def identitySection (E : X.Modules) : 𝟙_ X.Modules ⟶ (ihom E).obj E :=
  curry' (𝟙 E)

/-- The canonical trace agrees with contraction in any finite local coordinates. -/
theorem sheaf_eq_sheafWithData (E F : X.Modules) [E.IsFiniteLocallyFree]
    (q : E.LocalGeneratorsData) [q.IsLocallyFreeData] [q.IsFiniteType] :
    sheaf E F = sheafWithData E F q := by
  apply (cancel_epi (Dual.tensorComparison E (E ⊗ F))).1
  rw [sheaf, IsIso.hom_inv_id_assoc,
    ← finiteFreeExactPairing_tensorIsoIhom_hom_app E (E ⊗ F) q, sheafWithData]
  exact (((SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing E q).tensorIsoIhom.app
    (E ⊗ F)).hom_inv_id_assoc (tensorDual E F)).symm

/-- Coordinate contraction is independent of finite local coordinates. -/
theorem sheaf_independent (E F : X.Modules) (q p : E.LocalGeneratorsData)
    [q.IsLocallyFreeData] [q.IsFiniteType] [p.IsLocallyFreeData] [p.IsFiniteType] :
    sheafWithData E F q = sheafWithData E F p := by
  letI : IsIso (Dual.tensorComparison E (E ⊗ F)) := by
    rw [← finiteFreeExactPairing_tensorIsoIhom_hom_app E (E ⊗ F) q]
    exact ((SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing E q).tensorIsoIhom.app
      (E ⊗ F)).isIso_hom
  apply (cancel_epi (Dual.tensorComparison E (E ⊗ F))).1
  calc
    _ = tensorDual E F := by
      rw [← finiteFreeExactPairing_tensorIsoIhom_hom_app E (E ⊗ F) q, sheafWithData]
      exact ((SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing E q).tensorIsoIhom.app
        (E ⊗ F)).hom_inv_id_assoc (tensorDual E F)
    _ = _ := by
      rw [← finiteFreeExactPairing_tensorIsoIhom_hom_app E (E ⊗ F) p, sheafWithData]
      exact (((SheafOfModules.IsFiniteLocallyFree.finiteFreeExactPairing E p).tensorIsoIhom.app
        (E ⊗ F)).hom_inv_id_assoc (tensorDual E F)).symm

/-- Finite local freeness makes the canonical tensor-to-endomorphism comparison invertible. -/
instance isIso_tensorIhomUnitToEnd (E : X.Modules) [E.IsFiniteLocallyFree] :
    IsIso (tensorIhomUnitToEnd E) := by
  rw [← Dual.tensorComparison_self E]
  infer_instance

/-- The trace is evaluation after the canonical comparison. -/
theorem sheaf_spec (E F : X.Modules) [E.IsFiniteLocallyFree] :
    Dual.tensorComparison E (E ⊗ F) ≫ sheaf E F = tensorDual E F := by
  exact IsIso.hom_inv_id_assoc _ _

/-- The sheaf-level trace is natural in the second module. -/
theorem sheaf_natural (E : X.Modules) [E.IsFiniteLocallyFree]
    {F F' : X.Modules} (φ : F ⟶ F') :
    (ihom E).map (E ◁ φ) ≫ sheaf E F' = sheaf E F ≫ φ := sorry

variable [HasExt X.Modules]

/-- Ext-level generalized trace `Ext^i(E, E ⊗ F) →+ Ext^i(𝒪_X, F)`. -/
def ext (E F : X.Modules) [E.IsFiniteLocallyFree] (i : ℕ) :
    Ext E (E ⊗ F) i →+ Ext (SheafOfModules.unit X.ringCatSheaf) F i :=
  let ihomExt := (ihom E).mapExtAddHom E (E ⊗ F) i
  let preId := (Ext.mk₀ (identitySection E)).precomp ((ihom E).obj (E ⊗ F)) (zero_add i)
  let postTr := (Ext.mk₀ (sheaf E F)).postcomp (𝟙_ X.Modules) (add_zero i)
  let toUnit := (Ext.mk₀ (unitIsoTensorUnit X).hom).precomp F (zero_add i)
  toUnit.comp (postTr.comp (preId.comp ihomExt))

/-- Ext-level endomorphism trace `Ext^i(E, E) →+ Ext^i(𝒪_X, 𝒪_X)`. -/
def ext_end (E : X.Modules) [E.IsFiniteLocallyFree] (i : ℕ) :
    Ext E E i →+ Ext (SheafOfModules.unit X.ringCatSheaf)
      (SheafOfModules.unit X.ringCatSheaf) i :=
  let unitor := (Ext.mk₀ (ρ_ E).inv).postcomp E (add_zero i)
  let tr := ext E (𝟙_ X.Modules) i
  let toUnit :=
    (Ext.mk₀ (unitIsoTensorUnit X).inv).postcomp
      (SheafOfModules.unit X.ringCatSheaf) (add_zero i)
  toUnit.comp (tr.comp unitor)

/-- On morphisms, `ext` is induced by the sheaf-level trace. -/
theorem ext_mk₀ (E F : X.Modules) [E.IsFiniteLocallyFree] (f : E ⟶ E ⊗ F) :
    ext E F 0 (Ext.mk₀ f) =
      Ext.mk₀
        ((unitIsoTensorUnit X).hom ≫ identitySection E ≫ (ihom E).map f ≫ sheaf E F) := sorry

/-- On endomorphisms, `ext_end` is induced by the sheaf-level endomorphism trace. -/
theorem ext_end_mk₀ {X : RingedSpace.{u}} [HasExt X.Modules]
    (E : X.Modules) [E.IsFiniteLocallyFree] (f : E ⟶ E) :
    ext_end E 0 (Ext.mk₀ f) =
      Ext.mk₀
        ((unitIsoTensorUnit X).hom ≫ identitySection E ≫
          (ihom E).map f ≫ sheaf_end E ≫ (unitIsoTensorUnit X).inv) := sorry

end AlgebraicGeometry.RingedSpace.Module.Trace
