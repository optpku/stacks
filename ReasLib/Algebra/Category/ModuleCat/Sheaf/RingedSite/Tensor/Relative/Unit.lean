module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Relative.Opposite

/-!
# Right regular units for relative tensor products

Tensor with the right regular module is the underlying additive sheaf functor.
Its two quotient maps are multiplication and insertion of `1`, and they lift to
actual sheaf and complex isomorphisms.  The scalar-extension unit comparisons
from the relative tensor owner are also exposed with their generator formulas
and naturality laws.  No quotient representative is selected.
-/

@[expose] public section
open CategoryTheory
open SheafOfModules.RingedSite.Noncommutative
open SheafOfModules.RingedSite.Tensor.Relative
open PresheafOfModules.SameSiteTensorExtension.General

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.Tensor.Relative.ScalarExtension

namespace Unit

section RegularModule

variable (A : RingCat.{w}) (N : ModuleCat.{w} A)

/-- Multiplication `a ⊗ n ↦ unop a • n` out of the right regular module.
The existing balanced tensor-Hom adjunction performs quotient descent. -/
def regularModuleHom :
    AddCommGrpCat.of (Product A Aᵐᵒᵖ N) ⟶ AddCommGrpCat.of N := by
  letI := PointwiseRight.moduleHomModule A N (AddCommGrpCat.of N)
  exact PointwiseRight.moduleUncurry A N (ModuleCat.of Aᵐᵒᵖ Aᵐᵒᵖ) (AddCommGrpCat.of N)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton Aᵐᵒᵖ (N →+ N) (AddMonoidHom.id N)))

@[simp]
theorem regularModuleHom_tmul (a : Aᵐᵒᵖ) (n : N) :
    regularModuleHom A N (tmul A Aᵐᵒᵖ N a n) = a.unop • n := rfl

/-- The unit insertion `n ↦ 1 ⊗ n` is the explicit inverse. -/
def regularModuleInv : AddCommGrpCat.of N ⟶ AddCommGrpCat.of (Product A Aᵐᵒᵖ N) :=
  AddCommGrpCat.ofHom
    (Module.Bimodule.RelativeTensor.tmulRight (R := ℤ) (A := A) (1 : Aᵐᵒᵖ)).toAddMonoidHom

@[simp]
theorem regularModuleInv_apply (n : N) :
    regularModuleInv A N n = tmul A Aᵐᵒᵖ N 1 n := rfl

/-- The relative tensor unit over an arbitrary ring, with explicit maps. -/
def regularModuleIso : AddCommGrpCat.of (Product A Aᵐᵒᵖ N) ≅ AddCommGrpCat.of N where
  hom := regularModuleHom A N
  inv := regularModuleInv A N
  hom_inv_id := by
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro a n
    change tmul A Aᵐᵒᵖ N 1 (a.unop • n) = tmul A Aᵐᵒᵖ N a n
    rw [← balance]
    simp only [smul_eq_mul, mul_one, MulOpposite.op_unop]
  inv_hom_id := by
    ext n
    exact one_smul A n

end RegularModule

section RegularSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w}) (N : LeftModule.{u, v, w, w} R)

/-- The right regular tensor unit before sheafification.  Naturality is exactly
semilinearity of the module restriction maps. -/
def regularPresheafIso :
    presheaf R.obj (SheafOfModules.unit (oppositeSheaf R)).val N.val ≅ N.val.presheaf :=
  NatIso.ofComponents (fun U ↦ regularModuleIso (R.obj.obj U) (N.val.obj U)) (by
    intro U V i
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro a n
    exact (N.val.map_smul i a.unop n).symm)

variable [HasSheafify J AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- The underlying additive sheaf is the relative tensor with the right
regular module.  The final comparison is the actual sheafification counit. -/
def regularSheafIso :
    sheaf R (SheafOfModules.unit (oppositeSheaf R)) N ≅ (SheafOfModules.toSheaf R).obj N :=
  (presheafToSheaf J AddCommGrpCat.{w}).mapIso (regularPresheafIso R N) ≪≫
    (@asIso _ _ _ _
      ((CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}).counit.app
        ((SheafOfModules.toSheaf R).obj N))
      (CategoryTheory.isIso_sheafificationAdjunction_counit (J := J)
        ((SheafOfModules.toSheaf R).obj N)))

set_option backward.isDefEq.respectTransparency false in
theorem regularSheafIso_naturality {N N' : LeftModule.{u, v, w, w} R} (f : N ⟶ N') :
    (tensorLeft R (SheafOfModules.unit (oppositeSheaf R))).map f ≫
        (regularSheafIso R N').hom =
      (regularSheafIso R N).hom ≫ (SheafOfModules.toSheaf R).map f := by
  have h : presheafMap R.obj (𝟙 (SheafOfModules.unit (oppositeSheaf R)).val) f.val ≫
      (regularPresheafIso R N').hom =
      (regularPresheafIso R N).hom ≫ ((SheafOfModules.toSheaf R).map f).hom := by
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    apply hom_ext
    intro a n
    exact ((f.val.app U).hom.map_smul a.unop n).symm
  change (presheafToSheaf J AddCommGrpCat.{w}).map
      (presheafMap R.obj (𝟙 (SheafOfModules.unit (oppositeSheaf R)).val) f.val) ≫
        ((presheafToSheaf J AddCommGrpCat.{w}).map (regularPresheafIso R N').hom ≫
          (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}).counit.app
            ((SheafOfModules.toSheaf R).obj N')) =
    ((presheafToSheaf J AddCommGrpCat.{w}).map (regularPresheafIso R N).hom ≫
      (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}).counit.app
        ((SheafOfModules.toSheaf R).obj N)) ≫ (SheafOfModules.toSheaf R).map f
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_comp, Category.assoc]
  have hc := (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}).counit.naturality
    ((SheafOfModules.toSheaf R).map f)
  change (presheafToSheaf J AddCommGrpCat.{w}).map (((SheafOfModules.toSheaf R).map f).hom) ≫
      (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}).counit.app
        ((SheafOfModules.toSheaf R).obj N') =
    (CategoryTheory.sheafificationAdjunction J AddCommGrpCat.{w}).counit.app
      ((SheafOfModules.toSheaf R).obj N) ≫ (SheafOfModules.toSheaf R).map f at hc
  simpa only [Category.assoc] using congrArg (fun k ↦ (presheafToSheaf J AddCommGrpCat.{w}).map
    (regularPresheafIso R N).hom ≫ k) hc

end RegularSheaf

section RegularComplex

open ComplexShape

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The underlying additive sheaf functor is canonically tensor with the
right regular module. -/
def regularSheafNatIso :
    tensorLeft R (SheafOfModules.unit (oppositeSheaf R)) ≅ SheafOfModules.toSheaf R :=
  NatIso.ofComponents (fun N ↦ regularSheafIso R N) (fun f ↦ regularSheafIso_naturality R f)

/-- A proved finite-colimit certificate for the underlying additive sheaf
functor, supplied by the actual right regular tensor unit. -/
theorem toSheaf_preservesFiniteColimits :
    CategoryTheory.Limits.PreservesFiniteColimits (SheafOfModules.toSheaf.{w} R) := by
  letI := CategoryTheory.Limits.preservesSmallestColimits_of_preservesColimits
    (tensorLeft R (SheafOfModules.unit (oppositeSheaf R)))
  exact CategoryTheory.Limits.preservesFiniteColimits_of_natIso (regularSheafNatIso R)

/-- A module complex is acyclic exactly when its underlying additive sheaf
complex is acyclic.  The exactness certificate comes from the proved unit. -/
theorem acyclic_iff_underlying (K : CochainComplex (LeftModule.{u, v, w, w} R) ℤ) :
    K.Acyclic ↔ (((SheafOfModules.toSheaf R).mapHomologicalComplex (up ℤ)).obj K).Acyclic := by
  letI := toSheaf_preservesFiniteColimits R
  constructor
  · intro h n
    exact (h n).map (SheafOfModules.toSheaf R)
  · intro h n
    exact ((K.sc n).exact_map_iff_of_faithful (SheafOfModules.toSheaf R)).mp (h n)

/-- The actual tensor totalization with the right regular module in degree
zero is the underlying additive sheaf complex. -/
def regularTensorComplexIso (K : CochainComplex (LeftModule.{u, v, w, w} R) ℤ) :
    CellReplacement.tensorComplex
      ((HomologicalComplex.single (RightModule.{u, v, w, w} R) (up ℤ) 0).obj
        (SheafOfModules.unit (oppositeSheaf R))) K ≅
      ((SheafOfModules.toSheaf R).mapHomologicalComplex (up ℤ)).obj K :=
  (HomologicalComplex.mapBifunctorFlipIso _ K
    (CellReplacement.relativeTensorCurried (R := R)) (up ℤ)).symm ≪≫
    CochainComplex.IsKFlatFor.mapBifunctorSingleIso
      (CellReplacement.relativeTensorCurried (R := R)).flip K
      (SheafOfModules.unit (oppositeSheaf R)) ≪≫
    HomologicalComplex.Hom.isoOfComponents (fun n ↦ regularSheafIso R (K.X n)) (by
      intro i j hij
      exact (regularSheafIso_naturality R (K.d i j)).symm)

end RegularComplex

section Presheaves

variable {C : Type u} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ RingCat.{w}} (α : R ⟶ S)
variable (N : RightPresheaf.{u, v, w, max w z} S)
  (M : PresheafOfModules.{max w z} R)

/-- The presheaf-level unit comparison is the explicit quotient comparison. -/
abbrev presheafComparison :
    presheaf R ((ScalarExtension.restrictRightPresheaf α).obj N) M ≅
      presheaf S N ((WithSectionUniverse.functor α).obj M) :=
  ScalarExtension.presheafUnitIso α N M

@[simp]
theorem presheafComparison_hom_tmul (U : Cᵒᵖ) (n : N.obj U) (m : M.obj U) :
    (presheafComparison α N M).hom.app U
        (tmul (R.obj U) (((ScalarExtension.restrictRightPresheaf α).obj N).obj U)
          (M.obj U) n m) =
      tmul (S.obj U) (N.obj U) (moduleObj (α.app U).hom (M.obj U)) n
        (generator (α.app U).hom (M.obj U) m) :=
  ScalarExtension.presheafUnitIso_hom_tmul α N M U n m

theorem presheafComparison_naturality
    {N N' : RightPresheaf.{u, v, w, max w z} S}
    {M M' : PresheafOfModules.{max w z} R} (f : N ⟶ N') (g : M ⟶ M') :
    presheafMap R ((ScalarExtension.restrictRightPresheaf α).map f) g ≫
        (presheafComparison α N' M').hom =
      (presheafComparison α N M).hom ≫
        presheafMap S f ((WithSectionUniverse.functor α).map g) :=
  ScalarExtension.presheafUnitIso_naturality α f g

end Presheaves

section Sheaves

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R S : Sheaf J RingCat.{w}} (α : R ⟶ S)
variable [HasSheafify J AddCommGrpCat.{max w z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
  [(SheafOfModules.restrictScalars.{max w z} α).IsRightAdjoint]

variable (N : RightModule.{u, v, w, max w z} S)
  (M : LeftModule.{u, v, w, max w z} R)

/-- The sheaf-level unit comparison is the composite of the explicit quotient map,
the proved sheafification isomorphism, and the existing adjunction comparison. -/
abbrev sheafComparison :
    sheaf R ((ScalarExtension.rightRestrictScalars α).obj N) M ≅
      sheaf S N ((SheafOfModules.ChangeOfRings.extendScalars α).obj M) :=
  ScalarExtension.sheafUnitIso α N M

theorem sheafComparison_hom_tmul (U : Cᵒᵖ)
    (n : N.val.obj U) (m : M.val.obj U) :
    (sheafComparison α N M).hom.hom.app U
        (sheafTmul R ((ScalarExtension.rightRestrictScalars α).obj N) M U n m) =
      sheafTmul S N ((SheafOfModules.ChangeOfRings.extendScalars α).obj M) U n
        (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction α).unit.app M).val.app U m) :=
  ScalarExtension.sheafUnitIso_hom_tmul α N M U n m

theorem sheafComparison_naturality
    {N N' : RightModule.{u, v, w, max w z} S}
    {M M' : LeftModule.{u, v, w, max w z} R} (f : N ⟶ N') (g : M ⟶ M') :
    (bifunctor R).map (X := ((ScalarExtension.rightRestrictScalars α).obj N, M))
        (Y := ((ScalarExtension.rightRestrictScalars α).obj N', M'))
        ((ScalarExtension.rightRestrictScalars α).map f, g) ≫
        (sheafComparison α N' M').hom =
      (sheafComparison α N M).hom ≫
        (bifunctor S).map (X := (N, (SheafOfModules.ChangeOfRings.extendScalars α).obj M))
          (Y := (N', (SheafOfModules.ChangeOfRings.extendScalars α).obj M'))
          (f, (SheafOfModules.ChangeOfRings.extendScalars α).map g) :=
  ScalarExtension.sheafUnitIso_naturality α f g

end Sheaves

end Unit

section

variable {A B : Type w} [Ring A] [Ring B] (φ : A →+* B)
variable (N : Type (max w z)) [AddCommGroup N] [Module Bᵐᵒᵖ N]
  (M : ModuleCat.{max w z} A)

/-- The canonical balanced tensor comparison, with both maps fixed explicitly. -/
abbrev relativeTensorUnitIso :
    AddCommGrpCat.of (Product B N (moduleObj φ M)) ≅
      AddCommGrpCat.of (Product A (restrictRightModule φ N) M) :=
  moduleIso φ N M

@[simp]
theorem relativeTensorUnitIso_hom_generator (n : N) (m : M) :
    (relativeTensorUnitIso φ N M).hom
        (tmul B N (moduleObj φ M) n (generator φ M m)) =
      tmul A (restrictRightModule φ N) M n m :=
  moduleHom_generator φ N M n m

@[simp]
theorem relativeTensorUnitIso_inv_generator (n : N) (m : M) :
    (relativeTensorUnitIso φ N M).inv
        (tmul A (restrictRightModule φ N) M n m) =
      tmul B N (moduleObj φ M) n (generator φ M m) :=
  moduleInv_tmul φ N M n m

@[simp]
theorem relativeTensorUnitIso_hom_smul_generator (b : B) (n : N) (m : M) :
    (relativeTensorUnitIso φ N M).hom
        (tmul B N (moduleObj φ M) n (b • generator φ M m)) =
      tmul A (restrictRightModule φ N) M (MulOpposite.op b • n) m :=
  moduleHom_smul_generator φ N M b n m

end

end SheafOfModules.RingedSite.Tensor.Relative.ScalarExtension
