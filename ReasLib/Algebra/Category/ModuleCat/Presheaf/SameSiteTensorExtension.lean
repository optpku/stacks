module
public import Mathlib.Algebra.Module.Presentation.Tautological
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings

@[expose] public section
open CategoryTheory
open scoped ChangeOfRings
set_option backward.isDefEq.respectTransparency false

noncomputable section
universe c v w t
/- The canonical pointwise tensor construction with a separate section universe.
The section universe contains the coefficients, as required by the tensor adjunction. -/
namespace PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse
variable {C : Type c} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ CommRingCat.{w}} (α : R ⟶ S)

abbrev ringMap : (R ⋙ forget₂ CommRingCat RingCat) ⟶
    (S ⋙ forget₂ CommRingCat RingCat) :=
  Functor.whiskerRight α (forget₂ CommRingCat RingCat)

theorem square {U V : Cᵒᵖ} (i : U ⟶ V) :
    (α.app V).hom.comp (R.map i).hom = (S.map i).hom.comp (α.app U).hom :=
  congrArg CommRingCat.Hom.hom (α.naturality i)

def restriction (M : PresheafOfModules.{max w t} (R ⋙ forget₂ CommRingCat RingCat))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    (ModuleCat.extendScalars (α.app U).hom).obj (M.obj U) ⟶
      (ModuleCat.restrictScalars (S.map i).hom).obj
        ((ModuleCat.extendScalars (α.app V).hom).obj (M.obj V)) :=
  let target := (ModuleCat.extendScalars (α.app V).hom).obj (M.obj V)
  ((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv _ _).symm
    (M.map i ≫
      (ModuleCat.restrictScalars (R.map i).hom).map
        ((ModuleCat.extendRestrictScalarsAdj (α.app V).hom).unit.app (M.obj V)) ≫
      (ModuleCat.restrictScalarsComp'App (R.map i).hom (α.app V).hom
        ((α.app V).hom.comp (R.map i).hom) rfl target).inv ≫
      (ModuleCat.restrictScalarsCongr (square α i)).hom.app target ≫
      (ModuleCat.restrictScalarsComp'App (α.app U).hom (S.map i).hom
        ((S.map i).hom.comp (α.app U).hom) rfl target).hom)

/-- Restriction sends the tensor generator `1 ⊗ m` to `1 ⊗ res(m)`. -/
@[simp]
theorem restriction_one_tmul
    (M : PresheafOfModules.{max w t} (R ⋙ forget₂ CommRingCat RingCat))
    {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) :
    restriction α M i ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m) =
      (1 : S.obj V) ⊗ₜ[R.obj V, (α.app V).hom] (show M.obj V from M.map i m) := by
  change ((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv _ _
    (restriction α M i)) m = _
  unfold restriction
  rw [Equiv.apply_symm_apply]
  rfl

/-- Restriction sends an arbitrary pure tensor to the tensor of its restrictions. -/
@[simp]
theorem restriction_tmul
    (M : PresheafOfModules.{max w t} (R ⋙ forget₂ CommRingCat RingCat))
    {U V : Cᵒᵖ} (i : U ⟶ V) (r : S.obj U) (m : M.obj U) :
    restriction α M i (r ⊗ₜ[R.obj U, (α.app U).hom] m) =
      (S.map i).hom r ⊗ₜ[R.obj V, (α.app V).hom]
        (show M.obj V from M.map i m) := by
  letI := (α.app U).hom.toAlgebra
  letI := (α.app V).hom.toAlgebra
  calc
    restriction α M i (r ⊗ₜ[R.obj U] m) =
        restriction α M i (r • ((1 : S.obj U) ⊗ₜ[R.obj U] m)) := by
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    _ = r • restriction α M i ((1 : S.obj U) ⊗ₜ[R.obj U] m) :=
      (restriction α M i).hom.map_smul r _
    _ = (S.map i).hom r ⊗ₜ[R.obj V] (show M.obj V from M.map i m) := by
      rw [restriction_one_tmul]
      change (S.map i).hom r • ((1 : S.obj V) ⊗ₜ[R.obj V]
        (show M.obj V from M.map i m)) = _
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]

def obj (M : PresheafOfModules.{max w t} (R ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules.{max w t} (S ⋙ forget₂ CommRingCat RingCat) where
  obj U := (ModuleCat.extendScalars (α.app U).hom).obj (M.obj U)
  map i := restriction α M i
  map_id U := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change restriction α M (𝟙 U)
      ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m) =
        (1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m
    rw [restriction_one_tmul]
    have hm : (show M.obj U from M.map (𝟙 U) m) = m :=
      CategoryTheory.congr_fun (M.map_id U) m
    rw [hm]
  map_comp {U V W} i j := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change restriction α M (i ≫ j)
        ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m) =
      restriction α M j (restriction α M i
        ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m))
    rw [restriction_one_tmul, restriction_one_tmul, restriction_one_tmul]
    exact congrArg (fun k : M.obj W ↦ (1 : S.obj W) ⊗ₜ[R.obj W, (α.app W).hom] k)
      (M.map_comp_apply i j m)

def map {M N : PresheafOfModules.{max w t} (R ⋙ forget₂ CommRingCat RingCat)} (f : M ⟶ N) :
    obj α M ⟶ obj α N where
  app U := (ModuleCat.extendScalars (α.app U).hom).map (f.app U)
  naturality {U V} i := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    change (ModuleCat.extendScalars (α.app V).hom).map (f.app V)
        (restriction α M i ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m)) =
      restriction α N i ((ModuleCat.extendScalars (α.app U).hom).map (f.app U)
        ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m))
    rw [restriction_one_tmul, ModuleCat.ExtendScalars.map_tmul,
      ModuleCat.ExtendScalars.map_tmul, restriction_one_tmul]
    exact congrArg (fun k : N.obj V ↦ (1 : S.obj V) ⊗ₜ[R.obj V, (α.app V).hom] k)
      (naturality_apply f i m)

def functor : PresheafOfModules.{max w t} (R ⋙ forget₂ CommRingCat RingCat) ⥤
    PresheafOfModules.{max w t} (S ⋙ forget₂ CommRingCat RingCat) where
  obj := obj α
  map := map α
  map_id M := by
    apply PresheafOfModules.hom_ext
    intro U
    exact (ModuleCat.extendScalars (α.app U).hom).map_id (M.obj U)
  map_comp f g := by
    apply PresheafOfModules.hom_ext
    intro U
    exact (ModuleCat.extendScalars (α.app U).hom).map_comp (f.app U) (g.app U)

private theorem homEquiv_symm_one_tmul {U : Cᵒᵖ}
    {M : ModuleCat.{max w t} (R.obj U)} {N : ModuleCat.{max w t} (S.obj U)}
    (g : M ⟶ (ModuleCat.restrictScalars (α.app U).hom).obj N) (m : M) :
    ((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv M N).symm g
      ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m) = g m := by
  exact CategoryTheory.congr_fun
    (((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv M N).apply_symm_apply g) m

def homEquiv (M : PresheafOfModules.{max w t} (R ⋙ forget₂ CommRingCat RingCat))
    (N : PresheafOfModules.{max w t} (S ⋙ forget₂ CommRingCat RingCat)) :
    (obj α M ⟶ N) ≃ (M ⟶ (PresheafOfModules.restrictScalars (ringMap α)).obj N) where
  toFun f :=
    { app U := (ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv _ _ (f.app U)
      naturality {U V} i := by
        ext m
        change f.app V
            ((1 : S.obj V) ⊗ₜ[R.obj V, (α.app V).hom] (show M.obj V from M.map i m)) =
          N.map i (f.app U ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m))
        rw [← restriction_one_tmul α M i m]
        exact naturality_apply f i _ }
  invFun f :=
    { app U := ((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv _ _).symm (f.app U)
      naturality {U V} i := by
        apply ModuleCat.ExtendScalars.hom_ext
        intro m
        change ((ModuleCat.extendRestrictScalarsAdj (α.app V).hom).homEquiv _ _).symm
            (f.app V) (restriction α M i
              ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m)) =
          N.map i
            (((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv _ _).symm
              (f.app U) ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m))
        rw [restriction_one_tmul, homEquiv_symm_one_tmul, homEquiv_symm_one_tmul]
        exact naturality_apply f i m }
  left_inv f := by
    apply PresheafOfModules.hom_ext
    intro U
    exact ((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv _ _).symm_apply_apply
      (f.app U)
  right_inv f := by
    apply PresheafOfModules.hom_ext
    intro U
    exact ((ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv _ _).apply_symm_apply
      (f.app U)

def adjunction : functor α ⊣ PresheafOfModules.restrictScalars (ringMap α) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv α
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        apply PresheafOfModules.hom_ext
        intro U
        exact (ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv_naturality_left_symm
          (f.app U) (g.app U)
      homEquiv_naturality_right := by
        intro M N N' f g
        apply PresheafOfModules.hom_ext
        intro U
        exact (ModuleCat.extendRestrictScalarsAdj (α.app U).hom).homEquiv_naturality_right
          (f.app U) (g.app U) }

end PresheafOfModules.SameSiteTensorExtension.WithSectionUniverse

namespace PresheafOfModules.SameSiteTensorExtension
variable {C : Type c} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ CommRingCat.{w}} (α : R ⟶ S)

abbrev ringMap : (R ⋙ forget₂ CommRingCat RingCat) ⟶
    (S ⋙ forget₂ CommRingCat RingCat) :=
  WithSectionUniverse.ringMap α

theorem square {U V : Cᵒᵖ} (i : U ⟶ V) :
    (α.app V).hom.comp (R.map i).hom = (S.map i).hom.comp (α.app U).hom :=
  WithSectionUniverse.square α i

def restriction (M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    (ModuleCat.extendScalars (α.app U).hom).obj (M.obj U) ⟶
      (ModuleCat.restrictScalars (S.map i).hom).obj
        ((ModuleCat.extendScalars (α.app V).hom).obj (M.obj V)) :=
  WithSectionUniverse.restriction α M i

/-- Restriction sends the tensor generator `1 ⊗ m` to `1 ⊗ res(m)`. -/
@[simp]
theorem restriction_one_tmul
    (M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat))
    {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) :
    restriction α M i ((1 : S.obj U) ⊗ₜ[R.obj U, (α.app U).hom] m) =
      (1 : S.obj V) ⊗ₜ[R.obj V, (α.app V).hom] (show M.obj V from M.map i m) :=
  WithSectionUniverse.restriction_one_tmul α M i m

def obj (M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat) :=
  WithSectionUniverse.obj α M

def map {M N : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)} (f : M ⟶ N) :
    obj α M ⟶ obj α N :=
  WithSectionUniverse.map α f

def functor : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat) ⥤
    PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat) :=
  WithSectionUniverse.functor α

def homEquiv (M : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat))
    (N : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat)) :
    (obj α M ⟶ N) ≃ (M ⟶ (PresheafOfModules.restrictScalars (ringMap α)).obj N) :=
  WithSectionUniverse.homEquiv α M N

def adjunction : functor α ⊣ PresheafOfModules.restrictScalars (ringMap α) :=
  WithSectionUniverse.adjunction α

end PresheafOfModules.SameSiteTensorExtension

/-! ## General rings

For left modules, extension along `f : A →+* B` is the free **left**
`B`-module on the elements of `M`, modulo additivity and
`[a • m] = f(a) • [m]`. No commutativity of either ring is used.
The carrier lies in the maximum of the coefficient and section universes.
-/
namespace PresheafOfModules.SameSiteTensorExtension.General

universe a b s
variable {A : Type a} {B : Type b} [Ring A] [Ring B] (f : A →+* B)

/-- The explicit relations for noncommutative scalar extension. -/
def relations (M : ModuleCat.{s} A) : Module.Relations B where
  G := M
  R := Module.Presentation.tautological.R A M
  relation
    | .add m n => Finsupp.single m 1 + Finsupp.single n 1 - Finsupp.single (m + n) 1
    | .smul a m => f a • Finsupp.single m 1 - Finsupp.single (a • m) 1

/-- The actual free-module quotient, without a selected adjoint. -/
def moduleObj (M : ModuleCat.{s} A) : ModuleCat.{max b s} B :=
  ModuleCat.of B (relations f M).Quotient

/-- The canonical generator of the quotient. -/
def generator (M : ModuleCat.{s} A) (m : M) : moduleObj f M :=
  (relations f M).toQuotient (Finsupp.single m 1)

@[simp] theorem generator_add (M : ModuleCat.{s} A) (m n : M) :
    generator f M (m + n) = generator f M m + generator f M n := by
  dsimp only [generator, moduleObj]
  have h := (relations f M).toQuotient_relation (.add m n)
  change (relations f M).toQuotient
    (Finsupp.single m 1 + Finsupp.single n 1 - Finsupp.single (m + n) 1) = 0 at h
  exact (sub_eq_zero.mp (by simpa only [map_sub, map_add] using h)).symm

@[simp] theorem generator_smul (M : ModuleCat.{s} A) (a : A) (m : M) :
    generator f M (a • m) = f a • generator f M m := by
  dsimp only [generator, moduleObj]
  have h := (relations f M).toQuotient_relation (.smul a m)
  change (relations f M).toQuotient
    (f a • Finsupp.single m 1 - Finsupp.single (a • m) 1) = 0 at h
  exact (sub_eq_zero.mp (by simpa only [map_sub, map_smul] using h)).symm

/-- Restriction of a linear map to the canonical generators. -/
def moduleHomTo {M : ModuleCat.{max b s} A} {N : ModuleCat.{max b s} B}
    (g : moduleObj f M ⟶ N) : M ⟶ (ModuleCat.restrictScalars f).obj N :=
  ModuleCat.ofHom (X := M) (Y := (ModuleCat.restrictScalars f).obj N)
    { toFun := fun m => g (generator f M m)
      map_add' := by intro m n; rw [generator_add, map_add]
      map_smul' := by intro a m; change g (generator f M (a • m)) = _
                      rw [generator_smul, map_smul]; rfl }

/-- A restricted-linear map supplies an explicit solution of the defining relations. -/
def moduleSolution {M : ModuleCat.{max b s} A} {N : ModuleCat.{max b s} B}
    (g : M ⟶ (ModuleCat.restrictScalars f).obj N) : (relations f M).Solution N where
  var := g
  linearCombination_var_relation := by
    rintro (_ | _)
    · simp [relations]
    · simp only [relations, map_sub, map_smul, Finsupp.linearCombination_single, one_smul]
      exact sub_eq_zero.mpr rfl

/-- Descent is the quotient recursor applied to the explicit linear combination. -/
def moduleHomFrom {M : ModuleCat.{max b s} A} {N : ModuleCat.{max b s} B}
    (g : M ⟶ (ModuleCat.restrictScalars f).obj N) : moduleObj f M ⟶ N :=
  ModuleCat.ofHom (moduleSolution f g).fromQuotient

@[simp] theorem moduleHomFrom_generator {M : ModuleCat.{max b s} A}
    {N : ModuleCat.{max b s} B} (g : M ⟶ (ModuleCat.restrictScalars f).obj N) (m : M) :
    moduleHomFrom f g (generator f M m) = g m := by
  change (moduleSolution f g).π (Finsupp.single m 1) = _
  simp [moduleSolution]

/-- Maps out of the extension are determined by their values on generators. -/
theorem module_hom_ext {M : ModuleCat.{max b s} A} {N : ModuleCat.{max b s} B}
    {g h : moduleObj f M ⟶ N}
    (he : ∀ m, g (generator f M m) = h (generator f M m)) : g = h :=
  ModuleCat.hom_ext (Module.Relations.Quotient.linearMap_ext he)

/-- Both directions of the noncommutative extension/restriction correspondence. -/
def moduleHomEquiv (M : ModuleCat.{max b s} A) (N : ModuleCat.{max b s} B) :
    (moduleObj f M ⟶ N) ≃ (M ⟶ (ModuleCat.restrictScalars f).obj N) where
  toFun := moduleHomTo f
  invFun := moduleHomFrom f
  left_inv g := by apply module_hom_ext; intro m; exact moduleHomFrom_generator f _ m
  right_inv g := by ext m; exact moduleHomFrom_generator f g m

/-- The extension unit is the generator map. -/
def moduleUnit (M : ModuleCat.{max b s} A) :
    M ⟶ (ModuleCat.restrictScalars f).obj (moduleObj f M) :=
  moduleHomTo f (𝟙 _)

/-- The quotient construction on morphisms. -/
def moduleMap {M N : ModuleCat.{max b s} A} (g : M ⟶ N) :
    moduleObj f M ⟶ moduleObj f N :=
  moduleHomFrom f (g ≫ moduleUnit f N)

@[simp] theorem moduleMap_generator {M N : ModuleCat.{max b s} A} (g : M ⟶ N) (m : M) :
    moduleMap f g (generator f M m) = generator f N (g m) :=
  moduleHomFrom_generator f _ m

/-- Scalar extension along an arbitrary ring homomorphism. -/
def moduleFunctor : ModuleCat.{max b s} A ⥤ ModuleCat.{max b s} B where
  obj := moduleObj f
  map := moduleMap f
  map_id M := by apply module_hom_ext; intro m; simp
  map_comp g h := by apply module_hom_ext; intro m; simp

@[simp] theorem moduleFunctor_map_generator {M N : ModuleCat.{max b s} A}
    (g : M ⟶ N) (m : M) :
    (moduleFunctor f).map g (generator f M m) = generator f N (g m) :=
  moduleMap_generator f g m

/-- The quotient Hom correspondence is natural on both sides. -/
def moduleAdjunction : moduleFunctor f ⊣ ModuleCat.restrictScalars.{max b s} f :=
  Adjunction.mkOfHomEquiv
    { homEquiv := moduleHomEquiv f
      homEquiv_naturality_left_symm := by
        intro M' M N g h
        apply module_hom_ext
        intro m
        change moduleHomFrom f (g ≫ h) (generator f M' m) =
          moduleHomFrom f h (moduleMap f g (generator f M' m))
        rw [moduleMap_generator, moduleHomFrom_generator, moduleHomFrom_generator]
        rfl
      homEquiv_naturality_right := by
        intro M N N' g h
        ext m
        rfl }

end PresheafOfModules.SameSiteTensorExtension.General

namespace PresheafOfModules.SameSiteTensorExtension.General.WithSectionUniverse
variable {C : Type c} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ RingCat.{w}} (α : R ⟶ S)

abbrev ringMap : R ⟶ S := α

theorem square {U V : Cᵒᵖ} (i : U ⟶ V) :
    (α.app V).hom.comp (R.map i).hom = (S.map i).hom.comp (α.app U).hom :=
  congrArg RingCat.Hom.hom (α.naturality i)

def restriction (M : PresheafOfModules.{max w t} R)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    (moduleFunctor (α.app U).hom).obj (M.obj U) ⟶
      (ModuleCat.restrictScalars (S.map i).hom).obj
        ((moduleFunctor (α.app V).hom).obj (M.obj V)) :=
  let target := (moduleFunctor (α.app V).hom).obj (M.obj V)
  ((moduleAdjunction (α.app U).hom).homEquiv _ _).symm
    (M.map i ≫
      (ModuleCat.restrictScalars (R.map i).hom).map
        ((moduleAdjunction (α.app V).hom).unit.app (M.obj V)) ≫
      (ModuleCat.restrictScalarsComp'App (R.map i).hom (α.app V).hom
        ((α.app V).hom.comp (R.map i).hom) rfl target).inv ≫
      (ModuleCat.restrictScalarsCongr (square α i)).hom.app target ≫
      (ModuleCat.restrictScalarsComp'App (α.app U).hom (S.map i).hom
        ((S.map i).hom.comp (α.app U).hom) rfl target).hom)

/-- Restrictions carry each canonical generator to the restricted generator. -/
@[simp]
theorem restriction_generator
    (M : PresheafOfModules.{max w t} R)
    {U V : Cᵒᵖ} (i : U ⟶ V) (m : M.obj U) :
    restriction α M i (generator (α.app U).hom (M.obj U) m) =
      generator (α.app V).hom (M.obj V) (show M.obj V from M.map i m) := by
  change ((moduleAdjunction (α.app U).hom).homEquiv _ _
    (restriction α M i)) m = _
  unfold restriction
  rw [Equiv.apply_symm_apply]
  rfl

def obj (M : PresheafOfModules.{max w t} R) :
    PresheafOfModules.{max w t} S where
  obj U := (moduleFunctor (α.app U).hom).obj (M.obj U)
  map i := restriction α M i
  map_id U := by
    apply module_hom_ext
    intro m
    change restriction α M (𝟙 U)
      (generator (α.app U).hom (M.obj U) m) =
        generator (α.app U).hom (M.obj U) m
    rw [restriction_generator]
    have hm : (show M.obj U from M.map (𝟙 U) m) = m :=
      CategoryTheory.congr_fun (M.map_id U) m
    rw [hm]
  map_comp {U V W} i j := by
    apply module_hom_ext
    intro m
    change restriction α M (i ≫ j)
        (generator (α.app U).hom (M.obj U) m) =
      restriction α M j (restriction α M i
        (generator (α.app U).hom (M.obj U) m))
    rw [restriction_generator, restriction_generator, restriction_generator]
    exact congrArg (fun k : M.obj W ↦ generator (α.app W).hom (M.obj W) k)
      (M.map_comp_apply i j m)

def map {M N : PresheafOfModules.{max w t} R} (f : M ⟶ N) :
    obj α M ⟶ obj α N where
  app U := (moduleFunctor (α.app U).hom).map (f.app U)
  naturality {U V} i := by
    apply module_hom_ext
    intro m
    change (moduleFunctor (α.app V).hom).map (f.app V)
        (restriction α M i (generator (α.app U).hom (M.obj U) m)) =
      restriction α N i ((moduleFunctor (α.app U).hom).map (f.app U)
        (generator (α.app U).hom (M.obj U) m))
    rw [restriction_generator, moduleFunctor_map_generator,
      moduleFunctor_map_generator, restriction_generator]
    exact congrArg (fun k : N.obj V ↦ generator (α.app V).hom (N.obj V) k)
      (naturality_apply f i m)

def functor : PresheafOfModules.{max w t} R ⥤
    PresheafOfModules.{max w t} S where
  obj := obj α
  map := map α
  map_id M := by
    apply PresheafOfModules.hom_ext
    intro U
    exact (moduleFunctor (α.app U).hom).map_id (M.obj U)
  map_comp f g := by
    apply PresheafOfModules.hom_ext
    intro U
    exact (moduleFunctor (α.app U).hom).map_comp (f.app U) (g.app U)

private theorem homEquiv_symm_generator {U : Cᵒᵖ}
    {M : ModuleCat.{max w t} (R.obj U)} {N : ModuleCat.{max w t} (S.obj U)}
    (g : M ⟶ (ModuleCat.restrictScalars (α.app U).hom).obj N) (m : M) :
    ((moduleAdjunction (α.app U).hom).homEquiv M N).symm g
      (generator (α.app U).hom M m) = g m := by
  exact CategoryTheory.congr_fun
    (((moduleAdjunction (α.app U).hom).homEquiv M N).apply_symm_apply g) m

def homEquiv (M : PresheafOfModules.{max w t} R)
    (N : PresheafOfModules.{max w t} S) :
    (obj α M ⟶ N) ≃ (M ⟶ (PresheafOfModules.restrictScalars (ringMap α)).obj N) where
  toFun f :=
    { app U := (moduleAdjunction (α.app U).hom).homEquiv _ _ (f.app U)
      naturality {U V} i := by
        ext m
        change f.app V
            (generator (α.app V).hom (M.obj V) (show M.obj V from M.map i m)) =
          N.map i (f.app U (generator (α.app U).hom (M.obj U) m))
        rw [← restriction_generator α M i m]
        exact naturality_apply f i _ }
  invFun f :=
    { app U := ((moduleAdjunction (α.app U).hom).homEquiv _ _).symm (f.app U)
      naturality {U V} i := by
        apply module_hom_ext
        intro m
        change ((moduleAdjunction (α.app V).hom).homEquiv _ _).symm
            (f.app V) (restriction α M i
              (generator (α.app U).hom (M.obj U) m)) =
          N.map i
            (((moduleAdjunction (α.app U).hom).homEquiv _ _).symm
              (f.app U) (generator (α.app U).hom (M.obj U) m))
        rw [restriction_generator, homEquiv_symm_generator, homEquiv_symm_generator]
        exact naturality_apply f i m }
  left_inv f := by
    apply PresheafOfModules.hom_ext
    intro U
    exact ((moduleAdjunction (α.app U).hom).homEquiv _ _).symm_apply_apply
      (f.app U)
  right_inv f := by
    apply PresheafOfModules.hom_ext
    intro U
    exact ((moduleAdjunction (α.app U).hom).homEquiv _ _).apply_symm_apply
      (f.app U)

def adjunction : functor α ⊣ PresheafOfModules.restrictScalars (ringMap α) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv α
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        apply PresheafOfModules.hom_ext
        intro U
        exact (moduleAdjunction (α.app U).hom).homEquiv_naturality_left_symm
          (f.app U) (g.app U)
      homEquiv_naturality_right := by
        intro M N N' f g
        apply PresheafOfModules.hom_ext
        intro U
        exact (moduleAdjunction (α.app U).hom).homEquiv_naturality_right
          (f.app U) (g.app U) }

end PresheafOfModules.SameSiteTensorExtension.General.WithSectionUniverse
