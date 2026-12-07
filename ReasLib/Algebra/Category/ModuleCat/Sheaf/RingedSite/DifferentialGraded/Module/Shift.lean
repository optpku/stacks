module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Shift.Induced
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.FunctorCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.DifferentialGraded

/-!
# Shifts of differential graded module sheaves

This leaf constructs the integer shift of a differential graded module sheaf from the canonical
shift of its underlying cochain complex. It then transports the shift to the closed degree-zero
category and to the DG homotopy category.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

-- Local declaration justification (parser boundary): this abbreviates the ambient category of
-- module sheaves and carries no local choice or instance.
local notation "ModO" => ringedSiteModuleCategory J 𝒪

namespace Shift

/-- The integer shift of a differential graded module sheaf. -/
def obj {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) (k : ℤ) : Mod(𝒜, d) where
  toComplex := (CochainComplex.shiftFunctor ModO k).obj M.toComplex
  smul n m :=
    M.smul (n + k) m ≫
      eqToHom (congrArg M.toComplex.X (gradedHom_action_index n m k))
  smul_assoc := by
    intro n m l
    dsimp only [CochainComplex.shiftFunctor]
    simp only [comp_whiskerRight, eqToHom_whiskerRight, Category.assoc]
    rw [← eqToHom_naturality_assoc (fun p ↦ M.smul p l)
      (gradedHom_action_index n m k)]
    simp only [Category.assoc, eqToHom_trans]
    simpa only [Category.assoc, eqToHom_trans] using
      congrArg (fun f ↦ f ≫
        eqToHom (congrArg M.toComplex.X (gradedHom_action_index n (m + l) k)))
        (M.smul_assoc (n + k) m l)
  one_smul := by
    intro n
    dsimp only [CochainComplex.shiftFunctor]
    simpa only [Category.assoc, eqToHom_trans] using M.one_smul (n + k)
  d_smul := by
    intro n m
    have hd :
        eqToHom (congrArg M.toComplex.X (gradedHom_action_index n m k)) ≫
            M.toComplex.d ((n + m) + k) ((n + m + 1) + k) =
          M.toComplex.d ((n + k) + m) ((n + k) + m + 1) ≫
            eqToHom (congrArg M.toComplex.X
              (show (n + k) + m + 1 = (n + m + 1) + k by omega)) := by
      change (M.toComplex.XIsoOfEq (gradedHom_action_index n m k)).hom ≫ _ =
        _ ≫ (M.toComplex.XIsoOfEq (by omega)).hom
      simp only [HomologicalComplex.XIsoOfEq_hom_comp_d,
        HomologicalComplex.d_comp_XIsoOfEq_hom]
    have hi : M.toComplex.d (n + k) ((n + 1) + k) =
        M.toComplex.d (n + k) (n + k + 1) ≫
          eqToHom (congrArg M.toComplex.X
            (show n + k + 1 = (n + 1) + k by omega)) := by
      change _ = _ ≫ (M.toComplex.XIsoOfEq (by omega)).hom
      rw [HomologicalComplex.d_comp_XIsoOfEq_hom]
    letI : MonoidalPreadditive ModO := SheafOfModules.RingedSite.monoidalPreadditive
    have hsmul : ∀ {X Y : ModO} (f : X ⟶ Y),
        (((k.negOnePow : ℤ) • f) ▷ 𝒜.toComplex.X m) =
          (k.negOnePow : ℤ) • (f ▷ 𝒜.toComplex.X m) :=
      fun _ ↦ (tensorRight (𝒜.toComplex.X m)).map_zsmul
    have hs : k.negOnePow * (n + k).negOnePow = n.negOnePow := by
      rw [Int.negOnePow_add, mul_left_comm, Int.units_mul_self, mul_one]
    dsimp only [CochainComplex.shiftFunctor]
    simp only [Units.smul_def, hsmul, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Category.assoc]
    rw [hd, ← Category.assoc (M.smul (n + k) m), M.d_smul, hi]
    simp only [comp_whiskerRight, eqToHom_whiskerRight, Category.assoc,
      Units.smul_def, Preadditive.add_comp, Preadditive.zsmul_comp,
      smul_add, smul_smul]
    rw [← eqToHom_naturality_assoc (fun p ↦ M.smul p m)
      (show n + k + 1 = (n + 1) + k by omega)]
    simp only [Category.assoc, eqToHom_trans, ← Units.val_mul, hs]
    rfl

/-- The underlying complex of a shifted module is the shifted underlying complex. -/
@[simp]
theorem obj_toComplex {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) (k : ℤ) :
    (obj M k).toComplex = (CochainComplex.shiftFunctor ModO k).obj M.toComplex := rfl

/-- The degree-`n` object of a shifted module is the degree-`n + k` object of the original. -/
@[simp]
theorem obj_X {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) (k n : ℤ) :
    (obj M k).toComplex.X n = M.toComplex.X (n + k) := rfl

/-- The differential of a shifted module is the canonical signed shifted differential. -/
@[simp]
theorem obj_d {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) (k i j : ℤ) :
    (obj M k).toComplex.d i j = k.negOnePow • M.toComplex.d (i + k) (j + k) := rfl

/-- The action on a shifted module is the original action followed by degree transport. -/
@[simp]
theorem obj_smul {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) (k n m : ℤ) :
    (obj M k).smul n m =
      M.smul (n + k) m ≫
        eqToHom (congrArg M.toComplex.X (gradedHom_action_index n m k)) := rfl

/-- Shift a differential graded module morphism through the underlying cochain-complex shift. -/
def map {𝒜 : DGA(𝒪)} {M N : Mod(𝒜, d)} (f : M ⟶ N) (k : ℤ) :
    obj M k ⟶ obj N k where
  toCochainMap := (CochainComplex.shiftFunctor ModO k).map f.toCochainMap
  comm := by
    intro n m
    dsimp only [obj, CochainComplex.shiftFunctor]
    rw [Category.assoc,
      ← eqToHom_naturality f.toCochainMap.f (gradedHom_action_index n m k),
      ← Category.assoc, f.comm]
    simp only [Category.assoc]

/-- The underlying cochain map of a shifted module map is the shifted underlying cochain map. -/
@[simp]
theorem map_toCochainMap {𝒜 : DGA(𝒪)} {M N : Mod(𝒜, d)}
    (f : M ⟶ N) (k : ℤ) :
    (map f k).toCochainMap =
      (CochainComplex.shiftFunctor ModO k).map f.toCochainMap := rfl

/-- A shifted module map is evaluated in degree `n` by the original map in degree `n + k`. -/
@[simp]
theorem map_f {𝒜 : DGA(𝒪)} {M N : Mod(𝒜, d)}
    (f : M ⟶ N) (k n : ℤ) :
    (map f k).toCochainMap.f n = f.toCochainMap.f (n + k) := rfl

/-- Shifting by a fixed integer is an endofunctor on differential graded module sheaves. -/
def functor (𝒜 : DGA(𝒪)) (k : ℤ) : Mod(𝒜, d) ⥤ Mod(𝒜, d) where
  obj M := obj M k
  map f := map f k
  map_id M := by
    apply Hom.ext
    exact (CochainComplex.shiftFunctor ModO k).map_id M.toComplex
  map_comp f g := by
    apply Hom.ext
    exact (CochainComplex.shiftFunctor ModO k).map_comp f.toCochainMap g.toCochainMap

/-- The shift functor sends a module to its explicitly constructed shifted module. -/
@[simp]
theorem functor_obj (𝒜 : DGA(𝒪)) (M : Mod(𝒜, d)) (k : ℤ) :
    (functor 𝒜 k).obj M = obj M k := rfl

/-- The shift functor sends a map to its explicitly constructed shifted map. -/
@[simp]
theorem functor_map (𝒜 : DGA(𝒪)) {M N : Mod(𝒜, d)} (f : M ⟶ N) (k : ℤ) :
    (functor 𝒜 k).map f = map f k := rfl

/-- The component identifying the zero shift with the original module. -/
noncomputable def zeroApp {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) : obj M 0 ≅ M where
  hom :=
    { toCochainMap := (CochainComplex.shiftFunctorZero' ModO 0 rfl).hom.app M.toComplex
      comm := by
        intro n m
        change (M.smul (n + 0) m ≫
            eqToHom (congrArg M.toComplex.X (gradedHom_action_index n m 0))) ≫
              eqToHom (congrArg M.toComplex.X (add_zero (n + m))) =
          (eqToHom (congrArg M.toComplex.X (add_zero n)) ▷ 𝒜.toComplex.X m) ≫ M.smul n m
        rw [eqToHom_whiskerRight, ← eqToHom_naturality (fun p ↦ M.smul p m) (add_zero n)]
        simp only [Category.assoc, eqToHom_trans] }
  inv :=
    { toCochainMap := (CochainComplex.shiftFunctorZero' ModO 0 rfl).inv.app M.toComplex
      comm := by
        intro n m
        change M.smul n m ≫ eqToHom (congrArg M.toComplex.X (add_zero (n + m)).symm) =
          (eqToHom (congrArg M.toComplex.X (add_zero n).symm) ▷ 𝒜.toComplex.X m) ≫
            M.smul (n + 0) m ≫
              eqToHom (congrArg M.toComplex.X (gradedHom_action_index n m 0))
        rw [eqToHom_whiskerRight,
          ← eqToHom_naturality_assoc (fun p ↦ M.smul p m) (add_zero n).symm]
        simp only [Category.assoc, eqToHom_trans] }
  hom_inv_id := by
    apply Hom.ext
    exact (CochainComplex.shiftFunctorZero' ModO 0 rfl).hom_inv_id_app M.toComplex
  inv_hom_id := by
    apply Hom.ext
    exact (CochainComplex.shiftFunctorZero' ModO 0 rfl).inv_hom_id_app M.toComplex

/-- The underlying map of the forward zero-shift comparison is the cochain comparison. -/
@[simp]
theorem zeroApp_hom_toCochainMap {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) :
    (zeroApp M).hom.toCochainMap =
      (CochainComplex.shiftFunctorZero' ModO 0 rfl).hom.app M.toComplex := rfl

/-- The underlying map of the inverse zero-shift comparison is the cochain comparison. -/
@[simp]
theorem zeroApp_inv_toCochainMap {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) :
    (zeroApp M).inv.toCochainMap =
      (CochainComplex.shiftFunctorZero' ModO 0 rfl).inv.app M.toComplex := rfl

/-- The zero-shift comparison is natural in the differential graded module. -/
noncomputable def zero (𝒜 : DGA(𝒪)) : functor 𝒜 0 ≅ 𝟭 (Mod(𝒜, d)) :=
  NatIso.ofComponents (fun M ↦ zeroApp M) (fun f ↦ by
    apply Hom.ext
    exact (CochainComplex.shiftFunctorZero' ModO 0 rfl).hom.naturality f.toCochainMap)

/-- The component comparing a shift by `a + b` with successive shifts by `a` and `b`. -/
noncomputable def addApp {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) (a b : ℤ) :
    obj M (a + b) ≅ obj (obj M a) b where
  hom :=
    { toCochainMap :=
        (CochainComplex.shiftFunctorAdd' ModO a b (a + b) rfl).hom.app M.toComplex
      comm := by
        intro n m
        dsimp only [obj]
        simp only [CochainComplex.shiftFunctorAdd'_hom_app_f,
          HomologicalComplex.XIsoOfEq, eqToIso.hom, eqToIso.inv]
        dsimp only [CochainComplex.shiftFunctor]
        simp only [eqToHom_whiskerRight, Category.assoc]
        rw [← eqToHom_naturality_assoc (fun p ↦ M.smul p m)
          (show n + (a + b) = (n + b) + a by omega)]
        simp only [Category.assoc, eqToHom_trans] }
  inv :=
    { toCochainMap :=
        (CochainComplex.shiftFunctorAdd' ModO a b (a + b) rfl).inv.app M.toComplex
      comm := by
        intro n m
        dsimp only [obj]
        simp only [CochainComplex.shiftFunctorAdd'_inv_app_f,
          HomologicalComplex.XIsoOfEq, eqToIso.hom, eqToIso.inv]
        dsimp only [CochainComplex.shiftFunctor]
        simp only [eqToHom_whiskerRight, Category.assoc]
        rw [← eqToHom_naturality_assoc (fun p ↦ M.smul p m)
          (show (n + b) + a = n + (a + b) by omega)]
        simp only [Category.assoc, eqToHom_trans] }
  hom_inv_id := by
    apply Hom.ext
    exact (CochainComplex.shiftFunctorAdd' ModO a b (a + b) rfl).hom_inv_id_app M.toComplex
  inv_hom_id := by
    apply Hom.ext
    exact (CochainComplex.shiftFunctorAdd' ModO a b (a + b) rfl).inv_hom_id_app M.toComplex

/-- The forward additive comparison has the canonical underlying cochain map. -/
@[simp]
theorem addApp_hom_toCochainMap {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) (a b : ℤ) :
    (addApp M a b).hom.toCochainMap =
      (CochainComplex.shiftFunctorAdd' ModO a b (a + b) rfl).hom.app M.toComplex := rfl

/-- The inverse additive comparison has the canonical underlying cochain map. -/
@[simp]
theorem addApp_inv_toCochainMap {𝒜 : DGA(𝒪)} (M : Mod(𝒜, d)) (a b : ℤ) :
    (addApp M a b).inv.toCochainMap =
      (CochainComplex.shiftFunctorAdd' ModO a b (a + b) rfl).inv.app M.toComplex := rfl

/-- The additive shift comparison is natural in the differential graded module. -/
noncomputable def add (𝒜 : DGA(𝒪)) (a b : ℤ) :
    functor 𝒜 (a + b) ≅ functor 𝒜 a ⋙ functor 𝒜 b :=
  NatIso.ofComponents (fun M ↦ addApp M a b) (fun f ↦ by
    apply Hom.ext
    exact (CochainComplex.shiftFunctorAdd' ModO a b (a + b) rfl).hom.naturality
      f.toCochainMap)

set_option backward.isDefEq.respectTransparency false in
/-- Coherent core data for the integer shifts of differential graded module sheaves. -/
noncomputable def core (𝒜 : DGA(𝒪)) : ShiftMkCore (Mod(𝒜, d)) ℤ where
  F := functor 𝒜
  zero := zero 𝒜
  add := add 𝒜
  assoc_hom_app a b c M := by
    apply (forgetToComplex 𝒜).map_injective
    simp only [Functor.map_comp, eqToHom_map]
    ext i : 1
    dsimp only [forgetToComplex, add, addApp, zero, zeroApp, functor, map, obj,
      CochainComplex.shiftFunctor]
    simp only [HomologicalComplex.comp_f, NatIso.ofComponents_hom_app,
      NatIso.ofComponents_inv_app, CochainComplex.shiftFunctorAdd'_hom_app_f,
      CochainComplex.shiftFunctorZero'_inv_app_f, HomologicalComplex.XIsoOfEq,
      eqToIso.hom, eqToIso.inv, HomologicalComplex.eqToHom_f,
      Category.assoc, eqToHom_trans]
  zero_add_hom_app n M := by
    apply (forgetToComplex 𝒜).map_injective
    simp only [Functor.map_comp, eqToHom_map]
    ext i : 1
    dsimp only [forgetToComplex, add, addApp, zero, zeroApp, functor, map, obj,
      CochainComplex.shiftFunctor]
    simp only [HomologicalComplex.comp_f, NatIso.ofComponents_hom_app,
      NatIso.ofComponents_inv_app, CochainComplex.shiftFunctorAdd'_hom_app_f,
      CochainComplex.shiftFunctorZero'_inv_app_f, HomologicalComplex.XIsoOfEq,
      eqToIso.hom, eqToIso.inv, HomologicalComplex.eqToHom_f,
      Category.assoc, eqToHom_trans]
  add_zero_hom_app n M := by
    apply (forgetToComplex 𝒜).map_injective
    simp only [Functor.map_comp, eqToHom_map]
    ext i : 1
    dsimp only [forgetToComplex, add, addApp, zero, zeroApp, functor, map, obj,
      CochainComplex.shiftFunctor]
    simp only [HomologicalComplex.comp_f, NatIso.ofComponents_hom_app,
      NatIso.ofComponents_inv_app, CochainComplex.shiftFunctorAdd'_hom_app_f,
      CochainComplex.shiftFunctorZero'_inv_app_f, HomologicalComplex.XIsoOfEq,
      eqToIso.hom, eqToIso.inv, HomologicalComplex.eqToHom_f,
      Category.assoc, eqToHom_trans]

/-- Differential graded module sheaves carry their canonical integer shift. -/
@[implicit_reducible, stacks 0FS4]
noncomputable instance hasShift (𝒜 : DGA(𝒪)) : HasShift (Mod(𝒜, d)) ℤ :=
  hasShiftMk (Mod(𝒜, d)) ℤ (core 𝒜)

/-- The abstract shift functor is the explicit differential graded module shift functor. -/
theorem shiftFunctor_eq (𝒜 : DGA(𝒪)) (k : ℤ) :
    CategoryTheory.shiftFunctor (Mod(𝒜, d)) k = functor 𝒜 k := rfl

/-- Every integer shift of differential graded modules is additive. -/
instance shiftFunctor_additive (𝒜 : DGA(𝒪)) (k : ℤ) :
    (CategoryTheory.shiftFunctor (Mod(𝒜, d)) k).Additive where
  map_add {X Y f g} := by
    apply Hom.ext
    exact (CochainComplex.shiftFunctor ModO k).map_add (f := f.toCochainMap) (g := g.toCochainMap)

/-- Forgetting the action identifies the shift of a differential graded module with the
canonical shift of its underlying cochain complex. -/
noncomputable def forgetIso (𝒜 : DGA(𝒪)) (k : ℤ) :
    functor 𝒜 k ⋙ forgetToComplex 𝒜 ≅
      forgetToComplex 𝒜 ⋙ CochainComplex.shiftFunctor ModO k :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    change (CochainComplex.shiftFunctor ModO k).map _ ≫ 𝟙 _ =
      𝟙 _ ≫ (CochainComplex.shiftFunctor ModO k).map _
    simp only [Category.comp_id, Category.id_comp]
    rfl)

/-- The comparison between forgetting a shifted module and shifting its underlying complex is
the identity in every component. -/
@[simp]
theorem forgetIso_hom_app (𝒜 : DGA(𝒪)) (M : Mod(𝒜, d)) (k : ℤ) :
    (forgetIso 𝒜 k).hom.app M = 𝟙 ((obj M k).toComplex) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The underlying-complex functor commutes with the canonical integer shifts. -/
noncomputable instance forgetCommShift (𝒜 : DGA(𝒪)) :
    (forgetToComplex 𝒜).CommShift ℤ where
  commShiftIso k := forgetIso 𝒜 k
  commShiftIso_zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    rw [Functor.CommShift.isoZero_hom_app]
    change 𝟙 ((CochainComplex.shiftFunctor ModO 0).obj M.toComplex) =
      (CochainComplex.shiftFunctorZero' ModO 0 rfl).hom.app M.toComplex ≫
        (CategoryTheory.shiftFunctorZero (CochainComplex ModO ℤ) ℤ).inv.app M.toComplex
    rw [← CochainComplex.shiftFunctorZero_eq]
    exact (CategoryTheory.shiftFunctorZero (CochainComplex ModO ℤ) ℤ).hom_inv_id_app
      M.toComplex |>.symm
  commShiftIso_add a b := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    rw [Functor.CommShift.isoAdd_hom_app]
    change 𝟙 ((CochainComplex.shiftFunctor ModO (a + b)).obj M.toComplex) =
      (CochainComplex.shiftFunctorAdd' ModO a b (a + b) rfl).hom.app M.toComplex ≫
        𝟙 ((CochainComplex.shiftFunctor ModO b).obj
          ((CochainComplex.shiftFunctor ModO a).obj M.toComplex)) ≫
        (CochainComplex.shiftFunctor ModO b).map
          (𝟙 ((CochainComplex.shiftFunctor ModO a).obj M.toComplex)) ≫
        (CategoryTheory.shiftFunctorAdd (CochainComplex ModO ℤ) a b).inv.app M.toComplex
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← CochainComplex.shiftFunctorAdd_eq]
    exact ((CategoryTheory.shiftFunctorAdd (CochainComplex ModO ℤ) a b).hom_inv_id_app
      M.toComplex).symm

namespace Comp

/-- The explicit shift functor on the closed degree-zero category. -/
def functor (𝒜 : DGA(𝒪)) (k : ℤ) :
    DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d)) ⥤
      DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d)) where
  obj M := ⟨Shift.obj M.obj k⟩
  map f := homToCompHom (Shift.map (compHomToHom f) k)
  map_id M := (fromComp 𝒜 ⋙ Shift.functor 𝒜 k ⋙ toComp 𝒜).map_id M
  map_comp f g := (fromComp 𝒜 ⋙ Shift.functor 𝒜 k ⋙ toComp 𝒜).map_comp f g

/-- The closed-category shift retains the explicitly shifted underlying module. -/
@[simp]
theorem functor_obj (𝒜 : DGA(𝒪))
    (M : DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d))) (k : ℤ) :
    (functor 𝒜 k).obj M = ⟨Shift.obj M.obj k⟩ := rfl

/-- The closed-category shift maps a representative through the module shift. -/
@[simp]
theorem functor_map (𝒜 : DGA(𝒪))
    {M N : DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d))} (f : M ⟶ N) (k : ℤ) :
    (functor 𝒜 k).map f = homToCompHom (Shift.map (compHomToHom f) k) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence into closed degree-zero maps intertwines the explicit shifts. -/
noncomputable def inducedIso (𝒜 : DGA(𝒪)) (k : ℤ) :
    toComp 𝒜 ⋙ functor 𝒜 k ≅ Shift.functor 𝒜 k ⋙ toComp 𝒜 :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    change homToCompHom (Shift.map (compHomToHom (homToCompHom f)) k) =
      homToCompHom (Shift.map f k)
    apply Subtype.ext
    apply GradedHom.ext
    funext n
    dsimp only [homToCompHom, compHomToHom, Shift.map, CochainComplex.shiftFunctor]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

/-- The closed degree-zero category inherits its integer shift from module maps. -/
@[implicit_reducible]
noncomputable instance hasShift (𝒜 : DGA(𝒪)) :
    HasShift (DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d))) ℤ :=
  HasShift.induced (toComp 𝒜) ℤ (functor 𝒜) (inducedIso 𝒜)

/-- The functor to closed degree-zero maps commutes with the induced integer shifts. -/
noncomputable instance toCompCommShift (𝒜 : DGA(𝒪)) : (toComp 𝒜).CommShift ℤ :=
  Functor.CommShift.ofInduced (toComp 𝒜) ℤ (functor 𝒜) (inducedIso 𝒜)

/-- The abstract closed-category shift is the explicit shift functor. -/
theorem shiftFunctor_eq (𝒜 : DGA(𝒪)) (k : ℤ) :
    CategoryTheory.shiftFunctor
        (DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d))) k =
      functor 𝒜 k := rfl

/-- Every integer shift on the closed degree-zero category is additive. -/
instance shiftFunctor_additive (𝒜 : DGA(𝒪)) (k : ℤ) :
    (CategoryTheory.shiftFunctor
      (DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d))) k).Additive where
  map_add {X Y f g} :=
    (fromComp 𝒜 ⋙ CategoryTheory.shiftFunctor (Mod(𝒜, d)) k ⋙ toComp 𝒜).map_add
      (f := f) (g := g)

end Comp

namespace K

set_option backward.isDefEq.respectTransparency false in
/-- Shifting a closed representative respects DG homotopy. -/
theorem map_sound {𝒜 : DGA(𝒪)} {M N : Mod(𝒜, d)}
    {f g : CompHom M N} (k : ℤ) (h : Homotopic M N f g) :
    (homToCompHom (Shift.map (compHomToHom f) k)).toHomotopyClass =
      (homToCompHom (Shift.map (compHomToHom g) k)).toHomotopyClass := by
  obtain ⟨h, hh⟩ := h
  change f.val - g.val = gradedHomDifferential (-1) h at hh
  letI : MonoidalPreadditive ModO := SheafOfModules.RingedSite.monoidalPreadditive
  let h' : GradedHom 𝒜 (Shift.obj M k) (Shift.obj N k) (-1) :=
    { hom := fun n ↦ (k.negOnePow : ℤ) •
        (h.hom (n + k) ≫ eqToHom (congrArg N.toComplex.X
          (gradedHom_action_index n (-1) k)))
      comm := by
        intro n m
        have hsmul : ∀ {X Y : ModO} (q : X ⟶ Y),
            (((k.negOnePow : ℤ) • q) ▷ 𝒜.toComplex.X m) =
              (k.negOnePow : ℤ) • (q ▷ 𝒜.toComplex.X m) :=
          fun _ ↦ (tensorRight (𝒜.toComplex.X m)).map_zsmul
        dsimp only [Shift.obj, CochainComplex.shiftFunctor]
        simp only [Preadditive.comp_zsmul, hsmul, Preadditive.zsmul_comp,
          Category.assoc, comp_whiskerRight, eqToHom_whiskerRight]
        rw [← eqToHom_naturality_assoc h.hom (gradedHom_action_index n m k)]
        rw [← Category.assoc (M.smul (n + k) m), h.comm]
        simp only [Category.assoc]
        rw [← eqToHom_naturality_assoc (fun p ↦ N.smul p m)
          (gradedHom_action_index n (-1) k)]
        simp only [Category.assoc, eqToHom_trans] }
  apply CompHom.toHomotopyClass_eq_of_homotopic
  refine ⟨h', ?_⟩
  change _ = gradedHomDifferential (-1) h'
  apply GradedHom.ext
  funext n
  have hn := congrArg (fun q : GradedHom 𝒜 M N 0 ↦
    q.hom (n + k) ≫ eqToHom (congrArg N.toComplex.X
      (gradedHom_action_index n 0 k))) hh
  have hi : M.toComplex.d (n + k) ((n + 1) + k) =
      M.toComplex.d (n + k) (n + k + 1) ≫
        eqToHom (congrArg M.toComplex.X
          (show n + k + 1 = (n + 1) + k by omega)) := by
    change _ = _ ≫ (M.toComplex.XIsoOfEq (by omega)).hom
    rw [HomologicalComplex.d_comp_XIsoOfEq_hom]
  have hsub : ∀ {L P : Mod(𝒜, d)} {j : ℤ}
      (a b : GradedHom 𝒜 L P j) (i : ℤ),
      (a - b).hom i = a.hom i - b.hom i := by
    intros
    rfl
  have hd :
      eqToHom (congrArg N.toComplex.X (gradedHom_action_index n (-1) k)) ≫
          N.toComplex.d ((n + -1) + k) ((n + -1 + 1) + k) =
        N.toComplex.d ((n + k) + -1) ((n + k) + -1 + 1) ≫
          eqToHom (congrArg N.toComplex.X
            (show (n + k) + -1 + 1 = (n + -1 + 1) + k by omega)) := by
    change (N.toComplex.XIsoOfEq (gradedHom_action_index n (-1) k)).hom ≫ _ =
      _ ≫ (N.toComplex.XIsoOfEq (by omega)).hom
    simp only [HomologicalComplex.XIsoOfEq_hom_comp_d,
      HomologicalComplex.d_comp_XIsoOfEq_hom]
  simp only [hsub] at hn ⊢
  dsimp only [homToCompHom, compHomToHom, Shift.map, gradedHomDifferential,
    h', Shift.obj, CochainComplex.shiftFunctor] at hn ⊢
  simp only [Units.smul_def, Category.assoc, Preadditive.sub_comp,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, smul_smul,
    eqToHom_trans, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_zsmul] at hn ⊢
  rw [hi]
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc h.hom
    (show n + k + 1 = (n + 1) + k by omega)]
  rw [← Category.assoc (eqToHom (congrArg N.toComplex.X
    (gradedHom_action_index n (-1) k))), hd]
  simpa only [Units.smul_def, Category.assoc, eqToHom_trans,
    Preadditive.sub_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp] using hn

/-- Shift a morphism in the DG homotopy category by shifting a closed representative. -/
def map {𝒜 : DGA(𝒪)}
    {M N : DifferentialGradedCategory.K ℤ (Mod(𝒜, d))} (f : M ⟶ N) (k : ℤ) :
    (⟨Shift.obj M.obj k⟩ : DifferentialGradedCategory.K ℤ (Mod(𝒜, d))) ⟶
      (⟨Shift.obj N.obj k⟩ : DifferentialGradedCategory.K ℤ (Mod(𝒜, d))) :=
  Quotient.lift
    (fun g : CompHom M.obj N.obj ↦
      (homToCompHom (Shift.map (compHomToHom g) k)).toHomotopyClass)
    (fun _ _ h ↦ map_sound k h)
    f

/-- The explicit shift functor on the DG homotopy category. -/
def functor (𝒜 : DGA(𝒪)) (k : ℤ) :
    DifferentialGradedCategory.K ℤ (Mod(𝒜, d)) ⥤
      DifferentialGradedCategory.K ℤ (Mod(𝒜, d)) where
  obj M := ⟨Shift.obj M.obj k⟩
  map f := map f k
  map_id M :=
    congrArg CompHom.toHomotopyClass ((Comp.functor 𝒜 k).map_id ⟨M.obj⟩)
  map_comp {M N P} f g := by
    refine Quotient.inductionOn₂ f g ?_
    intro f g
    exact congrArg CompHom.toHomotopyClass
      ((Comp.functor 𝒜 k).map_comp
        (X := ⟨M.obj⟩) (Y := ⟨N.obj⟩) (Z := ⟨P.obj⟩) f g)

/-- The homotopy-category shift retains the explicitly shifted underlying module. -/
@[simp]
theorem functor_obj (𝒜 : DGA(𝒪))
    (M : DifferentialGradedCategory.K ℤ (Mod(𝒜, d))) (k : ℤ) :
    (functor 𝒜 k).obj M = ⟨Shift.obj M.obj k⟩ := rfl

/-- The homotopy-category shift of a represented map is represented by the shifted map. -/
@[simp]
theorem map_rep (𝒜 : DGA(𝒪)) {M N : Mod(𝒜, d)} (f : CompHom M N) (k : ℤ) :
    map f.toHomotopyClass k =
      (homToCompHom (Shift.map (compHomToHom f) k)).toHomotopyClass := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The quotient functor intertwines the explicit shifts. -/
noncomputable def inducedIso (𝒜 : DGA(𝒪)) (k : ℤ) :
    (DifferentialGradedCategory.Comp.inKFunctor :
        DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d)) ⥤
          DifferentialGradedCategory.K ℤ (Mod(𝒜, d))) ⋙ functor 𝒜 k ≅
      CategoryTheory.shiftFunctor
          (DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d))) k ⋙
        (DifferentialGradedCategory.Comp.inKFunctor :
          DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d)) ⥤
            DifferentialGradedCategory.K ℤ (Mod(𝒜, d))) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl)

/-- The DG homotopy category inherits its integer shift from closed maps. -/
@[implicit_reducible, stacks 0FS7]
noncomputable instance hasShift (𝒜 : DGA(𝒪)) :
    HasShift (DifferentialGradedCategory.K ℤ (Mod(𝒜, d))) ℤ :=
  HasShift.induced
    (DifferentialGradedCategory.Comp.inKFunctor :
      DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d)) ⥤
        DifferentialGradedCategory.K ℤ (Mod(𝒜, d)))
    ℤ (functor 𝒜) (inducedIso 𝒜)

/-- The quotient functor to the DG homotopy category commutes with integer shifts. -/
noncomputable instance inKFunctorCommShift (𝒜 : DGA(𝒪)) :
    (DifferentialGradedCategory.Comp.inKFunctor :
      DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d)) ⥤
        DifferentialGradedCategory.K ℤ (Mod(𝒜, d))).CommShift ℤ :=
  Functor.CommShift.ofInduced
    (DifferentialGradedCategory.Comp.inKFunctor :
      DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d)) ⥤
        DifferentialGradedCategory.K ℤ (Mod(𝒜, d)))
    ℤ (functor 𝒜) (inducedIso 𝒜)

/-- The abstract homotopy-category shift is the explicit quotient shift functor. -/
@[stacks 0FS7]
theorem shiftFunctor_eq (𝒜 : DGA(𝒪)) (k : ℤ) :
    CategoryTheory.shiftFunctor
        (DifferentialGradedCategory.K ℤ (Mod(𝒜, d))) k =
      functor 𝒜 k := rfl

/-- Every integer shift on the DG homotopy category is additive. -/
instance shiftFunctor_additive (𝒜 : DGA(𝒪)) (k : ℤ) :
    (CategoryTheory.shiftFunctor
      (DifferentialGradedCategory.K ℤ (Mod(𝒜, d))) k).Additive where
  map_add {M N f g} := by
    refine Quotient.inductionOn₂ f g ?_
    intro f g
    exact congrArg CompHom.toHomotopyClass
      ((CategoryTheory.shiftFunctor
        (DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d))) k).map_add
        (X := ⟨M.obj⟩) (Y := ⟨N.obj⟩) (f := f) (g := g))

end K

/-- The direct functor from differential graded modules to their DG homotopy category commutes
with the canonical integer shifts. -/
noncomputable instance toKCommShift (𝒜 : DGA(𝒪)) :
    (toK 𝒜).CommShift ℤ :=
  Functor.CommShift.comp (toComp 𝒜)
    (DifferentialGradedCategory.Comp.inKFunctor :
      DifferentialGradedCategory.Comp ℤ (Mod(𝒜, d)) ⥤
        DifferentialGradedCategory.K ℤ (Mod(𝒜, d)))

end Shift

end

end SheafOfModules.RingedSite.DifferentialGradedModule
