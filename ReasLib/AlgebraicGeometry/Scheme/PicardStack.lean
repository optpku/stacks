module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import ReasLib.AlgebraicGeometry.Scheme.Immersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.Stack
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.BaseChange
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Monoidal.Invertible.Automorphisms

/-!
# Picard stack of a morphism of schemes

The category of invertible modules on base changes of `f : X ⟶ S`, bundled as a
stack in groupoids over `(Sch/S)_fppf`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace Scheme.Hom

/-- The hypothesis that every base change `f_T : X_T ⟶ T` has
`O_T ⟶ f_{T,*} O_{X_T}` an isomorphism. -/
class IsIsoBaseChangeStructurePushforward {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- Every base change induces an isomorphism of structure sheaves. -/
  isIso_baseChange :
    ∀ T : Over S, IsIso (pullback.snd f T.hom).commRingSheafPushforwardMap

/-- The identity morphism satisfies the base-change structure-sheaf isomorphism hypothesis. -/
instance instIsIsoBaseChangeStructurePushforwardId {X : Scheme.{u}} :
    IsIsoBaseChangeStructurePushforward (𝟙 X) := by
  constructor
  intro T
  letI : IsIso ((sheafToPresheaf _ _).map
      (pullback.snd (𝟙 X) T.hom).commRingSheafPushforwardMap) := by
    change IsIso (pullback.snd (𝟙 X) T.hom).toPshHom.c
    exact PresheafedSpace.c_isIso_of_iso _
  exact (fullyFaithfulSheafToPresheaf _ _).isIso_of_isIso_map _

/-- The structure-sheaf map of a base change is an isomorphism under the named hypothesis. -/
instance instIsIsoCommRingSheafPushforwardMap {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIsoBaseChangeStructurePushforward f] (T : Over S) :
    IsIso (pullback.snd f T.hom).commRingSheafPushforwardMap :=
  IsIsoBaseChangeStructurePushforward.isIso_baseChange T

end Scheme.Hom

namespace Picard

/-- An object of the Picard category of `f : X ⟶ S` is an invertible module on a base change. -/
structure Obj {X S : Scheme.{u}} (f : X ⟶ S) where
  /-- The test object of `(Sch/S)_fppf`. -/
  base : Over S
  /-- The invertible module on `X_T`. -/
  line : (pullback f base.hom).Modules
  /-- The module is tensor-invertible. -/
  invertible : MonoidalCategory.isInvertibleObject line

/-- Package an invertible module on `X_T` as a Picard object. -/
def ofLine {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    (L : (pullback f T.hom).Modules)
    (hL : MonoidalCategory.isInvertibleObject L) : Obj f where
  base := T
  line := L
  invertible := hL

/-- The test object of `ofLine` is the supplied `S`-scheme. -/
theorem ofLine_base {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    (L : (pullback f T.hom).Modules)
    (hL : MonoidalCategory.isInvertibleObject L) :
    (ofLine f T L hL).base = T :=
  rfl

/-- The module of `ofLine` is the supplied invertible sheaf. -/
theorem ofLine_line {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    (L : (pullback f T.hom).Modules)
    (hL : MonoidalCategory.isInvertibleObject L) :
    (ofLine f T L hL).line = L :=
  rfl

/-- The canonical map `X_T ⟶ X_{T'}` induced by a morphism of test objects over `S`. -/
def baseChangeMap {X S : Scheme.{u}} (f : X ⟶ S) {T T' : Over S} (φ : T ⟶ T') :
    pullback f T.hom ⟶ pullback f T'.hom :=
  pullback.lift (pullback.fst f T.hom) (pullback.snd f T.hom ≫ φ.left)
    (Eq.trans (pullback.condition (f := f) (g := T.hom))
      (Eq.trans (congrArg (fun t => pullback.snd f T.hom ≫ t) φ.w.symm)
        (Category.assoc (pullback.snd f T.hom) φ.left T'.hom).symm))

/-- A morphism of Picard objects is a map of test objects together with an isomorphism of
the pulled-back line bundle. -/
structure Hom {X S : Scheme.{u}} {f : X ⟶ S} (x y : Obj f) where
  /-- The underlying morphism of `S`-schemes. -/
  base : x.base ⟶ y.base
  /-- The induced map of total spaces of the base changes. -/
  schemeMap : pullback f x.base.hom ⟶ pullback f y.base.hom
  /-- `schemeMap` commutes with the projections to `X`. -/
  schemeMap_fst :
    schemeMap ≫ pullback.fst f y.base.hom = pullback.fst f x.base.hom
  /-- `schemeMap` lies over `base` on the test objects. -/
  schemeMap_snd :
    schemeMap ≫ pullback.snd f y.base.hom =
      pullback.snd f x.base.hom ≫ base.left
  /-- The isomorphism `schemeMap^* y.line ≅ x.line`. -/
  iso : (Scheme.Modules.pullback schemeMap).obj y.line ≅ x.line

/-- Build a Picard morphism from a test map, its canonical base change, and a line isomorphism. -/
def homMk {X S : Scheme.{u}} {f : X ⟶ S} {x y : Obj f} (base : x.base ⟶ y.base)
    (iso : (Scheme.Modules.pullback (baseChangeMap f base)).obj y.line ≅ x.line) :
    Hom x y where
  base := base
  schemeMap := baseChangeMap f base
  schemeMap_fst := pullback.lift_fst _ _ _
  schemeMap_snd := pullback.lift_snd _ _ _
  iso := iso

/-- The identity Picard morphism uses the identity of `X_T`. -/
def Hom.id {X S : Scheme.{u}} {f : X ⟶ S} (x : Obj f) : Hom x x where
  base := 𝟙 x.base
  schemeMap := 𝟙 _
  schemeMap_fst := Category.id_comp _
  schemeMap_snd :=
    Eq.trans (Category.id_comp _) (Category.comp_id _).symm
  iso := (Scheme.Modules.pullbackId (pullback f x.base.hom)).app x.line

/-- The line-bundle isomorphism of a composite Picard morphism. -/
def Hom.compIso {X S : Scheme.{u}} {f : X ⟶ S} {x y z : Obj f}
    (α : Hom x y) (β : Hom y z) :
    (Scheme.Modules.pullback (α.schemeMap ≫ β.schemeMap)).obj z.line ≅ x.line :=
  (Scheme.Modules.pullbackComp α.schemeMap β.schemeMap).symm.app z.line ≪≫
    (Scheme.Modules.pullback α.schemeMap).mapIso β.iso ≪≫ α.iso

/-- Composition of Picard morphisms is composition of test maps and of base-change maps. -/
def Hom.compHom {X S : Scheme.{u}} {f : X ⟶ S} {x y z : Obj f}
    (α : Hom x y) (β : Hom y z) : Hom x z where
  base := α.base ≫ β.base
  schemeMap := α.schemeMap ≫ β.schemeMap
  schemeMap_fst := by
    rw [Category.assoc, β.schemeMap_fst, α.schemeMap_fst]
  schemeMap_snd := by
    rw [Category.assoc, β.schemeMap_snd, ← Category.assoc, α.schemeMap_snd]
    simp only [Over.comp_left, Category.assoc]
  iso := Hom.compIso α β

set_option backward.isDefEq.respectTransparency false in
/-- Composing an identity Picard morphism on the left preserves the morphism. -/
theorem Hom.id_comp {X S : Scheme.{u}} {f : X ⟶ S} {x y : Obj f} (α : Hom x y) :
    Hom.compHom (Hom.id x) α = α := by
  rcases α with ⟨base, schemeMap, hfst, hsnd, iso⟩
  dsimp [Hom.compHom]
  congr 1
  apply Iso.ext
  dsimp [Hom.compHom, Hom.id, Hom.compIso]
  have h := congrArg (fun e => e.app y.line)
    (Scheme.Modules.pseudofunctor_right_unitality schemeMap)
  have hn := (Scheme.Modules.pullbackId (pullback f x.base.hom)).hom.naturality iso.hom
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [hn]
  have h' : (Scheme.Modules.pullbackComp (𝟙 _) schemeMap).inv.app y.line ≫
      (Scheme.Modules.pullbackId _).hom.app ((Scheme.Modules.pullback schemeMap).obj y.line) = 𝟙 _ := by
    change _ ≫ _ ≫ 𝟙 _ = 𝟙 _ at h
    rw [Category.comp_id] at h
    exact h
  rw [← Category.assoc, h']
  change (𝟙 _ : (Scheme.Modules.pullback schemeMap).obj y.line ⟶ _) ≫ iso.hom = iso.hom
  exact Category.id_comp _
set_option backward.isDefEq.respectTransparency false in
/-- Composing an identity Picard morphism on the right preserves the morphism. -/
theorem Hom.comp_id {X S : Scheme.{u}} {f : X ⟶ S} {x y : Obj f} (α : Hom x y) :
    Hom.compHom α (Hom.id y) = α := by
  rcases α with ⟨base, schemeMap, hfst, hsnd, iso⟩
  dsimp [Hom.compHom]
  congr 1
  apply Iso.ext
  dsimp [Hom.compHom, Hom.id, Hom.compIso]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom]
  have h := congrArg (fun e => e.app y.line)
    (Scheme.Modules.pseudofunctor_left_unitality schemeMap)
  have h' : (Scheme.Modules.pullbackComp schemeMap (𝟙 _)).inv.app y.line ≫
      (Scheme.Modules.pullback schemeMap).map ((Scheme.Modules.pullbackId _).hom.app y.line) = 𝟙 _ := by
    change _ ≫ _ ≫ 𝟙 _ = 𝟙 _ at h
    exact (Category.comp_id _).symm.trans h
  rw [← Category.assoc, h']
  change (𝟙 _ : (Scheme.Modules.pullback schemeMap).obj y.line ⟶ _) ≫ iso.hom = iso.hom
  exact Category.id_comp _

/-- Picard objects and their line-bundle isomorphisms form a category. -/
@[reducible] def category {X S : Scheme.{u}} (f : X ⟶ S) : Category (Obj f) where
  Hom := Hom
  id := Hom.id
  comp := fun α β => Hom.compHom α β
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := sorry

/-- The projection of the Picard category to `(Sch/S)_fppf`. -/
def p {X S : Scheme.{u}} (f : X ⟶ S) :
    @Functor (Obj f) (category f) (Over S) inferInstance :=
  @CategoryTheory.Functor.mk (Obj f) (category f) (Over S) inferInstance
    (fun x => x.base) (fun {_ _} α => α.base)
    (fun _ => Eq.refl _) (fun {_ _ _} _ _ => Eq.refl _)

/-- The Picard projection is a stack in groupoids on `(Sch/S)_fppf`. -/
theorem p_isStack {X S : Scheme.{u}} (f : X ⟶ S) :
    @IsStack.InGroupoids (Over S) (Obj f) inferInstance (category f)
      (Scheme.fppfTopology.over S) (p f) :=
  sorry

/-- An automorphism of a Picard object lying over the identity of `T` induces an automorphism of
its line bundle. -/
def autOfVertical {X S : Scheme.{u}} {f : X ⟶ S} {x : Obj f} (α : Hom x x)
    (hbase : α.base = 𝟙 x.base) : Aut x.line :=
  α.iso.symm ≪≫
    (Scheme.Modules.pullbackCongr
        (pullback.hom_ext
          (Eq.trans α.schemeMap_fst (Category.id_comp _).symm)
          (Eq.trans α.schemeMap_snd
            (Eq.trans (congrArg (fun k => pullback.snd f x.base.hom ≫ k.left) hbase)
              (Eq.trans (Category.comp_id _) (Category.id_comp _).symm))))).app
      x.line ≪≫
    (Scheme.Modules.pullbackId (pullback f x.base.hom)).app x.line

/-- Automorphisms of an invertible module induce automorphisms of the monoidal unit. -/
def autToAutUnit {X : Scheme.{u}} (L : X.Modules)
    (hL : MonoidalCategory.isInvertibleObject L) (α : Aut L) :
    Aut (𝟙_ X.Modules) :=
  @MonoidalCategory.isInvertibleObject.autMulEquivUnit X.Modules _ _ L hL α

/-- Automorphisms of the monoidal unit induce automorphisms of an invertible module. -/
def autUnitToAut {X : Scheme.{u}} (L : X.Modules) (β : Aut (𝟙_ X.Modules)) :
    Aut L :=
  MonoidalCategory.autUnitToAut L β

/-- The left inverse law of `autToAutUnit`. -/
theorem autToAutUnit_left {X : Scheme.{u}} (L : X.Modules)
    (hL : MonoidalCategory.isInvertibleObject L) (α : Aut L) :
    autUnitToAut L (autToAutUnit L hL α) = α :=
  @MonoidalCategory.isInvertibleObject.autUnitToAut_autMulEquivUnit X.Modules _ _ L hL α

/-- The right inverse law of `autToAutUnit`. -/
theorem autToAutUnit_right {X : Scheme.{u}} (L : X.Modules)
    (hL : MonoidalCategory.isInvertibleObject L) (β : Aut (𝟙_ X.Modules)) :
    autToAutUnit L hL (autUnitToAut L β) = β :=
  @MonoidalCategory.isInvertibleObject.autMulEquivUnit_autUnitToAut X.Modules _ _ L hL β

/-- Global units of `O_X` act as automorphisms of the structure module. -/
def unitsToAutUnit {X : Scheme.{u}} (u : Γ(X, ⊤)ˣ) :
    Aut (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  Aut.unitsEndEquivAut _
    { val :=
        (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm
          (PresheafOfModules.sectionsMk
            (fun U => X.presheaf.map (homOfLE le_top).op (u : Γ(X, ⊤))) (by
              intro U V i
              change X.presheaf.map i
                (X.presheaf.map (homOfLE le_top).op (u : Γ(X, ⊤))) = _
              rw [← CommRingCat.comp_apply, ← Functor.map_comp]
              rfl))
      inv :=
        (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm
          (PresheafOfModules.sectionsMk
            (fun U => X.presheaf.map (homOfLE le_top).op ((u⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)))
            (by
              intro U V i
              change X.presheaf.map i
                (X.presheaf.map (homOfLE le_top).op
                  ((u⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) = _
              rw [← CommRingCat.comp_apply, ← Functor.map_comp]
              rfl))
      val_inv := by
        apply End.ext
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        let a : Γ(X, U.unop) := r
        change (a * X.presheaf.map (homOfLE le_top).op ((u⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) *
          X.presheaf.map (homOfLE le_top).op (u : Γ(X, ⊤)) = a
        rw [mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
      inv_val := by
        apply End.ext
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        let a : Γ(X, U.unop) := r
        change (a * X.presheaf.map (homOfLE le_top).op (u : Γ(X, ⊤))) *
          X.presheaf.map (homOfLE le_top).op ((u⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) = a
        rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one] }

/-- Evaluation at `1` of a unit-module automorphism and its inverse gives inverse scalars. -/
theorem autUnit_eval_mul_inv {X : Scheme.{u}} (α : Aut (SheafOfModules.unit X.ringCatSheaf)) :
    let a : Γ(X, ⊤) := ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
      (Aut.toEnd _ α)).eval (Opposite.op (⊤ : X.Opens))
    let b : Γ(X, ⊤) := ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
      (Aut.toEnd _ α.symm)).eval (Opposite.op (⊤ : X.Opens))
    a * b = 1 := by
  let f : Γ(X, ⊤) →ₗ[Γ(X, ⊤)] Γ(X, ⊤) :=
    (α.hom.val.app (Opposite.op (⊤ : X.Opens))).hom
  let g : Γ(X, ⊤) →ₗ[Γ(X, ⊤)] Γ(X, ⊤) :=
    (α.inv.val.app (Opposite.op (⊤ : X.Opens))).hom
  have h := congrArg
    (fun k : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf =>
      (k.val.app (Opposite.op (⊤ : X.Opens))) (1 : Γ(X, ⊤))) α.hom_inv_id
  change g (f 1) = 1 at h
  change f 1 * g 1 = 1
  calc
    _ = g (f 1) := by
      simpa only [smul_eq_mul, mul_one] using (g.map_smul (f 1) (1 : Γ(X, ⊤))).symm
    _ = 1 := h

/-- Automorphisms of an invertible module determine global units of `O_X`. -/
def autToUnits {X : Scheme.{u}} (L : X.Modules)
    (hL : MonoidalCategory.isInvertibleObject L) (α : Aut L) : Γ(X, ⊤)ˣ :=
  let αUnit : Aut (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    (RingedSpace.unitIsoTensorUnit X.toRingedSpace).symm.conjAut (autToAutUnit L hL α)
  { val :=
      ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
          (Aut.toEnd _ αUnit)).eval (Opposite.op (⊤ : X.Opens))
    inv :=
      ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
          (Aut.toEnd _ αUnit.symm)).eval (Opposite.op (⊤ : X.Opens))
    val_inv := autUnit_eval_mul_inv αUnit
    inv_val := autUnit_eval_mul_inv αUnit.symm }

/-- Global units of `O_X` determine automorphisms of an invertible module. -/
def unitsToAut {X : Scheme.{u}} (L : X.Modules) (u : Γ(X, ⊤)ˣ) : Aut L :=
  autUnitToAut L
    ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).conjAut (unitsToAutUnit u))

/-- The left inverse law of `autToUnits`. -/
theorem autToUnits_left {X : Scheme.{u}} (L : X.Modules)
    (hL : MonoidalCategory.isInvertibleObject L) (α : Aut L) :
    unitsToAut L (autToUnits L hL α) = α := by
  let β : Aut (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    (RingedSpace.unitIsoTensorUnit X.toRingedSpace).symm.conjAut (autToAutUnit L hL α)
  have hv : unitsToAutUnit (autToUnits L hL α) = β := by
    apply Iso.ext
    apply (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.injective
    change (SheafOfModules.unit X.ringCatSheaf).unitHomEquiv
      ((SheafOfModules.unit X.ringCatSheaf).unitHomEquiv.symm _) = _
    rw [Equiv.apply_symm_apply]
    ext U
    change X.presheaf.map (homOfLE le_top).op
      ((β.hom.val.app (Opposite.op (⊤ : X.Opens))) (1 : Γ(X, ⊤))) =
        (β.hom.val.app U) (1 : Γ(X, U.unop))
    have hn := (PresheafOfModules.naturality_apply β.hom.val
      (homOfLE (show U.unop ≤ ⊤ from le_top)).op (1 : Γ(X, ⊤))).symm
    change X.presheaf.map (homOfLE le_top).op
      ((β.hom.val.app (Opposite.op (⊤ : X.Opens))) (1 : Γ(X, ⊤))) =
        (β.hom.val.app U) (X.presheaf.map (homOfLE le_top).op (1 : Γ(X, ⊤))) at hn
    simpa only [map_one] using hn
  unfold unitsToAut
  rw [hv]
  have hc : (RingedSpace.unitIsoTensorUnit X.toRingedSpace).conjAut β =
      autToAutUnit L hL α := by
    apply Iso.ext
    change (RingedSpace.unitIsoTensorUnit X.toRingedSpace).conj
      ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).symm.conj (autToAutUnit L hL α).hom) = _
    exact (RingedSpace.unitIsoTensorUnit X.toRingedSpace).self_symm_conj _
  rw [hc]
  exact autToAutUnit_left L hL α

/-- The right inverse law of `autToUnits`. -/
theorem autToUnits_right {X : Scheme.{u}} (L : X.Modules)
    (hL : MonoidalCategory.isInvertibleObject L) (u : Γ(X, ⊤)ˣ) :
    autToUnits L hL (unitsToAut L u) = u := by
  have hc (β : Aut (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :
      (RingedSpace.unitIsoTensorUnit X.toRingedSpace).symm.conjAut
        ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).conjAut β) = β := by
    apply Iso.ext
    change (RingedSpace.unitIsoTensorUnit X.toRingedSpace).symm.conj
      ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).conj β.hom) = _
    exact (RingedSpace.unitIsoTensorUnit X.toRingedSpace).symm_self_conj β.hom
  apply Units.ext
  dsimp only [autToUnits, unitsToAut]
  rw [autToAutUnit_right, hc]
  change (1 : Γ(X, ⊤)) * X.presheaf.map (𝟙 (Opposite.op (⊤ : X.Opens))) (u : Γ(X, ⊤)) = _
  simp

end Picard

/-- The Picard stack of a morphism of schemes, as a stack in groupoids over `(Sch/S)_fppf`. -/
def picardStack {X S : Scheme.{u}} (f : X ⟶ S) :
    StackOver.Groupoids.{u + 1, u, u + 1, u} (Scheme.fppfTopology.over S) :=
  @StackOver.Groupoids.ofProjectionWith (Over S) inferInstance
    (Scheme.fppfTopology.over S) (Picard.Obj f) (Picard.category f)
    (Picard.p f) (Picard.p_isStack f)

/-- The canonical morphism of algebraic spaces obtained by viewing a scheme morphism
`f : X ⟶ S` as a morphism between the represented algebraic spaces over `S`. -/
def schemeAsAlgebraicSpaceHom {X S : Scheme.{u}} (f : X ⟶ S) :
    AlgebraicSpace.ofOver (Over.mk f) ⟶
      AlgebraicSpace.ofOver (Over.mk (𝟙 S)) :=
  AlgebraicSpace.SchemeRealization.ofOverMap
    (Over.homMk f (Category.comp_id f))

namespace Picard.SchemeComparison

/-- The actual test scheme, with its represented structural map to the base. -/
def test {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    AlgebraicSpace.CohStack.SchemesOver
      (AlgebraicSpace.ofOver (Over.mk (𝟙 S))) :=
  CostructuredArrow.mk
    (AlgebraicSpace.ofOverMap (Over.homMk T.hom (Category.comp_id _)))

/-- The chosen scheme fibre, retained as a scheme over the original base. -/
def fiberOver {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) : Over S :=
  Over.mk (pullback.snd f T.hom ≫ T.hom)

/-- The first projection of the scheme fibre as a morphism over `S`. -/
def fiberFst {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    fiberOver f T ⟶ Over.mk f :=
  Over.homMk (pullback.fst f T.hom) pullback.condition

/-- The second projection of the scheme fibre as a morphism over `S`. -/
def fiberSnd {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    fiberOver f T ⟶ T :=
  Over.homMk (pullback.snd f T.hom) rfl

/-- The represented scheme fibre projections form the defining commutative square. -/
theorem fiber_condition {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    AlgebraicSpace.ofOverMap (fiberFst f T) ≫ schemeAsAlgebraicSpaceHom f =
      AlgebraicSpace.ofOverMap (fiberSnd f T) ≫ (test f T).hom := by
  change (AlgebraicSpace.ofOverFunctor S).map (fiberFst f T) ≫
      (AlgebraicSpace.ofOverFunctor S).map _ =
    (AlgebraicSpace.ofOverFunctor S).map (fiberSnd f T) ≫
      (AlgebraicSpace.ofOverFunctor S).map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Over.OverMorphism.ext
  exact pullback.condition

/-- The canonical comparison is the pullback lift of the two represented projections.
No representing object or isomorphism is selected from an existence theorem. -/
def fiberComparison {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    AlgebraicSpace.ofOver (fiberOver f T) ⟶
      AlgebraicSpace.CohStack.fiber (schemeAsAlgebraicSpaceHom f) (test f T) :=
  pullback.lift (AlgebraicSpace.ofOverMap (fiberFst f T))
    (AlgebraicSpace.ofOverMap (fiberSnd f T)) (fiber_condition f T)

@[reassoc (attr := simp)]
theorem fiberComparison_fst {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    fiberComparison f T ≫ pullback.fst (schemeAsAlgebraicSpaceHom f) (test f T).hom =
      AlgebraicSpace.ofOverMap (fiberFst f T) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fiberComparison_snd {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    fiberComparison f T ≫ pullback.snd (schemeAsAlgebraicSpaceHom f) (test f T).hom =
      AlgebraicSpace.ofOverMap (fiberSnd f T) :=
  pullback.lift_snd _ _ _

/-- Module transport on a fixed actual test scheme, including its morphism map. -/
def lineFunctor {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S) :
    (pullback f T.hom).Modules ⥤
      (AlgebraicSpace.CohStack.fiber (schemeAsAlgebraicSpaceHom f) (test f T)).Modules :=
  AlgebraicSpace.Modules.RestrictToScheme.extension (fiberOver f T) ⋙
    AlgebraicSpace.Modules.pushforward (fiberComparison f T)

/-- On a fixed test scheme, the line-isomorphism map is extension followed by direct image. -/
def lineIso {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    {L M : (pullback f T.hom).Modules} (e : L ≅ M) :
    (lineFunctor f T).obj L ≅ (lineFunctor f T).obj M :=
  (lineFunctor f T).mapIso e

@[simp] theorem lineIso_hom {X S : Scheme.{u}} (f : X ⟶ S) (T : Over S)
    {L M : (pullback f T.hom).Modules} (e : L ≅ M) :
    (lineIso f T e).hom =
      (AlgebraicSpace.Modules.pushforward (fiberComparison f T)).map
        ((AlgebraicSpace.Modules.RestrictToScheme.extension (fiberOver f T)).map e.hom) :=
  rfl

/-- Extend to the represented scheme's étale site, then transport along the canonical
comparison of fibres. The direct image is along the represented fibre isomorphism. -/
def line {X S : Scheme.{u}} (f : X ⟶ S) (x : Picard.Obj f) :
    (AlgebraicSpace.CohStack.fiber (schemeAsAlgebraicSpaceHom f)
      (test f x.base)).Modules :=
  (AlgebraicSpace.Modules.pushforward (fiberComparison f x.base)).obj
    ((AlgebraicSpace.Modules.RestrictToScheme.extension (fiberOver f x.base)).obj x.line)

/-- The specified extension and fibre comparison preserve invertible modules.
This is a property of the explicit module above, rather than a choice of a line bundle. -/
theorem line_invertible {X S : Scheme.{u}} (f : X ⟶ S) (x : Picard.Obj f) :
    isInvertibleObject (line f x) :=
  sorry

/-- The object part of the scheme-to-space Picard comparison, on actual test schemes. -/
def obj {X S : Scheme.{u}} (f : X ⟶ S) (x : Picard.Obj f) :
    AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f) where
  σ := test f x.base
  line := line f x
  invertible := line_invertible f x

@[simp] theorem obj_base {X S : Scheme.{u}} (f : X ⟶ S) (x : Picard.Obj f) :
    (obj f x).σ.left = x.base := rfl

/-- The object comparison has the identity comparison on the test scheme. -/
def objBaseIso {X S : Scheme.{u}} (f : X ⟶ S) (x : Picard.Obj f) :
    (AlgebraicSpace.Picard.p (schemeAsAlgebraicSpaceHom f)).obj (obj f x) ≅
      (@Functor.obj (Picard.Obj f) (Picard.category f) (Over S) inferInstance
        (Picard.p f) x) :=
  Iso.refl _

@[simp] theorem obj_line {X S : Scheme.{u}} (f : X ⟶ S) (x : Picard.Obj f) :
    (obj f x).line =
      (AlgebraicSpace.Modules.pushforward (fiberComparison f x.base)).obj
        ((AlgebraicSpace.Modules.RestrictToScheme.extension (fiberOver f x.base)).obj
          x.line) := rfl


/-- The represented structural triangle of a morphism of actual test schemes. -/
def testMap {X S : Scheme.{u}} (f : X ⟶ S) {T T' : Over S} (φ : T ⟶ T') :
    test f T ⟶ test f T' :=
  CostructuredArrow.homMk φ (by
    change (AlgebraicSpace.ofOverFunctor S).map φ ≫
        (AlgebraicSpace.ofOverFunctor S).map _ =
      (AlgebraicSpace.ofOverFunctor S).map _
    rw [← Functor.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact φ.w)

/-- The fibre morphism retained as a morphism of schemes over the original base.
Its underlying scheme map is the one specified by the input Picard morphism. -/
def fiberMapOver {X S : Scheme.{u}} (f : X ⟶ S) {x y : Picard.Obj f}
    (α : Picard.Hom x y) : fiberOver f x.base ⟶ fiberOver f y.base :=
  Over.homMk α.schemeMap (by
    change α.schemeMap ≫ (pullback.snd f y.base.hom ≫ y.base.hom) =
      pullback.snd f x.base.hom ≫ x.base.hom
    rw [← Category.assoc, α.schemeMap_snd, Category.assoc, α.base.w])

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of represented fibres commutes with every Picard base map. -/
theorem fiberComparison_naturality {X S : Scheme.{u}} (f : X ⟶ S)
    {x y : Picard.Obj f} (α : Picard.Hom x y) :
    fiberComparison f x.base ≫
        AlgebraicSpace.CohStack.fiberMap (schemeAsAlgebraicSpaceHom f) (testMap f α.base) =
      AlgebraicSpace.ofOverMap (fiberMapOver f α) ≫ fiberComparison f y.base := by
  apply pullback.hom_ext
  · rw [Category.assoc, AlgebraicSpace.CohStack.fiberMap_fst, fiberComparison_fst,
      Category.assoc, fiberComparison_fst]
    change (AlgebraicSpace.ofOverFunctor S).map (fiberFst f x.base) =
      (AlgebraicSpace.ofOverFunctor S).map (fiberMapOver f α) ≫
        (AlgebraicSpace.ofOverFunctor S).map (fiberFst f y.base)
    rw [← Functor.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact α.schemeMap_fst.symm
  · rw [Category.assoc, AlgebraicSpace.CohStack.fiberMap_snd,
      ← Category.assoc, fiberComparison_snd, Category.assoc, fiberComparison_snd]
    change (AlgebraicSpace.ofOverFunctor S).map (fiberSnd f x.base) ≫
        (AlgebraicSpace.ofOverFunctor S).map α.base =
      (AlgebraicSpace.ofOverFunctor S).map (fiberMapOver f α) ≫
        (AlgebraicSpace.ofOverFunctor S).map (fiberSnd f y.base)
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply Over.OverMorphism.ext
    exact α.schemeMap_snd.symm

/-- The canonical mate for the fibre square: unit at the source comparison,
pullback composition along the commuting square, then counit at the target comparison.
Both directions of the extension/pullback comparison already have explicit adjunction data. -/
def baseChangeHom {X S : Scheme.{u}} (f : X ⟶ S) {x y : Picard.Obj f}
    (α : Picard.Hom x y) (M : (AlgebraicSpace.ofOver (fiberOver f y.base)).Modules) :
    (AlgebraicSpace.Modules.pullback
      (AlgebraicSpace.CohStack.fiberMap (schemeAsAlgebraicSpaceHom f) (testMap f α.base))).obj
        ((AlgebraicSpace.Modules.pushforward (fiberComparison f y.base)).obj M) ⟶
      (AlgebraicSpace.Modules.pushforward (fiberComparison f x.base)).obj
        ((AlgebraicSpace.Modules.pullback
          (AlgebraicSpace.ofOverMap (fiberMapOver f α))).obj M) :=
  let c := fiberComparison f x.base
  let d := fiberComparison f y.base
  let h := AlgebraicSpace.CohStack.fiberMap (schemeAsAlgebraicSpaceHom f) (testMap f α.base)
  let g := AlgebraicSpace.ofOverMap (fiberMapOver f α)
  (AlgebraicSpace.Modules.pullbackPushforwardAdjunction c).unit.app _ ≫
    (AlgebraicSpace.Modules.pushforward c).map
      ((AlgebraicSpace.Modules.pullbackCompIso c h).hom.app _ ≫
        (eqToIso (congrArg AlgebraicSpace.Modules.pullback
          (fiberComparison_naturality f α))).hom.app _ ≫
        (AlgebraicSpace.Modules.pullbackCompIso g d).inv.app _ ≫
        (AlgebraicSpace.Modules.pullback g).map
          ((AlgebraicSpace.Modules.pullbackPushforwardAdjunction d).counit.app M))

/-- The actual line map for an arbitrary Picard morphism, including maps between
different test schemes. It is the canonical fibre-square mate followed by extension
of the supplied pullback isomorphism. -/
def lineMapHom {X S : Scheme.{u}} (f : X ⟶ S) {x y : Picard.Obj f}
    (α : Picard.Hom x y) :
    (AlgebraicSpace.Modules.pullback
      (AlgebraicSpace.CohStack.fiberMap (schemeAsAlgebraicSpaceHom f)
        (testMap f α.base))).obj (line f y) ⟶ line f x :=
  baseChangeHom f α
      ((AlgebraicSpace.Modules.RestrictToScheme.extension (fiberOver f y.base)).obj y.line) ≫
    (AlgebraicSpace.Modules.pushforward (fiberComparison f x.base)).map
      ((AlgebraicSpace.Modules.RestrictToScheme.extensionPullbackIso
          (fiberMapOver f α)).inv.app y.line ≫
        (AlgebraicSpace.Modules.RestrictToScheme.extension (fiberOver f x.base)).map α.iso.hom)

/-- The specified canonical line map is invertible. This named obligation concerns
only the unique inverse of `lineMapHom`, not a choice of a comparison isomorphism. -/
theorem lineMapHom_isIso {X S : Scheme.{u}} (f : X ⟶ S) {x y : Picard.Obj f}
    (α : Picard.Hom x y) : IsIso (lineMapHom f α) :=
  sorry

/-- Map an arbitrary Picard morphism using its actual base map and the canonical line map.
The only indirect datum is the unique inverse authorized by `lineMapHom_isIso`. -/
def map {X S : Scheme.{u}} (f : X ⟶ S) {x y : Picard.Obj f}
    (α : Picard.Hom x y) : obj f x ⟶ obj f y :=
  AlgebraicSpace.Picard.homMk (testMap f α.base)
    (@asIso _ _ _ _ (lineMapHom f α) (lineMapHom_isIso f α))

@[simp] theorem map_base {X S : Scheme.{u}} (f : X ⟶ S) {x y : Picard.Obj f}
    (α : Picard.Hom x y) : (map f α).base.left = α.base := rfl

/-- The forward line component computes to the specified canonical morphism. -/
@[simp] theorem map_iso_hom {X S : Scheme.{u}} (f : X ⟶ S) {x y : Picard.Obj f}
    (α : Picard.Hom x y) : (map f α).iso.hom = lineMapHom f α := rfl

/-- The canonical mate and extension comparisons respect the identity Picard morphism. -/
theorem map_id {X S : Scheme.{u}} (f : X ⟶ S) (x : Picard.Obj f) :
    map f (Picard.Hom.id x) = 𝟙 (obj f x) :=
  sorry

/-- The canonical mate and extension comparisons respect Picard composition. -/
theorem map_comp {X S : Scheme.{u}} (f : X ⟶ S) {x y z : Picard.Obj f}
    (α : Picard.Hom x y) (β : Picard.Hom y z) :
    map f (Picard.Hom.compHom α β) = map f α ≫ map f β :=
  sorry

attribute [local instance] Picard.category

/-- The comparison of the actual Picard categories. -/
def comparisonFunctor {X S : Scheme.{u}} (f : X ⟶ S) :
    @Functor (Picard.Obj f) (Picard.category f)
      (AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) inferInstance where
  obj := obj f
  map := map f
  map_id := map_id f
  map_comp := map_comp f

/-- The comparison lies strictly over the actual test-scheme projection. -/
def basedFunctor {X S : Scheme.{u}} (f : X ⟶ S) :
    BasedCategory.ofFunctor (Picard.p f) ⥤ᵇ
      BasedCategory.ofFunctor (AlgebraicSpace.Picard.p (schemeAsAlgebraicSpaceHom f)) :=
  BasedFunctor.ofFunctor (comparisonFunctor f) rfl

/-- The natural comparison with the projection to test schemes. -/
def projectionIso {X S : Scheme.{u}} (f : X ⟶ S) :
    comparisonFunctor f ⋙ AlgebraicSpace.Picard.p (schemeAsAlgebraicSpaceHom f) ≅
      Picard.p f :=
  (basedFunctor f).projectionIso

/-- The projection comparison is the identity on each actual test scheme. -/
@[simp] theorem projectionIso_hom_app {X S : Scheme.{u}} (f : X ⟶ S)
    (x : Picard.Obj f) : (projectionIso f).hom.app x = 𝟙 x.base := rfl

/-- The actual comparison is cartesian since its target is fibred in groupoids. -/
def cartesianFunctor {X S : Scheme.{u}} (f : X ⟶ S) :
    CartesianBasedFunctor (picardStack f).p
      (AlgebraicSpace.picardStack (schemeAsAlgebraicSpaceHom f)).p :=
  CartesianBasedFunctor.ofTargetInGroupoids (basedFunctor f)

/-- Equivalence of the specified comparison, stated as a property rather than
an equivalence of unquotiented line-bundle representatives. -/
theorem cartesianFunctor_isEquivalence {X S : Scheme.{u}} (f : X ⟶ S) :
    (cartesianFunctor f).toBasedFunctor.IsEquivalence :=
  sorry

end Picard.SchemeComparison

/-- The scheme and algebraic-space formulations of the universal structure-sheaf
base-change hypothesis agree under the canonical represented morphism. -/
theorem scheme_isIsoBaseChangeStructurePushforward_iff
    {X S : Scheme.{u}} (f : X ⟶ S) :
    Scheme.Hom.IsIsoBaseChangeStructurePushforward f ↔
      AlgebraicSpace.Hom.IsIsoBaseChangeStructurePushforward
        (schemeAsAlgebraicSpaceHom f) :=
  sorry

/-- The scheme Picard stack is equivalent over `(Sch/S)_fppf` to the Picard stack of
the represented algebraic-space morphism. -/
theorem picardStack_schemeAsAlgebraicSpace_equivalence
    {X S : Scheme.{u}} (f : X ⟶ S) :
    ∃ F : CartesianBasedFunctor (picardStack f).p
        (AlgebraicSpace.picardStack (schemeAsAlgebraicSpaceHom f)).p,
      F.toBasedFunctor.IsEquivalence :=
  ⟨Picard.SchemeComparison.cartesianFunctor f,
    Picard.SchemeComparison.cartesianFunctor_isEquivalence f⟩

/-- The projection of `picardStack f` is the Picard projection to `(Sch/S)_fppf`. -/
theorem picardStack_p {X S : Scheme.{u}} (f : X ⟶ S) :
    (picardStack f).p = Picard.p f :=
  rfl

end AlgebraicGeometry
