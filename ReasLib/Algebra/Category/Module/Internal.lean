module

public import ReasLib.Algebra.Category.Ring.Internal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Internal modules over internal ring objects

This module defines left modules over ring objects in a braided cartesian monoidal category,
their morphisms and bundled category, and their functorial image under braided monoidal functors.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.AddMonObj CategoryTheory.MonObj

noncomputable section

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- A left module object over an internal ring `R` consists of a commutative additive-group
object, a left action of the multiplicative monoid of `R`, and the two distributivity laws. -/
class ModuleObj (R : RingObjCat C) (M : C)
    extends AddGrpObj M, IsCommAddMonObj M, ModObj R.X M where
  /-- Addition of scalars distributes over the action. -/
  add_smul (M) :
    σ[R.X] ▷ M ≫ γ[R.X, M] =
      lift (fst R.X R.X ▷ M ≫ γ[R.X, M])
          (snd R.X R.X ▷ M ≫ γ[R.X, M]) ≫
        σ[M]
  /-- The action of a scalar distributes over addition in the module. -/
  smul_add (M) :
    R.X ◁ σ[M] ≫ γ[R.X, M] =
      lift ((R.X ◁ fst M M) ≫ γ[R.X, M])
          ((R.X ◁ snd M M) ≫ γ[R.X, M]) ≫
        σ[M]

/-- A morphism of internal `R`-modules is both additive and compatible with the left action. -/
class IsModuleHom (R : RingObjCat C) {M N : C}
    [ModuleObj R M] [ModuleObj R N] (f : M ⟶ N) : Prop
    extends IsAddMonHom f, IsModHom R.X f

namespace IsModuleHom

/-- Identity morphisms preserve the internal module structure. -/
theorem id (R : RingObjCat C) (M : C) [ModuleObj R M] :
    IsModuleHom R (𝟙 M) := by
  exact { toIsAddMonHom := inferInstance, toIsModHom := inferInstance }

/-- Composites of internal module morphisms preserve the internal module structure. -/
theorem comp (R : RingObjCat C) {M N P : C}
    [ModuleObj R M] [ModuleObj R N] [ModuleObj R P]
    (f : M ⟶ N) (g : N ⟶ P) [IsModuleHom R f] [IsModuleHom R g] :
    IsModuleHom R (f ≫ g) := by
  exact { toIsAddMonHom := inferInstance, toIsModHom := inferInstance }

attribute [instance] id comp

/-- The inverse of an ambient isomorphism whose forward map is module-linear is module-linear. -/
instance inv (R : RingObjCat C) {M N : C} [ModuleObj R M] [ModuleObj R N]
    (e : M ≅ N) [IsModuleHom R e.hom] : IsModuleHom R e.inv where
  toIsAddMonHom := inferInstance
  toIsModHom := inferInstance

end IsModuleHom

/-- The bundled category of left module objects over an internal ring `R`. -/
abbrev ModuleObjCat (R : RingObjCat C) := Σ X : C, ModuleObj R X

namespace ModuleObjCat

/-- Construct a bundled internal module from its carrier and module structure. -/
def mk {R : RingObjCat C} (X : C) (moduleObj : ModuleObj R X) : ModuleObjCat R :=
  ⟨X, moduleObj⟩

/-- The carrier of a bundled internal module. -/
abbrev X {R : RingObjCat C} (M : ModuleObjCat R) : C := M.1

/-- The internal module structure carried by a bundled internal module. -/
abbrev moduleObj {R : RingObjCat C} (M : ModuleObjCat R) : ModuleObj R M.X := M.2

/-- A bundled morphism of internal left modules. -/
abbrev Hom {R : RingObjCat C} (M N : ModuleObjCat R) :=
  {f : M.X ⟶ N.X //
    @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj f}

namespace Hom

/-- Construct a bundled internal-module morphism from its map and preservation proof. -/
def mk {R : RingObjCat C} {M N : ModuleObjCat R} (hom : M.X ⟶ N.X)
    (isModuleHom : @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj hom) : Hom M N :=
  ⟨hom, isModuleHom⟩

/-- The underlying morphism of a bundled internal-module morphism. -/
abbrev hom {R : RingObjCat C} {M N : ModuleObjCat R} (f : Hom M N) : M.X ⟶ N.X := f.1

/-- The proof that a bundled internal-module morphism preserves module structure. -/
abbrev isModuleHom {R : RingObjCat C} {M N : ModuleObjCat R} (f : Hom M N) :
    @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj f.1 := f.2

end Hom

/-- The identity morphism of a bundled internal module. -/
def id {R : RingObjCat C} (M : ModuleObjCat R) : Hom M M :=
  Hom.mk (𝟙 M.X) (@IsModuleHom.id C _ _ _ R M.X M.moduleObj)

/-- Composition of bundled internal-module morphisms. -/
def comp {R : RingObjCat C} {M N P : ModuleObjCat R}
    (f : Hom M N) (g : Hom N P) : Hom M P :=
  Hom.mk (f.1 ≫ g.1)
    (@IsModuleHom.comp C _ _ _ R M.X N.X P.X M.moduleObj N.moduleObj P.moduleObj
      f.1 g.1 f.2 g.2)

/-- Left identity law for bundled internal-module morphisms. -/
theorem id_comp {R : RingObjCat C} {M N : ModuleObjCat R} (f : Hom M N) :
    comp (id M) f = f := by
  apply Subtype.ext
  exact Category.id_comp f.1

/-- Right identity law for bundled internal-module morphisms. -/
theorem comp_id {R : RingObjCat C} {M N : ModuleObjCat R} (f : Hom M N) :
    comp f (id N) = f := by
  apply Subtype.ext
  exact Category.comp_id f.1

/-- Associativity of composition for bundled internal-module morphisms. -/
theorem assoc {R : RingObjCat C} {L M N P : ModuleObjCat R}
    (f : Hom L M) (g : Hom M N) (h : Hom N P) :
    comp (comp f g) h = comp f (comp g h) := by
  apply Subtype.ext
  exact Category.assoc f.1 g.1 h.1

/-- Internal left modules over `R` form a category. -/
instance category (R : RingObjCat C) : Category (ModuleObjCat R) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc

/-- Bundled internal-module morphisms are determined by their underlying morphisms. -/
@[ext]
theorem hom_ext {R : RingObjCat C} {M N : ModuleObjCat R} {f g : M ⟶ N}
    (h : f.1 = g.1) : f = g := Subtype.ext h

/-- The underlying morphism of an identity internal-module morphism. -/
@[simp]
theorem id_hom {R : RingObjCat C} (M : ModuleObjCat R) :
    (𝟙 M : M ⟶ M).1 = 𝟙 M.X := rfl

/-- The underlying morphism of a composite internal-module morphism. -/
@[simp]
theorem comp_hom {R : RingObjCat C} {M N P : ModuleObjCat R}
    (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).1 = f.1 ≫ g.1 := rfl

/-- The forgetful functor from internal `R`-modules to the ambient category. -/
def forget (R : RingObjCat C) : ModuleObjCat R ⥤ C where
  obj M := M.X
  map f := f.1
  map_id := id_hom
  map_comp := comp_hom

/-- Lift an ambient isomorphism to internal modules by checking linearity only forwards. -/
def isoMk {R : RingObjCat C} {M N : ModuleObjCat R} (e : M.X ≅ N.X)
    (h : @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj e.hom) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, @IsModuleHom.inv C _ _ _ R M.X N.X M.moduleObj N.moduleObj e h⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- The forward carrier map of a lifted internal-module isomorphism. -/
@[simp]
theorem isoMk_hom_hom {R : RingObjCat C} {M N : ModuleObjCat R} (e : M.X ≅ N.X)
    (h : @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj e.hom) :
    (isoMk e h).hom.1 = e.hom := rfl

/-- The inverse carrier map of a lifted internal-module isomorphism. -/
@[simp]
theorem isoMk_inv_hom {R : RingObjCat C} {M N : ModuleObjCat R} (e : M.X ≅ N.X)
    (h : @IsModuleHom C _ _ _ R M.X N.X M.moduleObj N.moduleObj e.hom) :
    (isoMk e h).inv.1 = e.inv := rfl

/-- An internal-module morphism is invertible whenever its underlying morphism is invertible. -/
instance forget_reflectsIsomorphisms (R : RingObjCat C) :
    (forget R).ReflectsIsomorphisms where
  reflects {M N} f hf := by
    letI : IsIso f.1 := hf
    exact (isoMk (asIso f.1) f.2).isIso_hom

end ModuleObjCat

namespace Functor

variable {D : Type uD} [Category.{vD} D] [CartesianMonoidalCategory D] [BraidedCategory D]
variable (F : C ⥤ D) [F.Braided]
variable {R : RingObjCat C}

/-- The additive-group structure on the image of an internal module. -/
noncomputable abbrev mapModuleAddGrpObj (M : ModuleObjCat R) :
    AddGrpObj (F.obj M.X) :=
  (F.mapAddGrp.obj { X := M.X, addGrp := M.moduleObj.toAddGrpObj }).addGrp

/-- Addition on the image of an internal module. -/
noncomputable abbrev mapModuleAdd (M : ModuleObjCat R) :
    F.obj M.X ⊗ F.obj M.X ⟶ F.obj M.X :=
  @AddMonObj.add D _ _ _ (mapModuleAddGrpObj F M).toAddMonObj

/-- The scalar action on the image of an internal module. -/
noncomputable def mapModuleSmul (M : ModuleObjCat R) :
    F.obj R.X ⊗ F.obj M.X ⟶ F.obj M.X :=
  LaxMonoidal.μ F R.X M.X ≫ F.map M.moduleObj.toModObj.smul

/-- The image additive-group law remains commutative. -/
theorem mapModule_isCommAddMonObj (M : ModuleObjCat R) :
    @IsCommAddMonObj D _ _ _ (F.obj M.X)
      (mapModuleAddGrpObj F M).toAddMonObj := by
  letI := M.moduleObj
  refine @IsCommAddMonObj.mk D _ _ _ (F.obj M.X)
    (mapModuleAddGrpObj F M).toAddMonObj ?_
  change (β_ (F.obj M.X) (F.obj M.X)).hom ≫
      (LaxMonoidal.μ F M.X M.X ≫ F.map σ) = LaxMonoidal.μ F M.X M.X ≫ F.map σ
  rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
    IsCommAddMonObj.add_comm]

/-- The mapped scalar action is unital. -/
theorem mapModule_one_smul (M : ModuleObjCat R) :
    @MonObj.one D _ _ _ (mapRingMonObj F R) ▷ F.obj M.X ≫ mapModuleSmul F M =
      (λ_ (F.obj M.X)).hom := by
  letI := M.moduleObj
  change (LaxMonoidal.ε F ≫ F.map η[R.X]) ▷ F.obj M.X ≫
    (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) = _
  simp only [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc,
    ← F.map_comp, ModObj.one_smul_self]
  exact (LaxMonoidal.left_unitality F M.X).symm

/-- The mapped scalar action is associative. -/
theorem mapModule_mul_smul (M : ModuleObjCat R) :
    @MonObj.mul D _ _ _ (mapRingMonObj F R) ▷ F.obj M.X ≫ mapModuleSmul F M =
      (α_ (F.obj R.X) (F.obj R.X) (F.obj M.X)).hom ≫
        F.obj R.X ◁ mapModuleSmul F M ≫ mapModuleSmul F M := by
  letI := M.moduleObj
  change (LaxMonoidal.μ F R.X R.X ≫ F.map μ[R.X]) ▷ F.obj M.X ≫
      (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) =
    (α_ _ _ _).hom ≫ F.obj R.X ◁ (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) ≫
      (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X])
  simp_rw [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, LaxMonoidal.μ_natural_right_assoc]
  slice_lhs 3 4 => rw [← F.map_comp, ModObj.mul_smul_self]
  simp

/-- Addition of mapped scalars distributes over the mapped action. -/
theorem mapModule_add_smul (M : ModuleObjCat R) :
    mapRingAdd F R ▷ F.obj M.X ≫ mapModuleSmul F M =
      lift (fst (F.obj R.X) (F.obj R.X) ▷ F.obj M.X ≫ mapModuleSmul F M)
          (snd (F.obj R.X) (F.obj R.X) ▷ F.obj M.X ≫ mapModuleSmul F M) ≫
        mapModuleAdd F M := by
  letI := M.moduleObj
  change (LaxMonoidal.μ F R.X R.X ≫ F.map σ) ▷ F.obj M.X ≫
      (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) =
    lift (fst (F.obj R.X) (F.obj R.X) ▷ F.obj M.X ≫
        (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]))
      (snd (F.obj R.X) (F.obj R.X) ▷ F.obj M.X ≫
        (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X])) ≫
      (LaxMonoidal.μ F M.X M.X ≫ F.map σ)
  let q := OplaxMonoidal.δ F (R.X ⊗ R.X) M.X ≫
    (OplaxMonoidal.δ F R.X R.X ▷ F.obj M.X)
  haveI : IsIso q := by
    dsimp [q]
    infer_instance
  apply (cancel_epi q).1
  have hsplit := MonoidalCategory.comp_whiskerRight
    (LaxMonoidal.μ F R.X R.X) (F.map σ) (F.obj M.X)
  rw [hsplit]
  dsimp [q]
  simp only [Category.assoc]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  have hf :
      OplaxMonoidal.δ F (R.X ⊗ R.X) M.X ≫
          (OplaxMonoidal.δ F R.X R.X ▷ F.obj M.X) ≫
            (fst (F.obj R.X) (F.obj R.X) ▷ F.obj M.X) ≫
              LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X] =
        F.map ((fst R.X R.X ▷ M.X) ≫ γ[R.X, M.X]) := by
    have hw := (MonoidalCategory.comp_whiskerRight
      (OplaxMonoidal.δ F R.X R.X) (fst (F.obj R.X) (F.obj R.X))
      (F.obj M.X)).symm
    have hw' := congrArg (fun t => t ≫ LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) hw
    have hw'' := congrArg (fun t => OplaxMonoidal.δ F (R.X ⊗ R.X) M.X ≫ t) hw'
    simp only [Category.assoc] at hw''
    rw [hw'']
    rw [Functor.OplaxMonoidal.δ_fst]
    rw [Functor.map_comp]
    rw [Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc]
  have hs :
      OplaxMonoidal.δ F (R.X ⊗ R.X) M.X ≫
          (OplaxMonoidal.δ F R.X R.X ▷ F.obj M.X) ≫
            (snd (F.obj R.X) (F.obj R.X) ▷ F.obj M.X) ≫
              LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X] =
        F.map ((snd R.X R.X ▷ M.X) ≫ γ[R.X, M.X]) := by
    have hw := (MonoidalCategory.comp_whiskerRight
      (OplaxMonoidal.δ F R.X R.X) (snd (F.obj R.X) (F.obj R.X))
      (F.obj M.X)).symm
    have hw' := congrArg (fun t => t ≫ LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) hw
    have hw'' := congrArg (fun t => OplaxMonoidal.δ F (R.X ⊗ R.X) M.X ≫ t) hw'
    simp only [Category.assoc] at hw''
    rw [hw'']
    rw [Functor.OplaxMonoidal.δ_snd]
    rw [Functor.map_comp]
    rw [Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc]
  rw [hf, hs]
  rw [Functor.Monoidal.lift_μ_assoc]
  simp only [Functor.Monoidal.whiskerRight_δ_μ_assoc]
  have hright := congrArg (fun t => t ≫ F.map γ[R.X, M.X])
    (Functor.Monoidal.map_whiskerRight F σ M.X).symm
  simp only [Category.assoc] at hright
  rw [hright]
  have h := congrArg F.map (@ModuleObj.add_smul C _ _ _ R M.X M.moduleObj)
  simpa only [q, Category.assoc, MonoidalCategory.comp_whiskerRight,
    MonoidalCategory.comp_whiskerRight_assoc, Functor.map_comp,
    Functor.Monoidal.lift_μ, Functor.Monoidal.whiskerRight_δ_μ,
    Functor.Monoidal.whiskerRight_δ_μ_assoc, CartesianMonoidalCategory.comp_lift,
    Functor.OplaxMonoidal.δ_fst, Functor.OplaxMonoidal.δ_snd] using h


/-- The mapped scalar action distributes over addition in the mapped module. -/
theorem mapModule_smul_add (M : ModuleObjCat R) :
    F.obj R.X ◁ mapModuleAdd F M ≫ mapModuleSmul F M =
      lift ((F.obj R.X ◁ fst (F.obj M.X) (F.obj M.X)) ≫ mapModuleSmul F M)
          ((F.obj R.X ◁ snd (F.obj M.X) (F.obj M.X)) ≫ mapModuleSmul F M) ≫
        mapModuleAdd F M := by
  letI := M.moduleObj
  change F.obj R.X ◁ (LaxMonoidal.μ F M.X M.X ≫ F.map σ) ≫
      (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) =
    lift ((F.obj R.X ◁ fst _ _) ≫ (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]))
      ((F.obj R.X ◁ snd _ _) ≫ (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X])) ≫
        (LaxMonoidal.μ F M.X M.X ≫ F.map σ)
  let q := OplaxMonoidal.δ F R.X (M.X ⊗ M.X) ≫
    (F.obj R.X ◁ OplaxMonoidal.δ F M.X M.X)
  haveI : IsIso q := by
    dsimp [q]
    infer_instance
  apply (cancel_epi q).1
  have hsplit := MonoidalCategory.whiskerLeft_comp (F.obj R.X)
    (LaxMonoidal.μ F M.X M.X) (F.map σ)
  rw [hsplit]
  dsimp [q]
  simp only [Category.assoc]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  rw [CartesianMonoidalCategory.comp_lift_assoc]
  have hf :
      OplaxMonoidal.δ F R.X (M.X ⊗ M.X) ≫
          (F.obj R.X ◁ OplaxMonoidal.δ F M.X M.X) ≫
            (F.obj R.X ◁ fst (F.obj M.X) (F.obj M.X)) ≫
              LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X] =
        F.map ((R.X ◁ fst M.X M.X) ≫ γ[R.X, M.X]) := by
    have hw := (MonoidalCategory.whiskerLeft_comp (F.obj R.X)
      (OplaxMonoidal.δ F M.X M.X) (fst (F.obj M.X) (F.obj M.X))).symm
    have hw' := congrArg (fun t => t ≫ LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) hw
    have hw'' := congrArg (fun t => OplaxMonoidal.δ F R.X (M.X ⊗ M.X) ≫ t) hw'
    simp only [Category.assoc] at hw''
    rw [hw'']
    rw [Functor.OplaxMonoidal.δ_fst]
    rw [Functor.map_comp]
    rw [Functor.Monoidal.map_whiskerLeft]
    simp only [Category.assoc]
  have hs :
      OplaxMonoidal.δ F R.X (M.X ⊗ M.X) ≫
          (F.obj R.X ◁ OplaxMonoidal.δ F M.X M.X) ≫
            (F.obj R.X ◁ snd (F.obj M.X) (F.obj M.X)) ≫
              LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X] =
        F.map ((R.X ◁ snd M.X M.X) ≫ γ[R.X, M.X]) := by
    have hw := (MonoidalCategory.whiskerLeft_comp (F.obj R.X)
      (OplaxMonoidal.δ F M.X M.X) (snd (F.obj M.X) (F.obj M.X))).symm
    have hw' := congrArg (fun t => t ≫ LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) hw
    have hw'' := congrArg (fun t => OplaxMonoidal.δ F R.X (M.X ⊗ M.X) ≫ t) hw'
    simp only [Category.assoc] at hw''
    rw [hw'']
    rw [Functor.OplaxMonoidal.δ_snd]
    rw [Functor.map_comp]
    rw [Functor.Monoidal.map_whiskerLeft]
    simp only [Category.assoc]
  rw [hf, hs]
  rw [Functor.Monoidal.lift_μ_assoc]
  simp only [Functor.Monoidal.whiskerLeft_δ_μ_assoc]
  have hleft := congrArg (fun t => t ≫ F.map γ[R.X, M.X])
    (Functor.Monoidal.map_whiskerLeft F R.X σ).symm
  simp only [Category.assoc] at hleft
  rw [hleft]
  have h := congrArg F.map (@ModuleObj.smul_add C _ _ _ R M.X M.moduleObj)
  simpa only [q, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp_assoc, Functor.map_comp,
    ← Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.lift_μ,
    Functor.Monoidal.whiskerLeft_δ_μ, Functor.Monoidal.whiskerLeft_δ_μ_assoc,
    CartesianMonoidalCategory.comp_lift, Functor.OplaxMonoidal.δ_fst,
    Functor.OplaxMonoidal.δ_snd] using h


/-- The internal left-module structure carried by the image of an internal module under a
braided monoidal functor. -/
@[implicit_reducible]
noncomputable def mapModuleObj (M : ModuleObjCat R) :
    ModuleObj (mapRingObject F R) (F.obj M.X) where
  toAddGrpObj := mapModuleAddGrpObj F M
  toIsCommAddMonObj := mapModule_isCommAddMonObj F M
  toModObj :=
    { smul := mapModuleSmul F M
      one_smul := mapModule_one_smul F M
      mul_smul := mapModule_mul_smul F M }
  add_smul := mapModule_add_smul F M
  smul_add := mapModule_smul_add F M

/-- The bundled internal module obtained by applying a braided monoidal functor. -/
noncomputable def mapModuleObject (M : ModuleObjCat R) :
    ModuleObjCat (mapRingObject F R) :=
  ModuleObjCat.mk (F.obj M.X) (mapModuleObj F M)

/-- Mapping an internal-module morphism preserves addition and the scalar action. -/
theorem mapModule_isModuleHom {M N : ModuleObjCat R} (f : M ⟶ N) :
    @IsModuleHom D _ _ _ (mapRingObject F R) (F.obj M.X) (F.obj N.X)
      (mapModuleObj F M) (mapModuleObj F N) (F.map f.1) := by
  letI := M.moduleObj
  letI := N.moduleObj
  letI := f.2
  refine @IsModuleHom.mk D _ _ _ (mapRingObject F R) (F.obj M.X) (F.obj N.X)
    (mapModuleObj F M) (mapModuleObj F N) (F.map f.1) ?_ ?_
  · exact IsAddMonHom.mk (IsAddMonHom.zero_hom (F.map f.1))
      (IsAddMonHom.add_hom (F.map f.1))
  · refine @IsModHom.mk D _ _ D _ _ (F.obj R.X) (mapRingMonObj F R)
      (F.obj M.X) (F.obj N.X) (mapModuleObj F M).toModObj
      (mapModuleObj F N).toModObj (F.map f.1) ?_
    change (LaxMonoidal.μ F R.X M.X ≫ F.map γ[R.X, M.X]) ≫ F.map f.1 =
      F.obj R.X ◁ F.map f.1 ≫ (LaxMonoidal.μ F R.X N.X ≫ F.map γ[R.X, N.X])
    simp only [Category.assoc, LaxMonoidal.μ_natural_right_assoc, ← F.map_comp,
      IsModHom.smul_hom]
    rfl

/-- The internal-module morphism obtained by applying a braided monoidal functor. -/
noncomputable def mapModuleMap {M N : ModuleObjCat R} (f : M ⟶ N) :
    mapModuleObject F M ⟶ mapModuleObject F N :=
  ⟨F.map f.1, mapModule_isModuleHom F f⟩

/-- Mapping internal modules preserves identity morphisms. -/
theorem mapModule_map_id (M : ModuleObjCat R) :
    mapModuleMap F (𝟙 M) = 𝟙 (mapModuleObject F M) := by
  apply Subtype.ext
  exact F.map_id M.X

/-- Mapping internal modules preserves composition of morphisms. -/
theorem mapModule_map_comp {M N P : ModuleObjCat R} (f : M ⟶ N) (g : N ⟶ P) :
    mapModuleMap F (f ≫ g) = mapModuleMap F f ≫ mapModuleMap F g := by
  apply Subtype.ext
  exact F.map_comp f.1 g.1

/-- The functor on internal left modules induced by a braided monoidal functor. -/
noncomputable def mapModule :
    ModuleObjCat R ⥤ ModuleObjCat (mapRingObject F R) where
  obj := mapModuleObject F
  map := mapModuleMap F
  map_id := mapModule_map_id F
  map_comp := mapModule_map_comp F

/-- Forgetting the internal module structure after mapping along `F` recovers `F` on
underlying objects and morphisms. -/
noncomputable def mapModuleForgetIso (R : RingObjCat C) :
    mapModule F (R := R) ⋙ ModuleObjCat.forget (mapRingObject F R) ≅
      ModuleObjCat.forget R ⋙ F :=
  Iso.refl _

/-- The canonical functor on internal modules induced by a finite-product-preserving functor.
The canonical braided structure is supplied explicitly, so callers need no local instance. -/
noncomputable def mapModuleOfFiniteProducts (F : C ⥤ D)
    [Limits.PreservesFiniteProducts F] (R : RingObjCat C) :
    ModuleObjCat R ⥤ ModuleObjCat ((mapRingOfFiniteProducts F).obj R) :=
  @mapModule C _ _ _ D _ _ _ F (Braided.ofChosenFiniteProducts F) R

/-- Forgetting internal module structure after the canonical finite-product lift recovers the
original functor on underlying objects and morphisms. -/
noncomputable def mapModuleOfFiniteProductsForgetIso (F : C ⥤ D)
    [Limits.PreservesFiniteProducts F] (R : RingObjCat C) :
    mapModuleOfFiniteProducts F R ⋙
        ModuleObjCat.forget ((mapRingOfFiniteProducts F).obj R) ≅
      ModuleObjCat.forget R ⋙ F :=
  Iso.refl _

end Functor

end CategoryTheory
