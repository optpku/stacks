module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module sheaves over a constant ring sheaf

A `ModuleCat R`-valued sheaf has a canonical view as a sheaf of modules over
the constant ring sheaf `R̲`.  This file packages that construction as functors
on presheaves and sheaves, so downstream finiteness and exactness APIs can use
the canonical `SheafOfModules` owner.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Type w} [Ring R]

namespace ConstantModule

/-- The canonical map from the constant ring presheaf with value `R` to the
constant ring sheaf. -/
abbrev ringMap
    [HasWeakSheafify J RingCat.{w}] :
    (Functor.const Cᵒᵖ).obj (RingCat.of R) ⟶
      ((constantSheaf J RingCat.{w}).obj (RingCat.of R)).obj :=
  toSheafify J ((Functor.const Cᵒᵖ).obj (RingCat.of R))

/-- The constant-ring sheafification map is locally injective. -/
noncomputable instance ringMap_isLocallyInjective
    [HasWeakSheafify J RingCat.{w}]
    [J.WEqualsLocallyBijective RingCat.{w}] :
    Presheaf.IsLocallyInjective J (ringMap (J := J) (R := R)) :=
  inferInstanceAs (Presheaf.IsLocallyInjective J (toSheafify J _))

/-- The constant-ring sheafification map is locally surjective. -/
noncomputable instance ringMap_isLocallySurjective
    [HasWeakSheafify J RingCat.{w}]
    [J.WEqualsLocallyBijective RingCat.{w}] :
    Presheaf.IsLocallySurjective J (ringMap (J := J) (R := R)) :=
  inferInstanceAs (Presheaf.IsLocallySurjective J (toSheafify J _))

/-- The canonical `R`-module structure on a section of a `ModuleCat R`-valued
sheaf, displayed over the constant ring presheaf. -/
abbrev sectionModule (F : Sheaf J (ModuleCat.{max w z} R)) (X : Cᵒᵖ) :
    Module (((Functor.const Cᵒᵖ).obj (RingCat.of R)).obj X)
      ((F.obj ⋙ forget₂ (ModuleCat.{max w z} R) AddCommGrpCat.{max w z}).obj X) :=
  inferInstanceAs (Module R (F.obj.obj X))

/-- The canonical section module is available to typeclass search when a
`ModuleCat R`-valued sheaf is viewed over the constant ring presheaf. -/
instance sectionModule_instance
    (F : Sheaf J (ModuleCat.{max w z} R)) (X : Cᵒᵖ) :
    Module (((Functor.const Cᵒᵖ).obj (RingCat.of R)).obj X)
      ((F.obj ⋙ forget₂ (ModuleCat.{max w z} R) AddCommGrpCat.{max w z}).obj X) :=
  sectionModule F X

/-- Restriction maps of a `ModuleCat R`-valued sheaf are linear over the
constant ring presheaf. -/
theorem restriction_map_smul
    (F : Sheaf J (ModuleCat.{max w z} R)) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (r : R) (m : F.obj.obj X) :
    (F.obj.map f).hom (r • m) =
      (RingHom.id R) r • (F.obj.map f).hom m :=
  (F.obj.map f).hom.map_smul r m

/-- The underlying presheaf of `R`-modules of a `ModuleCat R`-valued sheaf,
regarded as a module over the constant ring presheaf. -/
abbrev presheaf (F : Sheaf J (ModuleCat.{max w z} R)) :
    PresheafOfModules.{max w z} ((Functor.const Cᵒᵖ).obj (RingCat.of R)) :=
  PresheafOfModules.ofPresheaf
    (F.obj ⋙ forget₂ (ModuleCat.{max w z} R) AddCommGrpCat.{max w z})
    (fun {_ _} f r m ↦ restriction_map_smul F f r m)

/-- A morphism of `ModuleCat R`-valued sheaves induces the corresponding
morphism between their constant-ring module presheaves. -/
def presheafMap
    {F G : Sheaf J (ModuleCat.{max w z} R)} (η : F ⟶ G) :
    presheaf F ⟶ presheaf G where
  app U := η.hom.app U
  naturality := by
    intro X Y f
    ext m
    exact ConcreteCategory.congr_hom (η.hom.naturality f) m

/-- The presheaf map induced by an identity morphism is the identity map. -/
theorem presheafMap_id (F : Sheaf J (ModuleCat.{max w z} R)) :
    presheafMap (𝟙 F) = 𝟙 (presheaf F) := by ext U m; rfl

/-- The presheaf map induced by a composite is the composite of the induced maps. -/
theorem presheafMap_comp
    {F G H : Sheaf J (ModuleCat.{max w z} R)} (η : F ⟶ G) (θ : G ⟶ H) :
    presheafMap (η ≫ θ) = presheafMap η ≫ presheafMap θ := by ext U m; rfl

/-- Viewing a `ModuleCat R`-valued sheaf as a module presheaf over the
constant ring presheaf is functorial. -/
def presheafFunctor :
    Sheaf J (ModuleCat.{max w z} R) ⥤
      PresheafOfModules.{max w z} ((Functor.const Cᵒᵖ).obj (RingCat.of R)) where
  obj F := presheaf F
  map η := presheafMap η
  map_id := presheafMap_id
  map_comp := presheafMap_comp

/-! The same construction before sheafification.  This is the explicit
equivalence between module-valued presheaves and modules over the constant
ring presheaf; it does not use the (separate) sheaf equivalence. -/

namespace Presheaf

variable {Λ : Type w} [Ring Λ]

abbrev ring : Cᵒᵖ ⥤ RingCat.{w} :=
  (Functor.const Cᵒᵖ).obj (RingCat.of Λ)

noncomputable def moduleObj
    (M : PresheafOfModules (ring (C := C) (Λ := Λ))) (X : Cᵒᵖ) : ModuleCat.{w} Λ :=
  @Eq.rec RingCat.{w} ((ring (C := C) (Λ := Λ)).obj X)
    (fun (S : RingCat.{w}) _ => ModuleCat.{w} S) (M.obj X) (RingCat.of Λ) rfl

noncomputable def moduleMap
    (M : PresheafOfModules (ring (C := C) (Λ := Λ)))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) : moduleObj M X ⟶ moduleObj M Y :=
  ModuleCat.ofHom (M.map f).hom

theorem map_id
    (M : PresheafOfModules (ring (C := C) (Λ := Λ))) (X : Cᵒᵖ) :
    moduleMap M (𝟙 X) = 𝟙 (moduleObj M X) := by
  ext x
  change M.map (𝟙 X) x = x
  simp

theorem map_comp
    (M : PresheafOfModules (ring (C := C) (Λ := Λ)))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    moduleMap M (f ≫ g) = moduleMap M f ≫ moduleMap M g := by
  ext x
  change M.map (f ≫ g) x = M.map g (M.map f x)
  simp

noncomputable def toObj
    (M : PresheafOfModules (ring (C := C) (Λ := Λ))) : Cᵒᵖ ⥤ ModuleCat.{w} Λ where
  obj X := moduleObj M X
  map f := moduleMap M f
  map_id := map_id M
  map_comp := map_comp M

theorem toObj_map_apply
    (M : PresheafOfModules (ring (C := C) (Λ := Λ)))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M.obj X) :
    (toObj M).map f x = M.map f x := rfl

noncomputable def toMap
    {M N : PresheafOfModules (ring (C := C) (Λ := Λ))} (φ : M ⟶ N) :
    toObj M ⟶ toObj N where
  app X := ModuleCat.ofHom (φ.app X).hom
  naturality := by
    intro X Y f
    ext x
    exact PresheafOfModules.naturality_apply φ f x

noncomputable def toFunctor :
    PresheafOfModules (ring (C := C) (Λ := Λ)) ⥤ (Cᵒᵖ ⥤ ModuleCat.{w} Λ) where
  obj := toObj
  map := toMap
  map_id := by
    intro M
    ext X x
    rfl
  map_comp := by
    intro M N P φ ψ
    ext X x
    rfl

noncomputable def fromObj (M : Cᵒᵖ ⥤ ModuleCat.{w} Λ) :
    PresheafOfModules (ring (C := C) (Λ := Λ)) := by
  letI (X : Cᵒᵖ) : Module ((ring (C := C) (Λ := Λ)).obj X)
      ((M ⋙ forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}).obj X) := by
    change Module Λ (M.obj X)
    infer_instance
  exact PresheafOfModules.ofPresheaf
    (M ⋙ forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w})
    (by
      intro X Y f r m
      change Λ at r
      change M.obj X at m
      change (M.map f).hom (r • m) = r • (M.map f).hom m
      exact (M.map f).hom.map_smul r m)

theorem fromObj_map_apply (M : Cᵒᵖ ⥤ ModuleCat.{w} Λ)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M.obj X) :
    (fromObj M).map f x = M.map f x := rfl

noncomputable def fromMap {M N : Cᵒᵖ ⥤ ModuleCat.{w} Λ} (φ : M ⟶ N) :
    fromObj M ⟶ fromObj N where
  app X := ModuleCat.ofHom (X := (fromObj M).obj X) (Y := (fromObj N).obj X)
    { toFun := fun x => φ.app X x
      map_add' := by
        intro x y
        exact (φ.app X).hom.map_add x y
      map_smul' := by
        intro r x
        change Λ at r
        exact (φ.app X).hom.map_smul r x }
  naturality := by
    intro X Y f
    ext x
    exact CategoryTheory.congr_fun (φ.naturality f) x

noncomputable def fromFunctor :
    (Cᵒᵖ ⥤ ModuleCat.{w} Λ) ⥤
      PresheafOfModules (ring (C := C) (Λ := Λ)) where
  obj := fromObj
  map := fromMap
  map_id := by
    intro M
    ext X x
    rfl
  map_comp := by
    intro M N P φ ψ
    ext X x
    rfl

/- The inverse constructions have identity unit and counit on every section. -/
noncomputable def unit :
    𝟭 (Cᵒᵖ ⥤ ModuleCat.{w} Λ) ⟶ fromFunctor ⋙ toFunctor where
  app M :=
    { app := fun X => ModuleCat.ofHom
        (X := M.obj X) (Y := (toObj (fromObj M)).obj X)
        { toFun := id
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      naturality := by
        intro X Y f
        ext x
        rfl }

noncomputable def counit :
    toFunctor ⋙ fromFunctor ⟶ 𝟭 (PresheafOfModules (ring (C := C) (Λ := Λ))) where
  app M :=
    { app := fun X => ModuleCat.ofHom
        (X := (fromObj (toObj M)).obj X) (Y := M.obj X)
        { toFun := id
          map_add' := by intros; rfl
          map_smul' := by
            intro r x
            rfl }
      naturality := by
        intro X Y f
        ext x
        rfl }

@[simp] theorem unit_app_apply (M : Cᵒᵖ ⥤ ModuleCat.{w} Λ) (X : Cᵒᵖ)
    (x : M.obj X) : ((unit (C := C) (Λ := Λ)).app M).app X x = x := rfl

@[simp] theorem counit_app_apply
    (M : PresheafOfModules (ring (C := C) (Λ := Λ))) (X : Cᵒᵖ) (x : M.obj X) :
    ((counit (C := C) (Λ := Λ)).app M).app X x = x := rfl

end Presheaf

end ConstantModule

variable [HasWeakSheafify J RingCat.{w}]
variable [J.WEqualsLocallyBijective RingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- The canonical view of a `ModuleCat R`-valued sheaf as a sheaf of modules
over the constant ring sheaf `R̲`. -/
@[stacks 093N "constant-module view"]
noncomputable abbrev toConstantModuleSheaf (F : Sheaf J (ModuleCat.{max w z} R)) :
    SheafOfModules.{max w z} ((constantSheaf J RingCat.{w}).obj (RingCat.of R)) :=
  (PresheafOfModules.sheafification
    (ConstantModule.ringMap (J := J) (R := R))).obj
      (ConstantModule.presheaf F)

namespace ConstantModule

/-- A morphism of `ModuleCat R`-valued sheaves induces a morphism between
their canonical constant-ring module-sheaf views. -/
noncomputable def sheafMap
    {F G : Sheaf J (ModuleCat.{max w z} R)} (η : F ⟶ G) :
    F.toConstantModuleSheaf ⟶ G.toConstantModuleSheaf :=
  (PresheafOfModules.sheafification
    (ringMap (J := J) (R := R))).map (presheafMap η)

/-- The sheaf map induced by an identity morphism is the identity map. -/
theorem sheafMap_id (F : Sheaf J (ModuleCat.{max w z} R)) :
    sheafMap (𝟙 F) = 𝟙 F.toConstantModuleSheaf := by
  unfold sheafMap
  rw [presheafMap_id, Functor.map_id]

/-- The sheaf map induced by a composite is the composite of the induced maps. -/
theorem sheafMap_comp
    {F G H : Sheaf J (ModuleCat.{max w z} R)} (η : F ⟶ G) (θ : G ⟶ H) :
    sheafMap (η ≫ θ) = sheafMap η ≫ sheafMap θ := by
  unfold sheafMap
  rw [presheafMap_comp, Functor.map_comp]

/-- The canonical constant-ring module-sheaf view is functorial. -/
noncomputable def sheafFunctor :
    Sheaf J (ModuleCat.{max w z} R) ⥤
      SheafOfModules.{max w z} ((constantSheaf J RingCat.{w}).obj (RingCat.of R)) where
  obj F := F.toConstantModuleSheaf
  map η := sheafMap η
  map_id := sheafMap_id
  map_comp := sheafMap_comp

end ConstantModule

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf.ConstantModule

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-! ## Independent carrier universe

These conversions retain the carrier universe `z`, independently of the ring
universe `w`. The legacy interfaces above keep their original signatures.
-/
namespace Carrier

variable {Λ : Type w} [Ring Λ]

noncomputable def moduleObj
    (M : PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ))) (X : Cᵒᵖ) : ModuleCat.{z} Λ :=
  @Eq.rec RingCat.{w} ((Presheaf.ring (C := C) (Λ := Λ)).obj X)
    (fun (S : RingCat.{w}) _ => ModuleCat.{z} S) (M.obj X) (RingCat.of Λ) rfl

noncomputable def moduleMap
    (M : PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ)))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) : moduleObj M X ⟶ moduleObj M Y :=
  ModuleCat.ofHom (M.map f).hom

theorem map_id
    (M : PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ))) (X : Cᵒᵖ) :
    moduleMap M (𝟙 X) = 𝟙 (moduleObj M X) := by
  ext x
  change M.map (𝟙 X) x = x
  simp

theorem map_comp
    (M : PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ)))
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    moduleMap M (f ≫ g) = moduleMap M f ≫ moduleMap M g := by
  ext x
  change M.map (f ≫ g) x = M.map g (M.map f x)
  simp

noncomputable def toObj
    (M : PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ))) : Cᵒᵖ ⥤ ModuleCat.{z} Λ where
  obj X := moduleObj M X
  map f := moduleMap M f
  map_id := map_id M
  map_comp := map_comp M

theorem toObj_map_apply
    (M : PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ)))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M.obj X) :
    (toObj M).map f x = M.map f x := rfl

noncomputable def toMap
    {M N : PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ))} (φ : M ⟶ N) :
    toObj M ⟶ toObj N where
  app X := ModuleCat.ofHom (φ.app X).hom
  naturality := by
    intro X Y f
    ext x
    exact PresheafOfModules.naturality_apply φ f x

noncomputable def toFunctor :
    PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ)) ⥤ (Cᵒᵖ ⥤ ModuleCat.{z} Λ) where
  obj := toObj
  map := toMap
  map_id := by
    intro M
    ext X x
    rfl
  map_comp := by
    intro M N P φ ψ
    ext X x
    rfl

noncomputable def fromObj (M : Cᵒᵖ ⥤ ModuleCat.{z} Λ) :
    PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ)) := by
  letI (X : Cᵒᵖ) : Module ((Presheaf.ring (C := C) (Λ := Λ)).obj X)
      ((M ⋙ forget₂ (ModuleCat.{z} Λ) AddCommGrpCat.{z}).obj X) := by
    change Module Λ (M.obj X)
    infer_instance
  exact PresheafOfModules.ofPresheaf
    (M ⋙ forget₂ (ModuleCat.{z} Λ) AddCommGrpCat.{z})
    (by
      intro X Y f r m
      change Λ at r
      change M.obj X at m
      change (M.map f).hom (r • m) = r • (M.map f).hom m
      exact (M.map f).hom.map_smul r m)

theorem fromObj_map_apply (M : Cᵒᵖ ⥤ ModuleCat.{z} Λ)
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : M.obj X) :
    (fromObj M).map f x = M.map f x := rfl

noncomputable def fromMap {M N : Cᵒᵖ ⥤ ModuleCat.{z} Λ} (φ : M ⟶ N) :
    fromObj M ⟶ fromObj N where
  app X := ModuleCat.ofHom (X := (fromObj M).obj X) (Y := (fromObj N).obj X)
    { toFun := fun x => φ.app X x
      map_add' := by
        intro x y
        exact (φ.app X).hom.map_add x y
      map_smul' := by
        intro r x
        change Λ at r
        exact (φ.app X).hom.map_smul r x }
  naturality := by
    intro X Y f
    ext x
    exact CategoryTheory.congr_fun (φ.naturality f) x

noncomputable def fromFunctor :
    (Cᵒᵖ ⥤ ModuleCat.{z} Λ) ⥤
      PresheafOfModules.{z} (Presheaf.ring (C := C) (Λ := Λ)) where
  obj := fromObj
  map := fromMap
  map_id := by
    intro M
    ext X x
    rfl
  map_comp := by
    intro M N P φ ψ
    ext X x
    rfl



set_option backward.isDefEq.respectTransparency false

variable (J) (Λ)
variable [HasWeakSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

abbrev ringSheaf : Sheaf J RingCat.{w} :=
  (constantSheaf J RingCat.{w}).obj (RingCat.of Λ)

abbrev toNative : Sheaf J (ModuleCat.{z} Λ) ⥤ SheafOfModules.{z} (ringSheaf J Λ) :=
  sheafToPresheaf J (ModuleCat.{z} Λ) ⋙ fromFunctor ⋙
    _root_.PresheafOfModules.sheafification
      (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))

variable {J} {Λ}

/-- The fixed-coefficient module presheaf, with its original carrier. -/
abbrev modulePresheaf (F : Sheaf J (ModuleCat.{z} Λ)) := fromObj F.obj

abbrev modulePresheafMap {F G : Sheaf J (ModuleCat.{z} Λ)} (h : F ⟶ G) :=
  fromMap h.hom

variable (J) (Λ)

/-- Scalar restriction uses the sheafification unit, not a selected ring map. -/
abbrev restricted : SheafOfModules.{z} (ringSheaf J Λ) ⥤
    _root_.PresheafOfModules.{z} (Sheaf.ConstantModule.Presheaf.ring (C := C) (Λ := Λ)) :=
  SheafOfModules.forget _ ⋙
    _root_.PresheafOfModules.restrictScalars (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))

omit [J.WEqualsLocallyBijective RingCat.{w}]
    [HasWeakSheafify J AddCommGrpCat.{z}] [J.WEqualsLocallyBijective AddCommGrpCat.{z}] in
/-- The underlying additive presheaf is unchanged by scalar restriction. -/
theorem fromNative_isSheaf (M : SheafOfModules.{z} (ringSheaf J Λ)) :
    CategoryTheory.Presheaf.IsSheaf J
      (toObj ((restricted J Λ).obj M)) := by
  apply CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp J
    (toObj ((restricted J Λ).obj M))
    (forget₂ (ModuleCat.{z} Λ) AddCommGrpCat.{z})
  exact M.isSheaf

/-- The explicit reverse functor: keep sections and restrict the scalar action. -/
def fromNative : SheafOfModules.{z} (ringSheaf J Λ) ⥤ Sheaf J (ModuleCat.{z} Λ) where
  obj M := ⟨toObj ((restricted J Λ).obj M),
    fromNative_isSheaf J Λ M⟩
  map h := ⟨toMap ((restricted J Λ).map h)⟩
  map_id M := by ext U x; rfl
  map_comp h k := by ext U x; rfl

/-- Conversion on Hom sets has the same section maps in both directions. -/
def restrictedHomEquiv (F : Sheaf J (ModuleCat.{z} Λ))
    (M : SheafOfModules.{z} (ringSheaf J Λ)) :
    (modulePresheaf F ⟶ (restricted J Λ).obj M) ≃
      (F ⟶ (fromNative J Λ).obj M) where
  toFun h := ⟨toMap h⟩
  invFun h :=
    { app := fun U => ModuleCat.ofHom
        (X := (modulePresheaf F).obj U)
        (Y := ((restricted J Λ).obj M).obj U) (h.hom.app U).hom
      naturality := by
        intro U V k
        ext x
        exact ConcreteCategory.congr_hom (h.hom.naturality k) x }
  left_inv h := by ext U x; rfl
  right_inv h := by ext U x; rfl

/-- The actual sheafification adjunction, followed by the sectionwise Hom
identification. No isomorphism is supplied by the caller. -/
def homEquiv (F : Sheaf J (ModuleCat.{z} Λ))
    (M : SheafOfModules.{z} (ringSheaf J Λ)) :
    ((toNative J Λ).obj F ⟶ M) ≃ (F ⟶ (fromNative J Λ).obj M) :=
  ((_root_.PresheafOfModules.sheafificationAdjunction
    (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ M).trans
      (restrictedHomEquiv J Λ F M)

/-- Naturality inherited from the module-sheafification adjunction. -/
theorem homEquiv_left {F G : Sheaf J (ModuleCat.{z} Λ)}
    (M : SheafOfModules.{z} (ringSheaf J Λ)) (h : F ⟶ G)
    (k : G ⟶ (fromNative J Λ).obj M) :
    (homEquiv J Λ F M).symm (h ≫ k) =
      (toNative J Λ).map h ≫ (homEquiv J Λ G M).symm k := by
  change ((_root_.PresheafOfModules.sheafificationAdjunction
    (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ M).symm
      ((restrictedHomEquiv J Λ F M).symm (h ≫ k)) =
    (_root_.PresheafOfModules.sheafification
      (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).map
        (modulePresheafMap h) ≫
      ((_root_.PresheafOfModules.sheafificationAdjunction
        (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ M).symm
          ((restrictedHomEquiv J Λ G M).symm k)
  rw [← Adjunction.homEquiv_naturality_left_symm]
  congr 1

/-- Naturality on the native side. -/
theorem homEquiv_right (F : Sheaf J (ModuleCat.{z} Λ))
    {M N : SheafOfModules.{z} (ringSheaf J Λ)}
    (h : (toNative J Λ).obj F ⟶ M) (k : M ⟶ N) :
    homEquiv J Λ F N (h ≫ k) =
      homEquiv J Λ F M h ≫ (fromNative J Λ).map k := by
  change (restrictedHomEquiv J Λ F N)
    (((_root_.PresheafOfModules.sheafificationAdjunction
      (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ N) (h ≫ k)) = _
  rw [Adjunction.homEquiv_naturality_right]
  ext U x
  rfl

def adjunction : toNative J Λ ⊣ fromNative J Λ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv J Λ
      homEquiv_naturality_left_symm := fun h k => homEquiv_left J Λ _ h k
      homEquiv_naturality_right := fun h k => homEquiv_right J Λ _ h k }

/-- The specified section map is the module-sheafification unit. -/
abbrev sectionComparison (F : Sheaf J (ModuleCat.{z} Λ)) :
    F ⟶ (fromNative J Λ).obj ((toNative J Λ).obj F) :=
  (adjunction J Λ).unit.app F

/-- The comparison sends a section to its actual module-sheafification image. -/
theorem sectionComparison_apply (F : Sheaf J (ModuleCat.{z} Λ))
    (U : Cᵒᵖ) (x : F.obj.obj U) :
    (sectionComparison J Λ F).hom.app U x =
      (((_root_.PresheafOfModules.sheafificationAdjunction
        (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).unit.app
          (modulePresheaf F)).app U) x := by
  change (((restrictedHomEquiv J Λ F ((toNative J Λ).obj F))
    (((_root_.PresheafOfModules.sheafificationAdjunction
      (Sheaf.ConstantModule.ringMap (J := J) (R := Λ))).homEquiv _ _) (𝟙 _))).hom.app U) x = _
  rw [Adjunction.homEquiv_unit]
  simp only [Functor.map_id, Category.comp_id]
  rfl

/- The additive forgetful functor must preserve sheaves at the specified
carrier universe; this avoids imposing a size bound on the site. -/
variable [J.HasSheafCompose (forget₂ (ModuleCat.{z} Λ) AddCommGrpCat.{z})]

/-- The specified unit is invertible because its additive presheaf is a sheaf. -/
theorem sectionComparison_isIso (F : Sheaf J (ModuleCat.{z} Λ)) :
    IsIso (sectionComparison J Λ F) := by
  let T := sheafToPresheaf J (ModuleCat.{z} Λ) ⋙
    (Functor.whiskeringRight Cᵒᵖ (ModuleCat.{z} Λ) AddCommGrpCat.{z}).obj
      (forget₂ (ModuleCat.{z} Λ) AddCommGrpCat.{z})
  have hT : T.map (sectionComparison J Λ F) =
      toSheafify J (F.obj ⋙ forget₂ (ModuleCat.{z} Λ) AddCommGrpCat.{z}) := by
    ext U x
    exact sectionComparison_apply J Λ F U x
  rw [← isIso_iff_of_reflects_iso _ T, hT]
  exact isIso_toSheafify J
    ((sheafCompose J (forget₂ (ModuleCat.{z} Λ) AddCommGrpCat.{z})).obj F).property

set_option maxHeartbeats 2000000 in
/-- Scalar restriction followed by module sheafification recovers the native
module via the specified counit and the identity on restricted sections. -/
theorem counit_isIso (M : SheafOfModules.{z} (ringSheaf J Λ)) :
    IsIso ((adjunction J Λ).counit.app M) := by
  let a := _root_.PresheafOfModules.sheafificationAdjunction
    (ringMap (J := J) (R := Λ))
  -- Reconstructing a fixed-coefficient presheaf keeps every section.  This
  -- identity-on-sections isomorphism accounts for the two bundled models.
  let e : modulePresheaf ((fromNative J Λ).obj M) ≅ (restricted J Λ).obj M :=
    { hom := (restrictedHomEquiv J Λ ((fromNative J Λ).obj M) M).symm (𝟙 _)
      inv :=
        { app := fun U => ModuleCat.ofHom
            (X := ((restricted J Λ).obj M).obj U)
            (Y := (modulePresheaf ((fromNative J Λ).obj M)).obj U)
            { toFun := id
              map_add' := by intros; rfl
              map_smul' := by intros; rfl }
          naturality := by intros; ext x; rfl }
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl }
  change IsIso ((a.homEquiv _ M).symm e.hom)
  rw [Adjunction.homEquiv_counit]
  haveI : IsIso e.hom := e.isIso_hom
  haveI : IsIso ((_root_.PresheafOfModules.sheafification (ringMap (J := J) (R := Λ))).map e.hom) :=
    ((_root_.PresheafOfModules.sheafification
      (ringMap (J := J) (R := Λ))).mapIso e).isIso_hom
  haveI : IsIso (a.counit.app M) :=
    inferInstanceAs (IsIso ((_root_.PresheafOfModules.sheafificationAdjunction
      (ringMap (J := J) (R := Λ))).counit.app M))
  infer_instance

/-- The equivalence uses the explicit forward and reverse functors and the
proved invertibility of their specified unit and counit. -/
def coefficientEquivalence : Sheaf J (ModuleCat.{z} Λ) ≌
    SheafOfModules.{z} (ringSheaf J Λ) := by
  letI : ∀ F, IsIso ((adjunction J Λ).unit.app F) :=
    fun F => sectionComparison_isIso J Λ F
  letI (M : SheafOfModules.{z} (ringSheaf J Λ)) := counit_isIso J Λ M
  exact (adjunction J Λ).toEquivalence

/-- The unit and its inverse are attached to the specified comparison map. -/
def unitIso (F : Sheaf J (ModuleCat.{z} Λ)) :
    F ≅ (fromNative J Λ).obj ((toNative J Λ).obj F) := by
  letI := sectionComparison_isIso J Λ F
  exact asIso (sectionComparison J Λ F)

/-- The counit and its inverse are attached to the specified adjunction. -/
def counitIso (M : SheafOfModules.{z} (ringSheaf J Λ)) :
    (toNative J Λ).obj ((fromNative J Λ).obj M) ≅ M := by
  letI := counit_isIso J Λ M
  exact asIso ((adjunction J Λ).counit.app M)

@[simp] theorem unitIso_hom (F : Sheaf J (ModuleCat.{z} Λ)) :
    (unitIso J Λ F).hom = sectionComparison J Λ F := rfl

@[simp] theorem counitIso_hom (M : SheafOfModules.{z} (ringSheaf J Λ)) :
    (counitIso J Λ M).hom = (adjunction J Λ).counit.app M := rfl

/-- The scalar action on reverse sections is restriction along `ringMap`. -/
theorem fromNative_smul (M : SheafOfModules.{z} (ringSheaf J Λ))
    (U : Cᵒᵖ) (r : Λ) (x : ((fromNative J Λ).obj M).obj.obj U) :
    r • x = (((ringMap (J := J) (R := Λ)).app U).hom r) •
      (show M.val.obj U from x) := rfl

/-- Reverse restriction maps keep the section maps of the native module. -/
theorem fromNative_map_apply (M : SheafOfModules.{z} (ringSheaf J Λ))
    {U V : Cᵒᵖ} (f : U ⟶ V) (x : M.val.obj U) :
    (((fromNative J Λ).obj M).obj.map f) x = M.val.map f x := rfl

@[reassoc] theorem unit_naturality {F G : Sheaf J (ModuleCat.{z} Λ)} (h : F ⟶ G) :
    h ≫ (unitIso J Λ G).hom =
      (unitIso J Λ F).hom ≫ (fromNative J Λ).map ((toNative J Λ).map h) :=
  (adjunction J Λ).unit.naturality h

@[reassoc] theorem counit_naturality {M N : SheafOfModules.{z} (ringSheaf J Λ)}
    (h : M ⟶ N) :
    (toNative J Λ).map ((fromNative J Λ).map h) ≫ (counitIso J Λ N).hom =
      (counitIso J Λ M).hom ≫ h :=
  (adjunction J Λ).counit.naturality h

/-- The inverse unit recovers each original section. -/
@[simp] theorem unitIso_inv_hom_apply (F : Sheaf J (ModuleCat.{z} Λ))
    (U : Cᵒᵖ) (x : F.obj.obj U) :
    (unitIso J Λ F).inv.hom.app U ((unitIso J Λ F).hom.hom.app U x) = x := by
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => f.hom) (unitIso J Λ F).hom_inv_id) U) x

/-- The inverse counit recovers each section of the sheafification. -/
@[simp] theorem counitIso_inv_hom_apply (M : SheafOfModules.{z} (ringSheaf J Λ))
    (U : Cᵒᵖ) (x : ((toNative J Λ).obj ((fromNative J Λ).obj M)).val.obj U) :
    ((counitIso J Λ M).inv.val.app U) (((counitIso J Λ M).hom.val.app U) x) = x := by
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.val.app U) (counitIso J Λ M).hom_inv_id) x

/-- The counit is the sheafification extension of the sectionwise identity. -/
theorem counit_homEquiv (M : SheafOfModules.{z} (ringSheaf J Λ)) :
    homEquiv J Λ _ M (counitIso J Λ M).hom = 𝟙 ((fromNative J Λ).obj M) := by
  change (adjunction J Λ).homEquiv _ M ((adjunction J Λ).counit.app M) = _
  apply ((adjunction J Λ).homEquiv _ M).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_symm_id]

/-- Naturality packages both directions of the specified unit. -/
def unitNatIso : 𝟭 (Sheaf J (ModuleCat.{z} Λ)) ≅ toNative J Λ ⋙ fromNative J Λ :=
  NatIso.ofComponents (unitIso J Λ) (fun h => (adjunction J Λ).unit.naturality h)

/-- Naturality packages both directions of the specified counit. -/
def counitNatIso : fromNative J Λ ⋙ toNative J Λ ≅
    𝟭 (SheafOfModules.{z} (ringSheaf J Λ)) :=
  NatIso.ofComponents (counitIso J Λ) (fun h => (adjunction J Λ).counit.naturality h)

@[simp] theorem unitIso_hom_inv_apply (F : Sheaf J (ModuleCat.{z} Λ))
    (U : Cᵒᵖ) (x : ((fromNative J Λ).obj ((toNative J Λ).obj F)).obj.obj U) :
    (unitIso J Λ F).hom.hom.app U ((unitIso J Λ F).inv.hom.app U x) = x := by
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => f.hom) (unitIso J Λ F).inv_hom_id) U) x

@[simp] theorem counitIso_hom_inv_apply (M : SheafOfModules.{z} (ringSheaf J Λ))
    (U : Cᵒᵖ) (x : M.val.obj U) :
    ((counitIso J Λ M).hom.val.app U) (((counitIso J Λ M).inv.val.app U) x) = x := by
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.val.app U) (counitIso J Λ M).inv_hom_id) x

/-- The counit sends the sheafification image of an original section back to it. -/
theorem counit_apply_unit (M : SheafOfModules.{z} (ringSheaf J Λ))
    (U : Cᵒᵖ) (x : ((fromNative J Λ).obj M).obj.obj U) :
    ((fromNative J Λ).map (counitIso J Λ M).hom).hom.app U
      ((sectionComparison J Λ ((fromNative J Λ).obj M)).hom.app U x) = x := by
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun f => f.hom)
      ((adjunction J Λ).right_triangle_components M)) U) x

end Carrier

end CategoryTheory.Sheaf.ConstantModule

namespace CategoryTheory.Sheaf.ConstantModule.Carrier

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Λ : Type w} [Ring Λ]
variable [HasWeakSheafify J RingCat.{w}] [J.WEqualsLocallyBijective RingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]

/-- At the legacy carrier universe the independent-carrier view is the original
constant-module sheafification, with the same presheaf and scalar map. -/
theorem toNative_obj_eq_toConstantModuleSheaf (F : Sheaf J (ModuleCat.{max w z} Λ)) :
    (toNative J Λ).obj F = F.toConstantModuleSheaf := rfl

/-- The legacy and independent-carrier views also have the same coefficient maps. -/
theorem toNative_map_eq_sheafMap
    {F G : Sheaf J (ModuleCat.{max w z} Λ)} (f : F ⟶ G) :
    (toNative J Λ).map f = ConstantModule.sheafMap f := rfl

end CategoryTheory.Sheaf.ConstantModule.Carrier

namespace CategoryTheory.Sheaf.ConstantModule.Carrier

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type w) [Ring Λ]

/-- Evaluation at one in the regular coefficient module detects sections. Thus the
underlying additive presheaf is a sheaf, independently of the site object universe. -/
theorem underlyingAdditive_isSheaf (F : Sheaf J (ModuleCat.{w} Λ)) :
    CategoryTheory.Presheaf.IsSheaf J
      (F.obj ⋙ forget₂ (ModuleCat.{w} Λ) AddCommGrpCat.{w}) := by
  apply CategoryTheory.Presheaf.isSheaf_of_isSheaf_comp J _
    (CategoryTheory.forget AddCommGrpCat.{w})
  change CategoryTheory.Presheaf.IsSheaf J
    (F.obj ⋙ CategoryTheory.forget (ModuleCat.{w} Λ))
  let e : coyoneda.obj (Opposite.op (ModuleCat.of Λ Λ)) ≅
      CategoryTheory.forget (ModuleCat.{w} Λ) :=
    NatIso.ofComponents (fun M => Equiv.toIso
      { toFun := fun (g : ModuleCat.of Λ Λ ⟶ M) => g.hom (1 : Λ)
        invFun := fun m => ModuleCat.ofHom
          { toFun := fun r => r • m
            map_add' := fun r s => add_smul r s m
            map_smul' := fun r s => mul_smul r s m }
        left_inv := by
          intro g
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro r
          change r • g.hom (1 : Λ) = g.hom r
          simpa only [smul_eq_mul, mul_one] using (g.hom.map_smul r (1 : Λ)).symm
        right_inv := by intro m; simp })
      (by intro M N g; ext h; rfl)
  apply (isSheaf_iff_isSheaf_of_type J _).mpr
  exact Presieve.isSheaf_iso J (Functor.isoWhiskerLeft F.obj e)
    (F.property (ModuleCat.of Λ Λ))

end CategoryTheory.Sheaf.ConstantModule.Carrier
