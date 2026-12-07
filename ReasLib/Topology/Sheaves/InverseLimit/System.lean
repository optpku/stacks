module

public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Sheaves.InverseLimit.PullbackSections
public import ReasLib.Topology.Sheaves.Pushforward.SectionFamilies

/-!
# Compatible sheaf systems over inverse limits of spaces

This module packages sheaves on the stages of an inverse system of spaces together with their
compatible transition maps.  It constructs the induced diagram on the limit space and the
canonical comparison maps on sections over inverse images of opens.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TopCat.Sheaf
open TopCat.Presheaf.Pushforward renaming id → pushforwardId

noncomputable section

universe u v w

namespace TopCat.Sheaf.InverseLimit

variable {C : Type (w + 1)} [Category.{w} C]
variable {I : Type u} [Category.{v} I] {F : I ⥤ TopCat.{w}}

/-- A compatible inverse system of `C`-valued sheaves on a diagram of spaces.  For
`a : j ⟶ i`, `stageMap a` is a morphism `𝓕ᵢ ⟶ (F.map a)∗ 𝓕ⱼ`. -/
structure SheafSystem (F : I ⥤ TopCat.{w}) where
  /-- The sheaf on the stage indexed by `i`. -/
  stageSheaf : ∀ i : I, (F.obj i).Sheaf C
  /-- The pushforward-form transition morphism associated to `a : j ⟶ i`. -/
  stageMap : ∀ {j i : I} (a : j ⟶ i),
    stageSheaf i ⟶ (pushforward C (F.map a)).obj (stageSheaf j)
  /-- The transition attached to an identity arrow is the canonical identity comparison. -/
  stageMap_id : ∀ i : I,
    stageMap (𝟙 i) =
      ⟨(pushforwardId (stageSheaf i).presheaf).inv ≫
        (TopCat.Presheaf.pushforwardEq (F.map_id i) (stageSheaf i).presheaf).inv⟩
  /-- Transition morphisms respect composition in the inverse system. -/
  stageMap_comp : ∀ {i j k : I} (a : j ⟶ i) (b : k ⟶ j),
    stageMap (b ≫ a) =
      ⟨(stageMap a ≫ (pushforward C (F.map a)).map (stageMap b)).1 ≫
        (TopCat.Presheaf.pushforwardEq (F.map_comp b a) (stageSheaf k).presheaf).inv⟩

namespace SheafSystem

/-- Construct a compatible sheaf system from its stage sheaves, transitions, and laws. -/
def of (stageSheaf : ∀ i : I, (F.obj i).Sheaf C)
    (stageMap : ∀ {j i : I} (a : j ⟶ i),
      stageSheaf i ⟶ (pushforward C (F.map a)).obj (stageSheaf j))
    (stageMap_id : ∀ i : I,
      stageMap (𝟙 i) =
        ⟨(pushforwardId (stageSheaf i).presheaf).inv ≫
          (TopCat.Presheaf.pushforwardEq (F.map_id i) (stageSheaf i).presheaf).inv⟩)
    (stageMap_comp : ∀ {i j k : I} (a : j ⟶ i) (b : k ⟶ j),
      stageMap (b ≫ a) =
        ⟨(stageMap a ≫ (pushforward C (F.map a)).map (stageMap b)).1 ≫
          (TopCat.Presheaf.pushforwardEq (F.map_comp b a) (stageSheaf k).presheaf).inv⟩) :
    SheafSystem (C := C) F :=
  { stageSheaf := stageSheaf
    stageMap := stageMap
    stageMap_id := stageMap_id
    stageMap_comp := stageMap_comp }

/-- The identity and composition laws defining a compatible sheaf system. -/
theorem stageMap_spec (system : SheafSystem (C := C) F) :
    (∀ i : I,
      system.stageMap (𝟙 i) =
        ⟨(pushforwardId (system.stageSheaf i).presheaf).inv ≫
          (TopCat.Presheaf.pushforwardEq
            (F.map_id i) (system.stageSheaf i).presheaf).inv⟩) ∧
    (∀ {i j k : I} (a : j ⟶ i) (b : k ⟶ j),
      system.stageMap (b ≫ a) =
        ⟨(system.stageMap a ≫
            (pushforward C (F.map a)).map (system.stageMap b)).1 ≫
          (TopCat.Presheaf.pushforwardEq
            (F.map_comp b a) (system.stageSheaf k).presheaf).inv⟩) :=
  ⟨system.stageMap_id, system.stageMap_comp⟩

/-- A morphism in the over category determines the corresponding factorization of projection
maps in the inverse system of spaces. -/
theorem projectionPushforwardMap_eq {i : I} {A B : (Over i)ᵒᵖ} (u : A ⟶ B) :
    F.map B.unop.hom = F.map u.unop.left ≫ F.map A.unop.hom := by
  rw [← F.map_comp, Over.w u.unop]

/-- The morphism between pushforwards of stage sheaves induced by an arrow in the over category.
For `u : A ⟶ B` in `(Over i)ᵒᵖ`, it maps the pushforward of the sheaf at `A` along
`F.map A.unop.hom` to the corresponding pushforward at `B`. -/
noncomputable def projectionPushforwardMap (system : SheafSystem (C := C) F)
    {i : I} {A B : (Over i)ᵒᵖ} (u : A ⟶ B) :
    (pushforward C (F.map A.unop.hom)).obj (system.stageSheaf A.unop.left) ⟶
      (pushforward C (F.map B.unop.hom)).obj (system.stageSheaf B.unop.left) :=
  ⟨((pushforward C (F.map A.unop.hom)).map (system.stageMap u.unop.left)).1 ≫
    (TopCat.Presheaf.pushforwardEq
      (projectionPushforwardMap_eq u)
      (system.stageSheaf B.unop.left).presheaf).inv⟩

set_option backward.isDefEq.respectTransparency false in
/-- The over-category pushforward transition attached to an identity arrow is the identity. -/
theorem projectionPushforwardMap_id (system : SheafSystem (C := C) F)
    {i : I} (A : (Over i)ᵒᵖ) :
    system.projectionPushforwardMap (𝟙 A) = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  ext U
  simp [projectionPushforwardMap, system.stageMap_id, TopCat.Presheaf.pushforwardEq,
    ← Functor.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The over-category pushforward transitions respect composition. -/
theorem projectionPushforwardMap_comp (system : SheafSystem (C := C) F)
    {i : I} {A B D : (Over i)ᵒᵖ} (u : A ⟶ B) (v : B ⟶ D) :
    system.projectionPushforwardMap (u ≫ v) =
      system.projectionPushforwardMap u ≫ system.projectionPushforwardMap v := by
  apply ObjectProperty.hom_ext
  ext U
  let V := op ((Opens.map (F.map A.unop.hom)).obj U.unop)
  let W := op ((Opens.map (F.map B.unop.hom)).obj U.unop)
  have hs := NatTrans.congr_app
    (congrArg (TopCat.Sheaf.forget C (F.obj A.unop.left)).map
      (system.stageMap_comp u.unop.left v.unop.left)) V
  change (system.stageMap (v.unop.left ≫ u.unop.left)).hom.app V =
    ((system.stageMap u.unop.left).hom.app V ≫
      (system.stageMap v.unop.left).hom.app ((Opens.map (F.map u.unop.left)).op.obj V)) ≫
        (TopCat.Presheaf.pushforwardEq (F.map_comp v.unop.left u.unop.left)
          (system.stageSheaf D.unop.left).presheaf).inv.app V at hs
  change (system.stageMap (v.unop.left ≫ u.unop.left)).hom.app V ≫
      (TopCat.Presheaf.pushforwardEq (projectionPushforwardMap_eq (u ≫ v))
        (system.stageSheaf D.unop.left).presheaf).inv.app U =
    ((system.stageMap u.unop.left).hom.app V ≫
      (TopCat.Presheaf.pushforwardEq (projectionPushforwardMap_eq u)
        (system.stageSheaf B.unop.left).presheaf).inv.app U) ≫
    ((system.stageMap v.unop.left).hom.app W ≫
      (TopCat.Presheaf.pushforwardEq (projectionPushforwardMap_eq v)
        (system.stageSheaf D.unop.left).presheaf).inv.app U)
  have hVW : (Opens.map (F.map u.unop.left)).op.obj V = W := by
    change op ((Opens.map (F.map u.unop.left ≫ F.map A.unop.hom)).obj U.unop) =
      op ((Opens.map (F.map B.unop.hom)).obj U.unop)
    rw [← projectionPushforwardMap_eq u]
  have hn := (system.stageMap v.unop.left).hom.naturality (eqToHom hVW)
  rw [hs]
  simp [TopCat.Presheaf.pushforwardEq, Category.assoc, reassoc_of% hn,
    ← Functor.map_comp]
  congr 3

/-- The diagram on `F.obj i` whose value at `a : j ⟶ i` is
`(pushforward C (F.map a)).obj (system.stageSheaf j)`. -/
noncomputable def projectionPushforwardDiagram (system : SheafSystem (C := C) F)
    (i : I) :
    (Over i)ᵒᵖ ⥤ (F.obj i).Sheaf C where
  obj A :=
    (pushforward C (F.map A.unop.hom)).obj (system.stageSheaf A.unop.left)
  map u := system.projectionPushforwardMap u
  map_id A := system.projectionPushforwardMap_id A
  map_comp u v := system.projectionPushforwardMap_comp u v

/-- The object of `projectionPushforwardDiagram` at `a : j ⟶ i` is
`(pushforward C (F.map a)).obj (system.stageSheaf j)`. -/
@[simp]
theorem projectionPushforwardDiagram_obj (system : SheafSystem (C := C) F)
    (i : I) (A : (Over i)ᵒᵖ) :
    (system.projectionPushforwardDiagram i).obj A =
      (pushforward C (F.map A.unop.hom)).obj (system.stageSheaf A.unop.left) := rfl

/-- The morphism of `projectionPushforwardDiagram` is the canonical map induced by the
compatible transition in the sheaf system. -/
@[simp]
theorem projectionPushforwardDiagram_map (system : SheafSystem (C := C) F)
    {i : I} {A B : (Over i)ᵒᵖ} (u : A ⟶ B) :
    (system.projectionPushforwardDiagram i).map u = system.projectionPushforwardMap u := rfl

section

variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ P Q, FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{w} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]

/-- The transition `F.map a`-map in pullback form
`(F.map a)⁻¹ 𝓕ᵢ ⟶ 𝓕ⱼ`. -/
noncomputable def stagePullbackMap (system : SheafSystem (C := C) F) {j i : I} (a : j ⟶ i) :
    ((F.map a)⁻¹).obj (system.stageSheaf i) ⟶ system.stageSheaf j :=
  ((pullbackPushforwardAdjunction C (F.map a)).homEquiv
    (system.stageSheaf i) (system.stageSheaf j)).symm (system.stageMap a)

end

/-- For `A = (a : j ⟶ i)` in `Over i`, the inverse image `fₐ⁻¹(U)` on `F.obj j`. -/
abbrev projectionOpen (i : I) (U : Opens (F.obj i)) (A : Over i) :
    Opens (F.obj A.left) :=
  (Opens.map (F.map A.hom)).obj U

/-- A morphism in `Over i` identifies the source projection open with the inverse image of the
target projection open. -/
theorem projectionOpen_le (i : I) (U : Opens (F.obj i))
    {A B : Over i} (φ : A ⟶ B) :
    projectionOpen i U A ≤
      (Opens.map (F.map φ.left)).obj (projectionOpen i U B) := by
  change (Opens.map (F.map A.hom)).obj U ≤
    (Opens.map (F.map φ.left ≫ F.map B.hom)).obj U
  rw [← F.map_comp, Over.w φ]

/-- The restriction map on stagewise sections induced by a morphism in `Over i`. -/
noncomputable def projectionOpenSectionsMap (system : SheafSystem (C := C) F)
    (i : I) (U : Opens (F.obj i)) {A B : Over i} (φ : A ⟶ B) :
    (system.stageSheaf B.left).presheaf.obj (op (projectionOpen i U B)) ⟶
      (system.stageSheaf A.left).presheaf.obj (op (projectionOpen i U A)) :=
  (ContinuousMapSheafMapFamily.homEquiv (system.stageMap φ.left)).app
    (projectionOpen i U A) (projectionOpen i U B) (projectionOpen_le i U φ)

/-- The section transition is the component of the pushforward transition at the chosen open. -/
theorem projectionOpenSectionsMap_eq_app (system : SheafSystem (C := C) F)
    (i : I) (U : Opens (F.obj i)) {A B : Over i} (φ : A ⟶ B) :
    system.projectionOpenSectionsMap i U φ =
      (system.projectionPushforwardMap φ.op).1.app (op U) := by
  dsimp [projectionOpenSectionsMap, ContinuousMapSheafMapFamily.homEquiv,
    ContinuousMapSheafMapFamily.ofHom, TopCat.Presheaf.PushforwardHomFamily.ofHom,
    TopCat.Presheaf.PushforwardHomFamily.ofHomApp, projectionPushforwardMap,
    TopCat.Presheaf.pushforwardEq]
  congr 2

/-- Stagewise section transitions preserve identity arrows. -/
theorem projectionOpenSectionsMap_id (system : SheafSystem (C := C) F)
    (i : I) (U : Opens (F.obj i)) (A : Over i) :
    system.projectionOpenSectionsMap i U (𝟙 A) = 𝟙 _ := by
  rw [projectionOpenSectionsMap_eq_app]
  change (system.projectionPushforwardMap (𝟙 (op A))).1.app (op U) = 𝟙 _
  rw [projectionPushforwardMap_id]
  rfl

/-- Stagewise section transitions preserve composition contravariantly. -/
theorem projectionOpenSectionsMap_comp (system : SheafSystem (C := C) F)
    (i : I) (U : Opens (F.obj i)) {A B D : Over i}
    (φ : A ⟶ B) (ψ : B ⟶ D) :
    system.projectionOpenSectionsMap i U (φ ≫ ψ) =
      system.projectionOpenSectionsMap i U ψ ≫
        system.projectionOpenSectionsMap i U φ := by
  rw [projectionOpenSectionsMap_eq_app, projectionOpenSectionsMap_eq_app,
    projectionOpenSectionsMap_eq_app]
  change (system.projectionPushforwardMap (ψ.op ≫ φ.op)).1.app (op U) = _
  rw [projectionPushforwardMap_comp]
  rfl

/-- The diagram `(a : j ⟶ i) ↦ 𝓕ⱼ(fₐ⁻¹(U))` of stagewise sections. -/
noncomputable def projectionOpenSectionDiagram (system : SheafSystem (C := C) F)
    (i : I) (U : Opens (F.obj i)) :
    (Over i)ᵒᵖ ⥤ C where
  obj A :=
    (system.stageSheaf A.unop.left).presheaf.obj
      (op (projectionOpen i U A.unop))
  map φ := system.projectionOpenSectionsMap i U φ.unop
  map_id A := system.projectionOpenSectionsMap_id i U A.unop
  map_comp φ ψ := system.projectionOpenSectionsMap_comp i U ψ.unop φ.unop

section

variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ P Q, FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{w} C FC]
variable [HasColimits C] [HasLimits C]
variable [PreservesLimits (CategoryTheory.forget C)]
variable [PreservesFilteredColimits (CategoryTheory.forget C)]
variable [(CategoryTheory.forget C).ReflectsIsomorphisms]
variable [HasLimit F]

/-- The canonical transition between the pullbacks of stage sheaves to the limit space. -/
noncomputable def limitPullbackMap (system : SheafSystem (C := C) F) {A B : Iᵒᵖ} (a : A ⟶ B) :
    ((limit.π F A.unop)⁻¹).obj (system.stageSheaf A.unop) ⟶
      ((limit.π F B.unop)⁻¹).obj (system.stageSheaf B.unop) :=
  eqToHom
      (congrArg
        (fun q : limit F ⟶ F.obj A.unop ↦
          ((q⁻¹).obj (system.stageSheaf A.unop)))
        (limit.w F a.unop).symm) ≫
    (pullbackComp (A := C)
      (limit.π F B.unop) (F.map a.unop)).inv.app (system.stageSheaf A.unop) ≫
    ((limit.π F B.unop)⁻¹).map (system.stagePullbackMap a.unop)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackComp_inv_unit {X Y Z : TopCat.{w}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (S : Z.Sheaf C) :
    (pullbackPushforwardAdjunction C (f ≫ g)).unit.app S ≫
        (pushforward C (f ≫ g)).map ((pullbackComp (A := C) f g).inv.app S) =
      (pullbackPushforwardAdjunction C g).unit.app S ≫
        (pushforward C g).map
          ((pullbackPushforwardAdjunction C f).unit.app ((g⁻¹).obj S)) := by
  change (pullbackPushforwardAdjunction C (f ≫ g)).unit.app S ≫
      (pushforward C (f ≫ g)).map
        ((Adjunction.leftAdjointUniq (pullbackPushforwardAdjunction C (f ≫ g))
          ((pullbackPushforwardAdjunction C g).comp
            (pullbackPushforwardAdjunction C f))).hom.app S) = _
  rw [Adjunction.unit_leftAdjointUniq_hom_app, Adjunction.comp_unit_app]

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackMap_mate {X Y Z : TopCat.{w}}
    (p : X ⟶ Z) (q : X ⟶ Y) (f : Y ⟶ Z) (h : q ≫ f = p)
    (S : Z.Sheaf C) (T : Y.Sheaf C) (α : S ⟶ (pushforward C f).obj T) :
    (pullbackPushforwardAdjunction C p).homEquiv S ((q⁻¹).obj T)
        (eqToHom (congrArg (fun k : X ⟶ Z ↦ ((k⁻¹).obj S)) h.symm) ≫
          (pullbackComp (A := C) q f).inv.app S ≫
            (q⁻¹).map ((pullbackPushforwardAdjunction C f).homEquiv S T |>.symm α)) =
      α ≫ (pushforward C f).map
          ((pullbackPushforwardAdjunction C q).unit.app T) ≫
        eqToHom (congrArg (fun k : X ⟶ Z ↦
          (pushforward C k).obj ((q⁻¹).obj T)) h) := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change (pullbackPushforwardAdjunction C (q ≫ f)).homEquiv S ((q⁻¹).obj T)
      ((pullbackComp (A := C) q f).inv.app S ≫
        (q⁻¹).map (((pullbackPushforwardAdjunction C f).homEquiv S T).symm α)) =
    α ≫ (pushforward C f).map ((pullbackPushforwardAdjunction C q).unit.app T)
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_unit,
    pullbackComp_inv_unit]
  change ((pullbackPushforwardAdjunction C f).unit.app S ≫
      (pushforward C f).map
        ((pullbackPushforwardAdjunction C q).unit.app ((f⁻¹).obj S))) ≫
      (pushforward C f).map (((q⁻¹) ⋙ pushforward C q).map
        (((pullbackPushforwardAdjunction C f).homEquiv S T).symm α)) = _
  rw [Category.assoc, ← Functor.map_comp,
    ← (pullbackPushforwardAdjunction C q).unit.naturality,
    Functor.map_comp]
  simp only [Functor.id_map]
  rw [← Category.assoc]
  change ((pullbackPushforwardAdjunction C f).homEquiv S T
      (((pullbackPushforwardAdjunction C f).homEquiv S T).symm α)) ≫
      (pushforward C f).map ((pullbackPushforwardAdjunction C q).unit.app T) = _
  rw [Equiv.apply_symm_apply]

/-- The limit pullback transition is the adjoint transpose of the stage transition followed by
the unit for the limit projection. -/
theorem limitPullbackMap_mate (system : SheafSystem (C := C) F)
    {A B : Iᵒᵖ} (a : A ⟶ B) :
    (pullbackPushforwardAdjunction C (limit.π F A.unop)).homEquiv _ _
        (system.limitPullbackMap a) =
      system.stageMap a.unop ≫
        (pushforward C (F.map a.unop)).map
          ((pullbackPushforwardAdjunction C (limit.π F B.unop)).unit.app
            (system.stageSheaf B.unop)) ≫
        eqToHom (congrArg (fun k ↦ (pushforward C k).obj
          (((limit.π F B.unop)⁻¹).obj (system.stageSheaf B.unop)))
          (limit.w F a.unop)) := by
  exact pullbackMap_mate _ _ _ (limit.w F a.unop) _ _ _

omit [HasColimits C] [HasLimits C] in
private theorem pushforward_eqToHom_app {X Y : TopCat.{w}}
    {f g : X ⟶ Y} (h : f = g) (S : X.Sheaf C) (U : (Opens Y)ᵒᵖ) :
    (eqToHom (congrArg (fun k ↦ (pushforward C k).obj S) h)).hom.app U =
      S.presheaf.map (eqToHom (congrArg (fun k ↦ (Opens.map k).op.obj U) h)) := by
  subst g
  change 𝟙 _ = S.presheaf.map (𝟙 _)
  exact (S.presheaf.map_id _).symm

omit [HasColimits C] [HasLimits C] in
private theorem presheaf_pushforwardEq_inv_app {X Y : TopCat.{w}}
    {f g : X ⟶ Y} (h : f = g) (S : X.Presheaf C) (U : (Opens Y)ᵒᵖ) :
    (TopCat.Presheaf.pushforwardEq h S).inv.app U =
      S.map (eqToHom (congrArg (fun k : X ⟶ Y ↦ (Opens.map k).op.obj U) h.symm)) := by
  dsimp [TopCat.Presheaf.pushforwardEq]
  rw [CategoryTheory.Functor.whiskerRight_app]
  apply congrArg S.map
  exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- Pullback transitions on the limit space preserve identity arrows. -/
theorem limitPullbackMap_id (system : SheafSystem (C := C) F) (A : Iᵒᵖ) :
    system.limitPullbackMap (𝟙 A) = 𝟙 _ := by
  apply (pullbackPushforwardAdjunction C (limit.π F A.unop)).homEquiv _ _ |>.injective
  rw [limitPullbackMap_mate, Adjunction.homEquiv_id]
  simp only [unop_id]
  rw [system.stageMap_id]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  let S := system.stageSheaf A.unop
  let P := ((limit.π F A.unop)⁻¹).obj S
  let η := (pullbackPushforwardAdjunction C (limit.π F A.unop)).unit.app S
  let V := (Opens.map (F.map (𝟙 A.unop))).op.obj U
  have hUV : U = V := by
    dsimp [V]
    rw [F.map_id]
    rfl
  have hn := η.hom.naturality (eqToHom hUV)
  change S.presheaf.map (eqToHom hUV) ≫ η.hom.app V =
    η.hom.app U ≫ P.presheaf.map ((Opens.map (limit.π F A.unop)).op.map
      (eqToHom hUV)) at hn
  change ((TopCat.Presheaf.Pushforward.id S.presheaf).inv.app U ≫
      (TopCat.Presheaf.pushforwardEq (F.map_id A.unop) S.presheaf).inv.app U) ≫
      η.hom.app V ≫
      (eqToHom (congrArg (fun k ↦ (pushforward C k).obj P)
        (limit.w F (𝟙 A.unop)))).hom.app U = η.hom.app U
  rw [pushforward_eqToHom_app (limit.w F (𝟙 A.unop)) P U,
    presheaf_pushforwardEq_inv_app (F.map_id A.unop) S.presheaf U]
  have hm (g : (Opens.map (limit.π F A.unop)).op.obj U ⟶
      (Opens.map (limit.π F A.unop)).op.obj U) : P.presheaf.map g = 𝟙 _ := by
    rw [Subsingleton.elim g (𝟙 _)]
    exact P.presheaf.map_id _
  simp [reassoc_of% hn, ← Functor.map_comp, hm]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- Pullback transitions on the limit space preserve composition. -/
theorem limitPullbackMap_comp (system : SheafSystem (C := C) F)
    {A B D : Iᵒᵖ} (a : A ⟶ B) (b : B ⟶ D) :
    system.limitPullbackMap (a ≫ b) =
      system.limitPullbackMap a ≫ system.limitPullbackMap b := by
  apply (pullbackPushforwardAdjunction C (limit.π F A.unop)).homEquiv _ _ |>.injective
  rw [Adjunction.homEquiv_naturality_right, limitPullbackMap_mate, limitPullbackMap_mate]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  let V := (Opens.map (F.map a.unop)).op.obj U
  let W := (Opens.map (F.map b.unop)).op.obj V
  let T := (Opens.map (F.map (b.unop ≫ a.unop))).op.obj U
  have hPQ : (Opens.map (limit.π F B.unop)).op.obj V =
      (Opens.map (limit.π F A.unop)).op.obj U := by
    change (Opens.map (limit.π F B.unop ≫ F.map a.unop)).op.obj U = _
    rw [limit.w]
  have hn := (system.limitPullbackMap b).hom.naturality (eqToHom hPQ)
  have hWT : W = T := by
    change (Opens.map (F.map b.unop ≫ F.map a.unop)).op.obj U = _
    rw [← F.map_comp]
  have hη := ((pullbackPushforwardAdjunction C (limit.π F D.unop)).unit.app
    (system.stageSheaf D.unop)).hom.naturality (eqToHom hWT)
  have hs := NatTrans.congr_app
    (congrArg (TopCat.Sheaf.forget C (F.obj A.unop)).map
      (system.stageMap_comp a.unop b.unop)) U
  change (system.stageMap (b.unop ≫ a.unop)).hom.app U =
    ((system.stageMap a.unop).hom.app U ≫ (system.stageMap b.unop).hom.app V) ≫
      (TopCat.Presheaf.pushforwardEq (F.map_comp b.unop a.unop)
        (system.stageSheaf D.unop).presheaf).inv.app U at hs
  have hb := NatTrans.congr_app
    (congrArg (TopCat.Sheaf.forget C (F.obj B.unop)).map
      (system.limitPullbackMap_mate b)) V
  simp only [Adjunction.homEquiv_unit] at hb
  change ((pullbackPushforwardAdjunction C (limit.π F B.unop)).unit.app
      (system.stageSheaf B.unop)).hom.app V ≫
        (system.limitPullbackMap b).hom.app ((Opens.map (limit.π F B.unop)).op.obj V) =
    (system.stageMap b.unop).hom.app V ≫
      ((pullbackPushforwardAdjunction C (limit.π F D.unop)).unit.app
        (system.stageSheaf D.unop)).hom.app W ≫
      (eqToHom (congrArg (fun k ↦ (pushforward C k).obj
        (((limit.π F D.unop)⁻¹).obj (system.stageSheaf D.unop)))
        (limit.w F b.unop))).hom.app V at hb
  change (system.stageMap (b.unop ≫ a.unop)).hom.app U ≫
      ((pullbackPushforwardAdjunction C (limit.π F D.unop)).unit.app
        (system.stageSheaf D.unop)).hom.app T ≫
      (eqToHom (congrArg (fun k ↦ (pushforward C k).obj
        (((limit.π F D.unop)⁻¹).obj (system.stageSheaf D.unop)))
        (limit.w F (b.unop ≫ a.unop)))).hom.app U =
    ((system.stageMap a.unop).hom.app U ≫
      ((pullbackPushforwardAdjunction C (limit.π F B.unop)).unit.app
        (system.stageSheaf B.unop)).hom.app V ≫
      (eqToHom (congrArg (fun k ↦ (pushforward C k).obj
        (((limit.π F B.unop)⁻¹).obj (system.stageSheaf B.unop)))
        (limit.w F a.unop))).hom.app U) ≫
      (system.limitPullbackMap b).hom.app ((Opens.map (limit.π F A.unop)).op.obj U)
  change (system.stageSheaf D.unop).presheaf.map (eqToHom hWT) ≫
      ((pullbackPushforwardAdjunction C (limit.π F D.unop)).unit.app
        (system.stageSheaf D.unop)).hom.app T =
    ((pullbackPushforwardAdjunction C (limit.π F D.unop)).unit.app
      (system.stageSheaf D.unop)).hom.app W ≫
      (((limit.π F D.unop)⁻¹).obj (system.stageSheaf D.unop)).presheaf.map
        ((Opens.map (limit.π F D.unop)).op.map (eqToHom hWT)) at hη
  change (((limit.π F B.unop)⁻¹).obj (system.stageSheaf B.unop)).presheaf.map
      (eqToHom hPQ) ≫
      (system.limitPullbackMap b).hom.app ((Opens.map (limit.π F A.unop)).op.obj U) =
    (system.limitPullbackMap b).hom.app ((Opens.map (limit.π F B.unop)).op.obj V) ≫
      (((limit.π F D.unop)⁻¹).obj (system.stageSheaf D.unop)).presheaf.map
        (eqToHom hPQ) at hn
  rw [pushforward_eqToHom_app (limit.w F b.unop)
    (((limit.π F D.unop)⁻¹).obj (system.stageSheaf D.unop)) V] at hb
  rw [pushforward_eqToHom_app (limit.w F (b.unop ≫ a.unop))
      (((limit.π F D.unop)⁻¹).obj (system.stageSheaf D.unop)) U,
    pushforward_eqToHom_app (limit.w F a.unop)
      (((limit.π F B.unop)⁻¹).obj (system.stageSheaf B.unop)) U]
  simp only [Category.assoc]
  rw [hn, reassoc_of% hb, hs,
    presheaf_pushforwardEq_inv_app (F.map_comp b.unop a.unop)
      (system.stageSheaf D.unop).presheaf U]
  simp [Category.assoc, reassoc_of% hη, ← Functor.map_comp]
  congr 4

/-- The canonical diagram `i ↦ pᵢ⁻¹ 𝓕ᵢ` of sheaves on the inverse-limit space. -/
noncomputable def limitPullbackDiagram (system : SheafSystem (C := C) F) :
    Iᵒᵖ ⥤ (limit F).Sheaf C where
  obj A := ((limit.π F A.unop)⁻¹).obj (system.stageSheaf A.unop)
  map a := system.limitPullbackMap a
  map_id A := system.limitPullbackMap_id A
  map_comp a b := system.limitPullbackMap_comp a b

/-- The canonical colimit sheaf `colimᵢ pᵢ⁻¹ 𝓕ᵢ` on the inverse-limit space. -/
noncomputable abbrev colimitSheaf (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram] :
    (limit F).Sheaf C :=
  colimit system.limitPullbackDiagram

/-- The canonical map from the pushforward of a stage sheaf along its projection to the
pushforward of the colimit sheaf along the corresponding limit projection. -/
noncomputable def projectionPushforwardToColimitMap (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) (A : (Over i)ᵒᵖ) :
    (pushforward C (F.map A.unop.hom)).obj (system.stageSheaf A.unop.left) ⟶
      (pushforward C (limit.π F i)).obj system.colimitSheaf :=
  (pushforward C (F.map A.unop.hom)).map
      ((pullbackPushforwardAdjunction C (limit.π F A.unop.left)).unit.app
        (system.stageSheaf A.unop.left)) ≫
    eqToHom
      (congrArg
        (fun f ↦ (pushforward C f).obj
          (system.limitPullbackDiagram.obj (op A.unop.left)))
        (limit.w F A.unop.hom)) ≫
    (pushforward C (limit.π F i)).map
      (colimit.ι system.limitPullbackDiagram (op A.unop.left))

set_option backward.isDefEq.respectTransparency false in
/-- The maps from pushforwarded stage sheaves to the pushforward of the colimit sheaf are
compatible with morphisms in the over category. -/
theorem projectionPushforwardToColimitMap_naturality (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) {A B : (Over i)ᵒᵖ} (u : A ⟶ B) :
    system.projectionPushforwardMap u ≫ system.projectionPushforwardToColimitMap i B =
      system.projectionPushforwardToColimitMap i A ≫
        ((Functor.const (Over i)ᵒᵖ).obj
          ((pushforward C (limit.π F i)).obj system.colimitSheaf)).map u := by
  let a := u.unop.left.op
  let LA := ((limit.π F A.unop.left)⁻¹).obj (system.stageSheaf A.unop.left)
  let LB := ((limit.π F B.unop.left)⁻¹).obj (system.stageSheaf B.unop.left)
  let ηA := (pullbackPushforwardAdjunction C (limit.π F A.unop.left)).unit.app
    (system.stageSheaf A.unop.left)
  let ηB := (pullbackPushforwardAdjunction C (limit.π F B.unop.left)).unit.app
    (system.stageSheaf B.unop.left)
  let κA := colimit.ι system.limitPullbackDiagram (op A.unop.left)
  let κB := colimit.ι system.limitPullbackDiagram (op B.unop.left)
  have hc := colimit.w system.limitPullbackDiagram a
  change system.limitPullbackMap a ≫ κB = κA at hc
  have hm := (pullbackPushforwardAdjunction C (limit.π F A.unop.left)).homEquiv_naturality_right
    (system.limitPullbackMap a) κB
  rw [hc] at hm
  have ht := congrArg (fun t ↦ t ≫ (pushforward C (limit.π F A.unop.left)).map κB)
    (system.limitPullbackMap_mate a)
  have hm' := hm.trans ht
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  let V := (Opens.map (F.map A.unop.hom)).op.obj U
  let VB := (Opens.map (F.map B.unop.hom)).op.obj U
  let V₀ := (Opens.map (F.map u.unop.left)).op.obj V
  let PA := (Opens.map (limit.π F A.unop.left)).op.obj V
  let Q := (Opens.map (limit.π F i)).op.obj U
  have h := NatTrans.congr_app
    (congrArg (TopCat.Sheaf.forget C (F.obj A.unop.left)).map hm') V
  change ηA.hom.app V ≫ κA.hom.app PA =
    ((system.stageMap u.unop.left).hom.app V ≫ ηB.hom.app V₀ ≫
      (eqToHom (congrArg (fun k ↦ (pushforward C k).obj LB)
        (limit.w F u.unop.left))).hom.app V) ≫ κB.hom.app PA at h
  have hVB : V₀ = VB := by
    change (Opens.map (F.map u.unop.left ≫ F.map A.unop.hom)).op.obj U = _
    rw [← projectionPushforwardMap_eq u]
  have hη := ηB.hom.naturality (eqToHom hVB)
  change (system.stageSheaf B.unop.left).presheaf.map (eqToHom hVB) ≫ ηB.hom.app VB =
    ηB.hom.app V₀ ≫ LB.presheaf.map
      ((Opens.map (limit.π F B.unop.left)).op.map (eqToHom hVB)) at hη
  change ((system.stageMap u.unop.left).hom.app V ≫
      (TopCat.Presheaf.pushforwardEq (projectionPushforwardMap_eq u)
        (system.stageSheaf B.unop.left).presheaf).inv.app U) ≫
    (ηB.hom.app VB ≫
      (eqToHom (congrArg (fun k ↦ (pushforward C k).obj LB)
        (limit.w F B.unop.hom))).hom.app U ≫ κB.hom.app Q) =
    (ηA.hom.app V ≫
      (eqToHom (congrArg (fun k ↦ (pushforward C k).obj LA)
        (limit.w F A.unop.hom))).hom.app U ≫ κA.hom.app Q) ≫ 𝟙 _
  let PB := (Opens.map (limit.π F B.unop.left)).op.obj VB
  let P₀ := (Opens.map (limit.π F B.unop.left)).op.obj V₀
  have hAQ : PA = Q := by
    change (Opens.map (limit.π F A.unop.left ≫ F.map A.unop.hom)).op.obj U = _
    rw [limit.w]
  have hBQ : PB = Q := by
    change (Opens.map (limit.π F B.unop.left ≫ F.map B.unop.hom)).op.obj U = _
    rw [limit.w]
  have ha : P₀ = PA := by
    change (Opens.map (limit.π F B.unop.left ≫ F.map u.unop.left)).op.obj V = _
    rw [limit.w]
  have hκA := κA.hom.naturality (eqToHom hAQ)
  change LA.presheaf.map (eqToHom hAQ) ≫ κA.hom.app Q =
    κA.hom.app PA ≫ system.colimitSheaf.presheaf.map (eqToHom hAQ) at hκA
  have hκBQ := κB.hom.naturality (eqToHom hBQ)
  change LB.presheaf.map (eqToHom hBQ) ≫ κB.hom.app Q =
    κB.hom.app PB ≫ system.colimitSheaf.presheaf.map (eqToHom hBQ) at hκBQ
  have hκBa := κB.hom.naturality (eqToHom ha)
  change LB.presheaf.map (eqToHom ha) ≫ κB.hom.app PA =
    κB.hom.app P₀ ≫ system.colimitSheaf.presheaf.map (eqToHom ha) at hκBa
  have hκB₀ := κB.hom.naturality
    ((Opens.map (limit.π F B.unop.left)).op.map (eqToHom hVB))
  change LB.presheaf.map
      ((Opens.map (limit.π F B.unop.left)).op.map (eqToHom hVB)) ≫ κB.hom.app PB =
    κB.hom.app P₀ ≫ system.colimitSheaf.presheaf.map
      ((Opens.map (limit.π F B.unop.left)).op.map (eqToHom hVB)) at hκB₀
  rw [pushforward_eqToHom_app (limit.w F u.unop.left) LB V] at h
  rw [pushforward_eqToHom_app (limit.w F B.unop.hom) LB U,
    pushforward_eqToHom_app (limit.w F A.unop.hom) LA U,
    presheaf_pushforwardEq_inv_app (projectionPushforwardMap_eq u)
      (system.stageSheaf B.unop.left).presheaf U]
  simp only [Category.assoc] at h ⊢
  rw [hκBa] at h
  rw [reassoc_of% hη, hκBQ, reassoc_of% hκB₀, reassoc_of% hκA,
    reassoc_of% h]
  simp [← Functor.map_comp]
  congr 4

/-- The cocone from the pushforwarded stage-sheaf diagram on `F.obj i` to the pushforward of
the canonical colimit sheaf along the limit projection `pᵢ`. -/
noncomputable def projectionPushforwardToColimitCocone (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) :
    Cocone (system.projectionPushforwardDiagram i) where
  pt := (pushforward C (limit.π F i)).obj system.colimitSheaf
  ι :=
    { app := fun A ↦ system.projectionPushforwardToColimitMap i A
      naturality := fun {_ _} u ↦
        system.projectionPushforwardToColimitMap_naturality i u }

/-- The universal comparison from the colimit of the pushforwarded stage-sheaf diagram on
`F.obj i` to the pushforward of the canonical colimit sheaf along `pᵢ`. -/
noncomputable def projectionPushforwardToColimitComparison (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) [HasColimit (system.projectionPushforwardDiagram i)] :
    colimit (system.projectionPushforwardDiagram i) ⟶
      (pushforward C (limit.π F i)).obj system.colimitSheaf :=
  colimit.desc (system.projectionPushforwardDiagram i)
    (system.projectionPushforwardToColimitCocone i)

/-- The inverse image `pᵢ⁻¹(U)` on the inverse-limit space. -/
abbrev limitProjectionOpen (i : I) (U : Opens (F.obj i)) :
    Opens (limit F : TopCat.{w}) :=
  (Opens.map (limit.π F i)).obj U

/-- The inverse image `pᵢ⁻¹(U)` is contained in the pullback along `pⱼ` of
`fₐ⁻¹(U)` for every `A = (a : j ⟶ i)`. -/
theorem limitProjectionOpen_le (i : I) (U : Opens (F.obj i)) (A : Over i) :
    limitProjectionOpen i U ≤
      (Opens.map (limit.π F A.left)).obj (projectionOpen i U A) := by
  change (Opens.map (limit.π F i)).obj U ≤
    (Opens.map (limit.π F A.left ≫ F.map A.hom)).obj U
  rw [limit.w F A.hom]

/-- A section of `𝓕ⱼ` on `fₐ⁻¹(U)` maps canonically to a section of
`pⱼ⁻¹ 𝓕ⱼ` on `pᵢ⁻¹(U)`. -/
noncomputable def projectionOpenSectionsToPullbackMap (system : SheafSystem (C := C) F)
    (i : I) (U : Opens (F.obj i)) (A : Over i) :
    (system.stageSheaf A.left).presheaf.obj (op (projectionOpen i U A)) ⟶
      (((limit.π F A.left)⁻¹).obj (system.stageSheaf A.left)).presheaf.obj
        (op (limitProjectionOpen i U)) :=
  (ContinuousMapSheafMapFamily.homEquiv
    ((pullbackPushforwardAdjunction C (limit.π F A.left)).unit.app
      (system.stageSheaf A.left))).app
        (limitProjectionOpen i U) (projectionOpen i U A)
        (limitProjectionOpen_le i U A)

/-- The cocone leg from stagewise sections to sections of the colimit sheaf on `pᵢ⁻¹(U)`. -/
noncomputable def projectionOpenSectionsToColimitMap (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) (U : Opens (F.obj i)) (A : Over i) :
    (system.stageSheaf A.left).presheaf.obj (op (projectionOpen i U A)) ⟶
      system.colimitSheaf.presheaf.obj (op (limitProjectionOpen i U)) :=
  system.projectionOpenSectionsToPullbackMap i U A ≫
    (colimit.ι system.limitPullbackDiagram (op A.left)).1.app
      (op (limitProjectionOpen i U))

private theorem sheaf_eqToHom_app {D : Type (w + 1)} [Category.{w} D]
    {X : TopCat.{w}} {S T : X.Sheaf D} (h : S = T) (U : (Opens X)ᵒᵖ) :
    (eqToHom h : S ⟶ T).hom.app U =
      eqToHom (congrArg (fun Q : X.Sheaf D ↦ Q.presheaf.obj U) h) := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The colimit section map is the component of the pushforward cocone leg. -/
theorem projectionOpenSectionsToColimitMap_eq_app (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) (U : Opens (F.obj i)) (A : Over i) :
    system.projectionOpenSectionsToColimitMap i U A =
      (system.projectionPushforwardToColimitMap i (op A)).1.app (op U) := by
  let P := ((limit.π F A.left)⁻¹).obj (system.stageSheaf A.left)
  let e := congrArg
    (fun f ↦ (pushforward C f).obj
      (system.limitPullbackDiagram.obj (op A.left))) (limit.w F A.hom)
  have he : (Opens.map (limit.π F A.left)).obj (projectionOpen i U A) =
      limitProjectionOpen i U := by
    change (Opens.map (limit.π F A.left ≫ F.map A.hom)).obj U = _
    rw [limit.w]
  have hm : P.presheaf.map (homOfLE (limitProjectionOpen_le i U A)).op =
      (eqToHom e).hom.app (op U) := by
    rw [sheaf_eqToHom_app]
    change P.presheaf.map (homOfLE (limitProjectionOpen_le i U A)).op =
      eqToHom (congrArg (fun V ↦ P.presheaf.obj (op V)) he)
    rw [show (homOfLE (limitProjectionOpen_le i U A)).op =
        eqToHom (congrArg op he) from Subsingleton.elim _ _, eqToHom_map]
  change (((pullbackPushforwardAdjunction C (limit.π F A.left)).unit.app
      (system.stageSheaf A.left)).hom.app (op (projectionOpen i U A)) ≫
        P.presheaf.map (homOfLE (limitProjectionOpen_le i U A)).op) ≫
          (colimit.ι system.limitPullbackDiagram (op A.left)).hom.app
            (op (limitProjectionOpen i U)) =
    ((pullbackPushforwardAdjunction C (limit.π F A.left)).unit.app
      (system.stageSheaf A.left)).hom.app (op (projectionOpen i U A)) ≫
      (eqToHom e).hom.app (op U) ≫
        (colimit.ι system.limitPullbackDiagram (op A.left)).hom.app
          (op (limitProjectionOpen i U))
  rw [hm, Category.assoc]

/-- The maps from stagewise sections to the colimit sheaf are compatible with morphisms in
`Over i`. -/
theorem projectionOpenSectionsToColimitMap_naturality (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) (U : Opens (F.obj i)) {A B : Over i} (φ : A ⟶ B) :
    system.projectionOpenSectionsMap i U φ ≫
        system.projectionOpenSectionsToColimitMap i U A =
      system.projectionOpenSectionsToColimitMap i U B := by
  rw [projectionOpenSectionsMap_eq_app, projectionOpenSectionsToColimitMap_eq_app,
    projectionOpenSectionsToColimitMap_eq_app]
  have h := NatTrans.congr_app
    (congrArg (TopCat.Sheaf.forget C (F.obj i)).map
      (system.projectionPushforwardToColimitMap_naturality i φ.op)) (op U)
  change (system.projectionPushforwardMap φ.op).hom.app (op U) ≫
      (system.projectionPushforwardToColimitMap i (op A)).hom.app (op U) =
    (system.projectionPushforwardToColimitMap i (op B)).hom.app (op U) ≫ 𝟙 _ at h
  exact h.trans (Category.comp_id _)

/-- The legs from stagewise sections to colimit sections satisfy cocone naturality. -/
theorem projectionOpenSectionsCocone_naturality (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) (U : Opens (F.obj i)) {A B : (Over i)ᵒᵖ} (φ : A ⟶ B) :
    (system.projectionOpenSectionDiagram i U).map φ ≫
        system.projectionOpenSectionsToColimitMap i U B.unop =
      system.projectionOpenSectionsToColimitMap i U A.unop ≫
        ((Functor.const (Over i)ᵒᵖ).obj
          (system.colimitSheaf.presheaf.obj
            (op (limitProjectionOpen i U)))).map φ := by
  exact (system.projectionOpenSectionsToColimitMap_naturality i U φ.unop).trans
    (Category.comp_id (system.projectionOpenSectionsToColimitMap i U A.unop)).symm

/-- The canonical cocone from `(a : j ⟶ i) ↦ 𝓕ⱼ(fₐ⁻¹(U))` to sections of the colimit sheaf on
`pᵢ⁻¹(U)`. -/
noncomputable def projectionOpenSectionsCocone (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) (U : Opens (F.obj i)) :
    Cocone (system.projectionOpenSectionDiagram i U) where
  pt := system.colimitSheaf.presheaf.obj (op (limitProjectionOpen i U))
  ι :=
    { app := fun A ↦ system.projectionOpenSectionsToColimitMap i U A.unop
      naturality := fun {_ _} φ ↦
        system.projectionOpenSectionsCocone_naturality i U φ }

/-- The canonical comparison from stagewise sections to sections of the colimit sheaf. -/
noncomputable def projectionOpenSectionsComparison (system : SheafSystem (C := C) F)
    [HasColimit system.limitPullbackDiagram]
    (i : I) (U : Opens (F.obj i))
    [HasColimit (system.projectionOpenSectionDiagram i U)] :
    colimit (system.projectionOpenSectionDiagram i U) ⟶
      system.colimitSheaf.presheaf.obj (op (limitProjectionOpen i U)) :=
  colimit.desc (system.projectionOpenSectionDiagram i U)
    (system.projectionOpenSectionsCocone i U)

/-- For a cofiltered diagram of spectral spaces with spectral transition maps, the canonical
comparison from stagewise sections over a compact open to sections of the colimit sheaf is an
isomorphism. -/
theorem projectionOpenSectionsComparison_isIso (system : SheafSystem (C := C) F)
    [IsCofiltered I] [∀ j : I, SpectralSpace (F.obj j)]
    (hF : ∀ {j i : I} (a : j ⟶ i), IsSpectralMap (F.map a))
    [HasColimit system.limitPullbackDiagram]
    (i : I) (U : CompactOpens (F.obj i))
    [HasColimit (system.projectionOpenSectionDiagram i U.toOpens)] :
    IsIso (system.projectionOpenSectionsComparison i U.toOpens) := sorry

end

end SheafSystem

end TopCat.Sheaf.InverseLimit
