module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor

/-!
# The category and stack of algebraic-space torsors
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj MonoidalLeftAction
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Torsors

section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [HasPullbacks C]
variable {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
private theorem pullbackId_hom_fst (X : Over B) :
    (Over.pullbackId.app X).hom.left = pullback.fst X.hom (𝟙 B) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (𝟙 B))
    (Adjunction.id (C := Over B)) (Over.mapId B).symm.hom X
  simpa [Over.pullbackId, conjugateIsoEquiv] using congrArg (fun k ↦ k.left) h
private theorem pullbackComp_inv_fst (X : Over D) :
    ((Over.pullbackComp f g).app X).inv.left ≫ pullback.fst X.hom (f ≫ g) =
      pullback.fst _ f ≫ pullback.fst X.hom g := by
  have h := conjugateEquiv_counit
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g))
    (Over.mapPullbackAdj (f ≫ g)) (Over.mapComp f g).hom X
  simpa [Over.pullbackComp, conjugateIsoEquiv, Adjunction.comp_counit_app, Over.mapComp] using
    congrArg (fun k ↦ k.left) h
end

section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [HasPullbacks C]
variable {A B : C}
@[reassoc]
private theorem pullback_eqToHom_fst {f f' : A ⟶ B} (h : f = f') (X : Over B) :
    (eqToHom (congrArg (fun t ↦ (Over.pullback t).obj X) h)).left ≫
      pullback.fst X.hom f' = pullback.fst X.hom f := by
  subst f'
  simp

private theorem pullbackId_inv_fst (X : Over B) :
    (Over.pullbackId.app X).inv.left ≫ pullback.fst X.hom (𝟙 B) = 𝟙 X.left := by
  simpa only [Over.comp_left, pullbackId_hom_fst, Over.id_left, Functor.id_obj] using
    congrArg (fun k ↦ k.left) (Over.pullbackId.app X).inv_hom_id
end

section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [HasPullbacks C]
variable {A B D : C}
private theorem pullbackComp_hom_fst_fst (f : A ⟶ B) (g : B ⟶ D) (X : Over D) :
    ((Over.pullbackComp f g).app X).hom.left ≫
      pullback.fst ((Over.pullback g).obj X).hom f ≫ pullback.fst X.hom g =
      pullback.fst X.hom (f ≫ g) := by
  have h := conjugateEquiv_counit (Over.mapPullbackAdj (f ≫ g))
    ((Over.mapPullbackAdj f).comp (Over.mapPullbackAdj g)) (Over.mapComp f g).symm.hom X
  simpa [Over.pullbackComp, conjugateIsoEquiv, Adjunction.comp_counit_app, Over.mapComp]
    using congrArg (fun k ↦ k.left) h

private theorem pullbackComp_id_hom (g : A ⟶ B) (X : Over B) :
    eqToHom (congrArg (fun t ↦ (Over.pullback t).obj X) (Category.id_comp g).symm) ≫
      ((Over.pullbackComp (𝟙 A) g).app X).hom =
        (Over.pullbackId.app ((Over.pullback g).obj X)).inv := by
  apply (cancel_mono (Over.pullbackId.app ((Over.pullback g).obj X)).hom).mp
  simp only [Iso.inv_hom_id]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [Over.comp_left, Category.assoc, pullbackId_hom_fst,
      pullbackComp_hom_fst_fst, pullback_eqToHom_fst, Over.id_left, Category.id_comp]
  · simpa only [Over.comp_left, pullbackId_hom_fst, Over.id_left, Category.id_comp,
      Functor.id_obj, Over.pullback_obj_hom, Category.assoc] using
      (Over.w (eqToHom (congrArg (fun t ↦ (Over.pullback t).obj X)
        (Category.id_comp g).symm) ≫ ((Over.pullbackComp (𝟙 A) g).app X).hom ≫
          (Over.pullbackId.app ((Over.pullback g).obj X)).hom))

attribute [local instance] Over.cartesianMonoidalCategory

private theorem pullbackId_smul (M X : Over B) (s : M ⊗ X ⟶ X) :
    s ≫ (Over.pullbackId.app X).inv =
      ((Over.pullbackId.app M).inv ⊗ₘ (Over.pullbackId.app X).inv) ≫
        Functor.LaxMonoidal.μ (Over.pullback (𝟙 B)) M X ≫
          (Over.pullback (𝟙 B)).map s := by
  have h := NatTrans.IsMonoidal.tensor (τ := (Over.pullbackId (X := B)).inv) M X
  simp only [Functor.LaxMonoidal.id_μ, Category.id_comp] at h
  simpa only [Functor.id_map, Functor.id_obj, Iso.app_inv, Category.assoc] using
    (Over.pullbackId.inv.naturality s).trans
      (congrArg (fun k ↦ k ≫ (Over.pullback (𝟙 B)).map s) h)
end

section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [HasPullbacks C]
variable {A B D : C} (f : A ⟶ B) (g : B ⟶ D)
private theorem pullbackComp_map_fst {X : Over A} {Y : Over B} {Z : Over D}
    (a : X ⟶ (Over.pullback f).obj Y) (b : Y ⟶ (Over.pullback g).obj Z) :
    (a ≫ (Over.pullback f).map b ≫ ((Over.pullbackComp f g).app Z).inv).left ≫
      pullback.fst Z.hom (f ≫ g) =
        (a.left ≫ pullback.fst Y.hom f) ≫ (b.left ≫ pullback.fst Z.hom g) := by
  simp only [Over.comp_left, Category.assoc, pullbackComp_inv_fst,
    Over.pullback_map_left, pullback.lift_fst_assoc]

private theorem pullbackPullback_hom_ext {X : Over D} {W : Over A}
    {a b : W ⟶ (Over.pullback f).obj ((Over.pullback g).obj X)}
    (h : a.left ≫ pullback.fst ((Over.pullback g).obj X).hom f ≫ pullback.fst X.hom g =
      b.left ≫ pullback.fst ((Over.pullback g).obj X).hom f ≫ pullback.fst X.hom g) : a = b := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext (by simpa only [Category.assoc] using h)
    have hw := congrArg (fun k ↦ k ≫ f) ((Over.w a).trans (Over.w b).symm)
    simpa only [Over.pullback_obj_hom, Category.assoc, pullback.condition] using hw
  · exact (Over.w a).trans (Over.w b).symm

attribute [local instance] Over.cartesianMonoidalCategory

private theorem pullback_smul_comp {M₁ X₁ : Over A} {M₂ X₂ : Over B} {M₃ X₃ : Over D}
    (s₁ : M₁ ⊗ X₁ ⟶ X₁) (s₂ : M₂ ⊗ X₂ ⟶ X₂) (s₃ : M₃ ⊗ X₃ ⟶ X₃)
    (k₁ : M₁ ⟶ (Over.pullback f).obj M₂) (a₁ : X₁ ⟶ (Over.pullback f).obj X₂)
    (k₂ : M₂ ⟶ (Over.pullback g).obj M₃) (a₂ : X₂ ⟶ (Over.pullback g).obj X₃)
    (h₁ : s₁ ≫ a₁ = (k₁ ⊗ₘ a₁) ≫ Functor.LaxMonoidal.μ (Over.pullback f) M₂ X₂ ≫
      (Over.pullback f).map s₂)
    (h₂ : s₂ ≫ a₂ = (k₂ ⊗ₘ a₂) ≫ Functor.LaxMonoidal.μ (Over.pullback g) M₃ X₃ ≫
      (Over.pullback g).map s₃) :
    s₁ ≫ (a₁ ≫ (Over.pullback f).map a₂ ≫ ((Over.pullbackComp f g).app X₃).inv) =
      ((k₁ ≫ (Over.pullback f).map k₂ ≫ ((Over.pullbackComp f g).app M₃).inv) ⊗ₘ
        (a₁ ≫ (Over.pullback f).map a₂ ≫ ((Over.pullbackComp f g).app X₃).inv)) ≫
          Functor.LaxMonoidal.μ (Over.pullback (f ≫ g)) M₃ X₃ ≫
            (Over.pullback (f ≫ g)).map s₃ := by
  let F := Over.pullback f
  let H := Over.pullback g
  let K := Over.pullback (f ≫ g)
  let δ : H ⋙ F ⟶ K := (Over.pullbackComp f g).inv
  change s₁ ≫ (a₁ ≫ F.map a₂ ≫ δ.app X₃) =
    ((k₁ ≫ F.map k₂ ≫ δ.app M₃) ⊗ₘ (a₁ ≫ F.map a₂ ≫ δ.app X₃)) ≫
      Functor.LaxMonoidal.μ K M₃ X₃ ≫ K.map s₃
  calc
    _ = (k₁ ⊗ₘ a₁) ≫ Functor.LaxMonoidal.μ F M₂ X₂ ≫
        F.map (s₂ ≫ a₂) ≫ δ.app X₃ := by
      simp only [F, Functor.map_comp, ← Category.assoc, h₁]
    _ = (k₁ ⊗ₘ a₁) ≫ Functor.LaxMonoidal.μ F M₂ X₂ ≫
        F.map ((k₂ ⊗ₘ a₂) ≫ Functor.LaxMonoidal.μ H M₃ X₃ ≫ H.map s₃) ≫
          δ.app X₃ := by rw [h₂]
    _ = (k₁ ⊗ₘ a₁) ≫ (F.map k₂ ⊗ₘ F.map a₂) ≫
        Functor.LaxMonoidal.μ (H ⋙ F) M₃ X₃ ≫ (H ⋙ F).map s₃ ≫ δ.app X₃ := by
      simp only [Functor.map_comp, Category.assoc, Functor.LaxMonoidal.comp_μ,
        ← Functor.LaxMonoidal.μ_natural_assoc, Functor.comp_map]
      rfl
    _ = (k₁ ⊗ₘ a₁) ≫ (F.map k₂ ⊗ₘ F.map a₂) ≫
        Functor.LaxMonoidal.μ (H ⋙ F) M₃ X₃ ≫ δ.app (M₃ ⊗ X₃) ≫ K.map s₃ := by
      rw [δ.naturality]
    _ = (k₁ ⊗ₘ a₁) ≫ (F.map k₂ ⊗ₘ F.map a₂) ≫
        (δ.app M₃ ⊗ₘ δ.app X₃) ≫ Functor.LaxMonoidal.μ K M₃ X₃ ≫ K.map s₃ := by
      rw [NatTrans.IsMonoidal.tensor_assoc]
    _ = _ := by simp only [← tensorHom_comp_tensorHom, Category.assoc]

private theorem pullback_smul_cancel {M₁ X₁ : Over A} {M₂ X₂ : Over B} {M₃ X₃ : Over D}
    (s₁ : M₁ ⊗ X₁ ⟶ X₁) (s₂ : M₂ ⊗ X₂ ⟶ X₂) (s₃ : M₃ ⊗ X₃ ⟶ X₃)
    (k₁ : M₁ ⟶ (Over.pullback f).obj M₂) (a₁ : X₁ ⟶ (Over.pullback f).obj X₂)
    (k₂ : M₂ ⟶ (Over.pullback g).obj M₃) (a₂ : X₂ ⟶ (Over.pullback g).obj X₃)
    [IsIso a₁] [IsIso a₂]
    (h₂ : s₂ ≫ a₂ = (k₂ ⊗ₘ a₂) ≫ Functor.LaxMonoidal.μ (Over.pullback g) M₃ X₃ ≫
      (Over.pullback g).map s₃)
    (hc : s₁ ≫ (a₁ ≫ (Over.pullback f).map a₂ ≫ ((Over.pullbackComp f g).app X₃).inv) =
      ((k₁ ≫ (Over.pullback f).map k₂ ≫ ((Over.pullbackComp f g).app M₃).inv) ⊗ₘ
        (a₁ ≫ (Over.pullback f).map a₂ ≫ ((Over.pullbackComp f g).app X₃).inv)) ≫
          Functor.LaxMonoidal.μ (Over.pullback (f ≫ g)) M₃ X₃ ≫
            (Over.pullback (f ≫ g)).map s₃) :
    s₁ ≫ a₁ = (k₁ ⊗ₘ a₁) ≫ Functor.LaxMonoidal.μ (Over.pullback f) M₂ X₂ ≫
      (Over.pullback f).map s₂ := by
  let t := (k₁ ⊗ₘ a₁) ≫ Functor.LaxMonoidal.μ (Over.pullback f) M₂ X₂ ≫
    (Over.pullback f).map s₂
  have ht : (t ≫ inv a₁) ≫ a₁ = t := by simp
  have hc' := pullback_smul_comp f g (t ≫ inv a₁) s₂ s₃ k₁ a₁ k₂ a₂ ht h₂
  have hs : s₁ = t ≫ inv a₁ :=
    (cancel_mono (a₁ ≫ (Over.pullback f).map a₂ ≫
      ((Over.pullbackComp f g).app X₃).inv)).mp (hc.trans hc'.symm)
  rw [hs]
  exact ht
end


section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [HasPullbacks C]
attribute [local instance] Over.cartesianMonoidalCategory
variable {A B : C}
private theorem pullback_smul_transport (f g : A ⟶ B) (h : f = g)
    {M X : Over A} {N Y : Over B} (s : M ⊗ X ⟶ X) (t : N ⊗ Y ⟶ Y)
    (k : M ⟶ (Over.pullback f).obj N) (a : X ⟶ (Over.pullback f).obj Y)
    (ha : s ≫ a = (k ⊗ₘ a) ≫ Functor.LaxMonoidal.μ (Over.pullback f) N Y ≫
      (Over.pullback f).map t) :
    s ≫ (a ≫ eqToHom (congrArg (fun z ↦ (Over.pullback z).obj Y) h)) =
      ((k ≫ eqToHom (congrArg (fun z ↦ (Over.pullback z).obj N) h)) ⊗ₘ
        (a ≫ eqToHom (congrArg (fun z ↦ (Over.pullback z).obj Y) h))) ≫
          Functor.LaxMonoidal.μ (Over.pullback g) N Y ≫ (Over.pullback g).map t := by
  subst g
  simpa only [eqToHom_refl, Category.comp_id] using ha
end

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- An object of `G`-Torsors: a scheme `U` over `S`, a morphism `b : U ⟶ B`, and
an fppf `G_U`-torsor. -/
structure Object (G : GroupAlgebraicSpace B) where
  /-- The underlying scheme over `S`. -/
  U : Over S
  /-- The morphism `b : U ⟶ B` of algebraic spaces over `S`. -/
  b : ofOver U ⟶ B
  /-- The fppf `G_U`-torsor over `U`. -/
  X : Action (baseChange G b)
  /-- The action `X` is an fppf `G_U`-torsor in the sense of
  `IsStandardTorsor`. -/
  isTorsor : IsStandardTorsor (baseChange G b) X .fppf

variable {G : GroupAlgebraicSpace B}

/-- Assemble an object of `G`-Torsors from a scheme, a morphism to `B`, and an
fppf torsor. -/
def ofTorsor (U : Over S) (b : ofOver U ⟶ B) (X : Action (baseChange G b))
    (hX : IsStandardTorsor (baseChange G b) X .fppf) : Object G where
  U := U
  b := b
  X := X
  isTorsor := hX

/-- The constructor of `Object` stores the supplied scheme, morphism, torsor, and
fppf witness. -/
theorem ofTorsor_spec (U : Over S) (b : ofOver U ⟶ B)
    (X : Action (baseChange G b))
    (hX : IsStandardTorsor (baseChange G b) X .fppf) :
    (ofTorsor U b X hX).U = U ∧ (ofTorsor U b X hX).b = b ∧
      (ofTorsor U b X hX).X = X ∧ (ofTorsor U b X hX).isTorsor = hX :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Comparison of group objects `G_U` and the pullback of `G_{U'}` along `f`. -/
def groupCompare {ξ ξ' : Object G} (f : ξ.U ⟶ ξ'.U)
    (h : ξ.b = ofOverMap f ≫ ξ'.b) :
    (baseChange G ξ.b).X ⟶
      ((Over.pullback (ofOverMap f)).mapGrp.obj (baseChange G ξ'.b)).X :=
  eqToHom (congrArg (fun t ↦ (Over.pullback t).obj G.X) h) ≫
    ((Over.pullbackComp (ofOverMap f) ξ'.b).app G.X).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The group comparison preserves the projection to the original group. -/
theorem groupCompare_hom_fst_fst {ξ ξ' : Object G} (f : ξ.U ⟶ ξ'.U)
    (h : ξ.b = ofOverMap f ≫ ξ'.b) :
    (groupCompare f h).left ≫ pullback.fst ((Over.pullback ξ'.b).obj G.X).hom (ofOverMap f) ≫
      pullback.fst G.X.hom ξ'.b = pullback.fst G.X.hom ξ.b := by
  simp only [groupCompare, Over.comp_left, Category.assoc, pullbackComp_hom_fst_fst]
  exact pullback_eqToHom_fst h G.X

/-- An isomorphism of underlying objects over `U` is `G_U`-equivariant when it
intertwines the action morphisms after identifying the pulled-back group. -/
def IsEquivariant {ξ ξ' : Object G} (f : ξ.U ⟶ ξ'.U)
    (h : ξ.b = ofOverMap f ≫ ξ'.b)
    (g : ξ.X.X ≅ (Over.pullback (ofOverMap f)).obj ξ'.X.X) : Prop :=
  ξ.X.mod.smul ≫ g.hom =
    (groupCompare f h ⊗ₘ g.hom) ≫ (pullbackAction (ofOverMap f) (baseChange G ξ'.b) ξ'.X).mod.smul

/-- A morphism of `G`-Torsors: a map of schemes over `B` and an equivariant
isomorphism of `G_U`-torsors. -/
structure Hom {G : GroupAlgebraicSpace B} (ξ ξ' : Object G) where
  /-- The underlying morphism of schemes over `S`. -/
  f : ξ.U ⟶ ξ'.U
  /-- The morphism `f` lies over `B`. -/
  comm : ξ.b = ofOverMap f ≫ ξ'.b
  /-- The isomorphism of underlying objects after pullback along `f`. -/
  g : ξ.X.X ≅ (Over.pullback (ofOverMap f)).obj ξ'.X.X
  /-- The isomorphism `g` is `G_U`-equivariant. -/
  equivariant : IsEquivariant f comm g

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Torsor morphisms are determined by the base map and the map of total spaces. -/
theorem Hom.ext {ξ ξ' : Object G} {α β : Hom ξ ξ'} (hf : α.f = β.f)
    (hg : α.g.hom.left ≫ pullback.fst ξ'.X.X.hom (ofOverMap α.f) =
      β.g.hom.left ≫ pullback.fst ξ'.X.X.hom (ofOverMap β.f)) : α = β := by
  cases α with | mk f h g e =>
    cases β with | mk f' h' g' e' =>
      dsimp at hf hg
      subst f'
      have hgg : g = g' := by
        apply Iso.ext
        apply Over.OverMorphism.ext
        apply pullback.hom_ext hg
        exact (Over.w g.hom).trans (Over.w g'.hom).symm
      cases hgg
      rfl

/-- Assemble a morphism of `G`-Torsors from a scheme map and an equivariant
isomorphism of torsors. -/
def ofIso {ξ ξ' : Object G} (f : ξ.U ⟶ ξ'.U) (h : ξ.b = ofOverMap f ≫ ξ'.b)
    (g : ξ.X.X ≅ (Over.pullback (ofOverMap f)).obj ξ'.X.X)
    (hg : IsEquivariant f h g) : Hom ξ ξ' where
  f := f
  comm := h
  g := g
  equivariant := hg

/-- The constructor of `Hom` stores the supplied scheme map, over-`B` equality,
isomorphism, and equivariance witness. -/
theorem ofIso_spec {ξ ξ' : Object G} (f : ξ.U ⟶ ξ'.U)
    (h : ξ.b = ofOverMap f ≫ ξ'.b)
    (g : ξ.X.X ≅ (Over.pullback (ofOverMap f)).obj ξ'.X.X)
    (hg : IsEquivariant f h g) :
    (ofIso f h g hg).f = f ∧ (ofIso f h g hg).comm = h ∧
      (ofIso f h g hg).g = g ∧ (ofIso f h g hg).equivariant = hg :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Identity of schemes over `S` is compatible with the morphism to `B`. -/
theorem id_comm (ξ : Object G) : ξ.b = ofOverMap (𝟙 ξ.U) ≫ ξ.b := by
  rw [ofOverMap_id, Category.id_comp]

/-- The identity comparison of slice objects along `id`. -/
def idIso (ξ : Object G) :
    ξ.X.X ≅ (Over.pullback (ofOverMap (𝟙 ξ.U))).obj ξ.X.X :=
  (Over.pullbackId.app ξ.X.X).symm ≪≫
    eqToIso (congrArg (fun t ↦ (Over.pullback t).obj ξ.X.X) (ofOverMap_id ξ.U).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The identity comparison induces the identity on total spaces. -/
theorem idIso_hom_fst (ξ : Object G) :
    (idIso ξ).hom.left ≫ pullback.fst ξ.X.X.hom (ofOverMap (𝟙 ξ.U)) =
      𝟙 ξ.X.X.left := by
  simp only [idIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Over.comp_left]
  rw [Category.assoc, pullback_eqToHom_fst (ofOverMap_id ξ.U).symm]
  exact pullbackId_inv_fst ξ.X.X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem id_equivariant_of_map_eq_id (ξ : Object G)
    (f : ofOver ξ.U ⟶ ofOver ξ.U) (hf : f = 𝟙 _) (h : ξ.b = f ≫ ξ.b) :
    ξ.X.mod.smul ≫ ((Over.pullbackId.app ξ.X.X).inv ≫
      eqToHom (congrArg (fun t ↦ (Over.pullback t).obj ξ.X.X) hf.symm)) =
    ((eqToHom (congrArg (fun t ↦ (Over.pullback t).obj G.X) h) ≫
      ((Over.pullbackComp f ξ.b).app G.X).hom) ⊗ₘ
        ((Over.pullbackId.app ξ.X.X).inv ≫
          eqToHom (congrArg (fun t ↦ (Over.pullback t).obj ξ.X.X) hf.symm))) ≫
      (pullbackAction f (baseChange G ξ.b) ξ.X).mod.smul := by
  subst f
  simp only [eqToHom_refl, Category.comp_id]
  have hg := pullbackComp_id_hom ξ.b G.X
  change 𝟙 ((Over.pullback ξ.b).obj G.X) ≫
      ((Over.pullbackComp (𝟙 (ofOver ξ.U)) ξ.b).app G.X).hom =
        (Over.pullbackId.app ((Over.pullback ξ.b).obj G.X)).inv at hg
  rw [hg]
  exact pullbackId_smul _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The identity comparison of torsors is equivariant. -/
theorem id_equivariant (ξ : Object G) :
    IsEquivariant (𝟙 ξ.U) (id_comm ξ) (idIso ξ) :=
  id_equivariant_of_map_eq_id ξ (ofOverMap (𝟙 ξ.U)) (ofOverMap_id ξ.U) (id_comm ξ)

/-- Identity morphisms of `G`-Torsors. -/
def idHom (ξ : Object G) : Hom ξ ξ where
  f := 𝟙 ξ.U
  comm := id_comm ξ
  g := idIso ξ
  equivariant := id_equivariant ξ

/-- The composite isomorphism of underlying objects along a composite of scheme maps. -/
def compIso {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    ξ.X.X ≅ (Over.pullback (ofOverMap (α.f ≫ β.f))).obj ξ''.X.X :=
  α.g ≪≫ (Over.pullback (ofOverMap α.f)).mapIso β.g ≪≫
    ((Over.pullbackComp (ofOverMap α.f) (ofOverMap β.f)).app ξ''.X.X).symm ≪≫
      eqToIso (congrArg (fun t ↦ (Over.pullback t).obj ξ''.X.X) (ofOverMap_comp α.f β.f).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The composite comparison induces the composite map of total spaces. -/
theorem compIso_hom_fst {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    (compIso α β).hom.left ≫ pullback.fst ξ''.X.X.hom (ofOverMap (α.f ≫ β.f)) =
      (α.g.hom.left ≫ pullback.fst ξ'.X.X.hom (ofOverMap α.f)) ≫
        (β.g.hom.left ≫ pullback.fst ξ''.X.X.hom (ofOverMap β.f)) := by
  simp only [compIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Over.comp_left,
    Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc, Category.assoc,
    pullback_eqToHom_fst (ofOverMap_comp α.f β.f).symm, pullbackComp_inv_fst]
  simp [Over.pullback_map_left, Category.assoc]

/-- Compatibility of a composite morphism with the maps to `B`. -/
theorem comp_comm {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    ξ.b = ofOverMap (α.f ≫ β.f) ≫ ξ''.b := by
  rw [ofOverMap_comp, Category.assoc, ← β.comm, ← α.comm]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical group comparisons are compatible with composition. -/
theorem groupCompare_comp {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    groupCompare (α.f ≫ β.f) (comp_comm α β) =
      groupCompare α.f α.comm ≫ (Over.pullback (ofOverMap α.f)).map (groupCompare β.f β.comm) ≫
        ((Over.pullbackComp (ofOverMap α.f) (ofOverMap β.f)).app (baseChange G ξ''.b).X).inv ≫
          eqToHom (congrArg (fun t ↦ (Over.pullback t).obj (baseChange G ξ''.b).X)
            (ofOverMap_comp α.f β.f).symm) := by
  apply pullbackPullback_hom_ext (ofOverMap (α.f ≫ β.f)) ξ''.b
  rw [groupCompare_hom_fst_fst]
  simp only [Over.comp_left, Category.assoc]
  rw [pullback_eqToHom_fst_assoc (ofOverMap_comp α.f β.f).symm
    ((Over.pullback ξ''.b).obj G.X)]
  have hp := congrArg (fun k ↦ k ≫ pullback.fst G.X.hom ξ''.b)
    (pullbackComp_map_fst (ofOverMap α.f) (ofOverMap β.f)
      (groupCompare α.f α.comm) (groupCompare β.f β.comm))
  dsimp only [baseChange, Functor.mapGrp] at hp ⊢
  simpa only [Over.comp_left, Category.assoc, groupCompare_hom_fst_fst] using hp.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The composite isomorphism of torsors is equivariant. -/
theorem comp_equivariant {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    IsEquivariant (α.f ≫ β.f) (comp_comm α β) (compIso α β) := by
  have h := pullback_smul_comp (ofOverMap α.f) (ofOverMap β.f)
    ξ.X.mod.smul ξ'.X.mod.smul ξ''.X.mod.smul
    (groupCompare α.f α.comm) α.g.hom (groupCompare β.f β.comm) β.g.hom
    α.equivariant β.equivariant
  have ht := pullback_smul_transport (ofOverMap α.f ≫ ofOverMap β.f)
    (ofOverMap (α.f ≫ β.f)) (ofOverMap_comp α.f β.f).symm
    ξ.X.mod.smul ξ''.X.mod.smul _ _ h
  change ξ.X.mod.smul ≫ (compIso α β).hom =
    (groupCompare (α.f ≫ β.f) (comp_comm α β) ⊗ₘ (compIso α β).hom) ≫
      Functor.LaxMonoidal.μ (Over.pullback (ofOverMap (α.f ≫ β.f)))
        (baseChange G ξ''.b).X ξ''.X.X ≫
          (Over.pullback (ofOverMap (α.f ≫ β.f))).map ξ''.X.mod.smul
  rw [groupCompare_comp]
  simpa only [compIso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    Functor.mapIso_hom, Category.assoc, pullbackAction, pullbackActionSmul] using ht

/-- Composition of morphisms of `G`-Torsors. -/
def compHom {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') : Hom ξ ξ'' where
  f := α.f ≫ β.f
  comm := comp_comm α β
  g := compIso α β
  equivariant := comp_equivariant α β

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Composition of torsor morphisms composes the maps of total spaces. -/
theorem compHom_hom_fst {ξ ξ' ξ'' : Object G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    (compHom α β).g.hom.left ≫ pullback.fst ξ''.X.X.hom (ofOverMap (compHom α β).f) =
      (α.g.hom.left ≫ pullback.fst ξ'.X.X.hom (ofOverMap α.f)) ≫
        (β.g.hom.left ≫ pullback.fst ξ''.X.X.hom (ofOverMap β.f)) :=
  compIso_hom_fst α β

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Left identity law for morphisms of `G`-Torsors. -/
theorem idHom_comp {ξ ξ' : Object G} (α : Hom ξ ξ') : compHom (idHom ξ) α = α := by
  apply Hom.ext (Category.id_comp _)
  rw [compHom_hom_fst]
  simpa only [idHom, idIso_hom_fst, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Right identity law for morphisms of `G`-Torsors. -/
theorem compHom_id {ξ ξ' : Object G} (α : Hom ξ ξ') : compHom α (idHom ξ') = α := by
  apply Hom.ext (Category.comp_id _)
  rw [compHom_hom_fst]
  simpa only [idHom, idIso_hom_fst, Category.comp_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Associativity of composition of morphisms of `G`-Torsors. -/
theorem assocHom {ξ₁ ξ₂ ξ₃ ξ₄ : Object G} (α : Hom ξ₁ ξ₂) (β : Hom ξ₂ ξ₃) (c : Hom ξ₃ ξ₄) :
    compHom (compHom α β) c = compHom α (compHom β c) := by
  apply Hom.ext (Category.assoc _ _ _)
  simp only [compHom_hom_fst, Category.assoc]

/-- The category of objects of `G`-Torsors. -/
@[reducible]
def category (G : GroupAlgebraicSpace B) : Category (Object G) where
  Hom ξ ξ' := Hom ξ ξ'
  id ξ := idHom ξ
  comp α β := compHom α β
  id_comp := idHom_comp
  comp_id := compHom_id
  assoc := assocHom

/-- The bundled category of relative torsor triples. -/
def cat (G : GroupAlgebraicSpace B) : Cat :=
  ⟨Object G, category G⟩

/-- The objects of the bundled category of relative torsors. -/
abbrev Obj (G : GroupAlgebraicSpace B) : Type (u + 1) := cat G

/-- The forgetful functor sends identity morphisms to identity morphisms. -/
theorem forget_map_id (ξ : Obj G) : (idHom ξ).f = 𝟙 ξ.U := rfl

/-- The forgetful functor preserves composition. -/
theorem forget_map_comp {ξ ξ' ξ'' : Obj G} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    (compHom α β).f = α.f ≫ β.f := rfl

/-- The forgetful functor from `G`-Torsors to `(Sch/S)_fppf`. -/
def forget (G : GroupAlgebraicSpace B) : Obj G ⥤ Over S where
  obj ξ := ξ.U
  map α := α.f
  map_id := forget_map_id
  map_comp := forget_map_comp

/-- The forgetful functor sends `(U, b, X)` to `U`. -/
theorem forget_obj (ξ : Obj G) : (forget G).obj ξ = ξ.U := rfl

/-- The forgetful functor sends a morphism `(f, g)` to `f`. -/
theorem forget_map {ξ ξ' : Obj G} (α : Hom ξ ξ') : (forget G).map α = α.f := rfl

section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private theorem pullbackAction_pseudo {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupAlgebraicSpace B) (X : Action G)
    (hX : Mod.IsPseudoTorsor X) : Mod.IsPseudoTorsor (pullbackAction f G X) := by
  let F := Over.pullback f
  letI := hX
  constructor
  have hs : ModObj.leftSMul (baseChange G f).X (pullbackAction f G X).X =
      Functor.LaxMonoidal.μ F G.X X.X ≫ F.map (ModObj.leftSMul G.X X.X) ≫
        Functor.OplaxMonoidal.δ F X.X X.X := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, ModObj.leftSMul_fst]
      change _ = Functor.LaxMonoidal.μ F G.X X.X ≫ F.map (ModObj.leftSMul G.X X.X) ≫
        Functor.OplaxMonoidal.δ F X.X X.X ≫ fst (F.obj X.X) (F.obj X.X)
      rw [Functor.OplaxMonoidal.δ_fst, ← F.map_comp, ModObj.leftSMul_fst]
      rfl
    · simp only [Category.assoc, ModObj.leftSMul_snd]
      change snd (F.obj G.X) (F.obj X.X) =
        Functor.LaxMonoidal.μ F G.X X.X ≫ F.map (ModObj.leftSMul G.X X.X) ≫
          Functor.OplaxMonoidal.δ F X.X X.X ≫ snd (F.obj X.X) (F.obj X.X)
      rw [Functor.OplaxMonoidal.δ_snd, ← F.map_comp, ModObj.leftSMul_snd,
        Functor.Monoidal.μ_snd]
  rw [hs]
  infer_instance

private theorem comap_pseudo {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G H : GroupAlgebraicSpace B} (k : G.X ⟶ H.X) [IsMonHom k] [IsIso k]
    (X : Action H) (hX : Mod.IsPseudoTorsor X) :
    Mod.IsPseudoTorsor ((Mod.comap k).obj X) := by
  letI := hX
  constructor
  have hs : ModObj.leftSMul G.X ((Mod.comap k).obj X).X =
      (k ⊗ₘ 𝟙 X.X) ≫ ModObj.leftSMul H.X X.X := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [ModObj.leftSMul, Mod.comap, tensorHom_def]
    · simp [ModObj.leftSMul, Mod.comap]
  rw [hs]
  infer_instance

private theorem pullback_torsor {S : Scheme.{u}} {B B' : AlgebraicSpace S}
    (f : B' ⟶ B) (G : GroupAlgebraicSpace B) (X : Action G)
    (hX : IsStandardTorsor G X .fppf) :
    IsStandardTorsor (baseChange G f) (pullbackAction f G X) .fppf := by
  refine ⟨pullbackAction_pseudo f G X hX.isPseudoTorsor, ?_⟩
  obtain ⟨V, hV⟩ := hX.exists_trivializingCover
  let V' : B'.Cover (fppfPrecoverage S) := V.pullback₁ f
  refine ⟨V', ?_⟩
  intro i
  obtain ⟨s⟩ := hV i
  refine ⟨Over.homMk (pullback.lift (pullback.snd f (V.f i) ≫ s.left)
    (pullback.fst f (V.f i)) ?_) ?_⟩
  · change (pullback.snd f (V.f i) ≫ s.left) ≫ X.X.hom =
      pullback.fst f (V.f i) ≫ f
    have hs : s.left ≫ X.X.hom = V.f i := Over.w s
    rw [Category.assoc, hs]
    exact (pullback.condition (f := f) (g := V.f i)).symm
  · simp [V', pullbackAction, Over.pullback_obj_hom]

private theorem groupCompare_factor {ξ₀ ξ₁ ξ₂ : Object G}
    (f : ξ₀.U ⟶ ξ₁.U) (g : ξ₁.U ⟶ ξ₂.U)
    (h₁ : ξ₀.b = ofOverMap f ≫ ξ₁.b) (h₂ : ξ₁.b = ofOverMap g ≫ ξ₂.b)
    (h₃ : ξ₀.b = ofOverMap (f ≫ g) ≫ ξ₂.b) :
    groupCompare (f ≫ g) h₃ =
      groupCompare f h₁ ≫ (Over.pullback (ofOverMap f)).map (groupCompare g h₂) ≫
        ((Over.pullbackComp (ofOverMap f) (ofOverMap g)).app (baseChange G ξ₂.b).X).inv ≫
          eqToHom (congrArg (fun t ↦ (Over.pullback t).obj (baseChange G ξ₂.b).X)
            (ofOverMap_comp f g).symm) := by
  apply pullbackPullback_hom_ext (ofOverMap (f ≫ g)) ξ₂.b
  rw [groupCompare_hom_fst_fst]
  simp only [Over.comp_left, Category.assoc]
  rw [pullback_eqToHom_fst_assoc (ofOverMap_comp f g).symm
    ((Over.pullback ξ₂.b).obj G.X)]
  have hp := congrArg (fun k ↦ k ≫ pullback.fst G.X.hom ξ₂.b)
    (pullbackComp_map_fst (ofOverMap f) (ofOverMap g)
      (groupCompare f h₁) (groupCompare g h₂))
  dsimp only [baseChange, Functor.mapGrp] at hp ⊢
  simpa only [Over.comp_left, Category.assoc, groupCompare_hom_fst_fst] using hp.symm

private theorem exists_factor {ξ₀ ξ₁ ξ₂ : Object G} (α : Hom ξ₁ ξ₂)
    (f : ξ₀.U ⟶ ξ₁.U) (β : Hom ξ₀ ξ₂) (hf : β.f = f ≫ α.f) :
    ∃ τ : Hom ξ₀ ξ₁, τ.f = f ∧ compHom τ α = β := by
  rcases β with ⟨b, bc, bg, be⟩
  dsimp at hf
  subst b
  have h₀ : ξ₀.b = ofOverMap f ≫ ξ₁.b := by
    rw [bc, ofOverMap_comp, Category.assoc, ← α.comm]
  let F := Over.pullback (ofOverMap f)
  let e : ξ₀.X.X ≅ F.obj ξ₁.X.X :=
    bg ≪≫ eqToIso (congrArg (fun t ↦ (Over.pullback t).obj ξ₂.X.X)
      (ofOverMap_comp f α.f)) ≪≫
        (Over.pullbackComp (ofOverMap f) (ofOverMap α.f)).app ξ₂.X.X ≪≫
          F.mapIso α.g.symm
  have he : e.hom ≫ F.map α.g.hom ≫
      ((Over.pullbackComp (ofOverMap f) (ofOverMap α.f)).app ξ₂.X.X).inv =
      bg.hom ≫ eqToHom (congrArg (fun t ↦ (Over.pullback t).obj ξ₂.X.X)
        (ofOverMap_comp f α.f)) := by
    simp only [e, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc, Iso.map_inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
      eqToHom_refl]
  have hc := pullback_smul_transport (ofOverMap (f ≫ α.f))
    (ofOverMap f ≫ ofOverMap α.f) (ofOverMap_comp f α.f)
    ξ₀.X.mod.smul ξ₂.X.mod.smul (groupCompare (f ≫ α.f) bc) bg.hom be
  rw [groupCompare_factor f α.f h₀ α.comm bc] at hc
  simp only [eqToHom_refl, Category.comp_id] at hc
  have heq : IsEquivariant f h₀ e := by
    apply pullback_smul_cancel (ofOverMap f) (ofOverMap α.f)
      ξ₀.X.mod.smul ξ₁.X.mod.smul ξ₂.X.mod.smul
      (groupCompare f h₀) e.hom (groupCompare α.f α.comm) α.g.hom α.equivariant
    simpa only [he, F, eqToHom_refl, Category.comp_id] using hc
  let τ : Hom ξ₀ ξ₁ := ⟨f, h₀, e, heq⟩
  refine ⟨τ, rfl, ?_⟩
  have he' : (compIso τ α).hom = bg.hom := by
    change ((e.hom ≫ F.map α.g.hom) ≫
      ((Over.pullbackComp (ofOverMap f) (ofOverMap α.f)).app ξ₂.X.X).inv) ≫
        eqToHom (congrArg (fun t ↦ (Over.pullback t).obj ξ₂.X.X)
          (ofOverMap_comp f α.f).symm) = bg.hom
    rw [Category.assoc e.hom (F.map α.g.hom), he]
    simp
  refine Hom.ext (α := compHom τ α) (β := ⟨f ≫ α.f, bc, bg, be⟩) rfl ?_
  change (compIso τ α).hom.left ≫ _ = bg.hom.left ≫ _
  rw [he']
  rfl

private theorem hom_fst_w {ξ ξ' : Object G} (α : Hom ξ ξ') :
    (α.g.hom.left ≫ pullback.fst ξ'.X.X.hom (ofOverMap α.f)) ≫ ξ'.X.X.hom =
      ξ.X.X.hom ≫ ofOverMap α.f := by
  have hw := Over.w α.g.hom
  change α.g.hom.left ≫ pullback.snd ξ'.X.X.hom (ofOverMap α.f) = ξ.X.X.hom at hw
  rw [Category.assoc, pullback.condition, ← Category.assoc, hw]

private theorem comp_right_cancel {ξ₀ ξ₁ ξ₂ : Object G} (α : Hom ξ₁ ξ₂)
    (β τ : Hom ξ₀ ξ₁) (hf : β.f = τ.f) (hc : compHom β α = compHom τ α) : β = τ := by
  apply Hom.ext hf
  apply (cancel_mono α.g.hom.left).mp
  apply pullback.hom_ext
  · have h := congrArg (fun δ : Hom ξ₀ ξ₂ ↦
      δ.g.hom.left ≫ pullback.fst ξ₂.X.X.hom (ofOverMap δ.f)) hc
    simpa only [compHom_hom_fst, Category.assoc] using h
  · have hw := Over.w α.g.hom
    change α.g.hom.left ≫ pullback.snd ξ₂.X.X.hom (ofOverMap α.f) = ξ₁.X.X.hom at hw
    simp only [Category.assoc, hw]
    simpa only [Category.assoc] using
      (hom_fst_w β).trans ((congrArg (fun t ↦ ξ₀.X.X.hom ≫ ofOverMap t) hf).trans
        (hom_fst_w τ).symm)

/-- Every torsor morphism has the cartesian factorization property over its base map. -/
theorem hom_isStronglyCartesian {ξ ξ' : Object G} (α : Hom ξ ξ') :
    (forget G).IsStronglyCartesian ((forget G).map α) α where
  toIsHomLift := IsHomLift.map (forget G) α
  universal_property' := by
    intro ζ f β hβ
    have hf : β.f = f ≫ α.f := by
      have h := IsHomLift.eq_of_isHomLift (forget G) (f ≫ (forget G).map α) β
      simpa only [forget_map] using h.symm
    obtain ⟨τ, hg, hτα⟩ := exists_factor α f β hf
    refine ⟨τ, ⟨?_, hτα⟩, ?_⟩
    · exact IsHomLift.of_fac (forget G) f τ rfl rfl (by simpa [forget] using hg.symm)
    · rintro δ ⟨hδ, hδα⟩
      letI := hδ
      exact comp_right_cancel α δ τ
        ((IsHomLift.eq_of_isHomLift (forget G) f δ).symm.trans hg.symm)
        (hδα.trans hτα.symm)

set_option maxHeartbeats 600000 in
private theorem exists_lift {S : Scheme.{u}} {B : AlgebraicSpace S}
    {G : GroupAlgebraicSpace B} (ξ : Object G) (U : Over S) (f : U ⟶ ξ.U) :
    ∃ (ζ : Object G) (α : Hom ζ ξ),
      (forget G).IsStronglyCartesian f α := by
  let e := baseChangeCompIso ξ.b (ofOverMap f) G
  let Y := pullbackAction (ofOverMap f) (baseChange G ξ.b) ξ.X
  let X : Action (baseChange G (ofOverMap f ≫ ξ.b)) :=
    (Mod.comap e.hom.hom.hom).obj Y
  have hX : IsStandardTorsor _ X .fppf := by
    have hY := pullback_torsor (ofOverMap f) (baseChange G ξ.b) ξ.X ξ.isTorsor
    exact ⟨comap_pseudo e.hom.hom.hom Y hY.isPseudoTorsor,
      hY.exists_trivializingCover⟩
  let ζ : Object G := ofTorsor U (ofOverMap f ≫ ξ.b) X hX
  let α : Hom ζ ξ :=
    { f := f
      comm := rfl
      g := Iso.refl _
      equivariant := by
        have hk : groupCompare (ξ := ζ) (ξ' := ξ) f rfl = e.hom.hom.hom := by
          dsimp only [groupCompare]
          simp only [eqToHom_refl, Category.id_comp]
          exact (baseChangeCompIso_hom ξ.b (ofOverMap f) G).symm
        change (e.hom.hom.hom ▷ Y.X ≫ Y.mod.smul) ≫ 𝟙 _ =
          (groupCompare (ξ := ζ) (ξ' := ξ) f rfl ⊗ₘ 𝟙 Y.X) ≫ Y.mod.smul
        rw [hk]
        simp [tensorHom_def] }
  refine ⟨ζ, α, ?_⟩
  change (forget G).IsStronglyCartesian ((forget G).map α) α
  exact hom_isStronglyCartesian α

/-- The forgetful functor is fibered in groupoids. -/
instance instIsFiberedInGroupoids : Functor.IsFibered.InGroupoids (forget G) where
  toIsFibered := Functor.IsFibered.of_exists_isStronglyCartesian (by
    intro ξ U f
    exact exists_lift ξ U f)
  all_isCartesian α := by
    letI := hom_isStronglyCartesian α
    infer_instance

end

/-- The forgetful functor is a stack in groupoids on the big fppf site. -/
instance instIsStackInGroupoids :
    IsStack.InGroupoids (Scheme.fppfTopology.over S) (forget G) := sorry

/-- The stack in groupoids of fppf `G`-torsors over `(Sch/S)_fppf`. -/
def stack (G : GroupAlgebraicSpace B) : StackOver.Groupoids (Scheme.fppfTopology.over S) :=
  StackOver.Groupoids.ofProjection (Scheme.fppfTopology.over S) (forget G)

/-- The projection of `stack` is the forgetful functor to `(Sch/S)_fppf`. -/
theorem stack_p : (stack G).p = forget G := rfl

/-- Each fiber of the relative fppf torsor projection is essentially small in
the universe of the base scheme. -/
instance fibers_essentiallySmall (G : GroupAlgebraicSpace B) (U : Over S) :
    ObjectProperty.EssentiallySmall.{u}
      (⊤ : ObjectProperty ((forget G).Fiber U)) := sorry

end AlgebraicGeometry.GroupAlgebraicSpace.Torsors
