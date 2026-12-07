module

public import ReasLib.CategoryTheory.Sites.Cofiltered.Basic

/-!
# Explicit colimit categories of cofiltered site diagrams

This file owns the categorical colimit model attached to a
`CofilteredSiteDiagram`.  It is deliberately independent of the generated
colimit topology and of Chapter 7: the carrier is the quotient of stage
objects by common lowering, and its morphisms are the corresponding quotient
of stage morphisms.  The site-level construction belongs in a layer importing
this one.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe uI uC vC

namespace CategoryTheory

namespace CofilteredSiteDiagram

variable (S : CofilteredSiteDiagram.{uI, uC, vC})

section TransitionCalculus

/-- A cospan in the cofiltered indexing category admits a commuting common lowering. -/
theorem exists_span {j k₁ k₂ : S.I} (f : k₁ ⟶ j) (g : k₂ ⟶ j) :
    ∃ (m : S.I) (u : m ⟶ k₁) (v : m ⟶ k₂), u ≫ f = v ≫ g :=
  IsCofiltered.cospan f g

/-- Object-level composition for the transition functors of a cofiltered site diagram. -/
theorem stageFunctor_obj_comp {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j) (X : S.stage i) :
    (S.stageFunctor b).obj ((S.stageFunctor a).obj X) =
      (S.stageFunctor (b ≫ a)).obj X :=
  (congrArg (fun f => f.toFunctor.obj X) (S.diagram.map_comp a.op b.op)).symm

/-- Object-level identity for the transition functors of a cofiltered site diagram. -/
theorem stageFunctor_obj_id {i : S.I} (X : S.stage i) :
    (S.stageFunctor (𝟙 i)).obj X = X :=
  congrArg (fun f => f.toFunctor.obj X) (S.diagram.map_id (op i))

/-- Morphism-level composition for transition functors, with canonical object transports. -/
theorem stageFunctor_map_map {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j)
    {X Y : S.stage i} (f : X ⟶ Y) :
    (S.stageFunctor b).map ((S.stageFunctor a).map f) =
      eqToHom (S.stageFunctor_obj_comp a b X) ≫ (S.stageFunctor (b ≫ a)).map f ≫
        eqToHom (S.stageFunctor_obj_comp a b Y).symm := by
  exact Functor.congr_hom
    (congrArg Cat.Hom.toFunctor (S.diagram.map_comp a.op b.op)).symm f

/-- Morphism-level identity for transition functors, with canonical object transports. -/
theorem stageFunctor_map_id {i : S.I} {X Y : S.stage i} (f : X ⟶ Y) :
    (S.stageFunctor (𝟙 i)).map f =
      eqToHom (S.stageFunctor_obj_id X) ≫ f ≫ eqToHom (S.stageFunctor_obj_id Y).symm := by
  exact Functor.congr_hom
    (congrArg Cat.Hom.toFunctor (S.diagram.map_id (op i))) f

/-- Arrow-level transition composition, avoiding endpoint transport bookkeeping. -/
theorem arrowMk_map_map {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j)
    {X Y : S.stage i} (f : X ⟶ Y) :
    Arrow.mk ((S.stageFunctor b).map ((S.stageFunctor a).map f)) =
      Arrow.mk ((S.stageFunctor (b ≫ a)).map f) := by
  exact congrArg (fun F : S.stage i ⥤ S.stage k => Arrow.mk (F.map f))
    (congrArg Cat.Hom.toFunctor (S.diagram.map_comp a.op b.op)).symm

/-- Arrow-level transition identity, avoiding endpoint transport bookkeeping. -/
theorem arrowMk_map_id {i : S.I} {X Y : S.stage i} (f : X ⟶ Y) :
    Arrow.mk ((S.stageFunctor (𝟙 i)).map f) = Arrow.mk f := by
  exact congrArg (fun F : S.stage i ⥤ S.stage i => Arrow.mk (F.map f))
    (congrArg Cat.Hom.toFunctor (S.diagram.map_id (op i)))

end TransitionCalculus

section ArrowCalculus

variable {C : Type*} [Category C]

/-- Equality of `Arrow.mk` values is exactly equality of endpoints and the transported arrow. -/
theorem arrowMk_eq_iff {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    Arrow.mk f = Arrow.mk g ↔
      ∃ (h₁ : X₁ = X₂) (h₂ : Y₁ = Y₂),
        f = eqToHom h₁ ≫ g ≫ eqToHom h₂.symm := by
  constructor
  · intro h
    have h₁ : X₁ = X₂ := congrArg (fun a : Arrow C => a.left) h
    have h₂ : Y₁ = Y₂ := congrArg (fun a : Arrow C => a.right) h
    subst X₂
    subst Y₂
    exact ⟨rfl, rfl, by simpa using (Arrow.mk_injective X₁ Y₁ h)⟩
  · rintro ⟨h₁, h₂, h⟩
    subst X₂
    subst Y₂
    simpa using congrArg Arrow.mk h

/-- Precomposing by an endpoint transport does not change an arrow's `Arrow.mk` class. -/
theorem arrowMk_eqToHom_comp {X X' Y : C} (h : X' = X) (f : X ⟶ Y) :
    Arrow.mk (eqToHom h ≫ f) = Arrow.mk f := by
  subst X'
  simp

/-- Postcomposing by an endpoint transport does not change an arrow's `Arrow.mk` class. -/
theorem arrowMk_comp_eqToHom {X Y Y' : C} (f : X ⟶ Y) (h : Y = Y') :
    Arrow.mk (f ≫ eqToHom h) = Arrow.mk f := by
  subst Y'
  simp

/-- Transport-compatible arrow equalities can be pasted horizontally. -/
theorem arrowMk_glue_comp_congr {X₁ Y₁ X₂ Y₂ Z₁ W₁ Z₂ W₂ : C}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {g₁ : Z₁ ⟶ W₁} {g₂ : Z₂ ⟶ W₂}
    (hf : Arrow.mk f₁ = Arrow.mk f₂) (hg : Arrow.mk g₁ = Arrow.mk g₂)
    (h₁ : Y₁ = Z₁) (h₂ : Y₂ = Z₂) :
    Arrow.mk (f₁ ≫ eqToHom h₁ ≫ g₁) = Arrow.mk (f₂ ≫ eqToHom h₂ ≫ g₂) := by
  obtain ⟨hf₁, hf₂, hf⟩ := (arrowMk_eq_iff _ _).mp hf
  obtain ⟨hg₁, hg₂, hg⟩ := (arrowMk_eq_iff _ _).mp hg
  cases hf₁
  cases hf₂
  cases hg₁
  cases hg₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg
  subst f₂
  subst g₂
  rfl

/-- Parallel arrows with equal `Arrow.mk` values are equal. -/
theorem eq_of_arrowMk_eq {X Y : C} {u v : X ⟶ Y}
    (h : Arrow.mk u = Arrow.mk v) : u = v := by
  exact Arrow.mk_injective X Y h

end ArrowCalculus

section Objects

/-- A raw object representative in a cofiltered colimit category. -/
structure ObjRep where
  /-- The index of the stage presenting the object. -/
  idx : S.I
  /-- The object at that stage. -/
  obj : S.stage idx

/-- Object representatives are equivalent when they become equal after a common lowering. -/
def objRel (p q : S.ObjRep) : Prop :=
  ∃ (k : S.I) (a : k ⟶ p.idx) (b : k ⟶ q.idx),
    (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj

/-- Common lowering relates an object representative to itself. -/
theorem objRel_refl (p : S.ObjRep) : S.objRel p p :=
  ⟨p.idx, 𝟙 p.idx, 𝟙 p.idx, rfl⟩

/-- Common lowering is symmetric on object representatives. -/
theorem objRel_symm {p q : S.ObjRep} (h : S.objRel p q) : S.objRel q p := by
  obtain ⟨k, a, b, hab⟩ := h
  exact ⟨k, b, a, hab.symm⟩

/-- Common lowering is transitive on object representatives. -/
theorem objRel_trans {p q r : S.ObjRep} (h₁ : S.objRel p q) (h₂ : S.objRel q r) :
    S.objRel p r := by
  obtain ⟨k₁, a₁, b₁, hab₁⟩ := h₁
  obtain ⟨k₂, a₂, b₂, hab₂⟩ := h₂
  obtain ⟨m, u, v, huv⟩ := S.exists_span b₁ a₂
  refine ⟨m, u ≫ a₁, v ≫ b₂, ?_⟩
  calc
    (S.stageFunctor (u ≫ a₁)).obj p.obj =
        (S.stageFunctor u).obj ((S.stageFunctor a₁).obj p.obj) :=
      (S.stageFunctor_obj_comp a₁ u p.obj).symm
    _ = (S.stageFunctor u).obj ((S.stageFunctor b₁).obj q.obj) :=
      congrArg (S.stageFunctor u).obj hab₁
    _ = (S.stageFunctor (u ≫ b₁)).obj q.obj := S.stageFunctor_obj_comp b₁ u q.obj
    _ = (S.stageFunctor (v ≫ a₂)).obj q.obj :=
      congrArg (fun f => (S.stageFunctor f).obj q.obj) huv
    _ = (S.stageFunctor v).obj ((S.stageFunctor a₂).obj q.obj) :=
      (S.stageFunctor_obj_comp a₂ v q.obj).symm
    _ = (S.stageFunctor v).obj ((S.stageFunctor b₂).obj r.obj) :=
      congrArg (S.stageFunctor v).obj hab₂
    _ = (S.stageFunctor (v ≫ b₂)).obj r.obj := S.stageFunctor_obj_comp b₂ v r.obj

/-- The setoid of object representatives under common lowering. -/
instance objSetoid : Setoid (S.ObjRep) :=
  ⟨S.objRel, S.objRel_refl, S.objRel_symm, S.objRel_trans⟩

/-- Lemma 7.18.2 (09YL): the explicit colimit category's objects are stage objects modulo
common lowering. -/
@[stacks 09YL]
def ColimitCategory : Type max uI uC :=
  _root_.Quotient S.objSetoid

/-- The canonical image of a stage object in the explicit colimit category. -/
def ιObj (i : S.I) (X : S.stage i) : S.ColimitCategory :=
  _root_.Quotient.mk _ ⟨i, X⟩

/-- Lowering a stage object preserves its image in the colimit category. -/
theorem ιObj_lower {i k : S.I} (a : k ⟶ i) (X : S.stage i) :
    S.ιObj k ((S.stageFunctor a).obj X) = S.ιObj i X := by
  apply _root_.Quotient.sound
  exact ⟨k, 𝟙 k, a, S.stageFunctor_obj_id _⟩

/-- Every colimit object has a stage presentation. -/
theorem ιObj_surjective (x : S.ColimitCategory) :
    ∃ (i : S.I) (X : S.stage i), S.ιObj i X = x := by
  obtain ⟨⟨i, X⟩, h⟩ := _root_.Quotient.exists_rep x
  exact ⟨i, X, h⟩

/-- Equal stage presentations agree after a common lowering. -/
theorem ιObj_exact {i j : S.I} {X : S.stage i} {Y : S.stage j}
    (h : S.ιObj i X = S.ιObj j Y) :
    ∃ (k : S.I) (a : k ⟶ i) (b : k ⟶ j),
      (S.stageFunctor a).obj X = (S.stageFunctor b).obj Y := by
  exact _root_.Quotient.exact h

end Objects

section Homs

variable {S}

/-- A raw morphism representative between two objects of the explicit colimit category. -/
structure HomRep (x y : S.ColimitCategory) where
  /-- The index of the presenting stage. -/
  idx : S.I
  /-- The presenting source object. -/
  src : S.stage idx
  /-- The presenting target object. -/
  tgt : S.stage idx
  /-- The presenting stage morphism. -/
  hom : src ⟶ tgt
  /-- The source presentation. -/
  hsrc : S.ιObj idx src = x
  /-- The target presentation. -/
  htgt : S.ιObj idx tgt = y

/-- Morphism representatives are equivalent when their lowerings have equal arrow images. -/
def homRel {x y : S.ColimitCategory} (r₁ r₂ : HomRep x y) : Prop :=
  ∃ (k : S.I) (a : k ⟶ r₁.idx) (b : k ⟶ r₂.idx),
    Arrow.mk ((S.stageFunctor a).map r₁.hom) = Arrow.mk ((S.stageFunctor b).map r₂.hom)

/-- Common lowering relates a morphism representative to itself. -/
theorem homRel_refl {x y : S.ColimitCategory} (r : HomRep x y) : homRel r r := by
  exact ⟨r.idx, 𝟙 r.idx, 𝟙 r.idx, rfl⟩

/-- Common lowering is symmetric on morphism representatives. -/
theorem homRel_symm {x y : S.ColimitCategory} {r₁ r₂ : HomRep x y}
    (h : homRel r₁ r₂) : homRel r₂ r₁ := by
  obtain ⟨k, a, b, h⟩ := h
  exact ⟨k, b, a, h.symm⟩

/-- Common lowering is transitive on morphism representatives. -/
theorem homRel_trans {x y : S.ColimitCategory} {r₁ r₂ r₃ : HomRep x y}
    (h₁ : homRel r₁ r₂) (h₂ : homRel r₂ r₃) : homRel r₁ r₃ := by
  obtain ⟨k₁, a₁, b₁, hab₁⟩ := h₁
  obtain ⟨k₂, a₂, b₂, hab₂⟩ := h₂
  obtain ⟨m, u, v, huv⟩ := S.exists_span b₁ a₂
  refine ⟨m, u ≫ a₁, v ≫ b₂, ?_⟩
  calc
    _ = Arrow.mk ((S.stageFunctor u).map ((S.stageFunctor a₁).map r₁.hom)) :=
      (S.arrowMk_map_map a₁ u r₁.hom).symm
    _ = Arrow.mk ((S.stageFunctor u).map ((S.stageFunctor b₁).map r₂.hom)) :=
      congrArg (S.stageFunctor u).mapArrow.obj hab₁
    _ = Arrow.mk ((S.stageFunctor (u ≫ b₁)).map r₂.hom) :=
      S.arrowMk_map_map b₁ u r₂.hom
    _ = Arrow.mk ((S.stageFunctor (v ≫ a₂)).map r₂.hom) := by rw [huv]
    _ = Arrow.mk ((S.stageFunctor v).map ((S.stageFunctor a₂).map r₂.hom)) :=
      (S.arrowMk_map_map a₂ v r₂.hom).symm
    _ = Arrow.mk ((S.stageFunctor v).map ((S.stageFunctor b₂).map r₃.hom)) :=
      congrArg (S.stageFunctor v).mapArrow.obj hab₂
    _ = _ := S.arrowMk_map_map b₂ v r₃.hom

/-- The setoid of morphism representatives between two fixed colimit objects. -/
instance homSetoid (x y : S.ColimitCategory) : Setoid (HomRep x y) :=
  ⟨homRel, homRel_refl, homRel_symm, homRel_trans⟩

/-- Lower a morphism representative along a transition arrow. -/
def HomRep.lower {x y : S.ColimitCategory} (r : HomRep x y) {k : S.I} (a : k ⟶ r.idx) :
    HomRep x y :=
  ⟨k, (S.stageFunctor a).obj r.src, (S.stageFunctor a).obj r.tgt,
    (S.stageFunctor a).map r.hom, (S.ιObj_lower a r.src).trans r.hsrc,
    (S.ιObj_lower a r.tgt).trans r.htgt⟩

/-- A lowered morphism representative is equivalent to its original representative. -/
theorem HomRep.lower_rel {x y : S.ColimitCategory} (r : HomRep x y) {k : S.I}
    (a : k ⟶ r.idx) : homRel (r.lower a) r := by
  exact ⟨k, 𝟙 k, a, S.arrowMk_map_id _⟩

end Homs

section Composition

variable {S}

/-- Data for composing two stage morphism representatives after lowering their middle objects. -/
structure CompData {x y z : S.ColimitCategory} (r : HomRep x y) (s : HomRep y z) where
  /-- The common lower stage. -/
  idx : S.I
  /-- The lowering map for the first representative. -/
  toFst : idx ⟶ r.idx
  /-- The lowering map for the second representative. -/
  toSnd : idx ⟶ s.idx
  /-- The identification of the lowered middle objects. -/
  glue : (S.stageFunctor toFst).obj r.tgt = (S.stageFunctor toSnd).obj s.src

/-- A choice of composition data, obtained from the equality of the middle
colimit presentations. -/
noncomputable def CompData.some {x y z : S.ColimitCategory} (r : HomRep x y)
    (s : HomRep y z) : CompData r s :=
  let h : ∃ (k : S.I) (a : k ⟶ r.idx) (b : k ⟶ s.idx),
      (S.stageFunctor a).obj r.tgt = (S.stageFunctor b).obj s.src :=
    _root_.Quotient.exact (r.htgt.trans s.hsrc.symm)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec⟩

/-- The explicit composite represented by composition data. -/
def CompData.comp {x y z : S.ColimitCategory} {r : HomRep x y} {s : HomRep y z}
    (d : CompData r s) : HomRep x z :=
  ⟨d.idx, (S.stageFunctor d.toFst).obj r.src, (S.stageFunctor d.toSnd).obj s.tgt,
    (S.stageFunctor d.toFst).map r.hom ≫ eqToHom d.glue ≫ (S.stageFunctor d.toSnd).map s.hom,
    (S.ιObj_lower d.toFst r.src).trans r.hsrc,
    (S.ιObj_lower d.toSnd s.tgt).trans s.htgt⟩

/-- Lowered composites have the expected three-factor arrow form. -/
theorem CompData.arrowMk_lower_comp {x y z : S.ColimitCategory} {r : HomRep x y}
    {s : HomRep y z} (d : CompData r s) {n : S.I} (w : n ⟶ d.idx) :
    Arrow.mk ((S.stageFunctor w).map d.comp.hom) =
      Arrow.mk ((S.stageFunctor (w ≫ d.toFst)).map r.hom ≫
        eqToHom ((S.stageFunctor_obj_comp d.toFst w r.tgt).symm.trans
          ((congrArg (S.stageFunctor w).obj d.glue).trans
            (S.stageFunctor_obj_comp d.toSnd w s.src))) ≫
        (S.stageFunctor (w ≫ d.toSnd)).map s.hom) := by
  change Arrow.mk ((S.stageFunctor w).map (_ ≫ _ ≫ _)) = _
  simp only [Functor.map_comp, eqToHom_map]
  exact arrowMk_glue_comp_congr (S.arrowMk_map_map d.toFst w r.hom)
    (S.arrowMk_map_map d.toSnd w s.hom) _ _

/-- Different choices of composition data yield equivalent representatives. -/
theorem CompData.comp_rel {x y z : S.ColimitCategory} {r : HomRep x y} {s : HomRep y z}
    (d d' : CompData r s) : homRel d.comp d'.comp := by
  obtain ⟨m, u, v, h₁, h₂⟩ :=
    IsCofiltered.bowtie d.toFst d'.toFst d.toSnd d'.toSnd
  refine ⟨m, u, v, ?_⟩
  exact (d.arrowMk_lower_comp u).trans
    ((arrowMk_glue_comp_congr (by rw [h₁]) (by rw [h₂]) _ _).trans
      (d'.arrowMk_lower_comp v).symm)

/-- Replacing the first representative by an equivalent one preserves composite classes. -/
theorem CompData.comp_rel_left {x y z : S.ColimitCategory} {r₁ r₂ : HomRep x y}
    {s : HomRep y z} (h : homRel r₁ r₂) (d₂ : CompData r₂ s) :
    ∃ (d₁ : CompData r₁ s), homRel d₁.comp d₂.comp := by
  obtain ⟨k, a, b, hab⟩ := h
  obtain ⟨m, u, v, huv⟩ := S.exists_span b d₂.toFst
  have hf : Arrow.mk ((S.stageFunctor (u ≫ a)).map r₁.hom) =
      Arrow.mk ((S.stageFunctor (v ≫ d₂.toFst)).map r₂.hom) := by
    rw [← S.arrowMk_map_map a u, ← huv, ← S.arrowMk_map_map b u]
    exact congrArg (S.stageFunctor u).mapArrow.obj hab
  let d₁ : CompData r₁ s := ⟨m, u ≫ a, v ≫ d₂.toSnd,
    (congrArg (fun f : Arrow (S.stage m) => f.right) hf).trans
      ((S.stageFunctor_obj_comp d₂.toFst v r₂.tgt).symm.trans
        ((congrArg (S.stageFunctor v).obj d₂.glue).trans
          (S.stageFunctor_obj_comp d₂.toSnd v s.src)))⟩
  refine ⟨d₁, m, 𝟙 m, v, ?_⟩
  exact (S.arrowMk_map_id d₁.comp.hom).trans
    ((arrowMk_glue_comp_congr hf rfl _ _).trans (d₂.arrowMk_lower_comp v).symm)

/-- Replacing the second representative by an equivalent one preserves composite classes. -/
theorem CompData.comp_rel_right {x y z : S.ColimitCategory} {r : HomRep x y}
    {s₁ s₂ : HomRep y z} (h : homRel s₁ s₂) (d₂ : CompData r s₂) :
    ∃ (d₁ : CompData r s₁), homRel d₁.comp d₂.comp := by
  obtain ⟨k, a, b, hab⟩ := h
  obtain ⟨m, u, v, huv⟩ := S.exists_span b d₂.toSnd
  have hg : Arrow.mk ((S.stageFunctor (u ≫ a)).map s₁.hom) =
      Arrow.mk ((S.stageFunctor (v ≫ d₂.toSnd)).map s₂.hom) := by
    rw [← S.arrowMk_map_map a u, ← huv, ← S.arrowMk_map_map b u]
    exact congrArg (S.stageFunctor u).mapArrow.obj hab
  let d₁ : CompData r s₁ := ⟨m, v ≫ d₂.toFst, u ≫ a,
    (S.stageFunctor_obj_comp d₂.toFst v r.tgt).symm.trans
      ((congrArg (S.stageFunctor v).obj d₂.glue).trans
        ((S.stageFunctor_obj_comp d₂.toSnd v s₂.src).trans
          (congrArg (fun f : Arrow (S.stage m) => f.left) hg).symm))⟩
  refine ⟨d₁, m, 𝟙 m, v, ?_⟩
  exact (S.arrowMk_map_id d₁.comp.hom).trans
    ((arrowMk_glue_comp_congr rfl hg _ _).trans (d₂.arrowMk_lower_comp v).symm)

/-- Composition of representative classes is independent of all representative choices. -/
theorem CompData.comp_sound {x y z : S.ColimitCategory} {r₁ r₂ : HomRep x y}
    {s₁ s₂ : HomRep y z} (hr : homRel r₁ r₂) (hs : homRel s₁ s₂)
    (d₁ : CompData r₁ s₁) (d₂ : CompData r₂ s₂) :
    homRel d₁.comp d₂.comp := by
  obtain ⟨d, hd⟩ := CompData.comp_rel_left hr d₂
  obtain ⟨d', hd'⟩ := CompData.comp_rel_right hs d
  exact homRel_trans (CompData.comp_rel d₁ d') (homRel_trans hd' hd)

/-- Associativity holds on common-lowering classes of representatives. -/
theorem CompData.assoc_rel {w x y z : S.ColimitCategory} (r : HomRep w x) (s : HomRep x y)
    (t : HomRep y z) :
    homRel (CompData.some (CompData.some r s).comp t).comp
      (CompData.some r (CompData.some s t).comp).comp := by
  let d := CompData.some r s
  let e := CompData.some d.comp t
  let hmid := (S.stageFunctor_obj_comp d.toFst e.toFst r.tgt).symm.trans
    ((congrArg (S.stageFunctor e.toFst).obj d.glue).trans
      (S.stageFunctor_obj_comp d.toSnd e.toFst s.src))
  let d' : CompData s t := ⟨e.idx, e.toFst ≫ d.toSnd, e.toSnd,
    (S.stageFunctor_obj_comp d.toSnd e.toFst s.tgt).symm.trans e.glue⟩
  let e' : CompData r d'.comp := ⟨e.idx, e.toFst ≫ d.toFst, 𝟙 e.idx,
    hmid.trans (S.stageFunctor_obj_id d'.comp.src).symm⟩
  change homRel e.comp _
  refine homRel_trans ?_
    (CompData.comp_sound (homRel_refl r) (CompData.comp_rel d' (CompData.some s t))
      e' (CompData.some r (CompData.some s t).comp))
  refine ⟨e.idx, 𝟙 e.idx, 𝟙 e.idx, ?_⟩
  have he : Arrow.mk e.comp.hom =
      Arrow.mk (((S.stageFunctor (e.toFst ≫ d.toFst)).map r.hom ≫ eqToHom hmid ≫
        (S.stageFunctor (e.toFst ≫ d.toSnd)).map s.hom) ≫ eqToHom d'.glue ≫
          (S.stageFunctor e.toSnd).map t.hom) :=
    arrowMk_glue_comp_congr (d.arrowMk_lower_comp e.toFst) rfl _ _
  have he' : Arrow.mk e'.comp.hom =
      Arrow.mk ((S.stageFunctor (e.toFst ≫ d.toFst)).map r.hom ≫ eqToHom hmid ≫
        ((S.stageFunctor (e.toFst ≫ d.toSnd)).map s.hom ≫ eqToHom d'.glue ≫
          (S.stageFunctor e.toSnd).map t.hom)) :=
    arrowMk_glue_comp_congr rfl (S.arrowMk_map_id d'.comp.hom) _ _
  have hAssoc :
      Arrow.mk (((S.stageFunctor (e.toFst ≫ d.toFst)).map r.hom ≫ eqToHom hmid ≫
        (S.stageFunctor (e.toFst ≫ d.toSnd)).map s.hom) ≫ eqToHom d'.glue ≫
          (S.stageFunctor e.toSnd).map t.hom) =
      Arrow.mk ((S.stageFunctor (e.toFst ≫ d.toFst)).map r.hom ≫ eqToHom hmid ≫
        ((S.stageFunctor (e.toFst ≫ d.toSnd)).map s.hom ≫ eqToHom d'.glue ≫
          (S.stageFunctor e.toSnd).map t.hom)) := by
    simp only [Category.assoc (obj := S.stage e.idx)]
  exact (S.arrowMk_map_id e.comp.hom).trans
    ((he.trans (hAssoc.trans he'.symm)).trans (S.arrowMk_map_id e'.comp.hom).symm)

end Composition

section CategoryInstance

variable {S}

/-- The representative chosen for the identity of a colimit object. -/
noncomputable def idRep (x : S.ColimitCategory) : HomRep x x :=
  ⟨(_root_.Quotient.exists_rep x).choose.idx, (_root_.Quotient.exists_rep x).choose.obj,
    (_root_.Quotient.exists_rep x).choose.obj, 𝟙 (_root_.Quotient.exists_rep x).choose.obj,
    (_root_.Quotient.exists_rep x).choose_spec, (_root_.Quotient.exists_rep x).choose_spec⟩

/-- Identity-shaped representatives of the same colimit object are equivalent. -/
theorem homRel_id_id {x : S.ColimitCategory} {p q : S.ObjRep}
    (hp : S.ιObj p.idx p.obj = x) (hq : S.ιObj q.idx q.obj = x) :
    homRel (⟨p.idx, p.obj, p.obj, 𝟙 p.obj, hp, hp⟩ : HomRep x x)
      ⟨q.idx, q.obj, q.obj, 𝟙 q.obj, hq, hq⟩ := by
  obtain ⟨k, a, b, h⟩ := S.ιObj_exact (hp.trans hq.symm)
  refine ⟨k, a, b, ?_⟩
  simpa only [Functor.map_id] using
    congrArg (fun X : S.stage k => Arrow.mk (𝟙 X)) h

/-- Right composition with an identity-shaped representative preserves the morphism class. -/
theorem CompData.comp_id_rel {x y : S.ColimitCategory} {r : HomRep x y} {q : S.ObjRep}
    {hq : S.ιObj q.idx q.obj = y}
    (d : CompData r (⟨q.idx, q.obj, q.obj, 𝟙 q.obj, hq, hq⟩ : HomRep y y)) :
    homRel d.comp r := by
  refine homRel_trans ?_ (r.lower_rel d.toFst)
  refine ⟨d.idx, 𝟙 d.idx, 𝟙 d.idx, ?_⟩
  calc
    _ = Arrow.mk d.comp.hom := S.arrowMk_map_id d.comp.hom
    _ = Arrow.mk ((S.stageFunctor d.toFst).map r.hom) := by
      change Arrow.mk ((S.stageFunctor d.toFst).map r.hom ≫ eqToHom d.glue ≫
        (S.stageFunctor d.toSnd).map (𝟙 q.obj)) = _
      simp only [Functor.map_id, Category.comp_id]
      exact arrowMk_comp_eqToHom _ _
    _ = _ := (S.arrowMk_map_id _).symm

/-- Left composition with an identity-shaped representative preserves the morphism class. -/
theorem CompData.id_comp_rel {x y : S.ColimitCategory} {r : HomRep x y} {p : S.ObjRep}
    {hp : S.ιObj p.idx p.obj = x}
    (d : CompData (⟨p.idx, p.obj, p.obj, 𝟙 p.obj, hp, hp⟩ : HomRep x x) r) :
    homRel d.comp r := by
  refine homRel_trans ?_ (r.lower_rel d.toSnd)
  refine ⟨d.idx, 𝟙 d.idx, 𝟙 d.idx, ?_⟩
  calc
    _ = Arrow.mk d.comp.hom := S.arrowMk_map_id d.comp.hom
    _ = Arrow.mk ((S.stageFunctor d.toSnd).map r.hom) := by
      change Arrow.mk ((S.stageFunctor d.toFst).map (𝟙 p.obj) ≫ eqToHom d.glue ≫
        (S.stageFunctor d.toSnd).map r.hom) = _
      simp only [Functor.map_id, Category.id_comp]
      exact arrowMk_eqToHom_comp _ _
    _ = _ := (S.arrowMk_map_id _).symm

variable (S)

/-- The category structure on the explicit common-lowering quotient. -/
noncomputable instance instCategoryColimitCategory :
    Category.{max uI uC vC} S.ColimitCategory where
  Hom x y := _root_.Quotient (homSetoid x y)
  id x := _root_.Quotient.mk _ (idRep x)
  comp {x y z} f g :=
    _root_.Quotient.lift₂
      (fun (r : HomRep x y) (s : HomRep y z) =>
        (_root_.Quotient.mk _ (CompData.some r s).comp : _root_.Quotient (homSetoid x z)))
      (fun r₁ s₁ r₂ s₂ hr hs =>
        _root_.Quotient.sound
          (CompData.comp_sound hr hs (CompData.some r₁ s₁) (CompData.some r₂ s₂)))
      f g
  id_comp := by
    intro x y f
    refine _root_.Quotient.inductionOn f ?_
    intro r
    exact _root_.Quotient.sound (CompData.id_comp_rel (CompData.some (idRep x) r))
  comp_id := by
    intro x y f
    refine _root_.Quotient.inductionOn f ?_
    intro r
    exact _root_.Quotient.sound (CompData.comp_id_rel (CompData.some r (idRep y)))
  assoc := by
    intro w x y z f g h
    refine _root_.Quotient.inductionOn₃ f g h ?_
    intro r s t
    exact _root_.Quotient.sound (CompData.assoc_rel r s t)

end CategoryInstance

section Interface

variable {S}

/-- Morphisms of the colimit category are quotient classes exactly when their representatives
are related by common lowering. -/
theorem hom_mk_eq_iff {x y : S.ColimitCategory} (r₁ r₂ : HomRep x y) :
    (_root_.Quotient.mk _ r₁ : x ⟶ y) = _root_.Quotient.mk _ r₂ ↔ homRel r₁ r₂ := by
  exact _root_.Quotient.eq

/-- Composition of two representative classes is the class attached to any composition datum. -/
theorem mk_comp_mk {x y z : S.ColimitCategory} (r : HomRep x y) (s : HomRep y z)
    (d : CompData r s) :
    (_root_.Quotient.mk _ r ≫ _root_.Quotient.mk _ s : x ⟶ z) =
      _root_.Quotient.mk _ d.comp := by
  exact _root_.Quotient.sound (CompData.comp_rel (CompData.some r s) d)

/-- The identity of a colimit object is represented by any presentation of that object. -/
theorem id_eq_mk {x : S.ColimitCategory} (p : S.ObjRep) (hp : S.ιObj p.idx p.obj = x) :
    (𝟙 x : x ⟶ x) =
      _root_.Quotient.mk _ (⟨p.idx, p.obj, p.obj, 𝟙 p.obj, hp, hp⟩ : HomRep x x) := by
  exact _root_.Quotient.sound (homRel_id_id
    (_root_.Quotient.exists_rep x).choose_spec hp)

/-- A transport between colimit objects is represented by an identity at any source presentation. -/
theorem eqToHom_eq_mk {x y : S.ColimitCategory} (h : x = y) (p : S.ObjRep)
    (hp : S.ιObj p.idx p.obj = x) :
    eqToHom h =
      (_root_.Quotient.mk _ (⟨p.idx, p.obj, p.obj, 𝟙 p.obj, hp, hp.trans h⟩ : HomRep x y) :
        x ⟶ y) := by
  subst y
  exact id_eq_mk p hp

end Interface

section Cocone

/-- The canonical cocone functor from one stage into the explicit colimit category. -/
noncomputable def stageCoconeFunctor (i : S.I) : S.stage i ⥤ S.ColimitCategory where
  obj X := S.ιObj i X
  map f := _root_.Quotient.mk _ ⟨i, _, _, f, rfl, rfl⟩
  map_id X := (id_eq_mk ⟨i, X⟩ rfl).symm
  map_comp {X Y Z} f g := by
    let r : HomRep (S.ιObj i X) (S.ιObj i Y) := ⟨i, X, Y, f, rfl, rfl⟩
    let s : HomRep (S.ιObj i Y) (S.ιObj i Z) := ⟨i, Y, Z, g, rfl, rfl⟩
    let d : CompData r s := ⟨i, 𝟙 i, 𝟙 i, rfl⟩
    change _ = (_root_.Quotient.mk _ r ≫ _root_.Quotient.mk _ s :
      S.ιObj i X ⟶ S.ιObj i Z)
    rw [mk_comp_mk r s d]
    apply _root_.Quotient.sound
    refine ⟨i, 𝟙 i, 𝟙 i, ?_⟩
    have hd : Arrow.mk (f ≫ g) = Arrow.mk d.comp.hom := by
      change Arrow.mk (f ≫ g) = Arrow.mk
        ((S.stageFunctor (𝟙 i)).map f ≫ eqToHom rfl ≫ (S.stageFunctor (𝟙 i)).map g)
      simp only [eqToHom_refl, Category.id_comp, ← Functor.map_comp]
      exact (S.arrowMk_map_id (f ≫ g)).symm
    exact (S.arrowMk_map_id (f ≫ g)).trans (hd.trans (S.arrowMk_map_id d.comp.hom).symm)

/-- The cocone functors are compatible with the transition functors. -/
theorem stageCoconeFunctor_comp_eq {i j : S.I} (a : j ⟶ i) :
    S.stageFunctor a ⋙ S.stageCoconeFunctor j = S.stageCoconeFunctor i := by
  have transport {x y x' y' : S.ColimitCategory} (hx : x = x') (hy : y = y')
      (r : HomRep x' y') :
      eqToHom hx ≫ (_root_.Quotient.mk _ r : x' ⟶ y') ≫ eqToHom hy.symm =
        (_root_.Quotient.mk _ (⟨r.idx, r.src, r.tgt, r.hom,
          r.hsrc.trans hx.symm, r.htgt.trans hy.symm⟩ : HomRep x y) : x ⟶ y) := by
    subst x'
    subst y'
    simp
  refine Functor.ext (fun X => S.ιObj_lower a X) ?_
  intro X Y f
  change (_root_.Quotient.mk _
    (⟨j, _, _, (S.stageFunctor a).map f, rfl, rfl⟩ : HomRep _ _) :
      S.ιObj j ((S.stageFunctor a).obj X) ⟶ S.ιObj j ((S.stageFunctor a).obj Y)) = _
  refine Eq.trans ?_ (transport (S.ιObj_lower a X) (S.ιObj_lower a Y)
    (⟨i, X, Y, f, rfl, rfl⟩ : HomRep _ _)).symm
  apply _root_.Quotient.sound
  exact (⟨i, X, Y, f, (S.ιObj_lower a X).symm,
    (S.ιObj_lower a Y).symm⟩ : HomRep _ _).lower_rel a

end Cocone

section Descent

variable {S}

/-- Every colimit morphism between stage images is represented after a common lowering. -/
theorem exists_hom_rep {i j : S.I} {X : S.stage i} {Y : S.stage j}
    (f : S.ιObj i X ⟶ S.ιObj j Y) :
    ∃ (k : S.I) (a : k ⟶ i) (b : k ⟶ j)
      (g : (S.stageFunctor a).obj X ⟶ (S.stageFunctor b).obj Y),
      f = _root_.Quotient.mk _ ⟨k, (S.stageFunctor a).obj X, (S.stageFunctor b).obj Y, g,
        S.ιObj_lower a X, S.ιObj_lower b Y⟩ := by
  refine _root_.Quotient.inductionOn f ?_
  intro r
  obtain ⟨k₁, a₁, b₁, h₁⟩ := S.ιObj_exact r.hsrc.symm
  obtain ⟨k₂, a₂, b₂, h₂⟩ := S.ιObj_exact r.htgt.symm
  obtain ⟨m, u, v, huv⟩ := S.exists_span b₁ b₂
  have hX : (S.stageFunctor (u ≫ a₁)).obj X =
      (S.stageFunctor (u ≫ b₁)).obj r.src :=
    (S.stageFunctor_obj_comp a₁ u X).symm.trans
      ((congrArg (S.stageFunctor u).obj h₁).trans
        (S.stageFunctor_obj_comp b₁ u r.src))
  have hY : (S.stageFunctor (v ≫ a₂)).obj Y =
      (S.stageFunctor (u ≫ b₁)).obj r.tgt :=
    (S.stageFunctor_obj_comp a₂ v Y).symm.trans
      ((congrArg (S.stageFunctor v).obj h₂).trans
        ((S.stageFunctor_obj_comp b₂ v r.tgt).trans
          (congrArg (fun a => (S.stageFunctor a).obj r.tgt) huv.symm)))
  refine ⟨m, u ≫ a₁, v ≫ a₂,
    eqToHom hX ≫ (S.stageFunctor (u ≫ b₁)).map r.hom ≫ eqToHom hY.symm, ?_⟩
  apply _root_.Quotient.sound
  refine ⟨m, u ≫ b₁, 𝟙 m, ?_⟩
  rw [S.arrowMk_map_id]
  apply (arrowMk_eq_iff _ _).mpr
  exact ⟨hX.symm, hY.symm, by simp⟩

/-- Equal cocone images of parallel stage morphisms become equal after a common lowering. -/
theorem exists_stageFunctor_map_eq {i : S.I} {X Y : S.stage i} {f g : X ⟶ Y}
    (h : (S.stageCoconeFunctor i).map f = (S.stageCoconeFunctor i).map g) :
    ∃ (k : S.I) (a : k ⟶ i), (S.stageFunctor a).map f = (S.stageFunctor a).map g := by
  obtain ⟨k, a, b, hab⟩ := _root_.Quotient.exact h
  obtain ⟨n, w, hw⟩ := IsCofilteredOrEmpty.cone_maps a b
  refine ⟨n, w ≫ a, eq_of_arrowMk_eq ?_⟩
  calc
    _ = Arrow.mk ((S.stageFunctor w).map ((S.stageFunctor a).map f)) :=
      (S.arrowMk_map_map a w f).symm
    _ = Arrow.mk ((S.stageFunctor w).map ((S.stageFunctor b).map g)) :=
      congrArg (S.stageFunctor w).mapArrow.obj hab
    _ = Arrow.mk ((S.stageFunctor (w ≫ b)).map g) := S.arrowMk_map_map b w g
    _ = _ := by rw [hw]

/-- Every colimit object is in the essential image of a stage cocone functor. -/
theorem stageCoconeFunctor_obj_surjective (x : S.ColimitCategory) :
    ∃ (i : S.I) (X : S.stage i), (S.stageCoconeFunctor i).obj X = x := by
  exact S.ιObj_surjective x

/-- The cocone image of a stage morphism is its defining representative class. -/
theorem stageCoconeFunctor_map_eq {i : S.I} {X Y : S.stage i} (f : X ⟶ Y) :
    (S.stageCoconeFunctor i).map f =
      _root_.Quotient.mk _ ⟨i, X, Y, f, rfl, rfl⟩ := by
  rfl

/-- An arbitrarily transported representative class is the corresponding transported cocone map. -/
theorem mk_eq_eqToHom_comp {x y : S.ColimitCategory} {k : S.I} {A B : S.stage k}
    (g : A ⟶ B) (hA : S.ιObj k A = x) (hB : S.ιObj k B = y) :
    (_root_.Quotient.mk _ (⟨k, A, B, g, hA, hB⟩ : HomRep x y) : x ⟶ y) =
      eqToHom hA.symm ≫ (S.stageCoconeFunctor k).map g ≫ eqToHom hB := by
  subst x
  subst y
  simp [stageCoconeFunctor]

/-- Lowering a stage morphism conjugates its image under the cocone functor. -/
theorem stageCoconeFunctor_map_lower {i k : S.I} (a : k ⟶ i) {X Y : S.stage i} (f : X ⟶ Y) :
    (S.stageCoconeFunctor i).map f =
      eqToHom (S.ιObj_lower a X).symm ≫
        (S.stageCoconeFunctor k).map ((S.stageFunctor a).map f) ≫
        eqToHom (S.ιObj_lower a Y) := by
  rw [← mk_eq_eqToHom_comp _ (S.ιObj_lower a X) (S.ιObj_lower a Y)]
  apply _root_.Quotient.sound
  exact homRel_symm ((⟨i, X, Y, f, rfl, rfl⟩ : HomRep _ _).lower_rel a)

/-- Lowering a stage morphism preserves its `Arrow.mk` image under the cocone. -/
theorem arrowMk_cocone_map_lower {i k : S.I} (a : k ⟶ i) {X Y : S.stage i} (f : X ⟶ Y) :
    Arrow.mk ((S.stageCoconeFunctor i).map f) =
      Arrow.mk ((S.stageCoconeFunctor k).map ((S.stageFunctor a).map f)) := by
  apply (arrowMk_eq_iff _ _).mpr
  exact ⟨(S.ιObj_lower a X).symm, (S.ιObj_lower a Y).symm,
    stageCoconeFunctor_map_lower a f⟩

/-- A stage morphism whose cocone image is invertible becomes invertible after a common lowering. -/
theorem exists_stageFunctor_map_isIso {i : S.I} {X Y : S.stage i} (g : X ⟶ Y)
    [IsIso ((S.stageCoconeFunctor i).map g)] :
    ∃ (k : S.I) (a : k ⟶ i), IsIso ((S.stageFunctor a).map g) := by
  have cancel {A B A' B' : S.ColimitCategory} (hA : A' = A) (hB : B' = B)
      (f : A' ⟶ B') (g : B' ⟶ A')
      (h : (eqToHom hA.symm ≫ f ≫ eqToHom hB) ≫
        (eqToHom hB.symm ≫ g ≫ eqToHom hA) = 𝟙 A) : f ≫ g = 𝟙 A' := by
    subst A
    subst B
    simpa using h
  rename_i hg
  haveI : IsIso (show S.ιObj i X ⟶ S.ιObj i Y from (S.stageCoconeFunctor i).map g) := hg
  obtain ⟨k, a, b, h, hh⟩ := exists_hom_rep (inv ((S.stageCoconeFunctor i).map g))
  obtain ⟨n, w, hw⟩ := IsCofilteredOrEmpty.cone_maps a b
  let δ := w ≫ a
  let eY := S.stageFunctor_obj_comp a w Y
  let eX := (S.stageFunctor_obj_comp b w X).trans
    (congrArg (fun a => (S.stageFunctor a).obj X) hw.symm)
  let h' : (S.stageFunctor δ).obj Y ⟶ (S.stageFunctor δ).obj X :=
    eqToHom eY.symm ≫ (S.stageFunctor w).map h ≫ eqToHom eX
  have hi : inv ((S.stageCoconeFunctor i).map g) =
      eqToHom (S.ιObj_lower δ Y).symm ≫ (S.stageCoconeFunctor n).map h' ≫
        eqToHom (S.ιObj_lower δ X) := by
    refine hh.trans ?_
    rw [mk_eq_eqToHom_comp, stageCoconeFunctor_map_lower w h]
    apply eq_of_arrowMk_eq
    simp only [h', Functor.map_comp, eqToHom_map,
      arrowMk_eqToHom_comp, arrowMk_comp_eqToHom]
    trans Arrow.mk ((S.stageCoconeFunctor n).map ((S.stageFunctor w).map h))
    · exact (arrowMk_eqToHom_comp _ _).trans (arrowMk_comp_eqToHom _ _)
    · exact ((arrowMk_eqToHom_comp _ _).trans (arrowMk_comp_eqToHom _ _)).symm
  have hfg : (S.stageCoconeFunctor n).map ((S.stageFunctor δ).map g ≫ h') =
      (S.stageCoconeFunctor n).map (𝟙 _) := by
    rw [Functor.map_comp, Functor.map_id]
    have hp := IsIso.hom_inv_id ((S.stageCoconeFunctor i).map g)
    rw [hi, stageCoconeFunctor_map_lower δ g] at hp
    exact cancel (S.ιObj_lower δ X) (S.ιObj_lower δ Y) _ _ hp
  have hgf : (S.stageCoconeFunctor n).map (h' ≫ (S.stageFunctor δ).map g) =
      (S.stageCoconeFunctor n).map (𝟙 _) := by
    rw [Functor.map_comp, Functor.map_id]
    have hp := IsIso.inv_hom_id ((S.stageCoconeFunctor i).map g)
    rw [hi, stageCoconeFunctor_map_lower δ g] at hp
    exact cancel (S.ιObj_lower δ Y) (S.ιObj_lower δ X) _ _ hp
  obtain ⟨k₁, a₁, h₁⟩ := exists_stageFunctor_map_eq hfg
  obtain ⟨k₂, a₂, h₂⟩ := exists_stageFunctor_map_eq hgf
  obtain ⟨m, u, v, huv⟩ := S.exists_span a₁ a₂
  let e := u ≫ a₁
  have he₁ : S.stageFunctor e = S.stageFunctor a₁ ⋙ S.stageFunctor u :=
    congrArg Cat.Hom.toFunctor (S.diagram.map_comp a₁.op u.op)
  have he₂ : S.stageFunctor e = S.stageFunctor a₂ ⋙ S.stageFunctor v := by
    dsimp [e]
    rw [huv]
    exact congrArg Cat.Hom.toFunctor (S.diagram.map_comp a₂.op v.op)
  have H₁ : (S.stageFunctor e).map ((S.stageFunctor δ).map g ≫ h') =
      (S.stageFunctor e).map (𝟙 _) := by
    rw [he₁]
    exact congrArg (S.stageFunctor u).map h₁
  have H₂ : (S.stageFunctor e).map (h' ≫ (S.stageFunctor δ).map g) =
      (S.stageFunctor e).map (𝟙 _) := by
    rw [he₂]
    exact congrArg (S.stageFunctor v).map h₂
  haveI : IsIso ((S.stageFunctor e).map ((S.stageFunctor δ).map g)) :=
    ⟨⟨(S.stageFunctor e).map h', by simpa using H₁, by simpa using H₂⟩⟩
  refine ⟨m, e ≫ δ, ?_⟩
  have he : S.stageFunctor (e ≫ δ) = S.stageFunctor δ ⋙ S.stageFunctor e :=
    congrArg Cat.Hom.toFunctor (S.diagram.map_comp δ.op e.op)
  rw [he]
  exact ‹IsIso ((S.stageFunctor e).map ((S.stageFunctor δ).map g))›

/-- Two colimit morphisms from a common stage image admit simultaneous stage representatives. -/
theorem exists_hom_rep_pair {i₀ i : S.I} {X : S.stage i₀} {Y₁ Y₂ : S.stage i}
    (f₁ : S.ιObj i₀ X ⟶ S.ιObj i Y₁) (f₂ : S.ιObj i₀ X ⟶ S.ιObj i Y₂) :
    ∃ (k : S.I) (a : k ⟶ i₀) (b : k ⟶ i)
      (g₁ : (S.stageFunctor a).obj X ⟶ (S.stageFunctor b).obj Y₁)
      (g₂ : (S.stageFunctor a).obj X ⟶ (S.stageFunctor b).obj Y₂),
      f₁ = eqToHom (S.ιObj_lower a X).symm ≫ (S.stageCoconeFunctor k).map g₁ ≫
        eqToHom (S.ιObj_lower b Y₁) ∧
      f₂ = eqToHom (S.ιObj_lower a X).symm ≫ (S.stageCoconeFunctor k).map g₂ ≫
        eqToHom (S.ιObj_lower b Y₂) := by
  obtain ⟨k₁, a₁, b₁, g₁, hf₁⟩ := exists_hom_rep f₁
  obtain ⟨k₂, a₂, b₂, g₂, hf₂⟩ := exists_hom_rep f₂
  obtain ⟨m, u, v, ha, hb⟩ := IsCofiltered.bowtie a₁ a₂ b₁ b₂
  let A₁ := S.stageFunctor_obj_comp a₁ u X
  let B₁ := S.stageFunctor_obj_comp b₁ u Y₁
  let A₂ := (S.stageFunctor_obj_comp a₂ v X).trans
    (congrArg (fun a => (S.stageFunctor a).obj X) ha.symm)
  let B₂ := (S.stageFunctor_obj_comp b₂ v Y₂).trans
    (congrArg (fun b => (S.stageFunctor b).obj Y₂) hb.symm)
  refine ⟨m, u ≫ a₁, u ≫ b₁,
    eqToHom A₁.symm ≫ (S.stageFunctor u).map g₁ ≫ eqToHom B₁,
    eqToHom A₂.symm ≫ (S.stageFunctor v).map g₂ ≫ eqToHom B₂, ?_, ?_⟩
  · rw [hf₁, mk_eq_eqToHom_comp, stageCoconeFunctor_map_lower u g₁]
    apply eq_of_arrowMk_eq
    simp only [Functor.map_comp, eqToHom_map,
      arrowMk_eqToHom_comp, arrowMk_comp_eqToHom]
    trans Arrow.mk ((S.stageCoconeFunctor m).map ((S.stageFunctor u).map g₁))
    · exact (arrowMk_eqToHom_comp _ _).trans (arrowMk_comp_eqToHom _ _)
    · exact ((arrowMk_eqToHom_comp _ _).trans (arrowMk_comp_eqToHom _ _)).symm
  · rw [hf₂, mk_eq_eqToHom_comp, stageCoconeFunctor_map_lower v g₂]
    apply eq_of_arrowMk_eq
    simp only [Functor.map_comp, eqToHom_map,
      arrowMk_eqToHom_comp, arrowMk_comp_eqToHom]
    trans Arrow.mk ((S.stageCoconeFunctor m).map ((S.stageFunctor v).map g₂))
    · exact (arrowMk_eqToHom_comp _ _).trans (arrowMk_comp_eqToHom _ _)
    · exact ((arrowMk_eqToHom_comp _ _).trans (arrowMk_comp_eqToHom _ _)).symm

/-- An equality after one lowering remains an equality after further lowering. -/
theorem stageFunctor_map_eq_lower {k : S.I} {A B : S.stage k} {x y : A ⟶ B}
    {n : S.I} (δ : n ⟶ k) {n' : S.I} (w : n' ⟶ n)
    (h : (S.stageFunctor δ).map x = (S.stageFunctor δ).map y) :
    (S.stageFunctor (w ≫ δ)).map x = (S.stageFunctor (w ≫ δ)).map y := by
  apply eq_of_arrowMk_eq
  rw [← S.arrowMk_map_map δ w, ← S.arrowMk_map_map δ w, h]

end Descent

section NaturalStageComparison

variable {S} {D : Type*} [Category D]
variable (F : ∀ i : S.I, S.stage i ⥤ D)
variable (e : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j ≅ F i)

/-- Unit coherence for specified outgoing stage comparisons. -/
def StageComparisonUnit : Prop :=
  ∀ (i : S.I) (X : S.stage i),
    (e (𝟙 i)).hom.app X = (F i).map (eqToHom (S.stageFunctor_obj_id X))

/-- Composition coherence, including the transport in the strict stage diagram.
Only the outgoing comparisons are natural isomorphisms; no equality of outgoing
functors is required. -/
def StageComparisonComp : Prop :=
  ∀ {i j k : S.I} (a : j ⟶ i) (b : k ⟶ j) (X : S.stage i),
    (e (b ≫ a)).hom.app X =
      (F k).map (eqToHom (S.stageFunctor_obj_comp a b X).symm) ≫
        (e b).hom.app ((S.stageFunctor a).obj X) ≫ (e a).hom.app X

/-- The specified comparison along a common lowering. Both directions use only
the supplied natural isomorphisms and equality transport. The common lowering
is explicit data, so this definition makes no choice of objects or isomorphisms. -/
def objRepComparison {p q : S.ObjRep} {k : S.I}
    (a : k ⟶ p.idx) (b : k ⟶ q.idx)
    (h : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj) :
    (F p.idx).obj p.obj ≅ (F q.idx).obj q.obj :=
  ((e a).app p.obj).symm ≪≫ (F k).mapIso (eqToIso h) ≪≫ (e b).app q.obj

/-- The defining commuting triangle for the representative comparison. -/
@[simp] theorem objRepComparison_hom {p q : S.ObjRep} {k : S.I}
    (a : k ⟶ p.idx) (b : k ⟶ q.idx)
    (h : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj) :
    (objRepComparison F e a b h).hom =
      (e a).inv.app p.obj ≫ (F k).map (eqToHom h) ≫ (e b).hom.app q.obj := rfl

/-- Equality witnesses cannot affect the specified comparison. -/
theorem objRepComparison_proof_irrel {p q : S.ObjRep} {k : S.I}
    (a : k ⟶ p.idx) (b : k ⟶ q.idx)
    (h h' : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj) :
    objRepComparison F e a b h = objRepComparison F e a b h' := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on a reflexive common lowering is the identity. -/
@[simp] theorem objRepComparison_refl (p : S.ObjRep) {k : S.I} (a : k ⟶ p.idx) :
    objRepComparison F e a a (rfl : (S.stageFunctor a).obj p.obj = _) =
      Iso.refl ((F p.idx).obj p.obj) := by
  simp only [objRepComparison, eqToIso_refl, Functor.mapIso_refl]
  exact (congrArg (fun t => ((e a).app p.obj).symm ≪≫ t)
    (Iso.refl_trans ((e a).app p.obj))).trans
      (Iso.symm_self_id ((e a).app p.obj))

set_option backward.isDefEq.respectTransparency false in
/-- Reversing a common lowering reverses its specified comparison. -/
theorem objRepComparison_symm {p q : S.ObjRep} {k : S.I}
    (a : k ⟶ p.idx) (b : k ⟶ q.idx)
    (h : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj) :
    objRepComparison F e b a h.symm = (objRepComparison F e a b h).symm := by
  apply Iso.ext
  simp [objRepComparison, Functor.mapIso, eqToHom_map]

set_option backward.isDefEq.respectTransparency false in
/-- Further lowering the witness leaves the comparison unchanged. -/
theorem objRepComparison_lower (hc : StageComparisonComp F e)
    {p q : S.ObjRep} {k m : S.I} (a : k ⟶ p.idx) (b : k ⟶ q.idx)
    (h : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj)
    (c : m ⟶ k) :
    objRepComparison F e (c ≫ a) (c ≫ b)
        ((S.stageFunctor_obj_comp a c p.obj).symm.trans
          ((congrArg (S.stageFunctor c).obj h).trans
            (S.stageFunctor_obj_comp b c q.obj))) =
      objRepComparison F e a b h := by
  apply Iso.ext
  apply (cancel_epi ((e (c ≫ a)).hom.app p.obj)).mp
  simp only [objRepComparison_hom, Iso.hom_inv_id_app_assoc]
  rw [hc a c p.obj, hc b c q.obj]
  simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc,
    Iso.hom_inv_id_app_assoc]
  have hn := (e c).hom.naturality (eqToHom h)
  simpa only [Functor.comp_map, eqToHom_map, Category.assoc,
    eqToHom_trans_assoc, Iso.hom_inv_id_app_assoc] using
    congrArg (fun t => (F m).map (eqToHom (S.stageFunctor_obj_comp a c p.obj).symm) ≫
      t ≫ (e b).hom.app q.obj) hn

set_option backward.isDefEq.respectTransparency false in
/-- Any two common lowerings give the same specified comparison. Cofilteredness
is used only in this proof, to find a simultaneous refinement of both legs. -/
theorem objRepComparison_independent (hc : StageComparisonComp F e)
    {p q : S.ObjRep} {k k' : S.I}
    (a : k ⟶ p.idx) (b : k ⟶ q.idx)
    (h : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj)
    (a' : k' ⟶ p.idx) (b' : k' ⟶ q.idx)
    (h' : (S.stageFunctor a').obj p.obj = (S.stageFunctor b').obj q.obj) :
    objRepComparison F e a b h = objRepComparison F e a' b' h' := by
  obtain ⟨m, u, v, ha, hb⟩ := IsCofiltered.bowtie a a' b b'
  rw [← objRepComparison_lower F e hc a b h u,
    ← objRepComparison_lower F e hc a' b' h' v]
  simp only [ha, hb]

set_option backward.isDefEq.respectTransparency false in
/-- Comparisons compose by pasting equalities at one common stage. -/
theorem objRepComparison_trans_same {p q r : S.ObjRep} {k : S.I}
    (a : k ⟶ p.idx) (b : k ⟶ q.idx) (c : k ⟶ r.idx)
    (h : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj)
    (h' : (S.stageFunctor b).obj q.obj = (S.stageFunctor c).obj r.obj) :
    objRepComparison F e a b h ≪≫ objRepComparison F e b c h' =
      objRepComparison F e a c (h.trans h') := by
  apply Iso.ext
  simp [objRepComparison_hom, Category.assoc, eqToHom_map]

set_option backward.isDefEq.respectTransparency false in
/-- Comparisons compose for arbitrary common lowerings, independently of the
chosen witness for the composite relation. -/
theorem objRepComparison_trans (hc : StageComparisonComp F e)
    {p q r : S.ObjRep} {k₁ k₂ k₃ : S.I}
    (a : k₁ ⟶ p.idx) (b : k₁ ⟶ q.idx)
    (h : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj)
    (c : k₂ ⟶ q.idx) (d : k₂ ⟶ r.idx)
    (h' : (S.stageFunctor c).obj q.obj = (S.stageFunctor d).obj r.obj)
    (u : k₃ ⟶ p.idx) (v : k₃ ⟶ r.idx)
    (h'' : (S.stageFunctor u).obj p.obj = (S.stageFunctor v).obj r.obj) :
    objRepComparison F e a b h ≪≫ objRepComparison F e c d h' =
      objRepComparison F e u v h'' := by
  obtain ⟨m, f, g, hfg⟩ := S.exists_span b c
  rw [← objRepComparison_lower F e hc a b h f,
    ← objRepComparison_lower F e hc c d h' g]
  simp only [← hfg]
  rw [objRepComparison_trans_same]
  exact objRepComparison_independent F e hc _ _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from a lowered representative recovers exactly the supplied
transition isomorphism, including the non-definitional stage identity. -/
theorem objRepComparison_transition (hu : StageComparisonUnit F e)
    {i j : S.I} (a : j ⟶ i) (X : S.stage i) :
    objRepComparison F e (p := ⟨j, (S.stageFunctor a).obj X⟩) (q := ⟨i, X⟩)
        (𝟙 j) a (S.stageFunctor_obj_id _) = (e a).app X := by
  apply Iso.ext
  apply (cancel_epi ((e (𝟙 j)).hom.app ((S.stageFunctor a).obj X))).mp
  simp only [objRepComparison_hom, Iso.app_hom, Iso.hom_inv_id_app_assoc]
  rw [hu j ((S.stageFunctor a).obj X)]

set_option backward.isDefEq.respectTransparency false in
/-- Every witness of a reflexive object relation gives the identity. -/
theorem objRepComparison_self (hc : StageComparisonComp F e)
    (p : S.ObjRep) {k : S.I} (a b : k ⟶ p.idx)
    (h : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj p.obj) :
    objRepComparison F e a b h = Iso.refl ((F p.idx).obj p.obj) := by
  rw [objRepComparison_independent F e hc a b h (𝟙 p.idx) (𝟙 p.idx) rfl]
  exact objRepComparison_refl F e p _

set_option backward.isDefEq.respectTransparency false in
/-- Changing both object representatives by transitions gives a commuting
square with the specified outgoing natural isomorphisms. -/
theorem objRepComparison_transfer (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {p q : S.ObjRep} {i j k l : S.I}
    (a : i ⟶ p.idx) (b : j ⟶ q.idx)
    (c : k ⟶ p.idx) (d : k ⟶ q.idx)
    (h : (S.stageFunctor c).obj p.obj = (S.stageFunctor d).obj q.obj)
    (u : l ⟶ i) (v : l ⟶ j)
    (h' : (S.stageFunctor u).obj ((S.stageFunctor a).obj p.obj) =
      (S.stageFunctor v).obj ((S.stageFunctor b).obj q.obj)) :
    objRepComparison F e (p := ⟨i, (S.stageFunctor a).obj p.obj⟩)
        (q := ⟨j, (S.stageFunctor b).obj q.obj⟩) u v h' ≪≫ (e b).app q.obj =
      (e a).app p.obj ≪≫ objRepComparison F e c d h := by
  let p' : S.ObjRep := ⟨i, (S.stageFunctor a).obj p.obj⟩
  let q' : S.ObjRep := ⟨j, (S.stageFunctor b).obj q.obj⟩
  have hp : S.objRel p' p := ⟨i, 𝟙 i, a, S.stageFunctor_obj_id _⟩
  have hpq : S.objRel p q := ⟨k, c, d, h⟩
  obtain ⟨m, f, g, hfg⟩ := S.objRel_trans hp hpq
  rw [← objRepComparison_transition F e hu b q.obj,
    ← objRepComparison_transition F e hu a p.obj]
  exact (objRepComparison_trans F e hc (p := p') (q := q') (r := q)
    u v h' (𝟙 j) b (S.stageFunctor_obj_id _) f g hfg).trans
    (objRepComparison_trans F e hc (p := p') (q := p) (r := q)
      (𝟙 i) a (S.stageFunctor_obj_id _) c d h f g hfg).symm

end NaturalStageComparison

section NaturalRealization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S} {D : Type*} [Category D]
variable (F : ∀ i : S.I, S.stage i ⥤ D)
variable (e : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j ≅ F i)

/-- Comparison of equal presentations, using the existing common-lowering
construction on identity representatives. No new choice of an isomorphism is made. -/
def presentationComparison {p q : S.ObjRep}
    (h : S.ιObj p.idx p.obj = S.ιObj q.idx q.obj) :
    (F p.idx).obj p.obj ≅ (F q.idx).obj q.obj :=
  let r : HomRep (S.ιObj p.idx p.obj) (S.ιObj p.idx p.obj) :=
    ⟨p.idx, p.obj, p.obj, 𝟙 _, rfl, rfl⟩
  let s : HomRep (S.ιObj p.idx p.obj) (S.ιObj p.idx p.obj) :=
    ⟨q.idx, q.obj, q.obj, 𝟙 _, h.symm, h.symm⟩
  let d := CompData.some r s
  objRepComparison F e d.toFst d.toSnd d.glue

/-- Every explicit witness computes the comparison of presentations. -/
theorem presentationComparison_eq (hc : StageComparisonComp F e)
    {p q : S.ObjRep} (h : S.ιObj p.idx p.obj = S.ιObj q.idx q.obj)
    {k : S.I} (a : k ⟶ p.idx) (b : k ⟶ q.idx)
    (hab : (S.stageFunctor a).obj p.obj = (S.stageFunctor b).obj q.obj) :
    presentationComparison F e h = objRepComparison F e a b hab :=
  objRepComparison_independent F e hc _ _ _ a b hab

@[simp] theorem presentationComparison_self (hc : StageComparisonComp F e)
    (p : S.ObjRep) (h : S.ιObj p.idx p.obj = S.ιObj p.idx p.obj) :
    presentationComparison F e h = Iso.refl ((F p.idx).obj p.obj) := by
  rw [presentationComparison_eq F e hc h (𝟙 p.idx) (𝟙 p.idx) rfl]
  exact objRepComparison_refl F e p _

/-- The comparison depends only on endpoints and composes transitively. -/
theorem presentationComparison_trans (hc : StageComparisonComp F e)
    {p q r : S.ObjRep}
    (h : S.ιObj p.idx p.obj = S.ιObj q.idx q.obj)
    (h' : S.ιObj q.idx q.obj = S.ιObj r.idx r.obj) :
    presentationComparison F e h ≪≫ presentationComparison F e h' =
      presentationComparison F e (h.trans h') := by
  unfold presentationComparison
  exact objRepComparison_trans F e hc _ _ _ _ _ _ _ _ _

/-- For a transition, the presentation comparison is the specified comparison. -/
theorem presentationComparison_transition (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {i j : S.I} (a : j ⟶ i) (X : S.stage i) :
    presentationComparison F e (p := ⟨j, (S.stageFunctor a).obj X⟩)
      (q := ⟨i, X⟩) (S.ιObj_lower a X) = (e a).app X := by
  rw [presentationComparison_eq F e hc _ (𝟙 j) a (S.stageFunctor_obj_id _)]
  exact objRepComparison_transition F e hu a X

/-- Reuse the representative already used by the colimit identity. -/
def realizationObjRep (x : S.ColimitCategory) : S.ObjRep :=
  ⟨(idRep x).idx, (idRep x).src⟩

@[simp] theorem realizationObjRep_spec (x : S.ColimitCategory) :
    S.ιObj (realizationObjRep x).idx (realizationObjRep x).obj = x :=
  (idRep x).hsrc

/-- The object value of a general realization. The representative comes from
the proved quotient representative existence used in `idRep`. -/
def realizationObj (x : S.ColimitCategory) : D :=
  (F (realizationObjRep x).idx).obj (realizationObjRep x).obj

/-- Compare any presentation to the selected presentation of its quotient object. -/
def realizationPresentationIso {x : S.ColimitCategory} (i : S.I) (X : S.stage i)
    (h : S.ιObj i X = x) : (F i).obj X ≅ realizationObj F x :=
  presentationComparison F e (p := ⟨i, X⟩) (q := realizationObjRep x)
    (h.trans (realizationObjRep_spec x).symm)

/-- Lowering a presentation uses exactly the input natural comparison. -/
theorem realizationPresentationIso_lower (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {x : S.ColimitCategory}
    {i j : S.I} (a : j ⟶ i) (X : S.stage i) (h : S.ιObj i X = x) :
    realizationPresentationIso F e j ((S.stageFunctor a).obj X)
        ((S.ιObj_lower a X).trans h) =
      (e a).app X ≪≫ realizationPresentationIso F e i X h := by
  unfold realizationPresentationIso
  rw [← presentationComparison_transition F e hu hc a X,
    presentationComparison_trans F e hc]

/-- Equality of stage objects gives the expected middle transport. -/
theorem realizationPresentationIso_glue {x : S.ColimitCategory} {i : S.I}
    {X Y : S.stage i} (h : X = Y) (hx : S.ιObj i X = x) (hy : S.ιObj i Y = x) :
    (realizationPresentationIso F e i X hx).hom ≫
        (realizationPresentationIso F e i Y hy).inv = (F i).map (eqToHom h) := by
  subst Y
  simp

/-- A representative is evaluated by source comparison inverse, stage map,
and target comparison, in that order. -/
def realizationRep {x y : S.ColimitCategory} (r : HomRep x y) :
    realizationObj F x ⟶ realizationObj F y :=
  (realizationPresentationIso F e r.idx r.src r.hsrc).inv ≫
    (F r.idx).map r.hom ≫ (realizationPresentationIso F e r.idx r.tgt r.htgt).hom

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation respects lowering. -/
theorem realizationRep_lower (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {x y : S.ColimitCategory}
    (r : HomRep x y) {k : S.I} (a : k ⟶ r.idx) :
    realizationRep F e (r.lower a) = realizationRep F e r := by
  dsimp only [realizationRep, HomRep.lower]
  rw [realizationPresentationIso_lower F e hu hc a r.src r.hsrc,
    realizationPresentationIso_lower F e hu hc a r.tgt r.htgt]
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom, Category.assoc]
  have hn := (e a).hom.naturality r.hom
  simpa only [Functor.comp_map, Category.assoc, Iso.inv_hom_id_app_assoc] using
    congrArg (fun t => (realizationPresentationIso F e r.idx r.src r.hsrc).inv ≫
      (e a).inv.app r.src ≫ t ≫
        (realizationPresentationIso F e r.idx r.tgt r.htgt).hom) hn

/-- Arrow equality at a fixed stage suffices for equality of evaluated representatives. -/
theorem realizationRep_arrow_congr {x y : S.ColimitCategory} {i : S.I}
    {A B C E : S.stage i} (f : A ⟶ B) (g : C ⟶ E)
    (hA : S.ιObj i A = x) (hB : S.ιObj i B = y)
    (hC : S.ιObj i C = x) (hE : S.ιObj i E = y)
    (h : Arrow.mk f = Arrow.mk g) :
    realizationRep F e (⟨i, A, B, f, hA, hB⟩ : HomRep x y) =
      realizationRep F e ⟨i, C, E, g, hC, hE⟩ := by
  obtain ⟨h₁, h₂, h⟩ := (arrowMk_eq_iff f g).mp h
  subst C
  subst E
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst g
  rfl

/-- Evaluation is independent of all morphism representatives. -/
theorem realizationRep_sound (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {x y : S.ColimitCategory}
    {r s : HomRep x y} (h : homRel r s) :
    realizationRep F e r = realizationRep F e s := by
  obtain ⟨k, a, b, hab⟩ := h
  rw [← realizationRep_lower F e hu hc r a, ← realizationRep_lower F e hu hc s b]
  exact realizationRep_arrow_congr F e _ _ _ _ _ _ hab

/-- Evaluation respects every composition datum. -/
theorem realizationRep_comp (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {x y z : S.ColimitCategory}
    {r : HomRep x y} {s : HomRep y z} (d : CompData r s) :
    realizationRep F e d.comp = realizationRep F e r ≫ realizationRep F e s := by
  rw [← realizationRep_lower F e hu hc r d.toFst,
    ← realizationRep_lower F e hu hc s d.toSnd]
  simp only [realizationRep, CompData.comp, HomRep.lower, Functor.map_comp]
  rw [← realizationPresentationIso_glue F e d.glue
    ((S.ιObj_lower d.toFst r.tgt).trans r.htgt)
    ((S.ιObj_lower d.toSnd s.src).trans s.hsrc)]
  simp only [Category.assoc]

/-- Realization of a coherently compatible family of outgoing functors. -/
def realization (hu : StageComparisonUnit F e) (hc : StageComparisonComp F e) :
    S.ColimitCategory ⥤ D where
  obj := realizationObj F
  map := _root_.Quotient.lift (realizationRep F e)
    (fun _ _ h => realizationRep_sound F e hu hc h)
  map_id x := by
    change realizationRep F e (idRep x) = _
    simp [realizationRep, idRep]
  map_comp f g := by
    refine _root_.Quotient.inductionOn₂ f g ?_
    intro r s
    exact realizationRep_comp F e hu hc (CompData.some r s)

@[simp] theorem realization_map_mk (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {x y : S.ColimitCategory} (r : HomRep x y) :
    (realization F e hu hc).map (_root_.Quotient.mk _ r : x ⟶ y) =
      realizationRep F e r := rfl

/-- Stage computation of the general realization. -/
def realizationStageIso (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) (i : S.I) :
    S.stageCoconeFunctor i ⋙ realization F e hu hc ≅ F i :=
  NatIso.ofComponents (fun X => (realizationPresentationIso F e i X rfl).symm)
    (by
      intro X Y f
      simp [realization, stageCoconeFunctor, realizationRep, Category.assoc])

/-- Evaluation of equality transport in terms of an arbitrary stage presentation. -/
theorem realization_map_eqToHom (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {i : S.I} (X : S.stage i)
    {y : S.ColimitCategory} (h : S.ιObj i X = y) :
    (realization F e hu hc).map (eqToHom h) =
      (realizationPresentationIso F e i X rfl).inv ≫
        (realizationPresentationIso F e i X h).hom := by
  rw [eqToHom_eq_mk h ⟨i, X⟩ rfl, realization_map_mk]
  simp [realizationRep]

/-- The stage computations recover precisely the supplied transition comparison. -/
theorem realizationStageIso_transition (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {i j : S.I} (a : j ⟶ i) (X : S.stage i) :
    (realizationStageIso F e hu hc j).hom.app ((S.stageFunctor a).obj X) ≫
        (e a).hom.app X =
      (realization F e hu hc).map (eqToHom (S.ιObj_lower a X)) ≫
        (realizationStageIso F e hu hc i).hom.app X := by
  rw [realization_map_eqToHom, realizationPresentationIso_lower F e hu hc a X rfl]
  simp [realizationStageIso, Category.assoc]

/-- The common-stage formula for a descended arrow, including its endpoint comparisons. -/
theorem realization_map_descended (hu : StageComparisonUnit F e)
    (hc : StageComparisonComp F e) {i j k : S.I} (a : k ⟶ i) (b : k ⟶ j)
    (X : S.stage i) (Y : S.stage j)
    (g : (S.stageFunctor a).obj X ⟶ (S.stageFunctor b).obj Y) :
    (realization F e hu hc).map (eqToHom (S.ιObj_lower a X).symm ≫
      (S.stageCoconeFunctor k).map g ≫ eqToHom (S.ιObj_lower b Y)) =
      (realizationPresentationIso F e i X rfl).inv ≫ (e a).inv.app X ≫
        (F k).map g ≫ (e b).hom.app Y ≫
          (realizationPresentationIso F e j Y rfl).hom := by
  rw [← mk_eq_eqToHom_comp g (S.ιObj_lower a X) (S.ιObj_lower b Y),
    realization_map_mk]
  simp only [realizationRep, realizationPresentationIso_lower F e hu hc,
    Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom, Category.assoc]

end NaturalRealization

section StrictRealization

variable {S} {D : Type*} [Category D]

/-- A strictly compatible family of stage functors descends on objects.
This interface uses functor equalities, so its unit and composition coherences
hold by proof irrelevance. -/
def strictRealizationObj (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i) :
    S.ColimitCategory → D :=
  _root_.Quotient.lift (fun p : S.ObjRep => (F p.idx).obj p.obj) (by
    intro p q hpq
    obtain ⟨k, a, b, hab⟩ := hpq
    exact (congrArg (fun G : S.stage p.idx ⥤ D => G.obj p.obj) (hF a)).symm.trans
      ((congrArg (F k).obj hab).trans
        (congrArg (fun G : S.stage q.idx ⥤ D => G.obj q.obj) (hF b))))

@[simp] theorem strictRealizationObj_ιObj (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    (i : S.I) (X : S.stage i) :
    strictRealizationObj F hF (S.ιObj i X) = (F i).obj X := rfl

/-- Evaluate a stage representative, transporting only along its stated endpoints. -/
def strictRealizationRep (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    {x y : S.ColimitCategory} (r : HomRep x y) :
    strictRealizationObj F hF x ⟶ strictRealizationObj F hF y :=
  eqToHom (congrArg (strictRealizationObj F hF) r.hsrc).symm ≫
    (F r.idx).map r.hom ≫ eqToHom (congrArg (strictRealizationObj F hF) r.htgt)

/-- Endpoint transports disappear when evaluating in the arrow category. -/
theorem arrowMk_strictRealizationRep (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    {x y : S.ColimitCategory} (r : HomRep x y) :
    Arrow.mk (strictRealizationRep F hF r) = Arrow.mk ((F r.idx).map r.hom) := by
  exact (arrowMk_eqToHom_comp _ _).trans (arrowMk_comp_eqToHom _ _)

/-- Evaluation is compatible with every lowering. -/
theorem strictRealizationRep_lower (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    {x y : S.ColimitCategory} (r : HomRep x y) {k : S.I} (a : k ⟶ r.idx) :
    strictRealizationRep F hF (r.lower a) = strictRealizationRep F hF r := by
  apply eq_of_arrowMk_eq
  rw [arrowMk_strictRealizationRep, arrowMk_strictRealizationRep]
  exact congrArg (fun G : S.stage r.idx ⥤ D => Arrow.mk (G.map r.hom)) (hF a)

/-- In particular evaluation does not depend on the chosen morphism representative. -/
theorem strictRealizationRep_sound (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    {x y : S.ColimitCategory} {r s : HomRep x y} (hrs : homRel r s) :
    strictRealizationRep F hF r = strictRealizationRep F hF s := by
  obtain ⟨k, a, b, hab⟩ := hrs
  rw [← strictRealizationRep_lower F hF r a, ← strictRealizationRep_lower F hF s b]
  apply eq_of_arrowMk_eq
  rw [arrowMk_strictRealizationRep, arrowMk_strictRealizationRep]
  exact congrArg (F k).mapArrow.obj hab

/-- Evaluation respects any composition datum, not just the selected one. -/
theorem strictRealizationRep_comp (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    {x y z : S.ColimitCategory} {r : HomRep x y} {s : HomRep y z}
    (d : CompData r s) :
    strictRealizationRep F hF d.comp =
      strictRealizationRep F hF r ≫ strictRealizationRep F hF s := by
  rw [← strictRealizationRep_lower F hF r d.toFst,
    ← strictRealizationRep_lower F hF s d.toSnd]
  apply eq_of_arrowMk_eq
  rw [arrowMk_strictRealizationRep]
  change Arrow.mk ((F d.idx).map (_ ≫ _ ≫ _)) = _
  simp only [Functor.map_comp, eqToHom_map]
  exact (arrowMk_glue_comp_congr
    (arrowMk_strictRealizationRep F hF (r.lower d.toFst)).symm
    (arrowMk_strictRealizationRep F hF (s.lower d.toSnd)).symm
    (congrArg (F d.idx).obj d.glue) rfl).trans (by simp)

/-- The outgoing realization of a strictly compatible family. No object or
morphism is selected from an existence assertion. -/
def strictRealization (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i) :
    S.ColimitCategory ⥤ D where
  obj := strictRealizationObj F hF
  map := _root_.Quotient.lift (strictRealizationRep F hF)
    (fun _ _ h => strictRealizationRep_sound F hF h)
  map_id x := by
    change strictRealizationRep F hF (idRep x) = _
    simp [strictRealizationRep, idRep]
  map_comp f g := by
    refine _root_.Quotient.inductionOn₂ f g ?_
    intro r s
    exact strictRealizationRep_comp F hF (CompData.some r s)

@[simp] theorem strictRealization_map_mk (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    {x y : S.ColimitCategory} (r : HomRep x y) :
    (strictRealization F hF).map (_root_.Quotient.mk _ r : x ⟶ y) =
      strictRealizationRep F hF r := rfl

/-- The strict realization computes to the prescribed functor on each stage. -/
theorem stageCoconeFunctor_strictRealization (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i) (i : S.I) :
    S.stageCoconeFunctor i ⋙ strictRealization F hF = F i := by
  refine Functor.ext (fun _ => rfl) ?_
  intro X Y f
  rfl

/-- The computation isomorphism, with its specified equality as data source. -/
def strictRealizationStageIso (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i) (i : S.I) :
    S.stageCoconeFunctor i ⋙ strictRealization F hF ≅ F i :=
  eqToIso (stageCoconeFunctor_strictRealization F hF i)

section StrictComparison

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Strict compatibility supplies the natural comparisons of the general interface. -/
def strictStageComparison (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    {i j : S.I} (a : j ⟶ i) : S.stageFunctor a ⋙ F j ≅ F i :=
  eqToIso (hF a)

theorem strictStageComparison_unit (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i) :
    StageComparisonUnit F (strictStageComparison F hF) := by
  intro i X
  simp [strictStageComparison, eqToHom_map]

theorem strictStageComparison_comp (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i) :
    StageComparisonComp F (strictStageComparison F hF) := by
  intro i j k a b X
  simp [strictStageComparison, eqToHom_map, eqToHom_trans]

/-- With equality comparisons, every presentation comparison is equality transport. -/
theorem presentationComparison_strict (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i)
    {p q : S.ObjRep} (h : S.ιObj p.idx p.obj = S.ιObj q.idx q.obj) :
    presentationComparison F (strictStageComparison F hF) h =
      eqToIso (congrArg (strictRealizationObj F hF) h) := by
  apply Iso.ext
  simp [presentationComparison, objRepComparison, strictStageComparison, eqToHom_map,
    eqToHom_trans]

/-- The general realization specializes canonically to the existing strict realization. -/
def realizationStrictIso (F : ∀ i : S.I, S.stage i ⥤ D)
    (hF : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j = F i) :
    realization F (strictStageComparison F hF) (strictStageComparison_unit F hF)
        (strictStageComparison_comp F hF) ≅ strictRealization F hF :=
  NatIso.ofComponents
    (fun x => eqToIso (congrArg (strictRealizationObj F hF) (realizationObjRep_spec x)))
    (by
      intro x y f
      refine _root_.Quotient.inductionOn f ?_
      intro r
      change realizationRep F (strictStageComparison F hF) r ≫
          eqToHom (congrArg (strictRealizationObj F hF) (realizationObjRep_spec y)) =
        eqToHom (congrArg (strictRealizationObj F hF) (realizationObjRep_spec x)) ≫
          strictRealizationRep F hF r
      simp [realizationRep, realizationPresentationIso, presentationComparison_strict,
        strictRealizationRep, Category.assoc, eqToHom_trans, eqToHom_trans_assoc])

end StrictComparison

end StrictRealization

section RealizationCriteria

variable {S} {D : Type*} [Category D]

/-- Object descent implies essential surjectivity of an outgoing functor.
The witnesses are eliminated only in this proposition. -/
theorem realization_essSurj (G : S.ColimitCategory ⥤ D)
    (hobj : ∀ Y : D, ∃ (i : S.I) (X : S.stage i),
      Nonempty (G.obj (S.ιObj i X) ≅ Y)) : G.EssSurj := by
  constructor
  intro Y
  obtain ⟨i, X, hX⟩ := hobj Y
  exact ⟨S.ιObj i X, hX⟩

/-- To prove fullness it suffices to descend arrows between stage images
at a common lower stage. The formula includes both endpoint transports. -/
theorem realization_full (G : S.ColimitCategory ⥤ D)
    (hhom : ∀ (i j : S.I) (X : S.stage i) (Y : S.stage j)
      (f : G.obj (S.ιObj i X) ⟶ G.obj (S.ιObj j Y)),
      ∃ (k : S.I) (a : k ⟶ i) (b : k ⟶ j)
        (g : (S.stageFunctor a).obj X ⟶ (S.stageFunctor b).obj Y),
        f = G.map (eqToHom (S.ιObj_lower a X).symm ≫
          (S.stageCoconeFunctor k).map g ≫ eqToHom (S.ιObj_lower b Y))) : G.Full := by
  constructor
  intro x y f
  obtain ⟨i, X, rfl⟩ := S.ιObj_surjective x
  obtain ⟨j, Y, rfl⟩ := S.ιObj_surjective y
  obtain ⟨k, a, b, g, hg⟩ := hhom i j X Y f
  exact ⟨_, hg.symm⟩

/-- Applying an outgoing functor to a representative leaves the same arrow
image as applying it to the corresponding stage cocone map. -/
theorem arrowMk_map_mk (G : S.ColimitCategory ⥤ D)
    {x y : S.ColimitCategory} (r : HomRep x y) :
    Arrow.mk (G.map (_root_.Quotient.mk _ r : x ⟶ y)) =
      Arrow.mk (G.map ((S.stageCoconeFunctor r.idx).map r.hom)) := by
  rw [mk_eq_eqToHom_comp]
  simp only [Functor.map_comp, eqToHom_map]
  exact (arrowMk_eqToHom_comp _ _).trans (arrowMk_comp_eqToHom _ _)

/-- Equality descent implies faithfulness. Stage endpoints are allowed to be
presented differently, but must already define the same colimit endpoints.
Thus this criterion does not impose injectivity on objects. -/
theorem realization_faithful (G : S.ColimitCategory ⥤ D)
    (heq : ∀ (i j : S.I) (A B : S.stage i) (C E : S.stage j)
      (_ : S.ιObj i A = S.ιObj j C) (_ : S.ιObj i B = S.ιObj j E)
      (f : A ⟶ B) (g : C ⟶ E),
      Arrow.mk (G.map ((S.stageCoconeFunctor i).map f)) =
        Arrow.mk (G.map ((S.stageCoconeFunctor j).map g)) →
      ∃ (k : S.I) (a : k ⟶ i) (b : k ⟶ j),
        Arrow.mk ((S.stageFunctor a).map f) = Arrow.mk ((S.stageFunctor b).map g)) :
    G.Faithful := by
  constructor
  intro x y f g
  refine _root_.Quotient.inductionOn₂ f g ?_
  intro r s hrs
  apply _root_.Quotient.sound
  apply heq r.idx s.idx r.src r.tgt s.src s.tgt
    (r.hsrc.trans s.hsrc.symm) (r.htgt.trans s.htgt.symm) r.hom s.hom
  exact (arrowMk_map_mk G r).symm.trans
    ((congrArg Arrow.mk hrs).trans (arrowMk_map_mk G s))

end RealizationCriteria

section NaturalRealizationCriteria

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S} {D : Type*} [Category D]
variable (F : ∀ i : S.I, S.stage i ⥤ D)
variable (e : ∀ {i j : S.I} (a : j ⟶ i), S.stageFunctor a ⋙ F j ≅ F i)
variable (hu : StageComparisonUnit F e) (hc : StageComparisonComp F e)

/-- Essential surjectivity follows from stage object descent. -/
theorem realization_essSurj_of_stage
    (hobj : ∀ Y : D, ∃ (i : S.I) (X : S.stage i), Nonempty ((F i).obj X ≅ Y)) :
    (realization F e hu hc).EssSurj := by
  apply realization_essSurj
  intro Y
  obtain ⟨i, X, ⟨h⟩⟩ := hobj Y
  exact ⟨i, X, ⟨(realizationStageIso F e hu hc i).app X ≪≫ h⟩⟩

/-- Fullness follows from descent of arrows between the specified stage images. -/
theorem realization_full_of_stage
    (hhom : ∀ (i j : S.I) (X : S.stage i) (Y : S.stage j)
      (f : (F i).obj X ⟶ (F j).obj Y),
      ∃ (k : S.I) (a : k ⟶ i) (b : k ⟶ j)
        (g : (S.stageFunctor a).obj X ⟶ (S.stageFunctor b).obj Y),
        f = (e a).inv.app X ≫ (F k).map g ≫ (e b).hom.app Y) :
    (realization F e hu hc).Full := by
  apply realization_full
  intro i j X Y f
  obtain ⟨k, a, b, g, hg⟩ := hhom i j X Y
    ((realizationPresentationIso F e i X rfl).hom ≫ f ≫
      (realizationPresentationIso F e j Y rfl).inv)
  refine ⟨k, a, b, g, ?_⟩
  rw [realization_map_descended]
  apply (cancel_epi (realizationPresentationIso F e i X rfl).hom).mp
  apply (cancel_mono (realizationPresentationIso F e j Y rfl).inv).mp
  simpa [Category.assoc] using hg

/-- Faithfulness follows from equality descent for the explicit evaluated stage
arrows. Endpoints may have different presentations of the same quotient object. -/
theorem realization_faithful_of_stage
    (heq : ∀ (i j : S.I) (A B : S.stage i) (C E : S.stage j)
      (_ : S.ιObj i A = S.ιObj j C) (_ : S.ιObj i B = S.ιObj j E)
      (f : A ⟶ B) (g : C ⟶ E),
      Arrow.mk (realizationRep F e (⟨i, A, B, f, rfl, rfl⟩ :
        HomRep (S.ιObj i A) (S.ιObj i B))) =
        Arrow.mk (realizationRep F e (⟨j, C, E, g, rfl, rfl⟩ :
          HomRep (S.ιObj j C) (S.ιObj j E))) →
      ∃ (k : S.I) (a : k ⟶ i) (b : k ⟶ j),
        Arrow.mk ((S.stageFunctor a).map f) = Arrow.mk ((S.stageFunctor b).map g)) :
    (realization F e hu hc).Faithful := by
  apply realization_faithful
  intro i j A B C E hA hB f g h
  exact heq i j A B C E hA hB f g h

end NaturalRealizationCriteria

end CofilteredSiteDiagram

end CategoryTheory
