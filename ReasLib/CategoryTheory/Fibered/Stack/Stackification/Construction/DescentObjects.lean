module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Grothendieck
public meta import Mathlib.Tactic.FailIfNoProgress

/-!
# Objects and morphisms represented by cover descent data

An object is a covering sieve with an actual descent datum. A morphism is a
descent morphism on an actual common refinement, modulo further refinement.
The constructors use sieve pullback and intersection directly, without choosing
from a stack-effectiveness or equivalence theorem.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology
open Pseudofunctor.LocallyDiscreteOpToCat

noncomputable section

universe u v uF vF

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

private def descentLaws {U : C} (R : J.Cover U)
    (obj : ∀ I : R.Arrow, F.obj (.mk (op I.Y)))
    (hom : ∀ {Y : C} (q : Y ⟶ U) {I L : R.Arrow}
      (f : Y ⟶ I.Y) (g : Y ⟶ L.Y) (_ : f ≫ I.f = q) (_ : g ≫ L.f = q),
      (F.map f.op.toLoc).toFunctor.obj (obj I) ⟶ (F.map g.op.toLoc).toFunctor.obj (obj L)) : Prop :=
  (∀ {Y' Y : C} (k : Y' ⟶ Y) (q : Y ⟶ U) (q' : Y' ⟶ U) (hq : k ≫ q = q')
    {I L : R.Arrow} (f : Y ⟶ I.Y) (g : Y ⟶ L.Y) (hf : f ≫ I.f = q) (hg : g ≫ L.f = q)
    (kf : Y' ⟶ I.Y) (kg : Y' ⟶ L.Y) (hkf : k ≫ f = kf) (hkg : k ≫ g = kg),
    pullHom (hom q f g hf hg) k kf kg hkf hkg =
      hom q' kf kg (by rw [← hkf, Category.assoc, hf, hq])
        (by rw [← hkg, Category.assoc, hg, hq])) ∧
  (∀ {Y : C} (q : Y ⟶ U) {I : R.Arrow} (f : Y ⟶ I.Y) (hf : f ≫ I.f = q),
    hom q f f hf hf = 𝟙 _) ∧
  (∀ {Y : C} (q : Y ⟶ U) {I L M : R.Arrow}
    (f : Y ⟶ I.Y) (g : Y ⟶ L.Y) (h : Y ⟶ M.Y)
    (hf : f ≫ I.f = q) (hg : g ≫ L.f = q) (hh : h ≫ M.f = q),
    hom q f g hf hg ≫ hom q g h hg hh = hom q f h hf hh)

private def descentHomComm {U : C} {R : J.Cover U}
    (D E : F.DescentData (fun I : R.Arrow ↦ I.f)) (hom : ∀ I, D.obj I ⟶ E.obj I) : Prop :=
  ∀ {Y : C} (q : Y ⟶ U) {I L : R.Arrow} (f : Y ⟶ I.Y) (g : Y ⟶ L.Y)
    (hf : f ≫ I.f = q) (hg : g ≫ L.f = q),
    (F.map f.op.toLoc).toFunctor.map (hom I) ≫ E.hom q f g hf hg =
      D.hom q f g hf hg ≫ (F.map g.op.toLoc).toFunctor.map (hom L)

private def restrictDatumObj {U : C} {R S : J.Cover U}
    (D : F.DescentData (fun I : S.Arrow ↦ I.f)) (h : R ≤ S) (I : R.Arrow) :
    F.obj (.mk (op I.Y)) := D.obj ⟨I.Y, I.f, h I.f I.hf⟩

private def restrictDatumHom {U : C} {R S : J.Cover U}
    (D : F.DescentData (fun I : S.Arrow ↦ I.f)) (h : R ≤ S)
    {T : C} (q : T ⟶ U) {I L : R.Arrow} (k : T ⟶ I.Y) (l : T ⟶ L.Y)
    (hk : k ≫ I.f = q) (hl : l ≫ L.f = q) :
    (F.map k.op.toLoc).toFunctor.obj (restrictDatumObj J F D h I) ⟶
      (F.map l.op.toLoc).toFunctor.obj (restrictDatumObj J F D h L) :=
  D.hom q (i₁ := ⟨I.Y, I.f, h I.f I.hf⟩) (i₂ := ⟨L.Y, L.f, h L.f L.hf⟩) k l hk hl

set_option backward.isDefEq.respectTransparency false in
private theorem restrictDatum_laws {U : C} {R S : J.Cover U}
    (D : F.DescentData (fun I : S.Arrow ↦ I.f)) (h : R ≤ S) :
    descentLaws J F R (restrictDatumObj J F D h) (@restrictDatumHom _ _ J F U R S D h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y' Y k q q' hq I L f g hf hg kf kg hkf hkg
    exact D.pullHom_hom k q q' hq
      (i₁ := ⟨I.Y, I.f, h I.f I.hf⟩) (i₂ := ⟨L.Y, L.f, h L.f L.hf⟩)
      f g hf hg kf kg hkf hkg
  · intro Y q I f hf
    exact D.hom_self q (i := ⟨I.Y, I.f, h I.f I.hf⟩) f hf
  · intro Y q I L M f g k hf hg hk
    exact D.hom_comp q
      (i₁ := ⟨I.Y, I.f, h I.f I.hf⟩) (i₂ := ⟨L.Y, L.f, h L.f L.hf⟩)
      (i₃ := ⟨M.Y, M.f, h M.f M.hf⟩) f g k hf hg hk

/-- Restrict a descent datum to a subsieve without changing its objects or arrows. -/
def restrictDatum {U : C} {R S : J.Cover U} (D : F.DescentData (fun I : S.Arrow ↦ I.f))
    (h : R ≤ S) : F.DescentData (fun I : R.Arrow ↦ I.f) where
  obj := restrictDatumObj J F D h
  hom := fun {T} q {I L} k l hk hl ↦ restrictDatumHom J F D h q k l hk hl
  pullHom_hom := fun {Y' Y} g q q' hq {I L} f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ ↦
    (restrictDatum_laws J F D h).1 g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
  hom_self := fun {Y} q {I} g hg ↦ (restrictDatum_laws J F D h).2.1 q g hg
  hom_comp := fun {Y} q {I L M} f g h₃ hf hg hh ↦
    (restrictDatum_laws J F D h).2.2 q f g h₃ hf hg hh

/-- An actual cover and an actual compatible descent datum. -/
structure ObjectData (U : C) where
  /-- The covering sieve on which the data are represented. -/
  cover : J.Cover U
  /-- The descent datum on the chosen covering sieve. -/
  datum : F.DescentData (fun I : cover.Arrow ↦ I.f)

/-- A morphism represented on a specified common refinement of two covers. -/
structure RawHom {U : C} (a b : ObjectData J F U) where
  /-- The covering sieve on which the data are represented. -/
  cover : J.Cover U
  /-- The representative cover refines the source cover. -/
  left : cover ≤ a.cover
  /-- The representative cover refines the target cover. -/
  right : cover ≤ b.cover
  /-- The descent morphism on the common refinement. -/
  arrow : restrictDatum J F a.datum left ⟶ restrictDatum J F b.datum right

namespace RawHom

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_laws {U : C} {a b : ObjectData J F U} (φ : RawHom J F a b)
    {R : J.Cover U} (h : R ≤ φ.cover) :
    descentHomComm J F
      (restrictDatum J F a.datum (le_trans h φ.left))
      (restrictDatum J F b.datum (le_trans h φ.right))
      (fun I ↦ φ.arrow.hom ⟨I.Y, I.f, h I.f I.hf⟩) := by
  intro Y q I L f g hf hg
  exact φ.arrow.comm q (i₁ := ⟨I.Y, I.f, h I.f I.hf⟩)
    (i₂ := ⟨L.Y, L.f, h L.f L.hf⟩) f g hf hg

/-- Restrict a represented descent morphism to a smaller covering sieve. -/
def restrict {U : C} {a b : ObjectData J F U} (φ : RawHom J F a b)
    {R : J.Cover U} (h : R ≤ φ.cover) : RawHom J F a b where
  cover := R
  left := le_trans h φ.left
  right := le_trans h φ.right
  arrow :=
    { hom I := φ.arrow.hom ⟨I.Y, I.f, h I.f I.hf⟩
      comm := fun {Y} q {I L} f g hf hg ↦ restrict_laws J F φ h q f g hf hg }

/-- Two represented descent morphisms agree when their arrows coincide on a
common covering refinement. -/
def Equivalent {U : C} {a b : ObjectData J F U} (φ ψ : RawHom J F a b) : Prop :=
  ∃ (R : J.Cover U) (hφ : R ≤ φ.cover) (hψ : R ≤ ψ.cover),
    (restrict J F φ hφ).arrow = (restrict J F ψ hψ).arrow

/-- Equality after common refinement is an equivalence relation. -/
theorem equivalent_equivalence {U : C} (a b : ObjectData J F U) :
    _root_.Equivalence (@Equivalent _ _ J F U a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ
    exact ⟨φ.cover, le_rfl, le_rfl, rfl⟩
  · rintro φ ψ ⟨R, hφ, hψ, h⟩
    exact ⟨R, hψ, hφ, h.symm⟩
  · rintro φ ψ τ ⟨R, hφ, hψ, h⟩ ⟨S, hψ', hτ, h'⟩
    refine ⟨R ⊓ S, le_trans inf_le_left hφ, le_trans inf_le_right hτ, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    exact (congrArg (fun f ↦ f.hom ⟨I.Y, I.f, I.hf.1⟩) h).trans
      (congrArg (fun f ↦ f.hom ⟨I.Y, I.f, I.hf.2⟩) h')

private theorem id_laws {U : C} (a : ObjectData J F U) :
    descentHomComm J F (restrictDatum J F a.datum le_rfl)
      (restrictDatum J F a.datum le_rfl) (fun _ ↦ 𝟙 _) := by
  intro Y q I L f g hf hg
  simp only [Functor.map_id, Category.id_comp, Category.comp_id]

/-- The identity representative has identity components on the original cover. -/
def id {U : C} (a : ObjectData J F U) : RawHom J F a a where
  cover := a.cover
  left := le_rfl
  right := le_rfl
  arrow := { hom _ := 𝟙 _, comm := fun {Y} q {I L} f g hf hg ↦ id_laws J F a q f g hf hg }

set_option backward.isDefEq.respectTransparency false in
private theorem comp_laws {U : C} {a b c : ObjectData J F U}
    (φ : RawHom J F a b) (ψ : RawHom J F b c) :
    descentHomComm J F
      (restrictDatum J F a.datum (le_trans inf_le_left φ.left))
      (restrictDatum J F c.datum (le_trans inf_le_right ψ.right))
      (fun (I : (φ.cover ⊓ ψ.cover).Arrow) ↦
        φ.arrow.hom ⟨I.Y, I.f, I.hf.1⟩ ≫ ψ.arrow.hom ⟨I.Y, I.f, I.hf.2⟩) := by
  intro Y q I L f g hf hg
  have hψ := ψ.arrow.comm q (i₁ := ⟨I.Y, I.f, I.hf.2⟩) (i₂ := ⟨L.Y, L.f, L.hf.2⟩) f g hf hg
  have hφ := φ.arrow.comm q (i₁ := ⟨I.Y, I.f, I.hf.1⟩) (i₂ := ⟨L.Y, L.f, L.hf.1⟩) f g hf hg
  dsimp only [restrictDatum, restrictDatumHom] at hφ hψ ⊢
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, hψ, ← Category.assoc, hφ,
    Category.assoc]

/-- Composition is literal componentwise composition on the intersection of
the two representative covers. -/
def comp {U : C} {a b c : ObjectData J F U} (φ : RawHom J F a b) (ψ : RawHom J F b c) :
    RawHom J F a c where
  cover := φ.cover ⊓ ψ.cover
  left := le_trans inf_le_left φ.left
  right := le_trans inf_le_right ψ.right
  arrow :=
    { hom I := φ.arrow.hom ⟨I.Y, I.f, I.hf.1⟩ ≫ ψ.arrow.hom ⟨I.Y, I.f, I.hf.2⟩
      comm := fun {Y} q {I L} f g hf hg ↦ comp_laws J F φ ψ q f g hf hg }

/-- Componentwise composition respects common-refinement equality. -/
theorem equivalent_comp {U : C} {a b c : ObjectData J F U}
    {φ φ' : RawHom J F a b} {ψ ψ' : RawHom J F b c}
    (hφ : Equivalent J F φ φ') (hψ : Equivalent J F ψ ψ') :
    Equivalent J F (comp J F φ ψ) (comp J F φ' ψ') := by
  obtain ⟨R, hφ, hφ', h⟩ := hφ
  obtain ⟨S, hψ, hψ', h'⟩ := hψ
  refine ⟨R ⊓ S, le_inf (le_trans inf_le_left hφ) (le_trans inf_le_right hψ),
    le_inf (le_trans inf_le_left hφ') (le_trans inf_le_right hψ'), ?_⟩
  apply Pseudofunctor.DescentData.hom_ext
  intro I
  exact congrArg₂ (fun f g ↦ f ≫ g)
    (congrArg (fun f ↦ f.hom ⟨I.Y, I.f, I.hf.1⟩) h)
    (congrArg (fun f ↦ f.hom ⟨I.Y, I.f, I.hf.2⟩) h')

/-- The equivalence relation of descent morphisms on common refinements. -/
def setoid {U : C} (a b : ObjectData J F U) : Setoid (RawHom J F a b) where
  r := Equivalent J F
  iseqv := equivalent_equivalence J F a b

end RawHom

namespace ObjectData

/-- Morphisms are classes of descent morphisms on common covering refinements. -/
def Hom {U : C} (a b : ObjectData J F U) := _root_.Quotient (RawHom.setoid J F a b)

/-- The identity class has identity components on the object's cover. -/
def id {U : C} (a : ObjectData J F U) : Hom J F a a := _root_.Quotient.mk'' (RawHom.id J F a)

/-- Composition is induced by componentwise composition on intersected covers. -/
def comp {U : C} {a b c : ObjectData J F U} (f : Hom J F a b) (g : Hom J F b c) :
    Hom J F a c :=
  _root_.Quotient.map₂ (RawHom.comp J F) (fun _ _ h _ _ k ↦ RawHom.equivalent_comp J F h k) f g

private theorem category_laws (U : C) :
    (∀ (a b : ObjectData J F U) (f : Hom J F a b), comp J F (id J F a) f = f) ∧
    (∀ (a b : ObjectData J F U) (f : Hom J F a b), comp J F f (id J F b) = f) ∧
    (∀ (a b c d : ObjectData J F U) (f : Hom J F a b) (g : Hom J F b c) (h : Hom J F c d),
      comp J F (comp J F f g) h = comp J F f (comp J F g h)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b f
    refine Quotient.inductionOn f ?_
    intro φ
    apply _root_.Quotient.sound
    refine ⟨φ.cover, le_inf φ.left le_rfl, le_rfl, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    exact Category.id_comp _
  · intro a b f
    refine Quotient.inductionOn f ?_
    intro φ
    apply _root_.Quotient.sound
    refine ⟨φ.cover, le_inf le_rfl φ.right, le_rfl, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    exact Category.comp_id _
  · intro a b c d f g h
    refine Quotient.inductionOn₃ f g h ?_
    intro φ ψ τ
    apply _root_.Quotient.sound
    refine ⟨(φ.cover ⊓ ψ.cover) ⊓ τ.cover, le_rfl,
      le_inf (le_trans inf_le_left inf_le_left)
        (le_inf (le_trans inf_le_left inf_le_right) inf_le_right), ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    exact Category.assoc _ _ _

/-- The category of cover descent data and common-refinement morphism classes. -/
@[reducible]
def category (U : C) : Category.{max u v vF} (ObjectData J F U) where
  Hom := Hom J F
  id := id J F
  comp := comp J F
  id_comp := fun f ↦ (category_laws J F U).1 _ _ f
  comp_id := fun f ↦ (category_laws J F U).2.1 _ _ f
  assoc := fun f g h ↦ (category_laws J F U).2.2 _ _ _ _ f g h

end ObjectData

/-- The bundled category of descent objects over a base object. -/
def objectCat (U : C) : Cat.{max u v vF, max u v uF vF} :=
  ⟨ObjectData J F U, ObjectData.category J F U⟩

/-- The carrier of the bundled descent-object category. -/
abbrev Object (U : C) := (objectCat J F U : Type (max u v uF vF))

/-- The category supplied by the canonical descent-object bundle. -/
@[reducible]
def objectCategory (U : C) : Category.{max u v vF} (Object J F U) := Cat.str (objectCat J F U)

private def pullbackDatumObj {U V : C} (k : V ⟶ U) (a : Object J F U)
    (I : (a.cover.pullback k).Arrow) : F.obj (.mk (op I.Y)) := a.datum.obj I.base

private def pullbackDatumHom {U V : C} (k : V ⟶ U) (a : Object J F U)
    {T : C} (q : T ⟶ V) {I L : (a.cover.pullback k).Arrow}
    (f : T ⟶ I.Y) (g : T ⟶ L.Y) (hf : f ≫ I.f = q) (hg : g ≫ L.f = q) :
    (F.map f.op.toLoc).toFunctor.obj (pullbackDatumObj J F k a I) ⟶
      (F.map g.op.toLoc).toFunctor.obj (pullbackDatumObj J F k a L) :=
  a.datum.hom (q ≫ k) (i₁ := I.base) (i₂ := L.base) f g
    ((Category.assoc f I.f k).symm.trans (congrArg (fun t ↦ t ≫ k) hf))
    ((Category.assoc g L.f k).symm.trans (congrArg (fun t ↦ t ≫ k) hg))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pullbackObject_laws {U V : C} (k : V ⟶ U) (a : Object J F U) :
    descentLaws J F (a.cover.pullback k) (pullbackDatumObj J F k a)
      (@pullbackDatumHom _ _ J F U V k a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Y' Y l q q' hq I L f g hf hg lf lg hlf hlg
    exact a.datum.pullHom_hom l (q ≫ k) (q' ≫ k)
      (by rw [← Category.assoc, hq]) (i₁ := I.base) (i₂ := L.base) f g
      (by simpa only [Cover.Arrow.base_f, ← Category.assoc] using congrArg (fun t ↦ t ≫ k) hf)
      (by simpa only [Cover.Arrow.base_f, ← Category.assoc] using congrArg (fun t ↦ t ≫ k) hg)
      lf lg hlf hlg
  · intro Y q I f hf
    exact a.datum.hom_self (q ≫ k) (i := I.base) f
      (by simpa only [Cover.Arrow.base_f, ← Category.assoc] using congrArg (fun t ↦ t ≫ k) hf)
  · intro Y q I L M f g l hf hg hl
    exact a.datum.hom_comp (q ≫ k) (i₁ := I.base) (i₂ := L.base) (i₃ := M.base) f g l _ _ _

/-- Reindex a covering-sieve datum by composing its covering arrows with the base map. -/
def pullbackObject {U V : C} (k : V ⟶ U) (a : Object J F U) : Object J F V where
  cover := a.cover.pullback k
  datum :=
    { obj := pullbackDatumObj J F k a
      hom := fun {T} q {I L} f g hf hg ↦ pullbackDatumHom J F k a q f g hf hg
      pullHom_hom := fun {Y' Y} g q q' hq {I L} f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ ↦
        (pullbackObject_laws J F k a).1 g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
      hom_self := fun {Y} q {I} g hg ↦ (pullbackObject_laws J F k a).2.1 q g hg
      hom_comp := fun {Y} q {I L M} f g h hf hg hh ↦
        (pullbackObject_laws J F k a).2.2 q f g h hf hg hh }

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackRawHom_laws {U V : C} (k : V ⟶ U) {a b : Object J F U}
    (φ : RawHom J F a b) :
    descentHomComm J F
      (restrictDatum J F (pullbackObject J F k a).datum (fun _ _ h ↦ φ.left _ h))
      (restrictDatum J F (pullbackObject J F k b).datum (fun _ _ h ↦ φ.right _ h))
      (fun (I : (φ.cover.pullback k).Arrow) ↦ φ.arrow.hom I.base) := by
  intro Y q I L f g hf hg
  exact φ.arrow.comm (q ≫ k) (i₁ := I.base) (i₂ := L.base) f g
    (by simpa only [Cover.Arrow.base_f, ← Category.assoc] using congrArg (fun t ↦ t ≫ k) hf)
    (by simpa only [Cover.Arrow.base_f, ← Category.assoc] using congrArg (fun t ↦ t ≫ k) hg)

/-- Pull back a represented descent morphism on the pulled-back common cover. -/
def pullbackRawHom {U V : C} (k : V ⟶ U) {a b : Object J F U} (φ : RawHom J F a b) :
    RawHom J F (pullbackObject J F k a) (pullbackObject J F k b) where
  cover := φ.cover.pullback k
  left := fun _ _ h ↦ φ.left _ h
  right := fun _ _ h ↦ φ.right _ h
  arrow :=
    { hom I := φ.arrow.hom I.base
      comm := fun {Y} q {I L} f g hf hg ↦ pullbackRawHom_laws J F k φ q f g hf hg }

/-- Pullback preserves equality after common refinement. -/
theorem pullbackRawHom_respects {U V : C} (k : V ⟶ U) {a b : Object J F U}
    {φ ψ : RawHom J F a b} (h : RawHom.Equivalent J F φ ψ) :
    RawHom.Equivalent J F (pullbackRawHom J F k φ) (pullbackRawHom J F k ψ) := by
  obtain ⟨R, hφ, hψ, h⟩ := h
  refine ⟨R.pullback k, (fun _ _ hf ↦ hφ _ hf), (fun _ _ hf ↦ hψ _ hf), ?_⟩
  apply Pseudofunctor.DescentData.hom_ext
  intro I
  exact congrArg (fun f ↦ f.hom I.base) h

@[expose]
private def pullbackMap {U V : C} (k : V ⟶ U) {a b : Object J F U} (φ : a ⟶ b) :
    pullbackObject J F k a ⟶ pullbackObject J F k b :=
  _root_.Quotient.map (pullbackRawHom J F k) (fun _ _ h ↦ pullbackRawHom_respects J F k h) φ

private theorem pullbackFunctor_laws {U V : C} (k : V ⟶ U) :
    (∀ a : Object J F U, pullbackMap J F k (𝟙 a) = 𝟙 (pullbackObject J F k a)) ∧
    (∀ (a b c : Object J F U) (φ : a ⟶ b) (ψ : b ⟶ c),
      pullbackMap J F k (φ ≫ ψ) = pullbackMap J F k φ ≫ pullbackMap J F k ψ) := by
  constructor
  · intro a
    apply _root_.Quotient.sound
    refine ⟨a.cover.pullback k, le_rfl, le_rfl, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    rfl
  · intro a b c φ ψ
    refine Quotient.inductionOn₂ φ ψ ?_
    intro φ ψ
    apply _root_.Quotient.sound
    refine ⟨(φ.cover ⊓ ψ.cover).pullback k, le_rfl, le_rfl, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    rfl

/-- Pullback acts functorially on descent objects and refinement classes. -/
def pullbackFunctor {U V : C} (k : V ⟶ U) : Object J F U ⥤ Object J F V where
  obj := pullbackObject J F k
  map := pullbackMap J F k
  map_id := (pullbackFunctor_laws J F k).1
  map_comp := fun φ ψ ↦ (pullbackFunctor_laws J F k).2 _ _ _ φ ψ

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pullbackObject_id {U : C} (a : Object J F U) :
    pullbackObject J F (𝟙 U) a = a := by
  rcases a with ⟨R, D⟩
  rcases D with ⟨obj, hom, hp, hs, hc⟩
  delta pullbackObject pullbackDatumObj pullbackDatumHom Cover.pullback Sieve.pullback
    Cover.Arrow.base
  dsimp only
  repeat' first
    | rfl
    | fail_if_no_progress simp_all only [Category.comp_id, heq_eq_eq]
    | fail_if_no_progress congr! (config := .unfoldSameFun) 1

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem pullbackObject_comp {U V W : C} (k : V ⟶ U) (l : W ⟶ V)
    (a : Object J F U) :
    pullbackObject J F (l ≫ k) a = pullbackObject J F l (pullbackObject J F k a) := by
  rcases a with ⟨R, D⟩
  rcases D with ⟨obj, hom, hp, hs, hc⟩
  delta pullbackObject pullbackDatumObj pullbackDatumHom Cover.pullback Sieve.pullback
    Cover.Arrow.base
  dsimp only
  repeat' first
    | rfl
    | fail_if_no_progress simp_all only [Category.assoc, heq_eq_eq]
    | fail_if_no_progress congr! (config := .unfoldSameFun) 1

private theorem rawHom_hext {U : C} {a b a' b' : Object J F U}
    (ha : a = a') (hb : b = b') {φ : RawHom J F a b} {ψ : RawHom J F a' b'}
    (hc : φ.cover = ψ.cover) (hh : HEq φ.arrow.hom ψ.arrow.hom) : HEq φ ψ := by
  cases ha
  cases hb
  rcases φ with ⟨R, hL, hR, ⟨hom, comm⟩⟩
  rcases ψ with ⟨S, hL', hR', ⟨hom', comm'⟩⟩
  dsimp only at hc hh ⊢
  cases hc
  cases eq_of_heq hh
  rfl

set_option maxHeartbeats 1000000 in
private theorem pullbackRawHom_id {U : C} {a b : Object J F U} (φ : RawHom J F a b) :
    HEq (pullbackRawHom J F (𝟙 U) φ) φ := by
  have hc : φ.cover.pullback (𝟙 U) = φ.cover :=
    Cover.ext _ _ (fun _ f ↦ Iff.of_eq (congrArg (fun g ↦ φ.cover g) (Category.comp_id f)))
  apply rawHom_hext J F (pullbackObject_id J F a) (pullbackObject_id J F b) hc
  change HEq (fun I : (φ.cover.pullback (𝟙 U)).Arrow ↦ φ.arrow.hom I.base)
    (fun I : φ.cover.Arrow ↦ φ.arrow.hom I)
  delta Cover.pullback Sieve.pullback Cover.Arrow.base
  dsimp only
  repeat' first
    | rfl
    | fail_if_no_progress simp_all only [Category.comp_id]
    | fail_if_no_progress congr! (config := .unfoldSameFun) 1

set_option maxHeartbeats 1000000 in
private theorem pullbackRawHom_comp {U V W : C} (k : V ⟶ U) (l : W ⟶ V)
    {a b : Object J F U} (φ : RawHom J F a b) :
    HEq (pullbackRawHom J F (l ≫ k) φ)
      (pullbackRawHom J F l (pullbackRawHom J F k φ)) := by
  have hc : φ.cover.pullback (l ≫ k) = (φ.cover.pullback k).pullback l :=
    Cover.ext _ _ (fun _ f ↦
      Iff.of_eq (congrArg (fun g ↦ φ.cover g) (Category.assoc f l k).symm))
  apply rawHom_hext J F (pullbackObject_comp J F k l a) (pullbackObject_comp J F k l b) hc
  change HEq (fun I : (φ.cover.pullback (l ≫ k)).Arrow ↦ φ.arrow.hom I.base)
    (fun I : ((φ.cover.pullback k).pullback l).Arrow ↦ φ.arrow.hom I.base.base)
  delta Cover.pullback Sieve.pullback Cover.Arrow.base
  dsimp only
  repeat' first
    | rfl
    | fail_if_no_progress simp_all only [Category.assoc, heq_eq_eq]
    | fail_if_no_progress congr! (config := .unfoldSameFun) 1

private theorem hom_mk_heq {U : C} {a b a' b' : Object J F U}
    (ha : a = a') (hb : b = b') {φ : RawHom J F a b} {ψ : RawHom J F a' b'}
    (hφ : HEq φ ψ) :
    HEq (_root_.Quotient.mk'' φ : ObjectData.Hom J F a b)
      (_root_.Quotient.mk'' ψ : ObjectData.Hom J F a' b') := by
  cases ha
  cases hb
  cases eq_of_heq hφ
  rfl

private theorem presheaf_laws :
    (∀ U : Cᵒᵖ,
      (pullbackFunctor J F (𝟙 U).unop).toCatHom = 𝟙 (Cat.of (Object J F (unop U)))) ∧
    (∀ (U V W : Cᵒᵖ) (f : U ⟶ V) (g : V ⟶ W),
      (pullbackFunctor J F (f ≫ g).unop).toCatHom =
        (pullbackFunctor J F f.unop).toCatHom ≫ (pullbackFunctor J F g.unop).toCatHom) := by
  constructor
  · intro U
    apply Cat.Hom.ext
    apply CategoryTheory.Functor.hext
    · exact fun a ↦ pullbackObject_id J F a
    · intro a b φ
      refine Quotient.inductionOn φ ?_
      intro φ
      change HEq (_root_.Quotient.mk'' (pullbackRawHom J F (𝟙 (unop U)) φ))
        (_root_.Quotient.mk'' φ)
      exact hom_mk_heq J F (pullbackObject_id J F a) (pullbackObject_id J F b)
        (pullbackRawHom_id J F φ)
  · intro U V W f g
    apply Cat.Hom.ext
    apply CategoryTheory.Functor.hext
    · exact fun a ↦ pullbackObject_comp J F f.unop g.unop a
    · intro a b φ
      refine Quotient.inductionOn φ ?_
      intro φ
      change HEq (_root_.Quotient.mk'' (pullbackRawHom J F (g.unop ≫ f.unop) φ))
        (_root_.Quotient.mk'' (pullbackRawHom J F g.unop (pullbackRawHom J F f.unop φ)))
      exact hom_mk_heq J F (pullbackObject_comp J F f.unop g.unop a)
        (pullbackObject_comp J F f.unop g.unop b) (pullbackRawHom_comp J F f.unop g.unop φ)

/-- The strict presheaf of cover descent objects and common-refinement morphisms. -/
def presheaf : Cᵒᵖ ⥤ Cat.{max u v vF, max u v uF vF} where
  obj U := Cat.of (Object J F (unop U))
  map k := (pullbackFunctor J F k.unop).toCatHom
  map_id := (presheaf_laws J F).1
  map_comp := fun f g ↦ (presheaf_laws J F).2 _ _ _ f g

/-- The singleton/maximal-cover comparison on every original fibre category. -/
def ofObject {U : C} (x : F.obj (.mk (op U))) : Object J F U where
  cover := ⊤
  datum := Pseudofunctor.DescentData.ofObj x

set_option backward.isDefEq.respectTransparency false in
private theorem unitFunctor_map_comm {U : C} {x y : F.obj (.mk (op U))} (φ : x ⟶ y) :
    descentHomComm J F
      (restrictDatum J F (ofObject J F x).datum le_rfl)
      (restrictDatum J F (ofObject J F y).datum le_rfl)
      (fun (I : (⊤ : J.Cover U).Arrow) ↦ (F.map I.f.op.toLoc).toFunctor.map φ) := by
  intro Y q I L f g hf hg
  exact ((F.toDescentData (fun I : (⊤ : J.Cover U).Arrow ↦ I.f)).map φ).comm q f g hf hg

@[expose]
private def unitRawHom {U : C} {x y : F.obj (.mk (op U))} (φ : x ⟶ y) :
    RawHom J F (ofObject J F x) (ofObject J F y) where
  cover := ⊤
  left := le_rfl
  right := le_rfl
  arrow :=
    { hom I := (F.map I.f.op.toLoc).toFunctor.map φ
      comm := fun {Y} q {I L} f g hf hg ↦ unitFunctor_map_comm J F φ q f g hf hg }

@[expose]
private def unitMap {U : C} {x y : F.obj (.mk (op U))} (φ : x ⟶ y) :
    ofObject J F x ⟶ ofObject J F y := _root_.Quotient.mk'' (unitRawHom J F φ)

private theorem unitFunctor_laws (U : C) :
    (∀ x : F.obj (.mk (op U)), unitMap J F (𝟙 x) = 𝟙 (ofObject J F x)) ∧
    (∀ (x y z : F.obj (.mk (op U))) (φ : x ⟶ y) (ψ : y ⟶ z),
      unitMap J F (φ ≫ ψ) = unitMap J F φ ≫ unitMap J F ψ) := by
  constructor
  · intro x
    apply _root_.Quotient.sound
    refine ⟨⊤, le_rfl, le_rfl, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    exact (F.map I.f.op.toLoc).toFunctor.map_id x
  · intro x y z φ ψ
    apply _root_.Quotient.sound
    refine ⟨⊤, le_rfl, le_inf le_rfl le_rfl, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    intro I
    exact (F.map I.f.op.toLoc).toFunctor.map_comp φ ψ

/-- The maximal-cover comparison from each original fibre into its descent completion. -/
def unitFunctor (U : C) : F.obj (.mk (op U)) ⥤ Object J F U where
  obj := ofObject J F
  map := unitMap J F
  map_id := (unitFunctor_laws J F U).1
  map_comp := fun φ ψ ↦ (unitFunctor_laws J F U).2 _ _ _ φ ψ

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion
