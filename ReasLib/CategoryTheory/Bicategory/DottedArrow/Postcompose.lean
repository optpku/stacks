module

public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Postcompose

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace DottedArrow

section Postcompose

variable {T X' Y' X Y : B} {y : T ⟶ Y'} {p : X' ⟶ Y'}
variable {S : Bicategory.PseudoPullbackCone y p}
variable {q : X' ⟶ X} {g : Y' ⟶ Y} {f : X ⟶ Y}

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/-- The upper-left comparison of a postcomposed dotted arrow. -/
private def postcomposeLeftIso (A : DottedArrow S) :
    S.fst ≫ (A.arrow ≫ q) ≅ S.snd ≫ q :=
  (α_ S.fst A.arrow q).symm ≪≫ whiskerRightIso A.left q

/-- The lower-right comparison of a postcomposed dotted arrow. -/
private def postcomposeRightIso (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    y ≫ g ≅ (A.arrow ≫ q) ≫ f :=
  whiskerRightIso A.right g ≪≫ α_ A.arrow p g ≪≫
    whiskerLeftIso A.arrow φ ≪≫ (α_ A.arrow q f).symm

/-- The two postcomposed triangular comparisons recover the outer-square comparison. -/
private theorem postcomposeComm (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    whiskerLeftIso S.fst (postcomposeRightIso φ A) ≪≫
        (α_ S.fst (A.arrow ≫ q) f).symm ≪≫
          whiskerRightIso (postcomposeLeftIso A) f =
      (S.postcompose φ).iso := by
  change _ = pasteSquareIso S.iso φ
  rw [← A.comm]
  apply Iso.ext
  simp only [postcomposeLeftIso, postcomposeRightIso, pasteSquareIso,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  simp only [whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc, pentagon_inv_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left, associator_inv_naturality_right_assoc]
  simp
/- Proof strategy: expand `postcomposeLeftIso`, `postcomposeRightIso`, and
`Bicategory.PseudoPullbackCone.postcompose`; rewrite the central part with `A.comm`, then use
associator naturality, `Bicategory.whisker_exchange_assoc`, and bicategorical coherence to match
the two explicit outer-rectangle composites. -/

/-- Postcomposing a dotted arrow with the right square gives a dotted arrow for the outer
rectangle. -/
private def postcompose (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    DottedArrow (S.postcompose φ) where
  arrow := A.arrow ≫ q
  left := postcomposeLeftIso A
  right := postcomposeRightIso φ A
  comm := postcomposeComm φ A

/-- Compatibility of the whiskered ambient `2`-morphism with the left postcomposed triangle.

Proof strategy: expand `postcomposeLeftIso`, use `η.left_comm`, and normalize with
associator naturality. -/
private theorem postcomposeMap_left_comm
    (φ : p ≫ g ≅ q ≫ f) {A A' : DottedArrow S} (η : A ⟶ A') :
    S.fst ◁ (η.hom ▷ q) ≫ (postcompose φ A').left.hom =
      (postcompose φ A).left.hom := by
  change S.fst ◁ (η.hom ▷ q) ≫
    ((α_ S.fst A'.arrow q).inv ≫ A'.left.hom ▷ q) =
      (α_ S.fst A.arrow q).inv ≫ A.left.hom ▷ q
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, η.left_comm]

/-- Compatibility of the whiskered ambient `2`-morphism with the right postcomposed triangle.

Proof strategy: expand `postcomposeRightIso`, use `η.right_comm`, and normalize with
associator naturality and `Bicategory.whisker_exchange_assoc`. -/
private theorem postcomposeMap_right_comm
    (φ : p ≫ g ≅ q ≫ f) {A A' : DottedArrow S} (η : A ⟶ A') :
    (postcompose φ A).right.hom ≫ (η.hom ▷ q) ▷ f =
      (postcompose φ A').right.hom := by
  change (A.right.hom ▷ g ≫ (α_ A.arrow p g).hom ≫
    A.arrow ◁ φ.hom ≫ (α_ A.arrow q f).inv) ≫ (η.hom ▷ q) ▷ f =
      A'.right.hom ▷ g ≫ (α_ A'.arrow p g).hom ≫
        A'.arrow ◁ φ.hom ≫ (α_ A'.arrow q f).inv
  simp only [Category.assoc]
  rw [← associator_inv_naturality_left,
    whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, η.right_comm]

/-- The morphism of postcomposed dotted arrows induced by a source morphism. -/
private def postcomposeMap
    (φ : p ≫ g ≅ q ≫ f) {A A' : DottedArrow S} (η : A ⟶ A') :
    postcompose φ A ⟶ postcompose φ A' where
  hom := η.hom ▷ q
  left_comm := postcomposeMap_left_comm φ η
  right_comm := postcomposeMap_right_comm φ η

/-- Postcomposition preserves identity dotted-arrow morphisms.

Proof strategy: apply `DottedArrow.Hom.ext`; the ambient component is
`Bicategory.id_whiskerRight`. -/
private theorem postcomposeMap_id (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    postcomposeMap φ (𝟙 A) = 𝟙 (postcompose φ A) := by
  apply Hom.ext
  exact Bicategory.id_whiskerRight A.arrow q

/-- Postcomposition preserves composition of dotted-arrow morphisms.

Proof strategy: apply `DottedArrow.Hom.ext`; the ambient component is
`Bicategory.comp_whiskerRight`. -/
private theorem postcomposeMap_comp (φ : p ≫ g ≅ q ≫ f)
    {A₀ A₁ A₂ : DottedArrow S} (η : A₀ ⟶ A₁) (θ : A₁ ⟶ A₂) :
    postcomposeMap φ (η ≫ θ) = postcomposeMap φ η ≫ postcomposeMap φ θ := by
  apply Hom.ext
  exact Bicategory.comp_whiskerRight η.hom θ.hom q

end Implementation

/-- The canonical functor on dotted-arrow categories induced by postcomposing with a right
square. -/
def postcomposeFunctor
    (S : Bicategory.PseudoPullbackCone y p) (φ : p ≫ g ≅ q ≫ f) :
    DottedArrow S ⥤ DottedArrow (S.postcompose φ) where
  obj := Implementation.postcompose φ
  map := Implementation.postcomposeMap φ
  map_id := Implementation.postcomposeMap_id φ
  map_comp := Implementation.postcomposeMap_comp φ

end

/-- The object part of postcomposition composes the dotted arrow with the right leg.

Proof strategy: unfold `postcomposeFunctor` and its private object implementation. -/
@[simp]
theorem postcomposeFunctor.obj.arrow
    (S : Bicategory.PseudoPullbackCone y p) (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    ((postcomposeFunctor S φ).obj A).arrow = A.arrow ≫ q := rfl

/-- The left triangle of a postcomposed dotted arrow is the original left triangle whiskered
by the right-square leg. -/
@[simp]
theorem postcomposeFunctor.obj.left
    (S : Bicategory.PseudoPullbackCone y p) (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    ((postcomposeFunctor S φ).obj A).left =
      (α_ S.fst A.arrow q).symm ≪≫ whiskerRightIso A.left q := rfl

/-- The right triangle of a postcomposed dotted arrow is obtained by pasting its original right
triangle with the specified right square. -/
@[simp]
theorem postcomposeFunctor.obj.right
    (S : Bicategory.PseudoPullbackCone y p) (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    ((postcomposeFunctor S φ).obj A).right =
      whiskerRightIso A.right g ≪≫ α_ A.arrow p g ≪≫
        whiskerLeftIso A.arrow φ ≪≫ (α_ A.arrow q f).symm := rfl

/-- The morphism part of postcomposition right-whiskers the underlying `2`-morphism.

Proof strategy: unfold `postcomposeFunctor` and its private morphism implementation. -/
@[simp]
theorem postcomposeFunctor.map.hom
    (S : Bicategory.PseudoPullbackCone y p) (φ : p ≫ g ≅ q ≫ f)
    {A A' : DottedArrow S} (η : A ⟶ A') :
    ((postcomposeFunctor S φ).map η).hom = η.hom ▷ q := rfl

/-- The mapped ambient cell satisfies the left triangular compatibility after
postcomposition. -/
@[simp]
theorem postcomposeFunctor.map.leftComm
    (S : Bicategory.PseudoPullbackCone y p) (φ : p ≫ g ≅ q ≫ f)
    {A A' : DottedArrow S} (η : A ⟶ A') :
    S.fst ◁ ((postcomposeFunctor S φ).map η).hom ≫
        ((postcomposeFunctor S φ).obj A').left.hom =
      ((postcomposeFunctor S φ).obj A).left.hom :=
  ((postcomposeFunctor S φ).map η).left_comm

/-- The mapped ambient cell satisfies the right triangular compatibility after
postcomposition. -/
@[simp]
theorem postcomposeFunctor.map.rightComm
    (S : Bicategory.PseudoPullbackCone y p) (φ : p ≫ g ≅ q ≫ f)
    {A A' : DottedArrow S} (η : A ⟶ A') :
    ((postcomposeFunctor S φ).obj A).right.hom ≫
        ((postcomposeFunctor S φ).map η).hom ▷ f =
      ((postcomposeFunctor S φ).obj A').right.hom :=
  ((postcomposeFunctor S φ).map η).right_comm

/- The concrete postcomposition functor is preferable to a bare existential equivalence:
`Functor.IsEquivalence` is mathlib's canonical property and yields a bundled equivalence through
`Functor.asEquivalence`. No stronger ambient pullback assumption is introduced: local
groupoidality is exactly the source's `(2,1)` hypothesis, and finality is imposed only on the
specified right square. -/

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

open scoped Pseudofunctor.StrongTrans

namespace Implementation

/-- Assemble a modification between constant-apex cones from its three components. -/
private def coneHomMk {U : B}
    {s t : Pseudofunctor.const (LocallyDiscrete Limits.WalkingCospan) U ⟶ cospan f g}
    (l : s.app ⟨Limits.WalkingCospan.left⟩ ⟶ t.app ⟨Limits.WalkingCospan.left⟩)
    (r : s.app ⟨Limits.WalkingCospan.right⟩ ⟶ t.app ⟨Limits.WalkingCospan.right⟩)
    (b : s.app ⟨Limits.WalkingCospan.one⟩ ⟶ t.app ⟨Limits.WalkingCospan.one⟩)
    (hl : (𝟙 U) ◁ b ≫ (t.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).hom =
      (s.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).hom ≫ l ▷ f)
    (hr : (𝟙 U) ◁ b ≫ (t.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)).hom =
      (s.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)).hom ≫ r ▷ g) : s ⟶ t := by
  let app : ∀ a : LocallyDiscrete Limits.WalkingCospan, s.app a ⟶ t.app a
    | ⟨none⟩ => b
    | ⟨some .left⟩ => l
    | ⟨some .right⟩ => r
  refine ⟨{ app := app, naturality := ?_ }⟩
  rintro ⟨a⟩ ⟨b⟩ ⟨h⟩
  cases h with
  | id a =>
    have hs := s.naturality_id ⟨a⟩
    have ht := t.naturality_id ⟨a⟩
    change (s.naturality (𝟙 ⟨a⟩)).hom ≫ s.app ⟨a⟩ ◁ (𝟙 _) =
      (𝟙 _) ▷ s.app ⟨a⟩ ≫ (λ_ _).hom ≫ (ρ_ _).inv at hs
    change (t.naturality (𝟙 ⟨a⟩)).hom ≫ t.app ⟨a⟩ ◁ (𝟙 _) =
      (𝟙 _) ▷ t.app ⟨a⟩ ≫ (λ_ _).hom ≫ (ρ_ _).inv at ht
    simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp] at hs ht
    change (𝟙 U) ◁ app ⟨a⟩ ≫ (t.naturality (𝟙 ⟨a⟩)).hom =
      (s.naturality (𝟙 ⟨a⟩)).hom ≫ app ⟨a⟩ ▷ (𝟙 _)
    rw [hs, ht]
    bicategory
  | term i => cases i <;> assumption

variable (R : PseudoPullbackCone f g)
/-- The two projections of a bilimit square jointly detect equality of cells. -/
private theorem pairFaithful {U : B} {a b : U ⟶ R.pt}
    (η θ : a ⟶ b) [R.IsBilimit]
    (hq : η ▷ R.fst = θ ▷ R.fst) (hp : η ▷ R.snd = θ ▷ R.snd) : η = θ := by
  apply (R.toPseudoCone.comparison U).map_injective
  apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨i⟩
  cases i with
  | none =>
    change η ▷ (R.fst ≫ f) = θ ▷ (R.fst ≫ f)
    rw [whiskerRight_comp, whiskerRight_comp, hq]
  | some i => cases i <;> assumption

/-- The comparison of the square obtained by precomposing the chosen right square. -/
private def squareIso {U : B} (a : U ⟶ R.pt) :
    (a ≫ R.fst) ≫ f ≅ (a ≫ R.snd) ≫ g :=
  α_ a R.fst f ≪≫ whiskerLeftIso a R.iso ≪≫ (α_ a R.snd g).symm

/-- The left generator of the represented cone is the canonical reassociation. -/
private theorem comparison_inl {U : B} (a : U ⟶ R.pt) :
    (((R.toPseudoCone.comparison U).obj a).naturality
      (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).hom =
    (λ_ (a ≫ (R.fst ≫ f))).hom ≫ (α_ a R.fst f).inv := by
  change (α_ (𝟙 U) a (R.fst ≫ f)).inv ≫
    ((λ_ a).hom ≫ (ρ_ a).inv) ▷ (R.fst ≫ f) ≫
    (α_ a (𝟙 R.pt) (R.fst ≫ f)).hom ≫ a ◁ (λ_ (R.fst ≫ f)).hom ≫
    (α_ a R.fst f).inv = _
  bicategory

/-- The right generator also records the specified square comparison. -/
private theorem comparison_inr {U : B} (a : U ⟶ R.pt) :
    (((R.toPseudoCone.comparison U).obj a).naturality
      (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)).hom =
    (λ_ (a ≫ (R.fst ≫ f))).hom ≫ a ◁ R.iso.hom ≫ (α_ a R.snd g).inv := by
  change (α_ (𝟙 U) a (R.fst ≫ f)).inv ≫
    ((λ_ a).hom ≫ (ρ_ a).inv) ▷ (R.fst ≫ f) ≫
    (α_ a (𝟙 R.pt) (R.fst ≫ f)).hom ≫
    a ◁ ((λ_ (R.fst ≫ f)).hom ≫ R.iso.hom) ≫
    (α_ a R.snd g).inv = _
  bicategory

/-- A compatible pair of projection cells lifts by fullness of the bilimit comparison. -/
private theorem pairLift [R.IsBilimit] {U : B} {a b : U ⟶ R.pt}
    (l : a ≫ R.fst ⟶ b ≫ R.fst) (r : a ≫ R.snd ⟶ b ≫ R.snd)
    (h : l ▷ f ≫ (squareIso R b).hom = (squareIso R a).hom ≫ r ▷ g) :
    ∃ η : a ⟶ b, η ▷ R.fst = l ∧ η ▷ R.snd = r := by
  let base := (α_ a R.fst f).inv ≫ l ▷ f ≫ (α_ b R.fst f).hom
  let F := R.toPseudoCone.comparison U
  have hl : (𝟙 U) ◁ base ≫ ((F.obj b).naturality
      (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).hom =
    ((F.obj a).naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)).hom ≫ l ▷ f := by
    rw [comparison_inl, comparison_inl]
    dsimp [base]
    bicategory
  have hr : (𝟙 U) ◁ base ≫ ((F.obj b).naturality
      (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)).hom =
    ((F.obj a).naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)).hom ≫ r ▷ g := by
    rw [comparison_inr, comparison_inr]
    calc
      _ = (λ_ (a ≫ (R.fst ≫ f))).hom ≫ (α_ a R.fst f).inv ≫
          (l ▷ f ≫ (squareIso R b).hom) := by simp only [base, squareIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]; bicategory
      _ = (λ_ (a ≫ (R.fst ≫ f))).hom ≫ (α_ a R.fst f).inv ≫
          ((squareIso R a).hom ≫ r ▷ g) := by rw [h]
      _ = _ := by simp only [squareIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]; bicategory
  let Γ := coneHomMk (s := F.obj a) (t := F.obj b) l r base hl hr
  obtain ⟨η, hη⟩ := F.map_surjective Γ
  refine ⟨η, ?_, ?_⟩
  · exact congrArg (fun m => m.as.app ⟨Limits.WalkingCospan.left⟩) hη
  · exact congrArg (fun m => m.as.app ⟨Limits.WalkingCospan.right⟩) hη

/-- Naturality on the two generators gives the readable square equation. -/
private theorem squareMapComm (C : PseudoPullbackCone f g)
    (a : C.pt ⟶ R.pt)
    (Γ : (R.toPseudoCone.comparison C.pt).obj a ⟶ C.toPseudoCone.π) :
    Γ.as.app ⟨Limits.WalkingCospan.left⟩ ▷ f ≫ C.iso.hom =
      (squareIso R a).hom ≫ Γ.as.app ⟨Limits.WalkingCospan.right⟩ ▷ g := by
  have hl := Γ.as.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inl)
  have hr := Γ.as.naturality (Quiver.Hom.toLoc Limits.WalkingCospan.Hom.inr)
  rw [comparison_inl] at hl
  rw [comparison_inr] at hr
  change (𝟙 C.pt) ◁ Γ.as.app ⟨Limits.WalkingCospan.one⟩ ≫
    (λ_ (C.fst ≫ f)).hom = _ at hl
  change (𝟙 C.pt) ◁ Γ.as.app ⟨Limits.WalkingCospan.one⟩ ≫
    ((λ_ (C.fst ≫ f)).hom ≫ C.iso.hom) = _ at hr
  apply (cancel_epi ((λ_ (a ≫ (R.fst ≫ f))).hom ≫ (α_ a R.fst f).inv)).1
  calc
    _ = ((𝟙 C.pt) ◁ Γ.as.app ⟨Limits.WalkingCospan.one⟩ ≫
        (λ_ (C.fst ≫ f)).hom) ≫ C.iso.hom := by rw [hl]; simp only [Category.assoc, cospan.map.inl]
    _ = _ := by simpa only [Category.assoc] using hr
    _ = _ := by simp only [squareIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]; bicategory

/-- Essential surjectivity of the represented comparison supplies a lift of a square. -/
private theorem squareLift [R.IsBilimit] (C : PseudoPullbackCone f g) :
    ∃ (a : C.pt ⟶ R.pt) (l : a ≫ R.fst ≅ C.fst) (r : a ≫ R.snd ≅ C.snd),
      l.hom ▷ f ≫ C.iso.hom = (squareIso R a).hom ≫ r.hom ▷ g := by
  obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (R.toPseudoCone.comparison C.pt) C.toPseudoCone.π
  let l : a ≫ R.fst ≅ C.fst :=
    { hom := e.hom.as.app ⟨Limits.WalkingCospan.left⟩
      inv := e.inv.as.app ⟨Limits.WalkingCospan.left⟩
      hom_inv_id := congrArg (fun m => m.as.app ⟨Limits.WalkingCospan.left⟩) e.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app ⟨Limits.WalkingCospan.left⟩) e.inv_hom_id }
  let r : a ≫ R.snd ≅ C.snd :=
    { hom := e.hom.as.app ⟨Limits.WalkingCospan.right⟩
      inv := e.inv.as.app ⟨Limits.WalkingCospan.right⟩
      hom_inv_id := congrArg (fun m => m.as.app ⟨Limits.WalkingCospan.right⟩) e.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app ⟨Limits.WalkingCospan.right⟩) e.inv_hom_id }
  exact ⟨a, l, r, squareMapComm R C a e.hom⟩

/-- The postcomposed right triangle is the inverse right-square comparison after whiskering. -/
private theorem rightAsSquare (S : PseudoPullbackCone y p)
    (φ : p ≫ g ≅ q ≫ f) (A : DottedArrow S) :
    ((postcomposeFunctor S φ).obj A).right.hom =
      A.right.hom ▷ g ≫
        (squareIso (⟨X', q, p, φ.symm⟩ : PseudoPullbackCone f g) A.arrow).inv := by
  simp only [postcomposeFunctor.obj.right, squareIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc]
  rfl

/-- Compatibility with right triangles determines the left triangle after projecting by `p`. -/
private theorem left_whisker_eq_of_right {S : PseudoPullbackCone y p}
    {A A' : DottedArrow S} (η : A.arrow ⟶ A'.arrow)
    (hr : A.right.hom ≫ η ▷ p = A'.right.hom) :
    (S.fst ◁ η ≫ A'.left.hom) ▷ p = A.left.hom ▷ p := by
  apply (cancel_epi (S.fst ◁ A.right.hom ≫ (α_ S.fst A.arrow p).inv)).1
  calc
    _ = S.fst ◁ (A.right.hom ≫ η ▷ p) ≫
        (α_ S.fst A'.arrow p).inv ≫ A'.left.hom ▷ p := by bicategory
    _ = S.fst ◁ A'.right.hom ≫
        (α_ S.fst A'.arrow p).inv ≫ A'.left.hom ▷ p := by rw [hr]
    _ = S.iso.hom := by simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] using congrArg Iso.hom A'.comm
    _ = _ := by simpa only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc] using (congrArg Iso.hom A.comm).symm

/-- Lift the ambient cell, then detect left-triangle compatibility on both projections. -/
private theorem postcompose_full (S : PseudoPullbackCone y p)
    (φ : p ≫ g ≅ q ≫ f)
    [PseudoPullbackCone.IsBilimit (⟨X', q, p, φ.symm⟩ : PseudoPullbackCone f g)] :
    (postcomposeFunctor S φ).Full := by
  let R : PseudoPullbackCone f g := ⟨X', q, p, φ.symm⟩
  constructor
  intro A A' η
  let r := A.right.inv ≫ A'.right.hom
  have h : η.hom ▷ f ≫ (squareIso R A'.arrow).hom =
      (squareIso R A.arrow).hom ≫ r ▷ g := by
    apply (cancel_epi ((postcomposeFunctor S φ).obj A).right.hom).1
    calc
      _ = ((postcomposeFunctor S φ).obj A').right.hom ≫
          (squareIso R A'.arrow).hom := by rw [← Category.assoc, η.right_comm]
      _ = A'.right.hom ▷ g := by
        rw [rightAsSquare]
        change (A'.right.hom ▷ g ≫ (squareIso R A'.arrow).inv) ≫ (squareIso R A'.arrow).hom = _
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by
        rw [rightAsSquare]
        change A'.right.hom ▷ g = (A.right.hom ▷ g ≫ (squareIso R A.arrow).inv) ≫
          (squareIso R A.arrow).hom ≫ r ▷ g
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        dsimp only [r]
        rw [← comp_whiskerRight]
        simp
  obtain ⟨θ, hq, hp⟩ := pairLift R η.hom r h
  change θ ▷ q = η.hom at hq
  change θ ▷ p = r at hp
  have hr : A.right.hom ≫ θ ▷ p = A'.right.hom := by rw [hp]; simp [r]
  have hl : S.fst ◁ θ ≫ A'.left.hom = A.left.hom := by
    apply pairFaithful R _ _
    · apply (cancel_epi (α_ S.fst A.arrow q).inv).1
      calc
        _ = S.fst ◁ (θ ▷ q) ≫ (α_ S.fst A'.arrow q).inv ≫
            A'.left.hom ▷ q := by bicategory
        _ = _ := by
          rw [hq]
          exact η.left_comm
    · exact left_whisker_eq_of_right θ hr
  refine ⟨⟨θ, hl, hr⟩, ?_⟩
  apply Hom.ext
  exact hq

/-- A dotted-arrow cell is determined by its postcomposition and its right triangle. -/
private theorem postcompose_faithful (S : PseudoPullbackCone y p)
    (φ : p ≫ g ≅ q ≫ f)
    [PseudoPullbackCone.IsBilimit (⟨X', q, p, φ.symm⟩ : PseudoPullbackCone f g)] :
    (postcomposeFunctor S φ).Faithful := by
  constructor
  intro A A' η θ h
  apply Hom.ext
  apply pairFaithful (⟨X', q, p, φ.symm⟩ : PseudoPullbackCone f g) η.hom θ.hom
  · exact congrArg Hom.hom h
  · apply (cancel_epi A.right.hom).1
    exact η.right_comm.trans θ.right_comm.symm

/-- An ambient isomorphism compatible with both triangles gives a dotted-arrow isomorphism. -/
private def dottedIso {V Z W : B} {z : V ⟶ W} {k : Z ⟶ W}
    {C : PseudoPullbackCone z k} {A A' : DottedArrow C}
    (e : A.arrow ≅ A'.arrow)
    (hl : C.fst ◁ e.hom ≫ A'.left.hom = A.left.hom)
    (hr : A.right.hom ≫ e.hom ▷ k = A'.right.hom) : A ≅ A' where
  hom := ⟨e.hom, hl, hr⟩
  inv :=
    { hom := e.inv
      left_comm := by
        rw [← hl]
        simp [← Category.assoc, ← whiskerLeft_comp]
      right_comm := by
        rw [← hr]
        simp [← comp_whiskerRight] }
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Lift the outer right triangle, then lift its upper comparison to a source dotted arrow. -/
private theorem postcompose_essSurj (S : PseudoPullbackCone y p)
    (φ : p ≫ g ≅ q ≫ f) [IsLocallyGroupoid B]
    [PseudoPullbackCone.IsBilimit (⟨X', q, p, φ.symm⟩ : PseudoPullbackCone f g)] :
    (postcomposeFunctor S φ).EssSurj := by
  let R : PseudoPullbackCone f g := ⟨X', q, p, φ.symm⟩
  constructor
  intro D
  let C : PseudoPullbackCone f g := ⟨T, D.arrow, y, D.right.symm⟩
  obtain ⟨a, l, r, h⟩ := squareLift R C
  change T ⟶ X' at a
  change a ≫ q ≅ D.arrow at l
  change a ≫ p ≅ y at r
  change l.hom ▷ f ≫ D.right.inv = (squareIso R a).hom ≫ r.hom ▷ g at h
  have hright : r.inv ▷ g ≫ (squareIso R a).inv ≫ l.hom ▷ f = D.right.hom := by
    apply (cancel_mono D.right.inv).1
    calc
      _ = r.inv ▷ g ≫ (squareIso R a).inv ≫ (l.hom ▷ f ≫ D.right.inv) := by simp [Category.assoc]
      _ = r.inv ▷ g ≫ (squareIso R a).inv ≫ ((squareIso R a).hom ≫ r.hom ▷ g) := by rw [h]
      _ = _ := by simp [← comp_whiskerRight]
  let Lq : (S.fst ≫ a) ≫ q ≅ S.snd ≫ q :=
    α_ S.fst a q ≪≫ whiskerLeftIso S.fst l ≪≫ D.left
  let Lp : (S.fst ≫ a) ≫ p ≅ S.snd ≫ p :=
    α_ S.fst a p ≪≫ whiskerLeftIso S.fst r ≪≫ S.iso
  let K : S.fst ≫ (y ≫ g) ≅ ((S.fst ≫ a) ≫ q) ≫ f :=
    whiskerLeftIso S.fst (whiskerRightIso r.symm g ≪≫ (squareIso R a).symm) ≪≫
      (α_ S.fst (a ≫ q) f).symm ≪≫ whiskerRightIso (α_ S.fst a q).symm f
  have hK : K.hom ≫ Lq.hom ▷ f = (pasteSquareIso S.iso φ).hom := by
    calc
      _ = S.fst ◁ (r.inv ▷ g ≫ (squareIso R a).inv ≫ l.hom ▷ f) ≫
          (α_ S.fst D.arrow f).inv ≫ D.left.hom ▷ f := by
        simp only [K, Lq, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom, whiskerLeft_comp]
        bicategory
      _ = S.fst ◁ D.right.hom ≫ (α_ S.fst D.arrow f).inv ≫ D.left.hom ▷ f := by rw [hright]
      _ = _ := congrArg Iso.hom D.comm
  have hpair : Lq.hom ▷ f ≫ (squareIso R S.snd).hom =
      (squareIso R (S.fst ≫ a)).hom ≫ Lp.hom ▷ g := by
    apply (cancel_epi K.hom).1
    calc
      _ = (pasteSquareIso S.iso φ).hom ≫ (squareIso R S.snd).hom := by rw [← Category.assoc, hK]
      _ = _ := by
        simp only [K, Lp, squareIso, pasteSquareIso, Iso.trans_hom, Iso.trans_inv,
          Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerRightIso_hom]
        dsimp only [R, PseudoPullbackCone.fst, PseudoPullbackCone.snd, PseudoPullbackCone.iso]
        dsimp
        bicategory_nf
        simp
  obtain ⟨α, hαq, hαp⟩ := pairLift R Lq.hom Lp.hom hpair
  change α ▷ q = Lq.hom at hαq
  change α ▷ p = Lp.hom at hαp
  let A : DottedArrow S :=
    { arrow := a
      left := asIso α
      right := r.symm
      comm := by
        apply Iso.ext
        change S.fst ◁ r.inv ≫ (α_ S.fst a p).inv ≫ α ▷ p = S.iso.hom
        rw [hαp]
        simp only [Lp, Iso.trans_hom, whiskerLeftIso_hom]
        bicategory_nf
        simp }
  refine ⟨A, ⟨dottedIso l ?_ ?_⟩⟩
  · change S.fst ◁ l.hom ≫ D.left.hom = (α_ S.fst a q).inv ≫ α ▷ q
    rw [hαq]
    simp [Lq]
  · change ((postcomposeFunctor S φ).obj A).right.hom ≫ l.hom ▷ f = D.right.hom
    rw [rightAsSquare]
    change (r.inv ▷ g ≫ (squareIso R a).inv) ≫ l.hom ▷ f = D.right.hom
    simpa only [Category.assoc] using hright
end Implementation

end

/-- If the right square `⟨X', q, p, φ.symm⟩` is `2`-cartesian, then
postcomposition with it induces an equivalence of the two dotted-arrow categories. -/
@[stacks 0H1A]
instance postcomposeFunctor.isEquivalence
    (S : Bicategory.PseudoPullbackCone y p) (φ : p ≫ g ≅ q ≫ f)
    [Bicategory.IsLocallyGroupoid B]
    [Bicategory.PseudoPullbackCone.IsBilimit
      (⟨X', q, p, φ.symm⟩ : Bicategory.PseudoPullbackCone f g)] :
    (postcomposeFunctor S φ).IsEquivalence where
  full := Implementation.postcompose_full S φ
  faithful := Implementation.postcompose_faithful S φ
  essSurj := Implementation.postcompose_essSurj S φ

end Postcompose

end DottedArrow

end CategoryTheory
