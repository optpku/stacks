module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaves graded by a constant sheaf

A sheaf of `β`-graded types is modeled source-faithfully as a type-valued sheaf equipped with a
map to the constant sheaf on `β`.  Taking degree fibers converts this total-space presentation to
the canonical `GradedObject β (Sheaf J (Type w))` presentation used by pointwise constructions.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type w)]

/-- The constant type-valued sheaf carrying the grading values. -/
abbrev gradingSheaf (β : Type w) : Sheaf J (Type w) :=
  (constantSheaf J (Type w)).obj β

/-- A `β`-graded sheaf is a type-valued sheaf with a degree map to the constant sheaf on `β`. -/
@[stacks 0FSF "sheaves of graded types"]
abbrev GradedSheaf (β : Type w) := Over (gradingSheaf J β)

namespace GradedSheaf

variable {J} {β : Type w}

/-- The underlying type-valued sheaf of a graded sheaf. -/
abbrev toSheaf (S : GradedSheaf J β) : Sheaf J (Type w) := S.left

/-- The degree morphism of a graded sheaf. -/
abbrev degree (S : GradedSheaf J β) : S.toSheaf ⟶ gradingSheaf J β := S.hom

/-- Sections of a graded sheaf over an object of the site. -/
abbrev sections (S : GradedSheaf J β) (U : Cᵒᵖ) : Type w := S.toSheaf.obj.obj U

/-- The locally constant section of the grading sheaf determined by `b : β`. -/
noncomputable def constantSection (U : Cᵒᵖ) (b : β) :
    (gradingSheaf J β).obj.obj U :=
  (toSheafify J ((Functor.const Cᵒᵖ).obj β)).app U b

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a constant degree section preserves its value. -/
theorem constantSection_naturality {U V : Cᵒᵖ} (f : U ⟶ V) (b : β) :
    (gradingSheaf J β).obj.map f (constantSection U b) = constantSection V b := by
  exact ((toSheafify J ((Functor.const Cᵒᵖ).obj β)).naturality_apply f b).symm

/-- The degree of a local section, viewed as a local section of the grading sheaf. -/
abbrev sectionDegree (S : GradedSheaf J β) (U : Cᵒᵖ) (s : S.sections U) :
    (gradingSheaf J β).obj.obj U :=
  S.degree.hom.app U s

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf of local sections having a specified degree. -/
noncomputable def degreeFiberPresheaf (S : GradedSheaf J β) (b : β) : Cᵒᵖ ⥤ Type w where
  obj U := {s : S.sections U // S.sectionDegree U s = constantSection U b}
  map {U V} f :=
    ↾fun s ↦ ⟨S.toSheaf.obj.map f s.1, by
      change S.degree.hom.app V (S.toSheaf.obj.map f s.1) = constantSection V b
      exact (S.degree.hom.naturality_apply f s.1).trans
        ((congrArg (fun t ↦ (gradingSheaf J β).obj.map f t) s.2).trans
          (constantSection_naturality f b))⟩
  map_id := by
    intro U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change S.toSheaf.obj.map (𝟙 U) s.1 = s.1
    simp
  map_comp := by
    intro U V W f g
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change S.toSheaf.obj.map (f ≫ g) s.1 = S.toSheaf.obj.map g (S.toSheaf.obj.map f s.1)
    simp

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf of sections of a fixed degree satisfies the sheaf condition. -/
theorem degreeFiberPresheaf_isSheaf (S : GradedSheaf J β) (b : β) :
    Presheaf.IsSheaf J (degreeFiberPresheaf S b) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR x hx
  let y : Presieve.FamilyOfElements S.toSheaf.obj R.arrows :=
    fun V f hf ↦ (x f hf).1
  have hy : y.Compatible := by
    intro V₁ V₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ h
    exact congrArg Subtype.val (hx g₁ g₂ hf₁ hf₂ h)
  obtain ⟨s, hs, huniq⟩ := (S.toSheaf.property.isSheafFor R hR) y hy
  have hdeg : S.sectionDegree (Opposite.op U) s = constantSection (Opposite.op U) b := by
    apply ((gradingSheaf J β).property.isSheafFor R hR).isSeparatedFor.ext
    intro V f hf
    change (gradingSheaf J β).obj.map f.op (S.degree.hom.app (Opposite.op U) s) =
      (gradingSheaf J β).obj.map f.op (constantSection (Opposite.op U) b)
    rw [← S.degree.hom.naturality_apply, hs f hf, constantSection_naturality]
    exact (x f hf).2
  refine ⟨⟨s, hdeg⟩, ?_, ?_⟩
  · intro V f hf
    apply Subtype.ext
    exact hs f hf
  · intro t ht
    apply Subtype.ext
    apply huniq t.1
    intro V f hf
    exact congrArg Subtype.val (ht f hf)

/-- The sheaf of local sections having a specified degree. -/
@[stacks 0FSF "degree fibers of a graded sheaf"]
noncomputable def degreeFiber (S : GradedSheaf J β) (b : β) : Sheaf J (Type w) :=
  ⟨degreeFiberPresheaf S b, degreeFiberPresheaf_isSheaf S b⟩

/-- Sections of `degreeFiber S b` are exactly sections of `S` whose degree is `b`. -/
@[simp]
theorem degreeFiber_obj (S : GradedSheaf J β) (U : Cᵒᵖ) (b : β) :
    (degreeFiber S b).obj.obj U =
      {s : S.sections U // S.sectionDegree U s = constantSection U b} := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of graded sheaves restricts to a morphism on each degree fiber. -/
noncomputable def degreeFiberMap {S T : GradedSheaf J β} (f : S ⟶ T) (b : β) :
    degreeFiber S b ⟶ degreeFiber T b :=
  ObjectProperty.homMk
    { app := fun U ↦ ↾fun s ↦ ⟨f.left.hom.app U s.1, by
        change T.degree.hom.app U (f.left.hom.app U s.1) = constantSection U b
        calc
          _ = S.degree.hom.app U s.1 :=
            congrArg (fun g : S.toSheaf ⟶ gradingSheaf J β ↦ g.hom.app U s.1) (Over.w f)
          _ = _ := s.2⟩
      naturality := fun _ _ g ↦ by
        apply ConcreteCategory.hom_ext
        intro s
        apply Subtype.ext
        exact f.left.hom.naturality_apply g s.1 }

/-- Degree fibers assemble into a functor from total graded sheaves to graded objects in sheaves. -/
@[stacks 0FSF "degree-fiber functor for graded sheaves"]
noncomputable def degreeFiberFunctor :
    GradedSheaf J β ⥤ GradedObject β (Sheaf J (Type w)) where
  obj S b := degreeFiber S b
  map f b := degreeFiberMap f b
  map_id := by
    intro S
    funext b
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    rfl
  map_comp := by
    intro S T U f g
    funext b
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    rfl

/-- The degree-`b` component of the degree-fiber functor is `degreeFiber S b`. -/
@[simp]
theorem degreeFiberFunctor_obj (S : GradedSheaf J β) (b : β) :
    degreeFiberFunctor.obj S b = degreeFiber S b := rfl

/-- The degree-`b` component of a mapped morphism is the restricted degree-fiber map. -/
@[simp]
theorem degreeFiberFunctor_map {S T : GradedSheaf J β} (f : S ⟶ T) (b : β) :
    degreeFiberFunctor.map f b = degreeFiberMap f b := rfl

end GradedSheaf

/-- A sheaf graded by a small type `β`, represented in `Type w` by its canonical universe lift. -/
@[stacks 0FSF "sheaves graded by a small type"]
abbrev SmallGradedSheaf (β : Type) := GradedSheaf J (ULift.{w} β)

/-- An integer-graded sheaf, with the universe lift of `ℤ` hidden from the public interface. -/
@[stacks 0FSF "integer-graded sheaves"]
abbrev IntGradedSheaf := SmallGradedSheaf J ℤ

namespace SmallGradedSheaf

variable {J} {β : Type}

/-- The sheaf of local sections of a small-graded sheaf having degree `b`. -/
abbrev degreeFiber (S : SmallGradedSheaf J β) (b : β) : Sheaf J (Type w) :=
  GradedSheaf.degreeFiber S (ULift.up b)

/-- A morphism of small-graded sheaves restricts to every small degree fiber. -/
noncomputable def degreeFiberMap {S T : SmallGradedSheaf J β} (f : S ⟶ T) (b : β) :
    degreeFiber S b ⟶ degreeFiber T b :=
  GradedSheaf.degreeFiberMap f (ULift.up b)

/-- Degree fibers of a small-graded sheaf form a graded object indexed by the original small type. -/
@[stacks 0FSF "degree-fiber functor for small-graded sheaves"]
noncomputable def degreeFiberFunctor :
    SmallGradedSheaf J β ⥤ GradedObject β (Sheaf J (Type w)) where
  obj S b := degreeFiber S b
  map f b := degreeFiberMap f b
  map_id := by
    intro S
    funext b
    exact congrFun (GradedSheaf.degreeFiberFunctor.map_id S) (ULift.up b)
  map_comp := by
    intro S T U f g
    funext b
    exact congrFun (GradedSheaf.degreeFiberFunctor.map_comp f g) (ULift.up b)

/-- The degree-`b` component of the small degree-fiber functor is `degreeFiber S b`. -/
@[simp]
theorem degreeFiberFunctor_obj (S : SmallGradedSheaf J β) (b : β) :
    degreeFiberFunctor.obj S b = degreeFiber S b := rfl

/-- The degree-`b` component of a mapped small-graded morphism is its fiber restriction. -/
@[simp]
theorem degreeFiberFunctor_map {S T : SmallGradedSheaf J β} (f : S ⟶ T) (b : β) :
    degreeFiberFunctor.map f b = degreeFiberMap f b := rfl

end SmallGradedSheaf

end CategoryTheory

end
