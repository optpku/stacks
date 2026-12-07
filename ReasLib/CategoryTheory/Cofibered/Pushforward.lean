module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Pushforwards in categories cofibered in groupoids

A pushforward of `x` along `f` is a lift of `f` through `p`. Under cofiberedness it is strongly
cocartesian and unique up to a unique vertical isomorphism. A choice of pushforwards is a
cleavage of `p.op`.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {F : Type u₂} [Category.{v₂} F]

open Functor Fiber

namespace Functor

/-- A chosen strongly cocartesian lift of `f : p.obj x ⟶ V` with domain `x`.
Its target automatically lies over `V`, as witnessed by the inherited `IsHomLift`. -/
abbrev StronglyCocartesianLift (p : F ⥤ C) {x : F} {V : C} (f : p.obj x ⟶ V) :=
  {lift : Under x // p.IsStronglyCocartesian f lift.hom}

namespace StronglyCocartesianLift

variable {p : F ⥤ C} {x : F} {V : C} {f : p.obj x ⟶ V}

/-- The target of the selected strongly cocartesian arrow. -/
abbrev target (lift : StronglyCocartesianLift p f) : F :=
  lift.val.right

/-- The selected strongly cocartesian arrow with domain `x`. -/
abbrev hom (lift : StronglyCocartesianLift p f) : x ⟶ lift.target :=
  lift.val.hom

/-- The selected arrow satisfies the strongly cocartesian predicate over `f`. -/
abbrev isStronglyCocartesian (lift : StronglyCocartesianLift p f) :
    p.IsStronglyCocartesian f lift.hom := lift.property

/-- Construct a selected strongly cocartesian lift from its target, arrow, and property. -/
def mk (target : F) (hom : x ⟶ target) (isStronglyCocartesian : p.IsStronglyCocartesian f hom) :
    StronglyCocartesianLift p f :=
  ⟨Under.mk hom, isStronglyCocartesian⟩

/-- The chosen arrow of a strongly cocartesian lift lies over the displayed base arrow. -/
theorem isHomLift (l : StronglyCocartesianLift p f) : p.IsHomLift f l.hom := by
  letI := l.isStronglyCocartesian
  infer_instance

/-- The target of a strongly cocartesian lift lies over the codomain of its base arrow. -/
@[simp]
theorem targetObj (l : StronglyCocartesianLift p f) : p.obj l.target = V := by
  letI := l.isHomLift
  exact IsHomLift.codomain_eq p f l.hom

/-- Convert a strongly cartesian lift of `p.op` along `f.op` into a strongly cocartesian lift of
`p` along `f`. -/
def ofOp (l : p.op.StronglyCartesianLift (f.op)) :
    StronglyCocartesianLift p f :=
  mk l.source.unop l.hom.unop (by
    letI := l.isStronglyCartesian
    have unopLift {R S : Cᵒᵖ} {a b : Fᵒᵖ} {g : R ⟶ S} {φ : a ⟶ b}
        (h : p.op.IsHomLift g φ) : p.IsHomLift g.unop φ.unop :=
      h.casesOn fun φ => IsHomLift.map (p := p) φ.unop
    have opLift {R S : C} {a b : F} {g : R ⟶ S} {φ : a ⟶ b}
        (h : p.IsHomLift g φ) : p.op.IsHomLift g.op φ.op :=
      h.casesOn fun φ => IsHomLift.map (p := p.op) φ.op
    refine
      { toIsHomLift := unopLift (g := f.op) (φ := l.hom)
          (@IsStronglyCartesian.toIsHomLift _ _ _ _ p.op _ _ _ _ f.op l.hom
            l.isStronglyCartesian)
        universal_property' := ?_ }
    intro b' g φ' hφ'
    have hOp : p.op.IsHomLift (g.op ≫ f.op) φ'.op := by
      simpa only [op_comp] using opLift hφ'
    obtain ⟨χ, hχ, huniq⟩ :=
      @IsStronglyCartesian.universal_property' _ _ _ _ p.op _ _ _ _ f.op l.hom
        l.isStronglyCartesian (Opposite.op b') g.op φ'.op hOp
    refine ⟨χ.unop, ⟨unopLift hχ.1, congrArg Quiver.Hom.unop hχ.2⟩, ?_⟩
    intro τ hτ
    have ht : τ.op = χ := huniq τ.op
      ⟨opLift hτ.1, congrArg Quiver.Hom.op hτ.2⟩
    exact congrArg Quiver.Hom.unop ht)

/-- The target of `ofOp l` is the unopposite of the cartesian source. -/
@[simp]
theorem ofOp_target (l : p.op.StronglyCartesianLift (f.op)) :
    (ofOp l).target = l.source.unop := rfl

/-- The arrow of `ofOp l` is the unopposite of the cartesian arrow. -/
@[simp]
theorem ofOp_hom (l : p.op.StronglyCartesianLift (f.op)) :
    (ofOp l).hom = l.hom.unop := rfl

/-- A cleavage of `p.op` supplies a strongly cocartesian pushforward of `x` along `f`. -/
noncomputable def ofCleavage (χ : p.op.Cleavage) (f : p.obj x ⟶ V) :
    StronglyCocartesianLift p f :=
  ofOp (χ.lift f.op)

/-- The pushforward selected by a cleavage is strongly cocartesian. -/
theorem ofCleavage_isStronglyCocartesian (χ : p.op.Cleavage) (f : p.obj x ⟶ V) :
    p.IsStronglyCocartesian f (ofCleavage χ f).hom :=
  (ofCleavage χ f).property

/-- A selected lift is strongly cocartesian over its displayed arrow and its target lies over
the codomain of that arrow. -/
theorem spec (lift : StronglyCocartesianLift p f) :
    p.IsStronglyCocartesian f lift.hom ∧ p.obj lift.target = V :=
  ⟨lift.property, lift.targetObj⟩

end StronglyCocartesianLift

/-- The arrow of a supplied strongly cocartesian lift is strongly cocartesian. -/
instance instIsStronglyCocartesian_lift (p : F ⥤ C) {x : F} {V : C}
    {f : p.obj x ⟶ V} (l : StronglyCocartesianLift p f) :
    p.IsStronglyCocartesian f l.hom :=
  l.isStronglyCocartesian

/-- A functor cofibered in groupoids admits a cleavage of its opposite. This packages the axiom
of choice used to select pushforwards, via the existing cleavage constructor. -/
noncomputable def cleavageOp (p : F ⥤ C) [IsFibered.InGroupoids p.op] : p.op.Cleavage :=
  Cleavage.ofIsFibered p.op

/-- A functor cofibered in groupoids admits some choice of pushforwards. -/
theorem nonempty_cleavage_op (p : F ⥤ C) [IsFibered.InGroupoids p.op] :
    Nonempty p.op.Cleavage := ⟨cleavageOp p⟩

/-- A pushforward of `x` along `f` is a morphism of `F` lying over `f`. Any two such lifts
through a cofibered-in-groupoids projection differ by a unique vertical isomorphism. -/
theorem pushforward_unique
    {p : F ⥤ C} [IsFibered.InGroupoids p.op]
    {U V : C} {x y y' : F} (f : U ⟶ V)
    (φ : x ⟶ y) (ψ : x ⟶ y')
    [p.IsHomLift f φ] [p.IsHomLift f ψ] :
    ∃! τ : y ⟶ y', p.IsHomLift (𝟙 V) τ ∧ φ ≫ τ = ψ ∧ IsIso τ := by
  have allCocartesian {U V : C} {a b : F} (g : U ⟶ V) (α : a ⟶ b)
      [p.IsHomLift g α] : p.IsCocartesian g α := by
    subst_hom_lift p g α
    let l : p.op.StronglyCartesianLift (p.op.map α.op) :=
      ⟨_, α.op, inferInstance⟩
    letI : p.IsStronglyCocartesian (p.map α) α :=
      (StronglyCocartesianLift.ofOp l).property
    infer_instance
  letI := allCocartesian f φ
  letI := allCocartesian f ψ
  let e := IsCocartesian.codomainUniqueUpToIso p f φ ψ
  refine ⟨IsCocartesian.map p f φ ψ,
    ⟨inferInstance, IsCocartesian.fac p f φ ψ, ?_⟩, ?_⟩
  · change IsIso e.hom
    infer_instance
  · intro τ hτ
    letI := hτ.1
    exact IsCocartesian.map_uniq p f φ ψ τ hτ.2.1

/-- Two chosen strongly cocartesian lifts of the same base arrow differ by a unique vertical
isomorphism. -/
theorem StronglyCocartesianLift.unique
    {p : F ⥤ C} [IsFibered.InGroupoids p.op]
    {x : F} {V : C} {f : p.obj x ⟶ V}
    (l₁ l₂ : StronglyCocartesianLift p f) :
    ∃! τ : l₁.target ⟶ l₂.target,
      p.IsHomLift (𝟙 V) τ ∧ l₁.hom ≫ τ = l₂.hom ∧ IsIso τ := by
  letI := l₁.isHomLift
  letI := l₂.isHomLift
  exact pushforward_unique f l₁.hom l₂.hom

end Functor

end CategoryTheory
