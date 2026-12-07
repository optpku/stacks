module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.CategoryTheory.InverseSystem.Positive.Sequential
public import ReasLib.CategoryTheory.InverseSystem.Positive.IdealPower.Multiplication
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical ideal-power actions on cohomology of module sheaves

The presented ideal-power terms and their multiplication diagrams live in the generic positive
inverse-system layer.  This leaf only identifies the associated-graded action on their exact-degree
site cohomology with the maps induced by those diagrams.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.PNatInverseSystem.IdealPower

noncomputable section

universe u v w

namespace CategoryTheory.SiteModuleCohomology.IdealPower

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A : Type w} [CommRing A]

/-- Extend homogeneous biadditive products in both direct-sum variables.  The scalar
is decomposed by the explicit quotient-Rees grading, not by choosing representatives. -/
def extendHomogeneous {I : Ideal A} {N : ℕ → Type*}
    [∀ n, AddCommGroup (N n)]
    (B : ∀ d n, Ideal.AssociatedGraded.grade I d →+ (N n →+ N (d + n))) :
    Ideal.AssociatedGraded.ring I →+ (DirectSum ℕ N →+ DirectSum ℕ N) := by
  let f : ∀ d, Ideal.AssociatedGraded.grade I d →+
      (DirectSum ℕ N →+ DirectSum ℕ N) := fun d ↦
    { toFun := fun a ↦ DirectSum.toAddMonoid fun n ↦
        (DirectSum.of N (d + n)).comp (B d n a)
      map_zero' := by
        apply DirectSum.addHom_ext
        intro n x
        simp
      map_add' := by
        intro a b
        apply DirectSum.addHom_ext
        intro n x
        simp }
  exact (DirectSum.toAddMonoid f).comp
    (DirectSum.decomposeAddEquiv (Ideal.AssociatedGraded.grade I)).toAddMonoidHom

/-- The double extension computes in degree `d + n`. -/
@[simp] theorem extendHomogeneous_of {I : Ideal A} {N : ℕ → Type*}
    [∀ n, AddCommGroup (N n)]
    (B : ∀ d n, Ideal.AssociatedGraded.grade I d →+ (N n →+ N (d + n)))
    (d n : ℕ) (a : Ideal.AssociatedGraded.grade I d) (x : N n) :
    extendHomogeneous B (a : Ideal.AssociatedGraded.ring I) (DirectSum.of N n x) =
      DirectSum.of N (d + n) (B d n a x) := by
  change DirectSum.toAddMonoid (γ := DirectSum ℕ N →+ DirectSum ℕ N) _
    (DirectSum.decompose _ (a : Ideal.AssociatedGraded.ring I))
    (DirectSum.of N n x) = _
  rw [DirectSum.decompose_coe]
  simp

section Cohomology

variable [HasWeakSheafify J (ModuleCat.{max u v w} A)]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w})]

/-- The installed associated-graded action is canonical when multiplication by every homogeneous
stage representative agrees with the cohomology map induced by the corresponding ideal-power
term map.  Since every homogeneous class has a stage representative, this determines the action
on all homogeneous scalars. -/
@[stacks 0GYM "canonical graded action on ideal-power cohomology"]
def IsCanonicalAction
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : Presentation I F) (μ : Multiplication P) (p : ℕ)
    (module : Module (Ideal.AssociatedGraded.ring I)
      (SiteModuleCohomology.directSum (terms P) p)) : Prop :=
  ∀ (d n : ℕ) (a : Ideal.AssociatedGraded.stage I A d)
      (x : SiteModuleCohomology.piece (terms P) p n),
    module.toSMul.smul
      ((Ideal.AssociatedGraded.stageClassLinear I d a :
        Ideal.AssociatedGraded.grade I d) : Ideal.AssociatedGraded.ring I)
        (DirectSum.of (SiteModuleCohomology.piece (terms P) p) n x) =
      DirectSum.of (SiteModuleCohomology.piece (terms P) p) (d + n)
        (((siteModuleCohomologyFunctor p).map (μ.termMap d n a)).hom x)

/-- The defining computation rule for a canonical action on a homogeneous stage
representative. -/
theorem IsCanonicalAction.smul_of
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : Presentation I F} {μ : Multiplication P} {p : ℕ}
    (module : Module (Ideal.AssociatedGraded.ring I)
      (SiteModuleCohomology.directSum (terms P) p))
    (h : IsCanonicalAction P μ p module) (d n : ℕ)
    (a : Ideal.AssociatedGraded.stage I A d)
    (x : SiteModuleCohomology.piece (terms P) p n) :
    module.toSMul.smul
      ((Ideal.AssociatedGraded.stageClassLinear I d a :
        Ideal.AssociatedGraded.grade I d) : Ideal.AssociatedGraded.ring I)
        (DirectSum.of (SiteModuleCohomology.piece (terms P) p) n x) =
      DirectSum.of (SiteModuleCohomology.piece (terms P) p) (d + n)
        (((siteModuleCohomologyFunctor p).map (μ.termMap d n a)).hom x) :=
  h d n a x

/-- A canonical action carries homogeneous cohomology classes to the sum of their degrees. -/
theorem IsCanonicalAction.smul_mem
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : Presentation I F} {μ : Multiplication P} {p : ℕ}
    (module : Module (Ideal.AssociatedGraded.ring I)
      (SiteModuleCohomology.directSum (terms P) p))
    (h : IsCanonicalAction P μ p module) ⦃d n : ℕ⦄
    {a : Ideal.AssociatedGraded.ring I}
    {x : SiteModuleCohomology.directSum (terms P) p} :
    a ∈ Ideal.AssociatedGraded.grade I d →
      x ∈ SiteModuleCohomology.grade (terms P) p n →
        module.toSMul.smul a x ∈
          SiteModuleCohomology.grade (terms P) p (d +ᵥ n) := by
  intro ha hx
  obtain ⟨b, hb⟩ := Ideal.AssociatedGraded.stageClassLinear_surjective I d ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := hx
  have hab : ((Ideal.AssociatedGraded.stageClassLinear I d b :
      Ideal.AssociatedGraded.grade I d) : Ideal.AssociatedGraded.ring I) = a :=
    congrArg Subtype.val hb
  rw [← hab]
  exact ⟨_, (h d n b x).symm⟩

/-- The canonical graded-module structure on exact-degree ideal-power cohomology.

The class owns the module action and its identification with the maps induced by the ideal-power
multiplication diagrams.  Homogeneous closure is derived from this computation. -/
@[stacks 0GYM "canonical graded module on ideal-power cohomology"]
class Action
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : Presentation I F) (p : ℕ) where
  /-- The multiplication diagrams inducing the action. -/
  mul : Multiplication P
  /-- The associated-graded module structure. -/
  module : Module (Ideal.AssociatedGraded.ring I)
    (SiteModuleCohomology.directSum (terms P) p)
  /-- The module action is induced by the presented multiplication diagrams. -/
  isCanonical : IsCanonicalAction P mul p module

/-- A canonical action supplies the associated-graded module instance. -/
instance Action.instModule
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : Presentation I F} {p : ℕ}
    [action : Action P p] :
    Module (Ideal.AssociatedGraded.ring I)
      (SiteModuleCohomology.directSum (terms P) p) :=
  action.module

/-- The installed canonical action preserves the homogeneous grading. -/
theorem Action.smul_mem
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : Presentation I F} {p : ℕ} [Action P p]
    ⦃d n : ℕ⦄ {a : Ideal.AssociatedGraded.ring I}
    {x : SiteModuleCohomology.directSum (terms P) p} :
    a ∈ Ideal.AssociatedGraded.grade I d →
      x ∈ SiteModuleCohomology.grade (terms P) p n →
        a • x ∈ SiteModuleCohomology.grade (terms P) p (d +ᵥ n) :=
  IsCanonicalAction.smul_mem _ (Action.isCanonical (P := P) (p := p))
    (d := d) (n := n) (a := a) (x := x)

/-- A canonical action supplies the homogeneous-action instance. -/
instance Action.instGradedSMul
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : Presentation I F} {p : ℕ}
    [action : Action P p] :
    SetLike.GradedSMul (Ideal.AssociatedGraded.grade I)
      (SiteModuleCohomology.grade (terms P) p) where
  smul_mem := Action.smul_mem (P := P) (p := p)

/-- Multiplication by a homogeneous representative computes through its ideal-power term map. -/
theorem Action.smul_of
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : Presentation I F} {p : ℕ}
    [Action P p] (d n : ℕ)
    (a : Ideal.AssociatedGraded.stage I A d)
    (x : SiteModuleCohomology.piece (terms P) p n) :
    ((Ideal.AssociatedGraded.stageClassLinear I d a :
        Ideal.AssociatedGraded.grade I d) : Ideal.AssociatedGraded.ring I) •
        DirectSum.of (SiteModuleCohomology.piece (terms P) p) n x =
      DirectSum.of (SiteModuleCohomology.piece (terms P) p) (d + n)
        (((siteModuleCohomologyFunctor p).map
          ((Action.mul (P := P) (p := p)).termMap d n a)).hom x) :=
  Action.isCanonical (P := P) (p := p) d n a x

section Construction

/-- In mixed universes, obtain preservation from the two forgetful functors separately;
mathlib's direct filtered-colimit instance for modules uses the ring's own universe. -/
local instance moduleForget_preservesCoverColimits (X : C) :
    CategoryTheory.Limits.PreservesColimitsOfShape (J.Cover X)ᵒᵖ
      (forget (ModuleCat.{max u v w} A)) := by
  letI : CategoryTheory.Limits.PreservesFilteredColimitsOfSize.{max u v, max u v}
      (forget AddCommGrpCat.{max u v w}) :=
    CategoryTheory.Limits.preservesFilteredColimitsOfSize_shrink _
  change CategoryTheory.Limits.PreservesColimitsOfShape (J.Cover X)ᵒᵖ
    (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w} ⋙
      forget AddCommGrpCat.{max u v w})
  infer_instance

variable {I : Ideal A}
variable {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}

/-- Additivity in an ideal-power representative of the canonical cohomology product. -/
theorem stageProduct_add (P : Presentation I F) (p d n : ℕ)
    (a b : Ideal.AssociatedGraded.stage I A d) :
    ((siteModuleCohomologyFunctor p).map (P.multiplication.termMap d n (a + b))).hom =
      ((siteModuleCohomologyFunctor p).map (P.multiplication.termMap d n a)).hom +
      ((siteModuleCohomologyFunctor p).map (P.multiplication.termMap d n b)).hom := sorry

/-- The actual homogeneous product before dividing by the next ideal power. -/
def stageProduct (P : Presentation I F) (p d n : ℕ) :
    Ideal.AssociatedGraded.stage I A d →+
      (SiteModuleCohomology.piece (terms P) p n →+
        SiteModuleCohomology.piece (terms P) p (d + n)) :=
  AddMonoidHom.mk'
    (fun a ↦ ((siteModuleCohomologyFunctor p).map (P.multiplication.termMap d n a)).hom)
    (stageProduct_add P p d n)

/-- The next ideal power acts by zero, so the homogeneous product descends to `I^d/I^(d+1)`.
This is a vanishing statement about the specified multiplication maps, not an existence
assertion from which an operation is selected. -/
theorem stageProduct_denominator (P : Presentation I F) (p d n : ℕ) :
    (Ideal.AssociatedGraded.denominator I A d).toAddSubgroup ≤
      (stageProduct P p d n).ker := sorry

/-- Descent on scalar representatives uses the quotient eliminator and the explicit
coefficient-extraction map `gradeEquivPiece`. -/
def homogeneousProduct (P : Presentation I F) (p d n : ℕ) :
    Ideal.AssociatedGraded.grade I d →+
      (SiteModuleCohomology.piece (terms P) p n →+
        SiteModuleCohomology.piece (terms P) p (d + n)) :=
  (QuotientAddGroup.lift (Ideal.AssociatedGraded.denominator I A d).toAddSubgroup
    (stageProduct P p d n) (stageProduct_denominator P p d n)).comp
      (Ideal.AssociatedGraded.gradeEquivPiece I d).toAddMonoidHom

/-- Source computation for homogeneous scalar descent. -/
@[simp] theorem homogeneousProduct_stageClass (P : Presentation I F) (p d n : ℕ)
    (a : Ideal.AssociatedGraded.stage I A d) :
    homogeneousProduct P p d n (Ideal.AssociatedGraded.stageClassLinear I d a) =
      ((siteModuleCohomologyFunctor p).map (P.multiplication.termMap d n a)).hom := by
  change (QuotientAddGroup.lift (Ideal.AssociatedGraded.denominator I A d).toAddSubgroup
    (stageProduct P p d n) (stageProduct_denominator P p d n))
    (Ideal.AssociatedGraded.gradeEquivPiece I d
      (Ideal.AssociatedGraded.stageClassLinear I d a)) = _
  rw [Ideal.AssociatedGraded.gradeEquivPiece_stageClassLinear]
  rfl

/-- The canonical action as a biadditive operation on the two graded direct sums. -/
def canonicalProduct (P : Presentation I F) (p : ℕ) :
    Ideal.AssociatedGraded.ring I →+
      (SiteModuleCohomology.directSum (terms P) p →+
        SiteModuleCohomology.directSum (terms P) p) :=
  extendHomogeneous (homogeneousProduct P p)

/-- The canonical product of homogeneous classes lies in degree `d + n`. -/
@[simp] theorem canonicalProduct_of (P : Presentation I F) (p d n : ℕ)
    (a : Ideal.AssociatedGraded.grade I d)
    (x : SiteModuleCohomology.piece (terms P) p n) :
    canonicalProduct P p (a : Ideal.AssociatedGraded.ring I)
        (DirectSum.of (SiteModuleCohomology.piece (terms P) p) n x) =
      DirectSum.of (SiteModuleCohomology.piece (terms P) p) (d + n)
        (homogeneousProduct P p d n a x) :=
  extendHomogeneous_of (homogeneousProduct P p) d n a x

/-- Associativity of the constructed products. -/
theorem canonicalProduct_mul (P : Presentation I F) (p : ℕ)
    (a b : Ideal.AssociatedGraded.ring I)
    (x : SiteModuleCohomology.directSum (terms P) p) :
    canonicalProduct P p (a * b) x =
      canonicalProduct P p a (canonicalProduct P p b x) := sorry

/-- The degree-zero unit acts identically. -/
theorem canonicalProduct_one (P : Presentation I F) (p : ℕ)
    (x : SiteModuleCohomology.directSum (terms P) p) :
    canonicalProduct P p 1 x = x := sorry

/-- The module built from the actual homogeneous multiplication maps. -/
@[reducible] def canonicalModule (P : Presentation I F) (p : ℕ) :
    Module (Ideal.AssociatedGraded.ring I)
      (SiteModuleCohomology.directSum (terms P) p) := by
  letI : SMul (Ideal.AssociatedGraded.ring I)
      (SiteModuleCohomology.directSum (terms P) p) := ⟨fun a x ↦ canonicalProduct P p a x⟩
  exact Module.ofMinimalAxioms
    (fun a x y ↦ (canonicalProduct P p a).map_add x y)
    (fun a b x ↦ congrArg (fun f ↦ f x) ((canonicalProduct P p).map_add a b))
    (canonicalProduct_mul P p) (canonicalProduct_one P p)

/-- The constructed action satisfies the source formula. -/
theorem canonicalModule_isCanonical (P : Presentation I F) (p : ℕ) :
    IsCanonicalAction P P.multiplication p (canonicalModule P p) := by
  intro d n a x
  change canonicalProduct P p _ _ = _
  rw [canonicalProduct_of]
  exact congrArg (DirectSum.of (SiteModuleCohomology.piece (terms P) p) (d + n))
    (DFunLike.congr_fun (homogeneousProduct_stageClass P p d n a) x)

/-- Canonical producer from the presentation alone; no action or module is an input.
Competing supplied `Action` values can still be installed explicitly as local instances. -/
instance (priority := 100) Action.canonical (P : Presentation I F) (p : ℕ) : Action P p where
  mul := P.multiplication
  module := canonicalModule P p
  isCanonical := canonicalModule_isCanonical P p

end Construction

end Cohomology

end CategoryTheory.SiteModuleCohomology.IdealPower
