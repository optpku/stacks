module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.IdealPower
public import ReasLib.CategoryTheory.InverseSystem.EventualRange
public import ReasLib.CategoryTheory.InverseSystem.Positive.IdealPower.Family.Multiplication
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stable ideal-power cohomology pieces

For a two-parameter ideal-power family, this leaf defines the exact-degree stable image

`N n = ⋂ m ≥ n, range (H^q(I ^ n F (m + 1)) ⟶ H^q(I ^ n F (n + 1)))`

as a `Submodule`, retaining the ambient `A`-module structure.  The cohomological degree `q` is an
unshifted parameter: applications at `H^(p+1)` and `H^p` are separate specializations.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.PNatInverseSystem.IdealPower

noncomputable section

universe u v w

namespace CategoryTheory.SiteModuleCohomology.IdealPower.Eventual

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A : Type w} [CommRing A]
variable [HasWeakSheafify J (ModuleCat.{max u v w} A)]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v w})]
variable [J.HasSheafCompose
  (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w})]

/-- The degree-`q` cohomology tower of the fixed ideal-power degree `n`. -/
@[stacks 0GYL "cohomology tower of a fixed ideal power",
  stacks 0GYN "cohomology tower of a fixed ideal power"]
abbrev cohomologyTower
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : PNatInverseSystem.IdealPower.Family I F) (q n : ℕ) :
    SequentialInverseSystem (ModuleCat A) :=
  siteModuleCohomologyModuleTower (P.fixedTower n) q

/-- The stable image `N_n` in exact cohomological degree `q`. -/
@[stacks 0GYL "stable ideal-power cohomology piece",
  stacks 0GYN "stable ideal-power cohomology piece"]
def piece
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : PNatInverseSystem.IdealPower.Family I F) (q n : ℕ) :
    Submodule A ((cohomologyTower P q n).obj (op n)) :=
  (cohomologyTower P q n).stableImage (op n)

/-- The graded direct sum of the exact-degree stable ideal-power cohomology pieces. -/
@[stacks 0GYL "direct sum of stable ideal-power cohomology",
  stacks 0GYN "direct sum of stable ideal-power cohomology"]
abbrev directSum
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : PNatInverseSystem.IdealPower.Family I F) (q : ℕ) :
    Type (max u v w) :=
  DirectSum ℕ (fun n ↦ piece P q n)

/-- The degree-`n` homogeneous subgroup of the stable-image direct sum. -/
@[stacks 0GYL "grading on stable ideal-power cohomology",
  stacks 0GYN "grading on stable ideal-power cohomology"]
abbrev grade
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : PNatInverseSystem.IdealPower.Family I F) (q n : ℕ) :
    AddSubgroup (directSum P q) :=
  AddMonoidHom.range (DirectSum.of (fun n ↦ piece P q n) n)

/-- Membership in `N_n` is membership in the range of every later cohomology transition. -/
@[stacks 0GYL "membership in a stable ideal-power cohomology piece",
  stacks 0GYN "membership in a stable ideal-power cohomology piece"]
theorem mem_piece_iff
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : PNatInverseSystem.IdealPower.Family I F) (q n : ℕ)
    {x : (cohomologyTower P q n).obj (op n)} :
    x ∈ piece P q n ↔
      ∀ m : ℕ, ∀ hnm : n ≤ m,
        x ∈ LinearMap.range ((cohomologyTower P q n).transitionMap hnm).hom := sorry

/-- The cohomology map induced by multiplication with one ideal-power representative at an
ambient stage. -/
abbrev cohomologyMap
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : PNatInverseSystem.IdealPower.Family I F}
    (μ : P.Multiplication) (q d n m : ℕ)
    (a : Ideal.AssociatedGraded.stage I A d) :
    ((cohomologyTower P q n).obj (op m) : Type (max u v w)) →ₗ[A]
      ((cohomologyTower P q (d + n)).obj (op m) : Type (max u v w)) :=
  siteModuleCohomologyMapLinear q (μ.stageMap d n m a)

/-- An associated-graded action on the stable-image direct sum is canonical when every lift of a
stable class to stage `d + n`, followed by ideal-power multiplication, represents its product by
the corresponding homogeneous scalar. -/
@[stacks 0GYL "canonical action on stable ideal-power cohomology",
  stacks 0GYN "canonical action on stable ideal-power cohomology"]
def IsCanonicalAction
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : PNatInverseSystem.IdealPower.Family I F)
    (μ : P.Multiplication) (q : ℕ)
    (module : Module (Ideal.AssociatedGraded.ring I) (directSum P q)) : Prop :=
  ∀ (d n : ℕ) (a : Ideal.AssociatedGraded.stage I A d)
      (x : piece P q n)
      (y : (cohomologyTower P q n).obj (op (d + n))),
    ((cohomologyTower P q n).transitionMap (Nat.le_add_left n d)).hom y = x.1 →
      ∃ hmem : cohomologyMap μ q d n (d + n) a y ∈ piece P q (d + n),
        module.toSMul.smul
          ((Ideal.AssociatedGraded.stageClassLinear I d a :
            Ideal.AssociatedGraded.grade I d) : Ideal.AssociatedGraded.ring I)
            (DirectSum.of (fun n ↦ piece P q n) n x) =
          DirectSum.of (fun n ↦ piece P q n) (d + n)
            ⟨cohomologyMap μ q d n (d + n) a y, hmem⟩

/-- The defining lift-and-multiply computation for a canonical stable-image action. -/
theorem IsCanonicalAction.smul_of
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : PNatInverseSystem.IdealPower.Family I F}
    {μ : P.Multiplication} {q : ℕ}
    (module : Module (Ideal.AssociatedGraded.ring I) (directSum P q))
    (h : IsCanonicalAction P μ q module)
    (d n : ℕ) (a : Ideal.AssociatedGraded.stage I A d)
    (x : piece P q n)
    (y : (cohomologyTower P q n).obj (op (d + n)))
    (hy : ((cohomologyTower P q n).transitionMap
      (Nat.le_add_left n d)).hom y = x.1) :
    ∃ hmem : cohomologyMap μ q d n (d + n) a y ∈ piece P q (d + n),
      module.toSMul.smul
        ((Ideal.AssociatedGraded.stageClassLinear I d a :
          Ideal.AssociatedGraded.grade I d) : Ideal.AssociatedGraded.ring I)
          (DirectSum.of (fun n ↦ piece P q n) n x) =
        DirectSum.of (fun n ↦ piece P q n) (d + n)
          ⟨cohomologyMap μ q d n (d + n) a y, hmem⟩ :=
  h d n a x y hy

/-- A canonical stable-image action carries homogeneous classes to the sum of their degrees. -/
theorem IsCanonicalAction.smul_mem
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : PNatInverseSystem.IdealPower.Family I F}
    {μ : P.Multiplication} {q : ℕ}
    (module : Module (Ideal.AssociatedGraded.ring I) (directSum P q))
    (h : IsCanonicalAction P μ q module) ⦃d n : ℕ⦄
    {a : Ideal.AssociatedGraded.ring I} {x : directSum P q} :
    a ∈ Ideal.AssociatedGraded.grade I d →
      x ∈ grade P q n →
        module.toSMul.smul a x ∈ grade P q (d +ᵥ n) := by
  intro ha hx
  obtain ⟨b, hb⟩ := Ideal.AssociatedGraded.stageClassLinear_surjective I d ⟨a, ha⟩
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, hy⟩ := (mem_piece_iff P q n).mp x.2 (d + n) (Nat.le_add_left n d)
  obtain ⟨hm, heq⟩ := h d n b x y hy
  have hab : ((Ideal.AssociatedGraded.stageClassLinear I d b :
      Ideal.AssociatedGraded.grade I d) : Ideal.AssociatedGraded.ring I) = a :=
    congrArg Subtype.val hb
  rw [← hab]
  exact ⟨⟨_, hm⟩, heq.symm⟩

/-- The canonical graded-module structure on exact-degree stable ideal-power cohomology.

The class owns the family multiplication, module action, and the lift-and-multiply computation
identifying the action.  Homogeneous closure is derived from this computation. -/
@[stacks 0GYL "canonical graded module on stable ideal-power cohomology",
  stacks 0GYN "canonical graded module on stable ideal-power cohomology"]
class Action
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    (P : PNatInverseSystem.IdealPower.Family I F) (q : ℕ) where
  /-- The multiplication diagrams inducing the action. -/
  mul : P.Multiplication
  /-- The associated-graded module structure. -/
  module : Module (Ideal.AssociatedGraded.ring I) (directSum P q)
  /-- The module action is induced by lift-and-multiply along the family diagrams. -/
  isCanonical : IsCanonicalAction P mul q module

/-- A canonical stable-image action supplies the associated-graded module instance. -/
instance Action.instModule
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : PNatInverseSystem.IdealPower.Family I F} {q : ℕ}
    [action : Action P q] :
    Module (Ideal.AssociatedGraded.ring I) (directSum P q) :=
  action.module

/-- The installed canonical stable-image action preserves the homogeneous grading. -/
theorem Action.smul_mem
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : PNatInverseSystem.IdealPower.Family I F} {q : ℕ}
    [Action P q] ⦃d n : ℕ⦄
    {a : Ideal.AssociatedGraded.ring I} {x : directSum P q} :
    a ∈ Ideal.AssociatedGraded.grade I d →
      x ∈ grade P q n → a • x ∈ grade P q (d +ᵥ n) :=
  IsCanonicalAction.smul_mem _ (Action.isCanonical (P := P) (q := q))
    (d := d) (n := n) (a := a) (x := x)

/-- A canonical stable-image action supplies the homogeneous-action instance. -/
instance Action.instGradedSMul
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : PNatInverseSystem.IdealPower.Family I F} {q : ℕ}
    [action : Action P q] :
    SetLike.GradedSMul (Ideal.AssociatedGraded.grade I) (grade P q) where
  smul_mem := Action.smul_mem (P := P) (q := q)

/-- The installed stable-image action computes by lifting and multiplying. -/
theorem Action.smul_of
    {I : Ideal A}
    {F : PNatInverseSystem (Sheaf J (ModuleCat.{max u v w} A))}
    {P : PNatInverseSystem.IdealPower.Family I F} {q : ℕ}
    [Action P q]
    (d n : ℕ) (a : Ideal.AssociatedGraded.stage I A d)
    (x : piece P q n)
    (y : (cohomologyTower P q n).obj (op (d + n)))
    (hy : ((cohomologyTower P q n).transitionMap
      (Nat.le_add_left n d)).hom y = x.1) :
    ∃ hmem : cohomologyMap (Action.mul (P := P) (q := q)) q d n (d + n) a y ∈
        piece P q (d + n),
      ((Ideal.AssociatedGraded.stageClassLinear I d a :
          Ideal.AssociatedGraded.grade I d) : Ideal.AssociatedGraded.ring I) •
          DirectSum.of (fun n ↦ piece P q n) n x =
        DirectSum.of (fun n ↦ piece P q n) (d + n)
          ⟨cohomologyMap (Action.mul (P := P) (q := q)) q d n (d + n) a y, hmem⟩ :=
  Action.isCanonical (P := P) (q := q) d n a x y hy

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

omit [HasWeakSheafify J (ModuleCat.{max u v w} A)]
  [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasExt (Sheaf J AddCommGrpCat.{max u v w})]
  [J.HasSheafCompose (forget₂ (ModuleCat.{max u v w} A) AddCommGrpCat.{max u v w})] in
/-- The comparison of diagonal terms is an equality of the actual family objects. -/
theorem diagonalTerm_eq (P : PNatInverseSystem.IdealPower.Family I F) (n : ℕ) :
    terms P.diagonalPresentation n = (P.fixedTower n).obj (op n) := by
  cases n with
  | zero => exact (F.toSequential_obj 0).symm
  | succ n => rfl

/-- Transport the diagonal homogeneous product along the equality of the family objects.
Both transports are cohomology of `eqToHom`; no inverse to a cohomology transition is selected. -/
def diagonalProduct (P : PNatInverseSystem.IdealPower.Family I F) (q d n : ℕ) :
    Ideal.AssociatedGraded.grade I d →+
      (((cohomologyTower P q n).obj (op n) : Type (max u v w)) →+
        ((cohomologyTower P q (d + n)).obj (op (d + n)) : Type (max u v w))) :=
  AddMonoidHom.mk'
    (fun a ↦
      (((siteModuleCohomologyFunctor q).map (eqToHom (diagonalTerm_eq P (d + n)))).hom).comp
        ((homogeneousProduct P.diagonalPresentation q d n a).comp
          ((siteModuleCohomologyFunctor q).map (eqToHom (diagonalTerm_eq P n).symm)).hom))
    (by
      intro a b
      apply AddMonoidHom.ext
      intro x
      let f := ((siteModuleCohomologyFunctor q).map
        (eqToHom (diagonalTerm_eq P (d + n)))).hom
      let g := ((siteModuleCohomologyFunctor q).map
        (eqToHom (diagonalTerm_eq P n).symm)).hom
      change f (homogeneousProduct P.diagonalPresentation q d n (a + b) (g x)) =
        f (homogeneousProduct P.diagonalPresentation q d n a (g x)) +
          f (homogeneousProduct P.diagonalPresentation q d n b (g x))
      rw [(homogeneousProduct P.diagonalPresentation q d n).map_add a b]
      exact f.map_add _ _)

/-- The diagonal product preserves stable images.  One checks each later range using the
family multiplication naturality square and a lift to that later stage. -/
theorem diagonalProduct_mem_piece (P : PNatInverseSystem.IdealPower.Family I F)
    (q d n : ℕ) (a : Ideal.AssociatedGraded.grade I d) (x : piece P q n) :
    diagonalProduct P q d n a x.1 ∈ piece P q (d + n) := sorry

/-- Restriction of the actual diagonal product to stable images.  The value is computed
on the given class, without choosing a lift in cohomology. -/
def homogeneousProduct (P : PNatInverseSystem.IdealPower.Family I F) (q d n : ℕ) :
    Ideal.AssociatedGraded.grade I d →+ (piece P q n →+ piece P q (d + n)) where
  toFun a :=
    { toFun := fun x ↦ ⟨diagonalProduct P q d n a x.1,
        diagonalProduct_mem_piece P q d n a x⟩
      map_zero' := Subtype.ext ((diagonalProduct P q d n a).map_zero)
      map_add' := fun x y ↦ Subtype.ext ((diagonalProduct P q d n a).map_add x.1 y.1) }
  map_zero' := by
    ext x
    exact congrArg (fun f ↦ f x.1) (diagonalProduct P q d n).map_zero
  map_add' := by
    intro a b
    ext x
    exact congrArg (fun f ↦ f x.1) ((diagonalProduct P q d n).map_add a b)

/-- Restriction agrees with lift-and-multiply for every lift, hence is independent of the lift.
This identifies the explicit diagonal descent with the source's same-stage family maps. -/
theorem homogeneousProduct_lift (P : PNatInverseSystem.IdealPower.Family I F)
    (q d n : ℕ) (a : Ideal.AssociatedGraded.stage I A d)
    (x : piece P q n) (y : (cohomologyTower P q n).obj (op (d + n)))
    (hy : ((cohomologyTower P q n).transitionMap
      (Nat.le_add_left n d)).hom y = x.1) :
    (homogeneousProduct P q d n (Ideal.AssociatedGraded.stageClassLinear I d a) x).1 =
      cohomologyMap P.multiplication q d n (d + n) a y := sorry

/-- The stable-image product extended additively in both graded variables. -/
def canonicalProduct (P : PNatInverseSystem.IdealPower.Family I F) (q : ℕ) :
    Ideal.AssociatedGraded.ring I →+ (directSum P q →+ directSum P q) :=
  extendHomogeneous (homogeneousProduct P q)

/-- The stable-image product of homogeneous classes lies in degree `d + n`. -/
@[simp] theorem canonicalProduct_of (P : PNatInverseSystem.IdealPower.Family I F)
    (q d n : ℕ) (a : Ideal.AssociatedGraded.grade I d) (x : piece P q n) :
    canonicalProduct P q (a : Ideal.AssociatedGraded.ring I)
        (DirectSum.of (fun n ↦ piece P q n) n x) =
      DirectSum.of (fun n ↦ piece P q n) (d + n) (homogeneousProduct P q d n a x) :=
  extendHomogeneous_of (homogeneousProduct P q) d n a x

/-- Associativity of the restricted homogeneous products and their direct-sum extension. -/
theorem canonicalProduct_mul (P : PNatInverseSystem.IdealPower.Family I F) (q : ℕ)
    (a b : Ideal.AssociatedGraded.ring I) (x : directSum P q) :
    canonicalProduct P q (a * b) x =
      canonicalProduct P q a (canonicalProduct P q b x) := sorry

/-- The degree-zero unit acts identically on stable images. -/
theorem canonicalProduct_one (P : PNatInverseSystem.IdealPower.Family I F) (q : ℕ)
    (x : directSum P q) : canonicalProduct P q 1 x = x := sorry

/-- The actual associated-graded module on stable images, at the unshifted degree `q`. -/
@[reducible] def canonicalModule (P : PNatInverseSystem.IdealPower.Family I F) (q : ℕ) :
    Module (Ideal.AssociatedGraded.ring I) (directSum P q) := by
  letI : SMul (Ideal.AssociatedGraded.ring I) (directSum P q) :=
    ⟨fun a x ↦ canonicalProduct P q a x⟩
  exact Module.ofMinimalAxioms
    (fun a x y ↦ (canonicalProduct P q a).map_add x y)
    (fun a b x ↦ congrArg (fun f ↦ f x) ((canonicalProduct P q).map_add a b))
    (canonicalProduct_mul P q) (canonicalProduct_one P q)

/-- The constructed stable-image module satisfies the lift-and-multiply source formula. -/
theorem canonicalModule_isCanonical (P : PNatInverseSystem.IdealPower.Family I F)
    (q : ℕ) : IsCanonicalAction P P.multiplication q (canonicalModule P q) := by
  intro d n a x y hy
  let z := homogeneousProduct P q d n (Ideal.AssociatedGraded.stageClassLinear I d a) x
  have hz : z.1 = cohomologyMap P.multiplication q d n (d + n) a y :=
    homogeneousProduct_lift P q d n a x y hy
  refine ⟨hz ▸ z.2, ?_⟩
  change canonicalProduct P q _ _ = _
  rw [canonicalProduct, extendHomogeneous_of]
  congr 1
  exact Subtype.ext hz

/-- Canonical producer from the family alone, with no supplied action or module structure. -/
instance (priority := 100) Action.canonical
    (P : PNatInverseSystem.IdealPower.Family I F) (q : ℕ) : Action P q where
  mul := P.multiplication
  module := canonicalModule P q
  isCanonical := canonicalModule_isCanonical P q

end Construction

end CategoryTheory.SiteModuleCohomology.IdealPower.Eventual
