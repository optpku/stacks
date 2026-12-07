module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual

/-!
# Pontryagin duals of right differential graded modules

This file supplies the handedness-dual counterpart of
`LeftDifferentialGradedModule.pontryaginDual`.  The Koszul sign in the induced left action is
part of the concrete data, as required for double-dual evaluation and the representability of
cohomology by shifts of `Aᵛ`.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

namespace Pontryagin

private theorem castLinearMap_apply {M N N' : ModuleCat.{w} R} (h : N = N')
    (f : M →ₗ[R] N) (x : M) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{w} R ↦ (X : Type w)) h) (f x) := by
  cases h
  rfl

private theorem cast_add (X : ℤ → ModuleCat.{w} R) {i j : ℤ} (h : i = j)
    (x y : X i) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type w)) h) (x + y) =
      cast (congrArg (fun n : ℤ ↦ (X n : Type w)) h) x +
        cast (congrArg (fun n : ℤ ↦ (X n : Type w)) h) y := by
  cases h
  rfl

private theorem cast_smul (X : ℤ → ModuleCat.{w} R) {i j : ℤ} (h : i = j)
    (r : R) (x : X i) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type w)) h) (r • x) =
      r • cast (congrArg (fun n : ℤ ↦ (X n : Type w)) h) x := by
  cases h
  rfl

/-- The target degree of the differential on the Pontryagin dual. -/
@[stacks 0FQD "degree transport for the right Pontryagin-dual differential"]
theorem dIndex (n : ℤ) : -(n + 1) + 1 = -n :=
  (congrArg (fun z : ℤ ↦ z + 1) (neg_add n 1)).trans (neg_add_cancel_right (-n) 1)

/-- The target degree of right multiplication used in the dual left action. -/
@[stacks 0FQD "degree transport for the right Pontryagin-dual action"]
theorem actionIndex (i p : ℤ) : -(i + p) + i = -p :=
  (congrArg (fun z : ℤ ↦ z + i) (neg_add_rev i p)).trans (neg_add_cancel_right (-p) i)

/-- Negating a cohomological degree twice returns the original degree. -/
@[stacks 0FQD "double-negation transport for Pontryagin evaluation"]
theorem doubleDualIndex (n : ℤ) : -(-n) = n := neg_neg n

/-- The differential on the character dual of a right DG module. -/
@[stacks 0FQD "right-dual differential"]
def d (M : DifferentialGradedModule.{u, w} A) (n : ℤ) :
    CharacterModule (M.X (-n)) →ₗ[R] CharacterModule (M.X (-(n + 1))) :=
  (-(n.negOnePow : R)) • CharacterModule.dual
    (ModuleCat.castLinearMap (congrArg M.X (dIndex n)) (M.d (-(n + 1))))

/-- Right multiplication by a fixed homogeneous algebra element, with its target reindexed for
the dual left action. -/
@[stacks 0FQD "right-dual action transport"]
def rightAction (M : DifferentialGradedModule.{u, w} A)
    (i p : ℤ) (a : A.X i) : M.X (-(i + p)) →ₗ[R] M.X (-p) :=
  ModuleCat.castLinearMap (congrArg M.X (actionIndex i p))
    ((M.smul (-(i + p)) i).flip a)

/-- The value of the Hom-complex-signed left action on the character dual of a right DG module. -/
@[stacks 0FQD "right-dual action value"]
def actionValue (M : DifferentialGradedModule.{u, w} A)
    (i p : ℤ) (a : A.X i) (f : CharacterModule (M.X (-p))) :
    CharacterModule (M.X (-(i + p))) :=
  (i.negOnePow : R) • CharacterModule.dual (rightAction M i p a) f

/-- The dual left action is additive in the character variable. -/
theorem actionValue_add_right (M : DifferentialGradedModule.{u, w} A)
    (i p : ℤ) (a : A.X i) (f g : CharacterModule (M.X (-p))) :
    actionValue M i p a (f + g) = actionValue M i p a f + actionValue M i p a g := by
  change (i.negOnePow : R) • CharacterModule.dual (rightAction M i p a) (f + g) =
    (i.negOnePow : R) • CharacterModule.dual (rightAction M i p a) f +
      (i.negOnePow : R) • CharacterModule.dual (rightAction M i p a) g
  rw [map_add, smul_add]

/-- The dual left action is linear in the character variable. -/
theorem actionValue_smul_right (M : DifferentialGradedModule.{u, w} A)
    (i p : ℤ) (a : A.X i) (r : R) (f : CharacterModule (M.X (-p))) :
    actionValue M i p a (r • f) = r • actionValue M i p a f := by
  change (i.negOnePow : R) • CharacterModule.dual (rightAction M i p a) (r • f) =
    r • ((i.negOnePow : R) • CharacterModule.dual (rightAction M i p a) f)
  rw [map_smul, smul_smul]
  rw [mul_comm]
  simpa only [smul_smul]

/-- The dual left action by a fixed homogeneous algebra element. -/
@[stacks 0FQD "right-dual action map"]
def actionRight (M : DifferentialGradedModule.{u, w} A)
    (i p : ℤ) (a : A.X i) :
    CharacterModule (M.X (-p)) →ₗ[R] CharacterModule (M.X (-(i + p))) where
  toFun := actionValue M i p a
  map_add' := actionValue_add_right M i p a
  map_smul' := actionValue_smul_right M i p a

/-- The dual left action is additive in the algebra variable. -/
theorem actionRight_add (M : DifferentialGradedModule.{u, w} A)
    (i p : ℤ) (a b : A.X i) :
    actionRight M i p (a + b) = actionRight M i p a + actionRight M i p b := by
  apply LinearMap.ext
  intro f
  ext x
  change ((i.negOnePow : R) • CharacterModule.dual (rightAction M i p (a + b)) f) x =
    ((i.negOnePow : R) • CharacterModule.dual (rightAction M i p a) f +
      (i.negOnePow : R) • CharacterModule.dual (rightAction M i p b) f) x
  rw [show rightAction M i p (a + b) = rightAction M i p a + rightAction M i p b by
    apply LinearMap.ext; intro x
    simp only [rightAction, ModuleCat.castLinearMap_apply, LinearMap.add_apply, map_add]
    exact cast_add M.X (actionIndex i p) _ _]
  change f ((rightAction M i p a + rightAction M i p b) ((i.negOnePow : R) • x)) =
    f (rightAction M i p a ((i.negOnePow : R) • x)) +
      f (rightAction M i p b ((i.negOnePow : R) • x))
  rw [LinearMap.add_apply, map_add]

/-- The dual left action is linear in the algebra variable. -/
theorem actionRight_smul (M : DifferentialGradedModule.{u, w} A)
    (i p : ℤ) (r : R) (a : A.X i) :
    actionRight M i p (r • a) = r • actionRight M i p a := by
  apply LinearMap.ext
  intro f
  ext x
  change ((i.negOnePow : R) • CharacterModule.dual (rightAction M i p (r • a)) f) x =
    (r • ((i.negOnePow : R) • CharacterModule.dual (rightAction M i p a) f)) x
  rw [show rightAction M i p (r • a) = r • rightAction M i p a by
    apply LinearMap.ext; intro x
    simp only [rightAction, ModuleCat.castLinearMap_apply, LinearMap.smul_apply, map_smul]
    exact cast_smul M.X (actionIndex i p) r _]
  simp only [CharacterModule.smul_apply, CharacterModule.dual_apply]
  change f ((r • rightAction M i p a) ((i.negOnePow : R) • x)) =
    f (rightAction M i p a ((i.negOnePow : R) • r • x))
  rw [LinearMap.smul_apply]
  simp only [smul_smul]
  have hu := (rightAction M i p a).map_smul ((i.negOnePow : R) * r) x
  rw [hu]
  rw [(rightAction M i p a).map_smul (i.negOnePow : R) x]
  rw [smul_smul]
  rw [mul_comm]

/-- The homogeneous left action on the Pontryagin dual, with the Hom-complex sign `(-1)^i`
for the target degree-zero character module. -/
@[stacks 0FQD "right-dual homogeneous action"]
def action (M : DifferentialGradedModule.{u, w} A) (i p : ℤ) :
    A.X i →ₗ[R] CharacterModule (M.X (-p)) →ₗ[R]
      CharacterModule (M.X (-(i + p))) where
  toFun := actionRight M i p
  map_add' := actionRight_add M i p
  map_smul' := actionRight_smul M i p

end Pontryagin

/-- Section 22.19 (0FQD): the Pontryagin dual of a right differential graded `A`-module, as a
left differential graded `A`-module. -/
@[stacks 0FQD "Pontryagin dual of a right differential graded module"]
def pontryaginDual (M : DifferentialGradedModule.{u, w} A) :
    LeftDifferentialGradedModule.{u, w} A where
  X n := ModuleCat.of R (CharacterModule (M.X (-n)))
  d := Pontryagin.d M
  smul := Pontryagin.action M
  d_sq := sorry
  smul_one := sorry
  smul_mul := sorry
  comm_d := sorry

/-- The degree-`n` component of the Pontryagin dual is the character module of degree `-n`. -/
@[simp]
theorem pontryaginDual_X (M : DifferentialGradedModule.{u, w} A) (n : ℤ) :
    M.pontryaginDual.X n = ModuleCat.of R (CharacterModule (M.X (-n))) := rfl

/-- The differential on the right-to-left Pontryagin dual is the standard Hom differential. -/
@[simp]
theorem pontryaginDual_d (M : DifferentialGradedModule.{u, w} A) (n : ℤ) :
    M.pontryaginDual.d n = Pontryagin.d M n := rfl

/-- The induced left action uses the Hom-complex sign `(-1)^i` for the target degree-zero
character module. -/
@[simp]
theorem pontryaginDual_smul (M : DifferentialGradedModule.{u, w} A) (i p : ℤ) :
    M.pontryaginDual.smul i p = Pontryagin.action M i p := rfl

/-- A right-DG-module morphism induces a left-DG-module morphism on Pontryagin duals in the
reverse direction. -/
@[stacks 0FQD "map on right character duals"]
def pontryaginDualMap {M N : DifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    N.pontryaginDual ⟶ M.pontryaginDual where
  hom n := CharacterModule.dual (f.hom (-n))
  comm_d := sorry
  comm_smul := sorry

/-- The map on right-module Pontryagin duals is degreewise precomposition. -/
@[simp]
theorem pontryaginDualMap_hom {M N : DifferentialGradedModule.{u, w} A}
    (f : M ⟶ N) (n : ℤ) :
    (pontryaginDualMap f).hom n = CharacterModule.dual (f.hom (-n)) := rfl

/-- Pontryagin duality is a contravariant functor from right to left differential graded
modules. -/
@[stacks 0FQD "right-to-left Pontryagin duality functor"]
def pontryaginDualFunctor (A : CochainDGAlgebra.{u, v} R) :
    (DifferentialGradedModule.{u, w} A)ᵒᵖ ⥤
      LeftDifferentialGradedModule.{u, w} A where
  obj M := M.unop.pontryaginDual
  map f := pontryaginDualMap f.unop
  map_id := by
    intro X
    apply LeftDifferentialGradedModule.hom_ext
    intro n x
    rfl
  map_comp := by
    intro X Y Z f g
    apply LeftDifferentialGradedModule.hom_ext
    intro n x
    rfl

/-- A degreewise injective morphism becomes degreewise surjective after Pontryagin duality. -/
theorem pontryaginDualMap_surjective {M N : DifferentialGradedModule.{u, w} A}
    (f : M ⟶ N) (hf : ∀ n : ℤ, Function.Injective (f.hom n)) (n : ℤ) :
    Function.Surjective ((pontryaginDualMap f).hom n) := by
  change Function.Surjective (CharacterModule.dual (f.hom (-n)))
  exact CharacterModule.dual_surjective_of_injective (f.hom (-n)) (hf (-n))

/-- A degreewise surjective morphism becomes degreewise injective after Pontryagin duality. -/
theorem pontryaginDualMap_injective {M N : DifferentialGradedModule.{u, w} A}
    (f : M ⟶ N) (hf : ∀ n : ℤ, Function.Surjective (f.hom n)) (n : ℤ) :
    Function.Injective ((pontryaginDualMap f).hom n) := by
  change Function.Injective (CharacterModule.dual (f.hom (-n)))
  exact CharacterModule.dual_injective_of_surjective (f.hom (-n)) (hf (-n))

namespace Pontryagin

/-- Signed evaluation of a homogeneous element in its character double dual. -/
@[stacks 0FQD "double-dual evaluation value"]
def evaluationValue (M : DifferentialGradedModule.{u, w} A)
    (n : ℤ) (x : M.X n) : CharacterModule (M.pontryaginDual.X (-n)) where
  toFun f :=
    (cast
      (congrArg (fun Q : ModuleCat.{w} R ↦ (Q : Type w))
        (pontryaginDual_X M (-n))) f)
      (cast (congrArg (fun k : ℤ ↦ (M.X k : Type w)) (doubleDualIndex n).symm)
        ((n.negOnePow : R) • x))
  map_zero' := by rfl
  map_add' := by
    intro f g
    change
      ((cast (congrArg (fun Q : ModuleCat.{w} R ↦ (Q : Type w))
        (pontryaginDual_X M (-n))) f) +
        (cast (congrArg (fun Q : ModuleCat.{w} R ↦ (Q : Type w))
          (pontryaginDual_X M (-n))) g)) _ = _
    rfl

/-- Signed double-dual evaluation is additive in the original module element. -/
theorem evaluationValue_add (M : DifferentialGradedModule.{u, w} A)
    (n : ℤ) (x y : M.X n) :
    evaluationValue M n (x + y) = evaluationValue M n x + evaluationValue M n y := by
  ext f
  dsimp [evaluationValue]
  let f' := cast (congrArg (fun Q : ModuleCat.{w} R ↦ (Q : Type w))
    (pontryaginDual_X M (-n))) f
  change f' (cast (congrArg (fun k : ℤ ↦ (M.X k : Type w)) (doubleDualIndex n).symm)
      ((n.negOnePow : R) • (x + y))) =
    f' (cast (congrArg (fun k : ℤ ↦ (M.X k : Type w)) (doubleDualIndex n).symm)
      ((n.negOnePow : R) • x)) +
      f' (cast (congrArg (fun k : ℤ ↦ (M.X k : Type w)) (doubleDualIndex n).symm)
        ((n.negOnePow : R) • y))
  rw [smul_add, cast_add M.X (doubleDualIndex n).symm]
  exact f'.map_add _ _

/-- Signed double-dual evaluation is linear in the original module element. -/
theorem evaluationValue_smul (M : DifferentialGradedModule.{u, w} A)
    (n : ℤ) (r : R) (x : M.X n) :
    evaluationValue M n (r • x) = r • evaluationValue M n x := by
  ext f
  dsimp [evaluationValue]
  let f' := cast (congrArg (fun Q : ModuleCat.{w} R ↦ (Q : Type w))
    (pontryaginDual_X M (-n))) f
  change f' (cast (congrArg (fun k : ℤ ↦ (M.X k : Type w)) (doubleDualIndex n).symm)
      ((n.negOnePow : R) • (r • x))) =
    (r • f') (cast (congrArg (fun k : ℤ ↦ (M.X k : Type w)) (doubleDualIndex n).symm)
      ((n.negOnePow : R) • x))
  simp only [CharacterModule.smul_apply]
  rw [cast_smul M.X (doubleDualIndex n).symm]
  have hcast := cast_smul M.X (doubleDualIndex n).symm (n.negOnePow : R) x
  have hcastR := cast_smul M.X (doubleDualIndex n).symm r x
  rw [hcast, hcastR]
  congr 1
  simp only [smul_smul]
  rw [mul_comm]

/-- The degree-`n` linear map underlying double-dual evaluation. -/
@[stacks 0FQD "double-dual evaluation map"]
def evaluationHom (M : DifferentialGradedModule.{u, w} A) (n : ℤ) :
    M.X n →ₗ[R] CharacterModule (M.pontryaginDual.X (-n)) where
  toFun := evaluationValue M n
  map_add' := evaluationValue_add M n
  map_smul' := evaluationValue_smul M n

end Pontryagin

/-- Section 22.19 (0FQD): the signed evaluation morphism from a right DG module to its
Pontryagin double dual. -/
@[stacks 0FQD "Pontryagin double-dual evaluation"]
def pontryaginEvaluation (M : DifferentialGradedModule.{u, w} A) :
    M ⟶ LeftDifferentialGradedModule.pontryaginDual M.pontryaginDual where
  hom := Pontryagin.evaluationHom M
  comm_d := sorry
  comm_smul := sorry

/-- Pontryagin double-dual evaluation is degreewise injective. -/
@[stacks 0FQD "injectivity of double-dual evaluation"]
theorem pontryaginEvaluation_injective (M : DifferentialGradedModule.{u, w} A) (n : ℤ) :
    Function.Injective ((pontryaginEvaluation M).hom n) := sorry

/-- Pontryagin double-dual evaluation is a monomorphism of right DG modules. -/
@[stacks 0FQD "double-dual evaluation monomorphism"]
instance pontryaginEvaluationMono (M : DifferentialGradedModule.{u, w} A) :
    Mono (pontryaginEvaluation M) := sorry

end DifferentialGradedModule
