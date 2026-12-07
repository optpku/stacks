module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Determinant.Prod
public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of short exact sequences in `ModuleCat`

A splitting identifies the middle term with the concrete product of the two endpoints via the
shared `ShortComplex.Splitting.prodIso`.  The determinant comparison morphism is therefore
explicit: first apply the determinant product morphism, then transport the resulting determinant
along this product-to-middle isomorphism.  For a short exact sequence with projective target,
Mathlib's projective splitting supplies the splitting data.
@stack 0FJB
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct Module.Determinant

universe u v

namespace Module.Determinant

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- Moving a generator across an arbitrary exterior element applies the parity involution. -/
theorem mul_ι_eq_ι_mul_involute (a : ExteriorAlgebra R M) (m : M) :
    a * ExteriorAlgebra.ι R m =
      ExteriorAlgebra.ι R m * CliffordAlgebra.involute a := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r _
  | ι n =>
      rw [CliffordAlgebra.involute_ι, mul_neg]
      exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap n m)
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]

/-- The exterior socle is also annihilated by generators on the right. -/
theorem coe_mul_ι_eq_zero (x : det[R](M)) (m : M) :
    (x : ExteriorAlgebra R M) * ExteriorAlgebra.ι R m = 0 := by
  have hi (n : M) :
      ExteriorAlgebra.ι R n * CliffordAlgebra.involute (x : ExteriorAlgebra R M) = 0 := by
    have hx : ExteriorAlgebra.ι R n * (x : ExteriorAlgebra R M) = 0 :=
      (Submodule.mem_iInf _).mp x.property n
    have he := congrArg CliffordAlgebra.involute hx
    simpa only [map_mul, CliffordAlgebra.involute_ι, map_zero, neg_mul,
      neg_eq_zero] using he
  rw [mul_ι_eq_ι_mul_involute]
  exact hi m

end Module.Determinant

namespace ModuleCat.Determinant

variable (R : Type u) [CommRing R]
variable {S : ShortComplex (ModuleCat.{v} R)}

/-- A splitting changes an exterior element only by terms killed by the left determinant.
The extra factor `b` makes the multiplicative induction possible. -/
theorem wedge_eq_section_map (s : S.Splitting) (x : det[R](S.X₁))
    (a b : ExteriorAlgebra R S.X₂) :
    ExteriorAlgebra.map S.f.hom (x : ExteriorAlgebra R S.X₁) * b * a =
      ExteriorAlgebra.map S.f.hom (x : ExteriorAlgebra R S.X₁) * b *
        ExteriorAlgebra.map s.s.hom (ExteriorAlgebra.map S.g.hom a) := by
  induction a using ExteriorAlgebra.induction generalizing b with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι m =>
      have hm : S.f (s.r m) + s.s (S.g m) = m :=
        ConcreteCategory.congr_hom s.id m
      have hz : ExteriorAlgebra.map S.f.hom (x : ExteriorAlgebra R S.X₁) * b *
          ExteriorAlgebra.ι R (S.f (s.r m)) = 0 := by
        rw [mul_assoc, Module.Determinant.mul_ι_eq_ι_mul_involute, ← mul_assoc,
          ← ExteriorAlgebra.map_apply_ι, ← map_mul,
          Module.Determinant.coe_mul_ι_eq_zero, map_zero, zero_mul]
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      calc
        _ = ExteriorAlgebra.map S.f.hom (x : ExteriorAlgebra R S.X₁) * b *
            (ExteriorAlgebra.ι R (S.f (s.r m)) + ExteriorAlgebra.ι R (s.s (S.g m))) := by
          rw [← map_add, hm]
        _ = _ := by rw [mul_add, hz, zero_add]
  | mul a c ha hc =>
      calc
        _ = ExteriorAlgebra.map S.f.hom (x : ExteriorAlgebra R S.X₁) * (b * a) * c := by
          simp only [mul_assoc]
        _ = ExteriorAlgebra.map S.f.hom (x : ExteriorAlgebra R S.X₁) * (b * a) *
            ExteriorAlgebra.map s.s.hom (ExteriorAlgebra.map S.g.hom c) := hc (b * a)
        _ = (ExteriorAlgebra.map S.f.hom (x : ExteriorAlgebra R S.X₁) * b * a) *
            ExteriorAlgebra.map s.s.hom (ExteriorAlgebra.map S.g.hom c) := by
          simp only [mul_assoc]
        _ = _ := by rw [ha b, map_mul, map_mul, mul_assoc]
  | add a c ha hc => simp only [map_add, mul_add, ha, hc]

/-- The kernel of the exterior projection is annihilated by the left determinant. -/
theorem wedge_kernel_eq_zero (s : S.Splitting) (x : det[R](S.X₁))
    (a : ExteriorAlgebra R S.X₂) (ha : ExteriorAlgebra.map S.g.hom a = 0) :
    ExteriorAlgebra.map S.f.hom (x : ExteriorAlgebra R S.X₁) * a = 0 := by
  simpa only [mul_one, ha, map_zero, mul_zero] using wedge_eq_section_map R s x a 1

/-- Pointwise formula for the concrete product isomorphism of a splitting. -/
theorem splitting_prodIso_hom_apply (s : S.Splitting) (p : S.X₁ × S.X₃) :
    s.prodIso.hom p = S.f p.1 + s.s p.2 := by
  have h : s.prodIso.hom =
      ModuleCat.ofHom (LinearMap.fst R S.X₁ S.X₃) ≫ S.f +
        ModuleCat.ofHom (LinearMap.snd R S.X₁ S.X₃) ≫ s.s := by
    simp [CategoryTheory.ShortComplex.Splitting.prodIso,
      CategoryTheory.ShortComplex.Splitting.isoBinaryBiproduct,
      CategoryTheory.Limits.biprod.desc_eq, Preadditive.comp_add, ← Category.assoc]
  exact ConcreteCategory.congr_hom h p

/-- The determinant comparison morphism determined by a splitting. -/
@[stacks 0FJB "determinant morphism from a splitting"]
def splitHom (s : S.Splitting) :
    ModuleCat.TensorProduct.obj R (obj R S.X₁) (obj R S.X₃) ⟶ obj R S.X₂ :=
  prodHom R S.X₁ S.X₃ ≫ (mapIso R s.prodIso).hom

/-- After the determinant inclusion, the splitting comparison factors through the concrete
product determinant and the induced ambient exterior-algebra isomorphism. -/
@[reassoc, stacks 0FJB "ambient formula for the determinant morphism from a splitting"]
theorem splitHom_ι (s : S.Splitting) :
    splitHom R s ≫ ι R S.X₂ =
      prodHom R S.X₁ S.X₃ ≫ ι R (ModuleCat.of R (S.X₁ × S.X₃)) ≫
        (ambientIso R s.prodIso).hom := by
  rfl

/-- On a pure tensor, the determinant morphism of a splitting wedges the image from the left
term with the image under the chosen section of the right term. -/
@[simp, stacks 0FJB "pure tensor formula for a split determinant morphism"]
theorem ι_splitHom_tmul (s : S.Splitting)
    (x₁ : det[R](S.X₁)) (x₃ : det[R](S.X₃)) :
    ι R S.X₂ (splitHom R s (x₁ ⊗ₜ[R] x₃)) =
      ExteriorAlgebra.map S.f.hom (x₁ : ExteriorAlgebra R S.X₁) *
        ExteriorAlgebra.map s.s.hom (x₃ : ExteriorAlgebra R S.X₃) := by
  change ExteriorAlgebra.map s.prodIso.hom.hom
    (Module.Determinant.ι R (S.X₁ × S.X₃)
      (Module.Determinant.prodMap R S.X₁ S.X₃ (x₁ ⊗ₜ[R] x₃))) = _
  rw [Module.Determinant.ι_prodMap_tmul, map_mul]
  have hl : s.prodIso.hom.hom.comp (LinearMap.inl R S.X₁ S.X₃) = S.f.hom := by
    ext m
    change s.prodIso.hom (m, 0) = S.f m
    rw [splitting_prodIso_hom_apply]
    simp
  have hr : s.prodIso.hom.hom.comp (LinearMap.inr R S.X₁ S.X₃) = s.s.hom := by
    ext m
    change s.prodIso.hom (0, m) = s.s m
    rw [splitting_prodIso_hom_apply]
    simp
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hl, hr]

/-- The wedge formula for every exterior-algebra lift, for a specified splitting. -/
theorem ι_splitHom_tmul_of_lift (s : S.Splitting)
    (x₁ : det[R](S.X₁)) (x₃ : det[R](S.X₃)) (y : ExteriorAlgebra R S.X₂)
    (hy : ExteriorAlgebra.map S.g.hom y = (x₃ : ExteriorAlgebra R S.X₃)) :
    ι R S.X₂ (splitHom R s (x₁ ⊗ₜ[R] x₃)) =
      ExteriorAlgebra.map S.f.hom (x₁ : ExteriorAlgebra R S.X₁) * y := by
  rw [ι_splitHom_tmul]
  simpa only [mul_one, hy] using (wedge_eq_section_map R s x₁ y 1).symm

/-- The determinant morphism constructed from a splitting does not depend on the chosen
splitting. -/
@[stacks 0FJB "independence of the determinant morphism from a splitting"]
theorem splitHom_independent (s t : S.Splitting) :
    splitHom R s = splitHom R t := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x₁ x₃
  apply Subtype.ext
  have hy : ExteriorAlgebra.map S.g.hom
      (ExteriorAlgebra.map t.s.hom (x₃ : ExteriorAlgebra R S.X₃)) = x₃ := by
    have hg : S.g.hom.comp t.s.hom = LinearMap.id := congrArg ModuleCat.Hom.hom t.s_g
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hg,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  exact (ι_splitHom_tmul_of_lift R s x₁ x₃ _ hy).trans
    (ι_splitHom_tmul R t x₁ x₃).symm

/-- The determinant morphism of a splitting is an isomorphism, using the proved canonical product
equivalence and transport along the splitting isomorphism. -/
@[stacks 0FJB "split determinant morphism is an isomorphism"]
instance splitHom_isIso (s : S.Splitting)
    [Module.Finite R S.X₁] [Module.Projective R S.X₁]
    [Module.Finite R S.X₃] [Module.Projective R S.X₃] :
    IsIso (splitHom R s) := by
  unfold splitHom
  infer_instance

/-- The canonical forward determinant morphism of a short exact sequence with projective target,
constructed from Mathlib's projective splitting. -/
@[stacks 0FJB "determinant morphism of a short exact sequence"]
def exactHom (hS : S.ShortExact) [Projective S.X₃] :
    ModuleCat.TensorProduct.obj R (obj R S.X₁) (obj R S.X₃) ⟶ obj R S.X₂ :=
  splitHom R hS.splittingOfProjective

/-- The canonical short-exact determinant morphism agrees with the morphism from every chosen
splitting. -/
@[stacks 0FJB "split description of the short-exact determinant morphism"]
theorem exactHom_eq_splitHom (hS : S.ShortExact) (s : S.Splitting)
    [Projective S.X₃] :
    exactHom R hS = splitHom R s := by
  exact splitHom_independent R _ _

/-- Wedge-and-lift characterization of the determinant morphism of a short exact sequence: any
exterior-algebra lift of the right determinant element gives the same wedge with the left
determinant element. -/
@[stacks 0FJB "wedge and lift formula for a short-exact determinant morphism"]
theorem ι_exactHom_tmul_of_lift (hS : S.ShortExact)
    [Projective S.X₃]
    (x₁ : det[R](S.X₁)) (x₃ : det[R](S.X₃)) (y₃ : ExteriorAlgebra R S.X₂)
    (hy₃ : ExteriorAlgebra.map S.g.hom y₃ = (x₃ : ExteriorAlgebra R S.X₃)) :
    ι R S.X₂ (exactHom R hS (x₁ ⊗ₜ[R] x₃)) =
      ExteriorAlgebra.map S.f.hom (x₁ : ExteriorAlgebra R S.X₁) * y₃ := by
  exact ι_splitHom_tmul_of_lift R hS.splittingOfProjective x₁ x₃ y₃ hy₃

/-- The canonical determinant morphism of a short exact sequence is an isomorphism.  This is a
property statement: the inverse witness comes from the proved canonical product equivalence
transported along the genuine projective splitting isomorphism. -/
@[stacks 0FJB "short-exact determinant morphism is an isomorphism"]
instance exactHom_isIso (hS : S.ShortExact)
    [Module.Finite R S.X₁] [Module.Projective R S.X₁]
    [Module.Finite R S.X₃] [Module.Projective R S.X₃] :
    IsIso (exactHom R hS) := by
  unfold exactHom
  infer_instance

end ModuleCat.Determinant
