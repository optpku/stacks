module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic
public import Mathlib.CategoryTheory.Category.Cat

@[expose] public section

noncomputable section

open CategoryTheory DPPolynomial.DeRham
open scoped TensorProduct

universe u

namespace Connection.Adic

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} {δ : DividedPowers J} {p : ℕ}
variable {M N P Q : Type u} [AddCommGroup M] [Module (completedRingB B p) M]
variable [AddCommGroup N] [Module (completedRingB B p) N]
variable [AddCommGroup P] [Module (completedRingB B p) P]
variable [AddCommGroup Q] [Module (completedRingB B p) Q]

/-- A linear coefficient map induces a map on completed tensors with one-forms. -/
def tensorMap (f : M →ₗ[completedRingB B p] N) :=
  AdicCompletion.map (principalIdealB (completedRingB B p) p)
    (TensorProduct.map f
      (LinearMap.id : exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
        exteriorPower.completedForm B p (formB A B δ) 1))

/-- A horizontal morphism is a linear map commuting with the completed connections. -/
@[ext]
structure Hom (connM : Adic A B δ p M) (connN : Adic A B δ p N) where
  /-- The linear coefficient map. -/
  toLinearMap : M →ₗ[completedRingB B p] N
  /-- Horizontality of the coefficient map. -/
  commutes : ∀ m,
    connN.toAddMonoidHom (toLinearMap m) = tensorMap (δ := δ) toLinearMap (connM.toAddMonoidHom m)

namespace Hom

variable {connM : Adic A B δ p M} {connN : Adic A B δ p N}
variable {connP : Adic A B δ p P} {connQ : Adic A B δ p Q}

/-- Construct a horizontal morphism from a linear map and its commutation proof. -/
def of (f : M →ₗ[completedRingB B p] N)
    (hf : ∀ m, connN.toAddMonoidHom (f m) = tensorMap (δ := δ) f (connM.toAddMonoidHom m)) :
    Hom connM connN := ⟨f, hf⟩

/-- The identity coefficient map is horizontal. -/
theorem id_commutes (connM : Adic A B δ p M) (m : M) :
    connM.toAddMonoidHom m =
      tensorMap (δ := δ) (LinearMap.id : M →ₗ[completedRingB B p] M)
        (connM.toAddMonoidHom m) := by
  rw [tensorMap, TensorProduct.map_id, AdicCompletion.map_id]
  rfl

/-- The identity horizontal morphism. -/
def id (connM : Adic A B δ p M) : Hom connM connM :=
  of LinearMap.id (id_commutes connM)

/-- Composing horizontal coefficient maps gives a horizontal map. -/
theorem comp_commutes (f : Hom connM connN) (g : Hom connN connP) (m : M) :
    connP.toAddMonoidHom (g.toLinearMap (f.toLinearMap m)) =
      tensorMap (δ := δ) (g.toLinearMap.comp f.toLinearMap) (connM.toAddMonoidHom m) := by
  rw [g.commutes, f.commutes]
  simp only [tensorMap, AdicCompletion.map_comp_apply]
  rw [← TensorProduct.map_comp, LinearMap.id_comp]

/-- Composition of horizontal morphisms is composition of their coefficient maps. -/
def comp (f : Hom connM connN) (g : Hom connN connP) : Hom connM connP :=
  of (g.toLinearMap.comp f.toLinearMap) (comp_commutes f g)

/-- Composing the identity on the source leaves a horizontal map unchanged. -/
theorem id_comp (f : Hom connM connN) : comp (id connM) f = f := by
  apply Hom.ext
  rfl

/-- Composing the identity on the target leaves a horizontal map unchanged. -/
theorem comp_id (f : Hom connM connN) : comp f (id connN) = f := by
  apply Hom.ext
  rfl

/-- Composition of horizontal morphisms is associative. -/
theorem assoc (f : Hom connM connN) (g : Hom connN connP) (h : Hom connP connQ) :
    comp (comp f g) h = comp f (comp g h) := by
  apply Hom.ext
  rfl

end Hom

set_option backward.isDefEq.respectTransparency false in
/-- A coordinate functional contracts a tensor of coefficients and completed one-forms. -/
def contraction
    (coord : exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) :
    M ⊗[completedRingB B p] exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p] M :=
  TensorProduct.lift (((LinearMap.lsmul (completedRingB B p) M).comp coord).flip)

/-- The coordinate operator of a completed connection on a complete module. -/
def «partial» (conn : Adic A B δ p M)
    (hcomplete : IsAdicComplete (principalIdealB (completedRingB B p) p) M)
    (coord : exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) : M →+ M :=
  (LinearEquiv.ofBijective (AdicCompletion.of (principalIdealB (completedRingB B p) p) M)
      (AdicCompletion.of_bijective_iff.mpr hcomplete)).symm.toAddMonoidHom.comp
    ((AdicCompletion.map (principalIdealB (completedRingB B p) p)
      (contraction coord)).toAddMonoidHom.comp conn.toAddMonoidHom)

/-- Completing a coordinate operator recovers contraction of the completed connection. -/
theorem partial_apply (conn : Adic A B δ p M)
    (hcomplete : IsAdicComplete (principalIdealB (completedRingB B p) p) M)
    (coord : exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) (m : M) :
    AdicCompletion.of (principalIdealB (completedRingB B p) p) M
        («partial» conn hcomplete coord m) =
      AdicCompletion.map (principalIdealB (completedRingB B p) p)
        (contraction coord) (conn.toAddMonoidHom m) := by
  exact (LinearEquiv.ofBijective
    (AdicCompletion.of (principalIdealB (completedRingB B p) p) M)
    (AdicCompletion.of_bijective_iff.mpr hcomplete)).apply_symm_apply _

/-- Tensoring with coefficients preserves finite support modulo any ideal power.
The coefficient module need not be finitely generated. -/
theorem contraction_finiteSupport {ι : Type u}
    (coord : ι → exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) (n : ℕ)
    (hsupport : ∀ ω, Set.Finite {i : ι | coord i ω ∉
      principalIdealB (completedRingB B p) p ^ n •
        (⊤ : Submodule (completedRingB B p) (completedRingB B p))})
    (t : M ⊗[completedRingB B p] exteriorPower.completedForm B p (formB A B δ) 1) :
    Set.Finite {i : ι | contraction (M := M) (coord i) t ∉
      principalIdealB (completedRingB B p) p ^ n •
        (⊤ : Submodule (completedRingB B p) M)} := by
  induction t using TensorProduct.induction_on with
  | zero =>
    apply (Set.finite_empty : Set.Finite (∅ : Set ι)).subset
    intro i hi
    exact False.elim (hi (by rw [map_zero]; exact Submodule.zero_mem _))
  | tmul m ω =>
    apply (hsupport ω).subset
    intro i hi hmem
    apply hi
    have hmap : Submodule.map (LinearMap.toSpanSingleton (completedRingB B p) M m)
        (principalIdealB (completedRingB B p) p ^ n • ⊤) ≤
        principalIdealB (completedRingB B p) p ^ n • ⊤ := by
      rw [Submodule.map_smul'']
      exact smul_mono_right _ le_top
    exact hmap ⟨coord i ω, hmem, by rfl⟩
  | add x y hx hy =>
    apply (hx.union hy).subset
    intro i hi
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hi (by simpa only [map_add] using Submodule.add_mem _ h.1 h.2)

/-- Completing a tensor does not enlarge its coordinate support at a fixed
adic level: use a representative of that finite quotient, without choosing
representatives as part of the connection data. -/
theorem partial_finiteSupport {ι : Type u} (conn : Adic A B δ p M)
    (hcomplete : IsAdicComplete (principalIdealB (completedRingB B p) p) M)
    (coord : ι → exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) (n : ℕ)
    (hsupport : ∀ ω, Set.Finite {i : ι | coord i ω ∉
      principalIdealB (completedRingB B p) p ^ n •
        (⊤ : Submodule (completedRingB B p) (completedRingB B p))}) (m : M) :
    Set.Finite {i : ι | «partial» conn hcomplete (coord i) m ∉
      principalIdealB (completedRingB B p) p ^ n •
        (⊤ : Submodule (completedRingB B p) M)} := by
  obtain ⟨t, ht⟩ := Submodule.mkQ_surjective
    (principalIdealB (completedRingB B p) p ^ n •
      (⊤ : Submodule (completedRingB B p)
        (M ⊗[completedRingB B p] exteriorPower.completedForm B p (formB A B δ) 1)))
    (AdicCompletion.eval (principalIdealB (completedRingB B p) p) _ n
      (conn.toAddMonoidHom m))
  apply (contraction_finiteSupport (M := M) coord n hsupport t).subset
  intro i hi hmem
  apply hi
  apply (Submodule.Quotient.mk_eq_zero _).mp
  have heq := congrArg
    ((contraction (M := M) (coord i)).reduceModIdeal
      (principalIdealB (completedRingB B p) p ^ n)) ht
  have hpartial := congrArg
    (AdicCompletion.eval (principalIdealB (completedRingB B p) p) M n)
    (partial_apply conn hcomplete (coord i) m)
  rw [AdicCompletion.eval_of] at hpartial
  change _ = (contraction (M := M) (coord i)).reduceModIdeal
    (principalIdealB (completedRingB B p) p ^ n)
      (AdicCompletion.eval (principalIdealB (completedRingB B p) p) _ n
        (conn.toAddMonoidHom m)) at hpartial
  rw [← heq] at hpartial
  exact hpartial.trans ((Submodule.Quotient.mk_eq_zero _).mpr hmem)

/-- Coordinatewise topological quasi-nilpotence means that the iterates of each coordinate
operator vanish modulo `p` for all but finitely many iteration counts, for each element. -/
def IsTopologicallyQuasiNilpotent {ι : Type u} (conn : Adic A B δ p M)
    (hcomplete : IsAdicComplete (principalIdealB (completedRingB B p) p) M)
    (coord : ι → exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) : Prop :=
  ∀ (m : M) (i : ι), Set.Finite {k : ℕ |
    («partial» conn hcomplete (coord i))^[k] m ∉
      (principalIdealB (completedRingB B p) p • (⊤ : Submodule (completedRingB B p) M))}

/-- Every additive operator preserves multiples of the integer `p`. No linearity
of a coordinate operator over the completed envelope is needed here. -/
theorem map_mem_principal_nat_smul (f : M →+ M) {m : M}
    (hm : m ∈ principalIdealB (completedRingB B p) p •
      (⊤ : Submodule (completedRingB B p) M)) :
    f m ∈ principalIdealB (completedRingB B p) p •
      (⊤ : Submodule (completedRingB B p) M) := by
  change m ∈ Ideal.span {(p : completedRingB B p)} •
    (⊤ : Submodule (completedRingB B p) M) at hm
  change f m ∈ Ideal.span {(p : completedRingB B p)} •
    (⊤ : Submodule (completedRingB B p) M)
  rw [Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hm ⊢
  obtain ⟨x, _, rfl⟩ := hm
  refine ⟨f x, Submodule.mem_top, ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul] using (map_nsmul f p x).symm

/-- Coordinatewise quasi-nilpotence and finite support of the first derivative
modulo `p` imply the joint finiteness in Stacks 07JE. Iteration counts must be
positive: the zeroth iterate is `m` for every index. -/
theorem IsTopologicallyQuasiNilpotent.finite_positiveIterates {ι : Type u}
    {conn : Adic A B δ p M}
    {hcomplete : IsAdicComplete (principalIdealB (completedRingB B p) p) M}
    {coord : ι → exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p}
    (hqn : IsTopologicallyQuasiNilpotent conn hcomplete coord)
    (hsupport : ∀ m : M, Set.Finite {i : ι |
      «partial» conn hcomplete (coord i) m ∉
        principalIdealB (completedRingB B p) p • (⊤ : Submodule (completedRingB B p) M)})
    (m : M) :
    Set.Finite {ik : ι × ℕ | 0 < ik.2 ∧
      («partial» conn hcomplete (coord ik.1))^[ik.2] m ∉
        principalIdealB (completedRingB B p) p • (⊤ : Submodule (completedRingB B p) M)} := by
  let S := principalIdealB (completedRingB B p) p • (⊤ : Submodule (completedRingB B p) M)
  let θ := fun i ↦ «partial» conn hcomplete (coord i)
  have hfinite := (hsupport m).biUnion
    (fun i _ ↦ (hqn m i).image (fun k ↦ (i, k)))
  apply hfinite.subset
  rintro ⟨i, k⟩ ⟨hk, hkm⟩
  have hi : θ i m ∉ S := by
    intro him
    have hmem : ∀ n : ℕ, (θ i)^[n + 1] m ∈ S := by
      intro n
      induction n with
      | zero => exact him
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact map_mem_principal_nat_smul (θ i) ih
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    exact hkm (hmem n)
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi,
    Set.mem_image_of_mem (fun k ↦ (i, k)) hkm⟩⟩

/-- The category of complete integrable connections that are topologically quasi-nilpotent
in the specified coordinates; morphisms are horizontal linear maps. -/
def quasiNilpotentCategory {ι : Type u}
    (coord : ι → exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) : Cat :=
  ⟨(Σ M : ModuleCat.{u} (completedRingB B p),
      {conn : Adic A B δ p M // ∃ hcomplete : IsAdicComplete (principalIdealB (completedRingB B p) p) M,
        IsIntegrable A B δ p conn ∧ IsTopologicallyQuasiNilpotent conn hcomplete coord}),
    { Hom := fun M N ↦ Hom M.2.val N.2.val
      id := fun M ↦ Hom.id M.2.val
      comp := fun f g ↦ Hom.comp f g
      id_comp := Hom.id_comp
      comp_id := Hom.comp_id
      assoc := Hom.assoc }⟩

/-- Objects in the quasi-nilpotent connection category have complete coefficient modules,
satisfy the Leibniz identity, have zero curvature, and have coordinatewise nilpotent iterates
modulo `p`. -/
theorem quasiNilpotentCategory_spec {ι : Type u}
    (coord : ι → exteriorPower.completedForm B p (formB A B δ) 1 →ₗ[completedRingB B p]
      completedRingB B p) (V : quasiNilpotentCategory coord) :
    ∃ hcomplete : IsAdicComplete (principalIdealB (completedRingB B p) p) V.1,
      (∀ (r : completedRingB B p) (m : V.1),
        V.2.val.toAddMonoidHom (r • m) = r • V.2.val.toAddMonoidHom m +
          AdicCompletion.of (principalIdealB (completedRingB B p) p) _
            (m ⊗ₜ[completedRingB B p] completedDerivation A B δ p r)) ∧
      IsIntegrable A B δ p V.2.val ∧
      IsTopologicallyQuasiNilpotent V.2.val hcomplete coord := by
  obtain ⟨hcomplete, hintegrable, hqn⟩ := V.2.property
  exact ⟨hcomplete, V.2.val.leibniz, hintegrable, hqn⟩

end Connection.Adic
