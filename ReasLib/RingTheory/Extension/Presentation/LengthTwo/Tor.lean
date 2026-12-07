module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Exact.Basic
public import ReasLib.RingTheory.Extension.Presentation.LengthTwo.Terms
public import ReasLib.RingTheory.Ideal.Tensor.MultiplicationKernel

/-!
# Tensor kernels of length-two polynomial presentations

The exterior, conormal, and degeneracy summands give explicit tensor maps.
The difference of the two faces has a canonical module cokernel and a
right-exact conormal exterior comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Algebra Ideal MvPolynomial
open scoped TensorProduct

noncomputable section

universe u

namespace Algebra.Presentation.LengthTwo

variable {A B ι σ : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The augmentation of the degree-one polynomial ring obtained from the zero face. -/
def term1AlgHom (P : Presentation A B ι σ) : term1 P →ₐ[A] B :=
  (aeval P.val).comp (faceZero P)

/-- The degree-one augmentation is surjective. -/
theorem term1AlgHom_surjective (P : Presentation A B ι σ) :
    Function.Surjective (term1AlgHom P) := by
  intro b
  obtain ⟨p, hp⟩ := P.algebraMap_surjective b
  refine ⟨degeneracyZero P p, ?_⟩
  change aeval P.val (faceZero P (degeneracyZero P p)) = b
  have h := AlgHom.congr_fun (faceZero_comp_degeneracyZero P) p
  have h' : faceZero P (degeneracyZero P p) = p := by
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using h
  rw [h']
  rw [← P.algebraMap_apply]
  exact hp

/-- The ideal of the degree-one augmentation. -/
def term1Ker (P : Presentation A B ι σ) : Ideal (term1 P) :=
  RingHom.ker (term1AlgHom P).toRingHom

/-- The degree-one multiplication kernel as a module over the presented algebra. -/
def term1MulKerModuleCat (P : Presentation A B ι σ) : ModuleCat.{u} B :=
  mulKerModuleCat (term1AlgHom P).toRingHom (term1AlgHom_surjective P)

/-- The degree-zero multiplication kernel as a module over the presented algebra. -/
def term0MulKerModuleCat (P : Presentation A B ι σ) : ModuleCat.{u} B :=
  (ModuleCat.restrictScalars P.quotientEquiv.symm.toRingHom).obj
    (mulKerQuotientModuleCat P.ker)

/-- The conormal module with scalars transported along the presentation quotient equivalence. -/
def kerCotangentModuleCat (P : Presentation A B ι σ) : ModuleCat.{u} B :=
  (ModuleCat.restrictScalars P.quotientEquiv.symm.toRingHom).obj
    (ModuleCat.of (P.Ring ⧸ P.ker) P.ker.Cotangent)

/-- Each new polynomial generator belongs to the degree-one augmentation ideal. -/
theorem x_mem_term1Ker (P : Presentation A B ι σ) (t : σ) :
    x P t ∈ term1Ker P := by
  change term1AlgHom P (x P t) = 0
  change aeval P.val (faceZero P (x P t)) = 0
  rw [faceZero_x]
  simp

/-- A new polynomial generator as an element of the augmentation ideal. -/
def xKer (P : Presentation A B ι σ) (t : σ) : term1Ker P :=
  ⟨x P t, x_mem_term1Ker P t⟩

/-- The underlying polynomial of the kernel generator is the designated indeterminate. -/
theorem xKer_coe (P : Presentation A B ι σ) (t : σ) :
    (xKer P t : term1 P) = x P t := rfl

/-- The degeneracy preserves augmentation ideals. -/
theorem degeneracyZero_mem_term1Ker (P : Presentation A B ι σ) {f : P.Ring}
    (hf : f ∈ P.ker) : degeneracyZero P f ∈ term1Ker P := by
  change term1AlgHom P (degeneracyZero P f) = 0
  have h := AlgHom.congr_fun (faceZero_comp_degeneracyZero P) f
  have h' : faceZero P (degeneracyZero P f) = f := by
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using h
  rw [term1AlgHom, AlgHom.comp_apply, h']
  rw [P.ker_eq_ker_aeval_val] at hf
  exact RingHom.mem_ker.mp hf

/-- The additive restriction of the degeneracy to augmentation ideals. -/
def degeneracyZero_mapKer (P : Presentation A B ι σ) : P.ker →+ term1Ker P :=
  AddMonoidHom.codRestrict
    ((degeneracyZero P).toRingHom.toAddMonoidHom.comp
      (Submodule.subtype P.ker).toAddMonoidHom)
    (term1Ker P) (fun f => degeneracyZero_mem_term1Ker P f.2)

/-- The zero face preserves augmentation ideals. -/
theorem faceZero_mem_ker (P : Presentation A B ι σ) {p : term1 P}
    (hp : p ∈ term1Ker P) : faceZero P p ∈ P.ker := by
  rw [P.ker_eq_ker_aeval_val, RingHom.mem_ker]
  change (term1AlgHom P).toRingHom p = 0 at hp
  simpa [term1AlgHom] using hp

/-- The one face preserves augmentation ideals. -/
theorem faceOne_mem_ker (P : Presentation A B ι σ) {p : term1 P}
    (hp : p ∈ term1Ker P) : faceOne P p ∈ P.ker := by
  rw [P.ker_eq_ker_aeval_val, RingHom.mem_ker]
  rw [← toProd_comp_aeval P p]
  change (term1AlgHom P).toRingHom p = 0 at hp
  simpa [term1AlgHom] using hp

/-- A defining relation as an element of the presentation ideal. -/
def relationKer (P : Presentation A B ι σ) (t : σ) : P.ker :=
  ⟨P.relation t, P.relation_mem_ker t⟩

/-- Weighted alternating generator tensors are additive in each family. -/
theorem wedgeInclAlternating_map_update_add (P : Presentation A B ι σ)
    [DecidableEq (Fin 2)] (v : Fin 2 → σ →₀ B) (i : Fin 2) (a b : σ →₀ B) :
    let pair := fun v : Fin 2 → σ →₀ B =>
      (v 0).sum fun t a => (v 1).sum fun t' b =>
        HSMul.hSMul (β := term1MulKerModuleCat P) (γ := term1MulKerModuleCat P)
          (a * b) (alternTmul (xKer P t) (xKer P t'))
    pair (Function.update v i (a + b)) =
      pair (Function.update v i a) + pair (Function.update v i b) := by
  classical
  dsimp only
  fin_cases i <;>
    simp [Function.update, Finsupp.sum_add_index', add_mul, mul_add, add_smul]

/-- Weighted alternating generator tensors are linear over the presented algebra. -/
theorem wedgeInclAlternating_map_update_smul (P : Presentation A B ι σ)
    [DecidableEq (Fin 2)] (v : Fin 2 → σ →₀ B) (i : Fin 2) (r : B) (a : σ →₀ B) :
    let pair := fun v : Fin 2 → σ →₀ B =>
      (v 0).sum fun t a => (v 1).sum fun t' b =>
        HSMul.hSMul (β := term1MulKerModuleCat P) (γ := term1MulKerModuleCat P)
          (a * b) (alternTmul (xKer P t) (xKer P t'))
    pair (Function.update v i (r • a)) = r • pair (Function.update v i a) := by
  classical
  dsimp only
  fin_cases i <;>
    simp [Function.update, Finsupp.sum_smul_index, ← mul_smul,
      mul_assoc, mul_left_comm, Finsupp.smul_sum]

/-- Weighted alternating generator tensors vanish on repeated arguments. -/
theorem wedgeInclAlternating_map_eq_zero_of_eq (P : Presentation A B ι σ)
    (v : Fin 2 → σ →₀ B) (i j : Fin 2) (h : v i = v j) (hij : i ≠ j) :
    (v 0).sum (fun t a => (v 1).sum fun t' b =>
      HSMul.hSMul (β := term1MulKerModuleCat P) (γ := term1MulKerModuleCat P)
        (a * b) (alternTmul (xKer P t) (xKer P t'))) = 0 := by
  classical
  have h01 : v 0 = v 1 := by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [← h01]
  simp only [Finsupp.sum]
  erw [← Finset.sum_product']
  apply Finset.sum_involution (fun p _ => Prod.swap p)
  · intro p _
    dsimp only [Prod.swap]
    rw [mul_comm ((v 0) p.2) ((v 0) p.1), ← smul_add]
    have hs : alternTmul (xKer P p.1) (xKer P p.2) +
        alternTmul (xKer P p.2) (xKer P p.1) = 0 := by
      apply Subtype.ext
      change (_ - _) + (_ - _) = 0
      abel
    erw [hs]
    exact (term1MulKerModuleCat P).isModule.toDistribMulAction.smul_zero _
  · intro p _ hp heq
    apply hp
    have he : p.1 = p.2 := congrArg Prod.snd heq
    have hz : alternTmul (xKer P p.2) (xKer P p.2) = 0 := by
      apply Subtype.ext
      exact sub_self _
    erw [he, hz]
    exact (term1MulKerModuleCat P).isModule.toDistribMulAction.smul_zero _
  · intro p hp
    exact Finset.mem_product.mpr (Finset.mem_product.mp hp).symm
  · intro p _
    exact Prod.swap_swap p

/-- The alternating sum of tensors of new generators, weighted by two finitely supported families. -/
def wedgeInclAlternating (P : Presentation A B ι σ) :
    (σ →₀ B) [⋀^Fin 2]→ₗ[B] term1MulKerModuleCat P where
  toFun v := (v 0).sum fun t a => (v 1).sum fun t' b =>
    HSMul.hSMul (β := term1MulKerModuleCat P) (γ := term1MulKerModuleCat P)
      (a * b) (alternTmul (xKer P t) (xKer P t'))
  map_update_add' := wedgeInclAlternating_map_update_add P
  map_update_smul' := wedgeInclAlternating_map_update_smul P
  map_eq_zero_of_eq' := wedgeInclAlternating_map_eq_zero_of_eq P

/-- The linear exterior summand map into the degree-one multiplication kernel. -/
def wedgeIncl (P : Presentation A B ι σ) :
    ⋀[B]^2 (σ →₀ B) →ₗ[B] term1MulKerModuleCat P :=
  exteriorPower.alternatingMapLinearEquiv (wedgeInclAlternating P)

/-- The exterior summand sends an ordered basis wedge to its ordered alternating tensor. -/
theorem wedgeIncl_apply (P : Presentation A B ι σ) (t t' : σ) :
    wedgeIncl P (exteriorPower.ιMulti B 2 fun i =>
      Finsupp.single (if i = 0 then t else t') (1 : B)) =
      alternTmul (xKer P t) (xKer P t') := by
  classical
  rw [wedgeIncl, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp [wedgeInclAlternating]
  rfl

/-- The mixed alternating tensor is additive in its degree-zero ideal argument. -/
theorem mixedInclSingle_map_add (P : Presentation A B ι σ) (t : σ) (f g : P.ker) :
    alternTmul (xKer P t) (degeneracyZero_mapKer P (f + g)) =
      alternTmul (xKer P t) (degeneracyZero_mapKer P f) +
        alternTmul (xKer P t) (degeneracyZero_mapKer P g) := by
  apply Subtype.ext
  change _ = (alternTmul (xKer P t) (degeneracyZero_mapKer P f) :
      term1Ker P ⊗[term1 P] term1Ker P) +
    (alternTmul (xKer P t) (degeneracyZero_mapKer P g) :
      term1Ker P ⊗[term1 P] term1Ker P)
  simp only [alternTmul_coe]
  rw [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel_nf

/-- The mixed tensor of a new generator and a degenerate ideal element. -/
def mixedInclSingle (P : Presentation A B ι σ) (t : σ) :
    P.ker →+ term1MulKerModuleCat P :=
  AddMonoidHom.mk' (fun f => alternTmul (xKer P t) (degeneracyZero_mapKer P f))
    (mixedInclSingle_map_add P t)

/-- The mixed tensor vanishes on the square of the presentation ideal. -/
theorem mixedInclSingle_vanishes_sq (P : Presentation A B ι σ) (t : σ) (f : P.ker)
    (hf : (f : P.Ring) ∈ P.ker ^ 2) : mixedInclSingle P t f = 0 := by
  have hf' : f ∈ P.ker • (⊤ : Submodule P.Ring P.ker) :=
    (Submodule.Quotient.mk_eq_zero _).mp ((P.ker.toCotangent_eq_zero f).mpr hf)
  refine Submodule.smul_induction_on hf' ?_ ?_
  · intro r hr g _
    have hs : mixedInclSingle P t (r • g) =
        (degeneracyZero P r) • alternTmul (xKer P t) (degeneracyZero_mapKer P g) := by
      apply Subtype.ext
      change (xKer P t) ⊗ₜ[term1 P] (degeneracyZero_mapKer P (r • g)) -
          (degeneracyZero_mapKer P (r • g)) ⊗ₜ[term1 P] (xKer P t) =
        (degeneracyZero P r) • ((xKer P t) ⊗ₜ[term1 P] (degeneracyZero_mapKer P g) -
          (degeneracyZero_mapKer P g) ⊗ₜ[term1 P] (xKer P t))
      have hg : degeneracyZero_mapKer P (r • g) =
          (degeneracyZero P r) • degeneracyZero_mapKer P g :=
        Subtype.ext (map_mul (degeneracyZero P) r g)
      rw [hg]
      simp [← TensorProduct.smul_tmul', smul_sub]
    rw [hs]
    exact mulKer_isTorsionBySet (term1Ker P)
      (x := alternTmul (xKer P t) (degeneracyZero_mapKer P g))
      (a := ⟨degeneracyZero P r, degeneracyZero_mem_term1Ker P hr⟩)
  · intro f g hf hg
    rw [map_add, hf, hg, add_zero]

/-- The mixed tensor map descended to the conormal module. -/
def mixedInclSingleCotangent (P : Presentation A B ι σ) (t : σ) :
    kerCotangentModuleCat P →+ term1MulKerModuleCat P :=
  QuotientAddGroup.lift (P.ker • (⊤ : Submodule P.Ring P.ker)).toAddSubgroup
    (mixedInclSingle P t) (by
      intro f hf
      apply mixedInclSingle_vanishes_sq P t f
      apply (P.ker.toCotangent_eq_zero f).mp
      exact (Submodule.Quotient.mk_eq_zero _).2 hf)

/-- The sum of the mixed conormal inclusions indexed by the new generators. -/
def mixedIncl (P : Presentation A B ι σ) :
    (σ →₀ kerCotangentModuleCat P) →+ term1MulKerModuleCat P :=
  Finsupp.liftAddHom (mixedInclSingleCotangent P)

/-- The mixed conormal inclusion has the specified alternating tensor on every representative. -/
theorem mixedIncl_apply (P : Presentation A B ι σ) (t : σ) (f : P.ker) :
    mixedIncl P (Finsupp.single t (P.ker.toCotangent f)) =
      alternTmul (xKer P t) (degeneracyZero_mapKer P f) := by
  simp only [mixedIncl, Finsupp.liftAddHom_apply, Finsupp.sum_single_index,
    map_zero]
  rfl

/-- Representatives in the square of the presentation ideal have zero mixed image. -/
theorem mixedIncl_apply_eq_zero_of_mem_sq (P : Presentation A B ι σ) (t : σ) (f : P.ker)
    (hf : (f : P.Ring) ∈ P.ker ^ 2) :
    mixedIncl P (Finsupp.single t (P.ker.toCotangent f)) = 0 := by
  rw [mixedIncl_apply]
  exact mixedInclSingle_vanishes_sq P t f hf

/-- The multiplication-kernel map induced by the polynomial degeneracy. -/
def degeneracyIncl (P : Presentation A B ι σ) :
    term0MulKerModuleCat P →+ term1MulKerModuleCat P :=
  mulKerMap (degeneracyZero P).toRingHom (fun _ hf => degeneracyZero_mem_term1Ker P hf)

/-- The product of exterior, conormal, and degree-zero tensor-kernel factors. -/
def torTwoTerm1SourceModuleCat (P : Presentation A B ι σ) : ModuleCat.{u} B :=
  ModuleCat.of B ((⋀[B]^2 (σ →₀ B)) ×
    (σ →₀ kerCotangentModuleCat P) × term0MulKerModuleCat P)

/-- The sum of the exterior, mixed, and degeneracy tensor maps. -/
def torTwoTerm1Coprod (P : Presentation A B ι σ) :
    torTwoTerm1SourceModuleCat P →+ term1MulKerModuleCat P :=
  (wedgeIncl P).toAddMonoidHom.coprod ((mixedIncl P).coprod (degeneracyIncl P))

/-- The sum of the three tensor inclusions is linear over the presented algebra. -/
theorem torTwoTerm1Coprod_map_smul (P : Presentation A B ι σ) (r : B)
    (x : torTwoTerm1SourceModuleCat P) :
    torTwoTerm1Coprod P (r • x) = r • torTwoTerm1Coprod P x := by
  classical
  letI : Module (term1 P) (term1MulKerModuleCat P) :=
    inferInstanceAs (Module (term1 P) (mulKer (term1Ker P)))
  letI : Module (term1 P ⧸ RingHom.ker (term1AlgHom P).toRingHom)
      (term1MulKerModuleCat P) :=
    (mulKerQuotientModuleCat (RingHom.ker (term1AlgHom P).toRingHom)).isModule
  letI : Module P.Ring (term0MulKerModuleCat P) :=
    inferInstanceAs (Module P.Ring (mulKer P.ker))
  letI : Module (P.Ring ⧸ P.ker) (term0MulKerModuleCat P) :=
    (mulKerQuotientModuleCat P.ker).isModule
  obtain ⟨a, rfl⟩ := P.algebraMap_surjective r
  have hz : faceZero P (degeneracyZero P a) = a :=
    AlgHom.congr_fun (faceZero_comp_degeneracyZero P) a
  have haug : term1AlgHom P (degeneracyZero P a) = algebraMap P.Ring B a := by
    change aeval P.val (faceZero P (degeneracyZero P a)) = _
    rw [hz, ← P.algebraMap_apply]
  have hs (y : term1MulKerModuleCat P) :
      (algebraMap P.Ring B a) • y =
        (degeneracyZero P a) • (y : mulKer (term1Ker P)) := by
    change ((term1AlgHom P).toRingHom.quotientKerEquivOfSurjective
      (term1AlgHom_surjective P)).symm (algebraMap P.Ring B a) •
        (y : mulKerQuotientModuleCat (term1Ker P)) = _
    rw [← haug]
    erw [RingHom.quotientKerEquivOfSurjective_symm_apply
      (f := (term1AlgHom P).toRingHom) (term1AlgHom_surjective P)]
    rfl
  have ht (y : term0MulKerModuleCat P) : (algebraMap P.Ring B a) • y = a • (y : mulKer P.ker) := by
    change P.quotientEquiv.symm (algebraMap P.Ring B a) •
      (y : mulKerQuotientModuleCat P.ker) = _
    rw [← P.quotientEquiv_mk, AlgEquiv.symm_apply_apply]
    rfl
  have hc (f : P.ker) :
      HSMul.hSMul (β := kerCotangentModuleCat P) (γ := kerCotangentModuleCat P)
        (algebraMap P.Ring B a) (P.ker.toCotangent f) = P.ker.toCotangent (a • f) := by
    change P.quotientEquiv.symm (algebraMap P.Ring B a) • P.ker.toCotangent f = _
    rw [← P.quotientEquiv_mk, AlgEquiv.symm_apply_apply]
    rfl
  have hm (m : σ →₀ kerCotangentModuleCat P) :
      mixedIncl P ((algebraMap P.Ring B a) • m) =
        (algebraMap P.Ring B a) • mixedIncl P m := by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m n hm hn => simp only [smul_add, map_add, hm, hn]
    | single t c =>
      obtain ⟨f, rfl⟩ := P.ker.toCotangent_surjective c
      rw [Finsupp.smul_single, hc, mixedIncl_apply, mixedIncl_apply, hs]
      have hg : degeneracyZero_mapKer P (a • f) =
          (degeneracyZero P a) • degeneracyZero_mapKer P f :=
        Subtype.ext (map_mul (degeneracyZero P) a f)
      rw [hg]
      apply Subtype.ext
      change (xKer P t) ⊗ₜ[term1 P] ((degeneracyZero P a) • degeneracyZero_mapKer P f) -
          ((degeneracyZero P a) • degeneracyZero_mapKer P f) ⊗ₜ[term1 P] (xKer P t) =
        (degeneracyZero P a) • ((xKer P t) ⊗ₜ[term1 P] degeneracyZero_mapKer P f -
          degeneracyZero_mapKer P f ⊗ₜ[term1 P] (xKer P t))
      simp [← TensorProduct.smul_tmul', smul_sub]
  have hd (y : term0MulKerModuleCat P) :
      degeneracyIncl P ((algebraMap P.Ring B a) • y) =
        (algebraMap P.Ring B a) • degeneracyIncl P y := by
    rw [ht, hs]
    apply Subtype.ext
    exact (_root_.TensorProduct.map
      ((degeneracyZero P).toRingHom.toSemilinearMap.restrict
        (fun _ h => degeneracyZero_mem_term1Ker P h))
      ((degeneracyZero P).toRingHom.toSemilinearMap.restrict
        (fun _ h => degeneracyZero_mem_term1Ker P h))).map_smulₛₗ a y.1
  rcases x with ⟨w, m, z⟩
  change wedgeIncl P ((algebraMap P.Ring B a) • w) +
      (mixedIncl P ((algebraMap P.Ring B a) • m) +
        degeneracyIncl P ((algebraMap P.Ring B a) • z)) =
    (algebraMap P.Ring B a) • (wedgeIncl P w + (mixedIncl P m + degeneracyIncl P z))
  rw [map_smul, hm, hd, smul_add, smul_add]

/-- The linear sum of the exterior, mixed, and degeneracy tensor maps. -/
def torTwoTerm1CoprodLM (P : Presentation A B ι σ) :
    torTwoTerm1SourceModuleCat P →ₗ[B] term1MulKerModuleCat P where
  toFun := torTwoTerm1Coprod P
  map_add' := (torTwoTerm1Coprod P).map_add
  map_smul' := torTwoTerm1Coprod_map_smul P

/-- The specified three-summand linear tensor map is bijective. -/
theorem torTwoTerm1Coprod_bijective (P : Presentation A B ι σ) :
    Function.Bijective (torTwoTerm1CoprodLM P) := sorry

/-- The multiplication-kernel map induced by the zero face. -/
def faceZeroMulKer (P : Presentation A B ι σ) :
    term1MulKerModuleCat P →+ term0MulKerModuleCat P :=
  mulKerMap (faceZero P).toRingHom (fun _ hp => faceZero_mem_ker P hp)

/-- The multiplication-kernel map induced by the one face. -/
def faceOneMulKer (P : Presentation A B ι σ) :
    term1MulKerModuleCat P →+ term0MulKerModuleCat P :=
  mulKerMap (faceOne P).toRingHom (fun _ hp => faceOne_mem_ker P hp)

/-- The difference of the zero and one faces on multiplication kernels. -/
def faceSub (P : Presentation A B ι σ) :
    term1MulKerModuleCat P →+ term0MulKerModuleCat P :=
  faceZeroMulKer P - faceOneMulKer P

/-- The face difference vanishes on the degeneracy summand. -/
theorem faceSub_degeneracyIncl (P : Presentation A B ι σ) :
    (faceSub P).comp (degeneracyIncl P) = 0 := by
  have hface (f : term1 P →ₐ[A] P.Ring)
      (hf : f.comp (degeneracyZero P) = AlgHom.id A P.Ring)
      (hk : term1Ker P ≤ Ideal.comap f.toRingHom P.ker)
      (y : P.ker ⊗[P.Ring] P.ker) :
      _root_.TensorProduct.map (f.toRingHom.toSemilinearMap.restrict hk)
        (f.toRingHom.toSemilinearMap.restrict hk)
        (_root_.TensorProduct.map
          ((degeneracyZero P).toRingHom.toSemilinearMap.restrict
            (fun _ h => degeneracyZero_mem_term1Ker P h))
          ((degeneracyZero P).toRingHom.toSemilinearMap.restrict
            (fun _ h => degeneracyZero_mem_term1Ker P h)) y) = y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [_root_.TensorProduct.map_tmul]
      congr 1 <;> apply Subtype.ext
      · exact AlgHom.congr_fun hf a
      · exact AlgHom.congr_fun hf b
    | add y z hy hz => simp only [map_add, hy, hz]
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  change _ - _ = (0 : P.ker ⊗[P.Ring] P.ker)
  rw [show (faceZeroMulKer P (degeneracyIncl P x)).1 = x.1 from
    hface (faceZero P) (faceZero_comp_degeneracyZero P)
      (fun _ h => faceZero_mem_ker P h) x.1]
  rw [show (faceOneMulKer P (degeneracyIncl P x)).1 = x.1 from
    hface (faceOne P) (faceOne_comp_degeneracyZero P)
      (fun _ h => faceOne_mem_ker P h) x.1]
  exact sub_self _

/-- The mixed face image is the alternating tensor of an ideal element and its chosen relation. -/
theorem faceSub_mixedIncl (P : Presentation A B ι σ) (t : σ) (f : P.ker) :
    faceSub P (mixedIncl P (Finsupp.single t (P.ker.toCotangent f))) =
      alternTmul f (relationKer P t) := by
  rw [mixedIncl_apply]
  change faceZeroMulKer P _ - faceOneMulKer P _ = _
  unfold faceZeroMulKer faceOneMulKer
  erw [mulKerMap_alternTmul, mulKerMap_alternTmul]
  have hzero : (⟨(faceZero P) (xKer P t), faceZero_mem_ker P (xKer P t).2⟩ : P.ker) = 0 :=
    Subtype.ext (faceZero_x P t)
  have hone : (⟨(faceOne P) (xKer P t), faceOne_mem_ker P (xKer P t).2⟩ : P.ker) =
      relationKer P t := Subtype.ext (faceOne_x P t)
  have hdeg (k : Fin 2) :
      (if k = 0 then faceZero P else faceOne P) (degeneracyZero P f) = f := by
    fin_cases k
    · exact AlgHom.congr_fun (faceZero_comp_degeneracyZero P) f
    · exact AlgHom.congr_fun (faceOne_comp_degeneracyZero P) f
  have hz : (⟨faceZero P (degeneracyZero_mapKer P f),
      faceZero_mem_ker P (degeneracyZero_mapKer P f).2⟩ : P.ker) = f :=
    Subtype.ext (hdeg 0)
  have ho : (⟨faceOne P (degeneracyZero_mapKer P f),
      faceOne_mem_ker P (degeneracyZero_mapKer P f).2⟩ : P.ker) = f :=
    Subtype.ext (hdeg 1)
  erw [hzero, hone, hz, ho]
  apply Subtype.ext
  change ((0 : P.ker) ⊗ₜ[P.Ring] f - f ⊗ₜ[P.Ring] 0) -
      (relationKer P t ⊗ₜ[P.Ring] f - f ⊗ₜ[P.Ring] relationKer P t) =
    f ⊗ₜ[P.Ring] relationKer P t - relationKer P t ⊗ₜ[P.Ring] f
  simp

/-- The exterior face image reverses the order of the two chosen relations. -/
theorem faceSub_wedgeIncl (P : Presentation A B ι σ) (t t' : σ) :
    faceSub P (wedgeIncl P (exteriorPower.ιMulti B 2 fun i =>
      Finsupp.single (if i = 0 then t else t') (1 : B))) =
      alternTmul (relationKer P t') (relationKer P t) := by
  rw [wedgeIncl_apply]
  change faceZeroMulKer P _ - faceOneMulKer P _ = _
  unfold faceZeroMulKer faceOneMulKer
  erw [mulKerMap_alternTmul, mulKerMap_alternTmul]
  have hz (s : σ) :
      (⟨faceZero P (xKer P s), faceZero_mem_ker P (xKer P s).2⟩ : P.ker) = 0 :=
    Subtype.ext (faceZero_x P s)
  have ho (s : σ) :
      (⟨faceOne P (xKer P s), faceOne_mem_ker P (xKer P s).2⟩ : P.ker) =
        relationKer P s := Subtype.ext (faceOne_x P s)
  erw [hz, hz, ho, ho]
  apply Subtype.ext
  change ((0 : P.ker) ⊗ₜ[P.Ring] 0 - 0 ⊗ₜ[P.Ring] 0) -
      (relationKer P t ⊗ₜ[P.Ring] relationKer P t' -
        relationKer P t' ⊗ₜ[P.Ring] relationKer P t) =
    relationKer P t' ⊗ₜ[P.Ring] relationKer P t - relationKer P t ⊗ₜ[P.Ring] relationKer P t'
  simp

/-- The face difference is linear over the presented algebra. -/
theorem faceSub_map_smul (P : Presentation A B ι σ) (r : B) (x : term1MulKerModuleCat P) :
    faceSub P (r • x) = r • faceSub P x := by
  letI : Module (term1 P) (term1MulKerModuleCat P) :=
    inferInstanceAs (Module (term1 P) (mulKer (term1Ker P)))
  letI : Module (term1 P ⧸ RingHom.ker (term1AlgHom P).toRingHom)
      (term1MulKerModuleCat P) :=
    (mulKerQuotientModuleCat (RingHom.ker (term1AlgHom P).toRingHom)).isModule
  letI : Module P.Ring (term0MulKerModuleCat P) :=
    inferInstanceAs (Module P.Ring (mulKer P.ker))
  letI : Module (P.Ring ⧸ P.ker) (term0MulKerModuleCat P) :=
    (mulKerQuotientModuleCat P.ker).isModule
  obtain ⟨a, rfl⟩ := P.algebraMap_surjective r
  have hz : faceZero P (degeneracyZero P a) = a :=
    AlgHom.congr_fun (faceZero_comp_degeneracyZero P) a
  have ho : faceOne P (degeneracyZero P a) = a :=
    AlgHom.congr_fun (faceOne_comp_degeneracyZero P) a
  have haug : term1AlgHom P (degeneracyZero P a) = algebraMap P.Ring B a := by
    change aeval P.val (faceZero P (degeneracyZero P a)) = _
    rw [hz, ← P.algebraMap_apply]
  have hs : (algebraMap P.Ring B a) • x =
        (degeneracyZero P a) • (x : mulKer (term1Ker P)) := by
    change ((term1AlgHom P).toRingHom.quotientKerEquivOfSurjective
      (term1AlgHom_surjective P)).symm (algebraMap P.Ring B a) •
        (x : mulKerQuotientModuleCat (term1Ker P)) = _
    rw [← haug]
    erw [RingHom.quotientKerEquivOfSurjective_symm_apply
      (f := (term1AlgHom P).toRingHom) (term1AlgHom_surjective P)]
    rfl
  have ht (y : term0MulKerModuleCat P) : (algebraMap P.Ring B a) • y = a • (y : mulKer P.ker) := by
    change P.quotientEquiv.symm (algebraMap P.Ring B a) •
      (y : mulKerQuotientModuleCat P.ker) = _
    rw [← P.quotientEquiv_mk, AlgEquiv.symm_apply_apply]
    rfl
  have hmap (f : term1 P →+* P.Ring)
      (hk : term1Ker P ≤ Ideal.comap f P.ker) (r : term1 P)
      (y : mulKer (term1Ker P)) :
      mulKerMap f hk (r • y) = f r • mulKerMap f hk y := by
    apply Subtype.ext
    exact (_root_.TensorProduct.map (f.toSemilinearMap.restrict hk)
      (f.toSemilinearMap.restrict hk)).map_smulₛₗ r y.1
  rw [hs, ht]
  change mulKerMap (faceZero P).toRingHom _ ((degeneracyZero P a) • x) -
      mulKerMap (faceOne P).toRingHom _ ((degeneracyZero P a) • x) =
    a • (mulKerMap (faceZero P).toRingHom _ x - mulKerMap (faceOne P).toRingHom _ x)
  erw [hmap, hmap]
  erw [hz, ho, smul_sub]
  rfl

/-- The linear face difference between the two multiplication-kernel modules. -/
def faceSubLM (P : Presentation A B ι σ) :
    term1MulKerModuleCat P →ₗ[B] term0MulKerModuleCat P where
  toFun := faceSub P
  map_add' := (faceSub P).map_add
  map_smul' := faceSub_map_smul P

/-- The module cokernel of the difference of the two faces. -/
def cokerFaceSub (P : Presentation A B ι σ) : ModuleCat.{u} B :=
  cokernel (ModuleCat.ofHom (faceSubLM P))

/-- The canonical linear projection to the face cokernel. -/
def cokerFaceSubMkQ (P : Presentation A B ι σ) :
    term0MulKerModuleCat P →ₗ[B] cokerFaceSub P :=
  (cokernel.π (ModuleCat.ofHom (faceSubLM P))).hom

/-- The conormal exterior comparison is exact at the multiplication kernel. -/
theorem exact_conormalExteriorSquare_cokerFaceSub (P : Presentation A B ι σ) :
    Function.Exact (conormalExteriorSquareToMulKer P.ker) (cokerFaceSubMkQ P) := sorry

/-- The canonical projection onto the face cokernel is surjective. -/
theorem cokerFaceSubMkQ_surjective (P : Presentation A B ι σ) :
    Function.Surjective (cokerFaceSubMkQ P) := by
  change Function.Surjective
    ((cokernel.π (ModuleCat.ofHom (faceSubLM P))).hom)
  exact (ModuleCat.epi_iff_surjective
    (cokernel.π (ModuleCat.ofHom (faceSubLM P)))).mp inferInstance

end Algebra.Presentation.LengthTwo
