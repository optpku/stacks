module

public import ReasLib.RingTheory.Kaehler.DeRham.Map
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Wedge multiplication on relative differential forms

This file constructs the canonical wedge product on the quotient presentation of relative
differential forms and packages it for morphisms of commutative rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace KaehlerDifferential.DeRham

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Concatenation and multiplication on two formal linear combinations of basic forms. -/
def freeWedgeFun (p q : ℕ) (x : Free B p) (y : Free B q) : Form A B (p + q) :=
  x.sum fun x r ↦ y.sum fun y s ↦
    (r * s) • basic A B (p + q) (x.1 * y.1) (Fin.append x.2 y.2)

/-- Formal wedge multiplication is additive in its left argument. -/
theorem freeWedgeFun_add_left (p q : ℕ) (x x' : Free B p) (y : Free B q) :
    freeWedgeFun A B p q (x + x') y =
      freeWedgeFun A B p q x y + freeWedgeFun A B p q x' y := by
  classical
  unfold freeWedgeFun
  apply Finsupp.sum_add_index'
  · intro a
    simp
  · intro a r s
    simp [add_mul, add_smul, Finsupp.sum_add]

/-- Formal wedge multiplication is linear in its left argument. -/
theorem freeWedgeFun_smul_left (p q : ℕ) (r : B) (x : Free B p) (y : Free B q) :
    freeWedgeFun A B p q (r • x) y = r • freeWedgeFun A B p q x y := by
  classical
  unfold freeWedgeFun
  rw [Finsupp.sum_smul_index (by intros; simp)]
  simp [mul_assoc, mul_smul, Finsupp.smul_sum]

/-- Formal wedge multiplication is additive in its right argument. -/
theorem freeWedgeFun_add_right (p q : ℕ) (x : Free B p) (y y' : Free B q) :
    freeWedgeFun A B p q x (y + y') =
      freeWedgeFun A B p q x y + freeWedgeFun A B p q x y' := by
  classical
  unfold freeWedgeFun
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro a ha
  apply Finsupp.sum_add_index'
  · intro b
    simp
  · intro b r s
    simp [mul_add, add_smul]

/-- Formal wedge multiplication is linear in its right argument. -/
theorem freeWedgeFun_smul_right (p q : ℕ) (r : B) (x : Free B p) (y : Free B q) :
    freeWedgeFun A B p q x (r • y) = r • freeWedgeFun A B p q x y := by
  classical
  unfold freeWedgeFun
  simp [Finsupp.sum_smul_index, Finsupp.smul_sum, smul_smul, mul_left_comm]

/-- The bilinear formal wedge map before passing to the form quotients. -/
def freeWedge (p q : ℕ) :
    Free B p →ₗ[B] Free B q →ₗ[B] Form A B (p + q) :=
  LinearMap.mk₂ B (freeWedgeFun A B p q)
    (freeWedgeFun_add_left A B p q) (freeWedgeFun_smul_left A B p q)
    (freeWedgeFun_add_right A B p q) (freeWedgeFun_smul_right A B p q)

/-- Embed presented forms in the exterior algebra through the injective evaluation map. -/
private def wedgeEmbedding (p : ℕ) :
    Form A B p →ₗ[B] ExteriorAlgebra B Ω[B⁄A] :=
  (⋀[B]^p Ω[B⁄A]).subtype.comp
    ((standardExteriorEquiv A B p).symm.toLinearMap.comp (toExterior A B p).hom)

private theorem wedgeEmbedding_injective (p : ℕ) :
    Function.Injective (wedgeEmbedding A B p) :=
  Subtype.val_injective.comp
    ((standardExteriorEquiv A B p).symm.injective.comp (toExterior_injective A B p))

private theorem wedgeEmbedding_basic (p : ℕ) (b₀ : B) (bs : Fin p → B) :
    wedgeEmbedding A B p (basic A B p b₀ bs) =
      b₀ • ExteriorAlgebra.ιMulti B p (fun i ↦ KaehlerDifferential.D A B (bs i)) := by
  change ((standardExteriorEquiv A B p).symm
    (toExterior A B p (basic A B p b₀ bs))).val = _
  rw [toExterior_basic]
  have h (p : ℕ) (bs : Fin p → B) :
      (standardExteriorEquiv A B p)
        (exteriorPower.ιMulti B p (fun i ↦ KaehlerDifferential.D A B (bs i))) =
          DifferentialOperator.DeRham.exactForm (KaehlerDifferential.D A B) p bs := by
    cases p with
    | zero => exact exteriorPower.zeroEquiv_ιMulti (R := B) _
    | succ p =>
      cases p with
      | zero => exact exteriorPower.oneEquiv_ιMulti (R := B) _
      | succ p => rfl
  change ((standardExteriorEquiv A B p).symm
    (b₀ • (show exteriorForm A B p from
      DifferentialOperator.DeRham.exactForm (KaehlerDifferential.D A B) p bs))).val = _
  rw [← h, map_smul, LinearEquiv.symm_apply_apply]
  rfl

private theorem wedgeEmbedding_freeWedge (p q : ℕ) (x : Free B p) (y : Free B q) :
    wedgeEmbedding A B (p + q) (freeWedge A B p q x y) =
      wedgeEmbedding A B p ((relations A B p).mkQ x) *
        wedgeEmbedding A B q ((relations A B q).mkQ y) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [map_add, add_mul, hx, hx']
  | single x r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp [map_add, mul_add, hy, hy']
      | single y s =>
          change wedgeEmbedding A B (p + q)
            (freeWedgeFun A B p q (Finsupp.single x r) (Finsupp.single y s)) = _
          have single_basic (n : ℕ) (z : Generator B n) (c : B) :
              (relations A B n).mkQ (Finsupp.single z c) = c • basic A B n z.1 z.2 := by
            change (relations A B n).mkQ (Finsupp.single z c) =
              c • (relations A B n).mkQ (Finsupp.single z 1)
            rw [← map_smul]
            simp
          have hentries : (Fin.append (fun i ↦ KaehlerDifferential.D A B (x.2 i))
              (fun i ↦ KaehlerDifferential.D A B (y.2 i))) =
              (fun i ↦ KaehlerDifferential.D A B (Fin.append x.2 y.2 i)) := by
            funext i
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
          simp [freeWedgeFun, single_basic, map_smul, wedgeEmbedding_basic,
            smul_smul, ExteriorAlgebra.ιMulti_mul_ιMulti, hentries, mul_comm, mul_left_comm]

/-- Relations among degree-`p` forms vanish under formal wedge multiplication. -/
theorem relations_le_ker_freeWedge (p q : ℕ) :
    relations A B p ≤ LinearMap.ker (freeWedge A B p q) := by
  intro x hx
  apply LinearMap.ext
  intro y
  apply wedgeEmbedding_injective A B (p + q)
  rw [LinearMap.zero_apply, map_zero, wedgeEmbedding_freeWedge]
  have hx' : (relations A B p).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [hx', map_zero, zero_mul]

/-- Relations among degree-`q` forms vanish in the right argument of formal wedge multiplication. -/
theorem relations_le_ker_freeWedge_flip (p q : ℕ) :
    relations A B q ≤ LinearMap.ker (freeWedge A B p q).flip := by
  intro y hy
  apply LinearMap.ext
  intro x
  apply wedgeEmbedding_injective A B (p + q)
  rw [LinearMap.zero_apply, map_zero, LinearMap.flip_apply, wedgeEmbedding_freeWedge]
  have hy' : (relations A B q).mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
  rw [hy', map_zero, mul_zero]

/-- The canonical bilinear wedge product on the quotient presentation of relative forms. -/
def formWedgeBilinear (p q : ℕ) :
    Form A B p →ₗ[B] Form A B q →ₗ[B] Form A B (p + q) :=
  (freeWedge A B p q).liftQ₂ (relations A B p) (relations A B q)
    (relations_le_ker_freeWedge A B p q)
    (relations_le_ker_freeWedge_flip A B p q)

/-- The canonical multiplication `Ω^p_{B/A} ⊗ Ω^q_{B/A} ⟶ Ω^(p+q)_{B/A}`. -/
def formWedge (p q : ℕ) :
    form A B p ⊗ form A B q ⟶ form A B (p + q) :=
  ModuleCat.ofHom (TensorProduct.lift (formWedgeBilinear A B p q))

/-- Wedge multiplication concatenates two basic relative forms. -/
theorem formWedge_basic (p q : ℕ) (b₀ c₀ : B)
    (bs : Fin p → B) (cs : Fin q → B) :
    formWedge A B p q (basic A B p b₀ bs ⊗ₜ basic A B q c₀ cs) =
      basic A B (p + q) (b₀ * c₀) (Fin.append bs cs) := by
  change freeWedgeFun A B p q (Finsupp.single (b₀, bs) 1)
    (Finsupp.single (c₀, cs) 1) = _
  simp [freeWedgeFun]

end KaehlerDifferential.DeRham

namespace CommRingCat.DeRham

variable {A B : CommRingCat.{u}}

/-- The canonical wedge product on relative forms associated to a morphism of rings. -/
noncomputable def formWedge (f : A ⟶ B) (p q : ℕ) :
    form f p ⊗ form f q ⟶ form f (p + q) :=
  -- Local instance justification (defeq pin): match the algebra structure used by `form f`.
  letI := f.hom.toAlgebra
  KaehlerDifferential.DeRham.formWedge A B p q

/-- The categorical wedge product concatenates two basic relative forms. -/
theorem formWedge_basic (f : A ⟶ B) (p q : ℕ) (b₀ c₀ : B)
    (bs : Fin p → B) (cs : Fin q → B) :
    formWedge f p q (basic f p b₀ bs ⊗ₜ basic f q c₀ cs) =
      basic f (p + q) (b₀ * c₀) (Fin.append bs cs) := by
  letI := f.hom.toAlgebra
  exact KaehlerDifferential.DeRham.formWedge_basic A B p q b₀ c₀ bs cs

end CommRingCat.DeRham
