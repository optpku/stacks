module

public import Mathlib.Data.Int.Interval
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
public import ReasLib.Algebra.Homology.CochainComplex.HomComplex.Bounded
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat.Iterated
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.FiniteProjective

/-!
# Finite-support isomorphisms for the iterated Hom comparison

The tensor-to-iterated-Hom comparison is an isomorphism when its tensor factor is a bounded
finite-projective complex.  A second criterion records the asymmetric boundedness needed for the
same conclusion with a bounded-above termwise finite-free tensor factor: the middle complex is
bounded below and the target complex is bounded above.
@stack 0A60
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.CochainComplex.InternalHom.Module.Iterated

variable {R : Type u} [CommRing R]

/-- Every inner cochain is a finite sum of its homogeneous single components.  The lower
endpoint may be smaller than the sharp endpoint `a - p`; this is needed to use one window
simultaneously for all outer coordinates in a fixed total degree. -/
theorem inner_eq_sum_single_of_bounds
    (K L : CochainComplex (ModuleCat R) ℤ) {a c d p : ℤ}
    (hK : K.IsStrictlyLE c) (hL : L.IsStrictlyGE a) (hd : d ≤ a - p)
    (φ : (CochainComplex.HomComplex.moduleComplex R K L).X p) :
    φ = ∑ r ∈ Finset.Icc d c,
      CochainComplex.HomComplex.Cochain.single (φ.v r (r + p) rfl) p := by
  classical
  letI := hK
  letI := hL
  apply CochainComplex.HomComplex.Cochain.ext
  intro q j hqj
  subst j
  let ev : CochainComplex.HomComplex.Cochain K L p →+ (K.X q ⟶ L.X (q + p)) :=
    { toFun := fun z ↦ z.v q (q + p) rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change ev φ = ev (∑ r ∈ Finset.Icc d c,
    CochainComplex.HomComplex.Cochain.single (φ.v r (r + p) rfl) p)
  rw [map_sum]
  change φ.v q (q + p) rfl =
    ∑ r ∈ Finset.Icc d c,
      (CochainComplex.HomComplex.Cochain.single (φ.v r (r + p) rfl) p).v q (q + p) rfl
  by_cases hq : q ∈ Finset.Icc d c
  · rw [Finset.sum_eq_single q]
    · simp
    · intro r hr hrq
      exact CochainComplex.HomComplex.Cochain.single_v_eq_zero _ _ _ _ _ hrq.symm
    · exact fun h ↦ (h hq).elim
  · rw [Finset.sum_eq_zero]
    · rcases not_and_or.mp (by simpa only [Finset.mem_Icc] using hq) with hlow | hhigh
      · exact (L.isZero_of_isStrictlyGE a (q + p) (by omega)).eq_of_tgt _ _
      · exact (K.isZero_of_isStrictlyLE c q (by omega)).eq_of_src _ _
    · intro r hr
      exact CochainComplex.HomComplex.Cochain.single_v_eq_zero _ _ _ _ _
        (fun h ↦ hq (h ▸ hr))

/-- An arbitrary functional on the complete inner Hom degree is determined by one finite
window of restrictions.  The window `[a - b + n, c]` is independent of the outer coordinate
`p`.  For `p + n > b` the target itself is zero; otherwise the preceding finite expansion
applies to the whole inner cochain, before applying the functional. -/
theorem outer_apply_eq_sum_single_of_bounds
    (K L M : CochainComplex (ModuleCat R) ℤ) {a b c n : ℤ}
    (hK : K.IsStrictlyLE c) (hL : L.IsStrictlyGE a) (hM : M.IsStrictlyLE b)
    (β : (CochainComplex.HomComplex.moduleComplex R
      (CochainComplex.HomComplex.moduleComplex R K L) M).X n)
    (p : ℤ) (φ : (CochainComplex.HomComplex.moduleComplex R K L).X p) :
    (β.v p (p + n) rfl).hom φ =
      ∑ r ∈ Finset.Icc (a - b + n) c,
        (β.v p (p + n) rfl).hom
          (CochainComplex.HomComplex.Cochain.single (φ.v r (r + p) rfl) p) := by
  classical
  by_cases hp : p + n ≤ b
  · have hφ := inner_eq_sum_single_of_bounds K L hK hL
      (show a - b + n ≤ a - p by omega) φ
    conv_lhs => rw [hφ]
    exact map_sum _ _ _
  · letI := hM
    letI := ModuleCat.subsingleton_of_isZero
      (M.isZero_of_isStrictlyLE b (p + n) (by omega))
    exact Subsingleton.elim _ _

/-- Restrictions on the uniform finite window detect equality of complete iterated-Hom
cochains, including their action on arbitrary inner cochains. -/
theorem outer_ext_of_bounds
    (K L M : CochainComplex (ModuleCat R) ℤ) {a b c n : ℤ}
    (hK : K.IsStrictlyLE c) (hL : L.IsStrictlyGE a) (hM : M.IsStrictlyLE b)
    (β γ : (CochainComplex.HomComplex.moduleComplex R
      (CochainComplex.HomComplex.moduleComplex R K L) M).X n)
    (h : ∀ r ∈ Finset.Icc (a - b + n) c, ∀ p : ℤ,
      ∀ f : K.X r ⟶ L.X (r + p),
        (β.v p (p + n) rfl).hom (CochainComplex.HomComplex.Cochain.single f p) =
          (γ.v p (p + n) rfl).hom (CochainComplex.HomComplex.Cochain.single f p)) :
    β = γ := by
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  subst q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  rw [outer_apply_eq_sum_single_of_bounds K L M hK hL hM β,
    outer_apply_eq_sum_single_of_bounds K L M hK hL hM γ]
  exact Finset.sum_congr rfl fun r hr ↦ h r hr p _

section FiniteWindow

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.HomComplex

set_option backward.isDefEq.respectTransparency false

/-- A finite inner-degree window in total degree `n`. For each outer degree, either
its target vanishes, or every inner cochain is the sum of its restrictions to the window.
No finiteness condition is imposed on the modules of the middle or target complex. -/
def innerDegreeWindow (K L M : CochainComplex (ModuleCat R) ℤ) (n : ℤ)
    (s : Finset ℤ) : Prop :=
  ∀ p : ℤ, IsZero (M.X (p + n)) ∨
    ∀ φ : (moduleComplex R K L).X p,
      φ = ∑ r ∈ s, Cochain.single (φ.v r (r + p) rfl) p

/-- Include one homogeneous map in the full inner Hom degree. -/
def innerSingle (K L : CochainComplex (ModuleCat R) ℤ) (p r : ℤ) :
    degreeFamily R K L p r ⟶ (moduleComplex R K L).X p :=
  ModuleCat.ofHom
    { toFun := fun f ↦ Cochain.single f p
      map_add' := by
        intro f g
        apply Cochain.ext
        intro i j hij
        change (Cochain.single (f + g) p).v i j hij =
          (Cochain.single f p).v i j hij + (Cochain.single g p).v i j hij
        by_cases hi : i = r
        · subst i
          subst j
          simp
        · simp [Cochain.single_v_eq_zero _ _ _ _ _ hi]
      map_smul' := by
        intro a f
        apply Cochain.ext
        intro i j hij
        change (Cochain.single (a • f) p).v i j hij = a • (Cochain.single f p).v i j hij
        by_cases hi : i = r
        · subst i
          subst j
          simp
        · simp [Cochain.single_v_eq_zero _ _ _ _ _ hi] }

/-- Read the `r`th tensor summand of the total degree. This is defined by the coproduct
universal property, so it requires no support bound and no chosen decomposition. -/
def tensorDegreeProjection (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) :
    (moduleComplex R L M ⊗ K).X n ⟶ (moduleComplex R L M).X (n - r) ⊗ K.X r :=
  GradedObject.Monoidal.tensorObjDesc fun t r' h ↦
    if hr : r' = r then by
      subst r'
      have ht : t = n - r := by omega
      subst t
      exact 𝟙 _
    else 0

@[reassoc (attr := simp)]
theorem ι_tensorDegreeProjection_self (K L M : CochainComplex (ModuleCat R) ℤ)
    (n r : ℤ) :
    HomologicalComplex.ιTensorObj (moduleComplex R L M) K (n - r) r n
        (sub_add_cancel n r) ≫ tensorDegreeProjection K L M n r = 𝟙 _ := by
  change GradedObject.Monoidal.ιTensorObj (moduleComplex R L M).X K.X (n - r) r n
    (sub_add_cancel n r) ≫ GradedObject.Monoidal.tensorObjDesc _ = _
  rw [GradedObject.Monoidal.ι_tensorObjDesc]
  simp

@[reassoc (attr := simp)]
theorem ι_tensorDegreeProjection_of_ne (K L M : CochainComplex (ModuleCat R) ℤ)
    (n r r' : ℤ) (h : r ≠ r') :
    HomologicalComplex.ιTensorObj (moduleComplex R L M) K (n - r) r n
        (sub_add_cancel n r) ≫ tensorDegreeProjection K L M n r' = 0 := by
  change GradedObject.Monoidal.ιTensorObj (moduleComplex R L M).X K.X (n - r) r n
    (sub_add_cancel n r) ≫ GradedObject.Monoidal.tensorObjDesc _ = _
  rw [GradedObject.Monoidal.ι_tensorObjDesc]
  simp only [dif_neg h]

/-- Restrict a complete outer cochain to single inner components at degree `r`.
The target transport restores the computed target degree of the raw block. -/
def outerRow (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) :
    (moduleComplex R (moduleComplex R K L) M).X n ⟶
      ∏ᶜ (blockFamily K L M n r) :=
  Pi.lift fun p ↦ proj R (moduleComplex R K L) M n p ≫
    (MonoidalClosed.pre (innerSingle K L p r)).app (M.X (p + n)) ≫
      (ihom (degreeFamily R K L p r)).map
        (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm))

@[reassoc (attr := simp)]
theorem outerRow_π (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ) :
    outerRow K L M n r ≫ Pi.π (blockFamily K L M n r) p =
      proj R (moduleComplex R K L) M n p ≫
        (MonoidalClosed.pre (innerSingle K L p r)).app (M.X (p + n)) ≫
          (ihom (degreeFamily R K L p r)).map
            (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm)) :=
  Pi.lift_π _ _

/-- A row acts by evaluating the outer cochain on a single inner coordinate. -/
theorem outerRow_apply (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ)
    (β : (moduleComplex R (moduleComplex R K L) M).X n)
    (φ : K.X r ⟶ L.X (r + p)) :
    ((Pi.π (blockFamily K L M n r) p).hom ((outerRow K L M n r).hom β)).hom φ =
      (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm)).hom
        ((β.v p (p + n) rfl).hom (Cochain.single φ p)) := by
  have hh := congrArg (fun f ↦ (f.hom β).hom φ) (outerRow_π K L M n r p)
  change _ = (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm)).hom
    (((proj R (moduleComplex R K L) M n p).hom β).hom (Cochain.single φ p)) at hh
  rw [_root_.CochainComplex.HomComplex.proj_apply] at hh
  exact hh

private theorem finiteWindow_map_units_smul {U V : ModuleCat R} (f : U →ₗ[R] V)
    (a : ℤˣ) (x : U) : f (a • x) = a • f x :=
  map_zsmul f (a : ℤ) x

/-- A row of the canonical comparison is its raw block on the matching tensor summand. -/
@[reassoc]
theorem ι_iterated_outerRow_self (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) :
    HomologicalComplex.ιTensorObj (moduleComplex R L M) K (n - r) r n
        (sub_add_cancel n r) ≫ (InternalHom.Module.iterated K L M).f n ≫
          outerRow K L M n r = block K L M n r := by
  apply Pi.hom_ext
  intro p
  simp only [Category.assoc, outerRow_π, block_π]
  change component K L M (n - r) r n p (sub_add_cancel n r) ≫
    (MonoidalClosed.pre (innerSingle K L p r)).app (M.X (p + n)) ≫
      (ihom (degreeFamily R K L p r)).map
        (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm)) = _
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro g k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm)).hom
    (((component K L M (n - r) r n p (sub_add_cancel n r)).hom
      (TensorProduct.tmul R g k)).hom (Cochain.single φ p)) = _
  rw [component_tmul_single_apply]
  calc
    _ = (r * p).negOnePow •
        (((proj R L M (n - r) (r + p)).hom g).hom (φ.hom k)) := by
      rw [finiteWindow_map_units_smul]
      change (r * p).negOnePow •
        (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r))) ≫
          eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm)).hom
            (((proj R L M (n - r) (r + p)).hom g).hom (φ.hom k)) = _
      simp
    _ = _ := (coordinate_tmul_apply K L M (n - r) r p g k φ).symm


/-- Other tensor degrees have zero restriction to the selected inner degree. -/
@[reassoc]
theorem ι_iterated_outerRow_of_ne (K L M : CochainComplex (ModuleCat R) ℤ)
    (n r r' : ℤ) (h : r ≠ r') :
    HomologicalComplex.ιTensorObj (moduleComplex R L M) K (n - r) r n
        (sub_add_cancel n r) ≫ (InternalHom.Module.iterated K L M).f n ≫
          outerRow K L M n r' = 0 := by
  apply Pi.hom_ext
  intro p
  simp only [Category.assoc, outerRow_π, zero_comp]
  change component K L M (n - r) r n p (sub_add_cancel n r) ≫
    (MonoidalClosed.pre (innerSingle K L p r')).app (M.X (p + n)) ≫
      (ihom (degreeFamily R K L p r')).map
        (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r')).symm)) = _
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro g k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r')).symm)).hom
    (((component K L M (n - r) r n p (sub_add_cancel n r)).hom
      (TensorProduct.tmul R g k)).hom (Cochain.single φ p)) = 0
  rw [component_tmul_single_apply_of_ne K L M (n - r) r r' n p _ h, map_zero]

/-- Finite rows detect equality on all inner cochains, rather than only on single cochains. -/
theorem outerRow_ext (K L M : CochainComplex (ModuleCat R) ℤ) (n : ℤ) (s : Finset ℤ)
    (hw : innerDegreeWindow K L M n s)
    {β γ : (moduleComplex R (moduleComplex R K L) M).X n}
    (h : ∀ r ∈ s, (outerRow K L M n r).hom β = (outerRow K L M n r).hom γ) :
    β = γ := by
  apply Cochain.ext
  intro p q hpq
  subst q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  rcases hw p with hz | hp
  · exact (ModuleCat.subsingleton_of_isZero hz).elim _ _
  · have hs (r : ℤ) (hr : r ∈ s) :
        (β.v p (p + n) rfl).hom (Cochain.single (φ.v r (r + p) rfl) p) =
          (γ.v p (p + n) rfl).hom (Cochain.single (φ.v r (r + p) rfl) p) := by
      have hh := congrArg (fun z ↦ ((Pi.π (blockFamily K L M n r) p).hom z).hom
        (φ.v r (r + p) rfl)) (h r hr)
      rw [outerRow_apply, outerRow_apply] at hh
      have he := congrArg (fun z ↦
        (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)))).hom z) hh
      change (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm) ≫
        eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)))).hom
          ((β.v p (p + n) rfl).hom (Cochain.single (φ.v r (r + p) rfl) p)) =
        (eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)).symm) ≫
          eqToHom (congrArg M.X (targetIndex (sub_add_cancel n r)))).hom
            ((γ.v p (p + n) rfl).hom (Cochain.single (φ.v r (r + p) rfl) p)) at he
      simpa using he
    rw [hp φ, map_sum, map_sum]
    exact Finset.sum_congr rfl fun r hr ↦ hs r hr

/-- Assemble the inverse from the finitely many canonical raw-block inverses.
`block_isIso` is proved using explicit finite free retractions and their two inverse laws. -/
def windowInverse (K L M : CochainComplex (ModuleCat R) ℤ) (n : ℤ) (s : Finset ℤ)
    (hfp : ∀ r ∈ s, Module.FiniteProjective R (K.X r)) :
    (moduleComplex R (moduleComplex R K L) M).X n ⟶ (moduleComplex R L M ⊗ K).X n :=
  ∑ r ∈ s, if hr : r ∈ s then
            letI := (hfp r hr).1
            letI := (hfp r hr).2
            outerRow K L M n r ≫ inv (block K L M n r) ≫
              HomologicalComplex.ιTensorObj (moduleComplex R L M) K (n - r) r n
                (sub_add_cancel n r)
          else 0

/-- The finite block assembly is an inverse of the existing canonical comparison. The
support assumption concerns the actual tensor summands, including possible zero Hom terms. -/
theorem isIso_iterated_f_of_window
    (K L M : CochainComplex (ModuleCat R) ℤ) (n : ℤ) (s : Finset ℤ)
    (hfp : ∀ r ∈ s, Module.FiniteProjective R (K.X r))
    (ht : ∀ r ∉ s, IsZero ((moduleComplex R L M).X (n - r) ⊗ K.X r))
    (hw : innerDegreeWindow K L M n s) :
    IsIso ((InternalHom.Module.iterated K L M).f n) := by
  classical
  let f := (InternalHom.Module.iterated K L M).f n
  let v := windowInverse K L M n s hfp
  have hv (r : ℤ) (hr : r ∈ s) :
      letI := (hfp r hr).1
      letI := (hfp r hr).2
      v ≫ f ≫ outerRow K L M n r = outerRow K L M n r := by
    letI := (hfp r hr).1
    letI := (hfp r hr).2
    dsimp [v, windowInverse]
    rw [Preadditive.sum_comp]
    rw [Finset.sum_eq_single r]
    · simp only [dif_pos hr, f, Category.assoc, ι_iterated_outerRow_self, IsIso.inv_hom_id,
        Category.comp_id]
    · intro r' hr' hne
      letI := (hfp r' hr').1
      letI := (hfp r' hr').2
      simp only [dif_pos hr', f, Category.assoc, ι_iterated_outerRow_of_ne K L M n r' r hne,
        comp_zero]
    · exact fun h ↦ (h hr).elim
  refine ⟨v, ?_, ?_⟩
  · apply GradedObject.Monoidal.tensorObj_ext
    intro t r htr
    have he : t = n - r := by omega
    subst t
    change HomologicalComplex.ιTensorObj (moduleComplex R L M) K (n - r) r n
      (sub_add_cancel n r) ≫ (f ≫ v) =
        HomologicalComplex.ιTensorObj (moduleComplex R L M) K (n - r) r n
          (sub_add_cancel n r) ≫ 𝟙 _
    by_cases hr : r ∈ s
    · letI := (hfp r hr).1
      letI := (hfp r hr).2
      dsimp [v, windowInverse]
      simp only [Preadditive.comp_sum]
      rw [Finset.sum_eq_single r]
      · simp only [dif_pos hr, f, ι_iterated_outerRow_self_assoc, IsIso.hom_inv_id_assoc,
          Category.comp_id]
      · intro r' hr' hne
        letI := (hfp r' hr').1
        letI := (hfp r' hr').2
        simp only [dif_pos hr', f,
          ι_iterated_outerRow_of_ne_assoc K L M n r r' hne.symm, zero_comp]
      · exact fun h ↦ (h hr).elim
    · exact (ht r hr).eq_of_src _ _
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    apply outerRow_ext K L M n s hw
    intro r hr
    exact congrArg (fun z ↦ z.hom β) (hv r hr)

/-- A cochain with no nonzero components outside a finite set is its finite sum of singles. -/
theorem inner_eq_sum_single_of_support
    (K L : CochainComplex (ModuleCat R) ℤ) (p : ℤ) (s : Finset ℤ)
    (hs : ∀ r ∉ s, IsZero (K.X r) ∨ IsZero (L.X (r + p)))
    (φ : (moduleComplex R K L).X p) :
    φ = ∑ r ∈ s, Cochain.single (φ.v r (r + p) rfl) p := by
  classical
  apply Cochain.ext
  intro q j hqj
  subst j
  let ev : Cochain K L p →+ (K.X q ⟶ L.X (q + p)) :=
    { toFun := fun z ↦ z.v q (q + p) rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change ev φ = ev (∑ r ∈ s, Cochain.single (φ.v r (r + p) rfl) p)
  rw [map_sum]
  change φ.v q (q + p) rfl =
    ∑ r ∈ s, (Cochain.single (φ.v r (r + p) rfl) p).v q (q + p) rfl
  by_cases hq : q ∈ s
  · rw [Finset.sum_eq_single q]
    · simp
    · intro r hr hrq
      exact Cochain.single_v_eq_zero _ _ _ _ _ hrq.symm
    · exact fun h ↦ (h hq).elim
  · rw [Finset.sum_eq_zero]
    · rcases hs q hq with hz | hz
      · exact hz.eq_of_src _ _
      · exact hz.eq_of_tgt _ _
    · intro r hr
      exact Cochain.single_v_eq_zero _ _ _ _ _ (fun h ↦ hq (h ▸ hr))

/-- Bounded support of the tensor factor gives a uniform inner window for arbitrary `L, M`. -/
theorem innerDegreeWindow_of_bounded
    (K L M : CochainComplex (ModuleCat R) ℤ) {a b : ℤ}
    (ha : K.IsStrictlyGE a) (hb : K.IsStrictlyLE b) (n : ℤ) :
    innerDegreeWindow K L M n (Finset.Icc a b) := by
  letI := ha
  letI := hb
  intro p
  right
  apply inner_eq_sum_single_of_support
  intro r hr
  left
  rcases not_and_or.mp (by simpa only [Finset.mem_Icc] using hr) with hr | hr
  · exact K.isZero_of_isStrictlyGE a r (by omega)
  · exact K.isZero_of_isStrictlyLE b r (by omega)

/-- The asymmetric bounds give one window independent of the outer degree. -/
theorem innerDegreeWindow_of_bounds
    (K L M : CochainComplex (ModuleCat R) ℤ) {a b c : ℤ}
    (hK : K.IsStrictlyLE c) (hL : L.IsStrictlyGE a) (hM : M.IsStrictlyLE b) (n : ℤ) :
    innerDegreeWindow K L M n (Finset.Icc (a - b + n) c) := by
  letI := hM
  intro p
  by_cases hp : p + n ≤ b
  · right
    exact inner_eq_sum_single_of_bounds K L hK hL (by omega)
  · left
    exact M.isZero_of_isStrictlyLE b (p + n) (by omega)

/-- A zero tensor factor makes the tensor summand zero. -/
theorem tensor_isZero_of_factor (U V : ModuleCat R) (h : IsZero U ∨ IsZero V) :
    IsZero (U ⊗ V) := by
  apply (IsZero.iff_id_eq_zero _).2
  rw [← id_tensorHom_id]
  rcases h with h | h
  · rw [h.eq_of_src (𝟙 U) 0, MonoidalPreadditive.zero_tensor]
  · rw [h.eq_of_src (𝟙 V) 0, MonoidalPreadditive.tensor_zero]

end FiniteWindow

/-- A bounded finite-projective tensor factor makes the tensor-to-iterated-Hom comparison an
isomorphism for arbitrary middle and target complexes. -/
@[stacks 0A60 "bounded finite-projective iterated Hom comparison"]
instance isIso_of_boundedFiniteProjective
    (K L M : CochainComplex (ModuleCat R) ℤ) [K.IsBoundedFiniteProjective] :
    IsIso (InternalHom.Module.iterated K L M) := by
  classical
  rcases CochainComplex.IsBoundedFiniteProjective.bounded (L := K) with ⟨a, b, ha, hb⟩
  letI := ha
  letI := hb
  have hi (n : ℤ) : IsIso ((InternalHom.Module.iterated K L M).f n) := by
    apply isIso_iterated_f_of_window K L M n (Finset.Icc a b)
    · intro r hr
      exact ⟨inferInstance, inferInstance⟩
    · intro r hr
      apply tensor_isZero_of_factor
      right
      rcases not_and_or.mp (by simpa only [Finset.mem_Icc] using hr) with hr | hr
      · exact K.isZero_of_isStrictlyGE a r (by omega)
      · exact K.isZero_of_isStrictlyLE b r (by omega)
    · exact innerDegreeWindow_of_bounded K L M ha hb n
  letI := hi
  exact HomologicalComplex.Hom.isIso_of_components _

/-- A bounded-above termwise finite-projective tensor factor gives an iterated-Hom isomorphism
when the middle complex is bounded below and the target complex is bounded above. -/
@[stacks 0A60 "finite-projective finite-support iterated Hom comparison"]
theorem isIso_of_finiteProjective_of_bounds
    (K L M : CochainComplex (ModuleCat R) ℤ)
    (hKfp : K.IsTermwiseFiniteProjective)
    (hK : CochainComplex.minus (ModuleCat R) K)
    (hL : CochainComplex.plus (ModuleCat R) L)
    (hM : CochainComplex.minus (ModuleCat R) M) :
    IsIso (InternalHom.Module.iterated K L M) := by
  classical
  rcases hK with ⟨c, hK⟩
  rcases hL with ⟨a, hL⟩
  rcases hM with ⟨b, hM⟩
  letI := hK
  letI := hL
  letI := hM
  letI : (CochainComplex.HomComplex.moduleComplex R L M).IsStrictlyLE (b - a) :=
    CochainComplex.HomComplex.isStrictlyLE hL hM
  have hi (n : ℤ) : IsIso ((InternalHom.Module.iterated K L M).f n) := by
    apply isIso_iterated_f_of_window K L M n (Finset.Icc (a - b + n) c)
    · intro r hr
      exact hKfp r
    · intro r hr
      apply tensor_isZero_of_factor
      rcases not_and_or.mp (by simpa only [Finset.mem_Icc] using hr) with hr | hr
      · left
        exact (CochainComplex.HomComplex.moduleComplex R L M).isZero_of_isStrictlyLE
          (b - a) (n - r) (by omega)
      · right
        exact K.isZero_of_isStrictlyLE c r (by omega)
    · exact innerDegreeWindow_of_bounds K L M hK hL hM n
  letI := hi
  exact HomologicalComplex.Hom.isIso_of_components _

/-- A bounded-above termwise finite-free tensor factor gives an iterated-Hom isomorphism when the
middle complex is bounded below and the target complex is bounded above. -/
@[stacks 0A60 "finite-free finite-support iterated Hom comparison"]
theorem isIso_of_finiteFree_of_bounds
    (K L M : CochainComplex (ModuleCat R) ℤ) [K.IsTermwiseFiniteFree]
    (hK : CochainComplex.minus (ModuleCat R) K)
    (hL : CochainComplex.plus (ModuleCat R) L)
    (hM : CochainComplex.minus (ModuleCat R) M) :
    IsIso (InternalHom.Module.iterated K L M) := by
  apply isIso_of_finiteProjective_of_bounds K L M _ hK hL hM
  intro r
  exact ⟨inferInstance, inferInstance⟩

end CategoryTheory.CochainComplex.InternalHom.Module.Iterated
