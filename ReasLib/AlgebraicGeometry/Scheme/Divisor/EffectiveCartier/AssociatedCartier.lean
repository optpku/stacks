module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Cartier.Local
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.Topology.Sheaves.Glue

/-!
# Cartier divisor associated to an effective Cartier divisor

On an arbitrary scheme, an effective Cartier divisor determines a Cartier divisor
by gluing the local classes of its nonzerodivisor equations in `𝒦_S^⁎ / 𝒪_S^⁎`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}
variable [HasSheafify (Opens.grothendieckTopology S.toTopCat) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology S.toTopCat).HasSheafCompose
  (CategoryTheory.forget CommRingCat.{u})]

/-- An affine local equation consists of an affine open and a specified nonzerodivisor
that generates the ideal of the divisor there. -/
def effectiveCartierLocalEquation (D : S.IdealSheafData) : Type u :=
  Σ U : S.affineOpens,
    {f : Γ(S, U) //
      f ∈ nonZeroDivisors (Γ(S, U)) ∧ D.ideal U = Ideal.span ({f} : Set (Γ(S, U)))}

/-- The open family formed by the support complement and every affine open equipped with
a nonzerodivisor equation for the divisor. -/
def effectiveCartierCover (D : S.IdealSheafData) :
    Option (effectiveCartierLocalEquation D) → S.Opens :=
  fun i ↦
    match i with
    | none => D.support.compl
    | some e => (e.1 : S.Opens)

/-- The support complement and all affine nonzerodivisor equations of an effective Cartier
divisor cover the scheme. -/
theorem effectiveCartierCover_sup (D : S.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] :
    (⊤ : S.Opens) ≤ iSup (effectiveCartierCover D) := by
  classical
  intro x _
  apply TopologicalSpace.Opens.mem_iSup.mpr
  by_cases hx : x ∈ D.support
  · obtain ⟨U, hxU, f, hf, hgen⟩ :=
      D.exists_affineOpen_nonZeroDivisor_generator inferInstance hx
    exact ⟨some ⟨U, ⟨f, hf, hgen⟩⟩, hxU⟩
  · exact ⟨none, hx⟩

/-- The local Cartier sections are zero on the support complement and the class of the
specified generator on each indexed affine open. -/
def effectiveCartierLocalSection (D : S.IdealSheafData) :
    ∀ i, (cartierDivisorAddSheaf S).1.obj (op (effectiveCartierCover D i)) :=
  fun i ↦
    match i with
    | none => 0
    | some e =>
      ofNonZeroDivisor e.2.1
        (mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors e.1 e.2.1 e.2.2.1)

set_option backward.isDefEq.respectTransparency false in
private theorem ideal_eq_top_of_subset_support_compl (D : S.IdealSheafData) (U : S.affineOpens)
    (hU : (U : S.Opens) ≤ D.support.compl) : D.ideal U = ⊤ := by
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  apply (Set.image_eq_empty (f := U.2.fromSpec)).mp
  rw [U.2.fromSpec_image_zeroLocus, ← D.coe_support_inter]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hU hx.2 hx.1

set_option backward.isDefEq.respectTransparency false in
private theorem effectiveCartierLocalSection_restrict (D : S.IdealSheafData)
    (i : Option (effectiveCartierLocalEquation D)) (V : S.affineOpens)
    (hV : (V : S.Opens) ≤ effectiveCartierCover D i) (f : Γ(S, V))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op (V : S.Opens)))
    (hgen : D.ideal V = Ideal.span ({f} : Set Γ(S, V))) :
    (cartierDivisorAddSheaf S).1.map (homOfLE hV).op
        (effectiveCartierLocalSection D i) = ofNonZeroDivisor f hf := by
  cases i with
  | none =>
      change (cartierDivisorAddSheaf S).1.map (homOfLE hV).op 0 = _
      rw [map_zero]
      symm
      apply ofNonZeroDivisor_eq_zero_of_isUnit
      apply Ideal.span_singleton_eq_top.mp
      rw [← hgen]
      exact ideal_eq_top_of_subset_support_compl D V hV
  | some e =>
      change (cartierDivisorAddSheaf S).1.map (homOfLE hV).op
        (ofNonZeroDivisor e.2.1
          (mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors e.1 e.2.1 e.2.2.1)) = _
      rw [ofNonZeroDivisor_restrict]
      apply ofNonZeroDivisor_eq_of_span_eq
      calc
        _ = D.ideal V := by
          have hm := D.map_ideal hV
          simp only [e.2.2.2, Ideal.map_span, Set.image_singleton] at hm
          exact hm
        _ = _ := hgen

set_option backward.isDefEq.respectTransparency false in
/-- The local Cartier classes on the standard cover of an effective Cartier divisor are
compatible. -/
theorem effectiveCartierLocalSection_compatible (D : S.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] :
    TopCat.Presheaf.IsCompatible (cartierDivisorAddSheaf S).1 (effectiveCartierCover D)
      (effectiveCartierLocalSection D) := by
  intro i j
  apply cartierSection_ext
  intro V hV
  let hi : (V : S.Opens) ≤ effectiveCartierCover D i := hV.trans inf_le_left
  let hj : (V : S.Opens) ≤ effectiveCartierCover D j := hV.trans inf_le_right
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  change (cartierDivisorAddSheaf S).1.map (homOfLE hi).op
      (effectiveCartierLocalSection D i) =
    (cartierDivisorAddSheaf S).1.map (homOfLE hj).op
      (effectiveCartierLocalSection D j)
  obtain ⟨f, hf, hgen⟩ : ∃ (f : Γ(S, V))
      (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op (V : S.Opens))),
      D.ideal V = Ideal.span ({f} : Set Γ(S, V)) := by
    cases i with
    | none =>
        refine ⟨1, (S.toLocallyRingedSpace.meromorphicFunctionDenominators.obj _).one_mem, ?_⟩
        rw [ideal_eq_top_of_subset_support_compl D V hi, Ideal.span_singleton_one]
    | some e =>
        refine ⟨S.presheaf.map (homOfLE hi).op e.2.1,
          S.toLocallyRingedSpace.meromorphicFunctionDenominators.map (homOfLE hi).op
            (mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors e.1 e.2.1 e.2.2.1), ?_⟩
        have hm := (D.map_ideal hi).symm
        simp only [e.2.2.2, Ideal.map_span, Set.image_singleton] at hm
        exact hm
  rw [effectiveCartierLocalSection_restrict D i V hi f hf hgen, effectiveCartierLocalSection_restrict D j V hj f hf hgen]

/-- The Cartier divisor associated to an effective Cartier divisor, obtained by gluing the
local classes of its nonzerodivisor equations. -/
def cartierDivisor_ofEffectiveCartier (D : S.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] : CartierDivisor S :=
  TopCat.Sheaf.glueOfCompatibleFamily (cartierDivisorAddSheaf S) (effectiveCartierCover D) ⊤
    (fun _ ↦ homOfLE le_top) (effectiveCartierCover_sup D)
    (effectiveCartierLocalSection D) (effectiveCartierLocalSection_compatible D)

/-- On an affine open where `D` is cut out by a nonzerodivisor `f`, the associated Cartier
divisor restricts to the local class of `f`. -/
theorem cartierDivisor_ofEffectiveCartier_spec (D : S.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] (U : S.affineOpens) (f : Γ(S, U))
    (hf : f ∈ nonZeroDivisors (Γ(S, U)))
    (hgen : D.ideal U = Ideal.span ({f} : Set (Γ(S, U)))) :
    (cartierDivisorAddSheaf S).1.map (homOfLE (le_top : (U : S.Opens) ≤ ⊤)).op
        (cartierDivisor_ofEffectiveCartier D) =
      ofNonZeroDivisor f
        (mem_meromorphicFunctionDenominators_of_mem_nonZeroDivisors U f hf) := by
  exact TopCat.Sheaf.glueOfCompatibleFamily_spec (cartierDivisorAddSheaf S)
    (effectiveCartierCover D) ⊤ (fun _ ↦ homOfLE le_top) (effectiveCartierCover_sup D)
    (effectiveCartierLocalSection D) (effectiveCartierLocalSection_compatible D)
    (some ⟨U, ⟨f, hf, hgen⟩⟩)

/-- The Cartier divisor associated to an effective Cartier divisor vanishes on the open
complement of its support. -/
theorem cartierDivisor_ofEffectiveCartier_eq_zero_on_complement (D : S.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] :
    (cartierDivisorAddSheaf S).1.map
        (homOfLE (le_top : D.support.compl ≤ ⊤)).op
        (cartierDivisor_ofEffectiveCartier D) =
      0 := by
  exact TopCat.Sheaf.glueOfCompatibleFamily_spec (cartierDivisorAddSheaf S)
    (effectiveCartierCover D) ⊤ (fun _ ↦ homOfLE le_top) (effectiveCartierCover_sup D)
    (effectiveCartierLocalSection D) (effectiveCartierLocalSection_compatible D) none

set_option backward.isDefEq.respectTransparency false in
/-- If an effective Cartier divisor is globally generated by a meromorphic-function
denominator, the associated Cartier divisor is the class of that denominator. -/
theorem cartierDivisor_ofEffectiveCartier_of_span_top (D : S.IdealSheafData)
    [IsEffectiveCartierDivisor D.subschemeι] (f : Γ(S, ⊤))
    (hf : f ∈ (S.toLocallyRingedSpace.meromorphicFunctionDenominators).obj (op ⊤))
    (hgen : ∀ U : S.affineOpens,
      D.ideal U =
        Ideal.span
          ({S.presheaf.map (homOfLE (le_top : (U : S.Opens) ≤ ⊤)).op f} : Set (Γ(S, U)))) :
    cartierDivisor_ofEffectiveCartier D = ofNonZeroDivisor f hf := by
  apply cartierSection_ext
  intro U hU
  rw [ofNonZeroDivisor_restrict]
  exact cartierDivisor_ofEffectiveCartier_spec D U
    (S.presheaf.map (homOfLE hU).op f)
    (mem_nonZeroDivisors_of_denominator _
      (S.toLocallyRingedSpace.meromorphicFunctionDenominators.map (homOfLE hU).op hf))
    (hgen U)

end AlgebraicGeometry.Scheme
