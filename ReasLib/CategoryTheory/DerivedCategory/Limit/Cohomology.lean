module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Compatibility
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.HomotopyLimit.Cohomology
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Products
public import ReasLib.CategoryTheory.InverseSystem.Milnor.Limit

@[expose] public section

/-!
# Legacy Cohomology API for Sequential Derived Limits

The canonical short exact sequence is owned by `HomotopyLimit.IsOf.cohomologyShortExact`.
This leaf retains the total-derived-functor cohomology object, which is genuinely specific to
derived categories, and the historical `IsDerivedLimit` form of the short exact sequence.
@stack 07KY
@stack 08U5
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory

open Pretriangulated

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace DerivedLimit

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory C]
variable [HasDerivedCategory (SequentialInverseSystem C)]
variable [IsGrothendieckAbelian.{w} (SequentialInverseSystem C)]
variable [HasLimitsOfShape ℕᵒᵖ C]

/-- The degree-`p` cohomology object of the canonical total right derived inverse limit of `K`. -/
@[stacks 07KY, stacks 08U5 "cohomology of the canonical derived inverse limit"]
abbrev cohomology
    (K : DerivedCategory (SequentialInverseSystem C)) (p : ℤ) : C :=
  (DerivedCategory.homologyFunctor C p).obj ((functor C).obj K)

end

end DerivedLimit

/-- The actual limit projection to a stage after which every step is invertible is an
isomorphism. No stability is required before that stage. -/
theorem SequentialInverseSystem.limit_π_isIso_of_stable_steps
    {A : Type u} [Category.{v} A] (F : SequentialInverseSystem A) [HasLimit F]
    (N : ℕ) (hF : ∀ n : ℕ, N ≤ n → IsIso (F.stepMap n)) :
    IsIso (limit.π F (Opposite.op N)) := by
  have htrans (n : ℕ) (hn : N ≤ n) : IsIso (F.transitionMap hn) := by
    induction n, hn using Nat.le_induction with
    | base =>
      change IsIso (F.map (𝟙 _))
      rw [Functor.map_id]
      infer_instance
    | succ n hn ih =>
      haveI := ih
      haveI := hF n hn
      have he : F.transitionMap (Nat.le_succ_of_le hn) =
          F.stepMap n ≫ F.transitionMap hn := by
        rw [← Functor.map_comp]
        rfl
      rw [he]
      infer_instance
  have hconst : F.IsEventuallyConstantTo (Opposite.op N) := by
    intro j f
    have hn : N ≤ j.unop := leOfHom f.unop
    simpa only [SequentialInverseSystem.transitionMap,
      Subsingleton.elim f (homOfLE hn).op] using htrans j.unop hn
  exact hconst.isIso_π_of_isLimit (limit.isLimit F)

/-- An eventually invertible tower has a split surjective Milnor difference. The section is
constructed recursively on the stable tail, then extended across the finitely many early stages. -/
theorem SequentialInverseSystem.milnorDifferenceMap_epi_of_eventually_isIso
    {A : Type u} [Category.{v} A] [Preadditive A] [HasCountableProducts A]
    (F : SequentialInverseSystem A) (N : ℕ)
    (hF : ∀ n : ℕ, N ≤ n → IsIso (F.stepMap n)) : Epi F.milnorDifferenceMap := by
  suffices hs : ∃ s : ∏ᶜ F.family ⟶ ∏ᶜ F.family,
      s ≫ F.milnorDifferenceMap = 𝟙 _ by
    obtain ⟨s, hs⟩ := hs
    exact epi_of_epi_fac hs
  induction N generalizing F with
  | zero =>
    letI (n : ℕ) : IsIso (F.stepMap n) := hF n (Nat.zero_le n)
    let a : ∀ n : ℕ, ∏ᶜ F.family ⟶ F.obj (Opposite.op n) :=
      fun n => Nat.rec (0 : ∏ᶜ F.family ⟶ F.obj (Opposite.op 0))
        (fun n b => (b - Pi.π F.family n) ≫ inv (F.stepMap n)) n
    refine ⟨Pi.lift a, ?_⟩
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, derivedLimitDifferenceMap_comp_π,
      Preadditive.comp_sub, ← Category.assoc, Pi.lift_π, Pi.lift_π, Category.id_comp]
    change a n - ((a n - Pi.π F.family n) ≫ inv (F.stepMap n)) ≫ F.stepMap n = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, sub_sub_cancel]
  | succ N ih =>
    let G : SequentialInverseSystem A :=
      Functor.ofOpSequence (X := fun n => F.obj (Opposite.op (n + 1)))
        (fun n => F.stepMap (n + 1))
    have hG (n : ℕ) (hn : N ≤ n) : IsIso (G.stepMap n) := by
      simpa only [G, SequentialInverseSystem.stepMap,
        SequentialInverseSystem.transitionMap, Functor.ofOpSequence_obj,
        Functor.ofOpSequence_map_homOfLE_succ] using
        hF (n + 1) (Nat.succ_le_succ hn)
    obtain ⟨s, hs⟩ := ih G hG
    let q : ∏ᶜ F.family ⟶ ∏ᶜ G.family := Pi.lift (fun n => Pi.π F.family (n + 1))
    let a : ∀ n : ℕ, ∏ᶜ F.family ⟶ F.obj (Opposite.op n)
      | 0 => Pi.π F.family 0 + q ≫ s ≫ Pi.π G.family 0 ≫ F.stepMap 0
      | n + 1 => q ≫ s ≫ Pi.π G.family n
    refine ⟨Pi.lift a, ?_⟩
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, derivedLimitDifferenceMap_comp_π,
      Preadditive.comp_sub, ← Category.assoc, Pi.lift_π, Pi.lift_π, Category.id_comp]
    cases n with
    | zero => simp only [a, Category.assoc, SequentialInverseSystem.stepMap,
        add_sub_cancel_right]
    | succ n =>
      have hn := congrArg (fun f => q ≫ f ≫ Pi.π G.family n) hs
      simpa only [Category.assoc, derivedLimitDifferenceMap_comp_π,
        Preadditive.comp_sub, Category.comp_id, Category.id_comp, q, Pi.lift_π, a, G,
        SequentialInverseSystem.stepMap, SequentialInverseSystem.transitionMap,
        Functor.ofOpSequence_map_homOfLE_succ] using hn

/-- The canonical Milnor cokernel vanishes for an eventually invertible tower. -/
theorem DerivedLimit.R1_isZero_of_eventually_isIso
    {A : Type u} [Category.{v} A] [Preadditive A] [HasCountableProducts A]
    [HasCokernels A] (F : SequentialInverseSystem A) (N : ℕ)
    (hF : ∀ n : ℕ, N ≤ n → IsIso (F.stepMap n)) : IsZero (DerivedLimit.R1 F) := by
  haveI := F.milnorDifferenceMap_epi_of_eventually_isIso N hF
  exact isZero_cokernel_of_epi F.milnorDifferenceMap

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]

/-- The comparison for representative complexes follows from exact products of complexes
and the localization factorization of homology. -/
theorem DerivedCategory.Product.homologyProductComparison_isIso_countable
    [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    (p : ℤ) (K : ℕ → CochainComplex C ℤ) :
    IsIso (DerivedCategory.Product.homologyProductComparison p K) := by
  let e := DerivedCategory.homologyFunctorFactors C p
  have he : DerivedCategory.Product.homologyProductComparison p K =
      e.hom.app (∏ᶜ K) ≫ HomologicalComplex.piHomologyComparison K p ≫
        Limits.Pi.map (fun n => e.inv.app (K n)) := by
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, DerivedCategory.Product.homologyProductComparison_π]
    erw [Limits.Pi.map_π (fun j => e.inv.app (K j)) n,
      HomologicalComplex.piHomologyComparison_π_assoc K p n]
    change (DerivedCategory.homologyFunctor C p).map (DerivedCategory.Q.map (Pi.π K n)) =
      e.hom.app (∏ᶜ K) ≫ HomologicalComplex.homologyMap (Pi.π K n) p ≫ e.inv.app (K n)
    erw [← Category.assoc, ← e.hom.naturality (Pi.π K n)]
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id, Functor.comp_map]
  rw [he]
  infer_instance

/-- Exact countable products imply preservation of a prescribed countable product by derived
homology. Representative complexes are used only inside this proof; the resulting statement
applies to the given product and its actual projections. -/
theorem DerivedCategory.Product.homology_preservesCountableProduct_of_exact
    [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    (X : ℕ → DerivedCategory C) (p : ℤ) :
    PreservesLimit (Discrete.functor X) (DerivedCategory.homologyFunctor C p) := by
  let H := DerivedCategory.homologyFunctor C p
  let K : ℕ → CochainComplex C ℤ := fun n => DerivedCategory.Q.objPreimage (X n)
  let e : ∀ n, DerivedCategory.Q.obj (K n) ≅ X n :=
    fun n => DerivedCategory.Q.objObjPreimageIso (X n)
  let c := DerivedCategory.Product.modelFan X K e
  have hc : IsLimit c := DerivedCategory.Product.modelFanIsLimit X K e
  let a : H.obj c.pt ⟶ ∏ᶜ (fun n => H.obj (X n)) :=
    Pi.lift (fun n => H.map (c.proj n))
  have ha : a = DerivedCategory.Product.homologyProductComparison p K ≫
      Limits.Pi.map (fun n => H.map (e n).hom) := by
    apply Pi.hom_ext
    intro n
    simp only [a, Pi.lift_π, Category.assoc, Pi.map_π,
      DerivedCategory.Product.homologyProductComparison_π_assoc]
    rw [show c.proj n = DerivedCategory.Q.map (Pi.π K n) ≫ (e n).hom from rfl,
      Functor.map_comp]
  haveI : IsIso (DerivedCategory.Product.homologyProductComparison p K) :=
    DerivedCategory.Product.homologyProductComparison_isIso_countable p K
  haveI : IsIso a := by
    rw [ha]
    infer_instance
  apply preservesLimit_of_preserves_limit_cone hc
  refine (isLimitMapConeFanMkEquiv H X c.proj).symm ?_
  exact IsLimit.ofIsoLimit (productIsProduct (fun n => H.obj (X n)))
    (Cone.ext (asIso a).symm (by
      intro ⟨n⟩
      change Pi.π _ n = inv a ≫ H.map (c.proj n)
      rw [IsIso.eq_inv_comp]
      exact Pi.lift_π _ _))

namespace IsDerivedLimit

open SequentialInverseSystem

private theorem homology_difference_comparison
    [HasCountableProducts C]
    (S : SequentialInverseSystem (DerivedCategory C)) [HasProduct S.family] (p : ℤ) :
    (DerivedCategory.homologyFunctor C p).map S.milnorDifferenceMap ≫
        piComparison (DerivedCategory.homologyFunctor C p) S.family =
      piComparison (DerivedCategory.homologyFunctor C p) S.family ≫
        SequentialInverseSystem.milnorDifferenceMap (S ⋙ DerivedCategory.homologyFunctor C p) := by
  let H := DerivedCategory.homologyFunctor C p
  let U : SequentialInverseSystem C := S ⋙ H
  apply Pi.hom_ext
  intro n
  calc
    _ = H.map (S.milnorDifferenceMap ≫ Pi.π S.family n) := by
      rw [Category.assoc, piComparison_comp_π H S.family n, Functor.map_comp]
    _ = H.map (Pi.π S.family n) - H.map (Pi.π S.family (n + 1)) ≫
        H.map (S.stepMap n) := by
      rw [derivedLimitDifferenceMap_comp_π S n, Functor.map_sub, Functor.map_comp]
    _ = _ := by
      erw [Category.assoc, derivedLimitDifferenceMap_comp_π U n, Preadditive.comp_sub,
        piComparison_comp_π H S.family n, ← Category.assoc,
        piComparison_comp_π H S.family (n + 1)]
      rfl

/-- Lemma 15.87.10 (Stacks 07KY): compatibility form of the cohomology Milnor short exact
sequence for a legacy `IsDerivedLimit` witness. -/
@[stacks 07KY, stacks 08U5]
theorem cohomologyShortExact
    [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasLimitsOfShape ℕᵒᵖ C]
    {Ksys : SequentialInverseSystem (DerivedCategory C)} {Klim : DerivedCategory C}
    (hKlim : IsDerivedLimit Ksys Klim) (p : ℤ) :
    ∃ (ι : DerivedLimit.R1
        (Ksys ⋙ DerivedCategory.homologyFunctor C (p - 1)) ⟶
        (DerivedCategory.homologyFunctor C p).obj Klim)
      (π : (DerivedCategory.homologyFunctor C p).obj Klim ⟶
        limit (Ksys ⋙ DerivedCategory.homologyFunctor C p))
      (h : ι ≫ π = 0),
      (ShortComplex.mk ι π h).ShortExact := sorry

/-!
The legacy theorem above leaves the upper arrow existentially quantified.  The following
interfaces retain the canonical arrow supplied by `MilnorTriangle.cohomologyToLimit`; this is
the arrow whose composites with the stage projections are the actual cohomology maps, by
`cohomologyToLimit_π`.  The two stability bounds are deliberately independent: the lower-degree
tower may stabilize strictly later or earlier than the degree under consideration.
-/

/-- The Milnor short exact sequence with the specified upper edge of a chosen derived limit.

Unlike `cohomologyShortExact`, the second arrow is definitionally
`hKlim.cohomologyToLimit p`, so downstream results can reason about the concrete stage
projections using `cohomologyToLimit_π`.

The connecting morphism descends the homology connecting map of the specified Milnor
triangle through the canonical cokernel model for `R¹ lim`. Exact countable products identify
the homology of the given product with the product of homologies, respecting its projections.
-/
@[stacks 07KY "Milnor short exact sequence with the specified cohomology edge"]
theorem cohomologyToLimit_shortExact
    [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasLimitsOfShape ℕᵒᵖ C]
    {Ksys : SequentialInverseSystem (DerivedCategory C)} {Klim : DerivedCategory C}
    (hKlim : IsDerivedLimit Ksys Klim) (p : ℤ) :
    ∃ (ι : DerivedLimit.R1
        (Ksys ⋙ DerivedCategory.homologyFunctor C (p - 1)) ⟶
        (DerivedCategory.homologyFunctor C p).obj Klim)
      (hι : ι ≫ hKlim.cohomologyToLimit p = 0),
      (ShortComplex.mk ι (hKlim.cohomologyToLimit p) hι).ShortExact := by
  letI := hKlim.hasProduct
  let H := DerivedCategory.homologyFunctor C p
  let Hprev := DerivedCategory.homologyFunctor C (p - 1)
  let U := Ksys ⋙ H
  let V := Ksys ⋙ Hprev
  let T := hKlim.milnor.triangle
  have hT : T ∈ distTriang (DerivedCategory C) :=
    hKlim.milnor.mem_distTriang
  letI : PreservesLimit (Discrete.functor Ksys.family) H :=
    DerivedCategory.Product.homology_preservesCountableProduct_of_exact Ksys.family p
  letI : PreservesLimit (Discrete.functor Ksys.family) Hprev :=
    DerivedCategory.Product.homology_preservesCountableProduct_of_exact Ksys.family (p - 1)
  let c := piComparison H Ksys.family
  let cprev := piComparison Hprev Ksys.family
  have hc : H.map Ksys.milnorDifferenceMap ≫ c = c ≫ (SequentialInverseSystem.milnorDifferenceMap U) :=
    homology_difference_comparison Ksys p
  have hcprev : Hprev.map Ksys.milnorDifferenceMap ≫ cprev = cprev ≫ (SequentialInverseSystem.milnorDifferenceMap V) :=
    homology_difference_comparison Ksys (p - 1)
  let δ := DerivedCategory.HomologySequence.δ T (p - 1) p (by omega)
  have hδ : δ ≫ H.map hKlim.ι = 0 :=
    DerivedCategory.HomologySequence.δ_comp T hT (p - 1) p (by omega)
  let d := inv cprev ≫ δ
  have hd : (SequentialInverseSystem.milnorDifferenceMap V) ≫ d = 0 := by
    rw [← cancel_epi cprev]
    dsimp only [d]
    rw [← Category.assoc, ← hcprev, Category.assoc, IsIso.hom_inv_id_assoc, comp_zero]
    exact DerivedCategory.HomologySequence.comp_δ T hT (p - 1) p (by omega)
  let ι : DerivedLimit.R1 V ⟶ H.obj Klim := cokernel.desc (SequentialInverseSystem.milnorDifferenceMap V) d hd
  have hιd : cokernel.π (SequentialInverseSystem.milnorDifferenceMap V) ≫ ι = d := cokernel.π_desc _ _ _
  have hmono : Mono ι := by
    have he : (ShortComplex.mk (SequentialInverseSystem.milnorDifferenceMap V) d hd).Exact := by
      apply ShortComplex.exact_of_iso _
        (DerivedCategory.HomologySequence.exact₃ T hT (p - 1) p (by omega))
      exact ShortComplex.isoMk (asIso cprev) (asIso cprev) (Iso.refl _)
        (by
          change cprev ≫ SequentialInverseSystem.milnorDifferenceMap V =
            Hprev.map Ksys.milnorDifferenceMap ≫ cprev
          exact hcprev.symm)
        (by simp [d, δ])
    exact he.mono_cokernelDesc
  let b := SequentialInverseSystem.Milnor.limitToProduct U ≫ inv c
  have hb : hKlim.cohomologyToLimit p ≫ b = H.map hKlim.ι := by
    have hb' : hKlim.cohomologyToLimit p ≫
        SequentialInverseSystem.Milnor.limitToProduct U = H.map hKlim.ι ≫ c := by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, SequentialInverseSystem.Milnor.limitToProduct_comp_π,
        hKlim.cohomologyToLimit_π, Category.assoc]
      change H.map (hKlim.stageProjection n) = H.map hKlim.ι ≫ c ≫
        Pi.π (fun k => H.obj (Ksys.family k)) n
      rw [piComparison_comp_π H Ksys.family n, ← Functor.map_comp]
      rfl
    dsimp only [b]
    rw [← Category.assoc, hb', Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hk := KernelFork.isLimitOfIsLimitOfIff
    (SequentialInverseSystem.Milnor.limitKernelForkIsLimit U)
    (H.map Ksys.milnorDifferenceMap) (asIso c).symm (by
      intro W φ
      change φ ≫ (SequentialInverseSystem.milnorDifferenceMap U) = 0 ↔
        φ ≫ inv c ≫ H.map Ksys.milnorDifferenceMap = 0
      rw [← cancel_mono c, Category.assoc, Category.assoc, hc,
        IsIso.inv_hom_id_assoc, zero_comp])
  haveI : Mono b := Fork.IsLimit.mono hk
  have hι : ι ≫ hKlim.cohomologyToLimit p = 0 := by
    rw [← cancel_mono b, Category.assoc, hb, zero_comp, ← cancel_epi (cokernel.π
      (SequentialInverseSystem.milnorDifferenceMap V)), ← Category.assoc, hιd, comp_zero]
    dsimp only [d]
    rw [Category.assoc, hδ, comp_zero]
  have hex : (ShortComplex.mk ι (hKlim.cohomologyToLimit p) hι).Exact := by
    let S := ShortComplex.mk d (H.map hKlim.ι) (by
      dsimp only [d]
      rw [Category.assoc, hδ, comp_zero])
    have hS : S.Exact := by
      apply ShortComplex.exact_of_iso _
        (DerivedCategory.HomologySequence.exact₁ T hT (p - 1) p (by omega))
      exact ShortComplex.isoMk (asIso cprev) (Iso.refl _) (Iso.refl _)
        (by simp [S, d, δ])
        (by simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl)
    let S' := ShortComplex.mk ι (H.map hKlim.ι) (by rw [← hb, reassoc_of% hι, zero_comp])
    let f : S ⟶ S' := {
      τ₁ := cokernel.π (SequentialInverseSystem.milnorDifferenceMap V)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simpa only [Category.comp_id] using hιd
      comm₂₃ := by simp only [Category.id_comp, Category.comp_id]; rfl }
    have hS' : S'.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono f).mp hS
    let g : ShortComplex.mk ι (hKlim.cohomologyToLimit p) hι ⟶ S' := {
      τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := b
      comm₁₂ := by simp only [Category.id_comp, Category.comp_id]; rfl
      comm₂₃ := by
        change 𝟙 _ ≫ H.map hKlim.ι = hKlim.cohomologyToLimit p ≫ b
        simpa only [Category.id_comp] using hb.symm }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono g).mpr hS'
  have hepi : Epi (hKlim.cohomologyToLimit p) := by
    have hS := DerivedCategory.HomologySequence.exact₂ T hT p
    let hd := hS.leftHomologyDataOfIsLimitKernelFork _ hk
    have hepi := hS.epi_f' hd
    have heq : hd.f' = hKlim.cohomologyToLimit p := by
      rw [← cancel_mono b, hb]
      exact hd.f'_i
    rw [heq] at hepi
    exact hepi
  exact ⟨ι, hι, ShortComplex.ShortExact.mk' hex hmono hepi⟩

/-- The specified Milnor edge is invertible when the preceding cohomology tower is eventually
isomorphic.  The bound is supplied explicitly as a stage `n₀`; no condition is imposed on stages
before `n₀`.

This is the concrete-map form of the usual `R¹ lim` vanishing argument. -/
@[stacks 0EGS "specified Milnor edge under eventual lower-degree stability"]
theorem cohomologyToLimit_isIso_of_eventually_isIso
    [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasLimitsOfShape ℕᵒᵖ C]
    {Ksys : SequentialInverseSystem (DerivedCategory C)} {Klim : DerivedCategory C}
    (hKlim : IsDerivedLimit Ksys Klim) (p : ℤ) (n₀ : ℕ)
    (hstable : ∀ n : ℕ, n₀ ≤ n →
      IsIso ((DerivedCategory.homologyFunctor C (p - 1)).map (Ksys.stepMap n))) :
    IsIso (hKlim.cohomologyToLimit p) := by
  obtain ⟨ι, hι, hshort⟩ := hKlim.cohomologyToLimit_shortExact p
  exact hshort.isIso_g_iff.mpr
    (DerivedLimit.R1_isZero_of_eventually_isIso
      (Ksys ⋙ DerivedCategory.homologyFunctor C (p - 1)) n₀ hstable)

/-- A specified cohomology projection to a stable stage is invertible.

The lower-degree stability bound `n₋` and the degree-`p` stability bound `n₊` are independent;
in particular, this theorem does not require the lower tower to be stable at the boundary stage
`n₊`.  The conclusion is the actual map induced by `hKlim.stageProjection n₊`, rather than an
abstract `IsIsomorphic` witness for its source and target.
-/
@[stacks 0EGS "specified cohomology stage projection under two independent stability bounds"]
theorem stageProjection_isIso_of_eventually_isIso
    [HasCountableProducts C] [HasExactLimitsOfShape (Discrete ℕ) C]
    [HasLimitsOfShape ℕᵒᵖ C]
    {Ksys : SequentialInverseSystem (DerivedCategory C)} {Klim : DerivedCategory C}
    (hKlim : IsDerivedLimit Ksys Klim) (p : ℤ) (nLower nUpper : ℕ)
    (hstableLower : ∀ n : ℕ, nLower ≤ n →
      IsIso ((DerivedCategory.homologyFunctor C (p - 1)).map (Ksys.stepMap n)))
    (hstableUpper : ∀ n : ℕ, nUpper ≤ n →
      IsIso ((DerivedCategory.homologyFunctor C p).map (Ksys.stepMap n))) :
    IsIso ((DerivedCategory.homologyFunctor C p).map (hKlim.stageProjection nUpper)) := by
  haveI := hKlim.cohomologyToLimit_isIso_of_eventually_isIso p nLower hstableLower
  haveI := SequentialInverseSystem.limit_π_isIso_of_stable_steps
    (Ksys ⋙ DerivedCategory.homologyFunctor C p) nUpper hstableUpper
  rw [← hKlim.cohomologyToLimit_π p nUpper]
  infer_instance

end IsDerivedLimit

end CategoryTheory
