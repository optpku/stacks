module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.FiniteComponents

/-!
# Meromorphic functions on locally Noetherian schemes

The local meromorphic denominators on a locally Noetherian scheme are precisely the
non-zero-divisors. Consequently, meromorphic-function stalks and affine sections have the
universal property of total quotient rings.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.MeromorphicFunction.Noetherian

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- At every point of a locally Noetherian scheme, germs of local meromorphic denominators
are exactly the non-zero-divisors of the local ring. -/
theorem denominatorStalk_eq_nonZeroDivisors (x : X) :
    meromorphicDenominatorStalk X x = nonZeroDivisors (X.presheaf.stalk x) := by
  classical
  apply le_antisymm
  · refine iSup_le fun U ↦ iSup_le fun hxU ↦ ?_
    rintro z ⟨s, hs, rfl⟩
    change s ∈ ⨅ y : U, Submonoid.comap
      (X.presheaf.germ U y.1 y.2).hom
        (nonZeroDivisors (X.presheaf.stalk y.1)) at hs
    exact Submonoid.mem_iInf.mp hs ⟨x, hxU⟩
  · intro z hz
    obtain ⟨W, hxW, t, rfl⟩ := X.presheaf.exists_germ_eq z
    obtain ⟨U, hU, hxU, hUW⟩ :=
      exists_isAffineOpen_mem_and_subset (U := W) (x := x) hxW
    let s : Γ(X, U) := X.presheaf.map (homOfLE hUW).op t
    have hsGerm : X.presheaf.germ U x hxU s = X.presheaf.germ W x hxW t :=
      X.presheaf.germ_res_apply (homOfLE hUW) x hxU t
    rw [← hsGerm] at hz ⊢
    let R := Γ(X, U)
    let p := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
    letI : Algebra R (X.presheaf.stalk x) :=
      TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
    letI : IsLocalization.AtPrime (X.presheaf.stalk x) p :=
      hU.isLocalization_stalk ⟨x, hxU⟩
    letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    let I : Ideal R := Ideal.torsionOf R R s
    obtain ⟨F, hF⟩ := I.fg_of_isNoetherianRing
    have hzero (a : F) : ∃ g : p.primeCompl, (g : R) * a.1 = 0 := by
      apply (IsLocalization.map_eq_zero_iff p.primeCompl (X.presheaf.stalk x) a.1).mp
      apply mem_nonZeroDivisors_iff_right.mp hz
      change algebraMap R (X.presheaf.stalk x) a.1 *
        algebraMap R (X.presheaf.stalk x) s = 0
      rw [← map_mul]
      have ha : a.1 ∈ I := hF ▸ Ideal.subset_span a.2
      change a.1 * s = 0 at ha
      rw [ha, map_zero]
    choose g hg using hzero
    let f : R := ((∏ a : F, g a : p.primeCompl) : R)
    have hfnot : f ∉ p := (∏ a : F, g a : p.primeCompl).2
    have hkill : ∀ a ∈ I, f * a = 0 := by
      have hle : I ≤ Ideal.torsionOf R R f := by
        rw [← hF, Ideal.span_le]
        intro a ha
        obtain ⟨c, hc⟩ : g ⟨a, ha⟩ ∣ (∏ a : F, g a : p.primeCompl) :=
          Finset.dvd_prod_of_mem g (Finset.mem_univ (⟨a, ha⟩ : F))
        change a * f = 0
        change a * ((∏ a : F, g a : p.primeCompl) : R) = 0
        rw [hc, Submonoid.coe_mul]
        calc
          a * ((g ⟨a, ha⟩ : R) * (c : R)) =
              ((g ⟨a, ha⟩ : R) * a) * (c : R) := by ac_rfl
          _ = 0 := by rw [hg ⟨a, ha⟩, zero_mul]
      intro a ha
      exact (mul_comm f a).trans (hle ha)
    let V := X.basicOpen f
    have hV : IsAffineOpen V := hU.basicOpen f
    have hxV : x ∈ V := by
      rw [Scheme.mem_basicOpen X f x hxU]
      exact IsLocalization.map_units (S := X.presheaf.stalk x) ⟨f, hfnot⟩
    let sV : Γ(X, V) := X.presheaf.map (homOfLE (X.basicOpen_le f)).op s
    letI : Algebra R Γ(X, V) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.toAlgebra
    letI : IsLocalization.Away f Γ(X, V) := hU.isLocalization_basicOpen f
    have hsV : sV ∈ nonZeroDivisors Γ(X, V) := by
      rw [mem_nonZeroDivisors_iff_right]
      intro bV hsb
      obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj (Submonoid.powers f) bV
      have hbs : algebraMap R Γ(X, V) (b * s) = 0 := by
        rw [map_mul, ← hbd]
        change (bV * algebraMap R Γ(X, V) d) * sV = 0
        rw [mul_right_comm, hsb, zero_mul]
      obtain ⟨c, hc⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers f) Γ(X, V) (b * s)).mp hbs
      have hcI : (c : R) * b ∈ I := by
        change ((c : R) * b) * s = 0
        simpa only [mul_assoc] using hc
      have hb : algebraMap R Γ(X, V) b = 0 := by
        apply (IsLocalization.map_eq_zero_iff (Submonoid.powers f) Γ(X, V) b).mpr
        refine ⟨⟨f, Submonoid.mem_powers f⟩ * c, ?_⟩
        simpa only [Submonoid.coe_mul, mul_assoc] using hkill _ hcI
      apply (IsLocalization.map_units Γ(X, V) d).mul_right_cancel
      simpa only [zero_mul, hb] using hbd
    have hsden : sV ∈ X.toLocallyRingedSpace.meromorphicFunctionDenominators.obj (op V) := by
      rw [meromorphicFunctionDenominators_eq_nonZeroDivisors_of_isAffineOpen X V hV]
      exact hsV
    have hle : Submonoid.map (X.presheaf.germ V x hxV).hom
        (X.toLocallyRingedSpace.meromorphicFunctionDenominators.obj (op V)) ≤
          meromorphicDenominatorStalk X x :=
      le_iSup_of_le V (le_iSup_of_le hxV le_rfl)
    apply hle
    exact ⟨sV, hsden,
      X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) x hxV s⟩

/-- At every point of a locally Noetherian scheme, the meromorphic-function stalk is a
localization of the local ring at its non-zero-divisors. -/
theorem stalk_isLocalization (x : X) :
    IsLocalization (nonZeroDivisors (X.presheaf.stalk x))
      (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk x) := by
  rw [← denominatorStalk_eq_nonZeroDivisors X x]
  let T := X.toLocallyRingedSpace.meromorphicFunctionDenominators
  have hsub :
      TopCat.Presheaf.SectionLocalization.stalkSubmonoid
          (TopCat.Presheaf.SectionLocalization.ofTopCat T) x =
        meromorphicDenominatorStalk X x := by
    apply le_antisymm
    · rintro z ⟨U, hxU, s, rfl⟩
      have hle :
          Submonoid.map (X.presheaf.germ U x hxU).hom
              (X.toLocallyRingedSpace.meromorphicFunctionDenominators.obj (op U)) ≤
            meromorphicDenominatorStalk X x :=
        le_iSup_of_le U (le_iSup_of_le hxU le_rfl)
      exact hle ⟨s.1, s.2, rfl⟩
    · refine iSup_le fun U ↦ iSup_le fun hxU ↦ ?_
      rintro z ⟨s, hs, rfl⟩
      exact ⟨U, hxU, ⟨s, hs⟩, rfl⟩
  let unit := (TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (CategoryTheory.toSheafify
      (Opens.grothendieckTopology X.toLocallyRingedSpace.toTopCat)
      T.localizationPresheaf)
  -- Local instance justification (defeq pin): the stalk-to-sheafification map is an
  -- isomorphism used to transport the localization structure to the meromorphic stalk.
  letI : IsIso unit := by
    dsimp only [unit]
    exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
      x CommRingCat T.localizationPresheaf
  let e := asIso unit
  let eAlg : ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj
        T.localizationPresheaf) ≃ₐ[X.presheaf.stalk x]
      X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk x :=
    { e.commRingCatIsoToRingEquiv with
      commutes' := fun r ↦ by
        have hnat : T.toLocalizationPresheaf ≫
              CategoryTheory.toSheafify
                (Opens.grothendieckTopology X.toLocallyRingedSpace.toTopCat)
                T.localizationPresheaf =
            X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom := by
          have h := CategoryTheory.toSheafify_naturality
            (J := Opens.grothendieckTopology X.toLocallyRingedSpace.toTopCat)
            (η := X.toLocallyRingedSpace.presheaf.toTotalQuotientPresheaf)
          exact h.trans rfl
        change e.hom.hom
            (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
              T.toLocalizationPresheaf).hom r) =
          ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
            X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom).hom r
        simp only [e, asIso_hom, unit]
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        exact congrArg
          (fun f ↦ ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f).hom r) hnat }
  -- Local instance justification (defeq pin): the stalk of the section-localization
  -- presheaf carries its canonical localization structure for the final transport.
  letI : IsLocalization
      (TopCat.Presheaf.SectionLocalization.stalkSubmonoid
        (TopCat.Presheaf.SectionLocalization.ofTopCat T) x)
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).obj T.localizationPresheaf) :=
    TopCat.Presheaf.SectionLocalization.stalkIsLocalizationOfTopCat T x
  rw [← hsub]
  exact IsLocalization.isLocalization_of_algEquiv
    (TopCat.Presheaf.SectionLocalization.stalkSubmonoid
      (TopCat.Presheaf.SectionLocalization.ofTopCat T) x) eAlg

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- On an affine open of a locally Noetherian scheme, meromorphic functions form the
localization of regular functions at the non-zero-divisors. -/
theorem sections_isLocalization_of_isAffineOpen
    (U : X.Opens) (hU : IsAffineOpen U) :
    IsLocalization (nonZeroDivisors Γ(X, U))
      (X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.obj (op U)) := by
  classical
  have regularSections_injective (U : X.Opens) :
      Function.Injective (X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app (op U)) := by
    apply TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
    intro x hx
    letI := stalk_isLocalization X x
    exact IsLocalization.injective (R := X.presheaf.stalk x)
      (S := X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.stalk x)
      (M := nonZeroDivisors (X.presheaf.stalk x)) le_rfl

  have map_denominator_isUnit (U : X.Opens) (s : Γ(X, U))
      (hs : s ∈ X.toLocallyRingedSpace.meromorphicFunctionDenominators.obj (op U)) :
      IsUnit (X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app (op U) s) := by
    let T := X.toLocallyRingedSpace.meromorphicFunctionDenominators
    let unit := toSheafify (Opens.grothendieckTopology X.toTopCat) T.localizationPresheaf
    have hnat : T.toLocalizationPresheaf ≫ unit =
        X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom := by
      exact (toSheafify_naturality
        (J := Opens.grothendieckTopology X.toTopCat)
        (η := X.presheaf.toTotalQuotientPresheaf)).trans rfl
    have h := (IsLocalization.map_units (T.localizationPresheaf.obj (op U)) ⟨s, hs⟩).map
      (unit.app (op U)).hom
    change IsUnit ((T.toLocalizationPresheaf ≫ unit).app (op U) s) at h
    rw [hnat] at h
    exact h

  -- Sheafification gives an actual fraction on an affine neighbourhood of each point.
  have exists_affine_fraction (U : X.Opens)
      (f : X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.obj (op U))
      (x : U) :
      ∃ (V : X.Opens) (hVU : V ≤ U), IsAffineOpen V ∧ x.1 ∈ V ∧
        ∃ (a b : Γ(X, V)), b ∈ nonZeroDivisors Γ(X, V) ∧
          X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.map (homOfLE hVU).op f *
            X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app (op V) b =
              X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app (op V) a := by
    let T := X.toLocallyRingedSpace.meromorphicFunctionDenominators
    let P := T.localizationPresheaf
    let K := X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf
    let unit : P ⟶ K := toSheafify (Opens.grothendieckTopology X.toTopCat) P
    letI : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x.1).map unit) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x.1 CommRingCat P
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
      ((TopCat.Presheaf.stalkFunctor CommRingCat x.1).map unit)).2 (K.germ U x.1 x.2 f)
    obtain ⟨W, hWU, hxW, zW, rfl⟩ := P.exists_le_germ_eq z x.2
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz
    obtain ⟨Y, hxY, iYW, iYU, heq⟩ := K.germ_eq x.1 hxW x.2 _ _ hz
    obtain ⟨V, hV, hxV, hVY⟩ := exists_isAffineOpen_mem_and_subset hxY
    let iVW : V ⟶ W := homOfLE hVY ≫ iYW
    let hVU : V ≤ U := hVY.trans iYU.le
    let zV := P.map iVW.op zW
    have hres : unit.app (op V) zV = K.map (homOfLE hVU).op f := by
      have hn := ConcreteCategory.congr_hom (unit.naturality iVW.op) zW
      change unit.app (op V) zV = K.map iVW.op (unit.app (op W) zW) at hn
      rw [hn]
      have h := congrArg (K.map (homOfLE hVY).op) heq
      change K.map (homOfLE hVY ≫ iYW).op (unit.app (op W) zW) =
        K.map (homOfLE hVY ≫ iYU).op f
      exact (ConcreteCategory.congr_hom
        (K.map_comp iYW.op (homOfLE hVY).op) (unit.app (op W) zW)).trans
          (h.trans (ConcreteCategory.congr_hom
            (K.map_comp iYU.op (homOfLE hVY).op) f).symm)
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (T.obj (op V)) zV
    refine ⟨V, hVU, hV, hxV, a, b.1, ?_, ?_⟩
    · exact (meromorphicFunctionDenominators_eq_nonZeroDivisors_of_isAffineOpen X V hV) ▸ b.2
    · have hnat : T.toLocalizationPresheaf ≫ unit =
          X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom := by
        exact (toSheafify_naturality
          (J := Opens.grothendieckTopology X.toTopCat)
          (η := X.presheaf.toTotalQuotientPresheaf)).trans rfl
      have h := congrArg (unit.app (op V)) hab
      rw [map_mul, hres] at h
      have he (r : Γ(X, V)) : unit.app (op V)
          (algebraMap Γ(X, V) (P.obj (op V)) r) =
            X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app (op V) r :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hnat (op V)) r
      rw [he, he] at h
      exact h
  -- A finite affine cover makes the exponent uniform on the entire affine open.
  have exists_pow_mul_eq_zero (U : X.Opens) (hU : IsAffineOpen U)
      (g : Γ(X, U))
      (f : X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.obj (op U))
      (hf : X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf.map
        (homOfLE (X.basicOpen_le g)).op f = 0) :
      ∃ n : ℕ,
        (X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom.app (op U) g) ^ n * f = 0 := by
    classical
    let O := X.presheaf
    let K := X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf
    let α := X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom
    have hlocal (x : U) : ∃ (V : X.Opens) (hVU : V ≤ U), x.1 ∈ V ∧
        ∃ n : ℕ, K.map (homOfLE hVU).op (α.app (op U) g ^ n * f) = 0 := by
      obtain ⟨V, hVU, hV, hxV, a, b, hb, hab⟩ := exists_affine_fraction U f x
      let gV : Γ(X, V) := O.map (homOfLE hVU).op g
      let D := X.basicOpen gV
      let iDV : D ⟶ V := homOfLE (X.basicOpen_le gV)
      have hDg : D ≤ X.basicOpen g := by
        rw [show D = V ⊓ X.basicOpen g from X.basicOpen_res g (homOfLE hVU).op]
        exact inf_le_right
      have hfD : K.map (iDV ≫ homOfLE hVU).op f = 0 := by
        have hi : iDV ≫ homOfLE hVU = homOfLE hDg ≫ homOfLE (X.basicOpen_le g) :=
          Subsingleton.elim _ _
        rw [hi, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hf, map_zero]
      have haD : O.map iDV.op a = 0 := by
        apply regularSections_injective D
        rw [map_zero]
        have h := congrArg (K.map iDV.op) hab
        rw [map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
          hfD, zero_mul] at h
        have hn := ConcreteCategory.congr_hom (α.naturality iDV.op) a
        exact hn.trans h.symm
      letI : Algebra Γ(X, V) Γ(X, D) := (O.map iDV.op).hom.toAlgebra
      letI : IsLocalization.Away gV Γ(X, D) := hV.isLocalization_basicOpen gV
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq
        (x := gV) (S := Γ(X, D)) (a := a) (b := 0)
        (by
          change O.map iDV.op a = O.map iDV.op 0
          simpa only [map_zero] using haD)
      have hna : gV ^ n * a = 0 := by simpa only [mul_zero] using hn
      have hbden : b ∈ X.toLocallyRingedSpace.meromorphicFunctionDenominators.obj (op V) :=
        (meromorphicFunctionDenominators_eq_nonZeroDivisors_of_isAffineOpen X V hV).symm ▸ hb
      have hbu := map_denominator_isUnit V b hbden
      refine ⟨V, hVU, hxV, n, ?_⟩
      have hnat := ConcreteCategory.congr_hom (α.naturality (homOfLE hVU).op) g
      change α.app (op V) gV = K.map (homOfLE hVU).op (α.app (op U) g) at hnat
      change K.map (homOfLE hVU).op (α.app (op U) g ^ n * f) = 0
      rw [map_mul, map_pow, ← hnat]
      apply hbu.mul_right_cancel
      rw [zero_mul, mul_assoc, hab, ← map_pow, ← map_mul, hna, map_zero]
    choose V hVU hxV n hn using hlocal
    obtain ⟨s, hs⟩ := hU.isCompact.elim_finite_subcover
      (fun x : U ↦ (V x : Set X)) (fun x ↦ (V x).isOpen)
      (by intro x hx; exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
    let N := s.sup n
    refine ⟨N, ?_⟩
    apply TopCat.Presheaf.section_ext X.toLocallyRingedSpace.meromorphicFunctionSheaf U
    intro y hy
    obtain ⟨x, hxs, hyV⟩ := Set.mem_iUnion₂.mp (hs hy)
    have hnx : n x ≤ N := Finset.le_sup (f := n) hxs
    have hz : K.map (homOfLE (hVU x)).op (α.app (op U) g ^ N * f) = 0 := by
      have hn' : K.map (homOfLE (hVU x)).op (α.app (op U) g) ^ n x *
          K.map (homOfLE (hVU x)).op f = 0 := by simpa only [map_mul, map_pow] using hn x
      rw [map_mul, map_pow, show N = (N - n x) + n x from (Nat.sub_add_cancel hnx).symm,
        pow_add, mul_assoc, hn', mul_zero]
    change K.germ U y hy (α.app (op U) g ^ N * f) = K.germ U y hy 0
    rw [map_zero, ← K.germ_res_apply (homOfLE (hVU x)) y hyV, hz, map_zero]
  have map_not_regular_of_mem_associatedPrime
      {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
      (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime S p]
      (hp : p ∈ associatedPrimes R R) {c : R} (hc : c ∈ p) :
      algebraMap R S c ∉ nonZeroDivisors S := by
    letI : IsNoetherianRing S := IsLocalization.isNoetherianRing p.primeCompl S inferInstance
    have hmap : p.map (algebraMap R S) ∈ associatedPrimes S S := by
      apply Module.associatedPrimes.mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
        p.primeCompl (Algebra.linearMap R S)
      change Ideal.under R (p.map (algebraMap R S)) ∈ associatedPrimes R R
      rw [IsLocalization.under_map_of_isPrime_disjoint p.primeCompl S inferInstance
        (Set.disjoint_compl_left_iff_subset.mpr le_rfl)]
      exact hp
    have hm : algebraMap R S c ∈ ⋃ q ∈ associatedPrimes S S, (q : Set S) :=
      Set.mem_iUnion₂.mpr ⟨_, hmap, Ideal.mem_map_of_mem _ hc⟩
    rwa [biUnion_associatedPrimes_eq_compl_nonZeroDivisors S] at hm
  let R := Γ(X, U)
  let K := X.toLocallyRingedSpace.meromorphicFunctionSheaf.presheaf
  let α := X.toLocallyRingedSpace.toMeromorphicFunctionSheafHom.hom
  let φ : R →+* K.obj (op U) := (α.app (op U)).hom
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    apply map_denominator_isUnit U s.1
    exact (meromorphicFunctionDenominators_eq_nonZeroDivisors_of_isAffineOpen X U hU).symm ▸ s.2
  · intro f
    -- The denominator ideal consists of global coefficients, not just local representatives.
    let I : Ideal R :=
      { carrier := {c | ∃ a : R, f * φ c = φ a}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro c d ⟨a, ha⟩ ⟨b, hb⟩
          refine ⟨a + b, ?_⟩
          rw [map_add, mul_add, ha, hb, map_add]
        smul_mem' := by
          rintro r c ⟨a, ha⟩
          refine ⟨r * a, ?_⟩
          change f * φ (r * c) = φ (r * a)
          rw [map_mul, map_mul, ← mul_assoc, mul_comm f, mul_assoc, ha] }
    have havoid (q : Ideal R) (hq : q ∈ associatedPrimes R R) : ¬ I ≤ q := by
      letI : q.IsPrime := hq.isPrime
      let y : PrimeSpectrum R := ⟨q, inferInstance⟩
      let x := hU.fromSpec y
      have hxU : x ∈ U := by
        exact (congrArg (fun V : Set X ↦ hU.fromSpec y ∈ V) hU.range_fromSpec).mp ⟨y, rfl⟩
      have hp : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal = q := by
        have he : hU.primeIdealOf ⟨x, hxU⟩ = y := by
          apply (inferInstance : IsOpenImmersion hU.fromSpec).base_open.injective
          exact hU.fromSpec_primeIdealOf _
        exact congrArg PrimeSpectrum.asIdeal he
      let L := X.presheaf.stalk x
      let Q := K.stalk x
      letI : Algebra R L := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
      letI : IsLocalization.AtPrime L q := by
        simpa only [hp] using hU.isLocalization_stalk ⟨x, hxU⟩
      letI : IsLocalization (nonZeroDivisors L) Q :=
        stalk_isLocalization X x
      let β : L →+* Q := ((TopCat.Presheaf.stalkFunctor CommRingCat x).map α).hom
      let fx := K.germ U x hxU f
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors L) fx
      obtain ⟨⟨A, d⟩, ha⟩ := IsLocalization.surj q.primeCompl a
      obtain ⟨⟨B, t⟩, hb⟩ := IsLocalization.surj q.primeCompl b.1
      let c : R := B * d
      let a' : R := A * t
      have hcReg : algebraMap R L c ∈ nonZeroDivisors L := by
        have he : algebraMap R L c = b.1 * algebraMap R L t * algebraMap R L d := by
          rw [map_mul, ← hb]
        rw [he]
        exact mul_mem (mul_mem b.2 (IsLocalization.map_units L t).mem_nonZeroDivisors)
          (IsLocalization.map_units L d).mem_nonZeroDivisors
      have hcoeff : fx * β (algebraMap R L c) = β (algebraMap R L a') := by
        change fx * β (algebraMap R L (B * d)) = β (algebraMap R L (A * t))
        calc
          _ = (fx * β b.1) * β (algebraMap R L t) * β (algebraMap R L d) := by
            simp only [map_mul]
            rw [← hb]
            simp only [map_mul]
            ring
          _ = β (a * algebraMap R L d) * β (algebraMap R L t) := by
            rw [show fx * β b.1 = β a from hab, map_mul]
            ring
          _ = _ := by rw [ha, ← map_mul, ← map_mul]
      let H : K.obj (op U) := f * φ c - φ a'
      have hH : K.germ U x hxU H = K.germ U x hxU 0 := by
        rw [map_zero]
        change K.germ U x hxU (f * α.app (op U) c - α.app (op U) a') = 0
        rw [map_sub, map_mul, ← TopCat.Presheaf.stalkFunctor_map_germ_apply,
          ← TopCat.Presheaf.stalkFunctor_map_germ_apply, sub_eq_zero]
        exact hcoeff
      obtain ⟨W, hxW, iWU, _, hW⟩ := K.germ_eq x hxU hxU H 0 hH
      obtain ⟨e, heW, hxe⟩ := hU.exists_basicOpen_le ⟨x, hxW⟩ hxU
      have hHe : K.map (homOfLE (X.basicOpen_le e)).op H = 0 := by
        have hi : homOfLE (X.basicOpen_le e) = homOfLE heW ≫ iWU := Subsingleton.elim _ _
        rw [hi, op_comp, K.map_comp, ConcreteCategory.comp_apply, hW, map_zero, map_zero]
      obtain ⟨N, hN⟩ := exists_pow_mul_eq_zero U hU e H hHe
      have hmem : e ^ N * c ∈ I := by
        refine ⟨e ^ N * a', ?_⟩
        change φ e ^ N * (f * φ c - φ a') = 0 at hN
        calc
          f * φ (e ^ N * c) = φ e ^ N * (f * φ c) := by
            rw [map_mul φ (e ^ N) c, map_pow]
            ring
          _ = φ e ^ N * φ a' :=
            sub_eq_zero.mp (by simpa only [mul_sub] using hN)
          _ = φ (e ^ N * a') := by rw [map_mul φ (e ^ N) a', map_pow]
      have hreg : algebraMap R L (e ^ N * c) ∈ nonZeroDivisors L := by
        have heunit : IsUnit (algebraMap R L e) :=
          (Scheme.mem_basicOpen X e x hxU).mp hxe
        rw [map_mul, map_pow]
        exact mul_mem (heunit.pow N).mem_nonZeroDivisors hcReg
      intro hIq
      exact map_not_regular_of_mem_associatedPrime (R := R) (S := L) q hq (hIq hmem) hreg
    -- Finite associated primes and prime avoidance produce a single global regular denominator.
    have hex : ∃ c ∈ I, c ∈ nonZeroDivisors R := by
      by_contra! hnone
      have hsub : (I : Set R) ⊆ ⋃ q ∈ associatedPrimes R R, (q : Set R) := by
        intro c hc
        rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors R]
        exact hnone c hc
      obtain ⟨q, hq, hIq⟩ :=
        (I.subset_union_prime_finite (associatedPrimes.finite R R) (f := id) 0 0
          fun _ hq _ _ ↦ hq.isPrime).mp hsub
      exact havoid q hq hIq
    obtain ⟨c, hcI, hc⟩ := hex
    obtain ⟨a, ha⟩ := hcI
    exact ⟨⟨a, ⟨c, hc⟩⟩, ha⟩
  · intro a b hab
    have he : a = b := regularSections_injective U hab
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul, he]

end AlgebraicGeometry.Scheme.MeromorphicFunction.Noetherian
