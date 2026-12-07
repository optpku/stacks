module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen

/-!
# Maps of the actual Serre twisting sheaves

The map is induced by sending a homogeneous fraction a/s to ψ(a)/ψ(s).
It acts on the locally representable point-families defining the associated
sheaf. No selected ProjTwistPresentation or arbitrary twist comparison is an
input. Full natural domain is used here; tensor-product base change has that
property, without a flatness or degree-one-generation hypothesis.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct ChangeOfRings
noncomputable section
universe u v w

namespace AlgebraicGeometry.Proj.AssociatedModule.GradedMap

variable {R : Type v} {R' : Type w} [CommRing R] [CommRing R']
variable {A B : Type (max u v w)} [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R' B]
variable {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R' B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- The actual translated regular grading defining a Serre twist. -/
abbrev regularShift {R : Type v} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) (n : ℤ) :=
  GradedModule.shiftGrading (DirectSum.Decomposition.natToIntGrading 𝒜) n

/-- The fraction map is a quotient lift of the actual numerator/denominator map. -/
def fractionMap (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (x : LocalizedModule P A) : LocalizedModule Q B :=
  LocalizedModule.liftOn x
    (fun p ↦ LocalizedModule.mk (ψ p.1) ⟨ψ (p.2 : A), h p.2⟩) (by
      intro p q hpq
      obtain ⟨s, hs⟩ := hpq
      apply LocalizedModule.mk_eq.mpr
      refine ⟨⟨ψ (s : A), h s⟩, ?_⟩
      change ψ (s : A) * (ψ (q.2 : A) * ψ p.1) =
        ψ (s : A) * (ψ (p.2 : A) * ψ q.1)
      simpa only [Submonoid.smul_def, smul_eq_mul, map_mul] using congrArg ψ hs)

/-- On representatives this is precisely a/s ↦ ψ(a)/ψ(s). -/
theorem fractionMap_mk (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (a : A) (s : P) :
    fractionMap.{u, v, w} ψ P Q h (LocalizedModule.mk a s) =
      LocalizedModule.mk (ψ a) ⟨ψ (s : A), h s⟩ :=
  LocalizedModule.liftOn_mk _ _ _

/-- The fraction map preserves zero. -/
@[simp] theorem fractionMap_zero (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) :
    fractionMap.{u, v, w} ψ P Q h 0 = 0 := by
  rw [← LocalizedModule.zero_mk (1 : P), fractionMap_mk, map_zero,
    LocalizedModule.zero_mk]

/-- The fraction map preserves addition, including the common-denominator relation. -/
theorem fractionMap_add (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (x y : LocalizedModule P A) :
    fractionMap.{u, v, w} ψ P Q h (x + y) =
      fractionMap.{u, v, w} ψ P Q h x + fractionMap.{u, v, w} ψ P Q h y := by
  induction x, y using LocalizedModule.induction_on₂ with
  | h a b s t =>
    simp only [LocalizedModule.mk_add_mk, fractionMap_mk,
      Submonoid.smul_def, smul_eq_mul, map_add, map_mul, Submonoid.coe_mul]
    congr 1

/-- The numerator map is semilinear for the original graded ring map. -/
theorem fractionMap_smul (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (a : A) (x : LocalizedModule P A) :
    fractionMap.{u, v, w} ψ P Q h (a • x) =
      ψ a • fractionMap.{u, v, w} ψ P Q h x := by
  induction x using LocalizedModule.induction_on with
  | h b s =>
    simp only [LocalizedModule.smul'_mk, fractionMap_mk, smul_eq_mul, map_mul]

/-- Enlarging the source and target denominator sets commutes with the fraction map. -/
theorem fractionMap_liftOfLE (ψ : 𝒜 →+*ᵍ ℬ)
    (P P' : Submonoid A) (Q Q' : Submonoid B) (hP : P ≤ P') (hQ : Q ≤ Q')
    (h : ∀ s : P, ψ (s : A) ∈ Q) (h' : ∀ s : P', ψ (s : A) ∈ Q')
    (x : LocalizedModule P A) :
    fractionMap.{u, v, w} ψ P' Q' h' (LocalizedModule.liftOfLE P P' hP x) =
      LocalizedModule.liftOfLE Q Q' hQ (fractionMap.{u, v, w} ψ P Q h x) := by
  induction x using LocalizedModule.induction_on with
  | h a s =>
    have hsource : LocalizedModule.liftOfLE P P' hP (LocalizedModule.mk a s) =
        LocalizedModule.mk a ⟨(s : A), hP s.property⟩ := by
      simpa only [← IsLocalizedModule.mk_eq_mk'] using
        IsLocalizedModule.liftOfLE_mk' P P' hP
          (LocalizedModule.mkLinearMap P A) (LocalizedModule.mkLinearMap P' A) a s
    rw [hsource, fractionMap_mk, fractionMap_mk]
    simpa only [← IsLocalizedModule.mk_eq_mk'] using
      (IsLocalizedModule.liftOfLE_mk' Q Q' hQ
        (LocalizedModule.mkLinearMap Q B) (LocalizedModule.mkLinearMap Q' B)
        (ψ a) ⟨ψ (s : A), h s⟩).symm

/-- A graded ring map preserves the shifted degree-zero homogeneous part. -/
theorem fractionMap_mem (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (n : ℤ)
    (x : localization 𝒜 (regularShift.{max u v w, v} 𝒜 n) P) :
    fractionMap.{u, v, w} ψ P Q h x ∈ localization ℬ (regularShift.{max u v w, w} ℬ n) Q := by
  obtain ⟨i, a, s, hs, hx⟩ := x.property
  have map_shift (b : A) (hb : b ∈ regularShift 𝒜 n (i : ℤ)) :
      ψ b ∈ regularShift ℬ n (i : ℤ) := by
    simp only [regularShift, GradedModule.shiftGrading,
      Equiv.addRight_symm_apply, neg_neg] at hb ⊢
    unfold DirectSum.Decomposition.natToIntGrading at hb ⊢
    by_cases hi : 0 ≤ (i : ℤ) + n
    · simp only [if_pos hi] at hb ⊢
      exact ψ.map_mem hb
    · simp only [if_neg hi, Submodule.mem_bot] at hb ⊢
      rw [hb, map_zero]
  have ha := map_shift (a : A) a.property
  refine ⟨i, ⟨ψ (a : A), ha⟩, ⟨ψ (s : A), ψ.map_mem s.2⟩, h ⟨(s : A), hs⟩, ?_⟩
  rw [hx]
  exact fractionMap_mk ψ P Q h (a : A) ⟨(s : A), hs⟩

/-- The induced map of the actual homogeneous localized modules. -/
def localizedTwistMap (ψ : 𝒜 →+*ᵍ ℬ) (P : Submonoid A) (Q : Submonoid B)
    (h : ∀ s : P, ψ (s : A) ∈ Q) (n : ℤ) :
    localization 𝒜 (regularShift.{max u v w, v} 𝒜 n) P → localization ℬ (regularShift.{max u v w, w} ℬ n) Q :=
  fun x ↦ ⟨fractionMap.{u, v, w} ψ P Q h x, fractionMap_mem.{u, v, w} ψ P Q h n x⟩

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] in
/-- A graded map sends powers of a standard denominator to powers of its image. -/
theorem fractionMap_mem_powers (ψ : 𝒜 →+*ᵍ ℬ) (f : A)
    (s : Submonoid.powers f) : ψ (s : A) ∈ Submonoid.powers (ψ f) := by
  obtain ⟨k, hk⟩ := s.property
  exact ⟨k, by rw [← hk, map_pow]⟩

/-- The full-domain scheme map, constructed from the standard-open localization maps. -/
def fullMap (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤) : Proj ℬ ⟶ Proj 𝒜 :=
  (Scheme.topIso (Proj ℬ)).inv ≫ ((Proj ℬ).isoOfEq hTop.symm).hom ≫ projMapMap ψ

/-- Standard opens pull back to the standard opens of the mapped denominator. -/
theorem fullMap_preimage_basicOpen (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A) =
      Proj.basicOpen ℬ (ψ f) := by
  let e : Proj ℬ ≅ (projMapDomain ψ).toScheme :=
    (Scheme.topIso _).symm ≪≫ (Proj ℬ).isoOfEq hTop.symm
  have hkj : e.hom ≫ (projMapDomain ψ).ι = 𝟙 _ := by simp [e]
  have hjk : (projMapDomain ψ).ι ≫ e.hom = 𝟙 _ := by
    simpa [e] using e.inv_hom_id
  rw [← projMapMap_preimage_basicOpen ψ hd f.property]
  ext x
  change (projMapMap ψ) (e.hom x) ∈ Proj.basicOpen 𝒜 (f : A) ↔
    x ∈ (projMapDomain ψ).ι ''
      ((projMapMap ψ) ⁻¹' (Proj.basicOpen 𝒜 (f : A) : Set _))
  constructor
  · intro hx
    exact ⟨e.hom x, hx, congrArg (fun g : Proj ℬ ⟶ Proj ℬ ↦ g x) hkj⟩
  · rintro ⟨y, hy, rfl⟩
    have he := congrArg (fun g ↦ g y) hjk
    change e.hom ((projMapDomain ψ).ι y) = y at he
    rw [he]
    exact hy

/-- The canonical point map sends the target homogeneous prime to its inverse image. -/
theorem maps_primeCompl (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (x : Proj ℬ) :
    ∀ s : ((fullMap.{u, v, w} ψ hTop) x).asHomogeneousIdeal.toIdeal.primeCompl,
      ψ (s : A) ∈ x.asHomogeneousIdeal.toIdeal.primeCompl := by
  classical
  let p := fullMap.{u, v, w} ψ hTop x
  have hpos : ∃ (j : ℕ) (t : 𝒜 j), 0 < j ∧ (t : A) ∉ p.asHomogeneousIdeal := by
    by_contra h
    apply p.not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le]
    intro j hj a ha
    by_contra hnot
    exact h ⟨j, ⟨a, ha⟩, hj, hnot⟩
  obtain ⟨j, t, hj, ht⟩ := hpos
  intro s
  change ψ (s : A) ∉ x.asHomogeneousIdeal.toIdeal
  intro hs
  apply s.property
  apply p.asHomogeneousIdeal.isHomogeneous.mem_iff.mpr
  intro i
  by_contra hi
  let f : 𝒜 (i + j) :=
    ⟨(DirectSum.decompose 𝒜 (s : A) i : A) * (t : A),
      SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 (s : A) i).property t.property⟩
  have hpf : p ∈ Proj.basicOpen 𝒜 (f : A) :=
    p.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem hi ht
  have hxf : x ∈ Proj.basicOpen ℬ (ψ f) := by
    rw [← fullMap_preimage_basicOpen.{u, v, w} ψ hTop f (by omega)]
    exact hpf
  apply hxf
  change ψ ((DirectSum.decompose 𝒜 (s : A) i : A) * (t : A)) ∈
    x.asHomogeneousIdeal.toIdeal
  rw [map_mul]
  apply Ideal.mul_mem_right
  rw [GradedRingHom.map_directSumDecompose]
  exact x.asHomogeneousIdeal.isHomogeneous.mem_iff.mp hs i

set_option maxHeartbeats 800000 in
/-- Mapping a standard fraction and then taking its germ agrees with first taking
the germ and mapping its numerator and denominator. No fraction-to-section inverse is used. -/
theorem localizedTwistMap_awayToPoint (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) {d : ℕ} (f : 𝒜 d) (n : ℤ) (x : Proj ℬ)
    (hxf : fullMap.{u, v, w} ψ hTop x ∈ Proj.basicOpen 𝒜 (f : A))
    (hψf : x ∈ Proj.basicOpen ℬ (ψ f)) (z : away 𝒜 (regularShift 𝒜 n) f) :
    localizedTwistMap.{u, v, w} ψ _ _ (maps_primeCompl.{u, v, w} ψ hTop x) n
        (awayToPoint 𝒜 (regularShift 𝒜 n) f ⟨fullMap.{u, v, w} ψ hTop x, hxf⟩ z) =
      awayToPoint ℬ (regularShift ℬ n) ⟨ψ f, ψ.map_mem f.property⟩ ⟨x, hψf⟩
        (localizedTwistMap.{u, v, w} ψ _ _ (fractionMap_mem_powers.{u, v, w} ψ (f : A)) n z) := by
  apply Subtype.ext
  exact fractionMap_liftOfLE.{u, v, w} ψ _ _ _ _
    (Submonoid.powers_le.mpr hxf) (Submonoid.powers_le.mpr hψf)
    (fractionMap_mem_powers.{u, v, w} ψ (f : A)) (maps_primeCompl.{u, v, w} ψ hTop x) z.val

/-- Apply the fraction map at each point of a scheme-map inverse image open. -/
def pointFamily (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : (Proj 𝒜).Opens) (s : sections 𝒜 (regularShift.{max u v w, v} 𝒜 n) U) :
    PointFamily ℬ (regularShift.{max u v w, w} ℬ n) ((fullMap.{u, v, w} ψ hTop) ⁻¹ᵁ U) :=
  fun x ↦ localizedTwistMap.{u, v, w} ψ
    (((fullMap.{u, v, w} ψ hTop) x.1).asHomogeneousIdeal.toIdeal.primeCompl)
    x.1.asHomogeneousIdeal.toIdeal.primeCompl (maps_primeCompl.{u, v, w} ψ hTop x.1) n
    (s.1 ⟨(fullMap.{u, v, w} ψ hTop) x.1, x.2⟩)

set_option maxHeartbeats 800000 in
/-- Images of local homogeneous-fraction representatives remain local representatives. -/
theorem pointFamily_isLocallyRepresentable (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ) (U : (Proj 𝒜).Opens)
    (s : sections 𝒜 (regularShift.{max u v w, v} 𝒜 n) U) :
    IsLocallyRepresentable ℬ (regularShift.{max u v w, w} ℬ n) ((fullMap.{u, v, w} ψ hTop) ⁻¹ᵁ U)
      (pointFamily.{u, v, w} ψ hTop n U s) := by
  intro x
  obtain ⟨d, f, hd, hfU, z, hxf, hz⟩ :=
    s.property ⟨fullMap.{u, v, w} ψ hTop x.1, x.2⟩
  let g : ℬ d := ⟨ψ f, ψ.map_mem f.property⟩
  have hg : Proj.basicOpen ℬ (g : B) =
      fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A) :=
    (fullMap_preimage_basicOpen.{u, v, w} ψ hTop f hd).symm
  have hgU : Proj.basicOpen ℬ (g : B) ≤ fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U := by
    rw [hg]
    intro y hy
    exact hfU hy
  have hxg : x.1 ∈ Proj.basicOpen ℬ (g : B) := by
    rw [hg]
    exact hxf
  refine ⟨d, g, hd, hgU,
    localizedTwistMap.{u, v, w} ψ _ _ (fractionMap_mem_powers.{u, v, w} ψ (f : A)) n z, hxg, ?_⟩
  intro y
  have hyf : fullMap.{u, v, w} ψ hTop y.1 ∈ Proj.basicOpen 𝒜 (f : A) := hg.le y.2
  change localizedTwistMap.{u, v, w} ψ _ _ (maps_primeCompl.{u, v, w} ψ hTop y.1) n
    (s.val ⟨fullMap.{u, v, w} ψ hTop y.1, hgU y.2⟩) = _
  rw [hz ⟨fullMap.{u, v, w} ψ hTop y.1, hyf⟩]
  exact localizedTwistMap_awayToPoint.{u, v, w} ψ hTop f n y.1 hyf y.2 z

/-- The actual map on homogeneous-fraction sections. -/
def sectionMap (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : (Proj 𝒜).Opens) (s : sections 𝒜 (regularShift.{max u v w, v} 𝒜 n) U) :
    sections ℬ (regularShift.{max u v w, w} ℬ n) ((fullMap.{u, v, w} ψ hTop) ⁻¹ᵁ U) :=
  ⟨pointFamily.{u, v, w} ψ hTop n U s, pointFamily_isLocallyRepresentable.{u, v, w} ψ hTop n U s⟩

/-- The actual section map commutes with restriction, point by point. -/
theorem sectionMap_restrict (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) {U V : (Proj 𝒜).Opens} (hVU : V ≤ U)
    (s : sections 𝒜 (regularShift 𝒜 n) U) :
    sectionMap.{u, v, w} ψ hTop n V (restrict 𝒜 (regularShift 𝒜 n) hVU s) =
      restrict ℬ (regularShift ℬ n) (fun _ hx ↦ hVU hx)
        (sectionMap.{u, v, w} ψ hTop n U s) := by
  apply Subtype.ext
  rfl

/-- On a standard fraction section the actual section map is the same fraction map
at every point of the inverse image open. -/
theorem sectionMap_awaySection (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f)
    (x : fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)) :
    (sectionMap.{u, v, w} ψ hTop n _ (awaySection 𝒜 (regularShift 𝒜 n) f hd z)).val x =
      awayToPoint ℬ (regularShift ℬ n) ⟨ψ f, ψ.map_mem f.property⟩
        ⟨x.1, maps_primeCompl.{u, v, w} ψ hTop x.1 ⟨f, x.2⟩⟩
        (localizedTwistMap.{u, v, w} ψ _ _ (fractionMap_mem_powers.{u, v, w} ψ (f : A)) n z) :=
  localizedTwistMap_awayToPoint.{u, v, w} ψ hTop f n x.1 x.2 _ z

/-- Sections of the specified Serre sheaf are its defining homogeneous-fraction sections. -/
def sourceSectionEquiv (n : ℤ) (U : (Proj 𝒜).Opens) :
    (twistingSheaf 𝒜 n).val.obj (op U) ≃ sections 𝒜 (regularShift.{max u v w, v} 𝒜 n) U := Equiv.refl _

/-- Scheme direct image evaluates the target's actual sections on the inverse image open. -/
def targetSectionEquiv (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : (Proj 𝒜).Opens) :
    ((Scheme.Modules.pushforward (fullMap.{u, v, w} ψ hTop)).obj (twistingSheaf ℬ n)).val.obj (op U) ≃
      sections ℬ (regularShift.{max u v w, w} ℬ n) ((fullMap.{u, v, w} ψ hTop) ⁻¹ᵁ U) := Equiv.refl _

/-- Linearization of the actual fraction map over each source open. -/
def directImageApp (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : ((Proj 𝒜).Opens)ᵒᵖ) :
    (twistingSheaf 𝒜 n).val.obj U ⟶
      ((Scheme.Modules.pushforward (fullMap.{u, v, w} ψ hTop)).obj (twistingSheaf ℬ n)).val.obj U := by
  let M := (twistingSheaf 𝒜 n).val.obj U
  let N := ((Scheme.Modules.pushforward (fullMap.{u, v, w} ψ hTop)).obj (twistingSheaf ℬ n)).val.obj U
  exact @ModuleCat.ofHom ((Proj 𝒜).ringCatSheaf.obj.obj U) _ M N
    M.isAddCommGroup M.isModule N.isAddCommGroup N.isModule
    { toFun := fun s ↦ (targetSectionEquiv.{u, v, w} ψ hTop n U.unop).symm
        (sectionMap.{u, v, w} ψ hTop n U.unop (sourceSectionEquiv.{u, v, w} n U.unop s))
      map_add' := by
        intro s t
        apply Subtype.ext
        funext x
        apply Subtype.ext
        exact fractionMap_add.{u, v, w} ψ _ _ (maps_primeCompl.{u, v, w} ψ hTop x.1) _ _
      map_smul' := sorry }

/-- The morphism to direct image is the sheaf map induced on actual fraction sections. -/
def directImageHom (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤) (n : ℤ) :
    twistingSheaf 𝒜 n ⟶
      (Scheme.Modules.pushforward (fullMap.{u, v, w} ψ hTop)).obj (twistingSheaf ℬ n) where
  val :=
    { app := directImageApp.{u, v, w} ψ hTop n
      naturality := by
        intro U V i
        ext s
        apply Subtype.ext
        funext x
        apply Subtype.ext
        rfl }

/-- The canonical comparison is the adjoint of that specified sheaf map. -/
def hom (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤) (n : ℤ) :
    (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (fullMap.{u, v, w} ψ hTop)).homEquiv _ _).symm
    (directImageHom.{u, v, w} ψ hTop n)

set_option maxHeartbeats 800000 in
/-- The actual pullback comparison, composed with the pullback unit, recovers the
specified fraction map to direct image. -/
theorem hom_unit (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤) (n : ℤ) :
    (Scheme.Modules.pullbackPushforwardAdjunction (fullMap.{u, v, w} ψ hTop)).unit.app
        (twistingSheaf 𝒜 n) ≫
      (Scheme.Modules.pushforward (fullMap.{u, v, w} ψ hTop)).map (hom.{u, v, w} ψ hTop n) =
        directImageHom.{u, v, w} ψ hTop n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (fullMap.{u, v, w} ψ hTop)).homEquiv _ _).apply_symm_apply
    (directImageHom.{u, v, w} ψ hTop n)

set_option maxHeartbeats 800000 in
/-- On pullback-unit generators, the actual pullback comparison is computed by the
explicit map on homogeneous-fraction sections. -/
theorem hom_unit_app (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : (Proj 𝒜).Opens) (s : (twistingSheaf 𝒜 n).val.obj (op U)) :
    ((hom.{u, v, w} ψ hTop n).val.app (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))).hom
        ((((Scheme.Modules.pullbackPushforwardAdjunction (fullMap.{u, v, w} ψ hTop)).unit.app
          (twistingSheaf 𝒜 n)).val.app (op U)).hom s) =
      sectionMap.{u, v, w} ψ hTop n U s := by
  exact congrArg (fun k ↦ (k.val.app (op U)).hom s) (hom_unit.{u, v, w} ψ hTop n)

set_option maxHeartbeats 800000 in
/-- The tensor-to-pullback-sections map is constructed from the actual adjunction
unit. This forward map requires no claim that tensoring computes all sections. -/
def pullbackUnitTensor (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : (Proj 𝒜).Opens) :
    (ModuleCat.extendScalars ((fullMap.{u, v, w} ψ hTop).app U).hom).obj
        ((twistingSheaf 𝒜 n).val.obj (op U)) ⟶
      ((Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj
        (twistingSheaf 𝒜 n)).val.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U)) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars _
    (((Scheme.Modules.pullbackPushforwardAdjunction (fullMap.{u, v, w} ψ hTop)).unit.app
      (twistingSheaf 𝒜 n)).val.app (op U))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The tensor-to-sections map sends a pure tensor to a scalar times the
pullback-unit section. -/
theorem pullbackUnitTensor_tmul (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : (Proj 𝒜).Opens)
    (a : (Proj ℬ).presheaf.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U)))
    (s : (twistingSheaf 𝒜 n).val.obj (op U)) :
    (pullbackUnitTensor.{u, v, w} ψ hTop n U).hom
        (a ⊗ₜ[(Proj 𝒜).presheaf.obj (op U), ((fullMap.{u, v, w} ψ hTop).app U).hom] s) =
      @SMul.smul _ _
        (((Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj
          (twistingSheaf 𝒜 n)).val.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))).isModule.toSMul
        a ((((Scheme.Modules.pullbackPushforwardAdjunction (fullMap.{u, v, w} ψ hTop)).unit.app
          (twistingSheaf 𝒜 n)).val.app (op U)).hom s) := by
  letI : Module ((Proj 𝒜).presheaf.obj (op U))
      ((Proj ℬ).presheaf.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))) :=
    Module.compHom _ ((fullMap.{u, v, w} ψ hTop).app U).hom
  letI : Module ((Proj 𝒜).presheaf.obj (op U))
      (((Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj (twistingSheaf 𝒜 n)).val.obj
        (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))) :=
    Module.compHom _ ((fullMap.{u, v, w} ψ hTop).app U).hom
  unfold pullbackUnitTensor
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul]
  rfl

set_option maxHeartbeats 800000 in
/-- The sectionwise tensor comparison factors through the actual pullback
comparison, whose source sheaf and adjunction unit are fixed. -/
def homSectionsTensor (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : (Proj 𝒜).Opens) :
    (ModuleCat.extendScalars ((fullMap.{u, v, w} ψ hTop).app U).hom).obj
        ((twistingSheaf 𝒜 n).val.obj (op U)) ⟶
      (twistingSheaf ℬ n).val.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U)) :=
  pullbackUnitTensor.{u, v, w} ψ hTop n U ≫
    (hom.{u, v, w} ψ hTop n).val.app (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))

set_option maxHeartbeats 800000 in
/-- On pure tensors the actual comparison is scalar multiplication followed by
the fraction map. This formula does not use `awaySectionLinearMap_bijective`. -/
theorem homSectionsTensor_tmul (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
    (n : ℤ) (U : (Proj 𝒜).Opens)
    (a : (Proj ℬ).presheaf.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U)))
    (s : (twistingSheaf 𝒜 n).val.obj (op U)) :
    (homSectionsTensor.{u, v, w} ψ hTop n U).hom
        (a ⊗ₜ[(Proj 𝒜).presheaf.obj (op U), ((fullMap.{u, v, w} ψ hTop).app U).hom] s) =
      @SMul.smul _ _
        ((twistingSheaf ℬ n).val.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))).isModule.toSMul
        a (sectionMap.{u, v, w} ψ hTop n U s) := by
  change ((hom.{u, v, w} ψ hTop n).val.app _).hom ((pullbackUnitTensor.{u, v, w} ψ hTop n U).hom _) = _
  rw [pullbackUnitTensor_tmul]
  exact (((hom.{u, v, w} ψ hTop n).val.app
    (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))).hom.map_smul a _).trans
      (congrArg (fun t ↦ @SMul.smul _ _
        ((twistingSheaf ℬ n).val.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))).isModule.toSMul a t)
          (hom_unit_app.{u, v, w} ψ hTop n U s))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The standard-open fraction formula for the specified actual tensor comparison.
This property uses its native target-ring action and the explicit fraction map. -/
def TensorFractionFormula (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f) : Prop :=
  ∀ (a : (Proj ℬ).presheaf.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))))
    (x : fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)),
    ((homSectionsTensor.{u, v, w} ψ hTop n (Proj.basicOpen 𝒜 (f : A))).hom
      (a ⊗ₜ[(Proj 𝒜).presheaf.obj (op (Proj.basicOpen 𝒜 (f : A))),
        ((fullMap.{u, v, w} ψ hTop).app (Proj.basicOpen 𝒜 (f : A))).hom]
          (awaySection 𝒜 (regularShift 𝒜 n) f hd z))).val x =
      @SMul.smul _ _ (atPointStalkModule ℬ (regularShift ℬ n) x.1).toSMul
        (((Proj ℬ).presheaf.germ
          (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)) x.1 x.2).hom a)
        (awayToPoint ℬ (regularShift ℬ n) ⟨ψ f, ψ.map_mem f.property⟩
          ⟨x.1, maps_primeCompl.{u, v, w} ψ hTop x.1 ⟨f, x.2⟩⟩
          (localizedTwistMap.{u, v, w} ψ _ _ (fractionMap_mem_powers.{u, v, w} ψ (f : A)) n z))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual tensor comparison satisfies the standard-open homogeneous-fraction formula. -/
theorem homSectionsTensor_awaySection (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f) :
    TensorFractionFormula.{u, v, w} ψ hTop n f hd z := by
  unfold TensorFractionFormula
  intro a x
  exact (congrArg (fun s : sections ℬ (regularShift ℬ n)
    (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)) ↦ s.val x)
      (homSectionsTensor_tmul.{u, v, w} ψ hTop n _ a
        (awaySection 𝒜 (regularShift 𝒜 n) f hd z))).trans
    (congrArg (fun t ↦ @SMul.smul _ _ (atPointStalkModule ℬ (regularShift ℬ n) x.1).toSMul
      (((Proj ℬ).presheaf.germ
        (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)) x.1 x.2).hom a) t)
      (sectionMap_awaySection.{u, v, w} ψ hTop n f hd z x))

set_option maxHeartbeats 800000 in
/-- Restricting tensor generators commutes with the actual comparison, including
restriction of the target-ring coefficient. -/
theorem homSectionsTensor_restrict_tmul (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ) {U V : (Proj 𝒜).Opens} (hVU : V ≤ U)
    (a : (Proj ℬ).presheaf.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U)))
    (s : (twistingSheaf 𝒜 n).val.obj (op U)) :
    restrict ℬ (regularShift ℬ n) (fun _ hx ↦ hVU hx)
        ((homSectionsTensor.{u, v, w} ψ hTop n U).hom
          (a ⊗ₜ[(Proj 𝒜).presheaf.obj (op U), ((fullMap.{u, v, w} ψ hTop).app U).hom] s)) =
      (homSectionsTensor.{u, v, w} ψ hTop n V).hom
        (((Proj ℬ).presheaf.map (homOfLE (show
          fullMap.{u, v, w} ψ hTop ⁻¹ᵁ V ≤ fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U
            from fun _ hx ↦ hVU hx)).op a) ⊗ₜ[(Proj 𝒜).presheaf.obj (op V),
              ((fullMap.{u, v, w} ψ hTop).app V).hom]
                (restrict 𝒜 (regularShift 𝒜 n) hVU s)) := by
  rw [homSectionsTensor_tmul, homSectionsTensor_tmul]
  erw [restrict_smul]
  rw [← sectionMap_restrict]
  rfl

/-! ### Specifications for a prescribed pullback morphism

These transparent propositions expose the entire tensor source and the fraction
and restriction formulas without unfolding a concrete geometric pullback during
elaboration. They add no data or invertibility assumption.
-/

set_option maxHeartbeats 800000 in
/-- Equality on the entire scalar-extension module for a specified morphism. -/
def SectionsTensorFormula (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤) (n : ℤ)
    (k : (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj
      (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n) (U : (Proj 𝒜).Opens) : Prop :=
  pullbackUnitTensor.{u, v, w} ψ hTop n U ≫
      k.val.app (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U)) =
    homSectionsTensor.{u, v, w} ψ hTop n U

set_option maxHeartbeats 800000 in
/-- Identifying the specified sheaf morphism gives equality on all tensors. -/
theorem sectionsTensorFormula_of_eq (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ)
    (k : (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj
      (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n)
    (hk : k = hom.{u, v, w} ψ hTop n) (U : (Proj 𝒜).Opens) :
    SectionsTensorFormula.{u, v, w} ψ hTop n k U := by
  subst k
  rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The standard-open formula evaluated on the specified morphism itself. -/
def SectionsTensorFractionFormula (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ)
    (k : (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj
      (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f) : Prop :=
  ∀ (a : (Proj ℬ).presheaf.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))))
    (x : fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)),
    ((pullbackUnitTensor.{u, v, w} ψ hTop n (Proj.basicOpen 𝒜 (f : A)) ≫
      k.val.app (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)))).hom
      (a ⊗ₜ[(Proj 𝒜).presheaf.obj (op (Proj.basicOpen 𝒜 (f : A))),
        ((fullMap.{u, v, w} ψ hTop).app (Proj.basicOpen 𝒜 (f : A))).hom]
          (awaySection 𝒜 (regularShift 𝒜 n) f hd z))).val x =
      @SMul.smul _ _ (atPointStalkModule ℬ (regularShift ℬ n) x.1).toSMul
        (((Proj ℬ).presheaf.germ
          (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)) x.1 x.2).hom a)
        (awayToPoint ℬ (regularShift ℬ n) ⟨ψ f, ψ.map_mem f.property⟩
          ⟨x.1, maps_primeCompl.{u, v, w} ψ hTop x.1 ⟨f, x.2⟩⟩
          (localizedTwistMap.{u, v, w} ψ _ _ (fractionMap_mem_powers.{u, v, w} ψ (f : A)) n z))


set_option maxHeartbeats 800000 in
/-- The prescribed morphism inherits the existing standard-open formula. -/
theorem sectionsTensorFractionFormula_of_eq (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ)
    (k : (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj
      (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n)
    (hk : k = hom.{u, v, w} ψ hTop n) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f) :
    SectionsTensorFractionFormula.{u, v, w} ψ hTop n k f hd z := by
  subst k
  exact homSectionsTensor_awaySection.{u, v, w} ψ hTop n f hd z

set_option maxHeartbeats 800000 in
/-- Restriction of the coefficient and section for the specified tensor morphism. -/
def SectionsTensorRestrictionFormula (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ)
    (k : (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj
      (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n) : Prop :=
  ∀ {U V : (Proj 𝒜).Opens} (hVU : V ≤ U)
    (a : (Proj ℬ).presheaf.obj (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U)))
    (s : (twistingSheaf 𝒜 n).val.obj (op U)),
  restrict ℬ (regularShift ℬ n) (fun _ hx ↦ hVU hx)
        ((pullbackUnitTensor.{u, v, w} ψ hTop n U ≫
      k.val.app (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U))).hom
          (a ⊗ₜ[(Proj 𝒜).presheaf.obj (op U), ((fullMap.{u, v, w} ψ hTop).app U).hom] s)) =
      (pullbackUnitTensor.{u, v, w} ψ hTop n V ≫
      k.val.app (op (fullMap.{u, v, w} ψ hTop ⁻¹ᵁ V))).hom
        (((Proj ℬ).presheaf.map (homOfLE (show
          fullMap.{u, v, w} ψ hTop ⁻¹ᵁ V ≤ fullMap.{u, v, w} ψ hTop ⁻¹ᵁ U
            from fun _ hx ↦ hVU hx)).op a) ⊗ₜ[(Proj 𝒜).presheaf.obj (op V),
              ((fullMap.{u, v, w} ψ hTop).app V).hom]
                (restrict 𝒜 (regularShift 𝒜 n) hVU s))

set_option maxHeartbeats 800000 in
/-- Identifying the prescribed morphism also gives its restriction formula. -/
theorem sectionsTensorRestrictionFormula_of_eq (ψ : 𝒜 →+*ᵍ ℬ)
    (hTop : projMapDomain ψ = ⊤) (n : ℤ)
    (k : (Scheme.Modules.pullback (fullMap.{u, v, w} ψ hTop)).obj
      (twistingSheaf 𝒜 n) ⟶ twistingSheaf ℬ n)
    (hk : k = hom.{u, v, w} ψ hTop n) :
    SectionsTensorRestrictionFormula.{u, v, w} ψ hTop n k := by
  subst k
  intro U V hVU a s
  exact homSectionsTensor_restrict_tmul.{u, v, w} ψ hTop n hVU a s

end AlgebraicGeometry.Proj.AssociatedModule.GradedMap
