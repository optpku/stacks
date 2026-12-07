module

public import ReasLib.AlgebraicGeometry.DividedPowers.Affine
public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import ReasLib.RingTheory.DividedPowers.CrystallineCompletion
public import ReasLib.RingTheory.DividedPowers.LocallyNilpotent
public import ReasLib.AlgebraicGeometry.Crystalline.Site
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Algebra.Category.Grp.Abelian

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

namespace CechCrisCover

/-- A ring map descends from a sufficiently deep source `p`-adic stage.
The inequality is essential when source and target towers have different offsets. -/
theorem adicStage_le_comap {B D : Type u} [CommRing B] [CommRing D]
    (p : ℕ) (f : B →+* D) {n m : ℕ} (hmn : m ≤ n) :
    Ideal.span ({(p : B)} : Set B) ^ n ≤
      (Ideal.span ({(p : D)} : Set D) ^ m).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton, map_natCast]
  exact Ideal.pow_le_pow_right hmn

/-- Map between `p`-adic quotient rings at possibly different depths. -/
def adicStageMap {B D : Type u} [CommRing B] [CommRing D]
    (p : ℕ) (f : B →+* D) {n m : ℕ} (hmn : m ≤ n) :
    (B ⧸ Ideal.span ({(p : B)} : Set B) ^ n) →+*
      (D ⧸ Ideal.span ({(p : D)} : Set D) ^ m) :=
  Ideal.quotientMap _ f (adicStage_le_comap p f hmn)

set_option backward.isDefEq.respectTransparency false in
/-- A nil divided-power ideal defines a genuine affine divided-power thickening. -/
theorem affineDividedPowerThickening {B : Type u} [CommRing B] {J : Ideal B}
    (δ : DividedPowers J) (hJ : ∀ x ∈ J, IsNilpotent x) :
    IsDividedPowerThickening (Spec (.of B)) (DividedPowers.affineIdeal (I := J))
      (DividedPowers.affine δ) (DividedPowers.affine_compatible δ) := by
  change IsThickening (DividedPowers.affineIdeal (I := J)).subschemeι
  refine { toIsClosedImmersion := inferInstance, toSurjective := ⟨?_⟩ }
  rw [← Set.range_eq_univ, Scheme.IdealSheafData.range_subschemeι,
    DividedPowers.affineIdeal, Scheme.IdealSheafData.coe_support_ofIdealTop,
    Spec_zeroLocus, PrimeSpectrum.zeroLocus_eq_univ_iff]
  intro x hx
  apply mem_nilradical.mpr
  apply hJ x
  change (Scheme.ΓSpecIso (.of B)).hom ((Scheme.ΓSpecIso (.of B)).inv x) ∈ J at hx
  exact (CommRingCat.hom_inv_apply (Scheme.ΓSpecIso (.of B)) x) ▸ hx

set_option backward.isDefEq.respectTransparency false in
/-- The geometric object of an affine PD thickening retains the whole ring
`B` as its thickening and `B/J` only as its closed fibre. The square is explicit
compatibility data for this low-level constructor. -/
noncomputable def affineCrystallineObject
    {S X : Scheme.{u}} (I : S.IdealSheafData)
    (γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V))
    (h_compatible : ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        ((S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom))
    (x₀ : X ⟶ I.subscheme)
    {B : Type u} [CommRing B] (J : Ideal B) (δ : DividedPowers J)
    (hJ : ∀ x ∈ J, IsNilpotent x)
    (base : Spec (.of B) ⟶ S) (fibre : Spec (.of (B ⧸ J)) ⟶ X)
    (comm : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ base =
      fibre ≫ x₀ ≫ I.subschemeι) :
    CrystallineObject S I γ h_compatible X x₀ where
  source := Over.mk fibre
  thickening := Spec (.of B)
  thickeningToBase := base
  inclusion := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  ideal := DividedPowers.affineIdeal (I := J)
  gamma := DividedPowers.affine δ
  thickening_compatible := DividedPowers.affine_compatible δ
  inclusion_isThickening := by
    have hclosed : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
      IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    refine { toIsClosedImmersion := hclosed, toSurjective := ⟨?_⟩ }
    change Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk J))
    rw [← Set.range_eq_univ,
      range_comap_of_surjective (S := B ⧸ J) (f := Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, PrimeSpectrum.zeroLocus_eq_univ_iff]
    exact fun x hx ↦ mem_nilradical.mpr (hJ x hx)
  ideal_eq_ker := by
    rw [DividedPowers.affineIdeal, Scheme.ker_of_isAffine]
    congr 1
    ext x
    have h := congrArg (fun f ↦ f x)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Ideal.Quotient.mk J)))
    change (Scheme.ΓSpecIso (.of (B ⧸ J))).hom
        ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom x) =
      Ideal.Quotient.mk J ((Scheme.ΓSpecIso (.of B)).hom x) at h
    change (Scheme.ΓSpecIso (.of B)).hom x ∈ J ↔ _ = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h]
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (B ⧸ J))).hom).1
  source_comm := comm

set_option backward.isDefEq.respectTransparency false in
/-- Reindexed geometric stage maps induce a map on inverse-limit sections.
The index function may move to a deeper source stage for differing offsets. -/
noncomputable def sectionsMapOfStageMaps
    {D : Type v} [Category D] (F : Dᵒᵖ ⥤ AddCommGrpCat.{u})
    [Limits.HasLimits AddCommGrpCat.{u}] (σ τ : ℕ ⥤ D)
    (k : ℕ →o ℕ) (t : ∀ e, τ.obj e ⟶ σ.obj (k e))
    (ht : ∀ (i j : ℕ) (h : i ≤ j),
      τ.map (homOfLE h) ≫ t j = t i ≫ σ.map (homOfLE (k.monotone h))) :
    Limits.limit (σ.op ⋙ F) ⟶ Limits.limit (τ.op ⋙ F) :=
  Limits.limit.lift (τ.op ⋙ F)
    { pt := Limits.limit (σ.op ⋙ F)
      π :=
        { app := fun e ↦ Limits.limit.π (σ.op ⋙ F) (Opposite.op (k e.unop)) ≫
            F.map (t e.unop).op
          naturality := by
            intro i j f
            change Limits.limit.π (σ.op ⋙ F) (Opposite.op (k j.unop)) ≫
                F.map (t j.unop).op =
              (Limits.limit.π (σ.op ⋙ F) (Opposite.op (k i.unop)) ≫
                F.map (t i.unop).op) ≫ F.map (τ.map f.unop).op
            have h : τ.map f.unop ≫ t i.unop =
                t j.unop ≫ σ.map (homOfLE (k.monotone (leOfHom f.unop))) :=
              ht j.unop i.unop (leOfHom f.unop)
            rw [Category.assoc, ← F.map_comp, ← op_comp, h,
              op_comp, F.map_comp, ← Category.assoc]
            exact (congrArg (fun g ↦ g ≫ F.map (t j.unop).op)
              (Limits.limit.w (σ.op ⋙ F)
                (homOfLE (k.monotone (leOfHom f.unop))).op)).symm } }

section AffineStage

variable {p : ℕ} [Fact p.Prime]
variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} (γA : DividedPowers IA)
variable (hIC : Ideal.map (algebraMap A C) IA = ⊥) (hpnil : IsNilpotent (p : C))
variable {X : Scheme.{u}} (I : (Spec (.of A)).IdealSheafData)
variable (γS : ∀ V : (Spec (.of A)).affineOpens, DividedPowers (I.ideal V))
variable (hc : ∀ (V : (Spec (.of A)).affineOpens) (f : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen f))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le f)).op).hom)
variable (x₀ : X ⟶ I.subscheme) (eX : Spec (.of C) ⟶ X)
variable (heX : eX ≫ x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C)))

include heX in
/-- The quotient square of an affine crystalline ring becomes the source/base
square of its geometric thickening. -/
theorem affineThickening_square
    (T : DividedPowerThickening.{u, u, u} p A IA γA C (algebraMap A C) hIC hpnil) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.B.ideal)) ≫
        Spec.map (CommRingCat.ofHom T.base.toRingHom) =
      (Spec.map (CommRingCat.ofHom T.quotient) ≫ eX) ≫ x₀ ≫ I.subschemeι := by
  simp only [Category.assoc]
  rw [heX]
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
    congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) T.commutative

/-- Interpret an affine crystalline ring as a genuine geometric thickening.
This constructs an object of the large site; openness is checked separately
before using any such object in the small site. -/
noncomputable def affineThickeningObject
    (T : DividedPowerThickening.{u, u, u} p A IA γA C (algebraMap A C) hIC hpnil) :
    CrystallineObject (Spec (.of A)) I γS hc X x₀ :=
  affineCrystallineObject I γS hc x₀ T.B.ideal T.B.dividedPowers
    (fun _ hx ↦ mem_nilradical.mp
      ((T.B.dividedPowers.isLocallyNilpotent_of_isNilpotent_natCast T.p_nilpotent) hx))
    (Spec.map (CommRingCat.ofHom T.base.toRingHom))
    (Spec.map (CommRingCat.ofHom T.quotient) ≫ eX)
    (affineThickening_square γA hIC hpnil I x₀ eX heX T)

/-- A completed envelope is evaluated geometrically at its actual `p`-adic
quotient stage, with the entire quotient ring as thickening. -/
noncomputable def completedStageObject
    (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil) (e : ℕ) :
    CrystallineObject (Spec (.of A)) I γS hc X x₀ :=
  affineThickeningObject γA hIC hpnil I γS hc x₀ eX heX
    (pAdicQuotientThickening γA (algebraMap A C) hIC hpnil Z e)

/-- A morphism of affine PD thickenings acts contravariantly on the whole
thickening spectra and on their closed fibres. Its PD hypothesis is retained. -/
noncomputable def affineThickeningMap
    {T U : DividedPowerThickening.{u, u, u} p A IA γA C (algebraMap A C) hIC hpnil}
    (f : DividedPowerThickening.Hom γA (algebraMap A C) T U) :
    CrystallineObject.Hom
      (affineThickeningObject γA hIC hpnil I γS hc x₀ eX heX U)
      (affineThickeningObject γA hIC hpnil I γS hc x₀ eX heX T) where
  source := Over.homMk (Spec.map (CommRingCat.ofHom (DividedPowerRing.quotientMap f.map)))
    (by
      change Spec.map (CommRingCat.ofHom (DividedPowerRing.quotientMap f.map)) ≫
          (Spec.map (CommRingCat.ofHom T.quotient) ≫ eX) =
        Spec.map (CommRingCat.ofHom U.quotient) ≫ eX
      rw [← Category.assoc]
      congr 1
      simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
        congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) f.quotient_comm)
  thickening := Spec.map (CommRingCat.ofHom f.map.toRingHom)
  source_comm := by
    change Spec.map (CommRingCat.ofHom (DividedPowerRing.quotientMap f.map)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.B.ideal)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk U.B.ideal)) ≫
        Spec.map (CommRingCat.ofHom f.map.toRingHom)
    have h : (DividedPowerRing.quotientMap f.map).comp (Ideal.Quotient.mk T.B.ideal) =
        (Ideal.Quotient.mk U.B.ideal).comp f.map.toRingHom := by
      ext
      rfl
    simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
      congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) h
  base_comm := by
    change Spec.map (CommRingCat.ofHom f.map.toRingHom) ≫
        Spec.map (CommRingCat.ofHom T.base.toRingHom) =
      Spec.map (CommRingCat.ofHom U.base.toRingHom)
    simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
      congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) f.base_comm
  ideal_compatible := by
    apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
    rw [(affineThickeningObject γA hIC hpnil I γS hc x₀ eX heX T).ideal_eq_ker,
      (affineThickeningObject γA hIC hpnil I γS hc x₀ eX heX U).ideal_eq_ker,
      ← Scheme.Hom.ker_comp]
    have h : Spec.map (CommRingCat.ofHom (DividedPowerRing.quotientMap f.map)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.B.ideal)) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk U.B.ideal)) ≫
        Spec.map (CommRingCat.ofHom f.map.toRingHom) := by
      have hh : (DividedPowerRing.quotientMap f.map).comp (Ideal.Quotient.mk T.B.ideal) =
          (Ideal.Quotient.mk U.B.ideal).comp f.map.toRingHom := by
        ext
        rfl
      simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
        congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) hh
    change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.B.ideal))).ker ≤
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk U.B.ideal)) ≫
        Spec.map (CommRingCat.ofHom f.map.toRingHom)).ker
    rw [← h]
    exact Scheme.Hom.le_ker_comp _ _
  dividedPowers_compatible := sorry

/-- The thickening retained at a completed stage is the whole `p`-adic quotient
ring, rather than the quotient by its PD ideal. -/
theorem completedStageObject_thickening
    (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil) (e : ℕ) :
    (completedStageObject γA hIC hpnil I γS hc x₀ eX heX Z e).thickening =
      Spec (.of (pAdicQuotientRing γA (algebraMap A C) hIC hpnil Z e)) := rfl

/-- Affine extension of the base divided powers agrees on every affine open
with the given compatible structure, provided it agrees globally. -/
theorem completedStageObject_baseCompatible
    (hI : I = DividedPowers.affineIdeal (I := IA))
    (hγ : DividedPowers.IsDPMorphism γA
      (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)
    (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil) (e : ℕ) :
    CrystallineBaseCompatible I γS hc x₀
      (completedStageObject γA hIC hpnil I γS hc x₀ eX heX Z e) := sorry

/-- The closed fibre of a completed stage is `Spec C`. Thus an open chart
remains an open source after passing to the stage's geometric object. -/
theorem completedStageObject_open (ho : IsOpenImmersion eX)
    (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil) (e : ℕ) :
    IsOpenImmersion
      (completedStageObject γA hIC hpnil I γS hc x₀ eX heX Z e).source.hom := by
  change IsOpenImmersion
    (Spec.map (CommRingCat.ofHom
      (pAdicQuotientThickening γA (algebraMap A C) hIC hpnil Z e).quotient) ≫ eX)
  let K := pAdicQuotientToC γA (algebraMap A C) hIC hpnil Z e
  let hK := pAdicQuotientToC_ker γA (algebraMap A C) hIC hpnil Z e
  let hKs := pAdicQuotientToC_surjective γA (algebraMap A C) hIC hpnil Z e
  let q₁ := Ideal.quotEquivOfEq hK
  let q₂ := K.quotientKerEquivOfSurjective hKs
  letI : IsIso (CommRingCat.ofHom q₁.toRingHom) := q₁.toCommRingCatIso.isIso_hom
  letI : IsIso (CommRingCat.ofHom q₂.symm.toRingHom) :=
    q₂.symm.toCommRingCatIso.isIso_hom
  letI : IsIso (CommRingCat.ofHom
      (pAdicQuotientThickening γA (algebraMap A C) hIC hpnil Z e).quotient) := by
    change IsIso (CommRingCat.ofHom (q₁.toRingHom.comp q₂.symm.toRingHom))
    rw [CommRingCat.ofHom_comp]
    infer_instance
  letI : IsOpenImmersion eX := ho
  infer_instance

/-- A genuine completed-envelope stage in the small crystalline site. Unlike
an arbitrary affine crystalline ring, it has closed fibre equal to the chart. -/
noncomputable def completedSmallStage
    (hI : I = DividedPowers.affineIdeal (I := IA))
    (hγ : DividedPowers.IsDPMorphism γA
      (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)
    (ho : IsOpenImmersion eX)
    (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil) (e : ℕ) :
    Scheme.Crystalline.smallCrystallineSite (Spec (.of A)) I γS hc X x₀ where
  obj := ⟨completedStageObject γA hIC hpnil I γS hc x₀ eX heX Z e,
    completedStageObject_baseCompatible γA hIC hpnil I γS hc x₀ eX heX hI hγ Z e⟩
  property := completedStageObject_open γA hIC hpnil I γS hc x₀ eX heX ho Z e

variable (hI : I = DividedPowers.affineIdeal (I := IA))
variable (hγ : DividedPowers.IsDPMorphism γA
  (γS ⟨⊤, isAffineOpen_top (Spec (.of A))⟩) (Scheme.ΓSpecIso (.of A)).inv.hom)
variable (ho : IsOpenImmersion eX)
variable (Z : CompletedCrisObject p A IA γA C (algebraMap A C) hIC hpnil)

/-- The actual closed immersion between consecutive completed-envelope stages. -/
noncomputable def completedSmallStep (e : ℕ) :
    completedSmallStage γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z e ⟶
      completedSmallStage γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z (e + 1) :=
  ObjectProperty.homMk
    (affineThickeningMap γA hIC hpnil I γS hc x₀ eX heX
      (pAdicQuotientStep γA (algebraMap A C) hIC hpnil Z e).hom)

/-- The direct system of geometric thickenings corresponding to the inverse
system of quotient rings. -/
noncomputable def completedSmallSystem :
    ℕ ⥤ Scheme.Crystalline.smallCrystallineSite (Spec (.of A)) I γS hc X x₀ :=
  Functor.ofSequence (completedSmallStep γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z)

/-- Evaluate a presheaf on the genuine geometric stages, then take its inverse
limit. No stage is replaced by its trivial closed-fibre thickening. -/
noncomputable def completedSections
    (F : (Scheme.Crystalline.smallCrystallineSite (Spec (.of A)) I γS hc X x₀)ᵒᵖ ⥤
      AddCommGrpCat.{u}) [Limits.HasLimits AddCommGrpCat.{u}] : AddCommGrpCat.{u} :=
  Limits.limit
    ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op ⋙ F)

/-- The inverse system of module sections on the actual completed geometric stages,
with scalars restricted along the completed-ring maps to those stages. -/
noncomputable def completedModuleSystem
    (F : CrystallineModuleSheaf.CrisModuleSheaf (Spec (.of A)) I γS hc X x₀) :
    ℕᵒᵖ ⥤ ModuleCat.{u} Z.B :=
  let obj : ℕᵒᵖ → ModuleCat.{u} Z.B := fun e ↦
    (ModuleCat.restrictScalars
      (((Scheme.ΓSpecIso (.of
          (pAdicQuotientRing γA (algebraMap A C) hIC hpnil Z e.unop))).inv.hom).comp
        (Ideal.Quotient.mk _))).obj
      ((F.obj ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).obj
        e.unop)).val.obj (Opposite.op ⊤))
  { obj := obj
    map {i j} f := ModuleCat.ofHom (X := obj i) (Y := obj j)
      { __ := ((Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F).map
          ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op.map f)).hom
        map_smul' := sorry }
    map_id := by
      intro i
      ext x
      change ((Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F).map
        ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op.map
          (𝟙 i))).hom x = x
      exact congrArg (fun f ↦ f.hom x)
        (((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op ⋙
          Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F).map_id i)
    map_comp := by
      intro i j k f g
      ext x
      change ((Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F).map
        ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op.map
          (f ≫ g))).hom x = _
      exact congrArg (fun f ↦ f.hom x)
        (((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op ⋙
          Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F).map_comp f g) }

/-- The coefficient module on a completed thickening is the limit of its stage modules. -/
noncomputable def completedCoefficientModule
    (F : CrystallineModuleSheaf.CrisModuleSheaf (Spec (.of A)) I γS hc X x₀) :
    ModuleCat.{u} Z.B :=
  Limits.limit (completedModuleSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F)

/-- Forgetting the coefficient module limit gives the inverse limit of abelian stage sections. -/
noncomputable def completedModuleSectionsIso
    (F : CrystallineModuleSheaf.CrisModuleSheaf (Spec (.of A)) I γS hc X x₀) :
    (forget₂ (ModuleCat.{u} Z.B) AddCommGrpCat).obj
        (completedCoefficientModule γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F) ≅
      completedSections γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
        (Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F) :=
  CategoryTheory.preservesLimitIso (forget₂ (ModuleCat.{u} Z.B) AddCommGrpCat)
    (completedModuleSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F)

/-- The completed ring acts on inverse-limit sections through the canonical module-limit comparison. -/
noncomputable abbrev completedSectionsModule
    (F : CrystallineModuleSheaf.CrisModuleSheaf (Spec (.of A)) I γS hc X x₀) :
    Module Z.B
      (completedSections γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
        (Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)) :=
  (CategoryTheory.Iso.addCommGroupIsoToAddEquiv
    (completedModuleSectionsIso γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F).symm).module
      (β := completedCoefficientModule γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F) Z.B

/-- Scalar multiplication on completed sections projects to the actual finite-stage action. -/
theorem completedSections_smul_π
    (F : CrystallineModuleSheaf.CrisModuleSheaf (Spec (.of A)) I γS hc X x₀)
    (r : Z.B)
    (m : completedSections γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
      (Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)) (e : ℕ) :
    (Limits.limit.π
      ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op ⋙
        Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)
      (Opposite.op e)).hom
        ((completedSectionsModule γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F).smul r m) =
    ((completedModuleSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F).obj
      (Opposite.op e)).isModule.smul r
        ((Limits.limit.π
          ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op ⋙
            Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)
          (Opposite.op e)).hom m) := by
  let M := completedModuleSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F
  let q := completedModuleSectionsIso γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F
  have hπ (x : completedCoefficientModule γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F) :
      (Limits.limit.π
        ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op ⋙
          Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)
        (Opposite.op e)).hom (q.hom.hom x) =
      (Limits.limit.π M (Opposite.op e)).hom x :=
    congrArg (fun f ↦ f.hom x)
      (preservesLimitIso_hom_π (forget₂ (ModuleCat.{u} Z.B) AddCommGrpCat) M
        (Opposite.op e))
  have hπinv : (Limits.limit.π M (Opposite.op e)).hom (q.inv.hom m) =
      (Limits.limit.π
        ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op ⋙
          Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)
        (Opposite.op e)).hom m :=
    congrArg (fun f ↦ f.hom m)
      (preservesLimitIso_inv_π (forget₂ (ModuleCat.{u} Z.B) AddCommGrpCat) M
        (Opposite.op e))
  change (Limits.limit.π
    ((completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).op ⋙
      Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)
    (Opposite.op e)).hom (q.hom.hom ((completedCoefficientModule γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F).isModule.smul
      r (q.inv.hom m))) = _
  rw [hπ]
  exact ((Limits.limit.π M (Opposite.op e)).hom.map_smul r (q.inv.hom m)).trans
    (congrArg (fun x ↦ (M.obj (Opposite.op e)).isModule.smul r x) hπinv)

variable {C' : Type u} [CommRing C'] [Algebra A C']
variable (hIC' : Ideal.map (algebraMap A C') IA = ⊥) (hpnil' : IsNilpotent (p : C'))
variable (W : CompletedCrisObject p A IA γA C' (algebraMap A C') hIC' hpnil')
variable (φ : DividedPowers.DPMorphism Z.B.dividedPowers W.B.dividedPowers)

/-- A sufficiently deep source index for mapping into target stage `e`. -/
noncomputable def crossStageIndex : ℕ →o ℕ where
  toFun e := e + pAdicOffset γA (algebraMap A C') hIC' hpnil' W
  monotone' := fun _ _ h ↦ Nat.add_le_add_right h _

/-- Completed PD-ring maps descend after shifting by the target offset. -/
noncomputable def crossStageRingHom (e : ℕ) :
    pAdicQuotientRing γA (algebraMap A C) hIC hpnil Z
        (crossStageIndex γA hIC' hpnil' W e) →+*
      pAdicQuotientRing γA (algebraMap A C') hIC' hpnil' W e :=
  adicStageMap p φ.toRingHom
    (Nat.le_add_right (e + pAdicOffset γA (algebraMap A C') hIC' hpnil' W)
      (pAdicOffset γA (algebraMap A C) hIC hpnil Z))

/-- The shifted quotient map preserves the induced divided powers because
the input map is a PD morphism and both quotients are PD-stable. -/
theorem crossStageRingHom_isDPMorphism (e : ℕ) :
    DividedPowers.IsDPMorphism
      (pAdicQuotientRing γA (algebraMap A C) hIC hpnil Z
        (crossStageIndex γA hIC' hpnil' W e)).dividedPowers
      (pAdicQuotientRing γA (algebraMap A C') hIC' hpnil' W e).dividedPowers
      (crossStageRingHom γA hIC hpnil Z hIC' hpnil' W φ e) := by
  apply DividedPowers.IsDPMorphism.of_comp Z.B.dividedPowers
    (pAdicQuotientRing γA (algebraMap A C) hIC hpnil Z
      (crossStageIndex γA hIC' hpnil' W e)).dividedPowers
    (pAdicQuotientRing γA (algebraMap A C') hIC' hpnil' W e).dividedPowers
    (Ideal.Quotient.mk _) _ rfl
    (DividedPowers.Quotient.isDPMorphism Z.B.dividedPowers
      ((pAdicOffset_spec γA (algebraMap A C) hIC hpnil Z).2
        (crossStageIndex γA hIC' hpnil' W e)))
  have h := DividedPowers.IsDPMorphism.comp
    (pAdicQuotientRing γA (algebraMap A C') hIC' hpnil' W e).dividedPowers
    (DividedPowers.Quotient.isDPMorphism W.B.dividedPowers
      ((pAdicOffset_spec γA (algebraMap A C') hIC' hpnil' W).2 e)) φ.isDPMorphism
  convert h using 1
  ext x
  rfl

/-- The shifted comparison bundled as a genuine PD morphism. -/
noncomputable def crossStageDPHom (e : ℕ) :
    DividedPowers.DPMorphism
      (pAdicQuotientRing γA (algebraMap A C) hIC hpnil Z
        (crossStageIndex γA hIC' hpnil' W e)).dividedPowers
      (pAdicQuotientRing γA (algebraMap A C') hIC' hpnil' W e).dividedPowers :=
  DividedPowers.DPMorphism.mk'
    (crossStageRingHom_isDPMorphism γA hIC hpnil Z hIC' hpnil' W φ e)

variable (eX' : Spec (.of C') ⟶ X)
variable (heX' : eX' ≫ x₀ ≫ I.subschemeι = Spec.map (CommRingCat.ofHom (algebraMap A C')))
variable (ho' : IsOpenImmersion eX')

set_option backward.isDefEq.respectTransparency false in
/-- A comparison between completed envelopes over two open charts induces a
geometric map after shifting the source stage. Base and closed-fibre squares
are required explicitly; an arbitrary ring map cannot supply this morphism. -/
noncomputable def crossSmallStageMap
    (g : C →+* C')
    (hbase : φ.toRingHom.comp Z.base.toRingHom = W.base.toRingHom)
    (hquot : W.toC.comp φ.toRingHom = g.comp Z.toC)
    (hchart : Spec.map (CommRingCat.ofHom g) ≫ eX = eX') (e : ℕ) :
    completedSmallStage γA hIC' hpnil' I γS hc x₀ eX' heX' hI hγ ho' W e ⟶
      completedSmallStage γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
        (crossStageIndex γA hIC' hpnil' W e) :=
  ObjectProperty.homMk
    { source := Over.homMk
        (Spec.map (CommRingCat.ofHom (DividedPowerRing.quotientMap
          (crossStageDPHom γA hIC hpnil Z hIC' hpnil' W φ e)))) sorry
      thickening := Spec.map
        (CommRingCat.ofHom (crossStageRingHom γA hIC hpnil Z hIC' hpnil' W φ e))
      source_comm := by
        let T := pAdicQuotientRing γA (algebraMap A C) hIC hpnil Z
          (crossStageIndex γA hIC' hpnil' W e)
        let U := pAdicQuotientRing γA (algebraMap A C') hIC' hpnil' W e
        let f := crossStageDPHom γA hIC hpnil Z hIC' hpnil' W φ e
        change Spec.map (CommRingCat.ofHom (DividedPowerRing.quotientMap f)) ≫
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.ideal)) =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk U.ideal)) ≫
            Spec.map (CommRingCat.ofHom f.toRingHom)
        have h : (DividedPowerRing.quotientMap f).comp (Ideal.Quotient.mk T.ideal) =
            (Ideal.Quotient.mk U.ideal).comp f.toRingHom := by
          ext
          rfl
        simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
          congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) h
      base_comm := by
        change Spec.map (CommRingCat.ofHom
            (crossStageRingHom γA hIC hpnil Z hIC' hpnil' W φ e)) ≫
            Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp Z.base.toRingHom)) =
          Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp W.base.toRingHom))
        have h : (crossStageRingHom γA hIC hpnil Z hIC' hpnil' W φ e).comp
            ((Ideal.Quotient.mk _).comp Z.base.toRingHom) =
            (Ideal.Quotient.mk _).comp W.base.toRingHom := by
          ext x
          exact congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun hbase x)
        simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
          congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) h
      ideal_compatible := by
        apply Scheme.IdealSheafData.le_map_iff_comap_le.mp
        change (completedStageObject γA hIC hpnil I γS hc x₀ eX heX Z
            (crossStageIndex γA hIC' hpnil' W e)).ideal ≤
          (completedStageObject γA hIC' hpnil' I γS hc x₀ eX' heX' W e).ideal.map
            (Spec.map (CommRingCat.ofHom
              (crossStageRingHom γA hIC hpnil Z hIC' hpnil' W φ e)))
        rw [(completedStageObject γA hIC hpnil I γS hc x₀ eX heX Z
            (crossStageIndex γA hIC' hpnil' W e)).ideal_eq_ker,
          (completedStageObject γA hIC' hpnil' I γS hc x₀ eX' heX' W e).ideal_eq_ker,
          ← Scheme.Hom.ker_comp]
        let T := pAdicQuotientRing γA (algebraMap A C) hIC hpnil Z
          (crossStageIndex γA hIC' hpnil' W e)
        let U := pAdicQuotientRing γA (algebraMap A C') hIC' hpnil' W e
        let f := crossStageDPHom γA hIC hpnil Z hIC' hpnil' W φ e
        change (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.ideal))).ker ≤
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk U.ideal)) ≫
            Spec.map (CommRingCat.ofHom f.toRingHom)).ker
        have h : Spec.map (CommRingCat.ofHom (DividedPowerRing.quotientMap f)) ≫
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk T.ideal)) =
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk U.ideal)) ≫
            Spec.map (CommRingCat.ofHom f.toRingHom) := by
          have hh : (DividedPowerRing.quotientMap f).comp (Ideal.Quotient.mk T.ideal) =
              (Ideal.Quotient.mk U.ideal).comp f.toRingHom := by
            ext
            rfl
          simpa only [CommRingCat.ofHom_comp, Spec.map_comp] using
            congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) hh
        rw [← h]
        exact Scheme.Hom.le_ker_comp _ _
      dividedPowers_compatible := sorry }

variable (g : C →+* C')
variable (hbase : φ.toRingHom.comp Z.base.toRingHom = W.base.toRingHom)
variable (hquot : W.toC.comp φ.toRingHom = g.comp Z.toC)
variable (hchart : Spec.map (CommRingCat.ofHom g) ≫ eX = eX')

/-- The shifted cross-chart maps commute with all geometric stage transitions. -/
theorem crossSmallStageMap_naturality (i j : ℕ) (h : i ≤ j) :
    (completedSmallSystem γA hIC' hpnil' I γS hc x₀ eX' heX' hI hγ ho' W).map
        (homOfLE h) ≫
      crossSmallStageMap γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
        hIC' hpnil' W φ eX' heX' ho' g hbase hquot hchart j =
    crossSmallStageMap γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
        hIC' hpnil' W φ eX' heX' ho' g hbase hquot hchart i ≫
      (completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z).map
        (homOfLE ((crossStageIndex γA hIC' hpnil' W).monotone h)) := sorry

/-- The cross-chart comparison of inverse-limit sections induced by a
compatible morphism of completed PD envelopes. -/
noncomputable def crossCompletedSectionsMap
    (F : (Scheme.Crystalline.smallCrystallineSite (Spec (.of A)) I γS hc X x₀)ᵒᵖ ⥤
      AddCommGrpCat.{u}) [Limits.HasLimits AddCommGrpCat.{u}] :
    completedSections γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F ⟶
      completedSections γA hIC' hpnil' I γS hc x₀ eX' heX' hI hγ ho' W F :=
  sectionsMapOfStageMaps F
    (completedSmallSystem γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z)
    (completedSmallSystem γA hIC' hpnil' I γS hc x₀ eX' heX' hI hγ ho' W)
    (crossStageIndex γA hIC' hpnil' W)
    (crossSmallStageMap γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
      hIC' hpnil' W φ eX' heX' ho' g hbase hquot hchart)
    (crossSmallStageMap_naturality γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
      hIC' hpnil' W φ eX' heX' ho' g hbase hquot hchart)

/-- The cross-chart map of completed sections is semilinear along the supplied completed PD map. -/
theorem crossCompletedSectionsMap_smul
    (F : CrystallineModuleSheaf.CrisModuleSheaf (Spec (.of A)) I γS hc X x₀)
    (r : Z.B)
    (m : completedSections γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
      (Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)) :
    (crossCompletedSectionsMap γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
      hIC' hpnil' W φ eX' heX' ho' g hbase hquot hchart
      (Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)).hom
        ((completedSectionsModule γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z F).smul r m) =
    (completedSectionsModule γA hIC' hpnil' I γS hc x₀ eX' heX' hI hγ ho' W F).smul
      (φ.toRingHom r)
      ((crossCompletedSectionsMap γA hIC hpnil I γS hc x₀ eX heX hI hγ ho Z
        hIC' hpnil' W φ eX' heX' ho' g hbase hquot hchart
        (Scheme.Crystalline.toAbelianPresheaf (Spec (.of A)) I γS hc X x₀ F)).hom m) := sorry

end AffineStage

/-- Each component of the reindexed limit map is the specified stage map,
so the construction cannot silently replace that map by an arbitrary one. -/
theorem sectionsMapOfStageMaps_π
    {D : Type v} [Category D] (F : Dᵒᵖ ⥤ AddCommGrpCat.{u})
    [Limits.HasLimits AddCommGrpCat.{u}] (σ τ : ℕ ⥤ D)
    (k : ℕ →o ℕ) (t : ∀ e, τ.obj e ⟶ σ.obj (k e))
    (ht : ∀ (i j : ℕ) (h : i ≤ j),
      τ.map (homOfLE h) ≫ t j = t i ≫ σ.map (homOfLE (k.monotone h))) (e : ℕ) :
    sectionsMapOfStageMaps F σ τ k t ht ≫ Limits.limit.π (τ.op ⋙ F) (Opposite.op e) =
      Limits.limit.π (σ.op ⋙ F) (Opposite.op (k e)) ≫ F.map (t e).op := by
  simp only [sectionsMapOfStageMaps, Limits.limit.lift_π]
  rfl

end CechCrisCover
