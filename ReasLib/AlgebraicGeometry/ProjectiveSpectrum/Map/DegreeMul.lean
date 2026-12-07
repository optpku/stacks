module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic
import Mathlib.Tactic.IrreducibleDef

/-!
# Degree-multiplying ring maps and the induced morphisms of `Proj`

A ring homomorphism that multiplies degrees by a fixed integer `e ≥ 1` is not a
`GradedRingHom` unless `e = 1`. The degree-multiplying bundle records that morphism type together with
the open domain and glued scheme morphism it induces on projective spectra.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open HomogeneousLocalization

noncomputable section

universe u

namespace AlgebraicGeometry

variable {A B σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {e : ℕ}

/-- A ring homomorphism between `ℕ`-graded rings which multiplies degrees by a fixed
integer `e ≥ 1`. -/
structure DegreeMulHom (𝒜 : ℕ → σ) (ℬ : ℕ → τ) (e : ℕ) extends A →+* B where
  /-- The degree multiplier is at least one. -/
  one_le_degree : 1 ≤ e
  /-- Homogeneous elements of degree `d` are sent into degree `d * e`. -/
  map_mem : ∀ {d : ℕ} {x : A}, x ∈ 𝒜 d → toRingHom x ∈ ℬ (d * e)

namespace DegreeMulHom

/-- Package a ring homomorphism that multiplies degrees by `e` as a `DegreeMulHom`. -/
def ofRingHom {e : ℕ} (f : A →+* B) (he : 1 ≤ e)
    (hmem : ∀ {d : ℕ} {x : A}, x ∈ 𝒜 d → f x ∈ ℬ (d * e)) :
    DegreeMulHom 𝒜 ℬ e where
  toRingHom := f
  one_le_degree := he
  map_mem := hmem

/-- The underlying ring homomorphism of `ofRingHom` is the given map. -/
theorem ofRingHom_toRingHom {e : ℕ} (f : A →+* B) (he : 1 ≤ e)
    (hmem : ∀ {d : ℕ} {x : A}, x ∈ 𝒜 d → f x ∈ ℬ (d * e)) :
    (ofRingHom f he hmem).toRingHom = f := rfl

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- A `DegreeMulHom` is determined by its underlying ring homomorphism. -/
theorem toRingHom_injective {e : ℕ} :
    Function.Injective (toRingHom : DegreeMulHom 𝒜 ℬ e → A →+* B) := by
  intro f g h
  cases f
  cases g
  cases h
  rfl

/-- The image of a power of `f` is a power of the image of `f`. -/
theorem toRingHom_mem_powers (ψ : DegreeMulHom 𝒜 ℬ e) {f : A} {x : A}
    (hx : x ∈ Submonoid.powers f) :
    ψ.toRingHom x ∈ Submonoid.powers (ψ.toRingHom f) := by
  obtain ⟨n, rfl⟩ := hx
  exact ⟨n, (map_pow ψ.toRingHom f n).symm⟩

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- Multiplying the source degree by `e` recovers the target degree of an `n`-fold multiple. -/
theorem map_mem_nsmul (ψ : DegreeMulHom 𝒜 ℬ e) {d n : ℕ} {x : A}
    (hx : x ∈ 𝒜 (n • d)) : ψ.toRingHom x ∈ ℬ (n • (d * e)) := by
  simpa only [nsmul_eq_mul, Nat.mul_assoc] using ψ.map_mem hx

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- When `e = 1`, membership in degree `d * 1` is membership in degree `d`. -/
theorem map_mem_degree_one (ψ : DegreeMulHom 𝒜 ℬ 1) {d : ℕ} {x : A}
    (hx : x ∈ 𝒜 d) : ψ.toRingHom x ∈ ℬ d := by
  simpa only [Nat.mul_one] using ψ.map_mem hx

/-- The `e = 1` case is an ordinary homomorphism of graded rings. -/
def toGradedRingHom (ψ : DegreeMulHom 𝒜 ℬ 1) : 𝒜 →+*ᵍ ℬ where
  toRingHom := ψ.toRingHom
  map_mem := map_mem_degree_one ψ

end DegreeMulHom

namespace PositiveHomogeneous

/-- Transport a positive homogeneous element along a degree-multiplying ring map. -/
def degreeMulMap (ψ : DegreeMulHom 𝒜 ℬ e) (f : PositiveHomogeneous 𝒜) :
    PositiveHomogeneous ℬ where
  val := ψ.toRingHom f.val
  degree := f.degree * e
  degree_pos := Nat.mul_pos f.degree_pos (Nat.succ_le_iff.mp ψ.one_le_degree)
  mem_degree := ψ.map_mem f.mem_degree

end PositiveHomogeneous

namespace DegreeMulHom

/-- The open `U = ⋃_{f ∈ R₊ homogeneous} D₊(ψ(f)) ⊆ Proj ℬ` on which `ψ` induces a
morphism of projective spectra. -/
abbrev domain (ψ : DegreeMulHom 𝒜 ℬ e) : (Proj ℬ).Opens :=
  iSup fun f : PositiveHomogeneous 𝒜 ↦ Proj.basicOpen ℬ (ψ.toRingHom f.val)

/-- A positive homogeneous basic open is contained in the induced domain. -/
theorem basicOpen_le_domain (ψ : DegreeMulHom 𝒜 ℬ e)
    {f : A} {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d) :
    Proj.basicOpen ℬ (ψ.toRingHom f) ≤ domain ψ := by
  exact le_iSup (fun g : PositiveHomogeneous 𝒜 ↦ Proj.basicOpen ℬ (ψ.toRingHom g.val))
    ⟨f, d, hd, hf⟩

/-- A point of `Proj ℬ` lies in the induced domain if and only if some positive-degree
homogeneous element of `𝒜` is sent outside the corresponding homogeneous ideal. -/
theorem mem_domain_iff (ψ : DegreeMulHom 𝒜 ℬ e) (p : Proj ℬ) :
    p ∈ domain ψ ↔
      ∃ f : A, ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d ∧ ψ.toRingHom f ∉ p.asHomogeneousIdeal := by
  constructor
  · intro hp
    obtain ⟨f, hf⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    exact ⟨f.val, f.degree, f.degree_pos, f.mem_degree, hf⟩
  · rintro ⟨f, d, hd, hf, hp⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, d, hd, hf⟩, hp⟩

/-- Membership in the induced domain is equivalent to the irrelevant ideal of `𝒜` not
being contained in the comap of the point. -/
theorem mem_domain_iff_not_irrelevant_le (ψ : DegreeMulHom 𝒜 ℬ e) (p : Proj ℬ) :
    p ∈ domain ψ ↔
      ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
          p.asHomogeneousIdeal.toIdeal.comap ψ.toRingHom := by
  rw [mem_domain_iff]
  constructor
  · rintro ⟨f, d, hd, hf, hp⟩ hle
    exact hp (hle (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hf))
  · intro hp
    by_contra! H
    apply hp
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro d hd f hf
    exact H f d hd hf

/-- A positive degree multiplier intertwines the homogeneous projections, since distinct
source degrees still have distinct target degrees. -/
theorem map_proj (ψ : DegreeMulHom 𝒜 ℬ e) (d : ℕ) (x : A) :
    ψ.toRingHom (GradedRing.proj 𝒜 d x) =
      GradedRing.proj ℬ (d * e) (ψ.toRingHom x) := by
  classical
  have hcomponent (i : ℕ) (y : A) (hy : y ∈ 𝒜 i) :
      GradedRing.proj ℬ (d * e) (ψ.toRingHom y) =
        ψ.toRingHom (GradedRing.proj 𝒜 d y) := by
    by_cases h : i = d
    · subst i
      simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hy,
        DirectSum.decompose_of_mem_same _ (ψ.map_mem hy)]
    · have he : e ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_one.trans_le ψ.one_le_degree)
      have h' : i * e ≠ d * e := fun hi ↦ h (mul_right_cancel₀ he hi)
      simp only [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ hy h,
        DirectSum.decompose_of_mem_ne _ (ψ.map_mem hy) h', map_zero]
  conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum, map_sum]
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hcomponent i _ (SetLike.coe_mem _)).symm

/-- The inverse image of a homogeneous prime ideal along a positive degree-multiplying
map is homogeneous. -/
theorem comap_isHomogeneous (ψ : DegreeMulHom 𝒜 ℬ e) (p : Proj ℬ) :
    (p.asHomogeneousIdeal.toIdeal.comap ψ.toRingHom).IsHomogeneous 𝒜 := by
  intro d x hx
  change ψ.toRingHom (GradedRing.proj 𝒜 d x) ∈ p.asHomogeneousIdeal
  rw [map_proj]
  exact p.asHomogeneousIdeal.isHomogeneous (d * e) hx

/-- The point associated to a point of the induced domain has the inverse-image prime ideal. -/
def comapFun (ψ : DegreeMulHom 𝒜 ℬ e) (p : Proj ℬ) (hp : p ∈ domain ψ) : Proj 𝒜 where
  asHomogeneousIdeal :=
    { __ := p.asHomogeneousIdeal.toIdeal.comap ψ.toRingHom
      is_homogeneous' := comap_isHomogeneous ψ p }
  isPrime := p.isPrime.comap ψ.toRingHom
  not_irrelevant_le := (mem_domain_iff_not_irrelevant_le ψ p).mp hp

/-- The homogeneous ideal of the corresponding point is the inverse image of the original
homogeneous ideal. -/
theorem comapFun_spec (ψ : DegreeMulHom 𝒜 ℬ e) (p : Proj ℬ) (hp : p ∈ domain ψ) :
    (comapFun ψ p hp).asHomogeneousIdeal.toIdeal =
      p.asHomogeneousIdeal.toIdeal.comap ψ.toRingHom := rfl

/-- The corresponding point does not contain the irrelevant ideal of `𝒜`. -/
theorem comapFun_not_irrelevant_le (ψ : DegreeMulHom 𝒜 ℬ e) (p : Proj ℬ)
    (hp : p ∈ domain ψ) :
    ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ (comapFun ψ p hp).asHomogeneousIdeal :=
  (comapFun ψ p hp).not_irrelevant_le

/-- The `e = 1` domain agrees with the ordinary graded `Proj` map domain. -/
theorem domain_eq_projMapDomain (ψ : DegreeMulHom 𝒜 ℬ 1) :
    domain ψ = projMapDomain (toGradedRingHom ψ) := rfl

/-- The homogeneous-fraction representative obtained by applying `ψ` and multiplying
degrees by `e`. -/
def awayMapNumDen (ψ : DegreeMulHom 𝒜 ℬ e) {f : A} (z : Away 𝒜 f) :
    NumDenSameDeg ℬ (Submonoid.powers (ψ.toRingHom f)) where
  deg := z.deg * e
  num := ⟨ψ.toRingHom z.num, ψ.map_mem z.num_mem_deg⟩
  den := ⟨ψ.toRingHom z.den, ψ.map_mem z.den_mem_deg⟩
  den_mem := toRingHom_mem_powers ψ z.den_mem

/-- Applying the degree-multiplying map to the numerator and denominator defines a
function on homogeneous localizations. -/
def awayMapFun (ψ : DegreeMulHom 𝒜 ℬ e) (f : A) :
    Away 𝒜 f → Away ℬ (ψ.toRingHom f) :=
  fun z ↦ HomogeneousLocalization.mk (awayMapNumDen ψ z)

/-- Forgetting the homogeneous degrees identifies the fraction function with the ordinary
localization map. -/
theorem val_awayMapFun (ψ : DegreeMulHom 𝒜 ℬ e) (f : A) (z : Away 𝒜 f) :
    (awayMapFun ψ f z).val =
      IsLocalization.map (M := Submonoid.powers f)
        (T := Submonoid.powers (ψ.toRingHom f))
        (Localization.Away (ψ.toRingHom f)) ψ.toRingHom
        (fun _ hx ↦ toRingHom_mem_powers ψ hx) z.val := by
  simp only [awayMapFun, val_mk, awayMapNumDen]
  rw [eq_num_div_den z]
  simp only [Localization.mk_eq_mk', IsLocalization.map_mk']

/-- The homogeneous fraction function preserves one, multiplication, zero, and addition. -/
theorem awayMapFun_laws (ψ : DegreeMulHom 𝒜 ℬ e) (f : A) :
    awayMapFun ψ f 1 = 1 ∧
    (∀ x y, awayMapFun ψ f (x * y) = awayMapFun ψ f x * awayMapFun ψ f y) ∧
    awayMapFun ψ f 0 = 0 ∧
    (∀ x y, awayMapFun ψ f (x + y) = awayMapFun ψ f x + awayMapFun ψ f y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply val_injective
    simp only [val_awayMapFun, val_one, map_one]
  · intro x y
    apply val_injective
    simp only [val_awayMapFun, val_mul, map_mul]
  · apply val_injective
    simp only [val_awayMapFun, val_zero, map_zero]
  · intro x y
    apply val_injective
    simp only [val_awayMapFun, val_add, map_add]

/-- The ring map on homogeneous localizations applies the supplied map to each fraction. -/
def awayMap (ψ : DegreeMulHom 𝒜 ℬ e) (f : A) :
    Away 𝒜 f →+* Away ℬ (ψ.toRingHom f) where
  toFun := awayMapFun ψ f
  map_one' := (awayMapFun_laws ψ f).1
  map_mul' := (awayMapFun_laws ψ f).2.1
  map_zero' := (awayMapFun_laws ψ f).2.2.1
  map_add' := (awayMapFun_laws ψ f).2.2.2

/-- On homogeneous fractions `x / f^n`, `awayMap` applies `ψ` to the numerator and
denominator. -/
theorem awayMap_mk (ψ : DegreeMulHom 𝒜 ℬ e) {f : A} {d : ℕ}
    (hf : f ∈ 𝒜 d) (n : ℕ) (x : A) (hx : x ∈ 𝒜 (n • d)) :
    awayMap ψ f (Away.mk 𝒜 hf n x hx) =
      Away.mk ℬ (ψ.map_mem hf) n (ψ.toRingHom x) (map_mem_nsmul ψ hx) := by
  apply val_injective
  change (awayMapFun ψ f (Away.mk 𝒜 hf n x hx)).val = _
  rw [val_awayMapFun, Away.val_mk, Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.map_mk', ← Localization.mk_eq_mk']
  simp only [map_pow]


/-- The `e = 1` localization map agrees with `Away.map`. -/
theorem awayMap_eq_Away_map (ψ : DegreeMulHom 𝒜 ℬ 1) (f : A) :
    awayMap ψ f = Away.map (toGradedRingHom ψ) f := by
  apply RingHom.ext
  intro z
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  apply val_injective
  change (awayMapFun ψ f (HomogeneousLocalization.mk c)).val = _
  rw [val_awayMapFun]
  change _ = Localization.mk (ψ.toRingHom c.num)
    ⟨ψ.toRingHom c.den, toRingHom_mem_powers ψ c.den_mem⟩
  simp only [val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']

/-- The standard-open cover of the induced domain by positive homogeneous basic opens. -/
abbrev openCover (ψ : DegreeMulHom 𝒜 ℬ e) :
    (domain ψ).toScheme.OpenCover :=
  Scheme.Opens.iSupOpenCover
    (fun f : PositiveHomogeneous 𝒜 ↦ Proj.basicOpen ℬ (ψ.toRingHom f.val))

/-- The affine-local morphism on a positive homogeneous basic open used to glue the
induced `Proj` map. -/
abbrev basicOpenMap (ψ : DegreeMulHom 𝒜 ℬ e) (f : PositiveHomogeneous 𝒜) :
    (openCover ψ).X f ⟶ Proj 𝒜 :=
  (Proj.basicOpenIsoSpec ℬ (ψ.toRingHom f.val)
      (PositiveHomogeneous.degreeMulMap ψ f).mem_degree
      (PositiveHomogeneous.degreeMulMap ψ f).degree_pos).hom ≫
    Spec.map (CommRingCat.ofHom (awayMap ψ f.val)) ≫
      Proj.awayι 𝒜 f.val f.mem_degree f.degree_pos

set_option backward.isDefEq.respectTransparency false in
/-- The affine-local maps defining the induced `Proj` morphism agree on pairwise overlaps. -/
theorem basicOpenMap_compatible (ψ : DegreeMulHom 𝒜 ℬ e)
    (f g : PositiveHomogeneous 𝒜) :
    pullback.fst ((openCover ψ).f f) ((openCover ψ).f g) ≫ basicOpenMap ψ f =
      pullback.snd ((openCover ψ).f f) ((openCover ψ).f g) ≫
        basicOpenMap ψ g := by
  let jf := (Proj ℬ).homOfLE (basicOpen_le_domain ψ f.degree_pos f.mem_degree)
  let jg := (Proj ℬ).homOfLE (basicOpen_le_domain ψ g.degree_pos g.mem_degree)
  let ep := (isPullback_opens_inf_le
    (basicOpen_le_domain ψ f.degree_pos f.mem_degree)
    (basicOpen_le_domain ψ g.degree_pos g.mem_degree)).isoPullback
  let c := ep.symm ≪≫ (Proj ℬ).isoOfEq
    (show Proj.basicOpen ℬ (ψ.toRingHom f.val) ⊓ Proj.basicOpen ℬ (ψ.toRingHom g.val) =
      Proj.basicOpen ℬ (ψ.toRingHom (f.val * g.val)) by rw [map_mul, Proj.basicOpen_mul]) ≪≫
    Proj.basicOpenIsoSpec ℬ (ψ.toRingHom (f.val * g.val))
      (ψ.map_mem (SetLike.mul_mem_graded f.mem_degree g.mem_degree))
      (Nat.mul_pos (f.degree_pos.trans_le (Nat.le_add_right _ _))
        (Nat.zero_lt_one.trans_le ψ.one_le_degree))
  have hfst : c.inv ≫ pullback.fst jf jg ≫
      (Proj.basicOpenIsoSpec ℬ (ψ.toRingHom f.val) (ψ.map_mem f.mem_degree)
        (Nat.mul_pos f.degree_pos (Nat.zero_lt_one.trans_le ψ.one_le_degree))).hom =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap ℬ (ψ.map_mem g.mem_degree) (map_mul ψ.toRingHom f.val g.val))) := by
    rw [← cancel_mono (Proj.awayι ℬ (ψ.toRingHom f.val) (ψ.map_mem f.mem_degree)
        (Nat.mul_pos f.degree_pos (Nat.zero_lt_one.trans_le ψ.one_le_degree)))]
    rw [Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι]
    simp [c, ep, jf, jg, Proj.awayι, Category.assoc]
    rfl
  have hsnd : c.inv ≫ pullback.snd jf jg ≫
      (Proj.basicOpenIsoSpec ℬ (ψ.toRingHom g.val) (ψ.map_mem g.mem_degree)
        (Nat.mul_pos g.degree_pos (Nat.zero_lt_one.trans_le ψ.one_le_degree))).hom =
      Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.awayMap ℬ (ψ.map_mem f.mem_degree)
          ((map_mul ψ.toRingHom f.val g.val).trans (mul_comm _ _)))) := by
    rw [← cancel_mono (Proj.awayι ℬ (ψ.toRingHom g.val) (ψ.map_mem g.mem_degree)
        (Nat.mul_pos g.degree_pos (Nat.zero_lt_one.trans_le ψ.one_le_degree)))]
    rw [Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι]
    simp [c, ep, jf, jg, Proj.awayι, Category.assoc]
    rfl
  have hnat (a b : PositiveHomogeneous 𝒜) (x : A) (hx : x = a.val * b.val) :
      (HomogeneousLocalization.awayMap ℬ (ψ.map_mem b.mem_degree) ((congrArg ψ.toRingHom hx).trans (map_mul ψ.toRingHom _ _))).comp
          (awayMap ψ a.val) =
        (awayMap ψ x).comp (HomogeneousLocalization.awayMap 𝒜 b.mem_degree hx) := by
    apply RingHom.ext
    intro z
    obtain ⟨m, p, hp, rfl⟩ := Away.mk_surjective 𝒜 a.mem_degree z
    apply val_injective
    simp [DegreeMulHom.awayMap_mk, HomogeneousLocalization.awayMap_mk, map_mul, map_pow]
  apply (cancel_epi c.inv).mp
  change c.inv ≫ pullback.fst jf jg ≫ basicOpenMap ψ f =
    c.inv ≫ pullback.snd jf jg ≫ basicOpenMap ψ g
  simp only [basicOpenMap]
  rw [reassoc_of% hfst, reassoc_of% hsnd, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    hnat f g (f.val * g.val) rfl, hnat g f (f.val * g.val) (mul_comm _ _)]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι]
  rfl

/-- The scheme morphism `r_ψ : U ⟶ Proj 𝒜` induced by a degree-multiplying ring map. -/
def map (ψ : DegreeMulHom 𝒜 ℬ e) :
    (domain ψ).toScheme ⟶ Proj 𝒜 :=
  (openCover ψ).glueMorphisms (basicOpenMap ψ) (basicOpenMap_compatible ψ)

private theorem mk_mem_basicOpenIsoSpec {f : A} {d : ℕ} (hf : f ∈ 𝒜 d) (hd : 0 < d)
    (p : (Proj.basicOpen 𝒜 f).toScheme) (z : NumDenSameDeg 𝒜 (.powers f)) :
    HomogeneousLocalization.mk z ∈ ((Proj.basicOpenIsoSpec 𝒜 f hf hd).hom p).asIdeal ↔
      z.num.1 ∈ p.1.asHomogeneousIdeal := by
  have h : (Proj.basicOpenToSpec 𝒜 f).toLRSHom =
      ProjectiveSpectrum.Proj.toSpec 𝒜 f := by
    rw [ProjectiveSpectrum.Proj.toSpec,
      ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply]
    dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
    simp only [Category.assoc, ← Spec.map_comp]
    rfl
  change HomogeneousLocalization.mk z ∈
    ((Proj.basicOpenToSpec 𝒜 f).toLRSHom.base p).asIdeal ↔ _
  rw [h]
  exact ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 p z

/-- On each affine chart, the map sends a homogeneous prime to its inverse image. -/
theorem basicOpenMap_apply (ψ : DegreeMulHom 𝒜 ℬ e)
    (f : PositiveHomogeneous 𝒜) (p : (openCover ψ).X f) :
    basicOpenMap ψ f p =
      comapFun ψ p.1 (basicOpen_le_domain ψ f.degree_pos f.mem_degree p.2) := by
  let q := comapFun ψ p.1 (basicOpen_le_domain ψ f.degree_pos f.mem_degree p.2)
  let q' : (Proj.basicOpen 𝒜 f.val).toScheme := ⟨q, p.2⟩
  let i := Proj.basicOpenIsoSpec 𝒜 f.val f.mem_degree f.degree_pos
  let j := Proj.basicOpenIsoSpec ℬ (ψ.toRingHom f.val) (ψ.map_mem f.mem_degree)
    (Nat.mul_pos f.degree_pos (Nat.zero_lt_one.trans_le ψ.one_le_degree))
  have h : i.hom q' = Spec.map (CommRingCat.ofHom (awayMap ψ f.val)) (j.hom p) := by
    apply PrimeSpectrum.ext
    apply Ideal.ext
    intro z
    change z ∈ (i.hom q').asIdeal ↔ awayMap ψ f.val z ∈ (j.hom p).asIdeal
    obtain ⟨z, rfl⟩ := HomogeneousLocalization.mk_surjective z
    let z' : NumDenSameDeg ℬ (.powers (ψ.toRingHom f.val)) :=
      ⟨z.deg * e, ⟨ψ.toRingHom z.num, ψ.map_mem z.num.2⟩,
        ⟨ψ.toRingHom z.den, ψ.map_mem z.den.2⟩,
        toRingHom_mem_powers ψ z.den_mem⟩
    have hz : awayMap ψ f.val (HomogeneousLocalization.mk z) =
        HomogeneousLocalization.mk z' := by
      apply val_injective
      change (awayMapFun ψ f.val (HomogeneousLocalization.mk z)).val = _
      rw [val_awayMapFun]
      simp only [val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
      rfl
    rw [hz, mk_mem_basicOpenIsoSpec f.mem_degree f.degree_pos,
      mk_mem_basicOpenIsoSpec (ψ.map_mem f.mem_degree)
        (Nat.mul_pos f.degree_pos (Nat.zero_lt_one.trans_le ψ.one_le_degree))]
    rfl
  have h' := congrArg (fun r ↦ i.inv r) h
  have h'' : q' = i.inv (Spec.map (CommRingCat.ofHom (awayMap ψ f.val)) (j.hom p)) := by
    change (i.hom ≫ i.inv) q' = _ at h'
    rw [i.hom_inv_id] at h'
    change q' = _ at h'
    exact h'
  exact congrArg Subtype.val h''.symm


/-- On points, the induced scheme morphism takes the inverse image of the homogeneous
prime ideal under the supplied ring homomorphism. -/
theorem map_apply (ψ : DegreeMulHom 𝒜 ℬ e) (p : (domain ψ).toScheme) :
    (map ψ p).asHomogeneousIdeal.toIdeal =
      p.1.asHomogeneousIdeal.toIdeal.comap ψ.toRingHom := by
  obtain ⟨f, x, rfl⟩ := (openCover ψ).exists_eq p
  have h := (openCover ψ).ι_glueMorphisms (basicOpenMap ψ)
    (basicOpenMap_compatible ψ) f
  have hx : map ψ ((openCover ψ).f f x) = basicOpenMap ψ f x :=
    congrArg (fun g : (openCover ψ).X f ⟶ Proj 𝒜 ↦ g x) h
  rw [hx, basicOpenMap_apply]
  change x.1.asHomogeneousIdeal.toIdeal.comap ψ.toRingHom =
    ((openCover ψ).f f x).1.asHomogeneousIdeal.toIdeal.comap ψ.toRingHom
  exact congrArg (fun q : Proj ℬ ↦ q.asHomogeneousIdeal.toIdeal.comap ψ.toRingHom)
    (Scheme.homOfLE_apply (basicOpen_le_domain ψ f.degree_pos f.mem_degree) x).symm

/-- The inverse image of a positive homogeneous basic open under the induced morphism is
the corresponding basic open in the target. -/
theorem map_preimage_basicOpen (ψ : DegreeMulHom 𝒜 ℬ e)
    {f : A} {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d) :
    (domain ψ).ι ''ᵁ (map ψ ⁻¹ᵁ Proj.basicOpen 𝒜 f) =
      Proj.basicOpen ℬ (ψ.toRingHom f) := by
  have h : map ψ ⁻¹ᵁ Proj.basicOpen 𝒜 f =
      (domain ψ).ι ⁻¹ᵁ Proj.basicOpen ℬ (ψ.toRingHom f) := by
    ext p
    change f ∉ (map ψ p).asHomogeneousIdeal.toIdeal ↔
      ψ.toRingHom f ∉ p.1.asHomogeneousIdeal.toIdeal
    rw [map_apply]
    rfl
  rw [h, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (basicOpen_le_domain ψ hd hf)]

/-- Compatibility of a candidate morphism with the homogeneous-localization formula on a
positive homogeneous basic open. -/
abbrev basicOpenCompatibility (ψ : DegreeMulHom 𝒜 ℬ e)
    (g : (domain ψ).toScheme ⟶ Proj 𝒜) {f : A} {d : ℕ}
    (hd : 0 < d) (hf : f ∈ 𝒜 d) : Prop :=
  (Proj.basicOpenIsoSpec ℬ (ψ.toRingHom f) (ψ.map_mem hf)
      (Nat.mul_pos hd (Nat.succ_le_iff.mp ψ.one_le_degree))).inv ≫
    (Proj ℬ).homOfLE (basicOpen_le_domain ψ hd hf) ≫ g =
      Spec.map (CommRingCat.ofHom (awayMap ψ f)) ≫ Proj.awayι 𝒜 f hf hd

/-- On a positive homogeneous basic open, the induced morphism is given by the
corresponding map of homogeneous localizations. -/
theorem map_basicOpenIsoSpec_inv_comp (ψ : DegreeMulHom 𝒜 ℬ e)
    {f : A} {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d) :
    basicOpenCompatibility ψ (map ψ) hd hf := by
  have h := (openCover ψ).ι_glueMorphisms (basicOpenMap ψ)
    (basicOpenMap_compatible ψ) ⟨f, d, hd, hf⟩
  change (Proj ℬ).homOfLE (basicOpen_le_domain ψ hd hf) ≫ map ψ =
    (Proj.basicOpenIsoSpec ℬ (ψ.toRingHom f) (ψ.map_mem hf)
      (Nat.mul_pos hd (Nat.succ_le_iff.mp ψ.one_le_degree))).hom ≫
      Spec.map (CommRingCat.ofHom (awayMap ψ f)) ≫ Proj.awayι 𝒜 f hf hd at h
  change _ = _
  rw [Iso.inv_comp_eq]
  exact h

/-- A morphism from the induced domain is the canonical `r_ψ` when it has the prescribed
homogeneous-localization formula on every positive basic open. -/
theorem map_unique (ψ : DegreeMulHom 𝒜 ℬ e)
    (g : (domain ψ).toScheme ⟶ Proj 𝒜)
    (hg : ∀ {f : A} {d : ℕ} (hd : 0 < d) (hf : f ∈ 𝒜 d),
      basicOpenCompatibility ψ g hd hf) :
    g = map ψ := by
  apply (openCover ψ).hom_ext
  intro f
  have h := hg f.degree_pos f.mem_degree
  change _ = _ at h
  rw [Iso.inv_comp_eq] at h
  exact h.trans ((openCover ψ).ι_glueMorphisms (basicOpenMap ψ)
    (basicOpenMap_compatible ψ) f).symm

/-- The `e = 1` glued morphism agrees with the ordinary graded `Proj` map. -/
theorem map_eq_projMapMap (ψ : DegreeMulHom 𝒜 ℬ 1) :
    map ψ =
      ((Proj ℬ).isoOfEq (domain_eq_projMapDomain ψ)).hom ≫
        projMapMap (toGradedRingHom ψ) := by
  have h : map ψ = projMapMap (toGradedRingHom ψ) := by
    apply (openCover ψ).hom_ext
    intro f
    dsimp only [map, projMapMap]
    rw [(openCover ψ).ι_glueMorphisms (basicOpenMap ψ) (basicOpenMap_compatible ψ)]
    change basicOpenMap ψ f = (projMapOpenCover (toGradedRingHom ψ)).f f ≫
      (projMapOpenCover (toGradedRingHom ψ)).glueMorphisms
        (projMapBasicOpenMap (toGradedRingHom ψ))
        (projMapBasicOpenMap_compatible (toGradedRingHom ψ))
    rw [(projMapOpenCover (toGradedRingHom ψ)).ι_glueMorphisms
      (projMapBasicOpenMap (toGradedRingHom ψ))
      (projMapBasicOpenMap_compatible (toGradedRingHom ψ))]
    simp only [basicOpenMap, projMapBasicOpenMap, awayMap_eq_Away_map]
    rfl
  simpa only [domain_eq_projMapDomain, Scheme.isoOfEq_rfl, Iso.refl_hom,
    Category.id_comp] using h

/-- The canonical map from the full target projective spectrum to the induced domain
when that domain is all of `Proj ℬ`. -/
irreducible_def domainTopInclusion (ψ : DegreeMulHom 𝒜 ℬ e) (hU : domain ψ = ⊤) :
    Proj ℬ ⟶ (domain ψ).toScheme :=
  (Scheme.topIso (Proj ℬ)).inv ≫ ((Proj ℬ).isoOfEq hU.symm).hom

/-- The full-domain inclusion is the inverse of the top-open identification followed by
the identification of the top open with the induced domain. -/
add_decl_doc domainTopInclusion_def

/-- Extending `r_ψ` to a morphism of full projective spectra when the induced domain is
all of `Proj ℬ`. -/
irreducible_def mapOnTarget (ψ : DegreeMulHom 𝒜 ℬ e) (hU : domain ψ = ⊤) :
    Proj ℬ ⟶ Proj 𝒜 :=
  domainTopInclusion ψ hU ≫ map ψ

/-- The full-target morphism is the full-domain inclusion followed by the induced
projective-spectrum morphism. -/
add_decl_doc mapOnTarget_def

/-- The identity ring map preserves every homogeneous degree. -/
def id (𝒜 : ℕ → σ) [GradedRing 𝒜] : DegreeMulHom 𝒜 𝒜 1 :=
  ofRingHom (RingHom.id A) (Nat.le_refl 1) (fun hx ↦ by simpa using hx)

/-- The degree-preserving identity has the whole projective spectrum as its domain. -/
theorem id_domain_eq_top (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    domain (id 𝒜) = ⊤ := by
  apply top_le_iff.mp
  intro p hp
  rw [mem_domain_iff_not_irrelevant_le]
  exact p.not_irrelevant_le

end DegreeMulHom

end AlgebraicGeometry
