module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsSupportedIn

/-!
# Excision for supported étale sections

An étale morphism identifying a closed subscheme with a closed image induces
a canonical additive equivalence of sections supported in those subschemes.
-/

public section

open CategoryTheory Opposite CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
variable {U U' : X.Etale} (φ : U' ⟶ U) {Z' : Scheme.{u}} (ι : Z' ⟶ U'.left)
variable [hι : IsClosedImmersion ι] [hcomp : IsClosedImmersion (ι ≫ φ.left)]

namespace SupportExcision

/-- The complement of the closed image in the target of excision. -/
def imageComplement : U.left.Opens :=
  ⟨(Set.range (ι ≫ φ.left))ᶜ,
    (ι ≫ φ.left).isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The two objects used to glue a supported section with zero. -/
def zeroCoverObj : Bool → X.Etale
  | true => U'
  | false => mk ((imageComplement φ ι).ι ≫ U.hom)

/-- The supported-section chart and the complement of its closed image. -/
def zeroCoverMap : (b : Bool) → zeroCoverObj φ ι b ⟶ U
  | true => φ
  | false => MorphismProperty.Over.homMk (imageComplement φ ι).ι

/-- These two charts cover: every point of the closed image lifts through `ι`. -/
theorem zeroCover_covers :
    Sieve.ofArrows _ (zeroCoverMap φ ι) ∈ X.smallEtaleTopology U := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (zeroCoverMap φ ι)).mpr
  apply Set.eq_univ_of_forall
  intro x
  by_cases hx : x ∈ Set.range (ι ≫ φ.left)
  · obtain ⟨z, rfl⟩ := hx
    exact Set.mem_iUnion.mpr ⟨true, ι z, rfl⟩
  · exact Set.mem_iUnion.mpr ⟨false, ⟨x, hx⟩, rfl⟩

/-- The local data are the given section and the zero section, respectively. -/
def zeroCoverSection
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι)) :
    (b : Bool) → F.1.obj (op (zeroCoverObj φ ι b))
  | true => σ.val
  | false => 0

include hι hcomp in
/-- On every overlap the supported section agrees with zero, and its two
pullbacks along the supported chart agree. The inverse-image hypothesis
removes all other sheets over the closed image. -/
private theorem true_true_compatible
    (h_preimage : φ.left ⁻¹' Set.range (ι ≫ φ.left) = Set.range ι)
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι))
    {W : X.Etale}
    (g h : W ⟶ U')
    (w : g ≫ φ = h ≫ φ) :
    F.1.map g.op σ.val = F.1.map h.op σ.val := by
  -- Over the closed image, the distinguished sheet is the whole pullback.
  let c := ι ≫ φ.left
  let p := pullback.snd c φ.left
  let q : Z' ⟶ pullback c φ.left :=
    pullback.lift (𝟙 Z') ι (Category.id_comp _)
  letI : IsOpenImmersion q :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (pullback_lift_diagonal_isPullback ι φ.left)
      (FormallyUnramified.isOpenImmersion_diagonal φ.left)
  have hqp : q ≫ p = ι := pullback.lift_snd _ _ _
  have hq_surj : Function.Surjective q := by
    intro y
    have hy : p y ∈ Set.range ι := by
      rw [← h_preimage]
      exact (Scheme.Pullback.range_snd c φ.left).le ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, p.isClosedEmbedding.injective ?_⟩
    exact (congrArg (fun a : Z' ⟶ U'.left => a z) hqp).trans hz
  letI : IsIso q := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top q
    apply TopologicalSpace.Opens.ext
    change Set.range q = Set.univ
    exact Set.range_eq_univ.mpr hq_surj
  have hq_inv : pullback.fst c φ.left ≫ q = 𝟙 _ := by
    apply (cancel_epi q).mp
    simp only [q, ← Category.assoc, pullback.lift_fst, Category.id_comp,
      Category.comp_id]
  have factor {T : Scheme.{u}} (a : T ⟶ Z') (b : T ⟶ U'.left)
      (hab : a ≫ c = b ≫ φ.left) : b = a ≫ ι := by
    let l := pullback.lift a b hab
    calc
      b = l ≫ p := (pullback.lift_snd _ _ _).symm
      _ = (l ≫ pullback.fst c φ.left ≫ q) ≫ p := by rw [hq_inv]; simp
      _ = a ≫ ι := by
        simp only [Category.assoc, hqp]
        rw [← Category.assoc]
        exact congrArg (fun a => a ≫ ι) (pullback.lift_fst a b hab)
  have ww : g.left ≫ φ.left = h.left ≫ φ.left :=
    congrArg (fun a : W ⟶ U => a.left) w
  let t := pullback.fst (g.left ≫ φ.left) c
  let z := pullback.snd (g.left ≫ φ.left) c
  have ht : t ≫ g.left = t ≫ h.left := by
    have hg := factor z (t ≫ g.left) (by
      rw [Category.assoc]
      exact (pullback.condition (f := g.left ≫ φ.left) (g := c)).symm)
    have hh := factor z (t ≫ h.left) (by
      rw [Category.assoc, ← ww]
      exact (pullback.condition (f := g.left ≫ φ.left) (g := c)).symm)
    exact hg.trans hh.symm
  -- The open equalizer is the base change of the étale diagonal.
  let d := pullback.diagonal φ.left
  let k := pullback.lift g.left h.left ww
  let e := pullback.snd d k
  letI : IsOpenImmersion d := FormallyUnramified.isOpenImmersion_diagonal φ.left
  letI : IsOpenImmersion e := inferInstanceAs (IsOpenImmersion (pullback.snd d k))
  have heq : e ≫ g.left = e ≫ h.left := by
    have hf := congrArg (fun a => a ≫ pullback.fst φ.left φ.left)
      (pullback.condition (f := d) (g := k))
    have hh := congrArg (fun a => a ≫ pullback.snd φ.left φ.left)
      (pullback.condition (f := d) (g := k))
    simp only [d, k, Category.assoc, pullback.diagonal_fst,
      pullback.diagonal_snd, Category.comp_id, pullback.lift_fst,
      pullback.lift_snd] at hf hh
    exact hf.symm.trans hh
  let l : pullback (g.left ≫ φ.left) c ⟶ pullback d k :=
    pullback.lift (t ≫ g.left) t (by
      apply pullback.hom_ext
      · simp only [d, k, Category.assoc, pullback.diagonal_fst, Category.comp_id,
          pullback.lift_fst]
      · simpa only [d, k, Category.assoc, pullback.diagonal_snd, Category.comp_id,
          pullback.lift_snd] using ht)
  have hle : l ≫ e = t := pullback.lift_snd _ _ _
  let E : X.Etale := mk (e ≫ W.hom)
  let α : E ⟶ W := MorphismProperty.Over.homMk e
  have hα : α ≫ g = α ≫ h := by
    apply MorphismProperty.Over.Hom.ext
    exact heq
  let V : W.left.Opens := (g.left ≫ φ.left) ⁻¹ᵁ imageComplement φ ι
  let V₀ : X.Etale := mk (V.ι ≫ W.hom)
  let β : V₀ ⟶ W := MorphismProperty.Over.homMk V.ι
  let obj : Bool → X.Etale := fun b => if b then E else V₀
  let f : (b : Bool) → obj b ⟶ W := fun b => by
    cases b
    · exact β
    · exact α
  have hc : Sieve.ofArrows obj f ∈ X.smallEtaleTopology W := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : (g.left ≫ φ.left) x ∈ Set.range c
    · obtain ⟨y, hy⟩ := (Scheme.Pullback.range_fst (g.left ≫ φ.left) c).ge hx
      exact Set.mem_iUnion.mpr ⟨true, l y,
        (congrArg (fun a => a y) hle).trans hy⟩
    · exact Set.mem_iUnion.mpr ⟨false, ⟨x, hx⟩, rfl⟩
  have hz (a : W ⟶ U') (ha : a ≫ φ = g ≫ φ) :
      F.1.map (β ≫ a).op σ.val = 0 := by
    apply (restrict_eq_zero_iff_image_subset F U' σ.val
      (largestVanishingOpen F U' σ.val)
      (largestVanishingOpen_spec F U' σ.val)
      (le_largestVanishingOpen F U' σ.val) (β ≫ a)).mpr
    rintro _ ⟨x, rfl⟩
    by_contra hn
    have hs : (β ≫ a).left x ∈
        (abelianSheafSectionSupport F U' σ.val : Set U'.left) := hn
    obtain ⟨z, hz⟩ :=
      (mem_abelianSheafSectionsSupportedIn_iff F U' (Set.range ι) σ.val).mp
        σ.property hs
    have hw := congrArg (fun b : W ⟶ U => b.left (β.left x)) ha
    have hw' : φ.left (a.left (β.left x)) = φ.left (g.left (β.left x)) := hw
    apply x.property
    refine ⟨z, ?_⟩
    change φ.left (ι z) = φ.left (g.left (β.left x))
    exact (congrArg φ.left hz).trans hw'
  let sectionHom (r : F.1.obj (op W)) :
      AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op W) :=
    AddCommGrpCat.ofHom
      { toFun := fun n => n.down • r
        map_zero' := zero_zsmul _
        map_add' := fun _ _ => add_zsmul _ _ _ }
  have he : sectionHom (F.1.map g.op σ.val) =
      sectionHom (F.1.map h.op σ.val) := by
    apply F.property.hom_ext_ofArrows f hc
    intro b
    ext n
    change (F.1.map (f b).op).hom (n.down • F.1.map g.op σ.val) =
      (F.1.map (f b).op).hom (n.down • F.1.map h.op σ.val)
    simp only [map_zsmul]
    cases b
    · change n.down • F.1.map β.op (F.1.map g.op σ.val) =
        n.down • F.1.map β.op (F.1.map h.op σ.val)
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp,
        ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp,
        hz g rfl, hz h w.symm]
    · change n.down • F.1.map α.op (F.1.map g.op σ.val) =
        n.down • F.1.map α.op (F.1.map h.op σ.val)
      rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp,
        ← AddCommGrpCat.comp_apply, ← Functor.map_comp, ← op_comp, hα]
  have hv := ConcreteCategory.congr_hom he (ULift.up 1)
  change (1 : ℤ) • F.1.map g.op σ.val = (1 : ℤ) • F.1.map h.op σ.val at hv
  simpa only [one_zsmul] using hv

theorem zeroCoverSection_compatible
    (h_preimage : φ.left ⁻¹' Set.range (ι ≫ φ.left) = Set.range ι)
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι))
    {W : X.Etale} {a b : Bool}
    (g : W ⟶ zeroCoverObj φ ι a) (h : W ⟶ zeroCoverObj φ ι b)
    (w : g ≫ zeroCoverMap φ ι a = h ≫ zeroCoverMap φ ι b) :
    F.1.map g.op (zeroCoverSection F φ ι σ a) =
      F.1.map h.op (zeroCoverSection F φ ι σ b) := by
  cases a <;> cases b
  · simp only [zeroCoverSection, map_zero]
  · have hz : F.1.map h.op σ.val = 0 := by
      apply (restrict_eq_zero_iff_image_subset F U' σ.val
        (largestVanishingOpen F U' σ.val)
        (largestVanishingOpen_spec F U' σ.val)
        (le_largestVanishingOpen F U' σ.val) h).mpr
      rintro _ ⟨p, rfl⟩
      by_contra hx
      have hs : h.left p ∈
          (abelianSheafSectionSupport F U' σ.val : Set U'.left) := by
        change h.left p ∉ (largestVanishingOpen F U' σ.val : Set U'.left)
        exact hx
      obtain ⟨z, hz⟩ :=
        (mem_abelianSheafSectionsSupportedIn_iff F U' (Set.range ι) σ.val).mp
          σ.property hs
      have hw := congrArg (fun k : W ⟶ U => k.left p) w
      have hw' : (zeroCoverMap φ ι false).left (g.left p) =
          φ.left (h.left p) := by
        change (zeroCoverMap φ ι false).left (g.left p) =
          φ.left (h.left p) at hw
        exact hw
      apply (g.left p).property
      change (zeroCoverMap φ ι false).left (g.left p) ∈
        Set.range (ι ≫ φ.left)
      rw [hw']
      exact ⟨z, by simpa only [Scheme.Hom.comp_apply] using congrArg φ.left hz⟩
    dsimp [zeroCoverSection]
    exact (map_zero (F.1.map g.op).hom).trans hz.symm
  · have hz : F.1.map g.op σ.val = 0 := by
      apply (restrict_eq_zero_iff_image_subset F U' σ.val
        (largestVanishingOpen F U' σ.val)
        (largestVanishingOpen_spec F U' σ.val)
        (le_largestVanishingOpen F U' σ.val) g).mpr
      rintro _ ⟨p, rfl⟩
      by_contra hx
      have hs : g.left p ∈
          (abelianSheafSectionSupport F U' σ.val : Set U'.left) := by
        change g.left p ∉ (largestVanishingOpen F U' σ.val : Set U'.left)
        exact hx
      obtain ⟨z, hz⟩ :=
        (mem_abelianSheafSectionsSupportedIn_iff F U' (Set.range ι) σ.val).mp
          σ.property hs
      have hw := congrArg (fun k : W ⟶ U => k.left p) w
      have hw' : φ.left (g.left p) =
          (zeroCoverMap φ ι false).left (h.left p) := by
        change φ.left (g.left p) =
          (zeroCoverMap φ ι false).left (h.left p) at hw
        exact hw
      apply (h.left p).property
      change (zeroCoverMap φ ι false).left (h.left p) ∈
        Set.range (ι ≫ φ.left)
      rw [← hw']
      exact ⟨z, by simpa only [Scheme.Hom.comp_apply] using congrArg φ.left hz⟩
    dsimp [zeroCoverSection]
    change (F.1.map g.op).hom σ.val = (F.1.map h.op).hom 0
    exact hz.trans (map_zero (F.1.map h.op).hom).symm
  · exact true_true_compatible F φ ι h_preimage σ g h w

/-- The local section, represented by the homomorphism from the free cyclic
group sending its generator to that section. -/
def zeroCoverSectionHom
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι)) (b : Bool) :
    AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op (zeroCoverObj φ ι b)) :=
  AddCommGrpCat.ofHom
    { toFun := fun n => n.down • zeroCoverSection F φ ι σ b
      map_zero' := zero_zsmul _
      map_add' := fun _ _ => add_zsmul _ _ _ }

/-- Actual zero extension, obtained by the sheaf's amalgamation operation on
specified local data, rather than by inverting a claimed bijection. -/
def zeroExtend
    (h_preimage : φ.left ⁻¹' Set.range (ι ≫ φ.left) = Set.range ι)
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι)) : F.1.obj (op U) :=
  F.property.amalgamateOfArrows (zeroCoverMap φ ι) (zeroCover_covers φ ι)
    (zeroCoverSectionHom F φ ι σ)
    (fun _ _ _ g h w => by
      ext n
      change (F.1.map g.op).hom (n.down • zeroCoverSection F φ ι σ _) =
        (F.1.map h.op).hom (n.down • zeroCoverSection F φ ι σ _)
      simp only [map_zsmul]
      rw [zeroCoverSection_compatible F φ ι h_preimage σ g h w]) (ULift.up 1)

/-- The glued section restricts to the prescribed local data on both charts. -/
theorem zeroExtend_map
    (h_preimage : φ.left ⁻¹' Set.range (ι ≫ φ.left) = Set.range ι)
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι)) (b : Bool) :
    F.1.map (zeroCoverMap φ ι b).op (zeroExtend F φ ι h_preimage σ) =
      zeroCoverSection F φ ι σ b := by
  have he := ConcreteCategory.congr_hom
    (Presheaf.IsSheaf.amalgamateOfArrows_map
      (hP := F.property) (zeroCoverMap φ ι) (zeroCover_covers φ ι)
      (zeroCoverSectionHom F φ ι σ)
      (fun _ _ _ g h w => by
        ext n
        change (F.1.map g.op).hom (n.down • zeroCoverSection F φ ι σ _) =
          (F.1.map h.op).hom (n.down • zeroCoverSection F φ ι σ _)
        simp only [map_zsmul]
        rw [zeroCoverSection_compatible F φ ι h_preimage σ g h w]) b) (ULift.up 1)
  change F.1.map (zeroCoverMap φ ι b).op (zeroExtend F φ ι h_preimage σ) =
    (1 : ℤ) • zeroCoverSection F φ ι σ b at he
  simpa only [one_zsmul] using he

/-- Since the second chart is the complement of the image, the glued section
has support in that image. -/
theorem zeroExtend_mem
    (h_preimage : φ.left ⁻¹' Set.range (ι ≫ φ.left) = Set.range ι)
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι)) :
    zeroExtend F φ ι h_preimage σ ∈
      abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left)) := by
  have hv : vanishesOn F U (zeroExtend F φ ι h_preimage σ)
      (imageComplement φ ι) := zeroExtend_map F φ ι h_preimage σ false
  have hl := le_largestVanishingOpen F U (zeroExtend F φ ι h_preimage σ)
    (imageComplement φ ι) hv
  apply (mem_abelianSheafSectionsSupportedIn_iff F U _ _).mpr
  intro x hx
  by_contra h
  exact hx (hl h)

/-- Equality of sections can be checked on the two charts of the zero cover. -/
theorem zeroCover_section_ext (s t : F.1.obj (op U))
    (h : ∀ b, F.1.map (zeroCoverMap φ ι b).op s =
      F.1.map (zeroCoverMap φ ι b).op t) : s = t := by
  let e (r : F.1.obj (op U)) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op U) :=
    AddCommGrpCat.ofHom
      { toFun := fun n => n.down • r
        map_zero' := zero_zsmul _
        map_add' := fun _ _ => add_zsmul _ _ _ }
  have he : e s = e t := by
    apply F.property.hom_ext_ofArrows (zeroCoverMap φ ι) (zeroCover_covers φ ι)
    intro b
    ext n
    change (F.1.map (zeroCoverMap φ ι b).op).hom (n.down • s) =
      (F.1.map (zeroCoverMap φ ι b).op).hom (n.down • t)
    simp only [map_zsmul]
    rw [h b]
  have hv := ConcreteCategory.congr_hom he (ULift.up 1)
  change (1 : ℤ) • s = (1 : ℤ) • t at hv
  simpa only [one_zsmul] using hv

/-- A supported section with the prescribed restriction is the zero extension. -/
theorem zeroExtend_eq_of_restrict
    (h_preimage : φ.left ⁻¹' Set.range (ι ≫ φ.left) = Set.range ι)
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι))
    (τ : abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left)))
    (hτ : F.1.map φ.op τ.val = σ.val) :
    zeroExtend F φ ι h_preimage σ = τ.val := by
  apply zeroCover_section_ext F φ ι
  intro b
  rw [zeroExtend_map]
  cases b
  · change 0 = F.1.map (zeroCoverMap φ ι false).op τ.val
    symm
    apply (restrict_eq_zero_iff_image_subset F U τ.val
      (largestVanishingOpen F U τ.val) (largestVanishingOpen_spec F U τ.val)
      (le_largestVanishingOpen F U τ.val) (zeroCoverMap φ ι false)).mpr
    rintro _ ⟨x, rfl⟩
    by_contra hn
    exact x.property ((mem_abelianSheafSectionsSupportedIn_iff F U _ _).mp τ.property hn)
  · exact hτ.symm

/-- The portion of the inverse image of the composite closed image outside the original image. -/
private def residualClosedSet : Set U'.left :=
  (φ.left ⁻¹' Set.range (ι ≫ φ.left)) \ Set.range ι

include hι hcomp in
/-- The complement of the residual closed set is open. -/
private theorem isOpen_compl_residualClosedSet :
    IsOpen (residualClosedSet φ ι)ᶜ := by
  let p := pullback.snd (ι ≫ φ.left) φ.left
  let s : Z' ⟶ pullback (ι ≫ φ.left) φ.left :=
    pullback.lift (𝟙 Z') ι (Category.id_comp _)
  have hs : IsOpenImmersion s :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (pullback_lift_diagonal_isPullback ι φ.left)
      (FormallyUnramified.isOpenImmersion_diagonal φ.left)
  have hfac : s ≫ p = ι := pullback.lift_snd _ _ _
  have hr : p '' (Set.range s)ᶜ = residualClosedSet φ ι := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · exact (Scheme.Pullback.range_snd (ι ≫ φ.left) φ.left).le ⟨y, rfl⟩
      · rintro ⟨z, hz⟩
        apply hy
        refine ⟨z, p.isClosedEmbedding.injective ?_⟩
        exact (congrArg (fun f : Z' ⟶ U'.left => f z) hfac).trans hz
    · rintro ⟨hx, hn⟩
      obtain ⟨y, rfl⟩ := (Scheme.Pullback.range_snd (ι ≫ φ.left) φ.left).ge hx
      refine ⟨y, ?_, rfl⟩
      rintro ⟨z, hz⟩
      apply hn
      refine ⟨z, ?_⟩
      exact (congrArg (fun f : Z' ⟶ U'.left => f z) hfac).symm.trans
        (congrArg p hz)
  rw [← hr]
  exact (p.isClosedEmbedding.isClosedMap _ s.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl

/-- The open complement of the residual closed set. -/
private def residualOpen : U'.left.Opens :=
  ⟨(residualClosedSet φ ι)ᶜ, isOpen_compl_residualClosedSet φ ι⟩

/-- The open complement of the residual closed set as an object of the small étale site. -/
private abbrev residualEtale : X.Etale :=
  mk ((residualOpen φ ι).ι ≫ U'.hom)

/-- The open immersion of the residual open as a morphism of the small étale site. -/
private abbrev residualHom : residualEtale φ ι ⟶ U' :=
  MorphismProperty.Over.homMk (residualOpen φ ι).ι

/-- The composite of the residual open immersion with the given étale-site morphism. -/
private abbrev residualHomOver : residualEtale φ ι ⟶ U :=
  residualHom φ ι ≫ φ

/-- The inverse image of the original closed image on the residual open. -/
private def residualSupport : Set (residualEtale φ ι).left :=
  (residualOpen φ ι).ι ⁻¹' Set.range ι

/-- Restriction of sections supported in the original closed image to the residual open. -/
private def restrictSupportedInResidual :
    abelianSheafSectionsSupportedIn F U' (Set.range ι) →+
      abelianSheafSectionsSupportedIn F (residualEtale φ ι) (residualSupport φ ι) :=
  restrictSupportedIn F (residualHom φ ι) (Set.range ι)

/-- Restriction from the composite closed image lands in the supported sections on the residual open. -/
private theorem restrictOver_mem
    (σ : abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left))) :
    F.1.map (residualHomOver φ ι).op σ.val ∈
      abelianSheafSectionsSupportedIn F (residualEtale φ ι) (residualSupport φ ι) := by
  apply (mem_abelianSheafSectionsSupportedIn_iff F _ _ _).mpr
  intro x hx
  have hs :
      (abelianSheafSectionSupport F (residualEtale φ ι)
        (F.1.map (residualHomOver φ ι).op σ.val) : Set (residualEtale φ ι).left) ⊆
        (residualHomOver φ ι).left ⁻¹'
          (abelianSheafSectionSupport F U σ.val : Set U.left) := by
    let W := largestVanishingOpen F U σ.val
    let W' : (residualEtale φ ι).left.Opens :=
      (residualHomOver φ ι).left ⁻¹ᵁ W
    let ψ : Scheme.Etale.mk (W'.ι ≫ (residualEtale φ ι).hom) ⟶
        residualEtale φ ι := MorphismProperty.Over.homMk W'.ι
    have hv : vanishesOn F (residualEtale φ ι)
        (F.1.map (residualHomOver φ ι).op σ.val) W' := by
      change F.1.map ψ.op (F.1.map (residualHomOver φ ι).op σ.val) = 0
      have hz := (restrict_eq_zero_iff_image_subset F U σ.val W
        (largestVanishingOpen_spec F U σ.val)
        (le_largestVanishingOpen F U σ.val)
        (ψ ≫ residualHomOver φ ι)).2 (by
          rintro _ ⟨z, rfl⟩
          exact z.property)
      rw [residualHomOver, op_comp, Functor.map_comp, AddCommGrpCat.comp_apply] at hz
      exact hz
    have hl := le_largestVanishingOpen F (residualEtale φ ι)
      (F.1.map (residualHomOver φ ι).op σ.val) W' hv
    intro z hz h
    exact hz (hl h)
  have hcomp := (mem_abelianSheafSectionsSupportedIn_iff F U _ _).mp σ.property
    (hs hx)
  change (residualOpen φ ι).ι x ∈ Set.range ι
  by_contra hιx
  exact x.property ⟨hcomp, hιx⟩

/-- Restriction of sections supported in the composite closed image to the residual open. -/
private def restrictSupportedInResidualOver :
    abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left)) →+
      abelianSheafSectionsSupportedIn F (residualEtale φ ι) (residualSupport φ ι) :=
  ((F.1.map (residualHomOver φ ι).op).hom.restrict
    (abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left)))).codRestrict
    (abelianSheafSectionsSupportedIn F (residualEtale φ ι) (residualSupport φ ι))
    (restrictOver_mem F φ ι)

set_option backward.isDefEq.respectTransparency false in
/-- The original closed immersion factors through the residual open. -/
private def residualEmbedding : Z' ⟶ (residualEtale φ ι).left :=
  IsOpenImmersion.lift (residualOpen φ ι).ι ι (by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨ι z, fun h => h.2 ⟨z, rfl⟩⟩, rfl⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem residualEmbedding_fac :
    residualEmbedding φ ι ≫ (residualHom φ ι).left = ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- The factor is closed, as the base change of the original closed immersion
along the residual open immersion. -/
private theorem residualEmbedding_isClosedImmersion :
    IsClosedImmersion (residualEmbedding φ ι) := by
  letI : IsOpenImmersion (residualHom φ ι).left :=
    inferInstanceAs (IsOpenImmersion (residualOpen φ ι).ι)
  letI : IsClosedImmersion (residualEmbedding φ ι ≫ (residualHom φ ι).left) := by
    rw [residualEmbedding_fac]
    infer_instance
  exact IsClosedImmersion.of_comp (residualEmbedding φ ι) (residualHom φ ι).left

private theorem residualEmbedding_range :
    Set.range (residualEmbedding φ ι) = residualSupport φ ι := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, (congrArg (fun f : Z' ⟶ U'.left => f z) (residualEmbedding_fac φ ι)).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, (residualOpen φ ι).ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f : Z' ⟶ U'.left => f z) (residualEmbedding_fac φ ι)).trans hz

/-- On the residual open the inverse image of the composite image has only
the distinguished sheet. -/
private theorem residualOver_preimage :
    (residualHomOver φ ι).left ⁻¹' Set.range (ι ≫ φ.left) =
      Set.range (residualEmbedding φ ι) := by
  rw [residualEmbedding_range]
  ext x
  constructor
  · intro hx
    by_contra hn
    exact x.property ⟨hx, hn⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by
      change φ.left (ι z) = φ.left ((residualOpen φ ι).ι x)
      rw [hz]⟩

/-- Extend from the residual open, with a prescribed zero section on the
complement of the closed image. -/
private def extendResidual
    (σ : abelianSheafSectionsSupportedIn F (residualEtale φ ι) (residualSupport φ ι)) :
    abelianSheafSectionsSupportedIn F U' (Set.range ι) := by
  letI := residualEmbedding_isClosedImmersion φ ι
  letI : IsClosedImmersion (residualEmbedding φ ι ≫ (residualHom φ ι).left) := by
    rw [residualEmbedding_fac]
    infer_instance
  have hs : σ.val ∈ abelianSheafSectionsSupportedIn F (residualEtale φ ι)
      (Set.range (residualEmbedding φ ι)) := by
    simpa only [residualEmbedding_range] using σ.property
  have hp : (residualHom φ ι).left ⁻¹'
      Set.range (residualEmbedding φ ι ≫ (residualHom φ ι).left) =
        Set.range (residualEmbedding φ ι) := by
    rw [residualEmbedding_fac, residualEmbedding_range]
    rfl
  exact ⟨zeroExtend F (residualHom φ ι) (residualEmbedding φ ι) hp ⟨σ.val, hs⟩,
    by simpa only [residualEmbedding_fac] using
      zeroExtend_mem F (residualHom φ ι) (residualEmbedding φ ι) hp ⟨σ.val, hs⟩⟩

/-- Descend from the distinguished sheet, with zero on the complement of the
composite closed image. -/
private def extendResidualOver
    (σ : abelianSheafSectionsSupportedIn F (residualEtale φ ι) (residualSupport φ ι)) :
    abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left)) := by
  letI := residualEmbedding_isClosedImmersion φ ι
  have he : residualEmbedding φ ι ≫ (residualHomOver φ ι).left = ι ≫ φ.left := by
    change residualEmbedding φ ι ≫ ((residualHom φ ι).left ≫ φ.left) = _
    rw [← Category.assoc, residualEmbedding_fac]
  letI : IsClosedImmersion (residualEmbedding φ ι ≫ (residualHomOver φ ι).left) := by
    rw [he]
    infer_instance
  have hs : σ.val ∈ abelianSheafSectionsSupportedIn F (residualEtale φ ι)
      (Set.range (residualEmbedding φ ι)) := by
    simpa only [residualEmbedding_range] using σ.property
  have hp : (residualHomOver φ ι).left ⁻¹'
      Set.range (residualEmbedding φ ι ≫ (residualHomOver φ ι).left) =
        Set.range (residualEmbedding φ ι) := by
    rw [he]
    exact residualOver_preimage φ ι
  exact ⟨zeroExtend F (residualHomOver φ ι) (residualEmbedding φ ι) hp ⟨σ.val, hs⟩,
    by simpa only [he] using
      zeroExtend_mem F (residualHomOver φ ι) (residualEmbedding φ ι) hp ⟨σ.val, hs⟩⟩

private theorem extendResidual_restrict
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι)) :
    extendResidual F φ ι (restrictSupportedInResidual F φ ι σ) = σ := by
  letI := residualEmbedding_isClosedImmersion φ ι
  letI : IsClosedImmersion (residualEmbedding φ ι ≫ (residualHom φ ι).left) := by
    rw [residualEmbedding_fac]
    infer_instance
  apply Subtype.ext
  exact zeroExtend_eq_of_restrict F (residualHom φ ι) (residualEmbedding φ ι)
    (by rw [residualEmbedding_fac, residualEmbedding_range]; rfl) _
    ⟨σ.val, by simpa only [residualEmbedding_fac] using σ.property⟩
    (restrictSupportedIn_apply F (residualHom φ ι) (Set.range ι) σ).symm

private theorem restrict_extendResidual
    (σ : abelianSheafSectionsSupportedIn F (residualEtale φ ι) (residualSupport φ ι)) :
    restrictSupportedInResidual F φ ι (extendResidual F φ ι σ) = σ := by
  letI := residualEmbedding_isClosedImmersion φ ι
  letI : IsClosedImmersion (residualEmbedding φ ι ≫ (residualHom φ ι).left) := by
    rw [residualEmbedding_fac]
    infer_instance
  apply Subtype.ext
  change (restrictSupportedIn F (residualHom φ ι) (Set.range ι)
    (extendResidual F φ ι σ)).val = σ.val
  rw [restrictSupportedIn_apply]
  exact zeroExtend_map F (residualHom φ ι) (residualEmbedding φ ι)
    (by rw [residualEmbedding_fac, residualEmbedding_range]; rfl) _ true

private theorem extendResidualOver_restrict
    (σ : abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left))) :
    extendResidualOver F φ ι (restrictSupportedInResidualOver F φ ι σ) = σ := by
  letI := residualEmbedding_isClosedImmersion φ ι
  have he : residualEmbedding φ ι ≫ (residualHomOver φ ι).left = ι ≫ φ.left := by
    change residualEmbedding φ ι ≫ ((residualHom φ ι).left ≫ φ.left) = _
    rw [← Category.assoc, residualEmbedding_fac]
  letI : IsClosedImmersion (residualEmbedding φ ι ≫ (residualHomOver φ ι).left) := by
    rw [he]
    infer_instance
  apply Subtype.ext
  exact zeroExtend_eq_of_restrict F (residualHomOver φ ι) (residualEmbedding φ ι)
    (by rw [he]; exact residualOver_preimage φ ι) _
    ⟨σ.val, by simpa only [he] using σ.property⟩ rfl

private theorem restrict_extendResidualOver
    (σ : abelianSheafSectionsSupportedIn F (residualEtale φ ι) (residualSupport φ ι)) :
    restrictSupportedInResidualOver F φ ι (extendResidualOver F φ ι σ) = σ := by
  letI := residualEmbedding_isClosedImmersion φ ι
  letI : IsClosedImmersion (residualEmbedding φ ι ≫ (residualHomOver φ ι).left) := by
    change IsClosedImmersion (residualEmbedding φ ι ≫ ((residualHom φ ι).left ≫ φ.left))
    rw [← Category.assoc, residualEmbedding_fac]
    infer_instance
  apply Subtype.ext
  change F.1.map (residualHomOver φ ι).op (extendResidualOver F φ ι σ).val = σ.val
  exact zeroExtend_map F (residualHomOver φ ι) (residualEmbedding φ ι)
    (by
      change ((residualHom φ ι).left ≫ φ.left) ⁻¹'
        Set.range (residualEmbedding φ ι ≫ ((residualHom φ ι).left ≫ φ.left)) = _
      rw [← Category.assoc, residualEmbedding_fac]
      exact residualOver_preimage φ ι) _ true

end SupportExcision

/-- An étale morphism identifying a closed subscheme with a closed image induces a canonical
additive equivalence between the corresponding groups of supported sections. -/
def abelianSheafSectionsSupportedInAddEquiv :
    abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left)) ≃+
      abelianSheafSectionsSupportedIn F U' (Set.range ι) :=
  let overEquiv :
      abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left)) ≃+
        abelianSheafSectionsSupportedIn F (SupportExcision.residualEtale φ ι)
          (SupportExcision.residualSupport φ ι) :=
    { toFun := SupportExcision.restrictSupportedInResidualOver F φ ι
      invFun := SupportExcision.extendResidualOver F φ ι
      left_inv := SupportExcision.extendResidualOver_restrict F φ ι
      right_inv := SupportExcision.restrict_extendResidualOver F φ ι
      map_add' := (SupportExcision.restrictSupportedInResidualOver F φ ι).map_add }
  let residualEquiv :
      abelianSheafSectionsSupportedIn F U' (Set.range ι) ≃+
        abelianSheafSectionsSupportedIn F (SupportExcision.residualEtale φ ι)
          (SupportExcision.residualSupport φ ι) :=
    { toFun := SupportExcision.restrictSupportedInResidual F φ ι
      invFun := SupportExcision.extendResidual F φ ι
      left_inv := SupportExcision.extendResidual_restrict F φ ι
      right_inv := SupportExcision.restrict_extendResidual F φ ι
      map_add' := (SupportExcision.restrictSupportedInResidual F φ ι).map_add }
  overEquiv.trans residualEquiv.symm

/-- If the inverse-image support equals the original closed image, the canonical comparison
of supported sections is restriction along the étale-site morphism. -/
theorem abelianSheafSectionsSupportedInAddEquiv_apply_of_preimage_eq
    (h_preimage : φ.left ⁻¹' Set.range (ι ≫ φ.left) = Set.range ι)
    (σ : abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left))) :
    (abelianSheafSectionsSupportedInAddEquiv F φ ι σ).val = F.1.map φ.op σ.val := by
  have hm : F.1.map φ.op σ.val ∈ abelianSheafSectionsSupportedIn F U' (Set.range ι) := by
    have hs := (restrictSupportedIn F φ (Set.range (ι ≫ φ.left)) σ).property
    simpa only [h_preimage, restrictSupportedIn_apply] using hs
  let τ : abelianSheafSectionsSupportedIn F U' (Set.range ι) := ⟨F.1.map φ.op σ.val, hm⟩
  have hr : SupportExcision.restrictSupportedInResidualOver F φ ι σ =
      SupportExcision.restrictSupportedInResidual F φ ι τ := by
    apply Subtype.ext
    change F.1.map (SupportExcision.residualHom φ ι ≫ φ).op σ.val =
      (restrictSupportedIn F (SupportExcision.residualHom φ ι) (Set.range ι) τ).val
    rw [restrictSupportedIn_apply]
    simp only [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
    rfl
  change (SupportExcision.extendResidual F φ ι
    (SupportExcision.restrictSupportedInResidualOver F φ ι σ)).val = _
  rw [hr, SupportExcision.extendResidual_restrict]


variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- Sections supported inside an open chart are determined by restriction to it. -/
theorem supportedSection_ext_of_isOpenImmersion {U U' : X.Etale} (φ : U' ⟶ U)
    [IsOpenImmersion φ.left] (s t : F.1.obj (op U))
    (hs : s ∈ abelianSheafSectionsSupportedIn F U (Set.range φ.left))
    (ht : t ∈ abelianSheafSectionsSupportedIn F U (Set.range φ.left))
    (h : F.1.map φ.op s = F.1.map φ.op t) : s = t := by
  rw [mem_abelianSheafSectionsSupportedIn_iff] at hs ht
  let W := largestVanishingOpen F U s ⊓ largestVanishingOpen F U t
  let V : X.Etale := mk (W.ι ≫ U.hom)
  let ψ : V ⟶ U := MorphismProperty.Over.homMk W.ι
  let obj : Bool → X.Etale := fun b => if b then U' else V
  let f : (b : Bool) → obj b ⟶ U := fun b => by
    cases b
    · exact ψ
    · exact φ
  have hc : Sieve.ofArrows obj f ∈ X.smallEtaleTopology U := by
    apply (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ Set.range φ.left
    · obtain ⟨y, rfl⟩ := hx
      exact Set.mem_iUnion.mpr ⟨true, y, rfl⟩
    · have hxW : x ∈ W := by
        constructor
        · by_contra hn
          exact hx (hs hn)
        · by_contra hn
          exact hx (ht hn)
      exact Set.mem_iUnion.mpr ⟨false, ⟨x, hxW⟩, rfl⟩
  have hz (r : F.1.obj (op U)) (hr : W ≤ largestVanishingOpen F U r) :
      F.1.map ψ.op r = 0 := by
    apply (restrict_eq_zero_iff_image_subset F U r _
      (largestVanishingOpen_spec F U r) (le_largestVanishingOpen F U r) ψ).mpr
    rintro _ ⟨x, rfl⟩
    exact hr x.property
  let e (r : F.1.obj (op U)) : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ F.1.obj (op U) :=
    AddCommGrpCat.ofHom
      { toFun := fun n => n.down • r
        map_zero' := zero_zsmul _
        map_add' := fun _ _ => add_zsmul _ _ _ }
  have he : e s = e t := by
    apply F.property.hom_ext_ofArrows f hc
    intro b
    ext n
    change (F.1.map (f b).op).hom (n.down • s) =
      (F.1.map (f b).op).hom (n.down • t)
    simp only [map_zsmul]
    cases b
    · change n.down • F.1.map ψ.op s = n.down • F.1.map ψ.op t
      rw [hz s inf_le_left, hz t inf_le_right]
    · change n.down • F.1.map φ.op s = n.down • F.1.map φ.op t
      rw [h]
  have hv := ConcreteCategory.congr_hom he (ULift.up 1)
  change (1 : ℤ) • s = (1 : ℤ) • t at hv
  simpa only [one_zsmul] using hv

/-- Unique extension of sections supported on a closed subscheme along a
morphism of small étale objects, via the inverse of
`abelianSheafSectionsSupportedInAddEquiv`. -/
@[expose] def extendSupportedAlongOpen {U U' : X.Etale} (φ : U' ⟶ U) {Z' : Scheme.{u}}
    (ι : Z' ⟶ U'.left) [IsClosedImmersion ι]
    (h_closed : IsClosedImmersion (ι ≫ φ.left)) :
    abelianSheafSectionsSupportedIn F U' (Set.range ι) →+
      abelianSheafSectionsSupportedIn F U (Set.range (ι ≫ φ.left)) :=
  AddEquiv.toAddMonoidHom
    (abelianSheafSectionsSupportedInAddEquiv (hcomp := h_closed) F φ ι).symm

/-- Unique extension along an open acts by the inverse supported-section
equivalence. -/
theorem extendSupportedAlongOpen_apply {U U' : X.Etale} (φ : U' ⟶ U)
    {Z' : Scheme.{u}} (ι : Z' ⟶ U'.left) [IsClosedImmersion ι]
    (h_closed : IsClosedImmersion (ι ≫ φ.left))
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι)) :
    extendSupportedAlongOpen F φ ι h_closed σ =
      (abelianSheafSectionsSupportedInAddEquiv (hcomp := h_closed) F φ ι).symm σ :=
  rfl

/-- Restricting the supported extension recovers the original section when
there are no other sheets over the closed image. -/
theorem extendSupportedAlongOpen_restrict {U U' : X.Etale} (φ : U' ⟶ U)
    {Z' : Scheme.{u}} (ι : Z' ⟶ U'.left) [IsClosedImmersion ι]
    (h_closed : IsClosedImmersion (ι ≫ φ.left))
    (h_preimage : φ.left ⁻¹' Set.range (ι ≫ φ.left) = Set.range ι)
    (σ : abelianSheafSectionsSupportedIn F U' (Set.range ι)) :
    F.1.map φ.op (extendSupportedAlongOpen F φ ι h_closed σ).val = σ.val := by
  letI := h_closed
  have h := abelianSheafSectionsSupportedInAddEquiv_apply_of_preimage_eq
    F φ ι h_preimage (extendSupportedAlongOpen F φ ι h_closed σ)
  rw [extendSupportedAlongOpen_apply, AddEquiv.apply_symm_apply] at h
  exact h.symm

end AlgebraicGeometry.Scheme.Etale

end
