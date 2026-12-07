module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.RingTheory.Localization.Cardinality
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.MvPolynomial.Cardinal

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Cardinal AlgebraicGeometry TensorProduct

namespace AlgebraicGeometry.Scheme

/-- The size of a scheme is the supremum of the countable cardinal, the cardinality
of its affine opens, and the cardinalities of their section rings. -/
noncomputable def size (X : Scheme.{u}) : Cardinal.{u} :=
  ℵ₀ ⊔ #X.affineOpens ⊔ ⨆ U : X.affineOpens, #(Γ(X, U))

/-- The countable cardinal is bounded by the size of any scheme. -/
lemma aleph0_le_size (X : Scheme.{u}) : ℵ₀ ≤ X.size := by
  exact le_sup_of_le_left le_sup_left

/-- The cardinality of the affine opens of a scheme is bounded by its size. -/
lemma cardinalMk_affineOpens_le_size (X : Scheme.{u}) : #X.affineOpens ≤ X.size := by
  exact le_sup_of_le_left le_sup_right

/-- The cardinality of the section ring over any affine open is bounded by the
size of the scheme. -/
lemma cardinalMk_sections_le_size (X : Scheme.{u}) (U : X.affineOpens) :
    #(Γ(X, U)) ≤ X.size := by
  exact (le_ciSup Cardinal.bddAbove_of_small U).trans le_sup_right

private theorem size_le_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) : X.size ≤ Y.size := by
  let a : X.affineOpens → Y.affineOpens :=
    fun U ↦ ⟨e.inv ⁻¹ᵁ U, U.2.preimage_of_isIso e.inv⟩
  have ha : Function.Injective a := by
    intro U V h
    apply Subtype.ext
    have h' := congrArg (fun W : Y.affineOpens ↦ e.hom ⁻¹ᵁ W) h
    simpa only [a, ← Hom.comp_preimage, e.hom_inv_id, Hom.id_preimage] using h'
  refine sup_le (sup_le (aleph0_le_size Y) ?_) (ciSup_le' fun U ↦ ?_)
  · exact (Cardinal.mk_le_of_injective ha).trans (cardinalMk_affineOpens_le_size Y)
  · exact (Cardinal.mk_le_of_injective
      (ConcreteCategory.bijective_of_isIso (e.inv.app U)).injective).trans
        (cardinalMk_sections_le_size Y (a U))

private theorem cardinalMk_sections_le_of_finite_cover {X : Scheme.{u}} {ι : Type u} [Finite ι]
    (V : ι → X.Opens) (U : X.Opens) (hU : U = ⨆ i, V i)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hV : ∀ i, #(Γ(X, V i)) ≤ κ) :
    #(Γ(X, U)) ≤ κ := by
  let r : Γ(X, U) → ∀ i, Γ(X, V i) :=
    fun s i ↦ X.presheaf.map (homOfLE (by rw [hU]; exact le_iSup V i)).op s
  have hr : Function.Injective r := by
    intro s t h
    exact X.sheaf.eq_of_locally_eq' V U (fun i ↦ homOfLE (by rw [hU]; exact le_iSup V i))
      hU.le s t (fun i ↦ congrFun h i)
  refine (Cardinal.mk_le_of_injective hr).trans ?_
  rw [Cardinal.mk_pi]
  exact (Cardinal.prod_le_prod _ _ hV).trans
    ((Cardinal.prod_const' ι κ).trans_le
      (Cardinal.pow_le hκ (Cardinal.lt_aleph0_of_finite ι)))

private theorem size_le_of_basis {X : Scheme.{u}} {ι : Type u} (B : ι → X.Opens)
    (hB : Opens.IsBasis (Set.range B)) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hι : #ι ≤ κ) (hsections : ∀ i, #(Γ(X, B i)) ≤ κ) : X.size ≤ κ := by
  classical
  have hrep (U : X.affineOpens) : ∃ s : Finset ι, (U : X.Opens) = ⨆ i : s, B i := by
    obtain ⟨η, hη, a, ha⟩ := hB.exists_iSup_eq_of_isCompact U.1 U.2.isCompact
    letI := hη
    letI := Fintype.ofFinite η
    refine ⟨Finset.univ.image a, le_antisymm ?_ ?_⟩
    · rw [ha]
      exact iSup_le fun k ↦ le_iSup_of_le
        ⟨a k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩ le_rfl
    · refine iSup_le fun i ↦ ?_
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp i.2
      rw [← hk, ha]
      exact le_iSup (fun k ↦ B (a k)) k
  choose s hs using hrep
  have hs_inj : Function.Injective s := by
    intro U V h
    apply Subtype.ext
    exact (hs U).trans ((congrArg (fun t : Finset ι ↦ ⨆ i : t, B i) h).trans (hs V).symm)
  refine sup_le (sup_le hκ ?_) (ciSup_le' fun U ↦ ?_)
  · exact (Cardinal.mk_le_of_injective hs_inj).trans
      ((Cardinal.mk_le_of_surjective List.toFinset_surjective).trans
        ((Cardinal.mk_list_le_max ι).trans (max_le hκ hι)))
  · exact cardinalMk_sections_le_of_finite_cover (fun i : s U ↦ B i) U.1 (hs U) hκ
      (fun i ↦ hsections i)

private theorem size_opens_le_size {X : Scheme.{u}} (U : X.Opens) : U.toScheme.size ≤ X.size := by
  let a : U.toScheme.affineOpens → X.affineOpens :=
    fun V ↦ ((IsOpenImmersion.affineOpensEquiv U.ι) V).1
  have ha : Function.Injective a :=
    Subtype.val_injective.comp (IsOpenImmersion.affineOpensEquiv U.ι).injective
  refine sup_le (sup_le (X.aleph0_le_size) ?_) (ciSup_le' fun V ↦ ?_)
  · exact (Cardinal.mk_le_of_injective ha).trans (X.cardinalMk_affineOpens_le_size)
  · exact X.cardinalMk_sections_le_size (a V)

private theorem cardinalMk_le_of_finiteType {R A : CommRingCat.{u}} (g : R ⟶ A) (hg : g.hom.FiniteType) :
    #A ≤ #R ⊔ ℵ₀ := by
  letI := g.hom.toAlgebra
  haveI : Algebra.FiniteType R A := hg
  obtain ⟨s, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType R A)
  exact (Cardinal.mk_le_of_surjective hφ).trans
    (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le le_sup_left
        ((Cardinal.lt_aleph0_of_finite s).le.trans le_sup_right)) le_sup_right))

/-- The size of an affine scheme is the supremum of the cardinality of its global
section ring and the countable cardinal. -/
theorem size_of_isAffine (S : Scheme.{u}) [IsAffine S] :
    S.size = #(Γ(S, ⊤)) ⊔ ℵ₀ := by
  apply le_antisymm
  · exact size_le_of_basis (S.basicOpen (U := ⊤)) (isBasis_basicOpen S) le_sup_right
      le_sup_left (fun f ↦ (IsLocalization.cardinalMk_le (Submonoid.powers f)).trans le_sup_left)
  · exact sup_le (S.cardinalMk_sections_le_size ⟨⊤, isAffineOpen_top S⟩) (S.aleph0_le_size)

/-- The size of the spectrum of a commutative ring is the supremum of the
cardinality of the ring and the countable cardinal. -/
theorem size_Spec (R : CommRingCat.{u}) : (Spec R).size = #R ⊔ ℵ₀ := by
  rw [size_of_isAffine,
    Cardinal.mk_congr ((CategoryTheory.forget CommRingCat).mapIso (ΓSpecIso R)).toEquiv]

/-- The size of a scheme is bounded by the maximum of the countable cardinal,
the cardinality of an open cover's index type, and the supremum of the sizes of
the covering open subschemes. -/
theorem size_le_isOpenCover {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
    (hU : IsOpenCover U) :
    X.size ≤ max ℵ₀ (max (#ι) (⨆ i, (U i).toScheme.size)) := by
  let κ := max ℵ₀ (max (#ι) (⨆ i, (U i).toScheme.size))
  have hκ : ℵ₀ ≤ κ := le_max_left _ _
  have hI : #ι ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hUi (i) : (U i).toScheme.size ≤ κ :=
    (le_ciSup Cardinal.bddAbove_of_small i).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  let B : (Σ i, (U i).toScheme.affineOpens) → X.Opens :=
    fun V ↦ (U V.1).ι ''ᵁ V.2.1
  have hB : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨i, hi⟩ := hU.exists_mem x
    let y : (U i).toScheme := ⟨x, hi⟩
    obtain ⟨V, hV, hyV, hVW⟩ := Opens.isBasis_iff_nbhd.mp
      (U i).toScheme.isBasis_affineOpens (show y ∈ (U i).ι ⁻¹ᵁ W from hx)
    refine ⟨B ⟨i, ⟨V, hV⟩⟩, ⟨⟨i, ⟨V, hV⟩⟩, rfl⟩, ⟨y, hyV, rfl⟩, ?_⟩
    exact ((U i).ι.image_mono hVW).trans ((U i).ι.image_preimage_le W)
  apply size_le_of_basis B hB hκ
  · rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans
      ((mul_le_mul' hI (ciSup_le' fun i ↦
        (Scheme.cardinalMk_affineOpens_le_size (U i).toScheme).trans (hUi i))).trans_eq
          (Cardinal.mul_eq_self hκ))
  · intro V
    exact (Scheme.cardinalMk_sections_le_size (U V.1).toScheme V.2).trans (hUi V.1)

/-- The size of a scheme is bounded by the maximum of the index cardinal of a
nonempty-indexed open cover and the supremum of the sizes of the covering schemes. -/
theorem size_le_openCover {X : Scheme.{u}} (𝒰 : X.OpenCover.{u}) (hI : Nonempty 𝒰.I₀) :
    X.size ≤ max (#𝒰.I₀) (⨆ i, (𝒰.X i).size) := by
  have hsize : (⨆ i, (𝒰.f i).opensRange.toScheme.size) ≤ ⨆ i, (𝒰.X i).size :=
    ciSup_le' fun i ↦ (size_le_of_iso (𝒰.f i).isoOpensRange.symm).trans
      (le_ciSup Cardinal.bddAbove_of_small i)
  obtain ⟨i⟩ := hI
  refine (size_le_isOpenCover _ 𝒰.isOpenCover_opensRange).trans (max_le ?_ ?_)
  · exact (aleph0_le_size (𝒰.X i)).trans
      ((le_ciSup Cardinal.bddAbove_of_small i).trans (le_max_right _ _))
  · exact max_le_max le_rfl hsize

/-- A locally finite-type morphism with quasi-compact source bounds the size of
the source scheme by the size of the target scheme. -/
theorem size_le_of_locallyOfFiniteType {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] [CompactSpace X] :
    X.size ≤ S.size := by
  let 𝒞 := S.affineCover.pullback₁ f
  let 𝒟 : X.OpenCover.{u} := 𝒞.bind fun i ↦ (𝒞.X i).affineCover
  have hsize (i : 𝒟.I₀) : (𝒟.X i).size ≤ S.size := by
    let g := (𝒞.X i.1).affineCover.f i.2 ≫ S.affineCover.pullbackHom f i.1
    haveI : IsAffine (𝒟.X i) := Scheme.isAffine_affineCover (𝒞.X i.1) i.2
    haveI : LocallyOfFiniteType ((𝒞.X i.1).affineCover.f i.2) :=
      locallyOfFiniteType_of_isOpenImmersion _
    haveI : LocallyOfFiniteType (S.affineCover.pullbackHom f i.1) :=
      MorphismProperty.pullback_snd _ _ ‹LocallyOfFiniteType f›
    haveI : LocallyOfFiniteType g := locallyOfFiniteType_comp _ _
    have hg : g.appTop.hom.FiniteType := by
      simpa [Scheme.Hom.appLE] using
        g.finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (show ⊤ ≤ g ⁻¹ᵁ ⊤ from le_rfl)
    have ht : (S.affineCover.X i.1).size ≤ S.size :=
      (size_le_of_iso (S.affineCover.f i.1).isoOpensRange).trans
        (size_opens_le_size _)
    rw [size_of_isAffine]
    exact sup_le ((cardinalMk_le_of_finiteType _ hg).trans ((size_of_isAffine _).symm.le.trans ht)) (S.aleph0_le_size)
  let ℱ := 𝒟.finiteSubcover
  have hF (i : ℱ.I₀) : (ℱ.f i).opensRange.toScheme.size ≤ S.size :=
    (size_le_of_iso (ℱ.f i).isoOpensRange.symm).trans
      (hsize (𝒟.idx i.1))
  refine (size_le_isOpenCover _ ℱ.isOpenCover_opensRange).trans (max_le S.aleph0_le_size ?_)
  exact max_le ((Cardinal.lt_aleph0_of_finite ℱ.I₀).le.trans S.aleph0_le_size) (ciSup_le' hF)

private theorem cardinalMk_tensorProduct_le {R A B : Type u}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) (hB : #B ≤ κ) :
    #(A ⊗[R] B) ≤ κ := by
  let t : List (A × B) → A ⊗[R] B :=
    fun l ↦ (l.map fun p ↦ p.1 ⊗ₜ[R] p.2).sum
  have ht : Function.Surjective t := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨[], rfl⟩
    | tmul a b => exact ⟨[(a, b)], by simp [t]⟩
    | add x y hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨m, rfl⟩ := hy
      exact ⟨l ++ m, by simp [t]⟩
  refine (Cardinal.mk_le_of_surjective ht).trans ((Cardinal.mk_list_le_max _).trans ?_)
  simp only [Cardinal.mk_prod, Cardinal.lift_id]
  exact max_le hκ ((mul_le_mul' hA hB).trans_eq (Cardinal.mul_eq_self hκ))

private theorem size_pullback_le_of_isAffine {X Y S : Scheme.{u}}
    [IsAffine X] [IsAffine Y] [IsAffine S] (f : X ⟶ S) (g : Y ⟶ S)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hX : X.size ≤ κ) (hY : Y.size ≤ κ) :
    (pullback f g).size ≤ κ := by
  letI := f.appTop.hom.toAlgebra
  letI := g.appTop.hom.toAlgebra
  let e := asIso (pullback.map f g (Spec.map f.appTop) (Spec.map g.appTop)
    X.toSpecΓ Y.toSpecΓ S.toSpecΓ (toSpecΓ_naturality f) (toSpecΓ_naturality g))
  refine (size_le_of_iso (e ≪≫ pullbackSpecIso Γ(S, ⊤) Γ(X, ⊤) Γ(Y, ⊤))).trans ?_
  rw [size_Spec]
  exact sup_le (cardinalMk_tensorProduct_le hκ
    ((X.cardinalMk_sections_le_size ⟨⊤, isAffineOpen_top X⟩).trans hX)
    ((Y.cardinalMk_sections_le_size ⟨⊤, isAffineOpen_top Y⟩).trans hY)) hκ

/-- The size of the fibre product of two morphisms of schemes is bounded by
the maximum of the sizes of their source schemes. -/
theorem size_pullback_le {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    (pullback f g).size ≤ max X.size Y.size := by
  classical
  let κ := max X.size Y.size
  have hκ : ℵ₀ ≤ κ := X.aleph0_le_size.trans (le_max_left _ _)
  -- The base affine open is only an existence condition, not part of the index.
  let I := {UV : X.affineOpens × Y.affineOpens //
    ∃ W : S.affineOpens, UV.1.1 ≤ f ⁻¹ᵁ W.1 ∧ UV.2.1 ≤ g ⁻¹ᵁ W.1}
  let B : I → (pullback f g).Opens :=
    fun i ↦ pullback.fst f g ⁻¹ᵁ i.1.1.1 ⊓ pullback.snd f g ⁻¹ᵁ i.1.2.1
  have hB : IsOpenCover B := by
    apply IsOpenCover.mk
    apply top_le_iff.mp
    intro p _
    let x := pullback.fst f g p
    let y := pullback.snd f g p
    have hxy : f x = g y := by
      simpa only [Hom.comp_apply] using
        congrArg (fun k : pullback f g ⟶ S ↦ k p) (pullback.condition (f := f) (g := g))
    obtain ⟨W, hW, hpW, _⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show f x ∈ (⊤ : S.Opens) from trivial)
    obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ f ⁻¹ᵁ W from hpW)
    obtain ⟨V, hV, hyV, hVW⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show y ∈ g ⁻¹ᵁ W by change g y ∈ W; rwa [← hxy])
    exact Opens.mem_iSup.mpr
      ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), ⟨⟨W, hW⟩, hUW, hVW⟩⟩, hxU, hyV⟩
  have hI : #I ≤ κ := by
    refine (Cardinal.mk_le_of_injective (Subtype.val_injective :
      Function.Injective (Subtype.val : I → X.affineOpens × Y.affineOpens))).trans ?_
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul'
      (X.cardinalMk_affineOpens_le_size.trans (le_max_left _ _))
      (Y.cardinalMk_affineOpens_le_size.trans (le_max_right _ _))).trans_eq
        (Cardinal.mul_eq_self hκ)
  have hsize (i : I) : (B i).toScheme.size ≤ κ := by
    obtain ⟨W, hUW, hVW⟩ := i.2
    have h := Hom.isPullback_resLE (IsPullback.of_hasPullback f g) hVW hUW
      (show B i = pullback.fst f g ⁻¹ᵁ i.1.1.1 ⊓ pullback.snd f g ⁻¹ᵁ i.1.2.1 from rfl)
    exact (size_le_of_iso h.isoPullback).trans
      (size_pullback_le_of_isAffine _ _ hκ
        ((size_opens_le_size i.1.1.1).trans (le_max_left _ _))
        ((size_opens_le_size i.1.2.1).trans (le_max_right _ _)))
  exact (size_le_isOpenCover B hB).trans
    (max_le hκ (max_le hI (ciSup_le' hsize)))

/-- The size of a scheme presenting a fibre product is bounded by the maximum
of the sizes of the two schemes over the base. -/
theorem size_le_of_isPullback {X Y S P : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}
    {fst : P ⟶ X} {snd : P ⟶ Y} (h : IsPullback fst snd f g) :
    P.size ≤ max X.size Y.size := by
  exact (size_le_of_iso h.isoPullback).trans (size_pullback_le f g)

/-- The size of a scheme is the maximum of the countable cardinal, the cardinality
of its affine opens, and the supremum of their section-ring cardinalities. -/
theorem size_eq (X : Scheme.{u}) :
    size X = max (max ℵ₀ (#X.affineOpens)) (⨆ U : X.affineOpens, #(Γ(X, U))) := by
  rfl

/-- Isomorphic schemes have the same size. -/
theorem size_eq_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) : size X = size Y := by
  exact le_antisymm (size_le_of_iso e) (size_le_of_iso e.symm)

/-- The object property of schemes of size at most `κ`. -/
def sizeLE (κ : Cardinal.{u}) : ObjectProperty Scheme.{u} :=
  fun X ↦ X.size ≤ κ

/-- Membership in `sizeLE κ` is the inequality `size X ≤ κ`. -/
theorem sizeLE_iff (κ : Cardinal.{u}) (X : Scheme.{u}) :
    sizeLE κ X ↔ X.size ≤ κ := by
  rfl

namespace sizeLE

/-- The property of having size at most `κ` is invariant under isomorphism of schemes. -/
instance instIsClosedUnderIsomorphisms (κ : Cardinal.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms (sizeLE κ) where
  of_iso e hX := by
    change _ ≤ κ at hX ⊢
    rwa [← size_eq_of_iso e]

/-- Schemes of size at most `κ` form an essentially small object property in universe `u`. -/
instance essentiallySmall (κ : Cardinal.{u}) :
    ObjectProperty.EssentiallySmall.{u} (sizeLE κ) := by
  classical
  let R := MvPolynomial κ.out ℤ
  let Q : ObjectProperty Scheme.{u} :=
    .ofObj (fun I : Ideal R ↦ Spec (.of (R ⧸ I)))
  let P := Q.colimitsCardinalClosure (2 ^ κ)
  haveI : ObjectProperty.Small.{u} Q := inferInstance
  haveI : ObjectProperty.EssentiallySmall.{u} P := inferInstance
  have hspec (A : CommRingCat.{u}) (hA : #A ≤ κ) : P (Spec A) := by
    have hA' : #A ≤ #κ.out := by simpa only [Cardinal.mk_out] using hA
    obtain ⟨e⟩ : Nonempty (A ↪ κ.out) := hA'
    obtain ⟨v, hv⟩ := e.injective.hasLeftInverse
    let φ : R →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) v
    have hφ : Function.RightInverse (fun a : A ↦ (MvPolynomial.X (e a) : R)) φ := by
      intro a
      exact (MvPolynomial.eval₂Hom_X' (Int.castRingHom A) v (e a)).trans (hv a)
    let eA := (RingHom.quotientKerEquivOfRightInverse hφ).toCommRingCatIso
    apply P.prop_of_iso (Scheme.Spec.mapIso eA.op).symm
    exact Q.le_colimitsCardinalClosure (2 ^ κ) _ ⟨RingHom.ker φ⟩
  refine ObjectProperty.EssentiallySmall.of_le (Q := P) ?_
  intro S hS
  change S.size ≤ κ at hS
  have hκ : ℵ₀ ≤ κ := S.aleph0_le_size.trans hS
  have hJ : HasCardinalLT (Arrow S.AffineZariskiSite) (2 ^ κ) := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hinj : Function.Injective
        (fun a : Arrow S.AffineZariskiSite ↦ (a.left, a.right)) := by
      intro a b hab
      exact Arrow.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab) (Subsingleton.elim _ _)
    apply lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj)
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact ((mul_le_mul' (S.cardinalMk_affineOpens_le_size.trans hS)
      (S.cardinalMk_affineOpens_le_size.trans hS)).trans_eq
        (Cardinal.mul_eq_self hκ)).trans_lt (Cardinal.cantor κ)
  haveI := Q.isClosedUnderColimitsOfShape_colimitsCardinalClosure (2 ^ κ)
    S.AffineZariskiSite hJ
  exact P.prop_of_isColimit (Scheme.AffineZariskiSite.isColimitCocone S)
    (fun U ↦ hspec _ ((S.cardinalMk_sections_le_size ⟨U.1, U.2⟩).trans hS))

end sizeLE

/-- For every cardinal `κ`, a small family of schemes represents every scheme of size
at most `κ` up to isomorphism. -/
theorem exists_small_of_size_le (κ : Cardinal.{u}) :
    ∃ (A : Type u) (X : A → Scheme.{u}),
      ∀ S : Scheme.{u}, S.size ≤ κ → ∃ a, Nonempty (X a ≅ S) := by
  obtain ⟨Q, hQ, h⟩ := ObjectProperty.EssentiallySmall.exists_small_le' (sizeLE κ)
  letI := hQ
  refine ⟨Shrink (Subtype Q), fun a ↦ ((equivShrink (Subtype Q)).symm a).1, ?_⟩
  intro S hS
  obtain ⟨T, hT, ⟨e⟩⟩ := h S hS
  refine ⟨equivShrink (Subtype Q) ⟨T, hT⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using (show Nonempty (T ≅ S) from ⟨e.symm⟩)

end AlgebraicGeometry.Scheme
