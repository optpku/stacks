module

public import ReasLib.AlgebraicGeometry.Scheme.SmallBoundClosed
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Size
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Cardinal AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

private theorem size_le_countableSuccBound (S : Scheme.{u}) :
    S.size ≤ Cardinal.countableSuccBound S.size :=
  (Order.le_succ _).trans (le_max_right _ _)

private theorem power_le_countableSuccBound (S : Scheme.{u}) :
    S.size ^ ℵ₀ ≤ Cardinal.countableSuccBound S.size :=
  le_max_left _ _

/-- If `X`, `Y`, and `S` satisfy `P`, then the scheme fibre product
`pullback f g` is isomorphic to an object satisfying `P`. -/
theorem isoClosure_pullback {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {X Y S : Scheme.{u}} (hX : P X) (hY : P Y) (hS : P S) (f : X ⟶ S) (g : Y ⟶ S) :
    P.isoClosure (pullback f g) := by
  rcases le_total X.size Y.size with h | h
  · exact hP.isoClosure_of_size_le_bound hY
      ((size_pullback_le f g).trans ((max_le h le_rfl).trans (size_le_countableSuccBound Y)))
  · exact hP.isoClosure_of_size_le_bound hX
      ((size_pullback_le f g).trans ((max_le le_rfl h).trans (size_le_countableSuccBound X)))

/-- The fibre product of morphisms in the full subcategory of `P` exists. -/
theorem hasPullback {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {X Y S : P.FullSubcategory} (f : X ⟶ S) (g : Y ⟶ S) : HasPullback f g := by
  apply (hP.hasLimit_iff (cospan f g)).mpr
  exact hasLimit_of_iso (cospanCompIso P.ι f g).symm

/-- The inclusion of a small bound-closed full subcategory of schemes preserves fibre products. -/
theorem preservesPullback {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {X Y S : P.FullSubcategory} (f : X ⟶ S) (g : Y ⟶ S) :
    PreservesLimit (cospan f g) P.ι := by
  letI := Scheme.hasPullback hP f g
  letI : HasLimit (cospan f g ⋙ P.ι) :=
    (hP.hasLimit_iff (cospan f g)).mp inferInstance
  letI := hP.isIso_limit_post (cospan f g)
  exact preservesLimit_of_isIso_post P.ι (cospan f g)

private theorem hasColimit_countable_discrete {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {ι : Type u} [Countable ι]
    (F : Discrete ι ⥤ P.FullSubcategory) : HasColimit F := by
  letI : Countable (Shrink.{0} ι) := Countable.of_equiv ι (equivShrink.{0} ι)
  let e := Discrete.equivalence (equivShrink.{0} ι).symm
  letI : HasColimit (e.functor ⋙ F) :=
    (hP.hasColimit_iff (e.functor ⋙ F)).mpr inferInstance
  exact hasColimit_of_equivalence_comp e

private theorem preservesColimits_countable_discrete {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {ι : Type u} [Countable ι] :
    PreservesColimitsOfShape (Discrete ι) P.ι := by
  letI : Countable (Shrink.{0} ι) := Countable.of_equiv ι (equivShrink.{0} ι)
  letI : PreservesColimitsOfShape (Discrete (Shrink.{0} ι)) P.ι := by
    constructor
    intro F
    letI : HasColimit (F ⋙ P.ι) := inferInstance
    letI : HasColimit F := (hP.hasColimit_iff F).mpr inferInstance
    letI := hP.isIso_colimit_post F
    exact preservesColimit_of_isIso_post P.ι F
  exact preservesColimitsOfShape_of_equiv
    (Discrete.equivalence (equivShrink.{0} ι).symm) P.ι

/-- The coproduct in `Scheme` of an at most countable family of objects
satisfying `P` is isomorphic to an object satisfying `P`. -/
theorem isoClosure_sigma {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {ι : Type u} [Countable ι] (S : ι → Scheme.{u}) (hS : ∀ i, P (S i)) :
    P.isoClosure (∐ S) := by
  let S' : ι → P.FullSubcategory := fun i ↦ ⟨S i, hS i⟩
  letI := hasColimit_countable_discrete hP (Discrete.functor S')
  letI := preservesColimits_countable_discrete (ι := ι) hP
  exact ⟨(colimit (Discrete.functor S')).obj, (colimit (Discrete.functor S')).property,
    ⟨(HasColimit.isoOfNatIso (Discrete.compNatIsoDiscrete S' P.ι)).symm ≪≫
      (preservesColimitIso P.ι (Discrete.functor S')).symm⟩⟩

/-- An at most countable coproduct of objects of the full subcategory of `P` exists. -/
theorem hasCoproduct {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {ι : Type u} [Countable ι] (S : ι → P.FullSubcategory) : HasCoproduct S := by
  exact hasColimit_countable_discrete hP (Discrete.functor S)

/-- The inclusion of a small bound-closed full subcategory of schemes preserves countable coproducts. -/
theorem preservesCoproduct {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {ι : Type u} [Countable ι] (S : ι → P.FullSubcategory) :
    PreservesColimit (Discrete.functor S) P.ι := by
  letI := preservesColimits_countable_discrete (ι := ι) hP
  infer_instance

/-- If `S` satisfies `P` and `f : U ⟶ S` is an open immersion, then `U` is
isomorphic to an object satisfying `P`. -/
theorem isoClosure_of_isOpenImmersion {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {U S : Scheme.{u}} (hS : P S) (f : U ⟶ S) [IsOpenImmersion f] :
    P.isoClosure U := by
  have hopen (V : S.Opens) : V.toScheme.size ≤ S.size := by
    let a : V.toScheme.affineOpens → S.affineOpens :=
      fun W ↦ ((IsOpenImmersion.affineOpensEquiv V.ι) W).1
    have ha : Function.Injective a :=
      Subtype.val_injective.comp (IsOpenImmersion.affineOpensEquiv V.ι).injective
    refine sup_le (sup_le S.aleph0_le_size ?_) (ciSup_le' fun W ↦ ?_)
    · exact (Cardinal.mk_le_of_injective ha).trans S.cardinalMk_affineOpens_le_size
    · exact S.cardinalMk_sections_le_size (a W)
  apply hP.isoClosure_of_size_le_bound hS
  rw [size_eq_of_iso f.isoOpensRange]
  exact (hopen f.opensRange).trans (size_le_countableSuccBound S)

private theorem size_le_of_quasiCompact_locallyOfFiniteType {T S : Scheme.{u}}
    (f : T ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] : T.size ≤ S.size := by
  let U : S.affineOpens → T.Opens := fun V ↦ f ⁻¹ᵁ V.1
  have hU : IsOpenCover U := by
    apply IsOpenCover.mk
    apply top_le_iff.mp
    intro x _
    obtain ⟨V, hV, hx, _⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show f x ∈ (⊤ : S.Opens) from trivial)
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hx⟩
  apply (size_le_isOpenCover U hU).trans
  apply le_trans (max_le S.aleph0_le_size (max_le S.cardinalMk_affineOpens_le_size
    (ciSup_le' fun V ↦ ?_))) le_rfl
  letI : CompactSpace (U V).toScheme :=
    isCompact_iff_compactSpace.mp (f.isCompact_preimage V.2.isCompact)
  exact (size_le_of_locallyOfFiniteType ((U V).ι ≫ f)).trans le_rfl

/-- If `S` satisfies `P` and `f : T ⟶ S` is a closed immersion, then `T` is
isomorphic to an object satisfying `P`. -/
theorem isoClosure_of_isClosedImmersion {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {T S : Scheme.{u}} (hS : P S) (f : T ⟶ S) [IsClosedImmersion f] :
    P.isoClosure T := by
  exact hP.isoClosure_of_size_le_bound hS
    ((size_le_of_quasiCompact_locallyOfFiniteType f).trans (size_le_countableSuccBound S))

/-- If `S` satisfies `P` and `f : T ⟶ S` is of finite type, then `T` is
isomorphic to an object satisfying `P`. -/
theorem isoClosure_of_finiteType {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {T S : Scheme.{u}} (hS : P S) (f : T ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f] :
    P.isoClosure T := by
  exact hP.isoClosure_of_size_le_bound hS
    ((size_le_of_quasiCompact_locallyOfFiniteType f).trans (size_le_countableSuccBound S))

/-- If a scheme `S` has an open covering `U` and some `T` satisfying `P` has
`(U i).toScheme.size ≤ T.size ^ ℵ₀` for all `i` and `#ι ≤ T.size ^ ℵ₀`, then `S` is isomorphic
to an object satisfying `P`. -/
theorem isoClosure_of_isOpenCover_size_le {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {S T : Scheme.{u}} {ι : Type u} (hT : P T)
    (U : ι → S.Opens) (hU : IsOpenCover U)
    (hsize : ∀ i, (U i).toScheme.size ≤ T.size ^ ℵ₀) (hι : #ι ≤ T.size ^ ℵ₀) :
    P.isoClosure S := by
  apply hP.isoClosure_of_size_le_bound hT
  apply (size_le_isOpenCover U hU).trans
  apply le_trans (max_le ?_ (max_le hι (ciSup_le' hsize)))
    (power_le_countableSuccBound T)
  exact T.aleph0_le_size.trans (Cardinal.self_le_power _ (by simp))

/-- If `S` satisfies `P` and `f : T ⟶ S` is locally of finite type, and `T`
admits an affine open covering of cardinality at most `S.size ^ ℵ₀`, then `T` is isomorphic to
an object satisfying `P`. -/
theorem isoClosure_of_locallyOfFiniteType_affine_le_power {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {T S : Scheme.{u}} (hS : P S) (f : T ⟶ S)
    [LocallyOfFiniteType f] {ι : Type u} (U : ι → T.Opens) (hU : IsOpenCover U)
    (hAff : ∀ i, IsAffineOpen (U i)) (hι : #ι ≤ S.size ^ ℵ₀) :
    P.isoClosure T := by
  apply isoClosure_of_isOpenCover_size_le hP hS U hU _ hι
  intro i
  letI : IsAffine (U i).toScheme := hAff i
  exact (size_le_of_locallyOfFiniteType ((U i).ι ≫ f)).trans
    (Cardinal.self_le_power _ (by simp))

/-- If `S` satisfies `P` and `f : T ⟶ S` is locally of finite type, and `T` admits an affine open
covering of cardinality at most `|ℝ| = 2 ^ ℵ₀ = ℵ₀ ^ ℵ₀`, then `T` is isomorphic to an object
satisfying `P`. -/
theorem isoClosure_of_locallyOfFiniteType_affine_le_continuum {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {T S : Scheme.{u}} (hS : P S) (f : T ⟶ S)
    [LocallyOfFiniteType f] {ι : Type u} (U : ι → T.Opens) (hU : IsOpenCover U)
    (hAff : ∀ i, IsAffineOpen (U i)) (hι : #ι ≤ 2 ^ ℵ₀) :
    P.isoClosure T := by
  apply isoClosure_of_locallyOfFiniteType_affine_le_power hP hS f U hU hAff
  exact hι.trans (Cardinal.power_le_power_right
    ((Cardinal.natCast_le_aleph0 : (2 : Cardinal.{u}) ≤ ℵ₀).trans S.aleph0_le_size))

/-- If `S` satisfies `P` and `f : T ⟶ S` is a monomorphism which is either
quasi-compact or locally of finite presentation, then `T` is isomorphic to an object
satisfying `P`. -/
theorem isoClosure_of_mono {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {T S : Scheme.{u}} (hS : P S) (f : T ⟶ S) [Mono f]
    (h : QuasiCompact f ∨ LocallyOfFinitePresentation f) :
    P.isoClosure T := by
  apply hP.isoClosure_of_size_le_bound hS
  rcases h with h | h
  · letI := h
    exact (size_le_of_mono_quasiCompact f).trans (size_le_countableSuccBound S)
  · letI := h
    exact (size_le_of_mono_locallyOfFinitePresentation f).trans (size_le_countableSuccBound S)

/-- If `T` is an affine scheme satisfying `P` and `I` is an ideal of `Γ(T, ⊤)`,
then `Spec` of the `I`-adic completion is isomorphic to an object satisfying `P`. -/
theorem isoClosure_specAdicCompletion {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {T : Scheme.{u}} (hT : P T) [IsAffine T] (I : Ideal Γ(T, ⊤)) :
    P.isoClosure (Spec (.of (AdicCompletion I Γ(T, ⊤)))) := by
  have hc : #(AdicCompletion I Γ(T, ⊤)) ≤ #(Γ(T, ⊤)) ^ ℵ₀ := by
    apply (Cardinal.mk_le_of_injective
      (Subtype.val_injective : Function.Injective
        (Subtype.val : AdicCompletion I Γ(T, ⊤) → _))).trans
    rw [Cardinal.mk_pi]
    apply (Cardinal.prod_le_prod _ (fun _ : ℕ ↦ #(Γ(T, ⊤)))
      (fun n ↦ Cardinal.mk_le_of_surjective (Submodule.Quotient.mk_surjective _))).trans
    simp [Cardinal.prod_const]
  apply hP.isoClosure_of_size_le_bound hT
  rw [size_Spec]
  apply (sup_le ?_ ?_).trans (power_le_countableSuccBound T)
  · exact hc.trans (Cardinal.power_le_power_right
      (T.cardinalMk_sections_le_size ⟨⊤, isAffineOpen_top T⟩))
  · exact T.aleph0_le_size.trans (Cardinal.self_le_power _ (by simp))

/-- If `T` is an affine scheme satisfying `P` and `R'` is a finite type
`Γ(T, ⊤)`-algebra, then `Spec R'` is isomorphic to an object satisfying `P`. -/
theorem isoClosure_specFiniteType {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {T : Scheme.{u}} (hT : P T) [IsAffine T] {R' : Type u} [CommRing R']
    [Algebra Γ(T, ⊤) R'] [Algebra.FiniteType Γ(T, ⊤) R'] :
    P.isoClosure (Spec (.of R')) := by
  apply hP.isoClosure_of_size_le_bound hT
  obtain ⟨a, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType Γ(T, ⊤) R')
  rw [size_Spec]
  apply (sup_le ?_ T.aleph0_le_size).trans (size_le_countableSuccBound T)
  exact (Cardinal.mk_le_of_surjective hφ).trans
    (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le (T.cardinalMk_sections_le_size ⟨⊤, isAffineOpen_top T⟩)
        ((Cardinal.lt_aleph0_of_finite a).le.trans T.aleph0_le_size)) T.aleph0_le_size))

/-- If `T` is an affine scheme satisfying `P` and `S` is a submonoid of
`Γ(T, ⊤)`, then `Spec` of the localization is isomorphic to an object satisfying `P`. -/
theorem isoClosure_specLocalization {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {T : Scheme.{u}} (hT : P T) [IsAffine T]
    (S : Submonoid Γ(T, ⊤)) :
    P.isoClosure (Spec (.of (Localization S))) := by
  apply hP.isoClosure_of_size_le_bound hT
  rw [size_Spec]
  apply (sup_le_sup (IsLocalization.cardinalMk_le S) le_rfl).trans
  rw [← size_of_isAffine T]
  exact size_le_countableSuccBound T

/-- If `T` is an affine scheme satisfying `P` and `p` is a prime ideal of
`Γ(T, ⊤)`, then `Spec` of an algebraic closure of the residue field `κ(p)` is isomorphic to an
object satisfying `P`. -/
theorem isoClosure_specAlgebraicClosureResidueField {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {T : Scheme.{u}} (hT : P T) [IsAffine T]
    (p : Ideal Γ(T, ⊤)) [p.IsPrime] :
    P.isoClosure (Spec (.of (AlgebraicClosure (Ideal.ResidueField p)))) := by
  have hp : #(Ideal.ResidueField p) ≤ #(Γ(T, ⊤)) := by
    rw [IsFractionRing.cardinalMk (Γ(T, ⊤) ⧸ p) (Ideal.ResidueField p)]
    exact Cardinal.mk_le_of_surjective (Ideal.Quotient.mk_surjective)
  apply hP.isoClosure_of_size_le_bound hT
  rw [size_Spec]
  apply (sup_le ?_ T.aleph0_le_size).trans (size_le_countableSuccBound T)
  exact (Algebra.IsAlgebraic.cardinalMk_le_max (Ideal.ResidueField p)
    (AlgebraicClosure (Ideal.ResidueField p))).trans
      (max_le (hp.trans (T.cardinalMk_sections_le_size ⟨⊤, isAffineOpen_top T⟩))
        T.aleph0_le_size)

/-- If `T` is an affine scheme satisfying `P` and `R'` is a subring of
`Γ(T, ⊤)`, then `Spec R'` is isomorphic to an object satisfying `P`. -/
theorem isoClosure_specSubring {P : ObjectProperty Scheme.{u}} (hP : IsSmallBoundClosed P)
    {T : Scheme.{u}} (hT : P T) [IsAffine T] (R' : Subring Γ(T, ⊤)) :
    P.isoClosure (Spec (.of R')) := by
  apply hP.isoClosure_of_size_le_bound hT
  rw [size_Spec]
  apply (sup_le_sup (Cardinal.mk_le_of_injective R'.subtype_injective) le_rfl).trans
  rw [← size_of_isAffine T]
  exact size_le_countableSuccBound T

/-- If `T` is an affine scheme satisfying `P` and `X` is of finite type over
a ring of cardinality at most `#(Γ(T, ⊤)) ^ ℵ₀`, then `X` is isomorphic to an object
satisfying `P`. -/
theorem isoClosure_finiteTypeOverCardinal {P : ObjectProperty Scheme.{u}}
    (hP : IsSmallBoundClosed P) {T : Scheme.{u}} (hT : P T) [IsAffine T]
    {A : Type u} [CommRing A] (hA : #A ≤ #(Γ(T, ⊤)) ^ ℵ₀) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [LocallyOfFiniteType f] [QuasiCompact f] :
    P.isoClosure X := by
  apply hP.isoClosure_of_size_le_bound hT
  apply (size_le_of_quasiCompact_locallyOfFiniteType f).trans
  rw [size_Spec]
  apply (sup_le ?_ ?_).trans (power_le_countableSuccBound T)
  · exact hA.trans (Cardinal.power_le_power_right
      (T.cardinalMk_sections_le_size ⟨⊤, isAffineOpen_top T⟩))
  · exact T.aleph0_le_size.trans (Cardinal.self_le_power _ (by simp))

end AlgebraicGeometry.Scheme
