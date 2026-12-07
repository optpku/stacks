module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf.Representable
public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf.Coproduct
public import ReasLib.CategoryTheory.Sites.QuasiCompact.TestSet
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Cohomology test sets on a site

This leaf owns the stronger test-set package used for filtered-colimit comparisons of sheaf
cohomology.  The underlying quasi-compact test-set notion and finite representable coproducts
remain in `QuasiCompact.TestSet`; this file only adds the cohomological refinement and its bridge.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf
open CategoryTheory.GrothendieckTopology.QuasiCompact.TestSet
open CategoryTheory.SemiRepresentableFamily.Over

noncomputable section

universe i vi z w v u

namespace CategoryTheory.GrothendieckTopology.Cohomology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type (max u v))]

/-- A cohomology test set satisfies the local-surjection, product, equalizer, and
quasi-compactness conditions needed for filtered-colimit cohomology. -/
@[mk_iff testSet_iff]
class TestSet (S : Set (Sheaf J (Type (max u v)))) : Prop where
  /-- Some member of the test set covers the terminal sheaf locally. -/
  exists_surjective_to_terminal :
    ∃ K : Sheaf J (Type (max u v)), K ∈ S ∧
      IsLocallySurjective (terminal.from K)
  /-- A locally surjective map into a test object can be refined by another test object. -/
  refine_surjection
      {F K : Sheaf J (Type (max u v))} (π : F ⟶ K)
      (hK : K ∈ S) (hπ : IsLocallySurjective π) :
      ∃ K' : Sheaf J (Type (max u v)), K' ∈ S ∧
        ∃ κ : K' ⟶ F, IsLocallySurjective (κ ≫ π)
  /-- Test objects are closed under products up to a locally surjective cover. -/
  surjective_product
      {K K' : Sheaf J (Type (max u v))} (hK : K ∈ S) (hK' : K' ∈ S) :
      ∃ K'' : Sheaf J (Type (max u v)), K'' ∈ S ∧
        ∃ π : K'' ⟶ K ⨯ K', IsLocallySurjective π
  /-- Equalizers of maps between test objects admit locally surjective test covers. -/
  surjective_equalizer
      {K K' : Sheaf J (Type (max u v))} (a b : K ⟶ K')
      (hK : K ∈ S) (hK' : K' ∈ S) :
      ∃ K'' : Sheaf J (Type (max u v)), K'' ∈ S ∧
        ∃ π : K'' ⟶ equalizer a b, IsLocallySurjective π
  /-- Every member of the test set is quasi-compact. -/
  quasiCompact
      {K : Sheaf J (Type (max u v))} (hK : K ∈ S) :
      K.IsQuasiCompactObject

/-- A cohomology test set is a quasi-compact test set for global sections. -/
@[stacks 0GN3 "cohomology test set implies quasi-compact test set"]
instance TestSet.toQuasiCompactTestSet
    (S : Set (Sheaf J (Type (max u v)))) [TestSet J S] :
    IsQuasiCompactTestSet J S where
  lift_terminal {F} hF := by
    obtain ⟨K, hK, hKπ⟩ := TestSet.exists_surjective_to_terminal (J := J) (S := S)
    let f := terminal.from F
    let g := terminal.from K
    have hp : IsLocallySurjective (pullback.snd f g) := by
      letI : IsLocallySurjective f := hF
      constructor
      intro U s
      refine J.superset_covering ?_ (Presheaf.imageSieve_mem J f.hom (g.hom.app _ s))
      intro V φ hφ
      obtain ⟨t, ht⟩ := hφ
      have ht' : f.hom.app (Opposite.op V) t =
          g.hom.app (Opposite.op V) (K.obj.map φ.op s) :=
        ht.trans (g.hom.naturality_apply φ.op s).symm
      let E := sheafToPresheaf J (Type (max u v)) ⋙
        (evaluation Cᵒᵖ (Type (max u v))).obj (Opposite.op V)
      have hc := (IsPullback.of_hasPullback f g).map E
      obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback hc t (K.obj.map φ.op s) ht'
      exact ⟨z, hz⟩
    obtain ⟨K', hK', κ, hκ⟩ := TestSet.refine_surjection (S := S)
      (pullback.snd f g) hK hp
    refine ⟨K', hK', κ ≫ pullback.fst f g, ?_⟩
    letI : IsLocallySurjective (κ ≫ pullback.snd f g) := hκ
    letI : IsLocallySurjective g := hKπ
    have heq : (κ ≫ pullback.fst f g) ≫ f =
        (κ ≫ pullback.snd f g) ≫ g := by
      simp only [Category.assoc, pullback.condition]
    change IsLocallySurjective ((κ ≫ pullback.fst f g) ≫ f)
    rw [heq]
    infer_instance
  quasiCompact_selfProduct hK := by
    obtain ⟨K', hK', π, hπ⟩ := TestSet.surjective_product (S := S) hK hK
    exact Sheaf.IsQuasiCompactObject.of_locallySurjective π hπ (TestSet.quasiCompact hK')

/-- Use the same specified collection as the global-sections test set; no sheaf is selected. -/
theorem TestSet.hasTestSet
    (S : Set (Sheaf J (Type (max u v)))) [TestSet J S] :
    QuasiCompact.HasTestSet J :=
  ⟨⟨S, inferInstance⟩⟩

/-- The degree-zero set-valued comparison supplied by a cohomology test set. -/
theorem TestSet.globalSectionsComparison_isIso
    (S : Set (Sheaf J (Type (max u v)))) [TestSet J S]
    {I : Type i} [Category.{max u v} I] [Small.{max u v} I] [IsFiltered I]
    (F : I ⥤ Sheaf J (Type (max u v))) :
    IsIso (Sheaf.FilteredColimit.GlobalSections.comparison J F) :=
  Sheaf.FilteredColimit.GlobalSections.isIso_of_testSet J F (TestSet.hasTestSet J S)

section CanonicalComparison

variable {I : Type i} [Category.{vi} I]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasExt.{z} (Sheaf J AddCommGrpCat.{w})]

/-- The canonical comparison in any degree. Its construction needs neither a test set nor
filteredness: it is induced by applying cohomology to the colimit inclusions.
The coefficient universe `w` and Ext universe `z` are independent of the site's universes. -/
noncomputable abbrev colimitComparison
    (ℱ : I ⥤ Sheaf J AddCommGrpCat.{w}) [HasColimit ℱ] (p : ℕ)
    [HasColimit (ℱ ⋙ Sheaf.functorH.{z, w, v, u} J p)] :=
  colimit.post ℱ (Sheaf.functorH.{z, w, v, u} J p)

/-- On each colimit inclusion the comparison is the map induced on cohomology. -/
@[reassoc (attr := simp)]
theorem ι_colimitComparison
    (ℱ : I ⥤ Sheaf J AddCommGrpCat.{w}) [HasColimit ℱ] (p : ℕ)
    [HasColimit (ℱ ⋙ Sheaf.functorH.{z, w, v, u} J p)] (i : I) :
    colimit.ι (ℱ ⋙ Sheaf.functorH.{z, w, v, u} J p) i ≫ colimitComparison J ℱ p =
      (Sheaf.functorH.{z, w, v, u} J p).map (colimit.ι ℱ i) :=
  colimit.ι_post ℱ (Sheaf.functorH.{z, w, v, u} J p) i

/-- The maps induced by the colimit inclusions characterize the comparison uniquely. -/
theorem colimitComparison_unique
    (ℱ : I ⥤ Sheaf J AddCommGrpCat.{w}) [HasColimit ℱ] (p : ℕ)
    [HasColimit (ℱ ⋙ Sheaf.functorH.{z, w, v, u} J p)]
    (m : colimit (ℱ ⋙ Sheaf.functorH.{z, w, v, u} J p) ⟶
      (Sheaf.functorH.{z, w, v, u} J p).obj (colimit ℱ))
    (hm : ∀ i, colimit.ι (ℱ ⋙ Sheaf.functorH.{z, w, v, u} J p) i ≫ m =
      (Sheaf.functorH.{z, w, v, u} J p).map (colimit.ι ℱ i)) :
    m = colimitComparison J ℱ p := by
  apply colimit.hom_ext
  intro i
  exact (hm i).trans (ι_colimitComparison J ℱ p i).symm

end CanonicalComparison

section Comparison

variable {I : Type i} [Category.{vi} I] [IsFiltered I]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasExt.{z} (Sheaf J AddCommGrpCat.{w})]

/-- Filtered colimits commute with every degree of sheaf cohomology under a cohomology test set. -/
@[stacks 0GN3 "cohomology commutes with filtered colimits from a test set"]
theorem colimitComparison_isIso
    (S : Set (Sheaf J (Type (max u v)))) [TestSet J S]
    (ℱ : I ⥤ Sheaf J AddCommGrpCat.{w}) [HasColimit ℱ] (p : ℕ)
    [HasColimit (ℱ ⋙ Sheaf.functorH.{z, w, v, u} J p)] :
    IsIso (colimit.post ℱ (Sheaf.functorH.{z, w, v, u} J p)) := sorry

end Comparison

/-- A basis of site objects satisfying the finite-refinement and equalizer-cover clauses from
the cohomological colimit criterion. -/
@[mk_iff basis_iff]
class Basis (B : Set C) : Prop
    extends QuasiCompact.TestSet.RefiningBasis J B where
  /-- Equalizers of representable maps from `B` admit finite representable coproduct covers. -/
  surjective_equalizer :
    ∀ ⦃U U' : C⦄ (a b : U ⟶ U'), U ∈ B → U' ∈ B →
      ∃ K : Sheaf J (Type (max u v)),
        K ∈ finiteRepresentableCoproducts J B ∧
          ∃ π : K ⟶ equalizer (J.sheafifiedRepresentableMap a)
              (J.sheafifiedRepresentableMap b),
            IsLocallySurjective π

/-- Finite covering refinements make every basis object quasi-compact. -/
theorem Basis.quasiCompact_basisObject
    {B : Set C} [RefiningBasis J B] {U : C} (hU : U ∈ B) :
    J.QuasiCompactObject U := by
  classical
  intro R
  let 𝒰 : SemiRepresentableFamily.Over.{max u v} U :=
    ofArrows (fun r : R.Arrow ↦ r.Y) (fun r ↦ r.f)
  have h𝒰 : 𝒰.toSieve ∈ J U := by
    apply J.superset_covering _ R.condition
    intro V f hf
    exact Sieve.ofArrows_mk _ _ (⟨V, f, hf⟩ : R.Arrow)
  obtain ⟨𝒱, hfin, φ, h𝒱, _⟩ := RefiningBasis.cover_refinement hU 𝒰 h𝒰
  letI := hfin
  have hmem (i : 𝒱.index) : (R : Sieve U) (𝒱.obj i).hom := by
    have h := (R : Sieve U).downward_closed (φ.f i).hf (φ.φ i).left
    change (R : Sieve U) ((φ.φ i).left ≫ (𝒰.obj (φ.f i)).hom) at h
    rwa [(φ.φ i).w] at h
  let α : 𝒱.index → R.Arrow := fun i ↦
    ⟨(𝒱.obj i).left, (𝒱.obj i).hom, hmem i⟩
  refine ⟨Set.range α, Set.finite_range α, J.superset_covering ?_ h𝒱⟩
  apply (Sieve.generate_le_iff _ _).2
  rintro _ _ ⟨i⟩
  exact Sieve.ofArrows_mk _ _ (⟨α i, Set.mem_range_self i⟩ : Set.range α)

set_option backward.isDefEq.respectTransparency false in
/-- Finite representable coproducts over a refining basis are quasi-compact,
including the empty coproduct. -/
theorem Basis.quasiCompact_finiteRepresentableCoproduct
    {B : Set C} [RefiningBasis J B] {K : Sheaf J (Type (max u v))}
    (hK : K ∈ finiteRepresentableCoproducts J B) : K.IsQuasiCompactObject := by
  obtain ⟨𝒰, hfin, hB, ⟨e⟩⟩ := hK
  letI := hfin
  exact ObjectProperty.prop_of_iso
    (Sheaf.IsQuasiCompactObject : ObjectProperty (Sheaf J (Type (max u v)))) e.symm
    (Sheaf.IsQuasiCompactObject.finiteCoproduct _ (fun i ↦
      (QuasiCompactObject.sheafifiedRepresentable_iff J _).1
        (Basis.quasiCompact_basisObject J (hB i))))

set_option backward.isDefEq.respectTransparency false in
/-- A local surjection onto a basis representable has a finite basis refinement.
The refining map is made from actual local preimages of the identity section. -/
theorem Basis.refine_surjection_representable
    {B : Set C} [RefiningBasis J B] {U : C} (hU : U ∈ B)
    {F : Sheaf J (Type (max u v))} (π : F ⟶ J.sheafifiedRepresentable U)
    (hπ : IsLocallySurjective π) :
    ∃ 𝒱 : FormalCoproduct.{max u v} C, ∃ _ : Finite 𝒱.index,
      (∀ i, 𝒱.obj i ∈ B) ∧ ∃ κ : J.sheafifiedRepresentableCoproduct 𝒱 ⟶ F,
        IsLocallySurjective (κ ≫ π) := by
  classical
  letI := hπ
  let t := J.sheafifiedRepresentableHomEquiv (J.sheafifiedRepresentable U) U (𝟙 _)
  let R : J.Cover U := ⟨Presheaf.imageSieve π.hom t,
    Presheaf.imageSieve_mem J π.hom t⟩
  let 𝒰 : SemiRepresentableFamily.Over.{max u v} U :=
    ofArrows (fun r : R.Arrow ↦ r.Y) (fun r ↦ r.f)
  have h𝒰 : 𝒰.toSieve ∈ J U := by
    apply J.superset_covering _ R.condition
    intro V f hf
    exact Sieve.ofArrows_mk _ _ (⟨V, f, hf⟩ : R.Arrow)
  obtain ⟨𝒱, hfin, φ, h𝒱, hB⟩ := RefiningBasis.cover_refinement hU 𝒰 h𝒰
  letI := hfin
  have hlift (i : 𝒱.index) : ∃ x : F.obj.obj (Opposite.op (𝒱.obj i).left),
      π.hom.app _ x = (J.sheafifiedRepresentable U).obj.map (𝒱.obj i).hom.op t := by
    have h := (Presheaf.imageSieve π.hom t).downward_closed
      (φ.f i).hf (φ.φ i).left
    change (Presheaf.imageSieve π.hom t)
      ((φ.φ i).left ≫ (𝒰.obj (φ.f i)).hom) at h
    rwa [(φ.φ i).w] at h
  choose x hx using hlift
  let b : ∀ i, J.sheafifiedRepresentable (𝒱.obj i).left ⟶ F :=
    fun i ↦ (J.sheafifiedRepresentableHomEquiv F _).symm (x i)
  have hb (i : 𝒱.index) : b i ≫ π = J.sheafifiedRepresentableMap (𝒱.obj i).hom := by
    apply (J.sheafifiedRepresentableHomEquiv _ _).injective
    have hcomp : J.sheafifiedRepresentableHomEquiv _ _ (b i ≫ π) =
        π.hom.app _ (J.sheafifiedRepresentableHomEquiv _ _ (b i)) := by
      change uliftYonedaEquiv
        ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _ (b i ≫ π)) = _
      rw [(sheafificationAdjunction J (Type (max u v))).homEquiv_naturality_right]
      exact uliftYonedaEquiv_comp _ _
    rw [hcomp, Equiv.apply_symm_apply, hx]
    change _ = uliftYonedaEquiv
      ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _
        ((presheafToSheaf J (Type (max u v))).map
          (uliftYoneda.map (𝒱.obj i).hom)))
    have hres := (sheafificationAdjunction J (Type (max u v))).homEquiv_naturality_left
      (uliftYoneda.map (𝒱.obj i).hom) (𝟙 (J.sheafifiedRepresentable U))
    rw [Category.comp_id] at hres
    rw [hres]
    exact uliftYonedaEquiv_naturality _ _
  let 𝒲 : FormalCoproduct.{max u v} C := ⟨𝒱.index, fun i ↦ (𝒱.obj i).left⟩
  refine ⟨𝒲, hfin, hB, Sigma.desc b, ?_⟩
  have hfac : Sigma.desc b ≫ π =
      Sigma.desc (fun i ↦ J.sheafifiedRepresentableMap (𝒱.obj i).hom) := by
    apply Sigma.hom_ext
    intro i
    simpa only [Sigma.ι_desc_assoc, Sigma.ι_desc] using hb i
  rw [hfac]
  exact (J.isLocallySurjective_sigmaDesc_sheafifiedRepresentableMap_iff _ _).2
    ((J.ofArrows_mem_iff_isLocallySurjective_sigmaDesc_uliftYoneda_map _).1 h𝒱)

set_option backward.isDefEq.respectTransparency false in
/-- Finite refinements on the summands combine into a finite refinement of a
surjection onto any finite representable coproduct. -/
theorem Basis.refine_surjection_finiteRepresentableCoproduct
    {B : Set C} [RefiningBasis J B]
    {F K : Sheaf J (Type (max u v))} (π : F ⟶ K)
    (hK : K ∈ finiteRepresentableCoproducts J B) (hπ : IsLocallySurjective π) :
    ∃ K' : Sheaf J (Type (max u v)), K' ∈ finiteRepresentableCoproducts J B ∧
      ∃ κ : K' ⟶ F, IsLocallySurjective (κ ≫ π) := by
  classical
  obtain ⟨𝒰, hfin, hB, ⟨e⟩⟩ := hK
  letI := hfin
  letI := hπ
  let X := fun i : 𝒰.index ↦ J.sheafifiedRepresentable (𝒰.obj i)
  let q := π ≫ e.hom
  have hq : IsLocallySurjective q := inferInstance
  have href (i : 𝒰.index) := Basis.refine_surjection_representable J (hB i)
    (pullback.snd q (Sigma.ι X i))
    (Sheaf.LocalSurjectivity.pullback_snd q (Sigma.ι X i) hq)
  choose 𝒱 hfinV hBV κ hκ using href
  letI : ∀ i, Finite (𝒱 i).I := hfinV
  let Y := fun i j ↦ J.sheafifiedRepresentable ((𝒱 i).obj j)
  let 𝒲 : FormalCoproduct.{max u v} C :=
    ⟨(i : 𝒰.index) × (𝒱 i).index, fun p ↦ (𝒱 p.1).obj p.2⟩
  let k : J.sheafifiedRepresentableCoproduct 𝒲 ⟶ F :=
    Sigma.desc fun p ↦ Sigma.ι (Y p.1) p.2 ≫ κ p.1 ≫ pullback.fst q (Sigma.ι X p.1)
  have hkq : Epi (k ≫ q) := ⟨fun {Z} f g hfg ↦ by
    apply Sigma.hom_ext
    intro i
    letI : IsLocallySurjective (κ i ≫ pullback.snd q (Sigma.ι X i)) := hκ i
    apply (cancel_epi (κ i ≫ pullback.snd q (Sigma.ι X i))).1
    apply Sigma.hom_ext
    intro j
    have h := congrArg
      (fun m ↦ Sigma.ι (fun p : 𝒲.index ↦ J.sheafifiedRepresentable (𝒲.obj p)) ⟨i, j⟩ ≫ m)
      hfg
    have hfac : Sigma.ι (Y i) j ≫ (κ i ≫ pullback.snd q (Sigma.ι X i)) ≫
        Sigma.ι X i =
        Sigma.ι (fun p : 𝒲.index ↦ J.sheafifiedRepresentable (𝒲.obj p)) ⟨i, j⟩ ≫ k ≫ q := by
      simp only [k, Sigma.ι_desc_assoc, Category.assoc]
      rw [pullback.condition]
    simpa only [Category.assoc] using
      (congrArg (· ≫ f) hfac).trans (h.trans (congrArg (· ≫ g) hfac).symm)⟩
  refine ⟨J.sheafifiedRepresentableCoproduct 𝒲,
    ⟨𝒲, inferInstance, fun p ↦ hBV p.1 p.2, ⟨Iso.refl _⟩⟩, k, ?_⟩
  apply (Sheaf.isLocallySurjective_iff_epi _).2
  apply (epi_comp_iff_of_isIso (k ≫ π) e.hom).1
  simpa only [Category.assoc] using hkq

private theorem representableHomEquiv_comp
    {F G : Sheaf J (Type (max u v))} {U : C}
    (a : J.sheafifiedRepresentable U ⟶ F) (b : F ⟶ G) :
    J.sheafifiedRepresentableHomEquiv G U (a ≫ b) =
      b.hom.app (Opposite.op U) (J.sheafifiedRepresentableHomEquiv F U a) := by
  change uliftYonedaEquiv
    ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _ (a ≫ b)) = _
  rw [(sheafificationAdjunction J (Type (max u v))).homEquiv_naturality_right]
  exact uliftYonedaEquiv_comp _ _

private theorem representableHomEquiv_restrict
    {U V : C} (f : V ⟶ U) (F : Sheaf J (Type (max u v)))
    (a : J.sheafifiedRepresentable U ⟶ F) :
    J.sheafifiedRepresentableHomEquiv F V (J.sheafifiedRepresentableMap f ≫ a) =
      F.obj.map f.op (J.sheafifiedRepresentableHomEquiv F U a) := by
  change uliftYonedaEquiv
    ((sheafificationAdjunction J (Type (max u v))).homEquiv _ _
      ((presheafToSheaf J (Type (max u v))).map (uliftYoneda.map f) ≫ a)) = _
  rw [(sheafificationAdjunction J (Type (max u v))).homEquiv_naturality_left]
  exact (uliftYonedaEquiv_naturality
    ((sheafificationAdjunction J (Type (max u v))).homEquiv _ F a) f.op).symm

private theorem product_section_ext
    (X Y : Sheaf J (Type (max u v))) {U : C}
    {s t : (X ⨯ Y).obj.obj (Opposite.op U)}
    (h₁ : (prod.fst : X ⨯ Y ⟶ X).hom.app _ s = (prod.fst : X ⨯ Y ⟶ X).hom.app _ t)
    (h₂ : (prod.snd : X ⨯ Y ⟶ Y).hom.app _ s = (prod.snd : X ⨯ Y ⟶ Y).hom.app _ t) :
    s = t := by
  suffices (J.sheafifiedRepresentableHomEquiv (X ⨯ Y) U).symm s =
      (J.sheafifiedRepresentableHomEquiv (X ⨯ Y) U).symm t from
    (J.sheafifiedRepresentableHomEquiv (X ⨯ Y) U).symm.injective this
  apply prod.hom_ext
  · apply (J.sheafifiedRepresentableHomEquiv X U).injective
    simpa only [representableHomEquiv_comp, Equiv.apply_symm_apply] using h₁
  · apply (J.sheafifiedRepresentableHomEquiv Y U).injective
    simpa only [representableHomEquiv_comp, Equiv.apply_symm_apply] using h₂

set_option backward.isDefEq.respectTransparency false in
/-- Products of coproducts are locally covered by the products of their summands. -/
theorem Basis.sigma_product_surjection
    {α β : Type (max u v)} (X : α → Sheaf J (Type (max u v)))
    (Y : β → Sheaf J (Type (max u v))) :
    IsLocallySurjective (Sigma.desc fun p : α × β ↦
      prod.map (Sigma.ι X p.1) (Sigma.ι Y p.2)) := by
  let A := ∐ X
  let B := ∐ Y
  let Z := fun p : α × β ↦ X p.1 ⨯ Y p.2
  let m := fun p : α × β ↦ prod.map (Sigma.ι X p.1) (Sigma.ι Y p.2)
  let qX := Sigma.desc fun i ↦ (Sigma.ι X i).hom
  let qY := Sigma.desc fun i ↦ (Sigma.ι Y i).hom
  have hX : Presheaf.IsLocallySurjective J qX := by
    apply (Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf X (Sigma.ι X)).1
    have he : Sigma.desc (Sigma.ι X) = 𝟙 A := by
      dsimp only [A]
      apply Sigma.hom_ext
      intro i
      simp only [Sigma.ι_desc, Category.comp_id]
    rw [he]
    infer_instance
  have hY : Presheaf.IsLocallySurjective J qY := by
    apply (Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf Y (Sigma.ι Y)).1
    have he : Sigma.desc (Sigma.ι Y) = 𝟙 B := by
      dsimp only [B]
      apply Sigma.hom_ext
      intro i
      simp only [Sigma.ι_desc, Category.comp_id]
    rw [he]
    infer_instance
  letI := hX
  letI := hY
  rw [Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf]
  constructor
  intro U s
  let sx := (prod.fst : A ⨯ B ⟶ A).hom.app _ s
  let sy := (prod.snd : A ⨯ B ⟶ B).hom.app _ s
  refine J.superset_covering ?_ (J.intersection_covering
    (Presheaf.imageSieve_mem J qX sx) (Presheaf.imageSieve_mem J qY sy))
  intro V φ hφ
  obtain ⟨tx, htx⟩ := hφ.1
  obtain ⟨ty, hty⟩ := hφ.2
  let E := (evaluation Cᵒᵖ (Type (max u v))).obj (Opposite.op V)
  obtain ⟨i, x, hx⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (isColimitOfHasCoproductOfPreservesColimit E (fun i ↦ (X i).obj)) tx
  obtain ⟨j, y, hy⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (isColimitOfHasCoproductOfPreservesColimit E (fun i ↦ (Y i).obj)) ty
  have hx' : (Sigma.ι X i).hom.app _ x = A.obj.map φ.op sx := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Sigma.ι_desc (fun i ↦ (Sigma.ι X i).hom) i) _) x
    rw [NatTrans.comp_app, types_comp_apply] at h
    exact h.symm.trans (congrArg (qX.app _) hx |>.trans htx)
  have hy' : (Sigma.ι Y j).hom.app _ y = B.obj.map φ.op sy := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Sigma.ι_desc (fun i ↦ (Sigma.ι Y i).hom) j) _) y
    rw [NatTrans.comp_app, types_comp_apply] at h
    exact h.symm.trans (congrArg (qY.app _) hy |>.trans hty)
  let a := (J.sheafifiedRepresentableHomEquiv (X i) V).symm x
  let b := (J.sheafifiedRepresentableHomEquiv (Y j) V).symm y
  let z := J.sheafifiedRepresentableHomEquiv (X i ⨯ Y j) V (prod.lift a b)
  have hz₁ : (prod.fst : X i ⨯ Y j ⟶ X i).hom.app _ z = x := by
    rw [← representableHomEquiv_comp, prod.lift_fst, Equiv.apply_symm_apply]
  have hz₂ : (prod.snd : X i ⨯ Y j ⟶ Y j).hom.app _ z = y := by
    rw [← representableHomEquiv_comp, prod.lift_snd, Equiv.apply_symm_apply]
  have hz : (m (i, j)).hom.app _ z = (A ⨯ B).obj.map φ.op s := by
    apply product_section_ext J A B
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun f : X i ⨯ Y j ⟶ A ↦ f.hom)
          (prod.map_fst (Sigma.ι X i) (Sigma.ι Y j))) _) z
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        types_comp_apply] at h
      exact h.trans ((congrArg ((Sigma.ι X i).hom.app _) hz₁).trans
        (hx'.trans ((prod.fst : A ⨯ B ⟶ A).hom.naturality_apply φ.op s).symm))
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun f : X i ⨯ Y j ⟶ B ↦ f.hom)
          (prod.map_snd (Sigma.ι X i) (Sigma.ι Y j))) _) z
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        types_comp_apply] at h
      exact h.trans ((congrArg ((Sigma.ι Y j).hom.app _) hz₂).trans
        (hy'.trans ((prod.snd : A ⨯ B ⟶ B).hom.naturality_apply φ.op s).symm))
  refine ⟨(Sigma.ι (fun p ↦ (Z p).obj) (i, j)).app _ z, ?_⟩
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Sigma.ι_desc (fun p ↦ (m p).hom) (i, j)) _) z
  rw [NatTrans.comp_app, types_comp_apply] at h
  exact h.trans hz

set_option backward.isDefEq.respectTransparency false in
/-- The finite product covers of basis representables give finite covers of
products of arbitrary finite representable coproducts. -/
theorem Basis.surjective_product_finiteRepresentableCoproduct
    {B : Set C} [RefiningBasis J B]
    {K K' : Sheaf J (Type (max u v))}
    (hK : K ∈ finiteRepresentableCoproducts J B)
    (hK' : K' ∈ finiteRepresentableCoproducts J B) :
    ∃ K'' : Sheaf J (Type (max u v)), K'' ∈ finiteRepresentableCoproducts J B ∧
      ∃ π : K'' ⟶ K ⨯ K', IsLocallySurjective π := by
  classical
  obtain ⟨𝒰, hfin, hB, ⟨e⟩⟩ := hK
  obtain ⟨𝒰', hfin', hB', ⟨e'⟩⟩ := hK'
  letI := hfin
  letI := hfin'
  let X := fun i : 𝒰.index ↦ J.sheafifiedRepresentable (𝒰.obj i)
  let Y := fun j : 𝒰'.index ↦ J.sheafifiedRepresentable (𝒰'.obj j)
  have href (p : 𝒰.index × 𝒰'.index) :=
    RefiningBasis.product_surjection (J := J) (hB p.1) (hB' p.2)
  choose 𝒱 hfinV f g hBV hc using href
  letI : ∀ p, Finite (𝒱 p).I := hfinV
  let Z := fun p i ↦ J.sheafifiedRepresentable ((𝒱 p).obj i)
  let c := fun p ↦ prod.lift
    (Sigma.desc fun i ↦ J.sheafifiedRepresentableMap (f p i))
    (Sigma.desc fun i ↦ J.sheafifiedRepresentableMap (g p i))
  let m := fun p : 𝒰.index × 𝒰'.index ↦ prod.map (Sigma.ι X p.1) (Sigma.ι Y p.2)
  let 𝒲 : FormalCoproduct.{max u v} C :=
    ⟨(p : 𝒰.index × 𝒰'.index) × (𝒱 p).index, fun q ↦ (𝒱 q.1).obj q.2⟩
  let k : J.sheafifiedRepresentableCoproduct 𝒲 ⟶ (∐ X) ⨯ (∐ Y) :=
    Sigma.desc fun q ↦ Sigma.ι (Z q.1) q.2 ≫ c q.1 ≫ m q.1
  have hk : Epi k := ⟨fun {T} a b hab ↦ by
    letI : IsLocallySurjective (Sigma.desc m) := Basis.sigma_product_surjection J X Y
    apply (cancel_epi (Sigma.desc m)).1
    apply Sigma.hom_ext
    intro p
    simp only [Sigma.ι_desc_assoc]
    letI : IsLocallySurjective (c p) := hc p
    apply (cancel_epi (c p)).1
    apply Sigma.hom_ext
    intro i
    have h := congrArg
      (fun t ↦ Sigma.ι (fun q : 𝒲.index ↦ J.sheafifiedRepresentable (𝒲.obj q)) ⟨p, i⟩ ≫ t) hab
    simpa only [k, Sigma.ι_desc_assoc, Category.assoc] using h⟩
  refine ⟨J.sheafifiedRepresentableCoproduct 𝒲,
    ⟨𝒲, inferInstance, fun q ↦ hBV q.1 q.2, ⟨Iso.refl _⟩⟩,
    k ≫ prod.map e.inv e'.inv, ?_⟩
  exact (Sheaf.isLocallySurjective_iff_epi _).2 inferInstance

/-- Two local lifts can be realized simultaneously on a finite covering family
of basis objects. This applies in particular to the coproduct sheafification unit. -/
theorem Basis.refine_two_sections
    {B : Set C} [RefiningBasis J B] {U : C} (hU : U ∈ B)
    {P : Cᵒᵖ ⥤ Type (max u v)} {F : Sheaf J (Type (max u v))}
    (q : P ⟶ F.obj) (hq : Presheaf.IsLocallySurjective J q)
    (s t : F.obj.obj (Opposite.op U)) :
    ∃ 𝒱 : SemiRepresentableFamily.Over.{max u v} U, ∃ _ : Finite 𝒱.index,
      𝒱.toSieve ∈ J U ∧ (∀ i, (𝒱.obj i).left ∈ B) ∧
        ∃ (x y : ∀ i, P.obj (Opposite.op (𝒱.obj i).left)),
          (∀ i, q.app _ (x i) = F.obj.map (𝒱.obj i).hom.op s) ∧
          (∀ i, q.app _ (y i) = F.obj.map (𝒱.obj i).hom.op t) := by
  classical
  letI := hq
  let R : J.Cover U := ⟨Presheaf.imageSieve q s ⊓ Presheaf.imageSieve q t,
    J.intersection_covering (Presheaf.imageSieve_mem J q s)
      (Presheaf.imageSieve_mem J q t)⟩
  let 𝒰 : SemiRepresentableFamily.Over.{max u v} U :=
    ofArrows (fun r : R.Arrow ↦ r.Y) (fun r ↦ r.f)
  have h𝒰 : 𝒰.toSieve ∈ J U := by
    apply J.superset_covering _ R.condition
    intro V f hf
    exact Sieve.ofArrows_mk _ _ (⟨V, f, hf⟩ : R.Arrow)
  obtain ⟨𝒱, hfin, φ, h𝒱, hB⟩ := RefiningBasis.cover_refinement hU 𝒰 h𝒰
  have hlift (i : 𝒱.index) :
      (∃ x : P.obj (Opposite.op (𝒱.obj i).left),
        q.app _ x = F.obj.map (𝒱.obj i).hom.op s) ∧
      (∃ y : P.obj (Opposite.op (𝒱.obj i).left),
        q.app _ y = F.obj.map (𝒱.obj i).hom.op t) := by
    have h := (R : Sieve U).downward_closed (φ.f i).hf (φ.φ i).left
    change (R : Sieve U) ((φ.φ i).left ≫ (𝒰.obj (φ.f i)).hom) at h
    rwa [(φ.φ i).w] at h
  choose x hx using (fun i ↦ (hlift i).1)
  choose y hy using (fun i ↦ (hlift i).2)
  exact ⟨𝒱, hfin, h𝒱, hB, x, y, hx, hy⟩

set_option backward.isDefEq.respectTransparency false in
/-- Maps from a basis representable into a representable coproduct are, on a
finite basis covering, induced by actual site morphisms into specified summands. -/
theorem Basis.factor_two_maps
    {B : Set C} [RefiningBasis J B] {U : C} (hU : U ∈ B)
    (𝒰 : FormalCoproduct.{max u v} C)
    (a b : J.sheafifiedRepresentable U ⟶ J.sheafifiedRepresentableCoproduct 𝒰) :
    ∃ 𝒱 : SemiRepresentableFamily.Over.{max u v} U, ∃ _ : Finite 𝒱.index,
      𝒱.toSieve ∈ J U ∧ (∀ i, (𝒱.obj i).left ∈ B) ∧
        ∃ j k : 𝒱.index → 𝒰.index,
          ∃ (f : ∀ i, (𝒱.obj i).left ⟶ 𝒰.obj (j i))
            (g : ∀ i, (𝒱.obj i).left ⟶ 𝒰.obj (k i)),
          (∀ i, J.sheafifiedRepresentableMap (𝒱.obj i).hom ≫ a =
            J.sheafifiedRepresentableMap (f i) ≫
              Sigma.ι (fun j ↦ J.sheafifiedRepresentable (𝒰.obj j)) (j i)) ∧
          (∀ i, J.sheafifiedRepresentableMap (𝒱.obj i).hom ≫ b =
            J.sheafifiedRepresentableMap (g i) ≫
              Sigma.ι (fun j ↦ J.sheafifiedRepresentable (𝒰.obj j)) (k i)) := by
  classical
  let F := J.sheafifiedRepresentableCoproduct 𝒰
  let X := fun j : 𝒰.index ↦ uliftYoneda.{max u v}.obj (𝒰.obj j)
  let q := J.sheafifiedRepresentableCoproductUnit 𝒰
  obtain ⟨𝒱, hfin, h𝒱, hB, x, y, hx, hy⟩ := Basis.refine_two_sections J hU q
    (J.sheafifiedRepresentableCoproductUnit_locallyBijective 𝒰).2
    (J.sheafifiedRepresentableHomEquiv F U a)
    (J.sheafifiedRepresentableHomEquiv F U b)
  have hrep (z : ∀ i : 𝒱.index, (∐ X).obj (Opposite.op (𝒱.obj i).left)) (i : 𝒱.index) :
      ∃ j : 𝒰.index, ∃ f : (𝒱.obj i).left ⟶ 𝒰.obj j,
        (Sigma.ι X j).app (Opposite.op (𝒱.obj i).left) (ULift.up f) = z i := by
    let E := (evaluation Cᵒᵖ (Type (max u v))).obj (Opposite.op (𝒱.obj i).left)
    obtain ⟨j, t, ht⟩ := Cofan.inj_jointly_surjective_of_isColimit
      (isColimitOfHasCoproductOfPreservesColimit E X) (z i)
    exact ⟨j, t.down, ht⟩
  choose j f hf using hrep x
  choose k g hg using hrep y
  refine ⟨𝒱, hfin, h𝒱, hB, j, k, f, g, ?_, ?_⟩
  · intro i
    apply (J.sheafifiedRepresentableHomEquiv F _).injective
    rw [representableHomEquiv_restrict, ← hx i, ← hf i]
    exact J.sheafifiedRepresentableCoproductUnit_inclusion 𝒰 (j i) (f i)
  · intro i
    apply (J.sheafifiedRepresentableHomEquiv F _).injective
    rw [representableHomEquiv_restrict, ← hy i, ← hg i]
    exact J.sheafifiedRepresentableCoproductUnit_inclusion 𝒰 (k i) (g i)

set_option backward.isDefEq.respectTransparency false in
/-- A finite locally covering family of objects with finite representable covers
has a finite representable cover. The covering map is the flattened coproduct map. -/
theorem Basis.cover_of_finite_family
    {B : Set C} {α : Type (max u v)} [Finite α]
    (X : α → Sheaf J (Type (max u v))) {F : Sheaf J (Type (max u v))}
    (π : ∀ i, X i ⟶ F) (hπ : IsLocallySurjective (Sigma.desc π))
    (hX : ∀ i, ∃ K : Sheaf J (Type (max u v)),
      K ∈ finiteRepresentableCoproducts J B ∧ ∃ q : K ⟶ X i, IsLocallySurjective q) :
    ∃ K : Sheaf J (Type (max u v)), K ∈ finiteRepresentableCoproducts J B ∧
      ∃ q : K ⟶ F, IsLocallySurjective q := by
  classical
  choose K hK q hq using hX
  choose 𝒱 hfin hBV he using hK
  let e : ∀ i, K i ≅ J.sheafifiedRepresentableCoproduct (𝒱 i) :=
    fun i ↦ Classical.choice (he i)
  letI : ∀ i, Finite (𝒱 i).I := hfin
  let Z := fun i j ↦ J.sheafifiedRepresentable ((𝒱 i).obj j)
  let 𝒲 : FormalCoproduct.{max u v} C :=
    ⟨(i : α) × (𝒱 i).index, fun p ↦ (𝒱 p.1).obj p.2⟩
  let k : J.sheafifiedRepresentableCoproduct 𝒲 ⟶ F :=
    Sigma.desc fun p ↦ Sigma.ι (Z p.1) p.2 ≫ (e p.1).inv ≫ q p.1 ≫ π p.1
  have hk : Epi k := ⟨fun {T} a b hab ↦ by
    letI := hπ
    apply (cancel_epi (Sigma.desc π)).1
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_desc_assoc]
    letI : IsLocallySurjective (q i) := hq i
    apply (cancel_epi ((e i).inv ≫ q i)).1
    apply Sigma.hom_ext
    intro j
    have h := congrArg
      (fun t ↦ Sigma.ι (fun p : 𝒲.index ↦ J.sheafifiedRepresentable (𝒲.obj p)) ⟨i, j⟩ ≫ t) hab
    simpa only [k, Sigma.ι_desc_assoc, Category.assoc] using h⟩
  exact ⟨J.sheafifiedRepresentableCoproduct 𝒲,
    ⟨𝒲, inferInstance, fun p ↦ hBV p.1 p.2, ⟨Iso.refl _⟩⟩,
    k, (Sheaf.isLocallySurjective_iff_epi _).2 hk⟩

set_option backward.isDefEq.respectTransparency false in
/-- Finite representable covers of the equalizers over a locally covering family
descend to a finite representable cover of the original equalizer. -/
theorem Basis.cover_equalizer_of_finite_family
    {B : Set C} {α : Type (max u v)} [Finite α]
    (X : α → Sheaf J (Type (max u v))) {K K' : Sheaf J (Type (max u v))}
    (π : ∀ i, X i ⟶ K) (hπ : IsLocallySurjective (Sigma.desc π))
    (a b : K ⟶ K')
    (hX : ∀ i, ∃ L : Sheaf J (Type (max u v)),
      L ∈ finiteRepresentableCoproducts J B ∧
        ∃ q : L ⟶ equalizer (π i ≫ a) (π i ≫ b), IsLocallySurjective q) :
    ∃ L : Sheaf J (Type (max u v)), L ∈ finiteRepresentableCoproducts J B ∧
      ∃ q : L ⟶ equalizer a b, IsLocallySurjective q := by
  let δ := equalizer.ι a b
  let P := fun i ↦ Limits.pullback (π i) δ
  have he (i : α) : Nonempty (equalizer (π i ≫ a) (π i ≫ b) ≅ P i) := by
    let c : PullbackCone δ (π i) :=
      PullbackCone.mk (pullback.snd (π i) δ) (pullback.fst (π i) δ)
        (pullback.condition.symm)
    have hc : IsLimit c := (IsPullback.of_hasPullback (π i) δ).flip.isLimit
    exact ⟨(equalizerIsEqualizer (π i ≫ a) (π i ≫ b)).conePointUniqueUpToIso
      (isLimitPrecompFork (π i) (equalizerIsEqualizer a b) hc)⟩
  apply Basis.cover_of_finite_family J P
    (fun i ↦ pullback.snd (π i) δ)
    (Sheaf.LocalSurjectivity.sigmaDesc_pullbackSnd δ X π hπ)
  intro i
  obtain ⟨e⟩ := he i
  obtain ⟨L, hL, q, hq⟩ := hX i
  letI := hq
  exact ⟨L, hL, q ≫ e.hom, inferInstance⟩

omit [HasWeakSheafify J (Type (max u v))] in
private theorem equalizer_postcomp_iso
    {X Y Z : Sheaf J (Type (max u v))} (a b : X ⟶ Y) (m : Y ⟶ Z) [Mono m] :
    Nonempty (equalizer a b ≅ equalizer (a ≫ m) (b ≫ m)) := by
  let f : equalizer a b ⟶ equalizer (a ≫ m) (b ≫ m) :=
    equalizer.lift (equalizer.ι a b)
      (by simpa only [Category.assoc] using congrArg (· ≫ m) (equalizer.condition a b))
  let g : equalizer (a ≫ m) (b ≫ m) ⟶ equalizer a b :=
    equalizer.lift (equalizer.ι (a ≫ m) (b ≫ m))
      ((cancel_mono m).1
        (by simpa only [Category.assoc] using equalizer.condition (a ≫ m) (b ≫ m)))
  refine ⟨⟨f, g, ?_, ?_⟩⟩ <;> apply equalizer.hom_ext <;>
    simp only [f, g, Category.assoc, equalizer.lift_ι, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Equalizers of represented maps into specified summands have finite basis covers.
Distinct summands have initial equalizer, by disjointness of sheaf coproducts. -/
theorem Basis.cover_equalizer_branches
    {B : Set C} [Basis J B] {U : C} (hU : U ∈ B)
    (𝒰 : FormalCoproduct.{max u v} C) [Finite 𝒰.index]
    (hB : ∀ i, 𝒰.obj i ∈ B) (i j : 𝒰.index)
    (f : U ⟶ 𝒰.obj i) (g : U ⟶ 𝒰.obj j) :
    ∃ L : Sheaf J (Type (max u v)), L ∈ finiteRepresentableCoproducts J B ∧
      ∃ q : L ⟶ equalizer
        (J.sheafifiedRepresentableMap f ≫
          Sigma.ι (fun i ↦ J.sheafifiedRepresentable (𝒰.obj i)) i)
        (J.sheafifiedRepresentableMap g ≫
          Sigma.ι (fun i ↦ J.sheafifiedRepresentable (𝒰.obj i)) j),
        IsLocallySurjective q := by
  classical
  let X := fun i : 𝒰.index ↦ J.sheafifiedRepresentable (𝒰.obj i)
  by_cases hij : i = j
  · subst j
    obtain ⟨L, hL, q, hq⟩ := Basis.surjective_equalizer (J := J) (B := B) f g hU (hB i)
    obtain ⟨e⟩ := equalizer_postcomp_iso J
      (J.sheafifiedRepresentableMap f) (J.sheafifiedRepresentableMap g) (Sigma.ι X i)
    letI := hq
    exact ⟨L, hL, q ≫ e.hom, inferInstance⟩
  · let a := J.sheafifiedRepresentableMap f ≫ Sigma.ι X i
    let b := J.sheafifiedRepresentableMap g ≫ Sigma.ι X j
    have hp := FinitaryExtensive.isPullback_initial_to_sigma_ι X i j hij
    let t : equalizer a b ⟶ ⊥_ (Sheaf J (Type (max u v))) :=
      hp.lift (equalizer.ι a b ≫ J.sheafifiedRepresentableMap f)
        (equalizer.ι a b ≫ J.sheafifiedRepresentableMap g)
        (by simpa only [Category.assoc] using equalizer.condition a b)
    have hE : IsInitial (equalizer a b) := IsInitial.ofStrict t initialIsInitial
    let 𝒱 : FormalCoproduct.{max u v} C := ⟨PEmpty, PEmpty.elim⟩
    have hV : IsInitial (J.sheafifiedRepresentableCoproduct 𝒱) :=
      isColimitEquivIsInitialOfIsEmpty _ _ (coproductIsCoproduct _)
    let e := hV.uniqueUpToIso hE
    exact ⟨J.sheafifiedRepresentableCoproduct 𝒱,
      ⟨𝒱, inferInstance, fun i ↦ PEmpty.elim i, ⟨Iso.refl _⟩⟩, e.hom, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Finite simultaneous local factorizations reduce maps from a basis representable
to the equalizer-cover clause on site morphisms. -/
theorem Basis.cover_equalizer_representable
    {B : Set C} [Basis J B] {U : C} (hU : U ∈ B)
    (𝒰 : FormalCoproduct.{max u v} C) [Finite 𝒰.index]
    (hB : ∀ i, 𝒰.obj i ∈ B)
    (a b : J.sheafifiedRepresentable U ⟶ J.sheafifiedRepresentableCoproduct 𝒰) :
    ∃ L : Sheaf J (Type (max u v)), L ∈ finiteRepresentableCoproducts J B ∧
      ∃ q : L ⟶ equalizer a b, IsLocallySurjective q := by
  obtain ⟨𝒱, hfin, h𝒱, hBV, j, k, f, g, ha, hb⟩ := Basis.factor_two_maps J hU 𝒰 a b
  letI := hfin
  let X := fun i : 𝒱.index ↦ J.sheafifiedRepresentable (𝒱.obj i).left
  let π := fun i : 𝒱.index ↦ J.sheafifiedRepresentableMap (𝒱.obj i).hom
  have hπ : IsLocallySurjective (Sigma.desc π) :=
    (J.isLocallySurjective_sigmaDesc_sheafifiedRepresentableMap_iff _ _).2
      ((J.ofArrows_mem_iff_isLocallySurjective_sigmaDesc_uliftYoneda_map _).1 h𝒱)
  apply Basis.cover_equalizer_of_finite_family J X π hπ a b
  intro i
  change ∃ L, L ∈ finiteRepresentableCoproducts J B ∧
    ∃ q : L ⟶ equalizer (J.sheafifiedRepresentableMap (𝒱.obj i).hom ≫ a)
      (J.sheafifiedRepresentableMap (𝒱.obj i).hom ≫ b), IsLocallySurjective q
  obtain ⟨L, hL, q, hq⟩ :=
    Basis.cover_equalizer_branches J (hBV i) 𝒰 hB (j i) (k i) (f i) (g i)
  let e := HasLimit.isoOfNatIso (parallelPair.eqOfHomEq (ha i) (hb i))
  letI := hq
  exact ⟨L, hL, q ≫ e.inv, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Equalizers of arbitrary maps between finite representable coproducts have
finite representable covers, using the basis equalizer clause only for site maps. -/
theorem Basis.surjective_equalizer_finiteRepresentableCoproduct
    {B : Set C} [Basis J B]
    {K K' : Sheaf J (Type (max u v))} (a b : K ⟶ K')
    (hK : K ∈ finiteRepresentableCoproducts J B)
    (hK' : K' ∈ finiteRepresentableCoproducts J B) :
    ∃ L : Sheaf J (Type (max u v)), L ∈ finiteRepresentableCoproducts J B ∧
      ∃ q : L ⟶ equalizer a b, IsLocallySurjective q := by
  obtain ⟨𝒰, hfin, hB, ⟨e⟩⟩ := hK
  obtain ⟨𝒰', hfin', hB', ⟨e'⟩⟩ := hK'
  letI := hfin
  letI := hfin'
  let X := fun i : 𝒰.index ↦ J.sheafifiedRepresentable (𝒰.obj i)
  let π := fun i : 𝒰.index ↦ Sigma.ι X i ≫ e.inv
  have hπ : IsLocallySurjective (Sigma.desc π) := by
    have he : Sigma.desc π = e.inv := by
      apply Sigma.hom_ext
      intro i
      exact Sigma.ι_desc π i
    rw [he]
    infer_instance
  apply Basis.cover_equalizer_of_finite_family J X π hπ a b
  intro i
  obtain ⟨L, hL, q, hq⟩ := Basis.cover_equalizer_representable J (hB i) 𝒰' hB'
    (π i ≫ a ≫ e'.hom) (π i ≫ b ≫ e'.hom)
  obtain ⟨d⟩ := equalizer_postcomp_iso J (π i ≫ a) (π i ≫ b) e'.hom
  letI := hq
  exact ⟨L, hL, q ≫ d.inv, inferInstance⟩

/-- A cohomological basis produces the associated finite representable cohomology test set. -/
@[stacks 0GN4 "finite representable cohomology test set"]
instance Basis.toTestSet (B : Set C) [Basis J B] :
    TestSet J (finiteRepresentableCoproducts J B) where
  exists_surjective_to_terminal := by
    obtain ⟨𝒰, hfin, hB, hπ⟩ := RefiningBasis.terminal_surjection (J := J) (B := B)
    exact ⟨J.sheafifiedRepresentableCoproduct 𝒰,
      ⟨𝒰, hfin, hB, ⟨Iso.refl _⟩⟩, hπ⟩
  refine_surjection π hK hπ := Basis.refine_surjection_finiteRepresentableCoproduct J π hK hπ
  surjective_product hK hK' := Basis.surjective_product_finiteRepresentableCoproduct J hK hK'
  surjective_equalizer a b hK hK' :=
    Basis.surjective_equalizer_finiteRepresentableCoproduct J a b hK hK'
  quasiCompact hK := Basis.quasiCompact_finiteRepresentableCoproduct J hK

end CategoryTheory.GrothendieckTopology.Cohomology

end
