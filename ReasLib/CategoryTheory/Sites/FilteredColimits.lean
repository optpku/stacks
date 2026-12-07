module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Multiequalizer
import Mathlib.CategoryTheory.UnivLE
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.FiniteRefinement

/-!
# Filtered colimits of sheaves on a site

This module packages the finite-overlap hypotheses on a site object and the resulting comparison
between filtered colimits of sheaf sections and sections of the colimit sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SemiRepresentableFamily.Over

universe z w v u

noncomputable section

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C}

/-- A covering family has quasi-compact pairwise overlaps when every pullback of two of its
members is quasi-compact. -/
@[stacks 0738 "quasi-compact pairwise overlaps"]
def pairwiseOverlaps (J : GrothendieckTopology C)
    {U : C} (𝒰 : SemiRepresentableFamily.Over.{max u v} U)
    [𝒰.toPresieve.HasPairwisePullbacks] : Prop :=
  ∀ i j : 𝒰.index,
    J.QuasiCompactObject (Limits.pullback (𝒰.obj i).hom (𝒰.obj j).hom)

/-- Every covering family admits a finite refinement with quasi-compact pairwise overlaps. -/
@[stacks 0738 "finite cofinal refinement with quasi-compact overlaps"]
class HasCofinalRefinement (J : GrothendieckTopology C) (U : C) : Prop where
  /-- Every covering family admits a finite covering refinement whose pairwise pullbacks are
  available and quasi-compact. -/
  finite_refinement
    (𝒰 : SemiRepresentableFamily.Over.{max u v} U)
    (h_cover : 𝒰.toSieve ∈ J U) :
    ∃ (𝒱 : SemiRepresentableFamily.Over.{max u v} U) (_ : Finite 𝒱.index)
      (_ : 𝒱 ⟶ 𝒰) (_ : 𝒱.toPresieve.HasPairwisePullbacks),
      𝒱.toSieve ∈ J U ∧ pairwiseOverlaps J 𝒱

/-- A finite quasi-compact-overlap refinement implies the ordinary finite-refinement property. -/
instance (priority := 100) HasCofinalRefinement.toFiniteRefinement
    [HasCofinalRefinement J U] :
    HasFiniteRefinement J U where
  finite_refinement R hR := by
    let 𝒰 : SemiRepresentableFamily.Over.{max u v} U :=
      ⟨R.uncurry, fun i ↦ CategoryTheory.Over.mk i.1.2⟩
    have h𝒰 : 𝒰.toSieve ∈ J U := by
      change Sieve.generate (Presieve.ofArrows
        (fun i : R.uncurry ↦ (CategoryTheory.Over.mk i.1.2).left)
        (fun i ↦ (CategoryTheory.Over.mk i.1.2).hom)) ∈ J U
      rw [Presieve.ofArrows_uncurry_eq]
      exact hR
    obtain ⟨𝒱, hfin, hφ, hpair, h𝒱, _⟩ :=
      HasCofinalRefinement.finite_refinement (J := J) (U := U) 𝒰 h𝒰
    have hle : 𝒱.toSieve ≤ 𝒰.toSieve := by
      apply (Sieve.generate_le_iff _ _).2
      rintro X k ⟨i⟩
      rw [← CategoryTheory.Over.w (hφ.φ i)]
      exact 𝒰.toSieve.downward_closed
        (Sieve.le_generate _ _ _ (Presieve.ofArrows.mk (hφ.f i))) (hφ.φ i).left
    have h𝒰_eq : 𝒰.toSieve = Sieve.generate R := by
      change Sieve.generate (Presieve.ofArrows
        (fun i : R.uncurry ↦ (CategoryTheory.Over.mk i.1.2).left)
        (fun i ↦ (CategoryTheory.Over.mk i.1.2).hom)) = Sieve.generate R
      rw [Presieve.ofArrows_uncurry_eq]
    exact ⟨𝒱, hfin, h𝒱, h𝒰_eq ▸ hle⟩

/-- A finite quasi-compact-overlap refinement implies quasi-compactness of the object. -/
theorem HasCofinalRefinement.quasiCompactObject
    (hU : HasCofinalRefinement J U) :
    J.QuasiCompactObject U := by
  letI := hU
  exact HasFiniteRefinement.quasiCompact (inferInstance : HasFiniteRefinement J U)

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory

namespace Sites.FilteredColimitSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {I : Type w} [Category I]

/-- The canonical comparison from the colimit of sections of a sheaf diagram to the sections of
its colimit. This is `colimit.post` for the sheaf-sections functor, named here so that results
about filtered colimits of sheaves do not need to expose its implementation. -/
noncomputable abbrev comparison {A : Type z} [Category A]
    (F : I ⥤ Sheaf J A) (U : C)
    [HasColimit F]
    [HasColimit (F ⋙ (sheafSections J A).obj (op U))] :=
  colimit.post F ((sheafSections J A).obj (op U))

variable [HasWeakSheafify J (Type (max u v z))]
variable [Small.{max u v z} I]

/-- The canonical map from the presheaf colimit to the underlying sheaf colimit. -/
abbrev presheafComparison (F : I ⥤ Sheaf J (Type (max u v z))) :=
  colimit.desc (F ⋙ sheafToPresheaf J (Type (max u v z)))
    ((sheafToPresheaf J (Type (max u v z))).mapCocone (colimit.cocone F))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The sections comparison sends a stage representative to the specified colimit inclusion. -/
@[simp]
theorem comparison_ι (F : I ⥤ Sheaf J (Type (max u v z))) (U : C) (i : I)
    (x : (F.obj i).obj.obj (op U)) :
    comparison F U (colimit.ι (F ⋙ (sheafSections J
      (Type (max u v z))).obj (op U)) i x) = (colimit.ι F i).hom.app (op U) x := by
  exact ConcreteCategory.congr_hom
    (colimit.ι_post F ((sheafSections J (Type (max u v z))).obj (op U)) i) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The presheaf comparison agrees with each sheaf colimit inclusion. -/
@[simp]
theorem presheafComparison_ι (F : I ⥤ Sheaf J (Type (max u v z))) (U : C) (i : I)
    (x : (F.obj i).obj.obj (op U)) :
    (presheafComparison F).app (op U)
      ((colimit.ι (F ⋙ sheafToPresheaf J (Type (max u v z))) i).app (op U) x) =
        (colimit.ι F i).hom.app (op U) x := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.ι_desc
    ((sheafToPresheaf J (Type (max u v z))).mapCocone (colimit.cocone F)) i) (op U)) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Stage representatives are compatible with every transition of the diagram. -/
@[simp]
theorem stage_transition (F : I ⥤ Sheaf J (Type (max u v z))) (U : C)
    {i j : I} (f : i ⟶ j) (x : (F.obj i).obj.obj (op U)) :
    (colimit.ι F j).hom.app (op U) ((F.map f).hom.app (op U) x) =
      (colimit.ι F i).hom.app (op U) x := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun g : F.obj i ⟶ colimit F ↦ g.hom) (colimit.w F f)) (op U)) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The unit of sheafification is locally bijective in the value universe
containing the site. The concrete double-plus model supplies both local properties. -/
theorem sheafificationUnit_locallyBijective (P : Cᵒᵖ ⥤ Type (max u v z)) :
    Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J P) ∧
      Presheaf.IsLocallySurjective J (CategoryTheory.toSheafify J P) := by
  have hplus (Q : Cᵒᵖ ⥤ Type (max u v z)) :
      Presheaf.IsLocallyInjective J (J.toPlus Q) ∧
        Presheaf.IsLocallySurjective J (J.toPlus Q) := by
    constructor
    · constructor
      intro X x y h
      rw [GrothendieckTopology.Plus.toPlus_eq_mk,
        GrothendieckTopology.Plus.toPlus_eq_mk,
        GrothendieckTopology.Plus.eq_mk_iff_exists] at h
      obtain ⟨W, h₁, h₂, eq⟩ := h
      exact J.superset_covering
        (fun Y f hf ↦ congr_fun (congr_arg Subtype.val eq) ⟨Y, f, hf⟩) W.2
    · constructor
      intro X s
      obtain ⟨S, x, rfl⟩ := GrothendieckTopology.Plus.exists_rep s
      refine J.superset_covering ?_ S.2
      intro Y f hf
      exact ⟨x ⟨Y, f, hf⟩, GrothendieckTopology.Plus.toPlus_apply S x ⟨Y, f, hf⟩⟩
  letI := (hplus P).1
  letI := (hplus P).2
  letI := (hplus (J.plusObj P)).1
  letI := (hplus (J.plusObj P)).2
  have hdouble : J.toSheafify P = J.toPlus P ≫ J.toPlus (J.plusObj P) := by
    dsimp only [GrothendieckTopology.toSheafify]
    rw [GrothendieckTopology.plusMap_toPlus]
  rw [← CategoryTheory.toSheafify_plusPlusIsoSheafify_hom]
  rw [hdouble]
  constructor <;> infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified presheaf-to-sheaf colimit comparison is locally bijective. -/
theorem presheafComparison_locallyBijective (F : I ⥤ Sheaf J (Type (max u v z))) :
    Presheaf.IsLocallyInjective J (presheafComparison F) ∧
      Presheaf.IsLocallySurjective J (presheafComparison F) := by
  let P := F ⋙ sheafToPresheaf J (Type (max u v z))
  let d := Sheaf.sheafifyCocone (colimit.cocone P)
  let hd := Sheaf.isColimitSheafifyCocone (colimit.cocone P) (colimit.isColimit P)
  let e := hd.coconePointUniqueUpToIso (colimit.isColimit F)
  have hη : presheafComparison F =
      CategoryTheory.toSheafify J (colimit P) ≫ e.hom.hom := by
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_desc]
    have hi : (d.ι.app i).hom ≫ e.hom.hom = (colimit.ι F i).hom :=
      congrArg (fun f : F.obj i ⟶ colimit F ↦ f.hom)
        (hd.comp_coconePointUniqueUpToIso_hom (colimit.isColimit F) i)
    rw [Sheaf.sheafifyCocone_ι_app_val] at hi
    exact hi.symm.trans (Category.assoc _ _ _)
  rw [hη]
  letI := (sheafificationUnit_locallyBijective (J := J) (colimit P)).1
  letI := (sheafificationUnit_locallyBijective (J := J) (colimit P)).2
  letI : IsIso e.hom.hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf J (Type (max u v z))).map e.hom))
  exact ⟨Presheaf.isLocallyInjective_comp J _ _,
    Presheaf.isLocallySurjective_comp J _ _⟩

variable [IsFiltered I]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Each stage embeds in the sheaf colimit when all transitions are monic.
Local equality in the presheaf colimit can then be cancelled at the stage. -/
theorem stage_injective_of_mono (F : I ⥤ Sheaf J (Type (max u v z)))
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f)) (i : I) (U : C) :
    Function.Injective ((colimit.ι F i).hom.app (op U)) := by
  let P := F ⋙ sheafToPresheaf J (Type (max u v z))
  let η := presheafComparison F
  letI : Presheaf.IsLocallyInjective J η := (presheafComparison_locallyBijective F).1
  intro x y hxy
  let x' := (colimit.ι P i).app (op U) x
  let y' := (colimit.ι P i).app (op U) y
  have hη : η.app (op U) x' = η.app (op U) y' := by
    change ((colimit.ι P i ≫ η).app (op U)) x =
      ((colimit.ι P i ≫ η).app (op U)) y
    dsimp only [η, presheafComparison]
    rw [colimit.ι_desc]
    exact hxy
  have hs : Presieve.IsSheaf J (F.obj i).obj := by
    rw [← isSheaf_iff_isSheaf_of_type]
    exact (F.obj i).property
  apply (hs.isSeparated _ (Presheaf.equalizerSieve_mem J η x' y' hη)).ext
  intro V f hf
  have heq : (colimit.ι P i).app (op V) ((F.obj i).obj.map f.op x) =
      (colimit.ι P i).app (op V) ((F.obj i).obj.map f.op y) := by
    change (colimit P).map f.op ((colimit.ι P i).app (op U) x) =
      (colimit P).map f.op ((colimit.ι P i).app (op U) y) at hf
    change (colimit.ι P i).app (op V) ((P.obj i).map f.op x) =
      (colimit.ι P i).app (op V) ((P.obj i).map f.op y)
    simpa only [← NatTrans.naturality_apply] using hf
  obtain ⟨j, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves ((evaluation _ _).obj (op V)) (colimit.isColimit P)) _ _).mp heq
  letI := hF g
  exact CategoryTheory.injective_of_mono ((F.map g).hom.app (op V)) hg

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Monic transition maps make the filtered-colimit comparison from local sections injective at
every site object. -/
theorem injective_of_mono (F : I ⥤ Sheaf J (Type (max u v z))) (U : C)
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f)) :
    Function.Injective (comparison F U) := by
  intro x y hxy
  obtain ⟨i, a, b, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (colimit.isColimit (F ⋙ (sheafSections J (Type (max u v z))).obj (op U))) x y
  apply congrArg (colimit.ι (F ⋙ (sheafSections J (Type (max u v z))).obj (op U)) i)
  apply stage_injective_of_mono F hF i U
  change comparison F U (colimit.ι
    (F ⋙ (sheafSections J (Type (max u v z))).obj (op U)) i a) =
      comparison F U (colimit.ι
        (F ⋙ (sheafSections J (Type (max u v z))).obj (op U)) i b) at hxy
  exact (comparison_ι F U i a).symm.trans (hxy.trans (comparison_ι F U i b))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [HasWeakSheafify J (Type (max u v z))] [Small.{max u v z} I] in
/-- Finitely many eventual equalities of sections at one stage hold after a single transition.
The index category need only be filtered; parallel arrows are synchronized by a span. -/
theorem eventually_equal_finite
    (F : I ⥤ Sheaf J (Type (max u v z))) {α : Type*} [Finite α]
    (V : α → C) (i : I)
    (x y : ∀ a, (F.obj i).obj.obj (op (V a)))
    (h : ∀ a, ∃ (j : I) (f : i ⟶ j),
      (F.map f).hom.app (op (V a)) (x a) =
        (F.map f).hom.app (op (V a)) (y a)) :
    ∃ (j : I) (f : i ⟶ j), ∀ a,
      (F.map f).hom.app (op (V a)) (x a) =
        (F.map f).hom.app (op (V a)) (y a) := by
  classical
  choose j f hf using h
  obtain ⟨k, g, p, hp⟩ := IsFiltered.wideSpan f
  refine ⟨k, g, fun a ↦ ?_⟩
  rw [← hp a, F.map_comp]
  exact congrArg ((F.map (p a)).hom.app (op (V a))) (hf a)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equality in the sheaf colimit on a quasi-compact object is witnessed by an actual
transition from the given stage. Local equality after sheafification is reduced to finitely
many equalities, synchronized, and descended by the stage sheaf's separatedness. -/
theorem eventually_equal_of_quasiCompactObject
    (F : I ⥤ Sheaf J (Type (max u v z))) (U : C) (hU : J.QuasiCompactObject U)
    (i : I) (x y : (F.obj i).obj.obj (op U))
    (hxy : (colimit.ι F i).hom.app (op U) x =
      (colimit.ι F i).hom.app (op U) y) :
    ∃ (j : I) (f : i ⟶ j),
      (F.map f).hom.app (op U) x = (F.map f).hom.app (op U) y := by
  classical
  let P := F ⋙ sheafToPresheaf J (Type (max u v z))
  let η := presheafComparison F
  letI : Presheaf.IsLocallyInjective J η := (presheafComparison_locallyBijective F).1
  let x' := (colimit.ι P i).app (op U) x
  let y' := (colimit.ι P i).app (op U) y
  have hη : η.app (op U) x' = η.app (op U) y' := by
    exact (presheafComparison_ι F U i x).trans
      (hxy.trans (presheafComparison_ι F U i y).symm)
  let S : J.Cover U :=
    ⟨Presheaf.equalizerSieve (F := colimit P) (X := op U) x' y',
      Presheaf.equalizerSieve_mem J η x' y' hη⟩
  obtain ⟨T, hT, hcover⟩ := hU S
  letI := hT.to_subtype
  have hlocal (t : T) : ∃ (j : I) (f : i ⟶ j),
      (F.map f).hom.app (op t.val.Y) ((F.obj i).obj.map t.val.f.op x) =
        (F.map f).hom.app (op t.val.Y) ((F.obj i).obj.map t.val.f.op y) := by
    have heq := t.val.hf
    change (colimit P).map t.val.f.op x' = (colimit P).map t.val.f.op y' at heq
    have heq' : (colimit.ι P i).app (op t.val.Y) ((F.obj i).obj.map t.val.f.op x) =
        (colimit.ι P i).app (op t.val.Y) ((F.obj i).obj.map t.val.f.op y) := by
      change (colimit.ι P i).app (op t.val.Y) ((P.obj i).map t.val.f.op x) =
        (colimit.ι P i).app (op t.val.Y) ((P.obj i).map t.val.f.op y)
      simpa only [x', y', ← NatTrans.naturality_apply] using heq
    exact (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves ((evaluation _ _).obj (op t.val.Y))
        (colimit.isColimit P)) _ _).mp heq'
  obtain ⟨j, f, hf⟩ := eventually_equal_finite F (fun t : T ↦ t.val.Y) i
    (fun t ↦ (F.obj i).obj.map t.val.f.op x)
    (fun t ↦ (F.obj i).obj.map t.val.f.op y) hlocal
  refine ⟨j, f, ?_⟩
  have hs : Presieve.IsSheaf J (F.obj j).obj :=
    (isSheaf_iff_isSheaf_of_type J _).mp (F.obj j).property
  apply (hs.isSheafFor _ hcover).isSeparatedFor.ext
  intro V g hg
  obtain ⟨t⟩ := hg
  simpa only [← NatTrans.naturality_apply] using hf t

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Quasi-compactness makes the filtered-colimit comparison from local sections injective. -/
theorem injective_of_quasiCompactObject
    (F : I ⥤ Sheaf J (Type (max u v z))) (U : C) (hU : J.QuasiCompactObject U) :
    Function.Injective (comparison F U) := by
  intro x y hxy
  obtain ⟨i, a, b, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (colimit.isColimit (F ⋙ (sheafSections J (Type (max u v z))).obj (op U))) x y
  change comparison F U (colimit.ι
    (F ⋙ (sheafSections J (Type (max u v z))).obj (op U)) i a) =
      comparison F U (colimit.ι
        (F ⋙ (sheafSections J (Type (max u v z))).obj (op U)) i b) at hxy
  have hab := (comparison_ι F U i a).symm.trans (hxy.trans (comparison_ι F U i b))
  obtain ⟨j, f, hf⟩ := eventually_equal_of_quasiCompactObject F U hU i a b hab
  exact (Types.FilteredColimit.isColimit_eq_iff'
    (colimit.isColimit (F ⋙ (sheafSections J (Type (max u v z))).obj (op U))) a b).mpr
      ⟨j, f, hf⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a quasi-compact object, sections of a monic filtered sheaf colimit
come from a single stage. A finite covering first synchronizes the stages;
injectivity of that stage on every test object makes the lifts compatible. -/
theorem surjective_of_quasiCompactObject_of_mono
    (F : I ⥤ Sheaf J (Type (max u v z))) (U : C) (hU : J.QuasiCompactObject U)
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f)) :
    Function.Surjective (comparison F U) := by
  classical
  intro s
  let P := F ⋙ sheafToPresheaf J (Type (max u v z))
  let η := presheafComparison F
  let G := colimit F
  letI : Presheaf.IsLocallySurjective J η := (presheafComparison_locallyBijective F).2
  let S : J.Cover U := ⟨Presheaf.imageSieve η s, Presheaf.imageSieve_mem J η s⟩
  obtain ⟨T, hT, hcover⟩ := hU S
  letI := hT.to_subtype
  letI : Fintype T := Fintype.ofFinite T
  have hlift (t : T) : ∃ i : I, ∃ x : (F.obj i).obj.obj (op t.val.Y),
      (colimit.ι F i).hom.app (op t.val.Y) x = G.obj.map t.val.f.op s := by
    obtain ⟨x, hx⟩ := t.val.hf
    obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj (op t.val.Y)) (colimit.isColimit P)) x
    refine ⟨i, y, ?_⟩
    rw [← presheafComparison_ι F t.val.Y i y]
    exact (congrArg (η.app (op t.val.Y)) hy).trans hx
  choose i x hx using hlift
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let f : ∀ t : T, i t ⟶ k :=
    fun t ↦ (hk (Finset.mem_image_of_mem i (Finset.mem_univ t))).some
  let y : ∀ t : T, (F.obj k).obj.obj (op t.val.Y) :=
    fun t ↦ (F.map (f t)).hom.app (op t.val.Y) (x t)
  have hy (t : T) : (colimit.ι F k).hom.app (op t.val.Y) (y t) =
      G.obj.map t.val.f.op s := by
    dsimp only [y]
    rw [stage_transition, hx]
  have hcompat : Presieve.Arrows.Compatible (F.obj k).obj (fun t : T ↦ t.val.f) y := by
    intro a b V ga gb h
    apply stage_injective_of_mono F hF k V
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy a, hy b]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, h]
  have hs : Presieve.IsSheaf J (F.obj k).obj :=
    (isSheaf_iff_isSheaf_of_type J _).mp (F.obj k).property
  obtain ⟨t, ht, _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
    (hs.isSheafFor _ hcover) y hcompat
  refine ⟨colimit.ι (F ⋙ (sheafSections J (Type (max u v z))).obj (op U)) k t, ?_⟩
  rw [comparison_ι]
  have hG : Presieve.IsSheaf J G.obj :=
    (isSheaf_iff_isSheaf_of_type J _).mp G.property
  apply (hG.isSheafFor _ hcover).isSeparatedFor.ext
  intro V g hg
  obtain ⟨a⟩ := hg
  rw [← NatTrans.naturality_apply, ht a, hy a]

/-- Quasi-compactness and monic transition maps make the filtered-colimit comparison from local
sections an isomorphism. -/
theorem isIso_of_quasiCompactObject_of_mono
    (F : I ⥤ Sheaf J (Type (max u v z))) (U : C) (hU : J.QuasiCompactObject U)
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f)) :
    IsIso (comparison F U) := by
  apply (isIso_iff_bijective _).mpr
  exact ⟨injective_of_mono F U hF,
    surjective_of_quasiCompactObject_of_mono F U hU hF⟩

/-- Cofinal refinements with finite quasi-compact overlaps make the sections comparison
bijective. -/
@[stacks 0738 "filtered colimit comparison from finite quasi-compact refinements"]
theorem bijective_ofCofinalRefinement
    (F : I ⥤ Sheaf J (Type (max u v z))) (U : C)
    (hU : J.HasCofinalRefinement U) :
    Function.Bijective (comparison F U) := by
  classical
  refine ⟨injective_of_quasiCompactObject F U
    (GrothendieckTopology.HasCofinalRefinement.quasiCompactObject hU), ?_⟩
  intro s
  let P := F ⋙ sheafToPresheaf J (Type (max u v z))
  let η := presheafComparison F
  let G := colimit F
  letI : Presheaf.IsLocallySurjective J η := (presheafComparison_locallyBijective F).2
  let R := (Presheaf.imageSieve η s).arrows
  let 𝒰 : SemiRepresentableFamily.Over.{max u v} U :=
    ⟨R.uncurry, fun a ↦ CategoryTheory.Over.mk a.1.2⟩
  have h𝒰 : 𝒰.toSieve ∈ J U := by
    change Sieve.generate (Presieve.ofArrows
      (fun a : R.uncurry ↦ (CategoryTheory.Over.mk a.1.2).left)
      (fun a ↦ (CategoryTheory.Over.mk a.1.2).hom)) ∈ J U
    rw [Presieve.ofArrows_uncurry_eq]
    simpa only [R, Sieve.generate_sieve] using Presheaf.imageSieve_mem J η s
  letI := hU
  obtain ⟨𝒱, hfin, φ, hpair, hcover, hoverlap⟩ :=
    GrothendieckTopology.HasCofinalRefinement.finite_refinement (J := J) (U := U) 𝒰 h𝒰
  letI := hfin
  letI := hpair
  letI := Fintype.ofFinite 𝒱.index
  have hlift (a : 𝒱.index) : ∃ i : I, ∃ x : (F.obj i).obj.obj (op (𝒱.obj a).left),
      (colimit.ι F i).hom.app (op (𝒱.obj a).left) x = G.obj.map (𝒱.obj a).hom.op s := by
    have hmem : (Presheaf.imageSieve η s) (𝒱.obj a).hom := by
      rw [← CategoryTheory.Over.w (φ.φ a)]
      have ha : (Presheaf.imageSieve η s) (𝒰.obj (φ.f a)).hom := (φ.f a).2
      exact (Presheaf.imageSieve η s).downward_closed ha (φ.φ a).left
    obtain ⟨x, hx⟩ := hmem
    obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj (op (𝒱.obj a).left))
        (colimit.isColimit P)) x
    refine ⟨i, y, ?_⟩
    rw [← presheafComparison_ι F (𝒱.obj a).left i y]
    exact (congrArg (η.app (op (𝒱.obj a).left)) hy).trans hx
  choose i x hx using hlift
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
  let f : ∀ a : 𝒱.index, i a ⟶ k :=
    fun a ↦ (hk (Finset.mem_image_of_mem i (Finset.mem_univ a))).some
  let y : ∀ a : 𝒱.index, (F.obj k).obj.obj (op (𝒱.obj a).left) :=
    fun a ↦ (F.map (f a)).hom.app (op (𝒱.obj a).left) (x a)
  have hy (a : 𝒱.index) : (colimit.ι F k).hom.app (op (𝒱.obj a).left) (y a) =
      G.obj.map (𝒱.obj a).hom.op s := by
    dsimp only [y]
    rw [stage_transition, hx]
  let V (ab : 𝒱.index × 𝒱.index) := pullback (𝒱.obj ab.1).hom (𝒱.obj ab.2).hom
  let p (ab : 𝒱.index × 𝒱.index) : (F.obj k).obj.obj (op (V ab)) :=
    (F.obj k).obj.map (pullback.fst (𝒱.obj ab.1).hom (𝒱.obj ab.2).hom).op (y ab.1)
  let q (ab : 𝒱.index × 𝒱.index) : (F.obj k).obj.obj (op (V ab)) :=
    (F.obj k).obj.map (pullback.snd (𝒱.obj ab.1).hom (𝒱.obj ab.2).hom).op (y ab.2)
  have heq (ab : 𝒱.index × 𝒱.index) : ∃ (l : I) (g : k ⟶ l),
      (F.map g).hom.app (op (V ab)) (p ab) =
        (F.map g).hom.app (op (V ab)) (q ab) := by
    apply eventually_equal_of_quasiCompactObject F (V ab) (hoverlap ab.1 ab.2) k
    dsimp only [p, q]
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy, hy]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      pullback.condition]
  obtain ⟨l, g, hg⟩ := eventually_equal_finite F V k p q heq
  let z : ∀ a : 𝒱.index, (F.obj l).obj.obj (op (𝒱.obj a).left) :=
    fun a ↦ (F.map g).hom.app (op (𝒱.obj a).left) (y a)
  have hz : Presieve.Arrows.PullbackCompatible (F.obj l).obj
      (fun a ↦ (𝒱.obj a).hom) z := by
    intro a b
    simpa only [z, p, q, ← NatTrans.naturality_apply] using hg (a, b)
  have hs : Presieve.IsSheaf J (F.obj l).obj :=
    (isSheaf_iff_isSheaf_of_type J _).mp (F.obj l).property
  obtain ⟨t, ht, _⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks _ _).mp
    (hs.isSheafFor _ hcover) z hz
  refine ⟨colimit.ι (F ⋙ (sheafSections J (Type (max u v z))).obj (op U)) l t, ?_⟩
  rw [comparison_ι]
  have hG : Presieve.IsSheaf J G.obj :=
    (isSheaf_iff_isSheaf_of_type J _).mp G.property
  apply (hG.isSheafFor _ hcover).isSeparatedFor.ext
  intro V g' hg'
  obtain ⟨a⟩ := hg'
  rw [← NatTrans.naturality_apply, ht a]
  dsimp only [z]
  rw [stage_transition, hy]

/-- The categorical `IsIso` form of the cofinal-refinement comparison theorem. -/
@[stacks 0738 "isomorphism from finite quasi-compact refinements"]
theorem isIso_ofCofinalRefinement
    (F : I ⥤ Sheaf J (Type (max u v z))) (U : C)
    (hU : J.HasCofinalRefinement U) :
    IsIso (comparison F U) :=
  (isIso_iff_bijective _).mpr (bijective_ofCofinalRefinement F U hU)

omit [HasWeakSheafify J (Type (max u v z))] in
/-- Evaluation of set-valued sheaves at an object with finite quasi-compact-overlap refinements
preserves filtered colimits.  No global sheafification hypothesis is part of this preservation
statement: `PreservesFilteredColimits` is conditional on the relevant source colimit cocones. -/
instance preservesFilteredColimits
    (U : C) [J.HasCofinalRefinement U] :
    PreservesFilteredColimits
      ((sheafSections J (Type (max u v z))).obj (op U)) := by
  letI : HasWeakSheafify J (Type (max u v z)) :=
    CategoryTheory.sheafToPresheaf_isRightAdjoint J (Type (max u v z))
  refine ⟨fun K _ _ ↦ ?_⟩
  constructor
  intro F
  letI : IsIso (comparison F U) := isIso_ofCofinalRefinement F U inferInstance
  exact preservesColimit_of_isIso_post
    ((sheafSections J (Type (max u v z))).obj (op U)) F

end Sites.FilteredColimitSections

end CategoryTheory

end
