module

public import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf
import ReasLib.CategoryTheory.Sites.QuasiCompact.Sheaf.Coproduct
import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Limits.MonoCoprod
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered colimits and global sections on a site

This file owns the quasi-compact test-set criterion ensuring that global sections commute with
filtered colimits.  It is independent of module sheaves and textbook chapter facades.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open CategoryTheory.Sheaf

noncomputable section

universe u v w

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasWeakSheafify J (Type (max u v))]
variable {I : Type w} [Category.{max u v} I]

/-- A quasi-compact test set lifts locally surjective maps to the terminal sheaf through one of
its elements, and each member has quasi-compact self-product. -/
@[mk_iff isQuasiCompactTestSet_iff]
class IsQuasiCompactTestSet (S : Set (Sheaf J (Type (max u v)))) : Prop where
  /-- A locally surjective map to the terminal sheaf can be tested after a locally surjective
  map from one member of the test set. -/
  lift_terminal
      {F : Sheaf J (Type (max u v))}
      (hF : IsLocallySurjective (terminal.from F)) :
      ∃ K : Sheaf J (Type (max u v)), K ∈ S ∧ ∃ κ : K ⟶ F,
        IsLocallySurjective (κ ≫ terminal.from F)
  /-- The self-product of every member of the test set is quasi-compact. -/
  quasiCompact_selfProduct
      {K : Sheaf J (Type (max u v))} (hK : K ∈ S) :
      (K ⨯ K).IsQuasiCompactObject

namespace QuasiCompact

/-- The site-level hypothesis that there is a quasi-compact test set for global sections. -/
@[stacks 0GMR "test-set hypothesis"]
class HasTestSet : Prop where
  /-- A set of sheaves satisfying the quasi-compact test-set criterion. -/
  exists_testSet :
    ∃ S : Set (Sheaf J (Type (max u v))), IsQuasiCompactTestSet J S

end QuasiCompact

namespace Sheaf.FilteredColimit
namespace GlobalSections

/-- The canonical comparison from the filtered colimit of global sections to the global
sections of the colimit sheaf. -/
noncomputable abbrev comparison
    (F : I ⥤ Sheaf J (Type (max u v)))
    [HasColimit F]
    [HasColimit (F ⋙ Sheaf.Γ J (Type (max u v)))] :=
  colimit.post F (Sheaf.Γ J (Type (max u v)))

/-- The comparison agrees with the global-sections image of each colimit inclusion. -/
@[reassoc (attr := simp)]
theorem ι_comparison
    (F : I ⥤ Sheaf J (Type (max u v)))
    [HasColimit F]
    [HasColimit (F ⋙ Sheaf.Γ J (Type (max u v)))] (i : I) :
    colimit.ι (F ⋙ Sheaf.Γ J (Type (max u v))) i ≫ comparison J F =
      (Sheaf.Γ J (Type (max u v))).map (colimit.ι F i) :=
  colimit.ι_post F (Sheaf.Γ J (Type (max u v))) i

variable [Small.{max u v} I]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The map from the presheaf colimit to the underlying sheaf colimit is locally bijective.
This uses the two colimit universal properties, so it applies to the specified colimit. -/
theorem presheafColimit_locallyBijective
    (F : I ⥤ Sheaf J (Type (max u v))) :
    let η := colimit.desc (F ⋙ sheafToPresheaf J (Type (max u v)))
      ((sheafToPresheaf J (Type (max u v))).mapCocone (colimit.cocone F))
    Presheaf.IsLocallyInjective J η ∧ Presheaf.IsLocallySurjective J η := by
  let P := F ⋙ sheafToPresheaf J (Type (max u v))
  let d := Sheaf.sheafifyCocone (colimit.cocone P)
  let hd := Sheaf.isColimitSheafifyCocone (colimit.cocone P) (colimit.isColimit P)
  let e := hd.coconePointUniqueUpToIso (colimit.isColimit F)
  have hη : colimit.desc P
      ((sheafToPresheaf J (Type (max u v))).mapCocone (colimit.cocone F)) =
      CategoryTheory.toSheafify J (colimit P) ≫ e.hom.hom := by
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_desc]
    have hi : (d.ι.app i).hom ≫ e.hom.hom = (colimit.ι F i).hom :=
      congrArg (fun f : F.obj i ⟶ colimit F ↦ f.hom)
        (hd.comp_coconePointUniqueUpToIso_hom (colimit.isColimit F) i)
    rw [Sheaf.sheafifyCocone_ι_app_val] at hi
    change (colimit.ι F i).hom =
      colimit.ι P i ≫ CategoryTheory.toSheafify J (colimit P) ≫ e.hom.hom
    change (colimit.ι P i ≫ CategoryTheory.toSheafify J (colimit P)) ≫ e.hom.hom =
      (colimit.ι F i).hom at hi
    exact hi.symm.trans (Category.assoc _ _ _)

  dsimp only
  rw [hη]
  letI : IsIso e.hom.hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf J (Type (max u v))).map e.hom))
  exact ⟨Presheaf.isLocallyInjective_comp J _ _,
    Presheaf.isLocallySurjective_comp J _ _⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The colimit inclusions jointly cover the colimit sheaf, with a small set of indices. -/
theorem locallySurjective_colimit_coproduct
    (F : I ⥤ Sheaf J (Type (max u v))) :
    IsLocallySurjective (Sigma.desc fun i : Shrink.{max u v} I ↦
      colimit.ι F ((equivShrink I).symm i)) := by
  let X := fun i : Shrink.{max u v} I ↦ F.obj ((equivShrink I).symm i)
  let P := F ⋙ sheafToPresheaf J (Type (max u v))
  let η := colimit.desc P
    ((sheafToPresheaf J (Type (max u v))).mapCocone (colimit.cocone F))
  let p : (∐ fun i ↦ (X i).obj) ⟶ colimit P :=
    Sigma.desc fun i ↦ colimit.ι P ((equivShrink I).symm i)
  letI : Presheaf.IsLocallySurjective J η := (presheafColimit_locallyBijective J F).2
  have hp : Presheaf.IsLocallySurjective J p := by
    apply Presheaf.isLocallySurjective_of_surjective
    intro U s
    obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj U) (colimit.isColimit P)) s
    obtain ⟨k, rfl⟩ := (equivShrink I).symm.surjective i
    refine ⟨(Sigma.ι (fun j ↦ (X j).obj) k).app U x, ?_⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (Sigma.ι_desc (fun j ↦ colimit.ι P ((equivShrink I).symm j)) k) U) x
    exact h.trans hx
  letI := hp
  rw [Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf]
  have he : (Sigma.desc fun i ↦
      (colimit.ι F ((equivShrink I).symm i)).hom) = p ≫ η := by
    apply Sigma.hom_ext
    intro i
    change (Sigma.ι (fun j ↦ (X j).obj) i ≫
      (Sigma.desc fun j ↦ (colimit.ι F ((equivShrink I).symm j)).hom)) =
      Sigma.ι (fun j ↦ (X j).obj) i ≫ p ≫ η
    calc
      _ = (colimit.ι F ((equivShrink I).symm i)).hom := Sigma.ι_desc _ i
      _ = colimit.ι P ((equivShrink I).symm i) ≫ η :=
        (colimit.ι_desc
          ((sheafToPresheaf J (Type (max u v))).mapCocone (colimit.cocone F))
          ((equivShrink I).symm i)).symm
      _ = (Sigma.ι (fun j ↦ (X j).obj) i ≫ p) ≫ η :=
        congrArg (fun q ↦ q ≫ η)
          (Sigma.ι_desc (fun j ↦ colimit.ι P ((equivShrink I).symm j)) i).symm
      _ = _ := Category.assoc _ _ _
  rw [he]
  exact Presheaf.isLocallySurjective_comp J p η

variable [IsFiltered I]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equality in a filtered sheaf colimit is locally witnessed at a later stage. The equalizers
are taken at all arrows out of the specified stage, avoiding a choice of representatives. -/
theorem locallySurjective_equalizers
    (F : I ⥤ Sheaf J (Type (max u v))) {K : Sheaf J (Type (max u v))}
    {i : I} (a b : K ⟶ F.obj i)
    (hab : a ≫ colimit.ι F i = b ≫ colimit.ι F i) :
    let A := Shrink.{max u v} (Σ j : I, i ⟶ j)
    let t := fun k : A ↦ (equivShrink (Σ j : I, i ⟶ j)).symm k
    IsLocallySurjective (Sigma.desc fun k : A ↦
      equalizer.ι (a ≫ F.map (t k).2) (b ≫ F.map (t k).2)) := by
  let A := Shrink.{max u v} (Σ j : I, i ⟶ j)
  let t := fun k : A ↦ (equivShrink (Σ j : I, i ⟶ j)).symm k
  let E := fun k : A ↦ equalizer (a ≫ F.map (t k).2) (b ≫ F.map (t k).2)
  let π := fun k : A ↦ equalizer.ι (a ≫ F.map (t k).2) (b ≫ F.map (t k).2)
  let P := F ⋙ sheafToPresheaf J (Type (max u v))
  let η := colimit.desc P
    ((sheafToPresheaf J (Type (max u v))).mapCocone (colimit.cocone F))
  letI : Presheaf.IsLocallyInjective J η := (presheafColimit_locallyBijective J F).1
  change IsLocallySurjective (Sigma.desc π)
  rw [Sheaf.LocalSurjectivity.sigmaDesc_iff_presheaf]
  constructor
  intro U x
  let x₁ := (colimit.ι P i).app (op U) (a.hom.app (op U) x)
  let x₂ := (colimit.ι P i).app (op U) (b.hom.app (op U) x)
  have hx : η.app (op U) x₁ = η.app (op U) x₂ := by
    have hι := NatTrans.congr_app (colimit.ι_desc (F := P)
      ((sheafToPresheaf J (Type (max u v))).mapCocone (colimit.cocone F)) i) (op U)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f ↦ f.hom) hab) (op U)) x
    change ((colimit.ι P i ≫ η).app (op U)) (a.hom.app (op U) x) =
      ((colimit.ι P i ≫ η).app (op U)) (b.hom.app (op U) x)
    dsimp only [η]
    rw [colimit.ι_desc]
    exact h
  refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J η x₁ x₂ hx)
  intro V f hf
  have hlocal : (colimit.ι P i).app (op V)
        (a.hom.app (op V) (K.obj.map f.op x)) =
      (colimit.ι P i).app (op V) (b.hom.app (op V) (K.obj.map f.op x)) := by
    change (colimit P).map f.op x₁ = (colimit P).map f.op x₂ at hf
    dsimp only [x₁, x₂] at hf
    rw [← (colimit.ι P i).naturality_apply, ← (colimit.ι P i).naturality_apply] at hf
    change (colimit.ι P i).app (op V)
      ((F.obj i).obj.map f.op (a.hom.app (op U) x)) =
      (colimit.ι P i).app (op V) ((F.obj i).obj.map f.op (b.hom.app (op U) x)) at hf
    rwa [← a.hom.naturality_apply, ← b.hom.naturality_apply] at hf
  obtain ⟨j, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves ((evaluation _ _).obj (op V)) (colimit.isColimit P)) _ _).1 hlocal
  let k : A := equivShrink _ ⟨j, g⟩
  have hgg : (a ≫ F.map (t k).2).hom.app (op V) (K.obj.map f.op x) =
      (b ≫ F.map (t k).2).hom.app (op V) (K.obj.map f.op x) := by
    have htk : t k = ⟨j, g⟩ :=
      (equivShrink (Σ j : I, i ⟶ j)).symm_apply_apply ⟨j, g⟩
    rw [htk]
    exact hg
  let ev := sheafToPresheaf J (Type (max u v)) ⋙
    (evaluation _ _).obj (op V)
  obtain ⟨z, hz, _⟩ := Types.unique_of_type_equalizer _ _
    (isLimitOfHasEqualizerOfPreservesLimit ev (a ≫ F.map (t k).2)
      (b ≫ F.map (t k).2)) _ hgg
  refine ⟨(Sigma.ι (fun k ↦ (E k).obj) k).app (op V) z, ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Sigma.ι_desc (fun k ↦ (π k).hom) k) (op V)) z
  exact h.trans hz

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On a quasi-compact sheaf, equal maps into a filtered colimit become equal at one later
stage. Finiteness synchronizes both the objects and the arrows out of the original stage. -/
theorem eventually_eq_of_quasiCompact
    (F : I ⥤ Sheaf J (Type (max u v))) {K : Sheaf J (Type (max u v))}
    (hK : K.IsQuasiCompactObject) {i : I} (a b : K ⟶ F.obj i)
    (hab : a ≫ colimit.ι F i = b ≫ colimit.ι F i) :
    ∃ (j : I) (f : i ⟶ j), a ≫ F.map f = b ≫ F.map f := by
  let A := Shrink.{max u v} (Σ j : I, i ⟶ j)
  let t := fun k : A ↦ (equivShrink (Σ j : I, i ⟶ j)).symm k
  let E := fun k : A ↦ equalizer (a ≫ F.map (t k).2) (b ≫ F.map (t k).2)
  let π := fun k : A ↦ equalizer.ι (a ≫ F.map (t k).2) (b ≫ F.map (t k).2)
  obtain ⟨T, hT, hπ⟩ := hK.finiteSubcoproduct E (Sigma.desc π)
    (locallySurjective_equalizers J F a b hab)
  letI := hT.to_subtype
  obtain ⟨j, f, g, hg⟩ := IsFiltered.wideSpan (fun k : T ↦ (t k.val).2)
  letI := hπ
  refine ⟨j, f, ?_⟩
  apply (cancel_epi (Sigma.descReindex E (Sigma.desc π) (Subtype.val : T → A))).1
  apply Sigma.hom_ext
  intro k
  simp only [Sigma.descReindex, Category.assoc, Sigma.ι_comp_map'_assoc,
    Category.id_comp, Sigma.ι_desc_assoc]
  rw [← hg k, F.map_comp]
  simpa only [Category.assoc] using
    congrArg (fun q ↦ q ≫ F.map (g k))
      (equalizer.condition (a ≫ F.map (t k.val).2) (b ≫ F.map (t k.val).2))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A map from a quasi-compact sheaf to a coproduct factors through a finite subcoproduct.
The inclusion is monic; descent from its pullback cover proves the factorization. -/
theorem exists_finite_coproduct_factor
    {K : Sheaf J (Type (max u v))} (hK : K.IsQuasiCompactObject)
    {A : Type (max u v)} (X : A → Sheaf J (Type (max u v)))
    (κ : K ⟶ ∐ X) :
    ∃ T : Set A, T.Finite ∧ ∃ u : K ⟶ ∐ fun t : T ↦ X t.val,
      u ≫ Sigma.map' (Subtype.val : T → A) (fun _ ↦ 𝟙 _) = κ := by
  let Q := fun i ↦ Limits.pullback (Sigma.ι X i) κ
  let q := fun i ↦ pullback.snd (Sigma.ι X i) κ
  have hι : IsLocallySurjective (Sigma.desc fun i ↦ Sigma.ι X i) := by
    have he : (Sigma.desc fun i ↦ Sigma.ι X i) = 𝟙 (∐ X) := by
      apply Sigma.hom_ext
      intro i
      simp only [Sigma.ι_desc, Category.comp_id]
    rw [he]
    infer_instance
  obtain ⟨T, hT, hq⟩ := hK.finiteSubcoproduct Q (Sigma.desc q)
    (Sheaf.LocalSurjectivity.sigmaDesc_pullbackSnd κ X (fun i ↦ Sigma.ι X i) hι)
  letI := hT.to_subtype
  let qT := Sigma.descReindex Q (Sigma.desc q) (Subtype.val : T → A)
  let inc := Sigma.map' (Subtype.val : T → A) (fun _ ↦ 𝟙 (X _))
  let m : (∐ fun t : T ↦ Q t.val) ⟶ ∐ fun t : T ↦ X t.val :=
    Limits.Sigma.map fun t : T ↦ pullback.fst (Sigma.ι X t.val) κ
  letI : IsLocallySurjective qT := hq
  letI : IsRegularEpi qT := IsRegularEpiCategory.regularEpiOfEpi qT
  letI : Mono inc := MonoCoprod.mono_map'_of_injective X
    (Subtype.val : T → A) Subtype.val_injective
  have fac : m ≫ inc = qT ≫ κ := by
    apply Sigma.hom_ext
    intro t
    simp only [m, inc, qT, Sigma.descReindex, Category.assoc,
      Sigma.ι_map_assoc, Sigma.ι_comp_map'_assoc, Sigma.ι_comp_map',
      Category.id_comp, Sigma.ι_desc_assoc]
    exact pullback.condition (f := Sigma.ι X t.val) (g := κ)
  have hm : ∀ {Z} (a b : Z ⟶ ∐ fun t : T ↦ Q t.val),
      a ≫ qT = b ≫ qT → a ≫ m = b ≫ m := by
    intro Z a b hab
    apply (cancel_mono inc).1
    rw [Category.assoc, Category.assoc, fac, ← Category.assoc, ← Category.assoc, hab]
  refine ⟨T, hT, EffectiveEpi.desc qT m hm, ?_⟩
  apply (cancel_epi qT).1
  rw [← Category.assoc, EffectiveEpi.fac, fac]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The quasi-compact image argument used below is proved directly from finite subcovers.
Keeping this proof local avoids relying on the separate, still deferred closure instances. -/
private theorem quasiCompact_image
    {K L : Sheaf J (Type (max u v))} (q : K ⟶ L)
    (hq : IsLocallySurjective q) (hK : K.IsQuasiCompactObject) : L.IsQuasiCompactObject := by
  constructor
  intro A X _ π hπ
  let a := fun i : A ↦ Sigma.ι X i ≫ π
  let P := fun i ↦ Limits.pullback (a i) q
  let b := fun i ↦ pullback.snd (a i) q
  have ha : IsLocallySurjective (Sigma.desc a) := by
    have he : Sigma.desc a = π := by
      apply Sigma.hom_ext
      intro i
      exact Sigma.ι_desc a i
    rwa [he]
  obtain ⟨T, hT, hb⟩ := hK.finiteSubcoproduct P (Sigma.desc b)
    (Sheaf.LocalSurjectivity.sigmaDesc_pullbackSnd q X a ha)
  let m : (∐ fun t : T ↦ P t.val) ⟶ ∐ fun t : T ↦ X t.val :=
    Limits.Sigma.map fun t : T ↦ pullback.fst (a t.val) q
  have fac : m ≫ Sigma.descReindex X π (Subtype.val : T → A) =
      Sigma.descReindex P (Sigma.desc b) (Subtype.val : T → A) ≫ q := by
    apply Sigma.hom_ext
    intro t
    simp only [m, Sigma.descReindex, Category.assoc, Sigma.ι_map_assoc,
      Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_desc_assoc]
    exact pullback.condition (f := a t.val) (g := q)
  letI := hq
  letI := hb
  letI : Epi (m ≫ Sigma.descReindex X π (Subtype.val : T → A)) := by
    rw [fac]
    infer_instance
  letI : Epi (Sigma.descReindex X π (Subtype.val : T → A)) := epi_of_epi m _
  exact ⟨T, hT, (Sheaf.isLocallySurjective_iff_epi _).2 inferInstance⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every test object is quasi-compact: the first product projection has the diagonal as a
section, so quasi-compactness descends from its self-product. -/
theorem quasiCompact_of_mem_testSet
    {S : Set (Sheaf J (Type (max u v)))} (hS : IsQuasiCompactTestSet J S)
    {K : Sheaf J (Type (max u v))} (hK : K ∈ S) : K.IsQuasiCompactObject := by
  let π : K ⨯ K ⟶ K := prod.fst
  let δ : K ⟶ K ⨯ K := prod.lift (𝟙 K) (𝟙 K)
  have hδ : δ ≫ π = 𝟙 K := prod.lift_fst _ _
  letI : Epi (δ ≫ π) := by rw [hδ]; infer_instance
  letI : Epi π := epi_of_epi δ π
  exact quasiCompact_image J π
    ((Sheaf.isLocallySurjective_iff_epi π).2 inferInstance) (hS.quasiCompact_selfProduct hK)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The terminal sheaf is quasi-compact under the test-set hypothesis. -/
theorem quasiCompact_terminal_of_testSet (hS : QuasiCompact.HasTestSet J) :
    (⊤_ (Sheaf J (Type (max u v)))).IsQuasiCompactObject := by
  obtain ⟨S, hS⟩ := hS.exists_testSet
  have hterminal : IsLocallySurjective
      (terminal.from (⊤_ (Sheaf J (Type (max u v))))) := by
    have he : terminal.from (⊤_ (Sheaf J (Type (max u v)))) = 𝟙 _ := terminal.hom_ext _ _
    rw [he]
    infer_instance
  obtain ⟨K, hK, κ, hκ⟩ := hS.lift_terminal hterminal
  exact quasiCompact_image J _ hκ
    (quasiCompact_of_mem_testSet J hS hK)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A section of the colimit lifts on a test object to one finite stage. The resulting triangle
uses the canonical colimit inclusion. -/
theorem exists_testObject_lift
    (F : I ⥤ Sheaf J (Type (max u v))) (hS : QuasiCompact.HasTestSet J)
    (s : ⊤_ (Sheaf J (Type (max u v))) ⟶ colimit F) :
    ∃ K : Sheaf J (Type (max u v)), (K ⨯ K).IsQuasiCompactObject ∧
      IsLocallySurjective (terminal.from K) ∧
      ∃ (i : I) (a : K ⟶ F.obj i), a ≫ colimit.ι F i = terminal.from K ≫ s := by
  classical
  let A := Shrink.{max u v} I
  let t := fun i : A ↦ (equivShrink I).symm i
  let P := fun i : A ↦ Limits.pullback (colimit.ι F (t i)) s
  let π := Sigma.desc fun i : A ↦ pullback.snd (colimit.ι F (t i)) s
  have hπ : IsLocallySurjective π :=
    Sheaf.LocalSurjectivity.sigmaDesc_pullbackSnd s (fun i : A ↦ F.obj (t i))
      (fun i ↦ colimit.ι F (t i)) (locallySurjective_colimit_coproduct J F)
  obtain ⟨S, hS⟩ := hS.exists_testSet
  have he : terminal.from (∐ P) = π := terminal.hom_ext _ _
  obtain ⟨K, hK, κ, hκ⟩ := hS.lift_terminal (he.symm ▸ hπ)
  obtain ⟨T, hT, u, hu⟩ := exists_finite_coproduct_factor J
    (quasiCompact_of_mem_testSet J hS hK) P κ
  letI := hT.to_subtype
  obtain ⟨i, hi⟩ := IsFiltered.sup_objs_exists (hT.image t).toFinset
  have hmaps : ∀ k : T, Nonempty (t k.val ⟶ i) := by
    intro k
    exact hi (by simpa using Set.mem_image_of_mem t k.property)
  let f : ∀ k : T, t k.val ⟶ i := fun k ↦ Classical.choice (hmaps k)
  let a := u ≫ Sigma.desc fun k : T ↦ pullback.fst (colimit.ι F (t k.val)) s ≫ F.map (f k)
  refine ⟨K, hS.quasiCompact_selfProduct hK, ?_, i, a, ?_⟩
  · have hk : κ ≫ terminal.from (∐ P) = terminal.from K := terminal.hom_ext _ _
    exact hk ▸ hκ
  · have htriangle : (Sigma.desc fun k : T ↦
        pullback.fst (colimit.ι F (t k.val)) s ≫ F.map (f k)) ≫ colimit.ι F i =
        Sigma.map' (Subtype.val : T → A) (fun _ ↦ 𝟙 _) ≫ π ≫ s := by
      apply Sigma.hom_ext
      intro k
      simp only [Category.assoc, Sigma.ι_desc_assoc, colimit.w,
        Sigma.ι_comp_map'_assoc, Category.id_comp, π, Sigma.ι_desc_assoc]
      exact pullback.condition
    dsimp only [a]
    rw [Category.assoc, htriangle, ← Category.assoc, hu, ← Category.assoc]
    congr 1
    exact terminal.hom_ext _ _

omit [HasWeakSheafify J (Type (max u v))] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Descent of a map along a locally surjective terminal cover after its two restrictions to
the self-product agree. This is effective epimorphism descent in the sheaf category. -/
theorem exists_terminal_descent
    {K G : Sheaf J (Type (max u v))}
    (hK : IsLocallySurjective (terminal.from K)) (a : K ⟶ G)
    (ha : (prod.fst : K ⨯ K ⟶ K) ≫ a = prod.snd ≫ a) :
    ∃ s : ⊤_ (Sheaf J (Type (max u v))) ⟶ G, terminal.from K ≫ s = a := by
  letI := hK
  letI : IsRegularEpi (terminal.from K) :=
    IsRegularEpiCategory.regularEpiOfEpi (terminal.from K)
  have h : ∀ {Z} (f g : Z ⟶ K),
      f ≫ terminal.from K = g ≫ terminal.from K → f ≫ a = g ≫ a := by
    intro Z f g _
    simpa only [← Category.assoc, prod.lift_fst, prod.lift_snd] using
      congrArg (fun q ↦ prod.lift f g ≫ q) ha
  exact ⟨EffectiveEpi.desc (terminal.from K) a h, EffectiveEpi.fac _ _ _⟩

/-- Lemma 7.17.8 (0GMR) (1): monic transitions make the global-sections comparison
injective. -/
@[stacks 0GMR "(1)"]
theorem injective_of_transitionMono
    (F : I ⥤ Sheaf J (Type (max u v)))
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f)) :
    Function.Injective (comparison J F) := sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 7.17.8 (0GMR) (2): quasi-compactness of the terminal sheaf makes the
global-sections comparison injective. -/
@[stacks 0GMR "(2)"]
theorem injective_of_quasiCompact
    (F : I ⥤ Sheaf J (Type (max u v)))
    (hJ : (⊤_ (Sheaf J (Type (max u v)))).IsQuasiCompactObject) :
    Function.Injective (comparison J F) := by
  intro x y hxy
  obtain ⟨i, x, y, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
    (colimit.isColimit (F ⋙ Sheaf.Γ J (Type (max u v)))) x y
  letI : PreservesFiniteLimits (constantSheaf J (Type (max u v))) :=
    comp_preservesFiniteLimits (Functor.const Cᵒᵖ) (presheafToSheaf J (Type (max u v)))
  let e := (Types.isTerminalPUnit.isTerminalObj
    (constantSheaf J (Type (max u v))) _).uniqueUpToIso
      (terminalIsTerminal : IsTerminal (⊤_ (Sheaf J (Type (max u v)))))
  have hT : ((constantSheaf J (Type (max u v))).obj PUnit).IsQuasiCompactObject :=
    quasiCompact_image J e.inv (by infer_instance) hJ
  have hxy' : (Sheaf.Γ J (Type (max u v))).map (colimit.ι F i) x =
      (Sheaf.Γ J (Type (max u v))).map (colimit.ι F i) y := by
    exact (ConcreteCategory.congr_hom (ι_comparison J F i) x).symm.trans
      (hxy.trans (ConcreteCategory.congr_hom (ι_comparison J F i) y))
  have hab : Sheaf.ΓObjEquivHom J (F.obj i) PUnit x ≫ colimit.ι F i =
      Sheaf.ΓObjEquivHom J (F.obj i) PUnit y ≫ colimit.ι F i := by
    simpa only [Sheaf.ΓObjEquivHom_naturality] using
      congrArg (Sheaf.ΓObjEquivHom J (colimit F) PUnit) hxy'
  obtain ⟨j, f, hf⟩ := eventually_eq_of_quasiCompact J F hT _ _ hab
  have heq : (Sheaf.Γ J (Type (max u v))).map (F.map f) x =
      (Sheaf.Γ J (Type (max u v))).map (F.map f) y := by
    apply (Sheaf.ΓObjEquivHom J (F.obj j) PUnit).injective
    simpa only [Sheaf.ΓObjEquivHom_naturality] using hf
  exact (Types.FilteredColimit.colimit_eq_iff (F ⋙ Sheaf.Γ J (Type (max u v)))).2
    ⟨j, f, f, heq⟩

/-- Lemma 7.17.8 (0GMR) (3): with a quasi-compact terminal sheaf and monic transitions, the
global-sections comparison is an isomorphism. -/
@[stacks 0GMR "(3)"]
theorem isIso_of_quasiCompact_of_transitionMono
    (F : I ⥤ Sheaf J (Type (max u v)))
    (hJ : (⊤_ (Sheaf J (Type (max u v)))).IsQuasiCompactObject)
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f)) :
    IsIso (comparison J F) := sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 7.17.8 (0GMR) (4): a quasi-compact test set makes the global-sections comparison
bijective for every filtered diagram of set-valued sheaves. -/
@[stacks 0GMR "(4), bijective"]
theorem bijective_of_testSet
    (F : I ⥤ Sheaf J (Type (max u v)))
    (hS : QuasiCompact.HasTestSet J) :
    Function.Bijective (comparison J F) := by
  refine ⟨injective_of_quasiCompact J F (quasiCompact_terminal_of_testSet J hS), ?_⟩
  intro s
  letI : PreservesFiniteLimits (constantSheaf J (Type (max u v))) :=
    comp_preservesFiniteLimits (Functor.const Cᵒᵖ) (presheafToSheaf J (Type (max u v)))
  let e := (Types.isTerminalPUnit.isTerminalObj
    (constantSheaf J (Type (max u v))) _).uniqueUpToIso
      (terminalIsTerminal : IsTerminal (⊤_ (Sheaf J (Type (max u v)))))
  let s' := e.inv ≫ Sheaf.ΓObjEquivHom J (colimit F) PUnit s
  obtain ⟨K, hKK, hK, i, a, ha⟩ := exists_testObject_lift J F hS s'
  have hab : ((prod.fst : K ⨯ K ⟶ K) ≫ a) ≫ colimit.ι F i =
      (prod.snd ≫ a) ≫ colimit.ι F i := by
    calc
      ((prod.fst : K ⨯ K ⟶ K) ≫ a) ≫ colimit.ι F i =
          (prod.fst ≫ terminal.from K) ≫ s' := by rw [Category.assoc, ha, Category.assoc]
      _ = (prod.snd ≫ terminal.from K) ≫ s' :=
        congrArg (fun q ↦ q ≫ s') (terminal.hom_ext _ _)
      _ = (prod.snd ≫ a) ≫ colimit.ι F i := by
        symm
        rw [Category.assoc, ha, Category.assoc]
  obtain ⟨j, f, hf⟩ := eventually_eq_of_quasiCompact J F hKK _ _ hab
  obtain ⟨u, hu⟩ := exists_terminal_descent J hK (a ≫ F.map f)
    (by simpa only [Category.assoc] using hf)
  letI := hK
  have huι : u ≫ colimit.ι F j = s' := by
    apply (cancel_epi (terminal.from K)).1
    rw [← Category.assoc, hu, Category.assoc, colimit.w, ha]
  let x := (Sheaf.ΓObjEquivHom J (F.obj j) PUnit).symm (e.hom ≫ u)
  refine ⟨colimit.ι (F ⋙ Sheaf.Γ J (Type (max u v))) j x, ?_⟩
  have hι := ConcreteCategory.congr_hom (ι_comparison J F j) x
  change comparison J F (colimit.ι (F ⋙ Sheaf.Γ J (Type (max u v))) j x) = _ at hι
  rw [hι]
  apply (Sheaf.ΓObjEquivHom J (colimit F) PUnit).injective
  refine (Sheaf.ΓObjEquivHom_naturality J PUnit (colimit.ι F j) x).trans ?_
  simp only [x, Equiv.apply_symm_apply, Category.assoc, huι, s',
    Iso.hom_inv_id_assoc]

/-- The typeclass-friendly isomorphism form of the quasi-compact test-set criterion. -/
@[stacks 0GMR "(4), isomorphism"]
theorem isIso_of_testSet
    (F : I ⥤ Sheaf J (Type (max u v)))
    (hS : QuasiCompact.HasTestSet J) :
    IsIso (comparison J F) := by
  exact (CategoryTheory.isIso_iff_bijective _).2 (bijective_of_testSet J F hS)

/-- A quasi-compact test set ensures that global sections of set-valued sheaves preserve
filtered colimits.  The test-set class is the only additional site-specific input beyond the
ambient sheaf-category assumptions. -/
instance preservesFilteredColimits [QuasiCompact.HasTestSet J] :
    PreservesFilteredColimits (Sheaf.Γ J (Type (max u v))) where
  preserves_filtered_colimits I _ _ := {
    preservesColimit := fun {F} ↦ by
      letI := isIso_of_testSet J F inferInstance
      exact preservesColimit_of_isIso_post (Sheaf.Γ J (Type (max u v))) F }

end GlobalSections
end Sheaf.FilteredColimit

section InstanceSynthesis

variable [QuasiCompact.HasTestSet J]

#synth PreservesFilteredColimits (Sheaf.Γ J (Type (max u v)))

end InstanceSynthesis

/- Data and axiom audit (mathlib 4.32): `GlobalSections.comparison` is the canonical
`colimit.post` morphism and introduces no selected witness or deferred proof field. -/

end CategoryTheory.GrothendieckTopology
