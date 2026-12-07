module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.NativeModules
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.FixedTargetFinite
public import ReasLib.Algebra.Homology.HomologicalComplex.Colimit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-!
# Native module-coefficient colimit comparisons

The site, ring, and module-carrier universes are independent. Each forward map is the
specified `colimit.post`, with its injection formula and coefficient naturality. The Cech
complex uses `Cech.Coefficients`, so it does not enlarge coefficients with the object universe.

The finite presheaf comparison and the sheaf comparison use the same canonical maps.
Sieve cofinality keeps the finite gluing argument independent of the site object universe.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe a b i vi r m w v u

namespace SheafOfModules.FilteredColimitNative

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{r})
variable {I : Type i} [Category.{vi} I]

/-- The canonical comparison for sections, without any coefficient enlargement. -/
abbrev sectionsComparison (F : I ⥤ SheafOfModules.{m} R) [HasColimit F] (U : C)
    [HasColimit (F ⋙ evaluation R (op U))] :
    colimit (F ⋙ evaluation R (op U)) ⟶ (evaluation R (op U)).obj (colimit F) :=
  colimit.post F (evaluation R (op U))

@[reassoc (attr := simp)]
theorem ι_sectionsComparison (F : I ⥤ SheafOfModules.{m} R) [HasColimit F] (U : C)
    [HasColimit (F ⋙ evaluation R (op U))] (j : I) :
    colimit.ι (F ⋙ evaluation R (op U)) j ≫ sectionsComparison R F U =
      (evaluation R (op U)).map (colimit.ι F j) :=
  colimit.ι_post F (evaluation R (op U)) j

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem sectionsComparison_naturality
    {F G : I ⥤ SheafOfModules.{m} R} [HasColimit F] [HasColimit G]
    (f : F ⟶ G) (U : C)
    [HasColimit (F ⋙ evaluation R (op U))]
    [HasColimit (G ⋙ evaluation R (op U))] :
    sectionsComparison R F U ≫ (evaluation R (op U)).map (colimMap f) =
      colimMap (Functor.whiskerRight f (evaluation R (op U))) ≫ sectionsComparison R G U := by
  apply colimit.hom_ext
  intro j
  simp only [ι_sectionsComparison_assoc, ι_colimMap_assoc, Functor.whiskerRight_app,
    ι_sectionsComparison]
  simpa only [(evaluation R (op U)).map_comp] using
    congrArg (fun k : F.obj j ⟶ colimit G ↦ (evaluation R (op U)).map k) (ι_colimMap f j)

section Cech

variable {U : C} {ι : Type w} (family : ι → Over U)
variable [HasIteratedFiberProducts family] [HasProducts.{w} AddCommGrpCat.{m}]

/-- Ordinary Cech complexes of actual native module sheaves. -/
abbrev cechFunctor : SheafOfModules.{m} R ⥤ CochainComplex AddCommGrpCat.{m} ℕ :=
  forget R ⋙ PresheafOfModules.toPresheaf R.obj ⋙
    CategoryTheory.Cech.Coefficients.cochainFunctor family

/-- The canonical comparison with the actual module-sheaf colimit. -/
abbrev cechComparison (F : I ⥤ SheafOfModules.{m} R) [HasColimit F]
    [HasColimit (F ⋙ cechFunctor R family)] :
    colimit (F ⋙ cechFunctor R family) ⟶ (cechFunctor R family).obj (colimit F) :=
  colimit.post F (cechFunctor R family)

@[reassoc (attr := simp)]
theorem ι_cechComparison (F : I ⥤ SheafOfModules.{m} R) [HasColimit F]
    [HasColimit (F ⋙ cechFunctor R family)] (j : I) :
    colimit.ι (F ⋙ cechFunctor R family) j ≫ cechComparison R family F =
      (cechFunctor R family).map (colimit.ι F j) :=
  colimit.ι_post F (cechFunctor R family) j

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem cechComparison_naturality
    {F G : I ⥤ SheafOfModules.{m} R} [HasColimit F] [HasColimit G]
    [HasColimit (F ⋙ cechFunctor R family)] [HasColimit (G ⋙ cechFunctor R family)]
    (f : F ⟶ G) :
    cechComparison R family F ≫ (cechFunctor R family).map (colimMap f) =
      colimMap (Functor.whiskerRight f (cechFunctor R family)) ≫ cechComparison R family G := by
  apply colimit.hom_ext
  intro j
  simp only [ι_cechComparison_assoc, ι_colimMap_assoc, Functor.whiskerRight_app,
    ι_cechComparison]
  change (cechFunctor R family).map (colimit.ι F j) ≫
      (cechFunctor R family).map (colimMap f) =
    (cechFunctor R family).map (f.app j) ≫
      (cechFunctor R family).map (colimit.ι G j)
  simpa only [(cechFunctor R family).map_comp] using
    congrArg (fun k : F.obj j ⟶ colimit G ↦ (cechFunctor R family).map k) (ι_colimMap f j)

end Cech

section Cohomology

variable [HasSheafify J AddCommGrpCat.{m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [HasInjectiveResolutions (SheafOfModules.{m} R)]

/-- The canonical comparison for native ordinary right-derived module evaluation. -/
abbrev cohomologyComparison (F : I ⥤ SheafOfModules.{m} R) [HasColimit F]
    (U : C) (n : ℕ) [HasColimit (F ⋙ cohomologyOverObjectFunctor R U n)] :
    colimit (F ⋙ cohomologyOverObjectFunctor R U n) ⟶
      cohomologyOverObject R (colimit F) U n :=
  colimit.post F (cohomologyOverObjectFunctor R U n)

@[reassoc (attr := simp)]
theorem ι_cohomologyComparison (F : I ⥤ SheafOfModules.{m} R) [HasColimit F]
    (U : C) (n : ℕ) [HasColimit (F ⋙ cohomologyOverObjectFunctor R U n)] (j : I) :
    colimit.ι (F ⋙ cohomologyOverObjectFunctor R U n) j ≫
        cohomologyComparison R F U n =
      (cohomologyOverObjectFunctor R U n).map (colimit.ι F j) :=
  colimit.ι_post F (cohomologyOverObjectFunctor R U n) j

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem cohomologyComparison_naturality
    {F G : I ⥤ SheafOfModules.{m} R} [HasColimit F] [HasColimit G]
    (f : F ⟶ G) (U : C) (n : ℕ)
    [HasColimit (F ⋙ cohomologyOverObjectFunctor R U n)]
    [HasColimit (G ⋙ cohomologyOverObjectFunctor R U n)] :
    cohomologyComparison R F U n ≫ (cohomologyOverObjectFunctor R U n).map (colimMap f) =
      colimMap (Functor.whiskerRight f (cohomologyOverObjectFunctor R U n)) ≫
        cohomologyComparison R G U n := by
  apply colimit.hom_ext
  intro j
  simp only [ι_cohomologyComparison_assoc, ι_colimMap_assoc, Functor.whiskerRight_app,
    ι_cohomologyComparison]
  simpa only [(cohomologyOverObjectFunctor R U n).map_comp] using
    congrArg (fun k : F.obj j ⟶ colimit G ↦ (cohomologyOverObjectFunctor R U n).map k) (ι_colimMap f j)

end Cohomology

end SheafOfModules.FilteredColimitNative

namespace SheafOfModules.FilteredColimitNative.FiniteCech

open CategoryTheory.Cech.FixedTarget

variable {I : Type m} [SmallCategory I] [IsFiltered I]

set_option backward.isDefEq.respectTransparency false in
/-- Finite limits of additive diagrams commute with a filtered colimit, with the comparison
oriented as `colimit.post`. This is proved from mathlib's finite-limit interchange theorem. -/
theorem finite_limit_colimit_post_isIso
    {K : Type w} [SmallCategory K] [FinCategory K]
    (F : I ⥤ K ⥤ AddCommGrpCat.{m}) :
    IsIso (colimit.post F (lim : (K ⥤ AddCommGrpCat.{m}) ⥤ _)) := by
  let e : colimit (F ⋙ lim) ≅ limit (colimit F) :=
    HasColimit.isoOfNatIso (limitFlipIsoCompLim F).symm ≪≫ colimitLimitIso F.flip
  have he : colimit.post F (lim : (K ⥤ AddCommGrpCat.{m}) ⥤ _) = e.hom := by
    apply colimit.hom_ext
    intro i
    apply limit.hom_ext
    intro k
    simp only [e, Iso.trans_hom, Category.assoc, colimit.ι_post_assoc,
      HasColimit.isoOfNatIso_ι_hom_assoc, Iso.symm_hom]
    rw [show colimit.ι (limit F.flip) i ≫ (colimitLimitIso F.flip).hom ≫
        limit.π (colimit F) k =
      (limit.π F.flip k).app i ≫ (colimit.ι F i).app k from
        ι_colimitLimitIso_limit_π F.flip i k]
    simp [limitFlipIsoCompLim, Category.assoc]
  rw [he]
  infer_instance

/-- The finite-limit functor on additive diagrams preserves filtered colimits. The preservation
property is a conclusion, derived from the proved canonical comparison. -/
theorem finite_limit_preservesFilteredColimits
    {K : Type w} [SmallCategory K] [FinCategory K] :
    PreservesColimitsOfShape I (lim : (K ⥤ AddCommGrpCat.{m}) ⥤ _) where
  preservesColimit {F} := by
    letI := finite_limit_colimit_post_isIso F
    exact preservesColimit_of_isIso_post (F := F) (G := lim)

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
variable (family : ι → Over U) [HasIteratedFiberProducts family] [Finite ι]
variable [HasProducts.{w} AddCommGrpCat.{m}]

set_option backward.isDefEq.respectTransparency false in
/-- The finite fixed-target Čech complex of additive presheaves commutes with filtered colimits.
Only the displayed family's iterated fibre products are needed. -/
theorem finite_cochain_preservesFilteredColimits
    {L : Type m} [SmallCategory L] [IsFiltered L] :
    PreservesColimitsOfShape L (CategoryTheory.Cech.Coefficients.cochainFunctor family) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  letI : Finite (familyPower family n).I := by
    change Finite (Fin (n + 1) → ι)
    infer_instance
  letI : Fintype (familyPower family n).I := Fintype.ofFinite _
  let Q : (Cᵒᵖ ⥤ AddCommGrpCat.{m}) ⥤
      (Discrete (familyPower family n).I ⥤ AddCommGrpCat.{m}) :=
    (Functor.whiskeringLeft _ _ _).obj
      (Discrete.functor (fun i : (familyPower family n).I ↦
        op ((familyPower family n).obj i).left))
  letI : PreservesColimitsOfShape L
      (lim : (Discrete (familyPower family n).I ⥤ AddCommGrpCat.{m}) ⥤ _) :=
    finite_limit_preservesFilteredColimits
  apply preservesColimitsOfShape_of_natIso (F := Q ⋙ lim)
  refine NatIso.ofComponents (fun F ↦ (Pi.isoLimit (Q.obj F)).symm) ?_
  intro F G f
  apply Pi.hom_ext
  intro i
  change (lim.map (Q.map f) ≫ (Pi.isoLimit (Q.obj G)).inv) ≫ Pi.π _ i =
    ((Pi.isoLimit (Q.obj F)).inv ≫ Limits.Pi.map (fun j : (familyPower family n).I ↦
      f.app (op ((familyPower family n).obj j).left))) ≫ Pi.π _ i
  simp [Category.assoc, Q]

/-- In particular the canonical Čech comparison, rather than an arbitrarily supplied
isomorphism, is invertible for a filtered diagram of presheaves. -/
theorem finite_cochain_colimit_post_isIso
    {L : Type m} [SmallCategory L] [IsFiltered L]
    (F : L ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{m}) :
    IsIso (colimit.post F (CategoryTheory.Cech.Coefficients.cochainFunctor family)) := by
  letI := finite_cochain_preservesFilteredColimits (L := L) family
  infer_instance

/-- Finite Cech complexes of native module presheaves preserve filtered colimits. -/
theorem presheaf_cech_colimit_post_isIso
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{r})
    {L : Type m} [SmallCategory L] [IsFiltered L]
    (F : L ⥤ PresheafOfModules.{m} R.obj) :
    IsIso (colimit.post F (PresheafOfModules.toPresheaf R.obj ⋙
      CategoryTheory.Cech.Coefficients.cochainFunctor family)) := by
  letI := finite_cochain_preservesFilteredColimits (L := L) family
  infer_instance

end SheafOfModules.FilteredColimitNative.FiniteCech


namespace SheafOfModules.FilteredColimitNative.Sections

open SheafOfModules.CofinalCech.Native
open CategoryTheory.Cech.FixedTarget
open CategoryTheory.Sheaf.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {I : Type m} [SmallCategory I] [IsFiltered I]
variable (D : I ⥤ Cᵒᵖ ⥤ Type m) (c : Cocone D)
variable (hs : ∀ i, Presieve.IsSheaf J (D.obj i)) (ht : Presieve.IsSheaf J c.pt)

/-- The actual comparison from the presheaf colimit to a given sheaf cocone. -/
abbrev comparison := colimit.desc D c

@[simp]
theorem comparison_ι (U : C) (i : I) (x : (D.obj i).obj (op U)) :
    (comparison D c).app (op U) ((colimit.ι D i).app (op U) x) =
      (c.ι.app i).app (op U) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.ι_desc c i) (op U)) x

@[simp]
theorem stage_transition (U : C) {i j : I} (f : i ⟶ j)
    (x : (D.obj i).obj (op U)) :
    (c.ι.app j).app (op U) ((D.map f).app (op U) x) =
      (c.ι.app i).app (op U) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (c.w f) (op U)) x

/-- Finitely many eventual equalities can be witnessed at one stage. -/
theorem eventually_equal_finite {α : Type*} [Finite α]
    (V : α → C) (i : I) (x y : ∀ a, (D.obj i).obj (op (V a)))
    (h : ∀ a, ∃ (j : I) (f : i ⟶ j),
      (D.map f).app (op (V a)) (x a) = (D.map f).app (op (V a)) (y a)) :
    ∃ (j : I) (f : i ⟶ j), ∀ a,
      (D.map f).app (op (V a)) (x a) = (D.map f).app (op (V a)) (y a) := by
  classical
  choose j f hf using h
  obtain ⟨k, g, p, hp⟩ := IsFiltered.wideSpan f
  refine ⟨k, g, fun a ↦ ?_⟩
  rw [← hp a, D.map_comp]
  exact congrArg ((D.map (p a)).app (op (V a))) (hf a)

include hs in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Local equality in a sheaf cocone is detected at a stage on a quasi-compact object. -/
theorem eventually_equal [Presheaf.IsLocallyInjective J (comparison D c)]
    (U : C) (hU : J.QuasiCompactObject U) (i : I)
    (x y : (D.obj i).obj (op U))
    (hxy : (c.ι.app i).app (op U) x = (c.ι.app i).app (op U) y) :
    ∃ (j : I) (f : i ⟶ j),
      (D.map f).app (op U) x = (D.map f).app (op U) y := by
  classical
  let η := comparison D c
  let x' := (colimit.ι D i).app (op U) x
  let y' := (colimit.ι D i).app (op U) y
  have hη : η.app (op U) x' = η.app (op U) y' := by
    simpa only [η, x', y', comparison_ι] using hxy
  let S : J.Cover U :=
    ⟨Presheaf.equalizerSieve (F := colimit D) (X := op U) x' y',
      Presheaf.equalizerSieve_mem J η x' y' hη⟩
  obtain ⟨T, hT, hcover⟩ := hU S
  letI := hT.to_subtype
  have hlocal (t : T) : ∃ (j : I) (f : i ⟶ j),
      (D.map f).app (op t.val.Y) ((D.obj i).map t.val.f.op x) =
        (D.map f).app (op t.val.Y) ((D.obj i).map t.val.f.op y) := by
    have heq := t.val.hf
    change (colimit D).map t.val.f.op x' = (colimit D).map t.val.f.op y' at heq
    have heq' : (colimit.ι D i).app (op t.val.Y) ((D.obj i).map t.val.f.op x) =
        (colimit.ι D i).app (op t.val.Y) ((D.obj i).map t.val.f.op y) := by
      simpa only [x', y', ← NatTrans.naturality_apply] using heq
    exact (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op t.val.Y))
        (colimit.isColimit D)) _ _).mp heq'
  obtain ⟨j, f, hf⟩ := eventually_equal_finite D (fun t : T ↦ t.val.Y) i
    (fun t ↦ (D.obj i).map t.val.f.op x)
    (fun t ↦ (D.obj i).map t.val.f.op y) hlocal
  refine ⟨j, f, ?_⟩
  apply ((hs j).isSheafFor _ hcover).isSeparatedFor.ext
  intro V g hg
  obtain ⟨t⟩ := hg
  simpa only [← NatTrans.naturality_apply] using hf t

include hs ht in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite sieve cofinality proves that the specified comparison is bijective.
All choices below are in a proof of bijectivity; each lift has its prescribed image,
and the stage equalities are synchronized before sheaf gluing. -/
theorem bijective [Presheaf.IsLocallyInjective J (comparison D c)]
    [Presheaf.IsLocallySurjective J (comparison D c)]
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hCov : FiniteSieveSystem J B Cov) {U : C} (hU : U ∈ B) :
    Function.Bijective ((comparison D c).app (op U)) := by
  classical
  constructor
  · intro x y hxy
    obtain ⟨i, a, b, rfl, rfl⟩ := Types.FilteredColimit.jointly_surjective_of_isColimit₂
      (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op U))
        (colimit.isColimit D)) x y
    change (comparison D c).app (op U) ((colimit.ι D i).app (op U) a) =
      (comparison D c).app (op U) ((colimit.ι D i).app (op U) b) at hxy
    rw [comparison_ι, comparison_ι] at hxy
    obtain ⟨j, f, hf⟩ := eventually_equal D c hs U (hCov.quasiCompactObject hU) i a b hxy
    exact (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op U))
        (colimit.isColimit D)) a b).mpr ⟨j, f, hf⟩
  · intro s
    let η := comparison D c
    obtain ⟨cover, hcover, hmem⟩ := hCov.cofinal hU
      (Presheaf.imageSieve η s) (Presheaf.imageSieve_mem J η s)
    letI := hCov.finite hcover
    letI := Fintype.ofFinite cover.toFormalCoproduct.I
    have hlift (a : cover.toFormalCoproduct.I) : ∃ i : I,
        ∃ x : (D.obj i).obj (op (cover.family a).left),
        (c.ι.app i).app (op (cover.family a).left) x =
          c.pt.map (cover.family a).hom.op s := by
      obtain ⟨x, hx⟩ := hmem a
      obtain ⟨i, y, hy⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves ((CategoryTheory.evaluation _ _).obj (op (cover.family a).left))
          (colimit.isColimit D)) x
      refine ⟨i, y, ?_⟩
      rw [← comparison_ι D c (cover.family a).left i y]
      exact (congrArg (η.app (op (cover.family a).left)) hy).trans hx
    choose i x hx using hlift
    obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image i)
    let f : ∀ a : cover.toFormalCoproduct.I, i a ⟶ k :=
      fun a ↦ (hk (Finset.mem_image_of_mem i (Finset.mem_univ a))).some
    let y : ∀ a : cover.toFormalCoproduct.I, (D.obj k).obj (op (cover.family a).left) :=
      fun a ↦ (D.map (f a)).app (op (cover.family a).left) (x a)
    have hy (a : cover.toFormalCoproduct.I) :
        (c.ι.app k).app (op (cover.family a).left) (y a) =
          c.pt.map (cover.family a).hom.op s := by
      dsimp only [y]
      rw [stage_transition, hx]
    let V (ab : cover.toFormalCoproduct.I × cover.toFormalCoproduct.I) :=
      (cover.pairwisePullbackCone ab.1 ab.2).pt
    let p (ab : cover.toFormalCoproduct.I × cover.toFormalCoproduct.I) :
        (D.obj k).obj (op (V ab)) :=
      (D.obj k).map (cover.pairwisePullbackCone ab.1 ab.2).fst.op (y ab.1)
    let q (ab : cover.toFormalCoproduct.I × cover.toFormalCoproduct.I) :
        (D.obj k).obj (op (V ab)) :=
      (D.obj k).map (cover.pairwisePullbackCone ab.1 ab.2).snd.op (y ab.2)
    have heq (ab : cover.toFormalCoproduct.I × cover.toFormalCoproduct.I) :
        ∃ (l : I) (g : k ⟶ l),
        (D.map g).app (op (V ab)) (p ab) = (D.map g).app (op (V ab)) (q ab) := by
      have hqc : J.QuasiCompactObject (V ab) := by
        change J.QuasiCompactObject (cover.intersection 1 ![ab.1, ab.2])
        exact hCov.quasiCompactObject (hCov.intersections_mem hcover 1 ![ab.1, ab.2])
      apply eventually_equal D c hs (V ab) hqc k
      dsimp only [p, q, V]
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hy, hy]
      change c.pt.map (cover.pairwisePullbackCone ab.1 ab.2).fst.op
          (c.pt.map (cover.family ab.1).hom.op s) =
        c.pt.map (cover.pairwisePullbackCone ab.1 ab.2).snd.op
          (c.pt.map (cover.family ab.2).hom.op s)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        (cover.pairwisePullbackCone ab.1 ab.2).condition]
    obtain ⟨l, g, hg⟩ := eventually_equal_finite D V k p q heq
    let z : ∀ a : cover.toFormalCoproduct.I, (D.obj l).obj (op (cover.family a).left) :=
      fun a ↦ (D.map g).app (op (cover.family a).left) (y a)
    have hz : Presieve.Arrows.Compatible (D.obj l) (fun a ↦ (cover.family a).hom) z := by
      intro a b W ga gb hab
      let t : W ⟶ (cover.pairwisePullbackCone a b).pt :=
        (cover.isLimit_pairwisePullbackCone a b).lift (PullbackCone.mk ga gb hab)
      have ha : t ≫ (cover.pairwisePullbackCone a b).fst = ga :=
        (cover.isLimit_pairwisePullbackCone a b).fac _ WalkingCospan.left
      have hb : t ≫ (cover.pairwisePullbackCone a b).snd = gb :=
        (cover.isLimit_pairwisePullbackCone a b).fac _ WalkingCospan.right
      have hrest : (D.obj l).map (cover.pairwisePullbackCone a b).fst.op (z a) =
          (D.obj l).map (cover.pairwisePullbackCone a b).snd.op (z b) := by
        simpa only [z, p, q, ← NatTrans.naturality_apply] using hg (a, b)
      calc
        (D.obj l).map ga.op (z a) =
            (D.obj l).map t.op ((D.obj l).map
              (cover.pairwisePullbackCone a b).fst.op (z a)) := by
          simpa only [← Functor.map_comp_apply, ← op_comp] using
            congrArg (fun k ↦ (D.obj l).map k.op (z a)) ha.symm
        _ = (D.obj l).map t.op ((D.obj l).map
              (cover.pairwisePullbackCone a b).snd.op (z b)) := congrArg _ hrest
        _ = (D.obj l).map gb.op (z b) := by
          simpa only [← Functor.map_comp_apply, ← op_comp] using
            congrArg (fun k ↦ (D.obj l).map k.op (z b)) hb
    obtain ⟨t, ht', _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
      ((hs l).isSheafFor _ (hCov.coveringSieve_mem hcover)) z hz
    refine ⟨(colimit.ι D l).app (op U) t, ?_⟩
    rw [comparison_ι]
    apply (ht.isSheafFor _ (hCov.coveringSieve_mem hcover)).isSeparatedFor.ext
    intro W g' hg'
    obtain ⟨a⟩ := hg'
    have hnat := CategoryTheory.congr_fun ((c.ι.app l).naturality (cover.family a).hom.op) t
    change (c.ι.app l).app (op (cover.family a).left)
        ((D.obj l).map (cover.family a).hom.op t) =
      c.pt.map (cover.family a).hom.op ((c.ι.app l).app (op U) t) at hnat
    rw [← hnat, ht' a]
    dsimp only [z]
    rw [stage_transition, hy]

end SheafOfModules.FilteredColimitNative.Sections


namespace SheafOfModules.FilteredColimitNative

open SheafOfModules.CofinalCech.Native
open CategoryTheory.Sheaf.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{r})
variable [HasSheafify J AddCommGrpCat.{m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable {I : Type m} [SmallCategory I]

/-- Additive forgetting preserves colimits in the original module universe. -/
theorem toSheaf_preservesColimitsOfShape :
    PreservesColimitsOfShape I (toSheaf.{m} R) := by
  let L := PresheafOfModules.sheafification.{m} (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{m} (𝟙 R.obj)
  letI : PreservesColimitsOfShape I (L ⋙ toSheaf.{m} R) :=
    preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf.{m} (𝟙 R.obj)).symm
  constructor
  intro F
  let hc := colimit.isColimit (F ⋙ forget R)
  letI : PreservesColimit ((F ⋙ forget R) ⋙ L) (toSheaf.{m} R) :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves L hc)
      (isColimitOfPreserves (L ⋙ toSheaf.{m} R) hc)
  let e : F ≅ (F ⋙ forget R) ⋙ L :=
    Functor.isoWhiskerLeft F (asIso adj.counit).symm
  exact preservesColimit_of_iso_diagram (toSheaf.{m} R) e.symm

/-- Exactness of native filtered module-sheaf colimits. -/
theorem hasExactFilteredColimitsOfShape [IsFiltered I] :
    HasExactColimitsOfShape I (SheafOfModules.{m} R) := by
  letI := toSheaf_preservesColimitsOfShape (I := I) R
  exact HasExactColimitsOfShape.domain_of_functor I (toSheaf.{m} R)

section Sections

variable [IsFiltered I] (F : I ⥤ SheafOfModules.{m} R)

/-- The presheaf-to-sheaf comparison after forgetting module structure is locally bijective. -/
theorem additiveComparison_locallyBijective :
    let P := F ⋙ toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{m}
    let c := (sheafToPresheaf J AddCommGrpCat.{m}).mapCocone
      ((toSheaf R).mapCocone (colimit.cocone F))
    Presheaf.IsLocallyInjective J (colimit.desc P c) ∧
      Presheaf.IsLocallySurjective J (colimit.desc P c) := by
  letI := toSheaf_preservesColimitsOfShape (I := I) R
  let P := F ⋙ toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{m}
  let c := (sheafToPresheaf J AddCommGrpCat.{m}).mapCocone
    ((toSheaf R).mapCocone (colimit.cocone F))
  let d := Sheaf.sheafifyCocone (F := F ⋙ toSheaf R) (colimit.cocone P)
  let hd := Sheaf.isColimitSheafifyCocone (F := F ⋙ toSheaf R)
    (colimit.cocone P) (colimit.isColimit P)
  let hc := isColimitOfPreserves (toSheaf R) (colimit.isColimit F)
  let e := hd.coconePointUniqueUpToIso hc
  have hη : colimit.desc P c = toSheafify J (colimit P) ≫ e.hom.hom := by
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_desc]
    have hi : (d.ι.app i).hom ≫ e.hom.hom = ((toSheaf R).map (colimit.ι F i)).hom :=
      congrArg (fun f ↦ f.hom) (hd.comp_coconePointUniqueUpToIso_hom hc i)
    rw [Sheaf.sheafifyCocone_ι_app_val] at hi
    exact hi.symm.trans (Category.assoc _ _ _)
  change Presheaf.IsLocallyInjective J (colimit.desc P c) ∧
    Presheaf.IsLocallySurjective J (colimit.desc P c)
  rw [hη]
  letI : IsIso e.hom.hom := by
    change IsIso ((sheafToPresheaf J AddCommGrpCat.{m}).map e.hom)
    infer_instance
  have he (X : Cᵒᵖ) : Function.Bijective (e.hom.hom.app X) := by
    rw [bijective_iff_isIso_ofHom]
    change IsIso ((_root_.CategoryTheory.forget AddCommGrpCat.{m}).map
      (((CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat.{m}).obj X).map
        ((sheafToPresheaf J AddCommGrpCat.{m}).map e.hom)))
    infer_instance
  constructor
  · constructor
    intro X x y hxy
    apply Presheaf.equalizerSieve_mem J (toSheafify J (colimit P)) x y
    exact (he X).1 hxy
  · constructor
    intro U s
    obtain ⟨t, ht⟩ := (he (op U)).2 s
    apply J.superset_covering _ (Presheaf.imageSieve_mem J (toSheafify J (colimit P)) t)
    rintro V f ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change e.hom.hom.app (op V) ((toSheafify J (colimit P)).app (op V) x) =
      c.pt.map f.op s
    rw [hx]
    have hnat : e.hom.hom.app (op V) ((sheafify J (colimit P)).map f.op t) =
        c.pt.map f.op (e.hom.hom.app (op U) t) :=
      CategoryTheory.congr_fun (e.hom.hom.naturality f.op) t
    exact hnat.trans (congrArg (fun z ↦ c.pt.map f.op z) ht)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite sieve-cofinal covers give the actual native module sections comparison. -/
theorem sectionsComparison_isIso
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hCov : FiniteSieveSystem J B Cov) {U : C} (hU : U ∈ B) :
    IsIso (sectionsComparison R F U) := by
  let P := F ⋙ toSheaf R ⋙ sheafToPresheaf J AddCommGrpCat.{m}
  let H := (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{m} (Type m)).obj
    (_root_.CategoryTheory.forget AddCommGrpCat.{m})
  let c := (sheafToPresheaf J AddCommGrpCat.{m}).mapCocone
    ((toSheaf R).mapCocone (colimit.cocone F))
  let D := P ⋙ H
  let d : Cocone D := H.mapCocone c
  let η := colimit.desc P c
  let b := colimit.post P H
  have hcomp : Sections.comparison D d = b ≫ H.map η := by
    apply colimit.hom_ext
    intro i
    dsimp only [Sections.comparison, b, η]
    rw [colimit.ι_desc, colimit.ι_post_assoc, ← H.map_comp, colimit.ι_desc]
    rfl
  letI := (additiveComparison_locallyBijective R F).1
  letI := (additiveComparison_locallyBijective R F).2
  haveI : Presheaf.IsLocallyInjective J (H.map η) :=
    inferInstanceAs (Presheaf.IsLocallyInjective J
      (Functor.whiskerRight η (_root_.CategoryTheory.forget AddCommGrpCat.{m})))
  haveI : Presheaf.IsLocallySurjective J (H.map η) :=
    inferInstanceAs (Presheaf.IsLocallySurjective J
      (Functor.whiskerRight η (_root_.CategoryTheory.forget AddCommGrpCat.{m})))
  haveI : Presheaf.IsLocallyInjective J (Sections.comparison D d) := by
    rw [hcomp]
    infer_instance
  haveI : Presheaf.IsLocallySurjective J (Sections.comparison D d) := by
    rw [hcomp]
    infer_instance
  have hD (i : I) : Presieve.IsSheaf J (D.obj i) :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      ((sheafCompose J (_root_.CategoryTheory.forget AddCommGrpCat.{m})).obj
        ((toSheaf R).obj (F.obj i))).property
  have hd : Presieve.IsSheaf J d.pt :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      ((sheafCompose J (_root_.CategoryTheory.forget AddCommGrpCat.{m})).obj
        ((toSheaf R).obj (colimit F))).property
  let E := (CategoryTheory.evaluation Cᵒᵖ (Type m)).obj (op U)
  haveI : IsIso ((Sections.comparison D d).app (op U)) :=
    (isIso_iff_bijective _).2 (Sections.bijective D d hD hd hCov hU)
  have hdesc : (isColimitOfPreserves E (colimit.isColimit D)).desc (E.mapCocone d) =
      (Sections.comparison D d).app (op U) := by
    apply (isColimitOfPreserves E (colimit.isColimit D)).hom_ext
    intro i
    change (colimit.ι D i).app (op U) ≫
        (isColimitOfPreserves E (colimit.isColimit D)).desc (E.mapCocone d) =
      (colimit.ι D i).app (op U) ≫ (colimit.desc D d).app (op U)
    have hfac := (isColimitOfPreserves E (colimit.isColimit D)).fac (E.mapCocone d) i
    change (colimit.ι D i).app (op U) ≫
      (isColimitOfPreserves E (colimit.isColimit D)).desc (E.mapCocone d) =
      (d.ι.app i).app (op U) at hfac
    exact hfac.trans (NatTrans.congr_app (colimit.ι_desc d i) (op U)).symm
  haveI : IsIso ((isColimitOfPreserves E (colimit.isColimit D)).desc (E.mapCocone d)) := by
    rw [hdesc]
    infer_instance
  have hc : IsColimit (E.mapCocone d) :=
    (isColimitOfPreserves E (colimit.isColimit D)).ofPointIso
  let G := _root_.CategoryTheory.forget (ModuleCat.{m} (R.obj.obj (op U)))
  have hc' : IsColimit (G.mapCocone ((evaluation R (op U)).mapCocone (colimit.cocone F))) := hc
  letI : PreservesColimitsOfShape I G :=
    show PreservesColimitsOfShape I
      (forget₂ (ModuleCat.{m} (R.obj.obj (op U))) AddCommGrpCat.{m} ⋙
        _root_.CategoryTheory.forget AddCommGrpCat.{m}) from inferInstance
  let hsource := isColimitOfPreserves G (colimit.isColimit (F ⋙ evaluation R (op U)))
  let e := hsource.coconePointUniqueUpToIso hc'
  have he : G.map (sectionsComparison R F U) = e.hom := by
    apply hsource.hom_ext
    intro i
    change G.map (colimit.ι (F ⋙ evaluation R (op U)) i) ≫
      G.map (sectionsComparison R F U) = _
    rw [← G.map_comp, ι_sectionsComparison]
    exact (hsource.comp_coconePointUniqueUpToIso_hom hc' i).symm
  haveI : IsIso (G.map (sectionsComparison R F U)) := by rw [he]; infer_instance
  exact isIso_of_reflects_iso _ G

end Sections

end SheafOfModules.FilteredColimitNative


namespace SheafOfModules.FilteredColimitNative

open CategoryTheory.Cech.FixedTarget
open CategoryTheory.Sheaf.Cech.FixedTarget
open SheafOfModules.CofinalCech.Native

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{r})
variable [HasSheafify J AddCommGrpCat.{m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable {I : Type m} [SmallCategory I] [IsFiltered I]
variable {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}

/-- In particular the sections comparison is invertible on every selected iterated intersection. -/
theorem sectionsComparison_intersection_isIso
    (hCov : FiniteSieveSystem J B Cov) {U : C} {cover : Cover.{0} U}
    (hcover : cover ∈ Cov U) (F : I ⥤ SheafOfModules.{m} R) (n : ℕ) (j : cover.index n) :
    IsIso (sectionsComparison R F (cover.intersection n j)) :=
  sectionsComparison_isIso R F hCov (hCov.intersections_mem hcover n j)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison uses the actual module-sheaf colimit at every selected intersection. -/
theorem cechComparison_isIso
    (hCov : FiniteSieveSystem J B Cov) {U : C} {cover : Cover.{0} U}
    (hcover : cover ∈ Cov U) (F : I ⥤ SheafOfModules.{m} R) :
    IsIso (cechComparison R cover.family F) := by
  let P := forget R
  let Q := PresheafOfModules.toPresheaf.{m} R.obj ⋙
    CategoryTheory.Cech.Coefficients.cochainFunctor.{m} cover.family
  let a := colimit.post F P
  have ha (V : C) (hV : V ∈ B) :
      IsIso ((PresheafOfModules.evaluation R.obj (op V)).map a) := by
    haveI := sectionsComparison_isIso R F hCov hV
    have h : IsIso (colimit.post F (P ⋙ PresheafOfModules.evaluation R.obj (op V))) :=
      inferInstanceAs (IsIso (sectionsComparison R F V))
    have hcomp : IsIso
        (colimit.post (F ⋙ P) (PresheafOfModules.evaluation R.obj (op V)) ≫
          (PresheafOfModules.evaluation R.obj (op V)).map a) := by
      dsimp only [a]
      rw [colimit.post_post]
      exact h
    exact (isIso_comp_left_iff
      (colimit.post (F ⋙ P) (PresheafOfModules.evaluation R.obj (op V))) _).mp hcomp
  haveI : ∀ n, IsIso ((Q.map a).f n) := by
    intro n
    haveI : ∀ j : (familyPower cover.family n).I,
        IsIso (((PresheafOfModules.toPresheaf R.obj).map a).app
          (op ((familyPower cover.family n).obj j).left)) := by
      intro j
      haveI := ha (cover.intersection n j) (hCov.intersections_mem hcover n j)
      change IsIso ((forget₂
        (_root_.ModuleCat (R.obj.obj (op (cover.intersection n j)))) AddCommGrpCat).map
          ((PresheafOfModules.evaluation R.obj (op (cover.intersection n j))).map a))
      infer_instance
    change IsIso (Limits.Pi.map (fun j : (familyPower cover.family n).I ↦
      ((PresheafOfModules.toPresheaf R.obj).map a).app
        (op ((familyPower cover.family n).obj j).left)))
    infer_instance
  have hmap : IsIso (Q.map a) := HomologicalComplex.Hom.isIso_of_components _
  letI := hCov.finite hcover
  have hpost : IsIso (colimit.post (F ⋙ P) Q) :=
    FiniteCech.presheaf_cech_colimit_post_isIso cover.family R (F ⋙ P)
  change IsIso (colimit.post F (P ⋙ Q))
  rw [← colimit.post_post]
  exact IsIso.comp_isIso' hpost hmap

/-- Filtered colimits of injective native module sheaves are Cech-acyclic on the finite system. -/
theorem isAcyclic_colimit_of_injective [UnivLE.{max v r, m}]
    (hCov : FiniteSieveSystem J B Cov)
    (F : I ⥤ SheafOfModules.{m} R) (hF : ∀ i, Injective (F.obj i)) :
    SheafOfModules.CofinalCech.Native.IsAcyclic R (colimit F) B Cov where
  toFiniteSieveSystem := hCov
  isZero_cohomology := by
    intro U cover hcover n hn
    let D := F ⋙ cechFunctor R cover.family
    let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{m} (ComplexShape.up ℕ) n
    have hzero : IsZero (colimit (D ⋙ H)) := by
      rw [IsZero.iff_id_eq_zero]
      apply colimit.hom_ext
      intro i
      letI := hF i
      letI := hCov.finite hcover
      exact (SheafOfModules.CofinalCech.Native.isZero_cohomology_of_injective
        R cover (F.obj i) n hn).eq_of_src _ _
    letI := cechComparison_isIso R hCov hcover F
    exact hzero.of_iso (HomologicalComplex.homologyColimitIso D n ≪≫
      H.mapIso (asIso (cechComparison R cover.family F))).symm

variable [HasInjectiveResolutions (SheafOfModules.{m} R)]

/-- Native ordinary object cohomology of the filtered colimit of injectives vanishes. -/
theorem isZero_cohomologyOverObject_colimit_of_injective [UnivLE.{max v r, m}]
    (hCov : FiniteSieveSystem J B Cov)
    (F : I ⥤ SheafOfModules.{m} R) (hF : ∀ i, Injective (F.obj i))
    {U : C} (hU : U ∈ B) (n : ℕ) (hn : 0 < n) :
    IsZero (cohomologyOverObject R (colimit F) U n) :=
  SheafOfModules.CofinalCech.Native.isZero_cohomologyOverObject R
    (isAcyclic_colimit_of_injective R hCov F hF) hU hn

/-- Degree zero is the sections comparison transported by the canonical derived-zero iso. -/
theorem cohomologyComparison_zero_isIso
    (hCov : FiniteSieveSystem J B Cov) (F : I ⥤ SheafOfModules.{m} R)
    {U : C} (hU : U ∈ B) : IsIso (cohomologyComparison R F U 0) := by
  letI := sectionsComparison_isIso R F hCov hU
  letI : PreservesColimit F (evaluation R (op U)) :=
    preservesColimit_of_isIso_post (F := F) (G := evaluation R (op U))
  letI : PreservesColimit F (cohomologyOverObjectFunctor R U 0) :=
    preservesColimit_of_natIso F (cohomologyOverObjectFunctorZeroIso R U).symm
  infer_instance

end SheafOfModules.FilteredColimitNative


namespace SheafOfModules.FilteredColimitNative.DiagramInjectives

set_option backward.isDefEq.respectTransparency false

variable {A : Type a} [Category.{b} A] [Abelian A]
variable {I : Type m} [SmallCategory I] [HasProducts.{m} A]

/-- The explicit product of cofree diagrams, indexed by arrows out of each object. -/
def cofree (Q : I → A) : I ⥤ A where
  obj i := ∏ᶜ (fun t : Σ j : I, i ⟶ j ↦ Q t.1)
  map {i j} f := Pi.lift (fun t : Σ k : I, j ⟶ k ↦
    Pi.π (fun s : Σ k : I, i ⟶ k ↦ Q s.1) ⟨t.1, f ≫ t.2⟩)
  map_id i := by
    apply Pi.hom_ext
    intro t
    simp only [Category.id_comp, Pi.lift_π, Category.id_comp]
    congr 1
    exact (congrArg (fun f : i ⟶ t.1 ↦ (⟨t.1, f⟩ : Σ j : I, i ⟶ j))
      (Category.id_comp t.2)).trans (Sigma.eta t)
  map_comp f g := by
    apply Pi.hom_ext
    intro t
    simp only [Category.assoc, Pi.lift_π]
    congr 2
    exact Category.assoc _ _ _

/-- The embedding has the prescribed component for each transition of the input diagram. -/
def embedding (F : I ⥤ A) (Q : I → A) (e : ∀ i, F.obj i ⟶ Q i) : F ⟶ cofree Q where
  app i := Pi.lift (fun t : Σ j : I, i ⟶ j ↦ F.map t.2 ≫ e t.1)
  naturality i j f := by
    apply Pi.hom_ext
    intro t
    simp [cofree, F.map_comp, Category.assoc]

/-- The identity-arrow component detects monicity of the cofree embedding. -/
theorem embedding_mono (F : I ⥤ A) (Q : I → A) (e : ∀ i, F.obj i ⟶ Q i)
    [∀ i, Mono (e i)] : Mono (embedding F Q e) := by
  haveI : ∀ i, Mono ((embedding F Q e).app i) := by
    intro i
    have h : (embedding F Q e).app i ≫ Pi.π (fun s : Σ j : I, i ⟶ j ↦ Q s.1) ⟨i, 𝟙 i⟩ = e i := by
      simp [embedding]
    haveI : Mono ((embedding F Q e).app i ≫ Pi.π (fun s : Σ j : I, i ⟶ j ↦ Q s.1) ⟨i, 𝟙 i⟩) := by
      rw [h]
      infer_instance
    exact mono_of_mono _ (Pi.π (fun s : Σ j : I, i ⟶ j ↦ Q s.1) ⟨i, 𝟙 i⟩)
  exact NatTrans.mono_of_mono_app _

/-- Each cofree diagram is injective when its specified factors are injective. -/
theorem cofree_injective (Q : I → A) [∀ i, Injective (Q i)] : Injective (cofree Q) := by
  refine ⟨fun {X Y} g f _ ↦ ?_⟩
  let t (j : I) : Y.obj j ⟶ Q j :=
    Injective.factorThru (g.app j ≫ Pi.π (fun s : Σ k : I, j ⟶ k ↦ Q s.1) ⟨j, 𝟙 j⟩) (f.app j)
  let l : Y ⟶ cofree Q :=
    { app := fun i ↦ Pi.lift (fun s : Σ j : I, i ⟶ j ↦ Y.map s.2 ≫ t s.1)
      naturality := by
        intro i j a
        apply Pi.hom_ext
        intro s
        simp [cofree, Y.map_comp, Category.assoc] }
  refine ⟨l, ?_⟩
  apply NatTrans.ext
  funext i
  apply Pi.hom_ext
  rintro ⟨j, a⟩
  dsimp only [NatTrans.comp_app, l]
  rw [Category.assoc, Pi.lift_π, ← Category.assoc, ← f.naturality, Category.assoc]
  dsimp only [t]
  rw [Injective.comp_factorThru]
  have h := congrArg (fun z ↦ z ≫ Pi.π
    (fun s : Σ k : I, j ⟶ k ↦ Q s.1) ⟨j, 𝟙 j⟩) (g.naturality a)
  have hnat : X.map a ≫ g.app j ≫ Pi.π
      (fun s : Σ k : I, j ⟶ k ↦ Q s.1) ⟨j, 𝟙 j⟩ =
      g.app i ≫ Pi.π (fun s : Σ k : I, i ⟶ k ↦ Q s.1) ⟨j, a ≫ 𝟙 j⟩ := by
    simpa only [cofree, Category.assoc, Pi.lift_π] using h
  let p : (i ⟶ j) → ((cofree Q).obj i ⟶ Q j) := fun a' ↦ by
    change (∏ᶜ (fun s : Σ k : I, i ⟶ k ↦ Q s.1)) ⟶ Q j
    exact Pi.π (fun s : Σ k : I, i ⟶ k ↦ Q s.1) ⟨j, a'⟩
  have hp : p (a ≫ 𝟙 j) = p a := congrArg p (Category.comp_id a)
  exact hnat.trans (congrArg (fun k : (cofree Q).obj i ⟶ Q j ↦ g.app i ≫ k) hp)

/-- Values of a cofree injective diagram are injective products. -/
theorem cofree_obj_injective (Q : I → A) [∀ j, Injective (Q j)] (i : I) :
    Injective ((cofree Q).obj i) := by
  refine ⟨fun {X Y} g f _ ↦ ?_⟩
  refine ⟨Pi.lift (fun s : Σ j : I, i ⟶ j ↦
    Injective.factorThru (g ≫ Pi.π (fun t : Σ j : I, i ⟶ j ↦ Q t.1) s) f), ?_⟩
  apply Pi.hom_ext
  intro s
  simp [Category.assoc]

variable [HasInjectiveResolutions A]

/-- Small diagrams admit injective presentations using only the original carrier-size products. -/
theorem enoughInjectives : EnoughInjectives (I ⥤ A) where
  presentation F := by
    let Q (i : I) := (injectiveResolution (F.obj i)).cocomplex.X 0
    let e (i : I) : F.obj i ⟶ Q i := (injectiveResolution (F.obj i)).ι.f 0
    letI : ∀ i, Injective (Q i) := fun i ↦ (injectiveResolution (F.obj i)).injective 0
    letI : ∀ i, Mono (e i) := fun i ↦ inferInstanceAs
      (Mono ((injectiveResolution (F.obj i)).ι.f 0))
    exact ⟨{ J := cofree Q
             f := embedding F Q e
             injective := cofree_injective Q
             mono := embedding_mono F Q e }⟩

/-- Evaluation of an injective diagram is injective. It is a retract of the explicit
cofree product of injective values, so no scalar-forgetting injectivity assertion is used. -/
theorem injective_obj (F : I ⥤ A) [Injective F] (i : I) : Injective (F.obj i) := by
  let Q (j : I) := (injectiveResolution (F.obj j)).cocomplex.X 0
  let e (j : I) : F.obj j ⟶ Q j := (injectiveResolution (F.obj j)).ι.f 0
  letI : ∀ j, Injective (Q j) := fun j ↦ (injectiveResolution (F.obj j)).injective 0
  letI : ∀ j, Mono (e j) := fun j ↦ inferInstanceAs
    (Mono ((injectiveResolution (F.obj j)).ι.f 0))
  letI := embedding_mono F Q e
  let r := Injective.factorThru (𝟙 F) (embedding F Q e)
  letI := cofree_obj_injective Q i
  exact (Retract.mk ((embedding F Q e).app i) (r.app i)
    (by simpa only [NatTrans.comp_app, NatTrans.id_app] using
      congrArg (fun k : F ⟶ F ↦ k.app i) (Injective.comp_factorThru (𝟙 F) (embedding F Q e)))).injective

end SheafOfModules.FilteredColimitNative.DiagramInjectives


namespace SheafOfModules.FilteredColimitNative.DerivedComparison

set_option backward.isDefEq.respectTransparency false

variable {A : Type a} [Category.{b} A] [Abelian A]
variable {I : Type m} [SmallCategory I]

/-- Transpose a complex of diagrams into the actual diagram of complexes. -/
def stages (P : CochainComplex (I ⥤ A) ℕ) : I ⥤ CochainComplex A ℕ where
  obj i :=
    { X := fun n ↦ (P.X n).obj i
      d := fun n k ↦ (P.d n k).app i
      shape := fun n k h ↦ by simpa using congrArg (fun f ↦ f.app i) (P.shape n k h)
      d_comp_d' := fun n k l _ _ ↦ by
        simpa only [NatTrans.comp_app, NatTrans.app_zero] using
          congrArg (fun f ↦ f.app i) (P.d_comp_d n k l) }
  map {i j} f :=
    { f := fun n ↦ (P.X n).map f
      comm' := fun n k _ ↦ (P.d n k).naturality f }
  map_id i := by ext n; exact (P.X n).map_id i
  map_comp f g := by ext n; exact (P.X n).map_comp f g

variable [HasColimitsOfShape I A]

/-- The canonical stage-to-colimit complex maps have the original colimit injections in every degree. -/
def cocone (P : CochainComplex (I ⥤ A) ℕ) : Cocone (stages P) where
  pt := ((colim : (I ⥤ A) ⥤ A).mapHomologicalComplex (ComplexShape.up ℕ)).obj P
  ι :=
    { app := fun i ↦
        { f := fun n ↦ colimit.ι (P.X n) i
          comm' := fun n k _ ↦ by
            exact colimit.ι_map (P.d n k) i }
      naturality := fun i j f ↦ by
        ext n
        change (P.X n).map f ≫ colimit.ι (P.X n) j = colimit.ι (P.X n) i ≫ 𝟙 _
        simpa only [Category.comp_id] using colimit.w (P.X n) f }

variable {D : Type*} [Category D] [Abelian D]
variable (E : A ⥤ D) [E.Additive]

/-- A complex cocone is colimiting after evaluation if every degree of `E` preserves the
original diagram colimit. This uses the canonical stage-to-colimit maps. -/
def mappedCocone_isColimit (P : CochainComplex (I ⥤ A) ℕ)
    (hE : ∀ n, PreservesColimit (P.X n) E) :
    IsColimit ((E.mapHomologicalComplex (ComplexShape.up ℕ)).mapCocone (cocone P)) := by
  apply HomologicalComplex.isColimitOfEval
  intro n
  letI := hE n
  change IsColimit (E.mapCocone (colimit.cocone (P.X n)))
  exact isColimitOfPreserves E (colimit.isColimit (P.X n))

variable [HasProducts.{m} A] [HasInjectiveResolutions A]
variable [HasExactColimitsOfShape I A]

/-- The exact evaluation of an injective diagram resolution is an injective resolution of
the actual stage. -/
def stageResolution {F : I ⥤ A} (P : InjectiveResolution F) (i : I) :
    InjectiveResolution (F.obj i) where
  cocomplex := (stages P.cocomplex).obj i
  ι :=
    (HomologicalComplex.singleMapHomologicalComplex
      ((CategoryTheory.evaluation I A).obj i) (ComplexShape.up ℕ) 0).inv.app F ≫
      (((CategoryTheory.evaluation I A).obj i).mapHomologicalComplex
        (ComplexShape.up ℕ)).map P.ι
  injective n := DiagramInjectives.injective_obj (P.cocomplex.X n) i
  quasiIso := by
    infer_instance

/-- The evaluated resolution has exactly the original stage augmentation. -/
@[simp]
theorem stageResolution_ι_f_zero {F : I ⥤ A} (P : InjectiveResolution F) (i : I) :
    (stageResolution P i).ι.f 0 = (P.ι.f 0).app i := by
  change 𝟙 _ ≫ (P.ι.f 0).app i = (P.ι.f 0).app i
  exact Category.id_comp _

/-- The canonical filtered comparison for ordinary derived functors. The proof uses a
resolution of the diagram, exact colimits, and the cycle-sequence dimension-shift theorem
`quasiIso_map_of_termwise_acyclic`. The final equality is checked on every colimit injection. -/
theorem colimit_post_isIso [HasColimitsOfShape I D] [HasExactColimitsOfShape I D]
    [PreservesFiniteLimits E]
    (hE : PreservesColimitsOfShape I E)
    (hacyclic : ∀ G : I ⥤ A, (∀ i, Injective (G.obj i)) →
      ∀ n : ℕ, IsZero ((E.rightDerived (n + 1)).obj (colimit G)))
    (F : I ⥤ A) (n : ℕ) : IsIso (colimit.post F (E.rightDerived n)) := by
  letI := hE
  letI := DiagramInjectives.enoughInjectives (A := A) (I := I)
  letI : HasInjectiveResolutions (I ⥤ A) := inferInstance
  let P := injectiveResolution F
  let L : (I ⥤ A) ⥤ A := colim
  let K := (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj P.cocomplex
  let T := injectiveResolution (colimit F)
  let φ : K ⟶ T.cocomplex :=
    CategoryTheory.Functor.RightDerived.precompExactResolutionMap L F
  have hφ : L.map (P.ι.f 0) ≫ φ.f 0 = T.ι.f 0 := by
    dsimp only [φ, CategoryTheory.Functor.RightDerived.precompExactResolutionMap]
    rw [CochainComplex.mkHom_f_0]
    exact Injective.comp_factorThru (T.ι.f 0) (L.map (P.ι.f 0))
  let α : (CochainComplex.single₀ A).obj (colimit F) ⟶ K :=
    (HomologicalComplex.singleMapHomologicalComplex L (ComplexShape.up ℕ) 0).inv.app F ≫
      (L.mapHomologicalComplex (ComplexShape.up ℕ)).map P.ι
  haveI : QuasiIso α := by dsimp only [α]; infer_instance
  have hαφ : α ≫ φ = T.ι := by
    apply HomologicalComplex.from_single_hom_ext
    change (𝟙 _ ≫ L.map (P.ι.f 0)) ≫ φ.f 0 = T.ι.f 0
    simpa only [Category.id_comp] using hφ
  haveI : QuasiIso (α ≫ φ) := by rw [hαφ]; infer_instance
  haveI : QuasiIso φ := quasiIso_of_comp_left α φ
  haveI : QuasiIso ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) :=
    E.quasiIso_map_of_termwise_acyclic φ
      (fun q k ↦ hacyclic (P.cocomplex.X q)
        (fun i ↦ DiagramInjectives.injective_obj _ i) k)
      (fun q k ↦ E.isZero_rightDerived_obj_injective_succ k _)
  let H := HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n
  let V := stages P.cocomplex ⋙ E.mapHomologicalComplex (ComplexShape.up ℕ)
  let c := (E.mapHomologicalComplex (ComplexShape.up ℕ)).mapCocone (cocone P.cocomplex)
  have hc : IsColimit c := mappedCocone_isColimit E P.cocomplex (fun _ ↦ inferInstance)
  let e : F ⋙ E.rightDerived n ≅ V ⋙ H :=
    NatIso.ofComponents (fun i ↦ (stageResolution P i).isoRightDerivedObj E n) (by
      intro i j f
      exact InjectiveResolution.isoRightDerivedObj_hom_naturality (F.map f)
        (stageResolution P i) (stageResolution P j) ((stages P.cocomplex).map f)
        (by
          change (stageResolution P i).ι.f 0 ≫ (P.cocomplex.X 0).map f =
            F.map f ≫ (stageResolution P j).ι.f 0
          rw [stageResolution_ι_f_zero, stageResolution_ι_f_zero]
          exact ((P.ι.f 0).naturality f).symm) E n)
  let l : colimit (F ⋙ E.rightDerived n) ⟶ H.obj ((E.mapHomologicalComplex
      (ComplexShape.up ℕ)).obj K) :=
    colimit.desc _ { pt := _, ι := e.hom ≫ (H.mapCocone c).ι }
  have hl : IsIso l := by
    let d := H.mapCocone c
    let hd := isColimitOfPreserves H hc
    have hl' : l = (HasColimit.isoOfNatIso e).hom ≫
        ((colimit.isColimit (V ⋙ H)).coconePointUniqueUpToIso hd).hom := by
      apply colimit.hom_ext
      intro i
      simp [l]
    rw [hl']
    infer_instance
  have heq : colimit.post F (E.rightDerived n) =
      l ≫ H.map ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) ≫
        (T.isoRightDerivedObj E n).inv := by
    apply colimit.hom_ext
    intro i
    dsimp only [l]
    rw [colimit.ι_post, colimit.ι_desc_assoc]
    let ψ := (cocone P.cocomplex).ι.app i ≫ φ
    have hψ : (stageResolution P i).ι.f 0 ≫ ψ.f 0 =
        colimit.ι F i ≫ T.ι.f 0 := by
      dsimp only [ψ]
      change (stageResolution P i).ι.f 0 ≫
        (colimit.ι (P.cocomplex.X 0) i ≫ φ.f 0) = _
      rw [← Category.assoc]
      have h := colimit.ι_map (P.ι.f 0) i
      have h' : (stageResolution P i).ι.f 0 ≫ colimit.ι (P.cocomplex.X 0) i =
          colimit.ι F i ≫ L.map (P.ι.f 0) := by
        rw [stageResolution_ι_f_zero]
        exact h.symm
      rw [h', Category.assoc, hφ]
    have hnat := InjectiveResolution.isoRightDerivedObj_hom_naturality
      (colimit.ι F i) (stageResolution P i) T ψ hψ E n
    apply (cancel_mono (T.isoRightDerivedObj E n).hom).1
    rw [hnat]
    simp [l, ψ, c, e, V, H, Functor.map_comp, Category.assoc,
      HomologicalComplex.homologyMap_comp]
  rw [heq]
  letI := hl
  change IsIso (l ≫ HomologicalComplex.homologyMap
    ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) n ≫
      (T.isoRightDerivedObj E n).inv)
  infer_instance

end SheafOfModules.FilteredColimitNative.DerivedComparison


namespace SheafOfModules.FilteredColimitNative

open SheafOfModules.CofinalCech.Native
open CategoryTheory.Sheaf.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{r})
variable [HasSheafify J AddCommGrpCat.{m}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [HasInjectiveResolutions (SheafOfModules.{m} R)]
variable [UnivLE.{max v r, m}]
variable {I : Type m} [SmallCategory I] [IsFiltered I]

/-- All nonnegative degrees of the canonical native filtered-colimit comparison are invertible.
Only arrows and ring carriers are bounded by the module universe; site objects and slices
may have larger universes. The proof applies the resolution-level dimension shift above. -/
theorem cohomologyComparison_isIso
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hCov : FiniteSieveSystem J B Cov) (F : I ⥤ SheafOfModules.{m} R)
    {U : C} (hU : U ∈ B) (n : ℕ) : IsIso (cohomologyComparison R F U n) := by
  let E := evaluation R (op U)
  letI := hasExactFilteredColimitsOfShape (I := I) R
  letI : HasExactColimitsOfShape I (ModuleCat.{m} (R.obj.obj (op U))) :=
    HasExactColimitsOfShape.domain_of_functor I
      (forget₂ (ModuleCat.{m} (R.obj.obj (op U))) AddCommGrpCat.{m})
  have hE : PreservesColimitsOfShape I E := ⟨fun {G} ↦ by
    letI := sectionsComparison_isIso R G hCov hU
    exact preservesColimit_of_isIso_post (F := G) (G := E)⟩
  exact DerivedComparison.colimit_post_isIso E hE
    (fun G hG n ↦ isZero_cohomologyOverObject_colimit_of_injective R hCov G hG
      hU (n + 1) (Nat.zero_lt_succ n)) F n

/-- Positive-degree specialization of the same specified canonical comparison. -/
theorem cohomologyComparison_succ_isIso
    {B : Set C} {Cov : ∀ U : C, Set (Cover.{0} U)}
    (hCov : FiniteSieveSystem J B Cov) (F : I ⥤ SheafOfModules.{m} R)
    {U : C} (hU : U ∈ B) (n : ℕ) : IsIso (cohomologyComparison R F U (n + 1)) :=
  cohomologyComparison_isIso R hCov F hU (n + 1)

end SheafOfModules.FilteredColimitNative


namespace CategoryTheory.Sheaf.ConstantModule.Carrier

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (Λ : Type r) [Ring Λ]
variable [HasWeakSheafify J RingCat.{r}] [J.WEqualsLocallyBijective RingCat.{r}]
variable [HasSheafify J AddCommGrpCat.{m}] [J.WEqualsLocallyBijective AddCommGrpCat.{m}]
variable [J.HasSheafCompose (forget₂ (ModuleCat.{m} Λ) AddCommGrpCat.{m})]
variable [HasInjectiveResolutions (Sheaf J (ModuleCat.{m} Λ))]
variable [HasInjectiveResolutions (SheafOfModules.{m} (ringSheaf J Λ))]
variable {I : Type i} [Category.{vi} I]

/-- The original Λ-valued derived evaluation has its own specified `colimit.post`. -/
abbrev cohomologyColimitComparison
    (F : I ⥤ Sheaf J (ModuleCat.{m} Λ)) [HasColimit F] (U : C) (n : ℕ)
    [HasColimit (F ⋙ (fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n)] :
    colimit (F ⋙ (fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n) ⟶
      ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n).obj (colimit F) :=
  colimit.post F ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n)

@[reassoc (attr := simp)]
theorem ι_cohomologyColimitComparison
    (F : I ⥤ Sheaf J (ModuleCat.{m} Λ)) [HasColimit F] (U : C) (n : ℕ)
    [HasColimit (F ⋙ (fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n)] (j : I) :
    colimit.ι (F ⋙ (fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n) j ≫
        cohomologyColimitComparison J Λ F U n =
      ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n).map (colimit.ι F j) :=
  colimit.ι_post F _ j

@[reassoc]
theorem cohomologyColimitComparison_naturality
    {F G : I ⥤ Sheaf J (ModuleCat.{m} Λ)} [HasColimit F] [HasColimit G]
    (f : F ⟶ G) (U : C) (n : ℕ)
    [HasColimit (F ⋙ (fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n)]
    [HasColimit (G ⋙ (fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n)] :
    cohomologyColimitComparison J Λ F U n ≫
        ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n).map (colimMap f) =
      colimMap (Functor.whiskerRight f ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n)) ≫
        cohomologyColimitComparison J Λ G U n := by
  apply colimit.hom_ext
  intro j
  simp only [ι_cohomologyColimitComparison_assoc, ι_colimMap_assoc,
    Functor.whiskerRight_app, ι_cohomologyColimitComparison]
  simpa only [Functor.map_comp] using
    congrArg (fun k => ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n).map k) (ι_colimMap f j)

/-- Naturality on every original coefficient-sheaf colimit injection. -/
@[reassoc]
theorem cohomologyComparisonIso_colimit_ι
    (F : I ⥤ Sheaf J (ModuleCat.{m} Λ)) [HasColimit F] (U : C) (n : ℕ) (j : I) :
    ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n).map (colimit.ι F j) ≫
        (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.app (colimit F) =
      (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.app (F.obj j) ≫
        (evaluationRestriction.{u, v, r, m} J Λ U).map
          ((SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m} (ringSheaf J Λ) U n).map
            ((toNative.{u, v, r, m} J Λ).map (colimit.ι F j))) :=
  (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.naturality (colimit.ι F j)

/-- The all-degree coefficient comparison commutes with the canonical colimit maps.
This identity does not assume that any of these colimits is preserved. -/
@[reassoc]
theorem cohomologyColimitComparison_compatibility
    (F : I ⥤ Sheaf J (ModuleCat.{m} Λ)) [HasColimit F] (U : C) (n : ℕ)
    [HasColimit (F ⋙ (fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n)]
    [HasColimit (F ⋙ toNative.{u, v, r, m} J Λ ⋙
      (SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m} (ringSheaf J Λ) U n ⋙
        evaluationRestriction.{u, v, r, m} J Λ U))] :
    cohomologyColimitComparison J Λ F U n ≫
        (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.app (colimit F) =
      colimMap (Functor.whiskerLeft F (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom) ≫
        colimit.post F (toNative.{u, v, r, m} J Λ ⋙
          (SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m} (ringSheaf J Λ) U n ⋙
            evaluationRestriction.{u, v, r, m} J Λ U)) := by
  apply colimit.hom_ext
  intro j
  simp only [cohomologyColimitComparison, Category.assoc, colimit.ι_post_assoc,
    ι_colimMap_assoc, Functor.whiskerLeft_app, colimit.ι_post]
  exact (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.naturality (colimit.ι F j)

/-- The native side of the comparison uses the coefficient-sheaf `colimit.post`,
then precisely the native cohomology comparison and exact scalar restriction. -/
theorem cohomologyColimitComparison_native
    [UnivLE.{max v r, m}] {I : Type m} [SmallCategory I]
    (F : I ⥤ Sheaf J (ModuleCat.{m} Λ)) [HasColimit F] (U : C) (n : ℕ) :
    let T : Sheaf J (ModuleCat.{m} Λ) ⥤ SheafOfModules.{m} (ringSheaf J Λ) := toNative.{u, v, r, m} J Λ
    let H : SheafOfModules.{m} (ringSheaf J Λ) ⥤
        ModuleCat.{m} ((ringSheaf J Λ).obj.obj (op U)) :=
      SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m} (ringSheaf J Λ) U n
    let S : ModuleCat.{m} ((ringSheaf J Λ).obj.obj (op U)) ⥤ ModuleCat.{m} Λ :=
      evaluationRestriction.{u, v, r, m} J Λ U
    cohomologyColimitComparison J Λ F U n ≫
        (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.app (colimit F) =
      colimMap (Functor.whiskerLeft F (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom) ≫
        colimit.post ((F ⋙ T) ⋙ H) S ≫
        S.map (colimit.post (F ⋙ T) H) ≫ S.map (H.map (colimit.post F T)) := by
  dsimp only
  let T : Sheaf J (ModuleCat.{m} Λ) ⥤ SheafOfModules.{m} (ringSheaf J Λ) :=
    toNative.{u, v, r, m} J Λ
  let H : SheafOfModules.{m} (ringSheaf J Λ) ⥤
      ModuleCat.{m} ((ringSheaf J Λ).obj.obj (op U)) :=
    SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m} (ringSheaf J Λ) U n
  let S : ModuleCat.{m} ((ringSheaf J Λ).obj.obj (op U)) ⥤ ModuleCat.{m} Λ :=
    evaluationRestriction.{u, v, r, m} J Λ U
  apply colimit.hom_ext
  intro j
  simp only [cohomologyColimitComparison, colimit.ι_post_assoc,
    ι_colimMap_assoc, Functor.whiskerLeft_app]
  change ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n).map (colimit.ι F j) ≫
      (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.app (colimit F) =
    (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.app (F.obj j) ≫
      colimit.ι (((F ⋙ T) ⋙ H) ⋙ S) j ≫ colimit.post ((F ⋙ T) ⋙ H) S ≫
        S.map (colimit.post (F ⋙ T) H) ≫ S.map (H.map (colimit.post F T))
  rw [colimit.ι_post_assoc]
  rw [← S.map_comp_assoc, colimit.ι_post]
  rw [← S.map_comp, ← H.map_comp, colimit.ι_post]
  exact (cohomologyComparisonIso.{u, v, r, m} J Λ U n).hom.naturality (colimit.ι F j)

/-- A filtered coefficient diagram satisfies the all-degree comparison on every object
controlled by the specified finite sieve-cofinal covering system. -/
theorem cohomologyColimitComparison_isIso
    [UnivLE.{max v r, m}] {I : Type m} [SmallCategory I] [IsFiltered I]
    {B : Set C} {Cov : ∀ U : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} U)}
    (hCov : SheafOfModules.CofinalCech.Native.FiniteSieveSystem J B Cov)
    (F : I ⥤ Sheaf J (ModuleCat.{m} Λ)) [HasColimit F]
    {U : C} (hU : U ∈ B) (n : ℕ) :
    IsIso (cohomologyColimitComparison J Λ F U n) := by
  let T := toNative.{u, v, r, m} J Λ
  let H := SheafOfModules.cohomologyOverObjectFunctor.{u, v, r, m} (ringSheaf J Λ) U n
  let S := evaluationRestriction.{u, v, r, m} J Λ U
  letI : IsIso (colimit.post (F ⋙ T) H) :=
    SheafOfModules.FilteredColimitNative.cohomologyComparison_isIso
      (ringSheaf J Λ) hCov (F ⋙ T) hU n
  letI : PreservesColimit (F ⋙ T) H := preservesColimit_of_isIso_post H (F ⋙ T)
  letI : PreservesColimit ((F ⋙ T) ⋙ H) S := inferInstance
  letI : PreservesColimit F (T ⋙ (H ⋙ S)) := inferInstance
  letI : PreservesColimit F ((fixedEvaluation.{u, v, r, m} J Λ U).rightDerived n) :=
    preservesColimit_of_natIso F (cohomologyComparisonIso.{u, v, r, m} J Λ U n).symm
  infer_instance

/-- Positive-degree specialization of the same all-degree canonical map. -/
theorem cohomologyColimitComparison_succ_isIso
    [UnivLE.{max v r, m}] {I : Type m} [SmallCategory I] [IsFiltered I]
    {B : Set C} {Cov : ∀ U : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} U)}
    (hCov : SheafOfModules.CofinalCech.Native.FiniteSieveSystem J B Cov)
    (F : I ⥤ Sheaf J (ModuleCat.{m} Λ)) [HasColimit F]
    {U : C} (hU : U ∈ B) (n : ℕ) :
    IsIso (cohomologyColimitComparison J Λ F U (n + 1)) :=
  cohomologyColimitComparison_isIso J Λ hCov F hU (n + 1)

end CategoryTheory.Sheaf.ConstantModule.Carrier
