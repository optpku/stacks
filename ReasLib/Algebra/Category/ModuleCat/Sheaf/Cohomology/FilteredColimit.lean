module

public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.FixedTargetFinite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Cohomology.FilteredColimitNative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import ReasLib.Algebra.Homology.HomologicalComplex.Colimit

/-!
# Canonical colimit comparisons for module coefficients

The sections comparison is formed in `ModuleCat (R(U))`. The Čech comparison uses the actual
underlying additive complex of a module presheaf or sheaf. For presheaves, finite Čech complexes
commute with filtered colimits. Passing from this assertion to sheaf colimits additionally
requires the sections comparison to be invertible on the selected intersections.

The higher-cohomology comparison uses the native ordinary right-derived evaluation from
`ModuleCat/Sheaf/Cohomology/Objectwise`. All comparisons below are the canonical `colimit.post`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe a w v u

namespace SheafOfModules.FilteredColimit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{a})
variable {I : Type a} [SmallCategory I]

/-- The canonical comparison from the colimit of module sections to sections of the sheaf
colimit. Existence of both colimits is explicit; no preservation assertion is assumed. -/
abbrev sectionsComparison (F : I ⥤ SheafOfModules.{a} R) [HasColimit F] (U : C)
    [HasColimit (F ⋙ evaluation R (op U))] :
    colimit (F ⋙ evaluation R (op U)) ⟶ (evaluation R (op U)).obj (colimit F) :=
  colimit.post F (evaluation R (op U))

/-- On each colimit injection the sections comparison is evaluation of the original injection.
-/
@[reassoc (attr := simp)]
theorem ι_sectionsComparison (F : I ⥤ SheafOfModules.{a} R) [HasColimit F] (U : C)
    [HasColimit (F ⋙ evaluation R (op U))] (i : I) :
    colimit.ι (F ⋙ evaluation R (op U)) i ≫ sectionsComparison R F U =
      (evaluation R (op U)).map (colimit.ι F i) :=
  colimit.ι_post F (evaluation R (op U)) i

set_option backward.isDefEq.respectTransparency false in
/-- The sections comparison is natural in the diagram of module coefficients. -/
@[reassoc]
theorem sectionsComparison_naturality
    {F G : I ⥤ SheafOfModules.{a} R} [HasColimit F] [HasColimit G]
    (f : F ⟶ G) (U : C)
    [HasColimit (F ⋙ evaluation R (op U))]
    [HasColimit (G ⋙ evaluation R (op U))] :
    sectionsComparison R F U ≫ (evaluation R (op U)).map (colimMap f) =
      colimMap (Functor.whiskerRight f (evaluation R (op U))) ≫ sectionsComparison R G U := by
  apply colimit.hom_ext
  intro i
  simp only [ι_sectionsComparison_assoc, ι_colimMap_assoc, Functor.whiskerRight_app,
    ι_sectionsComparison]
  simpa only [(evaluation R (op U)).map_comp] using
    congrArg (fun k : F.obj i ⟶ colimit G ↦ (evaluation R (op U)).map k) (ι_colimMap f i)

end SheafOfModules.FilteredColimit

namespace CategoryTheory.Cech.FixedTarget

variable {I : Type a} [SmallCategory I] [IsFiltered I]

set_option backward.isDefEq.respectTransparency false in
/-- Finite limits of additive diagrams commute with a filtered colimit, with the comparison
oriented as `colimit.post`. This is proved from mathlib's finite-limit interchange theorem. -/
theorem finite_limit_colimit_post_isIso
    {K : Type w} [SmallCategory K] [FinCategory K]
    (F : I ⥤ K ⥤ AddCommGrpCat.{a}) :
    IsIso (colimit.post F (lim : (K ⥤ AddCommGrpCat.{a}) ⥤ _)) :=
  SheafOfModules.FilteredColimitNative.FiniteCech.finite_limit_colimit_post_isIso F

/-- The finite-limit functor on additive diagrams preserves filtered colimits. The preservation
property is a conclusion, derived from the proved canonical comparison. -/
theorem finite_limit_preservesFilteredColimits
    {K : Type w} [SmallCategory K] [FinCategory K] :
    PreservesColimitsOfShape I (lim : (K ⥤ AddCommGrpCat.{a}) ⥤ _) :=
  SheafOfModules.FilteredColimitNative.FiniteCech.finite_limit_preservesFilteredColimits

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
variable (family : ι → Over U) [HasIteratedFiberProducts family] [Finite ι]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]

set_option backward.isDefEq.respectTransparency false in
/-- The finite fixed-target Čech complex of additive presheaves commutes with filtered colimits.
Only the displayed family's iterated fibre products are needed. -/
theorem finite_cochain_preservesFilteredColimits
    {L : Type (max u v)} [SmallCategory L] [IsFiltered L] :
    PreservesColimitsOfShape L (cochainFunctor family) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  letI : Finite (familyPower family n).I := by
    change Finite (Fin (n + 1) → ι)
    infer_instance
  letI : Fintype (familyPower family n).I := Fintype.ofFinite _
  let Q : (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤
      (Discrete (familyPower family n).I ⥤ AddCommGrpCat.{max u v}) :=
    (Functor.whiskeringLeft _ _ _).obj
      (Discrete.functor (fun i : (familyPower family n).I ↦
        op ((familyPower family n).obj i).left))
  letI : PreservesColimitsOfShape L
      (lim : (Discrete (familyPower family n).I ⥤ AddCommGrpCat.{max u v}) ⥤ _) :=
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
    {L : Type (max u v)} [SmallCategory L] [IsFiltered L]
    (F : L ⥤ Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    IsIso (colimit.post F (cochainFunctor family)) := by
  letI := finite_cochain_preservesFilteredColimits (L := L) family
  infer_instance

end CategoryTheory.Cech.FixedTarget

namespace SheafOfModules.FilteredColimit

open CategoryTheory.Cech.FixedTarget

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{max u v})
variable {U : C} {ι : Type w} (family : ι → Over U)
variable [HasIteratedFiberProducts family] [HasProducts.{w} AddCommGrpCat.{max u v}]
variable {I : Type (max u v)} [SmallCategory I]

/-- The ordinary Čech functor on native module sheaves, using their actual underlying additive
presheaves. In particular it does not identify module injectives with additive injectives. -/
abbrev cechFunctor : SheafOfModules.{max u v} R ⥤ CochainComplex AddCommGrpCat.{max u v} ℕ :=
  forget R ⋙ PresheafOfModules.toPresheaf R.obj ⋙ cochainFunctor family

/-- The canonical sheaf-colimit comparison on the ordinary Čech complex. -/
abbrev cechComparison (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F] :
    colimit (F ⋙ cechFunctor R family) ⟶ (cechFunctor R family).obj (colimit F) :=
  colimit.post F (cechFunctor R family)

/-- The Čech comparison has the prescribed value on every colimit injection. -/
@[reassoc (attr := simp)]
theorem ι_cechComparison (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F] (i : I) :
    colimit.ι (F ⋙ cechFunctor R family) i ≫ cechComparison R family F =
      (cechFunctor R family).map (colimit.ι F i) :=
  colimit.ι_post F (cechFunctor R family) i

set_option backward.isDefEq.respectTransparency false in
/-- In degree `n`, the comparison on a colimit injection restricts to the injection of module
sections at each actual iterated intersection. -/
@[reassoc (attr := simp)]
theorem ι_cechComparison_f_π
    (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F] (i : I) (n : ℕ)
    (j : (familyPower family n).I) :
    (colimit.ι (F ⋙ cechFunctor R family) i ≫ cechComparison R family F).f n ≫
        Pi.π (fun j : (familyPower family n).I ↦
          (colimit F).val.presheaf.obj (op ((familyPower family n).obj j).left)) j =
      Pi.π (fun j : (familyPower family n).I ↦
        (F.obj i).val.presheaf.obj (op ((familyPower family n).obj j).left)) j ≫
          ((PresheafOfModules.toPresheaf R.obj).map (colimit.ι F i).val).app
            (op ((familyPower family n).obj j).left) := by
  rw [ι_cechComparison]
  exact Limits.Pi.map_π (fun k : (familyPower family n).I ↦
    ((PresheafOfModules.toPresheaf R.obj).map (colimit.ι F i).val).app
      (op ((familyPower family n).obj k).left)) j

/-- The comparison of ordinary Čech complexes is natural in module coefficients. -/
@[reassoc]
theorem cechComparison_naturality
    {F G : I ⥤ SheafOfModules.{max u v} R} [HasColimit F] [HasColimit G] (f : F ⟶ G) :
    cechComparison R family F ≫ (cechFunctor R family).map (colimMap f) =
      colimMap (Functor.whiskerRight f (cechFunctor R family)) ≫ cechComparison R family G := by
  exact colimit.map_post f (cechFunctor R family)

/-- At the presheaf level, a finite ordinary Čech complex of native module coefficients
commutes with filtered colimits. This does not assume preservation of sheaf colimits by
evaluation. -/
theorem presheaf_cech_colimit_post_isIso [Finite ι] [IsFiltered I]
    (F : I ⥤ PresheafOfModules.{max u v} R.obj) :
    IsIso (colimit.post F (PresheafOfModules.toPresheaf R.obj ⋙ cochainFunctor family)) := by
  letI := finite_cochain_preservesFilteredColimits (L := I) family
  infer_instance

/-- Specialization to a selected finite cofinal cover. The controlled-object and cofinality
conditions are needed for the later sheaf comparison, while this presheaf result uses just the
finiteness already contained in `hCov`. -/
theorem selected_presheaf_cech_colimit_post_isIso [IsFiltered I]
    {B : Set C}
    {Cov : ∀ V : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} V)}
    (hCov : CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings J B Cov)
    {cover : CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} U}
    (hcover : cover ∈ Cov U) (F : I ⥤ PresheafOfModules.{max u v} R.obj) :
    IsIso (colimit.post F
      (PresheafOfModules.toPresheaf R.obj ⋙ cochainFunctor cover.family)) := by
  letI := hCov.finite hcover
  exact presheaf_cech_colimit_post_isIso R cover.family F

section FiniteCoverings

open CategoryTheory.Sheaf.Cech.FixedTarget

omit [HasProducts.{w} AddCommGrpCat.{max u v}] in
/-- Filtered colimits of native module sheaves are exact. The proof transports finite limits
through the conservative additive-sheaf functor and its proved colimit preservation, rather
than using the legacy admitted module `AB5` instance. -/
theorem hasExactFilteredColimitsOfShape [IsFiltered I]
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] :
    HasExactColimitsOfShape I (SheafOfModules.{max u v} R) := by
  letI : ReflectsFiniteLimits (toSheaf.{max u v} R) :=
    ⟨fun _ _ _ ↦ reflectsLimitsOfShape_of_reflectsIsomorphisms⟩
  exact HasExactColimitsOfShape.domain_of_functor I (toSheaf R)

set_option backward.isDefEq.respectTransparency false in
omit [HasProducts.{w} AddCommGrpCat.{max u v}] in
/-- Forgetting additive sheaves to sheaves of sets preserves filtered colimits: forgetful
presheaf colimits commute with sheafification. This asserts preservation as a proved conclusion,
and uses no higher-cohomology comparison. -/
theorem additiveSheafToType_preservesFilteredColimits [IsFiltered I]
    [HasSheafify J AddCommGrpCat.{max u v}] :
    PreservesColimitsOfShape I (sheafCompose J (_root_.CategoryTheory.forget AddCommGrpCat.{max u v})) := by
  let H := sheafCompose J (_root_.CategoryTheory.forget AddCommGrpCat.{max u v})
  let L := presheafToSheaf J AddCommGrpCat.{max u v}
  letI : PreservesColimitsOfShape I (L ⋙ H) :=
    preservesColimitsOfShape_of_natIso
      (sheafComposeNatIso J (_root_.CategoryTheory.forget AddCommGrpCat.{max u v})
        (sheafificationAdjunction J AddCommGrpCat.{max u v})
        (sheafificationAdjunction J (Type (max u v))))
  constructor
  intro F
  let P := F ⋙ sheafToPresheaf J AddCommGrpCat.{max u v}
  letI : PreservesColimit (P ⋙ L) H :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves L (colimit.isColimit P))
      (isColimitOfPreserves (L ⋙ H) (colimit.isColimit P))
  let e : F ≅ P ⋙ L := Functor.isoWhiskerLeft F
    (asIso (sheafificationAdjunction J AddCommGrpCat.{max u v}).counit).symm
  exact preservesColimit_of_iso_diagram H e.symm

set_option backward.isDefEq.respectTransparency false in
omit [HasProducts.{w} AddCommGrpCat.{max u v}] in
/-- Sections on a controlled object commute with a filtered colimit of module sheaves.
Cofinality includes original members and all iterated intersections. The `Small` hypothesis
ensures that local lifting families belong to the universe tested by that cofinality.

The proof obligation is the finite-cover sheafification argument, not preservation supplied
as an input. In particular this concerns the actual sheaf colimit. -/
theorem sectionsComparison_isIso [IsFiltered I]
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    {B : Set C} {Cov : ∀ V : C, Set (Cover.{w} V)}
    (hCov : FiniteCoverings J B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F]
    {V : C} (hV : V ∈ B) : IsIso (sectionsComparison R F V) := by
  letI := hCov.hasCofinalRefinement hsmall hV
  let H := sheafCompose J (_root_.CategoryTheory.forget AddCommGrpCat.{max u v})
  let E := (sheafSections J (Type (max u v))).obj (op V)
  letI : PreservesColimitsOfShape I H := additiveSheafToType_preservesFilteredColimits
  let D : I ⥤ Sheaf J (Type (max u v)) := F ⋙ toSheaf R ⋙ H
  letI : IsIso (colimit.post D E) :=
    CategoryTheory.Sites.FilteredColimitSections.isIso_ofCofinalRefinement.{0, max u v, v, u}
      D V inferInstance
  letI : PreservesColimit (F ⋙ (toSheaf R ⋙ H)) E :=
    preservesColimit_of_isIso_post (F := D) (G := E)
  letI : PreservesColimit F (evaluation R (op V) ⋙
      _root_.CategoryTheory.forget (_root_.ModuleCat (R.obj.obj (op V)))) :=
    (show PreservesColimit F ((toSheaf R ⋙ H) ⋙ E) from
      comp_preservesColimit (K := F) (toSheaf R ⋙ H) E)
  letI : PreservesColimit F (evaluation R (op V)) :=
    preservesColimit_of_reflects_of_preserves (K := F) (evaluation R (op V))
      (_root_.CategoryTheory.forget (_root_.ModuleCat (R.obj.obj (op V))))
  infer_instance

/-- The actual module-sheaf colimit commutes with the Čech complex of a selected finite cover.
This is stronger than the presheaf comparison: its target uses `colimit F` in module sheaves.
The sections theorem applies at every `cover.intersection n j` by `hCov.intersections_mem`. -/
theorem cechComparison_isIso [IsFiltered I]
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    {B : Set C} {Cov : ∀ V : C, Set (Cover.{w} V)}
    (hCov : FiniteCoverings J B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    {cover : Cover.{w} U} (hcover : cover ∈ Cov U)
    (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F] :
    IsIso (cechComparison R cover.family F) := by
  let P := forget R
  let Q := PresheafOfModules.toPresheaf R.obj ⋙ cochainFunctor cover.family
  let a := colimit.post F P
  have ha (V : C) (hV : V ∈ B) :
      IsIso ((PresheafOfModules.evaluation R.obj (op V)).map a) := by
    haveI := sectionsComparison_isIso R hCov hsmall F hV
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
  have hpost : IsIso (colimit.post (F ⋙ P) Q) :=
    selected_presheaf_cech_colimit_post_isIso R hCov hcover (F ⋙ P)
  change IsIso (colimit.post F (P ⋙ Q))
  rw [← colimit.post_post]
  exact IsIso.comp_isIso' hpost hmap

/-- A filtered colimit of injective module sheaves is Čech-acyclic on the selected finite
system. Exactness is applied to filtered colimits of additive complexes, after the genuine
module-sheaf Čech comparison; no additive injectivity of a module injective is asserted. -/
theorem isAcyclic_colimit_of_injective [IsFiltered I]
    [HasSheafify J AddCommGrpCat.{max u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
    {B : Set C} {Cov : ∀ V : C, Set (Cover.{w} V)}
    (hCov : FiniteCoverings J B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F]
    (hF : ∀ i, Injective (F.obj i)) :
    CofinalCech.IsAcyclic R (colimit F) B Cov where
  toCofinalSystem := hCov.toCofinalSystem
  isZero_cechCohomology := by
    intro V cover hcover p hp
    let D := F ⋙ cechFunctor R cover.family
    let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{max u v} (ComplexShape.up ℕ) p
    have hzero : IsZero (colimit (D ⋙ H)) := by
      rw [IsZero.iff_id_eq_zero]
      apply colimit.hom_ext
      intro i
      letI := hF i
      exact (CofinalCech.isZero_cechCohomology_of_injective R cover.family
        (F.obj i) p hp).eq_of_src _ _
    letI := cechComparison_isIso R hCov hsmall hcover F
    exact hzero.of_iso
      (HomologicalComplex.homologyColimitIso D p ≪≫
        H.mapIso (asIso (cechComparison R cover.family F))).symm

end FiniteCoverings

/-- Reindex a finite selected cover in `Type 0`, retaining exactly its original selected
products. The equivalence comes from finiteness, with no change to the covering arrows. -/
def resizedCover {V : C} (cover : CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} V)
    [Finite cover.toFormalCoproduct.I] : CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} V where
  toFormalCoproduct :=
    { I := Fin (Nat.card cover.toFormalCoproduct.I)
      obj := cover.family ∘ (Finite.equivFin cover.toFormalCoproduct.I).symm }
  hasIteratedFiberProducts :=
    { hasProduct := fun n f ↦ familyHasProduct cover.family n
        ((Finite.equivFin cover.toFormalCoproduct.I).symm ∘ f) }

/-- The finite reindexings of the original selected covers; this is a property of actual
covers, rather than a chosen object or an arbitrary comparison isomorphism. -/
def resizedCoverings
    {B : Set C} {Cov : ∀ V : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} V)}
    (hCov : CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings J B Cov) (V : C) :
    Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{0} V) :=
  { c | ∃ (cover : CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} V) (hc : cover ∈ Cov V),
      c = @resizedCover _ _ V cover (hCov.finite hc) }

/-- Old fixed-universe cofinality and its existing slice bound supply the new sieve-cofinal
interface after finite reindexing. The bound is the old cover-index universe, not a new
bound on the module universe. -/
theorem resizedCoverings_finiteSieveSystem
    {B : Set C} {Cov : ∀ V : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} V)}
    (hCov : CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings J B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V)) :
    SheafOfModules.CofinalCech.Native.FiniteSieveSystem J B (resizedCoverings hCov) where
  coversTop := by
    rintro V c ⟨cover, hc, rfl⟩
    letI := hCov.finite hc
    intro X
    apply (J.over V).superset_covering _ (hCov.coversTop hc X)
    rintro Y f ⟨i, hi⟩
    exact ⟨(Finite.equivFin cover.toFormalCoproduct.I) i, by
      change Nonempty (Y ⟶ cover.family
        ((Finite.equivFin cover.toFormalCoproduct.I).symm
          ((Finite.equivFin cover.toFormalCoproduct.I) i)))
      simpa only [Equiv.symm_apply_apply] using hi⟩
  target_mem := by
    rintro V c ⟨cover, hc, rfl⟩
    exact hCov.target_mem hc
  members_mem := by
    rintro V c ⟨cover, hc, rfl⟩ i
    letI := hCov.finite hc
    exact hCov.members_mem hc _
  intersections_mem := by
    rintro V c ⟨cover, hc, rfl⟩ n i
    letI := hCov.finite hc
    exact hCov.intersections_mem hc n
      ((Finite.equivFin cover.toFormalCoproduct.I).symm ∘ i)
  finite := by
    rintro V c ⟨cover, hc, rfl⟩
    dsimp [resizedCover]
    infer_instance
  cofinal := by
    intro V hV S hS
    letI := hsmall V hV
    obtain ⟨cover, hc, hmem⟩ := hCov.exists_refinement_of_sieve hV S hS
    letI := hCov.finite hc
    exact ⟨resizedCover cover, ⟨cover, hc, rfl⟩, fun i ↦ hmem _⟩


section Cohomology

variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasInjectiveResolutions (SheafOfModules.{max u v} R)]

/-- The colimit of a filtered diagram of native injective module sheaves has zero positive
ordinary object cohomology on every controlled object. -/
theorem isZero_cohomologyOverObject_colimit_of_injective [IsFiltered I]
    {B : Set C}
    {Cov : ∀ V : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} V)}
    (hCov : CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings J B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F]
    (hF : ∀ i, Injective (F.obj i)) {V : C} (hV : V ∈ B) {p : ℕ} (hp : 0 < p) :
    IsZero (cohomologyOverObject R (colimit F) V p) :=
  CofinalCech.isZero_cohomologyOverObject R
    (isAcyclic_colimit_of_injective R hCov hsmall F hF) hsmall hV hp

/-- The specified forward comparison for native ordinary module-valued object cohomology. -/
abbrev cohomologyComparison (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F]
    (V : C) (p : ℕ) :
    colimit (F ⋙ cohomologyOverObjectFunctor R V p) ⟶
      cohomologyOverObject R (colimit F) V p :=
  colimit.post F (cohomologyOverObjectFunctor R V p)

omit [HasProducts.{w} AddCommGrpCat.{max u v}] in
/-- Each injection is sent to the map induced by the original module-sheaf injection. -/
@[reassoc (attr := simp)]
theorem ι_cohomologyComparison (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F]
    (V : C) (p : ℕ) (i : I) :
    colimit.ι (F ⋙ cohomologyOverObjectFunctor R V p) i ≫
        cohomologyComparison R F V p =
      (cohomologyOverObjectFunctor R V p).map (colimit.ι F i) :=
  colimit.ι_post F (cohomologyOverObjectFunctor R V p) i

omit [HasProducts.{w} AddCommGrpCat.{max u v}] in
/-- Coefficient naturality for the canonical cohomology comparison. -/
@[reassoc]
theorem cohomologyComparison_naturality
    {F G : I ⥤ SheafOfModules.{max u v} R} [HasColimit F] [HasColimit G]
    (f : F ⟶ G) (V : C) (p : ℕ) :
    cohomologyComparison R F V p ≫ (cohomologyOverObjectFunctor R V p).map (colimMap f) =
      colimMap (Functor.whiskerRight f (cohomologyOverObjectFunctor R V p)) ≫
        cohomologyComparison R G V p :=
  colimit.map_post f (cohomologyOverObjectFunctor R V p)

/-- Module-valued 0739 in every natural-number degree, using the native
resolution-level comparison and the resized sieve-cofinal cover system. -/
theorem cohomologyComparison_isIso [IsFiltered I]
    {B : Set C}
    {Cov : ∀ V : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} V)}
    (hCov : CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings J B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F]
    {V : C} (hV : V ∈ B) (p : ℕ) :
    IsIso (cohomologyComparison R F V p) :=
  FilteredColimitNative.cohomologyComparison_isIso R
    (resizedCoverings_finiteSieveSystem hCov hsmall) F hV p

/-- The historical successor interface is a specialization of the same all-degree
canonical comparison. -/
theorem cohomologyComparison_succ_isIso [IsFiltered I]
    {B : Set C}
    {Cov : ∀ V : C, Set (CategoryTheory.Sheaf.Cech.FixedTarget.Cover.{w} V)}
    (hCov : CategoryTheory.Sheaf.Cech.FixedTarget.FiniteCoverings J B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    (F : I ⥤ SheafOfModules.{max u v} R) [HasColimit F]
    {V : C} (hV : V ∈ B) (n : ℕ) :
    IsIso (cohomologyComparison R F V (n + 1)) :=
  cohomologyComparison_isIso R hCov hsmall F hV (n + 1)

end Cohomology

end SheafOfModules.FilteredColimit
