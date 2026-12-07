module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.Acyclic.Right
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Cochain
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Bounds
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounds for Unbounded Right Derived Functors

The statements are formulated for any realization of the right-derived universal property.
Source-definedness in the sense of Stacks 05S9 (essential constancy of the localization
indexing diagrams) supplies the pointwise values used in 05TC. A global Kan extension
alone does not supply this hypothesis. The lower bound is intrinsic to right derivation;
the upper bound uses finite cohomological
dimension expressed through the canonical bounded-below derived degree.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open CategoryTheory.Pretriangulated

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Homotopy

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]
  (RF : DerivedCategory A ⥤ DerivedCategory B)
  (η : Functor.Homotopy.toDerived F ⟶
    (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ RF)
  [hRF : RF.IsRightDerivedFunctor η (HomotopyCategory.quasiIso A (up ℤ))]
  [hDefined : Functor.RightDerived.EverywhereDefined
    (Functor.Homotopy.toDerived F) (HomotopyCategory.quasiIso A (up ℤ))]

include hRF

namespace TruncLE

include hDefined

/-- Stacks 07K7 (4a): applying a right derived functor to upper truncation induces a
cohomology isomorphism throughout the retained range. -/
@[stacks 07K7]
theorem homologyMap_isIso
    (E : DerivedCategory A) (a i : ℤ) (hi : i ≤ a) :
    IsIso
      ((DerivedCategory.homologyFunctor B i).map
        (RF.map ((DerivedCategory.TStructure.t.truncLEι a).app E))) := sorry

/-- The cohomology comparison obtained by applying a right derived functor to upper
truncation. -/
@[stacks 07K7]
noncomputable def homologyIso
    (E : DerivedCategory A) (a i : ℤ) (hi : i ≤ a) :=
  @asIso _ _ _ _
    ((DerivedCategory.homologyFunctor B i).map
      (RF.map ((DerivedCategory.TStructure.t.truncLEι a).app E)))
    (homologyMap_isIso F RF η E a i hi)

/-- The forward map of `homologyIso` is the mapped upper-truncation comparison. -/
@[simp]
theorem homologyIso_hom
    (E : DerivedCategory A) (a i : ℤ) (hi : i ≤ a) :
    (homologyIso F RF η E a i hi).hom =
      (DerivedCategory.homologyFunctor B i).map
        (RF.map ((DerivedCategory.TStructure.t.truncLEι a).app E)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The upper-truncation cohomology isomorphisms are natural in the derived object. -/
@[reassoc, stacks 07K7 "upper-truncation right-derived homology comparison naturality"]
theorem homologyIso_hom_naturality
    {E E' : DerivedCategory A} (f : E ⟶ E') (a i : ℤ) (hi : i ≤ a) :
    (DerivedCategory.homologyFunctor B i).map
          (RF.map ((DerivedCategory.TStructure.t.truncLE a).map f)) ≫
        (homologyIso F RF η E' a i hi).hom =
      (homologyIso F RF η E a i hi).hom ≫
        (DerivedCategory.homologyFunctor B i).map (RF.map f) := by
  simpa only [homologyIso_hom, Functor.comp_map, Functor.map_comp, Functor.id_map,
    Functor.comp_obj, Functor.id_obj] using
    congrArg ((RF ⋙ DerivedCategory.homologyFunctor B i).map)
      ((DerivedCategory.TStructure.t.truncLEι a).naturality f)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse upper-truncation cohomology comparisons are natural in the derived object. -/
@[reassoc, stacks 07K7 "inverse upper-truncation right-derived homology comparison naturality"]
theorem homologyIso_inv_naturality
    {E E' : DerivedCategory A} (f : E ⟶ E') (a i : ℤ) (hi : i ≤ a) :
    (homologyIso F RF η E a i hi).inv ≫
        (DerivedCategory.homologyFunctor B i).map
          (RF.map ((DerivedCategory.TStructure.t.truncLE a).map f)) =
      (DerivedCategory.homologyFunctor B i).map (RF.map f) ≫
        (homologyIso F RF η E' a i hi).inv := by
  apply (cancel_mono (homologyIso F RF η E' a i hi).hom).1
  simp only [Category.assoc]
  rw [homologyIso_hom_naturality]
  simp only [Functor.id_obj, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end TruncLE

include hDefined

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 05TC (1): a source-defined unbounded right derived functor preserves every lower
cohomological bound. The everywhere-defined hypothesis is essential constancy as in 05S9. -/
@[stacks 07K7]
theorem mapsGE :
    Functor.TStructure.MapsGE RF DerivedCategory.TStructure.t
      DerivedCategory.TStructure.t 0 := by
  intro E a hE
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) E
  haveI := hE
  haveI : (DerivedCategory.Q.obj K).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  have hK : K.IsGE a := (DerivedCategory.isGE_Q_obj_iff K a).mp inferInstance
  let S := HomotopyCategory.quasiIso A (up ℤ)
  let L : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
  let eloc := Localization.compUniqFunctor S.Q L S
  let M := (Localization.uniq S.Q L S).functor
  let β : Functor.Homotopy.toDerived F ⟶ S.Q ⋙ (M ⋙ RF) :=
    η ≫ Functor.whiskerRight eloc.inv RF ≫ (Functor.associator S.Q M RF).hom
  letI : RF.IsLeftKanExtension η :=
    Functor.IsRightDerivedFunctor.isLeftKanExtension RF η S
  letI : (M ⋙ RF).IsLeftKanExtension β :=
    (Functor.isLeftKanExtension_iff_postcomp₁ M eloc η).mp inferInstance
  letI : (M ⋙ RF).IsRightDerivedFunctor β S :=
    (Functor.isRightDerivedFunctor_iff_isLeftKanExtension (M ⋙ RF) β S).mpr inferInstance
  let qK := (HomotopyCategory.quotient A (up ℤ)).obj K
  haveI := RightDerived.Value.isGE F K a hK
  let eK : RF.obj (DerivedCategory.Q.obj K) ≅
      RightDerived.Value.obj (Functor.Homotopy.toDerived F) S qK :=
    (RF.mapIso ((DerivedCategory.quotientCompQhIso A).app K)).symm ≪≫
      (RF.mapIso (eloc.app qK)).symm ≪≫
        RightDerived.Value.modelIso (Functor.Homotopy.toDerived F) S (M ⋙ RF) β qK
  haveI : (RF.obj (DerivedCategory.Q.obj K)).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso eK.symm a
  simpa only [add_zero] using
    DerivedCategory.TStructure.t.isGE_of_iso (RF.mapIso e) a

namespace BoundedBelow

/-- Restriction of the supplied model to bounded-below objects. The object and morphism
are those of `RF`; only the proof of boundedness is added. -/
noncomputable def restriction : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B :=
  DerivedCategory.TStructure.t.plus.lift (DerivedCategory.Plus.ι ⋙ RF) (by
    intro E
    obtain ⟨a, ha⟩ := E.property
    exact ⟨a, by simpa using mapsGE F RF η E.obj a ha⟩)

/-- The specified unbounded unit, regarded as a morphism in the full subcategory. -/
noncomputable def restrictionUnit : F.toBoundedBelowDerived ⟶
    DerivedCategory.Plus.Qh ⋙ restriction F RF η where
  app K := ObjectProperty.homMk (η.app K.obj)
  naturality {K L} f := by
    apply ObjectProperty.hom_ext
    exact η.naturality f.hom

variable [(RightAcyclic.Bounded F).HasMonoEmbedding]

/-- The canonical bounded-below model maps to the restriction of the supplied model by
its universal property, using the supplied unit. -/
noncomputable def comparison : RightDerived.Bounded.functor F ⟶ restriction F RF η :=
  (RightDerived.Bounded.functor F).rightDerivedDesc (RightDerived.Bounded.unit F)
    (HomotopyCategory.Plus.quasiIso A) (restriction F RF η) (restrictionUnit F RF η)

/-- Compatibility with the specified units, before forgetting boundedness. -/
@[reassoc]
theorem comparison_fac (K : HomotopyCategory.Plus A) :
    (RightDerived.Bounded.unit F).app K ≫
      (comparison F RF η).app (DerivedCategory.Plus.Qh.obj K) =
        (restrictionUnit F RF η).app K :=
  Functor.rightDerived_fac_app _ _ _ _ _ K

/-- The comparison is uniquely determined by compatibility with the specified units. -/
theorem comparison_unique (α : RightDerived.Bounded.functor F ⟶ restriction F RF η)
    (hα : ∀ K : HomotopyCategory.Plus A,
      (RightDerived.Bounded.unit F).app K ≫ α.app (DerivedCategory.Plus.Qh.obj K) =
        (restrictionUnit F RF η).app K) : α = comparison F RF η := by
  apply Functor.rightDerived_ext (RightDerived.Bounded.functor F)
    (RightDerived.Bounded.unit F) (HomotopyCategory.Plus.quasiIso A)
  apply NatTrans.ext
  funext K
  exact (hα K).trans (comparison_fac F RF η K).symm

variable [PreservesFiniteLimits F]

omit hDefined

/-- Finite-dimensional termwise computation makes the specified comparison invertible.
Only the existing bounded-below replacement is used to test its components. -/
theorem comparison_isIso (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n) :
    letI := RightAcyclic.Unbounded.everywhereDefined_of_vanishes F n h_n
    IsIso (comparison F RF η) := by
  letI := RightAcyclic.Unbounded.everywhereDefined_of_vanishes F n h_n
  let c := comparison F RF η
  have on_image (K : HomotopyCategory.Plus A) :
      IsIso (c.app (DerivedCategory.Plus.Qh.obj K)) := by
    let J := RightAcyclic.Bounded.Computation.replacement F K
    have hJ := RightAcyclic.Bounded.Computation.replacement_termwise F K
    letI : IsIso ((RightDerived.Bounded.unit F).app J) :=
      RightDerived.ComputesAt.isIso_app F.toBoundedBelowDerived
        (HomotopyCategory.Plus.quasiIso A) DerivedCategory.Plus.Qh
        (RightDerived.Bounded.functor F) (RightDerived.Bounded.unit F) J
        (RightAcyclic.Bounded.computesAt_of_termwise F J hJ) inferInstance
        ⟨Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
          _ _ (HomotopyCategory.Plus.quasiIso A) _⟩
    letI : IsIso (η.app J.obj) :=
      RightAcyclic.Unbounded.Termwise.unit_isIso F RF η n h_n ⟨J.obj.as, hJ⟩
    have hcJ : IsIso (c.app (DerivedCategory.Plus.Qh.obj J)) := by
      have hfac := congrArg DerivedCategory.Plus.ι.map (comparison_fac F RF η J)
      simp only [Functor.map_comp] at hfac
      haveI : IsIso (DerivedCategory.Plus.ι.map ((RightDerived.Bounded.unit F).app J) ≫
          DerivedCategory.Plus.ι.map (c.app (DerivedCategory.Plus.Qh.obj J))) := by
        rw [hfac]
        change IsIso (η.app J.obj)
        infer_instance
      haveI : IsIso (DerivedCategory.Plus.ι.map
          (c.app (DerivedCategory.Plus.Qh.obj J))) := IsIso.of_isIso_comp_left
        (DerivedCategory.Plus.ι.map ((RightDerived.Bounded.unit F).app J))
        (DerivedCategory.Plus.ι.map (c.app (DerivedCategory.Plus.Qh.obj J)))
      exact isIso_of_reflects_iso (c.app (DerivedCategory.Plus.Qh.obj J))
        (DerivedCategory.Plus.ι : DerivedCategory.Plus B ⥤ DerivedCategory B)
    let s := DerivedCategory.Plus.Qh.map
      (RightAcyclic.Bounded.Computation.augmentation F K)
    haveI : IsIso s := (Localization.inverts DerivedCategory.Plus.Qh
      (HomotopyCategory.Plus.quasiIso A)) _
        (RightAcyclic.Bounded.Computation.augmentation_quasiIso F K)
    letI := hcJ
    haveI : IsIso (c.app (DerivedCategory.Plus.Qh.obj K) ≫
        (restriction F RF η).map s) := by
      rw [← c.naturality s]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((restriction F RF η).map s)
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro E
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Plus.Qh : HomotopyCategory.Plus A ⥤ DerivedCategory.Plus A) E
  letI := on_image K
  haveI : IsIso ((RightDerived.Bounded.functor F).map e.hom ≫ c.app E) := by
    rw [c.naturality e.hom]
    infer_instance
  exact IsIso.of_isIso_comp_left ((RightDerived.Bounded.functor F).map e.hom) _

/-- The bounded/unbounded model bridge. Its forward map is the comparison determined by
units; its inverse is the unique inverse of that specified comparison. -/
noncomputable def iso (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n) :
    RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ RF := by
  letI := RightAcyclic.Unbounded.everywhereDefined_of_vanishes F n h_n
  exact Functor.isoWhiskerRight (@asIso _ _ _ _ (comparison F RF η)
    (comparison_isIso F RF η n h_n)) DerivedCategory.Plus.ι

/-- The model bridge respects the given unbounded unit, rather than an arbitrary
isomorphism of the underlying objects. -/
@[reassoc]
theorem iso_unit (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (K : HomotopyCategory.Plus A) :
    DerivedCategory.Plus.ι.map ((RightDerived.Bounded.unit F).app K) ≫
      (iso F RF η n h_n).hom.app (DerivedCategory.Plus.Qh.obj K) = η.app K.obj := by
  letI := RightAcyclic.Unbounded.everywhereDefined_of_vanishes F n h_n
  exact congrArg DerivedCategory.Plus.ι.map (comparison_fac F RF η K)

/-- Homology of a specified bounded-below morphism is independent of these two models. -/
theorem homologyMap_isIso_iff (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    {E E' : DerivedCategory.Plus A} (f : E ⟶ E') (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (DerivedCategory.Plus.ι.map ((RightDerived.Bounded.functor F).map f))) ↔
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map (DerivedCategory.Plus.ι.map f))) :=
  NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (iso F RF η n h_n) (DerivedCategory.homologyFunctor B i)) f

set_option backward.isDefEq.respectTransparency false in
/-- The bridge intertwines the specified lower-truncation projection with the bounded
model's image of that same projection. The truncated object has its canonical bound `c`. -/
theorem iso_truncGEπ (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory.Plus A) (c : ℤ) :
    let E' : DerivedCategory.Plus A :=
      ⟨(DerivedCategory.TStructure.t.truncGE c).obj E.obj, ⟨c, inferInstance⟩⟩
    DerivedCategory.Plus.ι.map ((RightDerived.Bounded.functor F).map
        (ObjectProperty.homMk ((DerivedCategory.TStructure.t.truncGEπ c).app E.obj) :
          E ⟶ E')) ≫ (iso F RF η n h_n).hom.app E' =
      (iso F RF η n h_n).hom.app E ≫
        RF.map ((DerivedCategory.TStructure.t.truncGEπ c).app E.obj) := by
  let E' : DerivedCategory.Plus A :=
    ⟨(DerivedCategory.TStructure.t.truncGE c).obj E.obj, ⟨c, inferInstance⟩⟩
  exact (iso F RF η n h_n).hom.naturality
    (ObjectProperty.homMk ((DerivedCategory.TStructure.t.truncGEπ c).app E.obj) : E ⟶ E')

set_option backward.isDefEq.respectTransparency false in
/-- The corresponding calculation after applying homology. -/
theorem homology_iso_truncGEπ (n : ℕ)
    (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory.Plus A) (c i : ℤ) :
    let E' : DerivedCategory.Plus A :=
      ⟨(DerivedCategory.TStructure.t.truncGE c).obj E.obj, ⟨c, inferInstance⟩⟩
    (DerivedCategory.homologyFunctor B i).map
      (DerivedCategory.Plus.ι.map ((RightDerived.Bounded.functor F).map
        (ObjectProperty.homMk ((DerivedCategory.TStructure.t.truncGEπ c).app E.obj) :
          E ⟶ E'))) ≫
        (DerivedCategory.homologyFunctor B i).map ((iso F RF η n h_n).hom.app E') =
      (DerivedCategory.homologyFunctor B i).map ((iso F RF η n h_n).hom.app E) ≫
        (DerivedCategory.homologyFunctor B i).map
          (RF.map ((DerivedCategory.TStructure.t.truncGEπ c).app E.obj)) := by
  simpa only [Functor.map_comp] using
    congrArg (DerivedCategory.homologyFunctor B i).map (iso_truncGEπ F RF η n h_n E c)

end BoundedBelow

omit hDefined

/-- Right-derived model uniqueness transports invertibility of the homology of a specified
map. The comparison is the universal-property comparison, with no chosen model isomorphism
among the hypotheses. -/
theorem homologyMap_isIso_iff_of_models
    (RF' : DerivedCategory A ⥤ DerivedCategory B)
    (η' : Functor.Homotopy.toDerived F ⟶
      (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ RF')
    [RF'.IsRightDerivedFunctor η' (HomotopyCategory.quasiIso A (up ℤ))]
    {E E' : DerivedCategory A} (f : E ⟶ E') (i : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor B i).map (RF.map f)) ↔
      IsIso ((DerivedCategory.homologyFunctor B i).map (RF'.map f)) := by
  exact NatIso.isIso_map_iff
    (Functor.isoWhiskerRight
      (Functor.rightDerivedUnique RF RF' η η' (HomotopyCategory.quasiIso A (up ℤ)))
      (DerivedCategory.homologyFunctor B i)) f

end CategoryTheory.Functor.RightDerived.Homotopy

namespace CategoryTheory.Functor.RightAcyclic.Unbounded

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
  [(RightAcyclic.Bounded F).HasMonoEmbedding]
  (RF : DerivedCategory A ⥤ DerivedCategory B)
  (η : Functor.Homotopy.toDerived F ⟶
    (DerivedCategory.Qh : HomotopyCategory A (up ℤ) ⥤ DerivedCategory A) ⋙ RF)
  [hRF : RF.IsRightDerivedFunctor η (HomotopyCategory.quasiIso A (up ℤ))]

include hRF

namespace Vanishes

namespace TruncGE

omit hRF [PreservesFiniteLimits F] in
/-- In the degenerate dimension-zero case, the underived value of an acyclic
object vanishes as well. This is the boundary input for brutal truncation. -/
theorem isZero_obj_of_inDegree_zero
    (h₀ : RightDerived.Bounded.Vanishes.inDegree F 0)
    (X : A) (hX : RightAcyclic.Bounded F X) : IsZero (F.obj X) := by
  let K := (HomotopyCategory.Plus.singleFunctor A 0).obj X
  letI : IsIso ((RightDerived.Bounded.unit F).app K) :=
    (RightDerived.ComputesAt.iff_of_isLocalization F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A) K DerivedCategory.Plus.Qh).mp hX
  let e : (DerivedCategory.singleFunctor B 0).obj (F.obj X) ≅
      DerivedCategory.Plus.ι.obj
        ((RightDerived.Bounded.functor F).obj
          ((DerivedCategory.Plus.singleFunctor A 0).obj X)) :=
    ((toBoundedBelowDerived.singleIso F 0).app X).symm ≪≫
      DerivedCategory.Plus.ι.mapIso (asIso ((RightDerived.Bounded.unit F).app K)) ≪≫
      (RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι).mapIso
        ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso A 0).app X)
  exact (h₀.obj X).of_iso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso B 0).app (F.obj X)).symm ≪≫
      (DerivedCategory.homologyFunctor B 0).mapIso e)

set_option backward.isDefEq.respectTransparency false in
/-- The first comparison in 07K7 (4b), for `c = b - n`: the inclusion of the brutal
truncation of a termwise right-acyclic complex. The case `n = 0` uses `R⁰F = 0`, rather
than the usual strict stable range for brutal truncation. -/
theorem brutalInclusion_homologyMap_isIso
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (L : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F))
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map (DerivedCategory.Q.map
        (_root_.CategoryTheory.CochainComplex.Brutal.Stage.ι L.obj (b - (n : ℤ)))))) := by
  letI : (RightAcyclic.Bounded F).IsClosedUnderIsomorphisms :=
    ⟨fun e h => RightDerived.ComputesAt.of_iso F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso A)
      ((HomotopyCategory.Plus.singleFunctor A 0).mapIso e) h⟩
  let c := b - (n : ℤ)
  let S : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F) :=
    ⟨_root_.CategoryTheory.CochainComplex.Brutal.Stage.obj L.obj c, fun j => by
      by_cases hj : c ≤ j
      · exact (RightAcyclic.Bounded F).prop_of_iso
          (_root_.CategoryTheory.CochainComplex.Brutal.Stage.xIso L.obj c j hj).symm
          (L.property j)
      · exact (RightAcyclic.Bounded F).prop_of_isZero
          (_root_.CategoryTheory.CochainComplex.Brutal.Stage.isZero_X L.obj c j (by omega))⟩
  let f : S.obj ⟶ L.obj := _root_.CategoryTheory.CochainComplex.Brutal.Stage.ι L.obj c
  let fF := (F.mapHomologicalComplex (up ℤ)).map f
  have hcomponent (j : ℤ) (hj : c ≤ j) : IsIso (fF.f j) := by
    have h : IsIso (f.f j) := by
      change IsIso ((_root_.CategoryTheory.CochainComplex.Brutal.Stage.ι L.obj c).f j)
      rw [← _root_.CategoryTheory.CochainComplex.Brutal.Stage.xIso_hom L.obj c j hj]
      infer_instance
    change IsIso (F.map (f.f j))
    infer_instance
  have hq : QuasiIsoAt fF i := by
    rw [quasiIsoAt_iff' fF (i - 1) i (i + 1) (by simp) (by simp)]
    let φ := (HomologicalComplex.shortComplexFunctor' B (up ℤ) (i - 1) i (i + 1)).map fF
    have hmid : IsIso φ.τ₂ := hcomponent i (by dsimp [c]; omega)
    have hnext : IsIso φ.τ₃ := hcomponent (i + 1) (by dsimp [c]; omega)
    have hprev : IsIso φ.τ₁ := by
      by_cases hn : n = 0
      · subst n
        have hS := isZero_obj_of_inDegree_zero F h_n (S.obj.X (i - 1)) (S.property _)
        have hL := isZero_obj_of_inDegree_zero F h_n (L.obj.X (i - 1)) (L.property _)
        exact hS.isIso hL _
      · exact hcomponent (i - 1) (by dsimp [c]; omega)
    exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ
  let H := DerivedCategory.homologyFunctor B i
  let qA := HomotopyCategory.quotient A (up ℤ)
  let T := Functor.Homotopy.toDerived F
  let e : qA ⋙ T ≅ F.mapHomologicalComplex (up ℤ) ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (up ℤ)) DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso B)
  have hF : IsIso (H.map (T.map (qA.map f))) := by
    apply (NatIso.isIso_map_iff (Functor.isoWhiskerRight e H) f).mpr
    apply (NatIso.isIso_map_iff
      (Functor.isoWhiskerLeft (F.mapHomologicalComplex (up ℤ))
        (DerivedCategory.homologyFunctorFactors B i)) f).mpr
    exact (quasiIsoAt_iff_isIso_homologyMap fF i).mp hq
  letI := Termwise.unit_isIso F RF η n h_n S
  letI := Termwise.unit_isIso F RF η n h_n L
  have hnat := congrArg H.map (η.naturality (qA.map f))
  simp only [Functor.map_comp, Functor.comp_map] at hnat
  have hRFmap : IsIso (H.map (RF.map (DerivedCategory.Qh.map (qA.map f)))) := by
    letI : IsIso (H.map (T.map (qA.map f))) := hF
    letI : IsIso (H.map (η.app (qA.obj S.obj)) ≫
        H.map (RF.map (DerivedCategory.Qh.map (qA.map f)))) := by
      rw [← hnat]
      infer_instance
    exact IsIso.of_isIso_comp_left (H.map (η.app (qA.obj S.obj))) _
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso A) (RF ⋙ H)) f).mp hRFmap

set_option backward.isDefEq.respectTransparency false in
/-- Dimension shifting for a single object in degree `c`, evaluated in the supplied
unbounded model. The range includes `n = 0` and both degrees used in the long exact sequence. -/
theorem isZero_homology_single_of_le
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (X : A) (c i : ℤ) (hi : c + (n : ℤ) ≤ i) :
    IsZero ((DerivedCategory.homologyFunctor B i).obj
      (RF.obj ((DerivedCategory.singleFunctor A c).obj X))) := by
  let G := RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι
  let e₁ := ((DerivedCategory.Plus.singleFunctors A).shiftIso (-c) c 0 (by omega)).app X
  let e₂ := G.mapIso e₁.symm ≪≫
    (G.commShiftIso (-c)).app ((DerivedCategory.Plus.singleFunctor A 0).obj X)
  let e₃ := ((DerivedCategory.homologyFunctor B 0).shiftIso (-c) i (i - c)
    (by omega)).app (G.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X))
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - c by omega)
  have hzero : IsZero ((DerivedCategory.homologyFunctor B (i - c)).obj
      (G.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X))) := by
    rw [hm]
    exact (Termwise.Dimension.inDegree_of_le F n h_n m (by omega)).obj X
  have hbounded : IsZero ((DerivedCategory.homologyFunctor B i).obj
      (G.obj ((DerivedCategory.Plus.singleFunctor A c).obj X))) :=
    hzero.of_iso ((DerivedCategory.homologyFunctor B i).mapIso e₂ ≪≫ e₃)
  let e₄ := (RightDerived.Homotopy.BoundedBelow.iso F RF η n h_n).app
    ((DerivedCategory.Plus.singleFunctor A c).obj X)
  let e₅ := RF.mapIso ((DerivedCategory.Plus.singleFunctorιIso A c).app X)
  exact hbounded.of_iso ((DerivedCategory.homologyFunctor B i).mapIso (e₄ ≪≫ e₅)).symm

/-- The same vanishing test for any derived object concentrated in degree `c`.
The single-object presentation is eliminated only in a Prop-valued proof. -/
theorem isZero_homology_of_concentrated
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (c i : ℤ) [E.IsGE c] [E.IsLE c]
    (hi : c + (n : ℤ) ≤ i) :
    IsZero ((DerivedCategory.homologyFunctor B i).obj (RF.obj E)) := by
  obtain ⟨X, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE E c
  exact (isZero_homology_single_of_le F RF η n h_n X c i hi).of_iso
    ((RF ⋙ DerivedCategory.homologyFunctor B i).mapIso e)

set_option backward.isDefEq.respectTransparency false in
/-- Long exact sequence criterion for the second map of a bounded-below triangle
whose first object is concentrated in degree `c`. -/
theorem homologyMap_mor₂_isIso_of_concentrated
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (T : Triangle (DerivedCategory.Plus A))
    (hT : T ∈ distTriang (DerivedCategory.Plus A))
    (c i : ℤ) [T.obj₁.obj.IsGE c] [T.obj₁.obj.IsLE c]
    (hi : c + (n : ℤ) ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map (DerivedCategory.Plus.ι.map T.mor₂))) := by
  let G := RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι
  let V := G.mapTriangle.obj T
  have hV := G.map_distinguished T hT
  have hz (j : ℤ) (hj : c + (n : ℤ) ≤ j) :
      IsZero ((DerivedCategory.homologyFunctor B j).obj V.obj₁) := by
    exact (isZero_homology_of_concentrated F RF η n h_n T.obj₁.obj c j hj).of_iso
      ((DerivedCategory.homologyFunctor B j).mapIso
        ((RightDerived.Homotopy.BoundedBelow.iso F RF η n h_n).app T.obj₁))
  haveI : Mono ((DerivedCategory.homologyFunctor B i).map V.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff V hV i).mpr
      ((hz i hi).eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor B i).map V.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff V hV i (i + 1)).mpr
      ((hz (i + 1) (by omega)).eq_of_tgt _ _)
  apply (RightDerived.Homotopy.BoundedBelow.homologyMap_isIso_iff F RF η n h_n
    T.mor₂ i).mp
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor B i).map V.mor₂)

set_option backward.isDefEq.respectTransparency false in
/-- The second comparison in 07K7 (4b): `σ≥c L ⟶ τ≥c L`. On complexes its kernel is the
image of the incoming differential, placed in degree `c`; dimension shifting and the
long exact sequence give the claimed range. The map is the brutal inclusion followed
by the canonical good-truncation projection. -/
theorem brutalToGood_homologyMap_isIso
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (L : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F))
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map (DerivedCategory.Q.map
          (_root_.CategoryTheory.CochainComplex.Brutal.Stage.ι L.obj (b - (n : ℤ))) ≫
        (DerivedCategory.TStructure.t.truncGEπ (b - (n : ℤ))).app
          (DerivedCategory.Q.obj L.obj)))) := by
  let c := b - (n : ℤ)
  let S := _root_.CategoryTheory.CochainComplex.Brutal.Stage.obj L.obj c
  let f : S ⟶ L.obj := _root_.CategoryTheory.CochainComplex.Brutal.Stage.ι L.obj c
  let g : S ⟶ L.obj.truncGE c := f ≫ L.obj.πTruncGE c
  have hf (j : ℤ) (hj : c ≤ j) : IsIso (f.f j) := by
    change IsIso ((_root_.CategoryTheory.CochainComplex.Brutal.Stage.ι L.obj c).f j)
    rw [← _root_.CategoryTheory.CochainComplex.Brutal.Stage.xIso_hom L.obj c j hj]
    infer_instance
  have hπ (j : ℤ) (hj : c < j) : IsIso ((L.obj.πTruncGE c).f j) := by
    let k : ℕ := (j - c).natAbs
    have hk : (embeddingUpIntGE c).f k = j := by
      change c + (k : ℤ) = j
      dsimp [k]
      rw [Int.natAbs_of_nonneg (by omega)]
      omega
    change IsIso ((HomologicalComplex.πTruncGE L.obj (embeddingUpIntGE c)).f j)
    dsimp only [HomologicalComplex.πTruncGE]
    rw [(embeddingUpIntGE c).isIso_liftExtend_f_iff _ _ hk]
    apply HomologicalComplex.isIso_restrictionToTruncGE'
    rw [boundaryGE_embeddingUpIntGE_iff]
    dsimp [k]
    omega
  have hg (j : ℤ) (hj : c < j) : IsIso (g.f j) := by
    letI := hf j (by omega)
    letI := hπ j hj
    change IsIso (f.f j ≫ (L.obj.πTruncGE c).f j)
    infer_instance
  haveI : Epi g := HomologicalComplex.epi_of_epi_f g (fun j => by
    by_cases hj : c ≤ j
    · letI := hf j hj
      haveI : Epi ((L.obj.πTruncGE c).f j) :=
        inferInstanceAs (Epi ((HomologicalComplex.πTruncGE L.obj (embeddingUpIntGE c)).f j))
      change Epi (f.f j ≫ (L.obj.πTruncGE c).f j)
      infer_instance
    · exact (L.obj.truncGE c).isZero_of_isStrictlyGE c j (by omega) |>.epi _)
  let K := Limits.kernel g
  have hK (j : ℤ) (hj : j ≠ c) : IsZero (K.X j) := by
    by_cases hjc : j < c
    · exact IsZero.of_mono ((kernel.ι g).f j)
        (_root_.CategoryTheory.CochainComplex.Brutal.Stage.isZero_X L.obj c j hjc)
    · letI := hg j (by omega)
      apply IsZero.of_mono_eq_zero ((kernel.ι g).f j)
      apply (cancel_mono (g.f j)).mp
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, zero_comp] using
        congrArg (fun u => u.f j) (kernel.condition g)
  haveI : K.IsStrictlyGE c := (CochainComplex.isStrictlyGE_iff K c).mpr
    (fun j hj => hK j (by omega))
  haveI : K.IsStrictlyLE c := (CochainComplex.isStrictlyLE_iff K c).mpr
    (fun j hj => hK j (by omega))
  haveI : S.IsStrictlyGE c := (CochainComplex.isStrictlyGE_iff S c).mpr
    (fun j hj => _root_.CategoryTheory.CochainComplex.Brutal.Stage.isZero_X L.obj c j hj)
  let C := ShortComplex.kernelSequence g
  have hC : C.ShortExact :=
    { exact := ShortComplex.kernelSequence_exact g
      mono_f := inferInstanceAs (Mono (kernel.ι g))
      epi_g := inferInstanceAs (Epi g) }
  let T₀ := DerivedCategory.triangleOfSES hC
  let K' : DerivedCategory.Plus A := ⟨DerivedCategory.Q.obj K, ⟨c, inferInstance⟩⟩
  let S' : DerivedCategory.Plus A := ⟨DerivedCategory.Q.obj S, ⟨c, inferInstance⟩⟩
  let N' : DerivedCategory.Plus A :=
    ⟨DerivedCategory.Q.obj (L.obj.truncGE c), ⟨c, inferInstance⟩⟩
  let T : Triangle (DerivedCategory.Plus A) :=
    Triangle.mk (ObjectProperty.homMk (DerivedCategory.Q.map (kernel.ι g)) : K' ⟶ S')
      (ObjectProperty.homMk (DerivedCategory.Q.map g) : S' ⟶ N')
      (ObjectProperty.homMk (T₀.mor₃ ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app K'))
  have hT : T ∈ distTriang (DerivedCategory.Plus A) := by
    apply (DerivedCategory.Plus.ι.map_distinguished_iff T).mp
    change Triangle.mk _ _ ((T₀.mor₃ ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app K') ≫
      (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app K') ∈ _
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact DerivedCategory.triangleOfSES_distinguished hC
  haveI : T.obj₁.obj.IsGE c := by change (DerivedCategory.Q.obj K).IsGE c; infer_instance
  haveI : T.obj₁.obj.IsLE c := by change (DerivedCategory.Q.obj K).IsLE c; infer_instance
  have h := homologyMap_mor₂_isIso_of_concentrated F RF η n h_n T hT c i
    (by dsimp [c]; omega)
  let G := RF ⋙ DerivedCategory.homologyFunctor B i
  change IsIso (G.map (DerivedCategory.Q.map g)) at h
  let q := DerivedCategory.TruncGE.qHom L.obj c
  have fac : DerivedCategory.Q.map g =
      (DerivedCategory.Q.map f ≫ (DerivedCategory.TStructure.t.truncGEπ c).app
        (DerivedCategory.Q.obj L.obj)) ≫ q := by
    dsimp [g, q]
    rw [DerivedCategory.Q.map_comp, Category.assoc, DerivedCategory.TruncGE.qHom_fac]
  letI : IsIso (G.map q) := by dsimp [q]; infer_instance
  haveI : IsIso (G.map (DerivedCategory.Q.map f ≫
      (DerivedCategory.TStructure.t.truncGEπ c).app (DerivedCategory.Q.obj L.obj)) ≫
      G.map q) := by rw [← G.map_comp, ← fac]; exact h
  change IsIso (G.map (DerivedCategory.Q.map f ≫
    (DerivedCategory.TStructure.t.truncGEπ c).app (DerivedCategory.Q.obj L.obj)))
  exact IsIso.of_isIso_comp_right (G.map (DerivedCategory.Q.map f ≫
    (DerivedCategory.TStructure.t.truncGEπ c).app (DerivedCategory.Q.obj L.obj))) (G.map q)

set_option backward.isDefEq.respectTransparency false in
/-- The third comparison in 07K7 (4b): `τ≥c L ⟶ τ≥(c+1) L`. The omitted
cohomology object is placed in degree `c`; vanishing of derived degrees at least `n`
makes the canonical comparison invertible on homology in degrees at least `b`. -/
theorem goodSuccessor_homologyMap_isIso
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (L : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F))
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE
        (b - (n : ℤ)) (b - (n : ℤ) + 1) (by omega)).app
          (DerivedCategory.Q.obj L.obj)))) := by
  let c := b - (n : ℤ)
  let t := DerivedCategory.TStructure.t (C := A)
  let E := DerivedCategory.Q.obj L.obj
  let M : DerivedCategory.Plus A := ⟨(t.truncGE c).obj E, ⟨c, inferInstance⟩⟩
  let K : DerivedCategory.Plus A :=
    ⟨(t.truncLT (c + 1)).obj M.obj, ⟨c, inferInstance⟩⟩
  let N : DerivedCategory.Plus A :=
    ⟨(t.truncGE (c + 1)).obj M.obj, ⟨c + 1, inferInstance⟩⟩
  let T : Triangle (DerivedCategory.Plus A) :=
    Triangle.mk (ObjectProperty.homMk ((t.truncLTι (c + 1)).app M.obj) : K ⟶ M)
      (ObjectProperty.homMk ((t.truncGEπ (c + 1)).app M.obj) : M ⟶ N)
      (ObjectProperty.homMk ((t.truncGEδLT (c + 1)).app M.obj ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app K))
  have hT : T ∈ distTriang (DerivedCategory.Plus A) := by
    apply (DerivedCategory.Plus.ι.map_distinguished_iff T).mp
    change Triangle.mk ((t.truncLTι (c + 1)).app M.obj)
      ((t.truncGEπ (c + 1)).app M.obj)
      (((t.truncGEδLT (c + 1)).app M.obj ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).inv.app K) ≫
        (DerivedCategory.Plus.ι.commShiftIso (1 : ℤ)).hom.app K) ∈ _
    erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact t.triangleLTGE_distinguished (c + 1) M.obj
  haveI : t.IsGE M.obj c := by dsimp [M]; infer_instance
  haveI : T.obj₁.obj.IsGE c := by
    change t.IsGE ((t.truncLT (c + 1)).obj M.obj) c
    infer_instance
  haveI : T.obj₁.obj.IsLE c := by
    change t.IsLE ((t.truncLT (c + 1)).obj M.obj) c
    infer_instance
  have h : IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map ((t.truncGEπ (c + 1)).app M.obj))) :=
    homologyMap_mor₂_isIso_of_concentrated F RF η n h_n T hT c i (by dsimp [c]; omega)
  let q := (t.natTransTruncGEOfLE c (c + 1) (by omega)).app E
  have fac : (t.truncGEπ (c + 1)).app M.obj =
      q ≫ (t.truncGE (c + 1)).map ((t.truncGEπ c).app E) := by
    apply t.from_truncGE_obj_ext
    dsimp [q, M]
    rw [← Category.assoc, t.π_natTransTruncGEOfLE_app]
    simpa only [Functor.id_map, Functor.id_obj] using
      ((t.truncGEπ (c + 1)).naturality ((t.truncGEπ c).app E))
  haveI := t.isIso_truncGE_map_truncGEπ_app (c + 1) c (by omega) E
  let G := RF ⋙ DerivedCategory.homologyFunctor B i
  haveI : IsIso (G.map q ≫ G.map ((t.truncGE (c + 1)).map
      ((t.truncGEπ c).app E))) := by
    rw [← G.map_comp, ← fac]
    exact h
  change IsIso (G.map q)
  exact IsIso.of_isIso_comp_right (G.map q)
    (G.map ((t.truncGE (c + 1)).map ((t.truncGEπ c).app E)))

/-- Assemble the three canonical comparisons of 07K7. In particular, the resulting
isomorphism concerns the specified truncation projection, not an arbitrary map between
the two homology objects. -/
theorem homologyMap_isIso_of_termwise
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (L : CochainComplex.TermsIn ℤ (RightAcyclic.Bounded F))
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      (RF.map ((DerivedCategory.TStructure.t.truncGEπ
        (b - (n : ℤ) + 1)).app (DerivedCategory.Q.obj L.obj)))) := by
  let G := RF ⋙ DerivedCategory.homologyFunctor B i
  let s := DerivedCategory.Q.map
    (_root_.CategoryTheory.CochainComplex.Brutal.Stage.ι L.obj (b - (n : ℤ)))
  let p := (DerivedCategory.TStructure.t.truncGEπ (b - (n : ℤ))).app
    (DerivedCategory.Q.obj L.obj)
  let q := (DerivedCategory.TStructure.t.natTransTruncGEOfLE
    (b - (n : ℤ)) (b - (n : ℤ) + 1) (by omega)).app
      (DerivedCategory.Q.obj L.obj)
  letI hs : IsIso (G.map s) := brutalInclusion_homologyMap_isIso F RF η n h_n L b i hi
  letI hsp : IsIso (G.map (s ≫ p)) := brutalToGood_homologyMap_isIso F RF η n h_n L b i hi
  letI hq : IsIso (G.map q) := goodSuccessor_homologyMap_isIso F RF η n h_n L b i hi
  letI hp : IsIso (G.map p) := by
    letI : IsIso (G.map s ≫ G.map p) := by rwa [← G.map_comp]
    exact IsIso.of_isIso_comp_left (G.map s) (G.map p)
  have hpq : p ≫ q = (DerivedCategory.TStructure.t.truncGEπ
      (b - (n : ℤ) + 1)).app (DerivedCategory.Q.obj L.obj) :=
    DerivedCategory.TStructure.t.π_natTransTruncGEOfLE_app _ _ _ _
  change IsIso (G.map _)
  rw [← hpq, G.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 07K7 (4b): if the bounded-below right derived functor vanishes in degree `n`,
truncating below `b - n + 1` does not change right-derived cohomology in degrees at least `b`. -/
@[stacks 07K7]
theorem homologyMap_isIso
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    IsIso
      ((DerivedCategory.homologyFunctor B i).map
        (RF.map
          ((DerivedCategory.TStructure.t.truncGEπ (b - (n : ℤ) + 1)).app E))) := by
  let G := RF ⋙ DerivedCategory.homologyFunctor B i
  let π := (DerivedCategory.TStructure.t (C := A)).truncGEπ (b - (n : ℤ) + 1)
  let P : DerivedCategory A → Prop := fun X => IsIso (G.map (π.app X))
  have transport {X Y : DerivedCategory A} (e : X ≅ Y) (h : P X) : P Y := by
    change IsIso (G.map (π.app X)) at h
    letI : IsIso (G.map (π.app X)) := h
    have htrunc : IsIso (G.map ((DerivedCategory.TStructure.t.truncGE
        (b - (n : ℤ) + 1)).map e.hom)) :=
      (G.mapIso ((DerivedCategory.TStructure.t.truncGE
        (b - (n : ℤ) + 1)).mapIso e)).isIso_hom
    change IsIso (G.map (π.app Y))
    have comm : G.map e.hom ≫ G.map (π.app Y) =
        G.map (π.app X) ≫ G.map ((DerivedCategory.TStructure.t.truncGE
          (b - (n : ℤ) + 1)).map e.hom) := by
      simpa only [Functor.id_obj, Functor.id_map, G.map_comp] using
        congrArg G.map (π.naturality e.hom)
    letI : IsIso (G.map e.hom ≫ G.map (π.app Y)) := by
      rw [comm]
      exact IsIso.comp_isIso' h htrunc
    exact IsIso.of_isIso_comp_left (G.map e.hom) (G.map (π.app Y))
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Q : CochainComplex A ℤ ⥤ DerivedCategory A) E
  obtain ⟨L, α, hα⟩ := Termwise.existsQuasiIsoTo F n h_n K
  letI := hα
  have hL : P (DerivedCategory.Q.obj L.obj) :=
    homologyMap_isIso_of_termwise F RF η n h_n L b i hi
  have hK : P (DerivedCategory.Q.obj K) :=
    transport (asIso (DerivedCategory.Q.map α)).symm hL
  exact transport e hK

/-- The cohomology comparison obtained from lower truncation under finite right-derived
dimension. -/
@[stacks 07K7]
noncomputable def homologyIso
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :=
  @asIso _ _ _ _
    ((DerivedCategory.homologyFunctor B i).map
      (RF.map
        ((DerivedCategory.TStructure.t.truncGEπ (b - (n : ℤ) + 1)).app E)))
    (homologyMap_isIso F RF η n h_n E b i hi)

/-- The forward map of `homologyIso` is the mapped lower-truncation comparison. -/
@[simp]
theorem homologyIso_hom
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    (homologyIso F RF η n h_n E b i hi).hom =
      (DerivedCategory.homologyFunctor B i).map
        (RF.map
          ((DerivedCategory.TStructure.t.truncGEπ (b - (n : ℤ) + 1)).app E)) := rfl

/-- The 07K7 comparison with its bounded-below target evaluated in the canonical model.
The source may be unbounded. The second factor is precisely the inverse model bridge. -/
noncomputable def boundedBelowHomologyIso
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    (DerivedCategory.homologyFunctor B i).obj (RF.obj E) ≅
      (RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι ⋙
        DerivedCategory.homologyFunctor B i).obj
          ⟨(DerivedCategory.TStructure.t.truncGE (b - (n : ℤ) + 1)).obj E,
            ⟨b - (n : ℤ) + 1, inferInstance⟩⟩ :=
  homologyIso F RF η n h_n E b i hi ≪≫
    (DerivedCategory.homologyFunctor B i).mapIso
      ((RightDerived.Homotopy.BoundedBelow.iso F RF η n h_n).symm.app
        ⟨(DerivedCategory.TStructure.t.truncGE (b - (n : ℤ) + 1)).obj E,
          ⟨b - (n : ℤ) + 1, inferInstance⟩⟩)

set_option backward.isDefEq.respectTransparency false in
/-- After the model bridge, the forward map is exactly homology of `RF` applied to the
specified truncation projection, for every unbounded input `E`. -/
theorem boundedBelowHomologyIso_hom_comp
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    let E' : DerivedCategory.Plus A :=
      ⟨(DerivedCategory.TStructure.t.truncGE (b - (n : ℤ) + 1)).obj E,
        ⟨b - (n : ℤ) + 1, inferInstance⟩⟩
    (boundedBelowHomologyIso F RF η n h_n E b i hi).hom ≫
      (DerivedCategory.homologyFunctor B i).map
        ((RightDerived.Homotopy.BoundedBelow.iso F RF η n h_n).hom.app E') =
      (DerivedCategory.homologyFunctor B i).map
        (RF.map ((DerivedCategory.TStructure.t.truncGEπ (b - (n : ℤ) + 1)).app E)) := by
  let E' : DerivedCategory.Plus A :=
    ⟨(DerivedCategory.TStructure.t.truncGE (b - (n : ℤ) + 1)).obj E,
      ⟨b - (n : ℤ) + 1, inferInstance⟩⟩
  let e := (DerivedCategory.homologyFunctor B i).mapIso
    ((RightDerived.Homotopy.BoundedBelow.iso F RF η n h_n).app E')
  let f : (DerivedCategory.homologyFunctor B i).obj (RF.obj E) ⟶
      (DerivedCategory.homologyFunctor B i).obj ((DerivedCategory.Plus.ι ⋙ RF).obj E') :=
    (homologyIso F RF η n h_n E b i hi).hom
  change (f ≫ e.inv) ≫ e.hom = f
  rw [Category.assoc, e.inv_hom_id]
  exact Category.comp_id f

set_option backward.isDefEq.respectTransparency false in
/-- The finite-dimensional lower-truncation cohomology isomorphisms are natural in the
derived object. -/
@[reassoc, stacks 07K7 "finite-dimensional lower-truncation homology comparison naturality"]
theorem homologyIso_hom_naturality
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    {E E' : DerivedCategory A} (f : E ⟶ E') (b i : ℤ) (hi : b ≤ i) :
    (DerivedCategory.homologyFunctor B i).map (RF.map f) ≫
        (homologyIso F RF η n h_n E' b i hi).hom =
      (homologyIso F RF η n h_n E b i hi).hom ≫
        (DerivedCategory.homologyFunctor B i).map
          (RF.map ((DerivedCategory.TStructure.t.truncGE
            (b - (n : ℤ) + 1)).map f)) := by
  simpa only [homologyIso_hom, Functor.comp_map, Functor.map_comp, Functor.id_map,
    Functor.comp_obj, Functor.id_obj] using
    congrArg ((RF ⋙ DerivedCategory.homologyFunctor B i).map)
      ((DerivedCategory.TStructure.t.truncGEπ (b - (n : ℤ) + 1)).naturality f)

set_option backward.isDefEq.respectTransparency false in
/-- The inverse finite-dimensional lower-truncation cohomology comparisons are natural in the
derived object. -/
@[reassoc, stacks 07K7
  "inverse finite-dimensional lower-truncation homology comparison naturality"]
theorem homologyIso_inv_naturality
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n)
    {E E' : DerivedCategory A} (f : E ⟶ E') (b i : ℤ) (hi : b ≤ i) :
    (homologyIso F RF η n h_n E b i hi).inv ≫
        (DerivedCategory.homologyFunctor B i).map (RF.map f) =
      (DerivedCategory.homologyFunctor B i).map
          (RF.map ((DerivedCategory.TStructure.t.truncGE
            (b - (n : ℤ) + 1)).map f)) ≫
        (homologyIso F RF η n h_n E' b i hi).inv := by
  apply (cancel_mono (homologyIso F RF η n h_n E' b i hi).hom).1
  simp only [Category.assoc]
  rw [homologyIso_hom_naturality]
  simp only [Functor.id_obj, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end TruncGE

/-- Finite right-derived dimension `n` shifts upper cohomological bounds by at most `n - 1`. -/
@[stacks 07K7]
theorem mapsLE
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n) :
    Functor.TStructure.MapsLE RF DerivedCategory.TStructure.t
      DerivedCategory.TStructure.t ((n : ℤ) - 1) := by
  intro E b hE
  letI : E.IsLE b := hE
  apply (DerivedCategory.isLE_iff _ _).mpr
  intro i hi
  let c := b + 1
  let E' : DerivedCategory.Plus A :=
    ⟨(DerivedCategory.TStructure.t.truncGE c).obj E, ⟨c, inferInstance⟩⟩
  have hz : IsZero E'.obj :=
    DerivedCategory.TStructure.t.isZero_truncGE_obj_of_isLE b c rfl E
  have hz' : IsZero E' := by
    rw [IsZero.iff_id_eq_zero]
    apply ObjectProperty.hom_ext
    exact hz.eq_of_src _ _
  let G := RightDerived.Bounded.functor F ⋙ DerivedCategory.Plus.ι ⋙
    DerivedCategory.homologyFunctor B i
  have hG : IsZero (G.obj E') := G.map_isZero hz'
  have he : b + (n : ℤ) - (n : ℤ) + 1 = c := by dsimp [c]; omega
  have h := TruncGE.boundedBelowHomologyIso F RF η n h_n E
    (b + (n : ℤ)) i (by omega)
  rw [he] at h
  exact hG.of_iso h

/-- Finite right-derived dimension `n` gives cohomological amplitude `[0, n - 1]`. -/
@[stacks 07K7]
theorem hasAmplitude
    (n : ℕ) (h_n : RightDerived.Bounded.Vanishes.inDegree F n) :
    Functor.TStructure.HasAmplitude RF DerivedCategory.TStructure.t
      DerivedCategory.TStructure.t 0 ((n : ℤ) - 1) := by
  letI := everywhereDefined_of_vanishes F n h_n
  exact ⟨RightDerived.Homotopy.mapsGE F RF η, mapsLE F RF η n h_n⟩

end Vanishes

end CategoryTheory.Functor.RightAcyclic.Unbounded


namespace CategoryTheory.Functor.RightDerived.Cochain

set_option backward.isDefEq.respectTransparency false

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  [IsGrothendieckAbelian.{w} A]
  (F : A ⥤ B) [F.Additive]
  [Functor.HasRightDerivedFunctor (toDerived F)
    (HomologicalComplex.quasiIso A (up ℤ))]

section Triangulated

variable [Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
  (HomotopyCategory.quasiIso A (up ℤ))]

/-- Transport the canonical homotopy Kan-extension shift structure to the actual
cochain total model along its unit-normalized comparison. -/
noncomputable instance commShift : (functor F).CommShift ℤ :=
  Functor.CommShift.ofIso (homotopyIso F) ℤ

/-- The transported shift is the canonical homotopy shift conjugated by the
unit-normalized model identification. -/
theorem commShiftIso_hom_app (n : ℤ) (E : DerivedCategory A) :
    ((functor F).commShiftIso n).hom.app E =
      (homotopyIso F).inv.app (E⟦n⟧) ≫
        ((RightDerived.Homotopy.functor F).commShiftIso n).hom.app E ≫
        ((homotopyIso F).hom.app E)⟦n⟧' := by
  first | rfl | exact Category.assoc _ _ _

/-- The unit-normalized model comparison respects these shift structures. -/
instance homotopyIso_hom_commShift : NatTrans.CommShift (homotopyIso F).hom ℤ :=
  Functor.CommShift.ofIso_compatibility (homotopyIso F) ℤ

/-- The actual cochain model is triangulated for its transported canonical shift. -/
instance isTriangulated : (functor F).IsTriangulated :=
  Functor.isTriangulated_of_iso (homotopyIso F)

end Triangulated

variable [PreservesFiniteLimits F] [(RightAcyclic.Bounded F).HasMonoEmbedding]

omit [IsGrothendieckAbelian.{w} A]
  [Functor.HasRightDerivedFunctor (toDerived F)
    (HomologicalComplex.quasiIso A (up ℤ))] in
/-- Finite dimension supplies the source-definedness needed by the structural API. -/
theorem everywhereDefined_of_inDegree (n : ℕ)
    (hn : RightDerived.Bounded.Vanishes.inDegree F n) :
    Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
  RightAcyclic.Unbounded.everywhereDefined_of_vanishes F n hn

/-- The finite-dimensional truncation comparison for the actual cochain total model. -/
theorem truncGE_homologyMap_isIso (n : ℕ)
    (hn : RightDerived.Bounded.Vanishes.inDegree F n)
    (E : DerivedCategory A) (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor B i).map
      ((functor F).map ((DerivedCategory.TStructure.t.truncGEπ
        (b - (n : ℤ) + 1)).app E))) :=
  RightAcyclic.Unbounded.Vanishes.TruncGE.homologyMap_isIso
    F (functor F) (homotopyUnit F) n hn E b i hi

/-- Finite dimension gives the actual cochain total model amplitude `[0,n-1]`. -/
theorem hasAmplitude_of_inDegree (n : ℕ)
    (hn : RightDerived.Bounded.Vanishes.inDegree F n) :
    Functor.TStructure.HasAmplitude (functor F) DerivedCategory.TStructure.t
      DerivedCategory.TStructure.t 0 ((n : ℤ) - 1) :=
  RightAcyclic.Unbounded.Vanishes.hasAmplitude F (functor F) (homotopyUnit F) n hn

end CategoryTheory.Functor.RightDerived.Cochain
