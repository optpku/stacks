module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Localization
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.Homology.DoubleComplex.HomotopyTotal.Basic
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.QuasiIso
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Evaluation on Cosimplicial Objects

This module gives the simplicial and derived evaluation constructions attached to a
cosimplicial object, together with the pointlike mapping-space condition used by descent and
cohomological descent arguments.
-/

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open ComplexShape
open Opposite
open SSet.stdSimplex (isTerminalObj₀)
open scoped CategoryTheory Simplicial

noncomputable section

universe u v w u' v'

namespace CategoryTheory

namespace Functor

variable {C : Type u} [Category.{v} C]
variable {C' : Type u'} [Category.{v'} C']

/-- Reindex a cosimplicial object along `u : C' ⥤ C`. -/
@[stacks 08QA "cosimplicial reindexing"]
abbrev mapCosimplicialObject (u : C' ⥤ C) (Ubullet : CosimplicialObject C') :
    CosimplicialObject C :=
  ((CosimplicialObject.whiskering C' C).obj u).obj Ubullet

end Functor

namespace CosimplicialObject

namespace Pointlike

variable {C : Type u} [Category.{v} C]

/-- The simplicial set of morphisms from the cosimplicial object `Ubullet` to `U`. -/
@[stacks 08Q9 "cosimplicial mapping simplicial set"]
abbrev homSSet (Ubullet : CosimplicialObject C) (U : C) :
    SSet.{v} :=
  ((Functor.whiskeringLeft SimplexCategoryᵒᵖ Cᵒᵖ (Type v)).obj
      ((cosimplicialSimplicialEquiv C).functor.obj (op Ubullet))).obj
    (yoneda.obj U)

/-- Every mapping simplicial set from `Ubullet` is homotopy equivalent to `Δ[0]`. -/
@[stacks 08Q9 "pointlike cosimplicial mapping spaces"]
def HasHomSpaces (Ubullet : CosimplicialObject C) : Prop :=
  ∀ U : C,
    Nonempty (SimplicialObject.HomotopyEquiv
      (homSSet Ubullet U)
      (Δ[0] : SSet))

/-- The pointlike mapping-space condition is equivalent to the canonical map to `Δ[0]` being a
simplicial homotopy equivalence. -/
@[stacks 08Q9 "pointlike mapping-space criterion"]
theorem hasHomSpaces_iff
    (Ubullet : CosimplicialObject C) :
    HasHomSpaces Ubullet ↔
      ∀ U : C,
        SimplicialObject.IsHomotopyEquivalence
          (isTerminalObj₀.from (homSSet Ubullet U)) := by
  constructor
  · intro h U
    obtain ⟨e⟩ := h U
    have he : e.hom = isTerminalObj₀.from (homSSet Ubullet U) :=
      isTerminalObj₀.hom_ext _ _
    rw [← he]
    exact e.mem_equivalences
  · intro h U
    obtain ⟨e, _⟩ := (HomRel.equivalences_iff
      (SimplicialObject.homotopyRel (Type v))
      (isTerminalObj₀.from (homSSet Ubullet U))).mp (h U)
    exact ⟨e⟩

end Pointlike

namespace Evaluation

variable {C : Type u} [Category.{v} C]
variable (A : Type w) [Category A] [Abelian A]

/-- Evaluation of an `A`-valued presheaf on a cosimplicial object, as a simplicial object of
`A`. -/
@[stacks 08Q9 "cosimplicial evaluation as a simplicial object"]
abbrev simplicial
    (Ubullet : CosimplicialObject C) :
    (Cᵒᵖ ⥤ A) ⥤ SimplicialObject A :=
  (Functor.whiskeringLeft SimplexCategoryᵒᵖ Cᵒᵖ A).obj
    ((cosimplicialSimplicialEquiv C).functor.obj (op Ubullet))

section ColimitAugmentation

variable [HasColimitsOfShape Cᵒᵖ A]

/-- Compatibility of the colimit cocone maps with the simplicial operators of cosimplicial
evaluation. -/
@[stacks 08Q9 "cosimplicial evaluation colimit-cocone compatibility"]
theorem colimitAugmentationApp_naturality
    (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A)
    {Δ Δ' : SimplexCategoryᵒᵖ} (f : Δ ⟶ Δ') :
    ((simplicial A Ubullet).obj F).map f ≫
        colimit.ι F (op (Ubullet.obj Δ'.unop)) =
      colimit.ι F (op (Ubullet.obj Δ.unop)) ≫
        ((SimplicialObject.const A).obj
          ((colim : (Cᵒᵖ ⥤ A) ⥤ A).obj F)).map f := by
  change F.map (Ubullet.map f.unop).op ≫
    colimit.ι F (op (Ubullet.obj Δ'.unop)) =
      colimit.ι F (op (Ubullet.obj Δ.unop)) ≫ 𝟙 _
  simpa only [Category.comp_id] using colimit.w F (Ubullet.map f.unop).op

/-- The canonical augmentation from cosimplicial evaluation of `F` to the constant simplicial
object on `colim.obj F`. Its degreewise maps are the colimit cocone maps. -/
@[stacks 08Q9 "cosimplicial evaluation colimit augmentation component"]
def colimitAugmentationApp
    (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A) :
    (simplicial A Ubullet).obj F ⟶
      (SimplicialObject.const A).obj ((colim : (Cᵒᵖ ⥤ A) ⥤ A).obj F) where
  app Δ := colimit.ι F (op (Ubullet.obj Δ.unop))
  naturality _ _ f := colimitAugmentationApp_naturality A Ubullet F f

/-- Naturality of the cosimplicial-evaluation augmentation in the coefficient presheaf. -/
@[stacks 08Q9 "cosimplicial evaluation colimit augmentation naturality"]
theorem colimitAugmentation_naturality
    (Ubullet : CosimplicialObject C) {F G : Cᵒᵖ ⥤ A} (t : F ⟶ G) :
    (simplicial A Ubullet).map t ≫ colimitAugmentationApp A Ubullet G =
      colimitAugmentationApp A Ubullet F ≫
        (SimplicialObject.const A).map ((colim : (Cᵒᵖ ⥤ A) ⥤ A).map t) := by
  ext Δ
  exact (colimit.ι_map t (op (Ubullet.obj Δ.unop))).symm

/-- The canonical natural augmentation from cosimplicial evaluation to the constant simplicial
object on the presheaf colimit, induced degreewise by the colimit cocone. -/
@[stacks 08Q9 "canonical cosimplicial evaluation augmentation"]
def colimitAugmentation (Ubullet : CosimplicialObject C) :
    simplicial A Ubullet ⟶
      (colim : (Cᵒᵖ ⥤ A) ⥤ A) ⋙ SimplicialObject.const A where
  app F := colimitAugmentationApp A Ubullet F
  naturality _ _ t := colimitAugmentation_naturality A Ubullet t

/-- Cosimplicial evaluation of one presheaf, bundled with its canonical augmentation to the
presheaf colimit. -/
@[stacks 08Q9 "augmented cosimplicial evaluation object"]
def augmentedObj (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A) :
    SimplicialObject.Augmented A where
  left := (simplicial A Ubullet).obj F
  right := (colim : (Cᵒᵖ ⥤ A) ⥤ A).obj F
  hom := colimitAugmentationApp A Ubullet F

/-- The morphism of augmented cosimplicial evaluations induced by a coefficient morphism. -/
@[stacks 08Q9 "augmented cosimplicial evaluation map"]
def augmentedMap (Ubullet : CosimplicialObject C) {F G : Cᵒᵖ ⥤ A} (t : F ⟶ G) :
    augmentedObj A Ubullet F ⟶ augmentedObj A Ubullet G :=
  CommaMorphism.mk ((simplicial A Ubullet).map t)
    ((colim : (Cᵒᵖ ⥤ A) ⥤ A).map t)
    (colimitAugmentation_naturality A Ubullet t)

/-- The augmented evaluation map attached to an identity is the identity. -/
@[stacks 08Q9 "augmented cosimplicial evaluation identity law"]
theorem augmentedMap_id (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A) :
    augmentedMap A Ubullet (𝟙 F) = 𝟙 _ := by
  apply CommaMorphism.ext
  · exact (simplicial A Ubullet).map_id F
  · exact (colim : (Cᵒᵖ ⥤ A) ⥤ A).map_id F

/-- Augmented evaluation maps preserve composition. -/
@[stacks 08Q9 "augmented cosimplicial evaluation composition law"]
theorem augmentedMap_comp
    (Ubullet : CosimplicialObject C) {F G H : Cᵒᵖ ⥤ A}
    (f : F ⟶ G) (g : G ⟶ H) :
    augmentedMap A Ubullet (f ≫ g) =
      augmentedMap A Ubullet f ≫ augmentedMap A Ubullet g := by
  apply CommaMorphism.ext
  · exact (simplicial A Ubullet).map_comp f g
  · exact (colim : (Cᵒᵖ ⥤ A) ⥤ A).map_comp f g

/-- Cosimplicial evaluation with its colimit augmentation, functorial in the coefficient
presheaf. -/
@[stacks 08Q9 "functorial augmented cosimplicial evaluation"]
def augmented (Ubullet : CosimplicialObject C) :
    (Cᵒᵖ ⥤ A) ⥤ SimplicialObject.Augmented A where
  obj F := augmentedObj A Ubullet F
  map t := augmentedMap A Ubullet t
  map_id F := augmentedMap_id A Ubullet F
  map_comp f g := augmentedMap_comp A Ubullet f g

/-- Forgetting the augmentation recovers cosimplicial evaluation. -/
@[simp, stacks 08Q9 "augmented evaluation underlying simplicial functor"]
theorem augmented_comp_drop (Ubullet : CosimplicialObject C) :
    augmented A Ubullet ⋙ SimplicialObject.Augmented.drop = simplicial A Ubullet := rfl

/-- Taking augmentation points recovers the presheaf colimit functor. -/
@[simp, stacks 08Q9 "augmented evaluation point functor"]
theorem augmented_comp_point (Ubullet : CosimplicialObject C) :
    augmented A Ubullet ⋙ SimplicialObject.Augmented.point =
      (colim : (Cᵒᵖ ⥤ A) ⥤ A) := rfl

/-- The canonical chain-level augmentation from the alternating-face complex of cosimplicial
evaluation to the degree-zero complex on the presheaf colimit. -/
@[stacks 08Q9 "cosimplicial evaluation chain augmentation"]
def chainAugmentation (Ubullet : CosimplicialObject C) :
    augmented A Ubullet ⋙ SimplicialObject.Augmented.drop ⋙
          alternatingFaceMapComplex A ⟶
      augmented A Ubullet ⋙ SimplicialObject.Augmented.point ⋙
          ChainComplex.single₀ A :=
  Functor.whiskerLeft (augmented A Ubullet) AlternatingFaceMapComplex.ε

/-- In degree zero the chain augmentation is exactly the presheaf colimit cocone map. -/
@[simp]
theorem chainAugmentation_app_f_zero
    (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A) :
    ((chainAugmentation A Ubullet).app F).f 0 =
      colimit.ι F (op (Ubullet.obj ⦋0⦌)) :=
  AlternatingFaceMapComplex.ε_app_f_zero (augmentedObj A Ubullet F)

/-- The chain augmentation vanishes in positive chain degrees. -/
@[simp]
theorem chainAugmentation_app_f_succ
    (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A) (n : ℕ) :
    ((chainAugmentation A Ubullet).app F).f (n + 1) = 0 :=
  AlternatingFaceMapComplex.ε_app_f_succ (augmentedObj A Ubullet F) n

private theorem homology_eq_of_homotopic
    {X Y : SimplicialObject A} {f g : X ⟶ Y}
    (h : SimplicialObject.Homotopic f g) (n : ℕ) :
    (HomologicalComplex.homologyFunctor A (down ℕ) n).map
        ((alternatingFaceMapComplex A).map f) =
      (HomologicalComplex.homologyFunctor A (down ℕ) n).map
        ((alternatingFaceMapComplex A).map g) := by
  induction h with
  | rel f g h => exact h.some.map_homology_eq n
  | refl f => rfl
  | symm f g _ ih => exact ih.symm
  | trans f g k _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem quasiIso_of_simplicial_homotopyEquiv
    {X Y : SimplicialObject A} (e : SimplicialObject.HomotopyEquiv X Y) :
    QuasiIso ((alternatingFaceMapComplex A).map e.hom) := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let H := alternatingFaceMapComplex A ⋙ HomologicalComplex.homologyFunctor A (down ℕ) n
  have h₁ : H.map e.hom ≫ H.map e.inv = 𝟙 _ := by
    calc
      _ = H.map (e.hom ≫ e.inv) := (H.map_comp _ _).symm
      _ = H.map (𝟙 X) := homology_eq_of_homotopic A e.hom_inv_id n
      _ = _ := H.map_id X
  have h₂ : H.map e.inv ≫ H.map e.hom = 𝟙 _ := by
    calc
      _ = H.map (e.inv ≫ e.hom) := (H.map_comp _ _).symm
      _ = H.map (𝟙 Y) := homology_eq_of_homotopic A e.inv_hom_id n
      _ = _ := H.map_id Y
  exact ⟨⟨H.map e.inv, h₁, h₂⟩⟩

/-- The singleton cocone of a representable presheaf. -/
def representableColimitCocone (U : C) : Cocone (yoneda.obj U) where
  pt := PUnit
  ι := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit }

set_option backward.isDefEq.respectTransparency false in
/-- The singleton cocone is universal: every element of a representable comes from
its identity element. This proof has no smallness restriction on `C`. -/
def representableColimitCoconeIsColimit (U : C) :
    IsColimit (representableColimitCocone U) where
  desc s := ↾fun _ ↦ s.ι.app (op U) (𝟙 U)
  fac s V := by
    ext f
    change s.ι.app (op U) (𝟙 U) = s.ι.app V f
    have h := ConcreteCategory.congr_hom (s.w f.op).symm (𝟙 U)
    change s.ι.app (op U) (𝟙 U) = s.ι.app V (f ≫ 𝟙 U) at h
    simpa only [Category.comp_id] using h
  uniq s m hm := by
    ext ⟨⟩
    exact ConcreteCategory.congr_hom (hm (op U)) (𝟙 U)

/-- The colimit of a representable followed by a colimit-preserving coefficient functor
is its value on a singleton. Both cocones and the comparison are canonical, even when the
indexing category is large. -/
noncomputable def representableColimitIso
    (H : Type v ⥤ A) (U : C) [PreservesColimit (yoneda.obj U) H] :
    colimit (yoneda.obj U ⋙ H) ≅ H.obj PUnit :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (isColimitOfPreserves H (representableColimitCoconeIsColimit U))

omit [Abelian A] in
/-- This comparison sends a colimit leg to the coefficient functor applied to the
unique map from a representable's value to the singleton. -/
@[reassoc (attr := simp)]
theorem ι_representableColimitIso_hom
    (H : Type v ⥤ A) (U : C) [PreservesColimit (yoneda.obj U) H] (V : Cᵒᵖ) :
    colimit.ι (yoneda.obj U ⋙ H) V ≫ (representableColimitIso A H U).hom =
      H.map ((representableColimitCocone U).ι.app V) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom _ _ V

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a free representable has an acyclic canonical augmentation whenever
the mapping spaces are pointlike. More generally, any coefficient functor from sets which
preserves this representable's colimit works. The proof applies the coefficient functor to
the actual contraction of the mapping simplicial set, then uses the constant augmented
complex's extra degeneracy. It does not assume projective acyclicity or a derived functor. -/
theorem chainAugmentation_quasiIso_representable
    (Ubullet : CosimplicialObject C) (hUbullet : Pointlike.HasHomSpaces Ubullet)
    (H : Type v ⥤ A) (U : C) [PreservesColimit (yoneda.obj U) H] :
    QuasiIso ((chainAugmentation A Ubullet).app (yoneda.obj U ⋙ H)) := by
  obtain ⟨e⟩ := hUbullet U
  let T : SimplicialObject (Type v) := (SimplicialObject.const (Type v)).obj PUnit
  let t : IsTerminal T := Functor.isTerminal (fun _ ↦ Types.isTerminalPUnit)
  let i : (Δ[0] : SSet.{v}) ≅ T := isTerminalObj₀.uniqueUpToIso t
  let a : Pointlike.homSSet Ubullet U ⟶ T := e.hom ≫ i.hom
  let b : T ⟶ Pointlike.homSSet Ubullet U := i.inv ≫ e.inv
  have hab : SimplicialObject.Homotopic (a ≫ b) (𝟙 _) := by
    simpa only [SimplicialObject.homotopyRel, a, b, Category.assoc,
      Iso.hom_inv_id_assoc] using e.hom_inv_id
  have hba : SimplicialObject.Homotopic (b ≫ a) (𝟙 _) := by
    apply SimplicialObject.Homotopic.of_eq
    exact t.hom_ext _ _
  let j := Functor.constComp SimplexCategoryᵒᵖ PUnit H
  let eH : SimplicialObject.HomotopyEquiv
      (Pointlike.homSSet Ubullet U ⋙ H) (T ⋙ H) :=
    { hom := Functor.whiskerRight a H
      inv := Functor.whiskerRight b H
      hom_inv_id := by
        simpa only [SimplicialObject.homotopyRel, Functor.whiskerRight_comp, Functor.whiskerRight_id']
          using hab.whiskerRight H
      inv_hom_id := by
        simpa only [SimplicialObject.homotopyRel, Functor.whiskerRight_comp, Functor.whiskerRight_id']
          using hba.whiskerRight H }
  letI := quasiIso_of_simplicial_homotopyEquiv A eH
  let X := (SimplicialObject.Augmented.const (C := A)).obj (H.obj PUnit)
  let k := (SimplicialObject.Augmented.ExtraDegeneracy.const (H.obj PUnit)).homotopyEquiv
  haveI : QuasiIso (AlternatingFaceMapComplex.ε.app X) := k.quasiIso_hom
  have hcomp :
      (chainAugmentation A Ubullet).app (yoneda.obj U ⋙ H) ≫
          (ChainComplex.single₀ A).map (representableColimitIso A H U).hom =
        ((alternatingFaceMapComplex A).map eH.hom ≫
          (alternatingFaceMapComplex A).map j.hom) ≫ AlternatingFaceMapComplex.ε.app X := by
    apply HomologicalComplex.to_single_hom_ext
    simp only [HomologicalComplex.comp_f, chainAugmentation_app_f_zero,
      ChainComplex.single₀_map_f_zero, ι_representableColimitIso_hom,
      alternatingFaceMapComplex_map_f, AlternatingFaceMapComplex.ε_app_f_zero]
    change H.map _ = (H.map (a.app _) ≫ 𝟙 _) ≫ 𝟙 _
    simp only [Category.comp_id]
    congr 1
  haveI : QuasiIso
      ((chainAugmentation A Ubullet).app (yoneda.obj U ⋙ H) ≫
        (ChainComplex.single₀ A).map (representableColimitIso A H U).hom) := by
    rw [hcomp]
    infer_instance
  exact quasiIso_of_comp_right _
    ((ChainComplex.single₀ A).map (representableColimitIso A H U).hom)

/-- Free abelian representables satisfy the row-acyclicity condition without a
projective-acyclicity assumption. -/
theorem chainAugmentation_quasiIso_free_abelian
    (Ubullet : CosimplicialObject C) (hUbullet : Pointlike.HasHomSpaces Ubullet)
    [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}] (U : C) :
    QuasiIso ((chainAugmentation AddCommGrpCat.{v} Ubullet).app
      (yoneda.obj U ⋙ AddCommGrpCat.free)) :=
  chainAugmentation_quasiIso_representable AddCommGrpCat.{v} Ubullet hUbullet
    AddCommGrpCat.free U

/-- The same free-representable computation holds over any coefficient ring. -/
theorem chainAugmentation_quasiIso_free_module
    (R : Type v) [Ring R]
    (Ubullet : CosimplicialObject C) (hUbullet : Pointlike.HasHomSpaces Ubullet)
    [HasColimitsOfShape Cᵒᵖ (ModuleCat.{v} R)] (U : C) :
    QuasiIso ((chainAugmentation (ModuleCat.{v} R) Ubullet).app
      (yoneda.obj U ⋙ ModuleCat.free R)) := by
  letI := (ModuleCat.adj R).leftAdjoint_preservesColimits
  exact chainAugmentation_quasiIso_representable (ModuleCat.{v} R) Ubullet hUbullet
    (ModuleCat.free R) U

/-- Row acyclicity passes to retracts of coefficient presheaves, with both squares
supplied by naturality of the specified chain augmentation. -/
theorem chainAugmentation_quasiIso_of_retract
    (Ubullet : CosimplicialObject C) {F G : Cᵒᵖ ⥤ A} (r : Retract F G)
    [QuasiIso ((chainAugmentation A Ubullet).app G)] :
    QuasiIso ((chainAugmentation A Ubullet).app F) :=
  quasiIso_of_retractArrow ((chainAugmentation A Ubullet).retractArrowApp r)

/-- The acyclicity condition needed to compare evaluation with left derived colimit, for
abelian-group coefficients. It concerns the specified colimit augmentation, not an arbitrary
isomorphism of its endpoints. The pointlike hypothesis contracts evaluation of free
representables; direct sums and retracts then give the statement for projective presheaves.
No existence of a total left derived functor is used here. -/
theorem chainAugmentation_quasiIso_of_projective_abelian
    (Ubullet : CosimplicialObject C)
    (hUbullet : Pointlike.HasHomSpaces Ubullet)
    [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{v}]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{v}) [Projective F] :
    QuasiIso ((chainAugmentation AddCommGrpCat.{v} Ubullet).app F) := sorry

/-- The module version of projective acyclicity for the canonical evaluation augmentation.
Free module presheaves on representables reduce this to the augmented free module complex of
the pointlike mapping simplicial sets. This is a chain-level condition independent of the
existence or choice of a total derived functor. -/
theorem chainAugmentation_quasiIso_of_projective_module
    (R : Type v) [Ring R] (Ubullet : CosimplicialObject C)
    (hUbullet : Pointlike.HasHomSpaces Ubullet)
    [HasColimitsOfShape Cᵒᵖ (ModuleCat.{v} R)]
    (F : Cᵒᵖ ⥤ ModuleCat.{v} R) [Projective F] :
    QuasiIso ((chainAugmentation (ModuleCat.{v} R) Ubullet).app F) := sorry

end ColimitAugmentation

/-- The chain complex obtained by applying the alternating-face construction after evaluation on
a cosimplicial object. -/
@[stacks 08Q9 "cosimplicial evaluation complex"]
abbrev complex (Ubullet : CosimplicialObject C) :
    (Cᵒᵖ ⥤ A) ⥤ ChainComplex A ℕ :=
  simplicial A Ubullet ⋙ alternatingFaceMapComplex A

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Extending the degree-zero chain complex to integer cochain degrees gives the
usual degree-zero cochain complex, with the explicit single-complex comparison. -/
noncomputable def single₀ExtendIso :
    ChainComplex.single₀ A ⋙ ComplexShape.embeddingDownNat.extendFunctor A ≅
      CochainComplex.singleFunctor A (0 : ℤ) :=
  NatIso.ofComponents
    (fun M => HomologicalComplex.extendSingleIso
      ComplexShape.embeddingDownNat M (0 : ℕ) (0 : ℤ) (by simp))
    (by
      intro M N f
      change HomologicalComplex.extendMap
          ((HomologicalComplex.single A (down ℕ) 0).map f)
          ComplexShape.embeddingDownNat ≫ _ =
        _ ≫ (HomologicalComplex.single A (up ℤ) 0).map f
      apply HomologicalComplex.to_single_hom_ext
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
        HomologicalComplex.extendSingleIso_hom_f,
        HomologicalComplex.extendSingleIso_hom_f,
        HomologicalComplex.extendMap_f _ _ (show
          ComplexShape.embeddingDownNat.f (0 : ℕ) = (0 : ℤ) by simp),
        ChainComplex.single₀_map_f_zero, HomologicalComplex.single_map_f_self]
      simp only [Category.assoc, Iso.inv_hom_id_assoc,
        ChainComplex.single₀ObjXSelf, Iso.refl_hom, Category.id_comp, Category.comp_id])

variable [HasDerivedCategory A]

/-- The derived-category realization of cosimplicial evaluation. -/
@[stacks 08Q9 "derived cosimplicial evaluation"]
noncomputable abbrev toDerived (Ubullet : CosimplicialObject C) :
    (Cᵒᵖ ⥤ A) ⥤ DerivedCategory A :=
  complex A Ubullet ⋙
    ComplexShape.embeddingDownNat.extendFunctor A ⋙ DerivedCategory.Q

section BoundedAboveEvaluation

open HomologicalComplex₂

/-- Integer cochain realization of the alternating-face evaluation complex. -/
noncomputable abbrev cochainEvaluation (Ubullet : CosimplicialObject C) :
    (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℤ :=
  complex A Ubullet ⋙ ComplexShape.embeddingDownNat.extendFunctor A

/-- Evaluation has no positive inner degrees. -/
theorem cochainEvaluation_isZero (Ubullet : CosimplicialObject C)
    (F : Cᵒᵖ ⥤ A) (q : ℤ) (hq : 0 < q) :
    IsZero (((cochainEvaluation A Ubullet).obj F).X q) := by
  exact HomologicalComplex.isZero_extend_X _ embeddingDownNat q (by
    intro n
    change -(n : ℤ) ≠ q
    omega)

/-- Finite antidiagonals of evaluation of a bounded-above coefficient complex. -/
theorem evaluation_finiteSupport (Ubullet : CosimplicialObject C)
    (K : HomotopyCategory.Minus (Cᵒᵖ ⥤ A)) :
    HomologicalComplex₂.AntidiagonalSupport.Finite
      (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj K.obj.as) := by
  obtain ⟨b, hb⟩ := K.property
  apply HomologicalComplex₂.AntidiagonalSupport.Finite.of_upperBounds b 0
  · intro p hp
    exact (cochainEvaluation A Ubullet).map_isZero
      (CochainComplex.isZero_of_isStrictlyLE K.obj.as b p hp)
  · intro p q hq
    exact cochainEvaluation_isZero A Ubullet _ q hq

/-- Only finite coproducts are needed for total evaluation on `K⁻`. -/
noncomputable instance evaluation_hasTotal (Ubullet : CosimplicialObject C)
    (K : HomotopyCategory.Minus (Cᵒᵖ ⥤ A)) :
    HasTotal (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj K.obj.as)
      (up ℤ) :=
  HomologicalComplex₂.Total.ColumnTruncation.hasTotal_of_finiteSupport _
    (evaluation_finiteSupport A Ubullet K)

/-- Total evaluation of a specified chain map. -/
noncomputable def evaluationMap (Ubullet : CosimplicialObject C)
    {K L : HomotopyCategory.Minus (Cᵒᵖ ⥤ A)} (f : K.obj.as ⟶ L.obj.as) :
    DerivedCategory.Q.obj
        (total (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj K.obj.as) (up ℤ)) ⟶
      DerivedCategory.Q.obj
        (total (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj L.obj.as) (up ℤ)) :=
  DerivedCategory.Q.map (HomologicalComplex₂.total.map
    (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).map f) (up ℤ))

/-- Total evaluation identifies homotopic coefficient maps. -/
theorem evaluationMap_eq (Ubullet : CosimplicialObject C)
    {K L : HomotopyCategory.Minus (Cᵒᵖ ⥤ A)} {f g : K.obj.as ⟶ L.obj.as}
    (h : homotopic (Cᵒᵖ ⥤ A) (up ℤ) f g) :
    evaluationMap A Ubullet (K := K) (L := L) f = evaluationMap A Ubullet g := by
  obtain ⟨h⟩ := h
  exact DerivedCategory.Q_map_eq_of_homotopy A
    (HomologicalComplex₂.Total.Homotopy.First.of
      ((cochainEvaluation A Ubullet).mapHomotopy h))

/-- Evaluation degreewise and finite-antidiagonal totalization on `K⁻`.
Morphisms are descended by quotient elimination, without choosing chain representatives. -/
noncomputable def homotopyFunctor (Ubullet : CosimplicialObject C) :
    HomotopyCategory.Minus (Cᵒᵖ ⥤ A) ⥤ DerivedCategory A where
  obj K := DerivedCategory.Q.obj
    (total (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj K.obj.as) (up ℤ))
  map {K L} f := Quot.liftOn f.hom (evaluationMap A Ubullet (K := K) (L := L))
    (by
      intro f g h
      exact evaluationMap_eq A Ubullet ((HomRel.compClosure_iff_self _ _ _).mp h))
  map_id K := by
    change evaluationMap A Ubullet (K := K) (L := K) (𝟙 _) = _
    simp [evaluationMap]
  map_comp {K L M} f g := by
    rcases f with ⟨f⟩
    rcases g with ⟨g⟩
    induction f using Quot.inductionOn with | h f =>
      induction g using Quot.inductionOn with | h g =>
        change evaluationMap A Ubullet (K := K) (L := M) (f ≫ g) = _
        simp [evaluationMap, HomologicalComplex₂.total.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Bounded-above evaluation inverts quasi-isomorphisms by the rowwise total comparison. -/
theorem homotopyFunctor_invertsQuasiIso (Ubullet : CosimplicialObject C) :
    (HomotopyCategory.Minus.quasiIso (Cᵒᵖ ⥤ A)).IsInvertedBy
      (homotopyFunctor A Ubullet) := by
  intro K L f hf
  rcases f with ⟨f⟩
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ)).map_surjective f
  haveI : QuasiIso f := by
    change HomotopyCategory.quasiIso _ _
      ((HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ)).map f) at hf
    simpa only [HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomologicalComplex.mem_quasiIso_iff] using hf
  haveI : QuasiIso (HomologicalComplex₂.total.map
      (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).map f) (up ℤ)) := by
    apply HomologicalComplex₂.Total.Map.quasiIso_of_rowwise
      (evaluation_finiteSupport A Ubullet K) (evaluation_finiteSupport A Ubullet L)
    intro q
    by_cases hq : q ≤ 0
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, embeddingDownNat.f n = q := by
        exact ⟨(-q).toNat, by simp; omega⟩
      let R := HomologicalComplex₂.flipFunctor A (up ℤ) (up ℤ)
      let e (M : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
          (R.obj (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj M)).X q ≅
            (((CategoryTheory.evaluation Cᵒᵖ A).obj (op (Ubullet.obj ⦋n⦌))).mapHomologicalComplex (up ℤ)).obj M :=
        HomologicalComplex.Hom.isoOfComponents
          (fun p => ((complex A Ubullet).obj (M.X p)).extendXIso embeddingDownNat hn)
          (by
            intro i j hij
            symm
            change (HomologicalComplex.extendMap ((complex A Ubullet).map (M.d i j))
              embeddingDownNat).f q ≫ _ = _
            rw [HomologicalComplex.extendMap_f _ _ hn]
            simp only [Category.assoc]
            rw [Iso.inv_hom_id]
            simp only [Category.comp_id]
            rfl)
      haveI : QuasiIso
          ((((CategoryTheory.evaluation Cᵒᵖ A).obj (op (Ubullet.obj ⦋n⦌))).mapHomologicalComplex (up ℤ)).map f) :=
        inferInstance
      exact _root_.quasiIso_of_arrow_mk_iso
        ((((CategoryTheory.evaluation Cᵒᵖ A).obj (op (Ubullet.obj ⦋n⦌))).mapHomologicalComplex (up ℤ)).map f) _
        (Arrow.isoMk (e K.obj.as).symm (e L.obj.as).symm (by
          ext p
          change (((complex A Ubullet).obj (K.obj.as.X p)).extendXIso embeddingDownNat hn).inv ≫
            (HomologicalComplex.extendMap ((complex A Ubullet).map (f.f p)) embeddingDownNat).f q = _
          rw [HomologicalComplex.extendMap_f _ _ hn]
          simp only [Iso.inv_hom_id_assoc]
          rfl))
    · have hz (M : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
          IsZero (((HomologicalComplex₂.flipFunctor A (up ℤ) (up ℤ)).obj
            (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj M)).X q) := by
        apply (IsZero.iff_id_eq_zero _).mpr
        ext p
        exact (cochainEvaluation_isZero A Ubullet _ q (by omega)).eq_of_src _ _
      haveI := (hz K.obj.as).isIso (hz L.obj.as)
        (((HomologicalComplex₂.flipFunctor A (up ℤ) (up ℤ)).map
          (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).map f)).f q)
      infer_instance
  change IsIso (evaluationMap A Ubullet (K := K) (L := L) f)
  unfold evaluationMap
  infer_instance

variable [HasDerivedCategory (Cᵒᵖ ⥤ A)]

/-- Bounded-above derived evaluation, obtained by the localization universal property
from degreewise evaluation and coproduct totalization. -/
noncomputable def derivedFunctor (Ubullet : CosimplicialObject C) :
    DerivedCategory.Minus (Cᵒᵖ ⥤ A) ⥤ DerivedCategory A :=
  Localization.lift (homotopyFunctor A Ubullet)
    (homotopyFunctor_invertsQuasiIso A Ubullet)
    (DerivedCategory.Minus.Qh (Cᵒᵖ ⥤ A))

/-- The localization factorization of bounded-above derived evaluation. -/
noncomputable def derivedFunctorFactors (Ubullet : CosimplicialObject C) :
    DerivedCategory.Minus.Qh (Cᵒᵖ ⥤ A) ⋙ derivedFunctor A Ubullet ≅
      homotopyFunctor A Ubullet :=
  Localization.fac (homotopyFunctor A Ubullet)
    (homotopyFunctor_invertsQuasiIso A Ubullet)
    (DerivedCategory.Minus.Qh (Cᵒᵖ ⥤ A))

/-- Totalization of a complex supported in outer degree zero is its unique column.
Both directions are the explicit coproduct inclusion/projection. -/
noncomputable def singleTotalIso [HasCountableCoproducts A] :
    CochainComplex.singleFunctor (CochainComplex A ℤ) 0 ⋙
      HomologicalComplex₂.HomotopyTotal.rawDirect A ≅ 𝟭 (CochainComplex A ℤ) :=
  NatIso.ofComponents
    (fun M => (HomologicalComplex₂.ZeroColumn.Single.singleZeroTotalIso (M := M)).symm)
    (fun f => (HomologicalComplex₂.ZeroColumn.Single.singleZeroTotalIso_inv_naturality f).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting homotopy evaluation to degree zero recovers ordinary evaluation. -/
noncomputable def singleHomotopyFunctorIso (Ubullet : CosimplicialObject C) :
    HomotopyCategory.Minus.singleFunctor (Cᵒᵖ ⥤ A) 0 ⋙
      homotopyFunctor A Ubullet ≅ toDerived A Ubullet := by
  let E := cochainEvaluation A Ubullet
  letI (M : CochainComplex A ℤ) :
      HasTotal ((CochainComplex.singleFunctor (CochainComplex A ℤ) 0).obj M) (up ℤ) :=
    HomologicalComplex₂.Total.ColumnTruncation.hasTotal_of_bounds _ 0 0
      (fun i hi => HomologicalComplex.isZero_single_obj_X (up ℤ) 0 M i (by omega))
  letI (F : Cᵒᵖ ⥤ A) : HasTotal
      ((CochainComplex.singleFunctor (Cᵒᵖ ⥤ A) 0 ⋙ E.mapHomologicalComplex (up ℤ)).obj F) (up ℤ) :=
    evaluation_hasTotal A Ubullet ((HomotopyCategory.Minus.singleFunctor (Cᵒᵖ ⥤ A) 0).obj F)
  letI (F : Cᵒᵖ ⥤ A) : HasTotal
      ((E ⋙ CochainComplex.singleFunctor (CochainComplex A ℤ) 0).obj F) (up ℤ) :=
    HomologicalComplex₂.Total.ColumnTruncation.hasTotal_of_bounds _ 0 0
      (fun i hi => HomologicalComplex.isZero_single_obj_X (up ℤ) 0 (E.obj F) i (by omega))
  let e (F : Cᵒᵖ ⥤ A) := (E.mapCochainComplexSingleFunctor 0).app F
  exact NatIso.ofComponents
    (fun F => DerivedCategory.Q.mapIso
      (HomologicalComplex₂.total.mapIso (e F) (up ℤ) ≪≫
        (HomologicalComplex₂.ZeroColumn.Single.singleZeroTotalIso (M := E.obj F)).symm))
    (by
      intro F G f
      change DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ =
        DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _
      rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
      congr 1
      change total.map _ (up ℤ) ≫
        (total.map (e G).hom (up ℤ) ≫ (ZeroColumn.Single.singleZeroTotalIso (M := E.obj G)).inv) =
        (total.map (e F).hom (up ℤ) ≫ (ZeroColumn.Single.singleZeroTotalIso (M := E.obj F)).inv) ≫ E.map f
      have hn :
          ((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).map
              (((CochainComplex.singleFunctors (Cᵒᵖ ⥤ A)).functor 0).map f) ≫ (e G).hom =
            (e F).hom ≫ (CochainComplex.singleFunctor (CochainComplex A ℤ) 0).map (E.map f) :=
        (E.mapCochainComplexSingleFunctor 0).hom.naturality f
      rw [← Category.assoc, ← HomologicalComplex₂.total.map_comp, hn,
        HomologicalComplex₂.total.map_comp, Category.assoc,
        ← HomologicalComplex₂.ZeroColumn.Single.singleZeroTotalIso_inv_naturality, Category.assoc])

/-- The zero-degree restriction of localized evaluation is ordinary evaluation. -/
noncomputable def singleDerivedFunctorIso (Ubullet : CosimplicialObject C) :
    DerivedCategory.Minus.singleFunctor (Cᵒᵖ ⥤ A) 0 ⋙
      derivedFunctor A Ubullet ≅ toDerived A Ubullet :=
  Functor.isoWhiskerRight
    (DerivedCategory.Minus.singleFunctor.fromHomotopy.iso (Cᵒᵖ ⥤ A) 0).symm
    (derivedFunctor A Ubullet) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (HomotopyCategory.Minus.singleFunctor (Cᵒᵖ ⥤ A) 0)
        (derivedFunctorFactors A Ubullet) ≪≫
      singleHomotopyFunctorIso A Ubullet

end BoundedAboveEvaluation

section DerivedAugmentation

variable [HasColimitsOfShape Cᵒᵖ A]

/-- The canonical colimit augmentation after extending the alternating-face complex to integer
degrees and localizing to the derived category. It retains the explicit augmented source and
target presentations; `augmented_comp_drop` and `augmented_comp_point` identify their underlying
functors with cosimplicial evaluation and colimit. -/
@[stacks 08Q9 "derived cosimplicial evaluation augmentation"]
noncomputable def derivedAugmentation (Ubullet : CosimplicialObject C) :
    augmented A Ubullet ⋙ SimplicialObject.Augmented.drop ⋙
          alternatingFaceMapComplex A ⋙ ComplexShape.embeddingDownNat.extendFunctor A ⋙
          DerivedCategory.Q ⟶
      augmented A Ubullet ⋙ SimplicialObject.Augmented.point ⋙
          ChainComplex.single₀ A ⋙ ComplexShape.embeddingDownNat.extendFunctor A ⋙
          DerivedCategory.Q :=
  Functor.whiskerRight (chainAugmentation A Ubullet)
    (ComplexShape.embeddingDownNat.extendFunctor A ⋙ DerivedCategory.Q)

/-- The degree-zero target of the extended chain augmentation is canonically the
usual degree-zero derived object. -/
noncomputable def single₀ToDerivedIso :
    ChainComplex.single₀ A ⋙ ComplexShape.embeddingDownNat.extendFunctor A ⋙
        DerivedCategory.Q ≅ DerivedCategory.singleFunctor A (0 : ℤ) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (single₀ExtendIso A) DerivedCategory.Q ≪≫
      (DerivedCategory.singleFunctorIsoCompQ A 0).symm

/-- The canonical augmentation of derived cosimplicial evaluation to the degree-zero
presheaf colimit. This is the augmentation to ordinary colimit; the comparison to the
left derived colimit additionally requires descent of total evaluation. -/
noncomputable def toDerivedColimitAugmentation (Ubullet : CosimplicialObject C) :
    toDerived A Ubullet ⟶
      (colim : (Cᵒᵖ ⥤ A) ⥤ A) ⋙ DerivedCategory.singleFunctor A (0 : ℤ) :=
  derivedAugmentation A Ubullet ≫
    Functor.whiskerLeft (colim : (Cᵒᵖ ⥤ A) ⥤ A) (single₀ToDerivedIso A).hom

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-isomorphic chain augmentation becomes invertible after integer extension and
localization. This lemma only inverts the previously specified augmentation. -/
theorem isIso_toDerivedColimitAugmentation
    (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A)
    [QuasiIso ((chainAugmentation A Ubullet).app F)] :
    IsIso ((toDerivedColimitAugmentation A Ubullet).app F) := by
  let f := (chainAugmentation A Ubullet).app F
  haveI : QuasiIso (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat) :=
    inferInstance
  haveI : IsIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat)) := inferInstance
  haveI : IsIso ((single₀ToDerivedIso A).hom.app (colimit F)) := inferInstance
  change IsIso
    (DerivedCategory.Q.map (HomologicalComplex.extendMap f ComplexShape.embeddingDownNat) ≫
      (single₀ToDerivedIso A).hom.app (colimit F))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The comparison obtained by inverting the canonical augmentation when it is a
quasi-isomorphism. Its forward map is the augmentation itself; the inverse is unique.
This identifies evaluation with ordinary colimit only for coefficients satisfying this
acyclicity condition, and makes no assertion identifying arbitrary evaluation with `Lπ!`. -/
noncomputable def colimitComparisonIso
    (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A)
    [QuasiIso ((chainAugmentation A Ubullet).app F)] :
    (toDerived A Ubullet).obj F ≅
      (DerivedCategory.singleFunctor A (0 : ℤ)).obj (colimit F) := by
  exact @asIso _ _ _ _ ((toDerivedColimitAugmentation A Ubullet).app F)
    (isIso_toDerivedColimitAugmentation A Ubullet F)

/-- The forward comparison is exactly the canonical colimit augmentation. -/
@[simp]
theorem colimitComparisonIso_hom
    (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A)
    [QuasiIso ((chainAugmentation A Ubullet).app F)] :
    (colimitComparisonIso A Ubullet F).hom =
      (toDerivedColimitAugmentation A Ubullet).app F := rfl

/-- The comparison commutes with coefficient maps whenever both augmentations are
quasi-isomorphisms. Naturality is inherited from the specified augmentation. -/
@[reassoc]
theorem colimitComparisonIso_hom_naturality
    (Ubullet : CosimplicialObject C) {F G : Cᵒᵖ ⥤ A} (t : F ⟶ G)
    [QuasiIso ((chainAugmentation A Ubullet).app F)]
    [QuasiIso ((chainAugmentation A Ubullet).app G)] :
    (toDerived A Ubullet).map t ≫ (colimitComparisonIso A Ubullet G).hom =
      (colimitComparisonIso A Ubullet F).hom ≫
        (DerivedCategory.singleFunctor A (0 : ℤ)).map (colim.map t) :=
  (toDerivedColimitAugmentation A Ubullet).naturality t

end DerivedAugmentation

section TotalColimitAugmentation

variable [HasColimitsOfShape Cᵒᵖ A]

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory A] in
/-- The two faces have identical composites with the colimit leg. -/
theorem face_difference_colimit [HasCountableCoproducts A]
    (Ubullet : CosimplicialObject C) (F : Cᵒᵖ ⥤ A) :
    (((simplicial A Ubullet).obj F).δ (0 : Fin 2) -
        ((simplicial A Ubullet).obj F).δ (1 : Fin 2)) ≫
      colimit.ι F (op (Ubullet.obj ⦋0⦌)) = 0 := by
  rw [Preadditive.sub_comp]
  change (F.map (Ubullet.map (SimplexCategory.δ (0 : Fin 2))).op ≫ _) -
    (F.map (Ubullet.map (SimplexCategory.δ (1 : Fin 2))).op ≫ _) = 0
  rw [colimit.w, colimit.w]
  exact sub_self _

/-- The integer cochain augmentation, with the usual single-complex target. -/
noncomputable def cochainColimitAugmentation [HasCountableCoproducts A] (Ubullet : CosimplicialObject C) :
    cochainEvaluation A Ubullet ⟶
      (colim : (Cᵒᵖ ⥤ A) ⥤ A) ⋙ CochainComplex.singleFunctor A (0 : ℤ) :=
  Functor.whiskerRight (chainAugmentation A Ubullet)
    (ComplexShape.embeddingDownNat.extendFunctor A) ≫
      Functor.whiskerLeft (colim : (Cᵒᵖ ⥤ A) ⥤ A) (single₀ExtendIso A).hom

/-- Total evaluation before passing to homotopy classes. -/
noncomputable abbrev totalEvaluation [HasCountableCoproducts A] (Ubullet : CosimplicialObject C) :
    CochainComplex (Cᵒᵖ ⥤ A) ℤ ⥤ CochainComplex A ℤ :=
  (cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ) ⋙
    HomologicalComplex₂.HomotopyTotal.rawDirect A

/-- On the summand of bidegree `(m,n)`, use the colimit leg if `n = 0`,
and zero otherwise. The equality of total degrees transports the target. -/
noncomputable def totalColimitAugmentationSummand [HasCountableCoproducts A]
    (Ubullet : CosimplicialObject C) (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ)
    (m n k : ℤ) (h : m + n = k) :
    ((cochainEvaluation A Ubullet).obj (F.X m)).X n ⟶ colimit (F.X k) := by
  by_cases hn : n = 0
  · subst n
    have hm : m = k := by simpa using h
    exact (((complex A Ubullet).obj (F.X m)).extendXIso
      ComplexShape.embeddingDownNat (i := 0) (by simp)).hom ≫
        colimit.ι (F.X m) (op (Ubullet.obj ⦋0⦌)) ≫
          eqToHom (congrArg (fun k => colimit (F.X k)) hm)
  · exact 0

variable [HasCountableCoproducts A]

/-- The degreewise map out of the coproduct total complex. -/
noncomputable def totalColimitAugmentationF
    (Ubullet : CosimplicialObject C) (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ) (k : ℤ) :
    ((totalEvaluation A Ubullet).obj F).X k ⟶ colimit (F.X k) :=
  HomologicalComplex₂.totalDesc
    (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj F)
    (fun m n h => totalColimitAugmentationSummand A Ubullet F m n k h)

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory A] in
/-- The augmentation kills the difference of the two faces; in the outer direction
colimit-cocone naturality intertwines the coefficient differentials. -/
theorem totalColimitAugmentation_comm
    (Ubullet : CosimplicialObject C) (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ)
    (i j : ℤ) :
    ((totalEvaluation A Ubullet).obj F).d i j ≫
        totalColimitAugmentationF A Ubullet F j =
      totalColimitAugmentationF A Ubullet F i ≫
        (((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).obj F).d i j := by
  sorry

/-- The specified canonical map from total evaluation to degreewise colimit. -/
noncomputable def totalColimitAugmentationApp
    (Ubullet : CosimplicialObject C) (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    (totalEvaluation A Ubullet).obj F ⟶
      ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).obj F where
  f := totalColimitAugmentationF A Ubullet F
  comm' i j _ := (totalColimitAugmentation_comm A Ubullet F i j).symm

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory A] in
/-- Naturality in coefficient complexes. -/
theorem totalColimitAugmentation_naturality
    (Ubullet : CosimplicialObject C)
    {F G : CochainComplex (Cᵒᵖ ⥤ A) ℤ} (t : F ⟶ G) :
    (totalEvaluation A Ubullet).map t ≫ totalColimitAugmentationApp A Ubullet G =
      totalColimitAugmentationApp A Ubullet F ≫
        ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ)).map t := by
  sorry

/-- The total colimit augmentation as a natural transformation. -/
noncomputable def totalColimitAugmentation (Ubullet : CosimplicialObject C) :
    totalEvaluation A Ubullet ⟶
      (colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomologicalComplex (up ℤ) where
  app := totalColimitAugmentationApp A Ubullet
  naturality _ _ t := totalColimitAugmentation_naturality A Ubullet t

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory A] in
/-- Computation on every coproduct summand, including the inner degree zero leg. -/
@[reassoc]
theorem ι_totalColimitAugmentation
    (Ubullet : CosimplicialObject C) (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ)
    (m n k : ℤ) (h : m + n = k) :
    HomologicalComplex₂.ιTotal
        (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj F) (up ℤ) m n k h ≫ (totalColimitAugmentationApp A Ubullet F).f k =
      totalColimitAugmentationSummand A Ubullet F m n k h :=
  by
    exact HomologicalComplex₂.ι_totalDesc
      (((cochainEvaluation A Ubullet).mapHomologicalComplex (up ℤ)).obj F)
      (fun a b hab => totalColimitAugmentationSummand A Ubullet F a b k hab) m n h

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory A] in
/-- In inner degree zero the summand map is precisely the colimit cocone leg. -/
@[simp]
theorem totalColimitAugmentationSummand_zero
    (Ubullet : CosimplicialObject C) (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ) (m : ℤ) :
    totalColimitAugmentationSummand A Ubullet F m 0 m (by simp) =
      (((complex A Ubullet).obj (F.X m)).extendXIso
        ComplexShape.embeddingDownNat (i := 0) (by simp)).hom ≫
          colimit.ι (F.X m) (op (Ubullet.obj ⦋0⦌)) := by
  simp [totalColimitAugmentationSummand]
  <;> rfl

omit [HasDerivedCategory A] in
/-- Every summand of nonzero inner degree maps to zero. -/
@[simp]
theorem totalColimitAugmentationSummand_ne_zero
    (Ubullet : CosimplicialObject C) (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ)
    (m n k : ℤ) (h : m + n = k) (hn : n ≠ 0) :
    totalColimitAugmentationSummand A Ubullet F m n k h = 0 := by
  simp [totalColimitAugmentationSummand, hn]

/-- Homotopies of coefficient maps remain compatible with the augmentation.
The homotopy on the target is the degreewise colimit of the given homotopy. -/
noncomputable def totalColimitAugmentationHomotopy
    (Ubullet : CosimplicialObject C)
    {F G : CochainComplex (Cᵒᵖ ⥤ A) ℤ} {f g : F ⟶ G} (h : Homotopy f g) :
    Homotopy
      ((totalEvaluation A Ubullet).map f ≫ totalColimitAugmentationApp A Ubullet G)
      ((totalEvaluation A Ubullet).map g ≫ totalColimitAugmentationApp A Ubullet G) := by
  rw [totalColimitAugmentation_naturality, totalColimitAugmentation_naturality]
  exact ((colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomotopy h).compLeft
    (totalColimitAugmentationApp A Ubullet F)

/-- The augmentation descends to the homotopy category: both endpoint functors
already preserve homotopy, and naturality descends through the quotient. -/
noncomputable def homotopyColimitAugmentation (Ubullet : CosimplicialObject C) :
    (cochainEvaluation A Ubullet).mapHomotopyCategory (up ℤ) ⋙
        HomologicalComplex₂.HomotopyTotal.direct A ⟶
      (colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomotopyCategory (up ℤ) :=
  Quotient.natTransLift (homotopic (Cᵒᵖ ⥤ A) (up ℤ))
    (Functor.whiskerRight (totalColimitAugmentation A Ubullet)
      (HomotopyCategory.quotient A (up ℤ)))

omit [HasDerivedCategory A] in
/-- Factorization through the quotient, on each complex. -/
@[simp]
theorem homotopyColimitAugmentation_app_quotient
    (Ubullet : CosimplicialObject C) (F : CochainComplex (Cᵒᵖ ⥤ A) ℤ) :
    (homotopyColimitAugmentation A Ubullet).app
        ((HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ)).obj F) =
      (HomotopyCategory.quotient A (up ℤ)).map
        (totalColimitAugmentationApp A Ubullet F) := rfl

omit [HasDerivedCategory A] in
/-- The descended natural transformation factors the raw augmentation through the
homotopy quotient, as an equality of natural transformations. -/
theorem homotopyColimitAugmentation_factors (Ubullet : CosimplicialObject C) :
    Functor.whiskerLeft (HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ))
        (homotopyColimitAugmentation A Ubullet) =
      Functor.whiskerRight (totalColimitAugmentation A Ubullet)
        (HomotopyCategory.quotient A (up ℤ)) := by
  ext F
  rfl

/-- The augmentation on bounded-above homotopy objects, before derived localization. -/
noncomputable def minusHomotopyColimitAugmentation (Ubullet : CosimplicialObject C) :
    (HomotopyCategory.minus (Cᵒᵖ ⥤ A)).ι ⋙
        (cochainEvaluation A Ubullet).mapHomotopyCategory (up ℤ) ⋙
          HomologicalComplex₂.HomotopyTotal.direct A ⟶
      (HomotopyCategory.minus (Cᵒᵖ ⥤ A)).ι ⋙
        (colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomotopyCategory (up ℤ) :=
  Functor.whiskerLeft (HomotopyCategory.minus (Cᵒᵖ ⥤ A)).ι
    (homotopyColimitAugmentation A Ubullet)

/-- Restriction to bounded-above homotopy objects, followed by derived localization.
This targets ordinary colimit; comparison with left derived colimit is a separate step. -/
noncomputable def minusColimitAugmentation (Ubullet : CosimplicialObject C) :
    homotopyFunctor A Ubullet ⟶
      (HomotopyCategory.minus (Cᵒᵖ ⥤ A)).ι ⋙
        (colim : (Cᵒᵖ ⥤ A) ⥤ A).mapHomotopyCategory (up ℤ) ⋙ DerivedCategory.Qh where
  app K := DerivedCategory.Q.map (totalColimitAugmentationApp A Ubullet K.obj.as)
  naturality K L f := by
    rcases f with ⟨f⟩
    obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient (Cᵒᵖ ⥤ A) (up ℤ)).map_surjective f
    change DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _ =
      DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    exact congrArg (fun f => DerivedCategory.Q.map f)
      (totalColimitAugmentation_naturality A Ubullet f)

end TotalColimitAugmentation

end Evaluation

end CosimplicialObject

end CategoryTheory
