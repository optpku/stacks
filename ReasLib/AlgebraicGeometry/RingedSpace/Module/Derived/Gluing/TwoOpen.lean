module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.BaseChange.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.MayerVietoris.Hom
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gluing derived modules over two opens

This leaf owns the restriction coherence used to glue derived modules over a two-open cover.
The opens and ambient target are inferred from the local objects and morphisms whenever their
types determine them.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex.HomComplex

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.TwoOpen

open OpenSubspace.Restriction
variable {X : RingedSpace.{u}}

/-! ### Explicit cochain-level gluing data

These constructions apply to strict complex models with a specified overlap isomorphism.
Direct image in this section means degreewise direct image. Comparison with right derived
direct image requires a model condition, as made explicit below.
-/

noncomputable def pushforwardComplex (U : Opens X.carrier) :
    CochainComplex (openSubspaceModuleCategory X U) ℤ ⥤
      CochainComplex (RingedSpace.Modules X) ℤ :=
  letI : (modulePushforwardFromOpen U).Additive := ⟨by intros; rfl⟩
  (modulePushforwardFromOpen U).mapHomologicalComplex (ComplexShape.up ℤ)

abbrev betweenComplex {W U : Opens X.carrier} (h : W ≤ U) :
    CochainComplex (openSubspaceModuleCategory X U) ℤ ⥤
      CochainComplex (openSubspaceModuleCategory X W) ℤ :=
  (moduleRestrictionBetweenOpens X h).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The ordinary adjunction degreewise, using the explicit additivity proof of direct image. -/
noncomputable def cochainOpenAdjunction (U : Opens X.carrier) :
    moduleRestrictionComplexToOpen X U ⊣ pushforwardComplex (X := X) U := by
  letI : (modulePushforwardFromOpen U).Additive := ⟨by intros; rfl⟩
  exact Adjunction.mapHomologicalComplexAdjunction
    (OpenSubspace.Pushforward.adjunction X U) (ComplexShape.up ℤ)

/-- The degreewise comparison between iterated and direct restriction. -/
noncomputable def complexRestrictionCompIso {W U : Opens X.carrier} (h : W ≤ U) :
    moduleRestrictionComplexToOpen X U ⋙ betweenComplex (X := X) h ≅
      moduleRestrictionComplexToOpen X W :=
  Functor.mapHomologicalComplexCompIso (OpenSubspace.Restriction.compIso X h)
    (ComplexShape.up ℤ)

/-- The canonical overlap chain map, defined as the adjoint of the restricted counit.
This is the ordinary-complex counterpart of `toOverlap`. -/
noncomputable def complexToOverlap {W U : Opens X.carrier} (h : W ≤ U)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    (pushforwardComplex (X := X) U).obj A ⟶
      (pushforwardComplex (X := X) W).obj ((betweenComplex (X := X) h).obj A) :=
  (cochainOpenAdjunction (X := X) W).homEquiv _ _
    ((complexRestrictionCompIso (X := X) h).inv.app
        ((pushforwardComplex (X := X) U).obj A) ≫
      (betweenComplex (X := X) h).map
        ((cochainOpenAdjunction (X := X) U).counit.app A))

set_option backward.isDefEq.respectTransparency false in
/-- Adjunction identifies composition with the overlap map with restriction of a local
projection, using the specified restriction comparison. -/
theorem complexToOverlap_localProjection {W U : Opens X.carrier} (h : W ≤ U)
    {F : CochainComplex X.Modules ℤ}
    {A : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    (a : F ⟶ (pushforwardComplex (X := X) U).obj A) :
    (cochainOpenAdjunction (X := X) W).homEquiv _ _
        ((complexRestrictionCompIso (X := X) h).inv.app F ≫
          (betweenComplex (X := X) h).map
            ((moduleRestrictionComplexToOpen X U).map a ≫
              (cochainOpenAdjunction (X := X) U).counit.app A)) =
      a ≫ complexToOverlap h A := by
  have hn := (complexRestrictionCompIso (X := X) h).inv.naturality a
  dsimp only [Functor.comp_map] at hn
  unfold complexToOverlap
  rw [Functor.map_comp, ← Category.assoc, ← hn, Category.assoc]
  exact (cochainOpenAdjunction (X := X) W).homEquiv_naturality_left a _

/-- Strict local complex models and their specified overlap comparison. This does not assert
that degreewise direct image computes right derived direct image. -/
structure ComplexGluingData (X : RingedSpace.{u}) (U V : Opens X.carrier)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ)
    (B : CochainComplex (openSubspaceModuleCategory X V) ℤ) where
  c : (betweenComplex (X := X) (W := U ⊓ V) inf_le_left).obj A ≅
    (betweenComplex (X := X) (W := U ⊓ V) inf_le_right).obj B

namespace ComplexGluingData

variable {U V : Opens X.carrier}
  {A : CochainComplex (openSubspaceModuleCategory X U) ℤ}
  {B : CochainComplex (openSubspaceModuleCategory X V) ℤ}

abbrev toOverlapU (d : ComplexGluingData X U V A B) :
    (pushforwardComplex (X := X) U).obj A ⟶
      (pushforwardComplex (X := X) (U ⊓ V)).obj
        ((betweenComplex (X := X) (W := U ⊓ V) inf_le_right).obj B) :=
  complexToOverlap (X := X) inf_le_left A ≫
    (pushforwardComplex (X := X) (U ⊓ V)).map d.c.hom

abbrev toOverlapV (d : ComplexGluingData X U V A B) :
    (pushforwardComplex (X := X) V).obj B ⟶
      (pushforwardComplex (X := X) (U ⊓ V)).obj
        ((betweenComplex (X := X) (W := U ⊓ V) inf_le_right).obj B) :=
  complexToOverlap (X := X) inf_le_right B

/-- The difference of the two degreewise direct-image comparison maps. -/
def difference (d : ComplexGluingData X U V A B) :
    (pushforwardComplex (X := X) U).obj A ⊞
        (pushforwardComplex (X := X) V).obj B ⟶
      (pushforwardComplex (X := X) (U ⊓ V)).obj
        ((betweenComplex (X := X) (W := U ⊓ V) inf_le_right).obj B) :=
  biprod.desc d.toOverlapU (-d.toOverlapV)

@[simp] theorem difference_fst (d : ComplexGluingData X U V A B) :
    biprod.inl ≫ d.difference = d.toOverlapU := by simp [difference]

@[simp] theorem difference_snd (d : ComplexGluingData X U V A B) :
    biprod.inr ≫ d.difference = -d.toOverlapV := by simp [difference]

end ComplexGluingData

/-- The glued complex is the negative-one shift of the mapping cone of the explicit difference
map.  This is a genuine cochain complex, rather than an object obtained by choosing a triangle. -/
noncomputable def gluedComplex {U V : Opens X.carrier}
    {A : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) :
    CochainComplex (RingedSpace.Modules X) ℤ :=
  CochainComplex.mappingCocone d.difference

/-! ### The cone attached to a specified ambient complex

The following definitions keep the ambient complex as input.  In particular, the
augmentation below is obtained from the mapping-cocone universal construction; no
global object or extension map is selected by choice.
-/

noncomputable def ambientGluingData (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    ComplexGluingData X U V
      ((moduleRestrictionComplexToOpen X U).obj E)
      ((moduleRestrictionComplexToOpen X V).obj E) where
  c := (complexRestrictionCompIso (X := X)
      (W := U ⊓ V) inf_le_left).app E ≪≫
    ((complexRestrictionCompIso (X := X)
      (W := U ⊓ V) inf_le_right).app E).symm

noncomputable def ambientProjection (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    E ⟶
      (pushforwardComplex (X := X) U).obj
          ((moduleRestrictionComplexToOpen X U).obj E) ⊞
        (pushforwardComplex (X := X) V).obj
          ((moduleRestrictionComplexToOpen X V).obj E) :=
  biprod.lift
    ((cochainOpenAdjunction (X := X) U).unit.app E)
    ((cochainOpenAdjunction (X := X) V).unit.app E)

/-- The canonical chain-level null-homotopy of the ambient difference map.

The statement is kept as a named proposition so that the concrete augmentation
below depends on an explicit mathematical obligation rather than on an anonymous
proof hidden in a data definition.
-/
theorem ambientDifferenceHomotopy_comm (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) (i : ℤ) :
    (ambientProjection U V E ≫
        (ambientGluingData U V E).difference).f i =
      dNext i (fun _ _ => 0) + prevD i (fun _ _ => 0) + 0 := by
  sorry

noncomputable def ambientDifferenceHomotopy (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    Homotopy
      (ambientProjection U V E ≫
        (ambientGluingData U V E).difference) 0 :=
  { hom := fun _ _ => 0
    comm := ambientDifferenceHomotopy_comm U V E }

/-- The equation needed by the mapping-cocone lift of the ambient augmentation. -/
theorem ambientAugmentationCondition (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    δ (-1) 0 (-Cochain.ofHomotopy (ambientDifferenceHomotopy U V E)) +
        Cochain.ofHom
          (ambientProjection U V E ≫
            (ambientGluingData U V E).difference) = 0 := by
  sorry

/-- The actual augmentation from a specified ambient complex to its two-open cone model. -/
noncomputable def ambientAugmentation (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    E ⟶ gluedComplex (ambientGluingData U V E) :=
  CochainComplex.mappingCocone.lift
    (ambientGluingData U V E).difference
    (ambientProjection U V E)
    (-Cochain.ofHomotopy (ambientDifferenceHomotopy U V E))
    (ambientAugmentationCondition U V E)

namespace ComplexGluingData

open CochainComplex CochainComplex.HomComplex

variable {U V : Opens X.carrier}
  {A : CochainComplex (openSubspaceModuleCategory X U) ℤ}
  {B : CochainComplex (openSubspaceModuleCategory X V) ℤ}

/-- The fixed mapping-cocone projection onto the two direct images. -/
noncomputable def projection (d : ComplexGluingData X U V A B) :
    gluedComplex d ⟶ (pushforwardComplex (X := X) U).obj A ⊞
      (pushforwardComplex (X := X) V).obj B :=
  CochainComplex.mappingCocone.fst d.difference

/-- Each component of the specified projection has the specified graded section. -/
@[simp] theorem inl_projection_f (d : ComplexGluingData X U V A B) (n : ℤ) :
    (CochainComplex.mappingCocone.inl d.difference).v n n (add_zero n) ≫
      d.projection.f n = 𝟙 _ := by
  simp [projection]

/-- The fixed projection to the direct image from `U`. -/
noncomputable def projectionU (d : ComplexGluingData X U V A B) :
    gluedComplex d ⟶ (pushforwardComplex (X := X) U).obj A :=
  d.projection ≫ biprod.fst

/-- The fixed projection to the direct image from `V`. -/
noncomputable def projectionV (d : ComplexGluingData X U V A B) :
    gluedComplex d ⟶ (pushforwardComplex (X := X) V).obj B :=
  d.projection ≫ biprod.snd

@[simp] theorem inl_projectionU_f (d : ComplexGluingData X U V A B) (n : ℤ) :
    (CochainComplex.mappingCocone.inl d.difference).v n n (add_zero n) ≫
      d.projectionU.f n = (biprod.fst :
        (pushforwardComplex (X := X) U).obj A ⊞
          (pushforwardComplex (X := X) V).obj B ⟶ _).f n := by
  change _ ≫ (d.projection.f n ≫ _) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t ↦ t ≫ (biprod.fst :
      (pushforwardComplex (X := X) U).obj A ⊞
        (pushforwardComplex (X := X) V).obj B ⟶ _).f n)
      (d.inl_projection_f n)).trans (Category.id_comp _))

@[simp] theorem inl_projectionV_f (d : ComplexGluingData X U V A B) (n : ℤ) :
    (CochainComplex.mappingCocone.inl d.difference).v n n (add_zero n) ≫
      d.projectionV.f n = (biprod.snd :
        (pushforwardComplex (X := X) U).obj A ⊞
          (pushforwardComplex (X := X) V).obj B ⟶ _).f n := by
  change _ ≫ (d.projection.f n ≫ _) = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t ↦ t ≫ (biprod.snd :
      (pushforwardComplex (X := X) U).obj A ⊞
        (pushforwardComplex (X := X) V).obj B ⟶ _).f n)
      (d.inl_projection_f n)).trans (Category.id_comp _))

/-- Restrict the fixed projection and apply the ordinary cochain adjunction counit. -/
noncomputable def localProjectionU (d : ComplexGluingData X U V A B) :
    (moduleRestrictionComplexToOpen X U).obj (gluedComplex d) ⟶ A :=
  (moduleRestrictionComplexToOpen X U).map d.projectionU ≫
    (cochainOpenAdjunction (X := X) U).counit.app A

/-- Restrict the fixed projection and apply the ordinary cochain adjunction counit. -/
noncomputable def localProjectionV (d : ComplexGluingData X U V A B) :
    (moduleRestrictionComplexToOpen X V).obj (gluedComplex d) ⟶ B :=
  (moduleRestrictionComplexToOpen X V).map d.projectionV ≫
    (cochainOpenAdjunction (X := X) V).counit.app B

/-- The augmentation projects to the two canonical adjunction units. -/
theorem ambientAugmentation_projection (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    ambientAugmentation U V E ≫ (ambientGluingData U V E).projection =
      ambientProjection U V E := by
  sorry

/-- Restricting the augmentation to `U` is the canonical local adjunction map. -/
theorem ambientAugmentation_localU (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    (moduleRestrictionComplexToOpen X U).map (ambientAugmentation U V E) ≫
        (ambientGluingData U V E).localProjectionU =
      𝟙 ((moduleRestrictionComplexToOpen X U).obj E) := by
  sorry

/-- Restricting the augmentation to `V` is the canonical local adjunction map. -/
theorem ambientAugmentation_localV (U V : Opens X.carrier)
    (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    (moduleRestrictionComplexToOpen X V).map (ambientAugmentation U V E) ≫
        (ambientGluingData U V E).localProjectionV =
      𝟙 ((moduleRestrictionComplexToOpen X V).obj E) := by
  sorry

/-- On a two-open cover, the ambient augmentation is a quasi-isomorphism. -/
theorem ambientAugmentation_quasiIso (U V : Opens X.carrier)
    (hUV : U ⊔ V = ⊤) (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    QuasiIso (ambientAugmentation U V E) := by
  sorry

/-- The specified augmentation becomes an isomorphism after localization. -/
theorem ambientAugmentation_isIso (U V : Opens X.carrier)
    (hUV : U ⊔ V = ⊤) (E : CochainComplex (RingedSpace.Modules X) ℤ) :
    IsIso (DerivedCategory.Q.map (ambientAugmentation U V E)) := by
  letI : QuasiIso (ambientAugmentation U V E) :=
    ambientAugmentation_quasiIso U V hUV E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The second cocone component is the specified null-homotopy cochain, with its actual sign. -/
theorem differential_snd (d : ComplexGluingData X U V A B) :
    δ (-1) 0 (CochainComplex.mappingCocone.snd d.difference) =
      -Cochain.ofHom (d.projection ≫ d.difference) := by
  dsimp only [CochainComplex.mappingCocone.snd, projection, CochainComplex.mappingCocone.fst]
  rw [Cochain.δ_leftShift _ (-1) (-1) 0 (zero_add _) 1 (add_neg_cancel 1)]
  simp only [CochainComplex.mappingCone.δ_snd, Cochain.leftShift_neg,
    Cochain.leftShift_comp_zero_cochain, Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul, neg_neg, Preadditive.neg_comp, Cochain.ofHom_neg,
    Cochain.ofHom_comp, Cocycle.cochain_ofHom_homOf_eq_coe, Cocycle.leftShift_coe]

set_option backward.isDefEq.respectTransparency false in
/-- The two overlap composites agree up to this specified homotopy, rather than strictly
as chain maps. Its degree `-1` cochain is the negative second cocone component. -/
noncomputable def overlapHomotopy (d : ComplexGluingData X U V A B) :
    Homotopy (d.projectionU ≫ d.toOverlapU) (d.projectionV ≫ d.toOverlapV) :=
  (Cochain.equivHomotopy _ _).symm ⟨-CochainComplex.mappingCocone.snd d.difference, by
    rw [δ_neg, d.differential_snd, neg_neg]
    simp only [difference, biprod.desc_eq, Preadditive.comp_add,
      Preadditive.comp_neg, ← Category.assoc, projectionU, projectionV,
      Cochain.ofHom_add, Cochain.ofHom_neg]
    abel⟩

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of the fixed `U` overlap map is its actual restricted projection. -/
theorem localProjectionU_overlap (d : ComplexGluingData X U V A B) :
    (cochainOpenAdjunction (X := X) (U ⊓ V)).homEquiv _ _
        ((complexRestrictionCompIso (X := X) inf_le_left).inv.app (gluedComplex d) ≫
          (betweenComplex (X := X) inf_le_left).map d.localProjectionU ≫ d.c.hom) =
      d.projectionU ≫ d.toOverlapU := by
  dsimp only [localProjectionU]
  rw [← Category.assoc,
    (cochainOpenAdjunction (X := X) (U ⊓ V)).homEquiv_naturality_right]
  exact (congrArg
    (fun t ↦ t ≫ (pushforwardComplex (X := X) (U ⊓ V)).map d.c.hom)
    (complexToOverlap_localProjection (X := X)
      (inf_le_left : U ⊓ V ≤ U) d.projectionU)).trans (Category.assoc _ _ _)

/-- The adjoint of the fixed `V` overlap map is its actual restricted projection. -/
theorem localProjectionV_overlap (d : ComplexGluingData X U V A B) :
    (cochainOpenAdjunction (X := X) (U ⊓ V)).homEquiv _ _
        ((complexRestrictionCompIso (X := X) inf_le_right).inv.app (gluedComplex d) ≫
          (betweenComplex (X := X) inf_le_right).map d.localProjectionV) =
      d.projectionV ≫ d.toOverlapV :=
  complexToOverlap_localProjection inf_le_right d.projectionV

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the specified overlap homotopy gives the actual local gluing square,
with the canonical comparisons for iterated restriction. -/
noncomputable def localOverlapHomotopy (d : ComplexGluingData X U V A B) :
    Homotopy
      ((complexRestrictionCompIso (X := X) inf_le_left).inv.app (gluedComplex d) ≫
        (betweenComplex (X := X) inf_le_left).map d.localProjectionU ≫ d.c.hom)
      ((complexRestrictionCompIso (X := X) inf_le_right).inv.app (gluedComplex d) ≫
        (betweenComplex (X := X) inf_le_right).map d.localProjectionV) := by
  have hu := congrArg
    ((cochainOpenAdjunction (X := X) (U ⊓ V)).homEquiv _ _).symm
    d.localProjectionU_overlap
  have hv := congrArg
    ((cochainOpenAdjunction (X := X) (U ⊓ V)).homEquiv _ _).symm
    d.localProjectionV_overlap
  simp only [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at hu hv
  rw [hu, hv]
  exact ((moduleRestrictionToOpen X (U ⊓ V)).mapHomotopy d.overlapHomotopy).compRight
    ((cochainOpenAdjunction (X := X) (U ⊓ V)).counit.app
      ((betweenComplex (X := X) inf_le_right).obj B))

/-- The specified local gluing square commutes after localization. -/
theorem derived_localOverlap (d : ComplexGluingData X U V A B) :
    DerivedCategory.Q.map
        ((complexRestrictionCompIso (X := X) inf_le_left).inv.app (gluedComplex d) ≫
          (betweenComplex (X := X) inf_le_left).map d.localProjectionU ≫ d.c.hom) =
      DerivedCategory.Q.map
        ((complexRestrictionCompIso (X := X) inf_le_right).inv.app (gluedComplex d) ≫
          (betweenComplex (X := X) inf_le_right).map d.localProjectionV) :=
  DerivedCategory.Q_map_eq_of_homotopy _ d.localOverlapHomotopy

/-- The actual difference equation after passage to the derived category. -/
theorem derived_overlap (d : ComplexGluingData X U V A B) :
    DerivedCategory.Q.map d.projectionU ≫ DerivedCategory.Q.map d.toOverlapU =
      DerivedCategory.Q.map d.projectionV ≫ DerivedCategory.Q.map d.toOverlapV := by
  simpa only [← Functor.map_comp] using
    (DerivedCategory.Q_map_eq_of_homotopy X.Modules d.overlapHomotopy)

/-- The local models, maps, and specified homotopy of the difference square determine a
global chain map. No global extension map is part of the input. -/
noncomputable def map
    {A' : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B' : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) (d' : ComplexGluingData X U V A' B')
    (a : A ⟶ A') (b : B ⟶ B')
    (H : Homotopy
      (d.difference ≫ (pushforwardComplex (X := X) (U ⊓ V)).map
        ((betweenComplex (X := X) inf_le_right).map b))
      (biprod.map ((pushforwardComplex (X := X) U).map a)
        ((pushforwardComplex (X := X) V).map b) ≫ d'.difference)) :
    gluedComplex d ⟶ gluedComplex d' :=
  (shiftFunctor (CochainComplex X.Modules ℤ) (-1 : ℤ)).map
    (CochainComplex.mappingCone.mapOfHomotopy H)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The induced map preserves the fixed projection onto the two local direct images. -/
theorem map_projection
    {A' : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B' : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) (d' : ComplexGluingData X U V A' B')
    (a : A ⟶ A') (b : B ⟶ B')
    (H : Homotopy
      (d.difference ≫ (pushforwardComplex (X := X) (U ⊓ V)).map
        ((betweenComplex (X := X) inf_le_right).map b))
      (biprod.map ((pushforwardComplex (X := X) U).map a)
        ((pushforwardComplex (X := X) V).map b) ≫ d'.difference)) :
    map d d' a b H ≫ d'.projection = d.projection ≫
      biprod.map ((pushforwardComplex (X := X) U).map a)
        ((pushforwardComplex (X := X) V).map b) := by
  have hb (p q : ℤ) (hpq : p + 1 = q) :
      (CochainComplex.mappingCone.mapOfHomotopy H).f p ≫ (CochainComplex.mappingCone.fst d'.difference).1.v p q hpq =
        (CochainComplex.mappingCone.fst d.difference).1.v p q hpq ≫
          (biprod.map ((pushforwardComplex (X := X) U).map a)
            ((pushforwardComplex (X := X) V).map b)).f q := by
    apply CochainComplex.mappingCone.ext_from d.difference q p hpq <;>
      simp [CochainComplex.mappingCone.mapOfHomotopy, Category.assoc]
  apply HomologicalComplex.hom_ext
  intro n
  simpa [map, projection, CochainComplex.mappingCocone.fst,
    Cochain.leftShift_v (n := 1) _ _ _ _ _ n _ (n + -1) (by omega)]
    using hb (n + -1) n (by omega)

/-- The induced global map has the specified `U`-component. -/
theorem map_projectionU
    {A' : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B' : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) (d' : ComplexGluingData X U V A' B')
    (a : A ⟶ A') (b : B ⟶ B')
    (H : Homotopy
      (d.difference ≫ (pushforwardComplex (X := X) (U ⊓ V)).map
        ((betweenComplex (X := X) inf_le_right).map b))
      (biprod.map ((pushforwardComplex (X := X) U).map a)
        ((pushforwardComplex (X := X) V).map b) ≫ d'.difference)) :
    map d d' a b H ≫ d'.projectionU =
      d.projectionU ≫ (pushforwardComplex (X := X) U).map a := by
  rw [projectionU, ← Category.assoc, map_projection]
  simp [projectionU, Category.assoc]

/-- The induced global map has the specified `V`-component. -/
theorem map_projectionV
    {A' : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B' : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) (d' : ComplexGluingData X U V A' B')
    (a : A ⟶ A') (b : B ⟶ B')
    (H : Homotopy
      (d.difference ≫ (pushforwardComplex (X := X) (U ⊓ V)).map
        ((betweenComplex (X := X) inf_le_right).map b))
      (biprod.map ((pushforwardComplex (X := X) U).map a)
        ((pushforwardComplex (X := X) V).map b) ≫ d'.difference)) :
    map d d' a b H ≫ d'.projectionV =
      d.projectionV ≫ (pushforwardComplex (X := X) V).map b := by
  rw [projectionV, ← Category.assoc, map_projection]
  simp [projectionV, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the induced chain map has the prescribed local `U`-component. -/
theorem map_localProjectionU
    {A' : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B' : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) (d' : ComplexGluingData X U V A' B')
    (a : A ⟶ A') (b : B ⟶ B')
    (H : Homotopy
      (d.difference ≫ (pushforwardComplex (X := X) (U ⊓ V)).map
        ((betweenComplex (X := X) inf_le_right).map b))
      (biprod.map ((pushforwardComplex (X := X) U).map a)
        ((pushforwardComplex (X := X) V).map b) ≫ d'.difference)) :
    (moduleRestrictionComplexToOpen X U).map (map d d' a b H) ≫ d'.localProjectionU =
      d.localProjectionU ≫ a := by
  dsimp only [localProjectionU]
  rw [← Category.assoc, ← Functor.map_comp, map_projectionU,
    Functor.map_comp, Category.assoc]
  simpa only [Category.assoc, Functor.comp_map, Functor.id_map] using congrArg
    (fun t ↦ (moduleRestrictionComplexToOpen X U).map d.projectionU ≫ t)
    ((cochainOpenAdjunction (X := X) U).counit.naturality a)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of the induced chain map has the prescribed local `V`-component. -/
theorem map_localProjectionV
    {A' : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B' : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) (d' : ComplexGluingData X U V A' B')
    (a : A ⟶ A') (b : B ⟶ B')
    (H : Homotopy
      (d.difference ≫ (pushforwardComplex (X := X) (U ⊓ V)).map
        ((betweenComplex (X := X) inf_le_right).map b))
      (biprod.map ((pushforwardComplex (X := X) U).map a)
        ((pushforwardComplex (X := X) V).map b) ≫ d'.difference)) :
    (moduleRestrictionComplexToOpen X V).map (map d d' a b H) ≫ d'.localProjectionV =
      d.localProjectionV ≫ b := by
  dsimp only [localProjectionV]
  rw [← Category.assoc, ← Functor.map_comp, map_projectionV,
    Functor.map_comp, Category.assoc]
  simpa only [Category.assoc, Functor.comp_map, Functor.id_map] using congrArg
    (fun t ↦ (moduleRestrictionComplexToOpen X V).map d.projectionV ≫ t)
    ((cochainOpenAdjunction (X := X) V).counit.naturality b)

end ComplexGluingData

/-- The canonical augmentation from degreewise direct image to right derived direct image.
It is a comparison map for every complex, and computes the right derived direct image on
K-injective input complexes. No inverse of this map is chosen here. -/
noncomputable def pushforwardDerivedComparison (U : Opens X.carrier)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    DerivedCategory.Q.obj ((pushforwardComplex (X := X) U).obj A) ⟶
      (modulePushforwardFromOpenDerived U).obj (DerivedCategory.Q.obj A) := by
  letI : (modulePushforwardFromOpen U).Additive := ⟨by intros; rfl⟩
  exact (Functor.KInjectiveModel.unit (modulePushforwardFromOpen U)).app A

/-- Naturality of the canonical ordinary-to-derived direct-image comparison. -/
theorem pushforwardDerivedComparison_naturality (U : Opens X.carrier)
    {A B : CochainComplex (openSubspaceModuleCategory X U) ℤ} (a : A ⟶ B) :
    DerivedCategory.Q.map ((pushforwardComplex (X := X) U).map a) ≫
        pushforwardDerivedComparison U B =
      pushforwardDerivedComparison U A ≫
        (modulePushforwardFromOpenDerived U).map (DerivedCategory.Q.map a) := by
  exact (Functor.KInjectiveModel.unit (modulePushforwardFromOpen U)).naturality a

set_option backward.isDefEq.respectTransparency false in
/-- K-injective input is a sufficient model condition for computing `Rj_*` by degreewise
direct image. The inverse is not used in any of the complex constructions. -/
theorem pushforwardDerivedComparison_isIso (U : Opens X.carrier)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ) [A.IsKInjective] :
    IsIso (pushforwardDerivedComparison U A) := by
  letI : (modulePushforwardFromOpen U).Additive := ⟨by intros; rfl⟩
  let R := CochainComplex.KInjectiveResolution.Construction.replacement
    (openSubspaceModuleCategory X U)
  let η := CochainComplex.KInjectiveResolution.Construction.augmentation
    (openSubspaceModuleCategory X U)
  letI : (R.obj A).IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective _ A
  let a : A ⟶ R.obj A := η.app A
  have hη : QuasiIso a :=
    CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso _ A
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).mp hη
  haveI : QuasiIso (((modulePushforwardFromOpen U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map a) :=
    homotopyEquivalences_le_quasiIso _ _ _
      ⟨(modulePushforwardFromOpen U).mapHomotopyEquiv e,
        congrArg ((modulePushforwardFromOpen U).mapHomologicalComplex _).map he⟩
  change IsIso (𝟙 _ ≫ DerivedCategory.Q.map
    (((modulePushforwardFromOpen U).mapHomologicalComplex (ComplexShape.up ℤ)).map
      a) ≫ (Functor.KInjectiveModel.fac (modulePushforwardFromOpen U)).inv.app A)
  infer_instance

/-- The localized difference formula, followed by the canonical comparison to `Rj_*` on
the overlap. The biproduct comparison on the source is also the specified one. -/
theorem ComplexGluingData.derived_difference {U V : Opens X.carrier}
    {A : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) :
    biprod.desc (DerivedCategory.Q.map biprod.inl) (DerivedCategory.Q.map biprod.inr) ≫
        DerivedCategory.Q.map d.difference ≫
        pushforwardDerivedComparison (U ⊓ V) ((betweenComplex (X := X) inf_le_right).obj B) =
      biprod.desc
        (DerivedCategory.Q.map d.toOverlapU ≫
          pushforwardDerivedComparison (U ⊓ V) ((betweenComplex (X := X) inf_le_right).obj B))
        (-(DerivedCategory.Q.map d.toOverlapV ≫
          pushforwardDerivedComparison (U ⊓ V) ((betweenComplex (X := X) inf_le_right).obj B))) := by
  apply biprod.hom_ext'
  · simp only [biprod.inl_desc_assoc, biprod.inl_desc]
    rw [← Functor.map_comp_assoc, d.difference_fst]
  · simp only [biprod.inr_desc_assoc, biprod.inr_desc]
    rw [← Functor.map_comp_assoc, d.difference_snd, Functor.map_neg,
      Preadditive.neg_comp]

/-- The canonical comparison between the restrictions through `U` and through `V` of an ambient
derived module, both restricted further to `U ⊓ V`. -/
@[stacks 08DG "canonical overlap comparison for two-open derived gluing"]
abbrev overlapIso (U V : Opens X.carrier) (F : ModuleDerived X) :
    (derivedBetween X inf_le_left).obj ((moduleRestrictionToOpenDerived X U).obj F) ≅
      (derivedBetween X inf_le_right).obj ((moduleRestrictionToOpenDerived X V).obj F) :=
  (derivedCompIso X inf_le_left).app F ≪≫
    ((derivedCompIso X inf_le_right).app F).symm

/-- Two restriction isomorphisms realize an ambient derived module as a gluing of local objects
when their overlap square agrees with the prescribed isomorphism. -/
@[stacks 08DG "two-open derived gluing compatibility"]
abbrev IsGluing {U V : Opens X.carrier}
    {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B)
    {F : ModuleDerived X} (eU : (moduleRestrictionToOpenDerived X U).obj F ≅ A)
    (eV : (moduleRestrictionToOpenDerived X V).obj F ≅ B) : Prop :=
  CommSq (overlapIso U V F).hom
    ((derivedBetween X inf_le_left).map eU.hom)
    ((derivedBetween X inf_le_right).map eV.hom) c.hom

/-- The commutative square carried by a two-open gluing witness. -/
@[stacks 08DG "two-open derived gluing square"]
theorem IsGluing.commSq {U V : Opens X.carrier}
    {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    {c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B}
    {F : ModuleDerived X} {eU : (moduleRestrictionToOpenDerived X U).obj F ≅ A}
    {eV : (moduleRestrictionToOpenDerived X V).obj F ≅ B}
    (h : IsGluing c eU eV) :
    CommSq (overlapIso U V F).hom
      ((derivedBetween X inf_le_left).map eU.hom)
      ((derivedBetween X inf_le_right).map eV.hom) c.hom := h

/-- Equational form of the overlap square carried by a two-open gluing witness. -/
@[stacks 08DG "two-open derived gluing equation"]
theorem IsGluing.w {U V : Opens X.carrier}
    {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    {c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B}
    {F : ModuleDerived X} {eU : (moduleRestrictionToOpenDerived X U).obj F ≅ A}
    {eV : (moduleRestrictionToOpenDerived X V).obj F ≅ B}
    (h : IsGluing c eU eV) :
    (overlapIso U V F).hom ≫ (derivedBetween X inf_le_right).map eV.hom =
      (derivedBetween X inf_le_left).map eU.hom ≫ c.hom := CommSq.w h

/-- Local morphisms into an ambient target are compatible when they agree on the overlap after
transport by the prescribed local gluing isomorphism. -/
@[stacks 08DG "compatibility of local morphisms for two-open gluing"]
abbrev Compatible {U V : Opens X.carrier}
    {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B)
    {E : ModuleDerived X} (a : A ⟶ (moduleRestrictionToOpenDerived X U).obj E)
    (b : B ⟶ (moduleRestrictionToOpenDerived X V).obj E) : Prop :=
  CommSq c.hom ((derivedBetween X inf_le_left).map a)
    ((derivedBetween X inf_le_right).map b) (overlapIso U V E).hom

/-- The commutative square carried by compatible local morphisms. -/
@[stacks 08DG "two-open local morphism compatibility square"]
theorem Compatible.commSq {U V : Opens X.carrier}
    {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    {c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B}
    {E : ModuleDerived X} {a : A ⟶ (moduleRestrictionToOpenDerived X U).obj E}
    {b : B ⟶ (moduleRestrictionToOpenDerived X V).obj E}
    (h : Compatible c a b) :
    CommSq c.hom ((derivedBetween X inf_le_left).map a)
      ((derivedBetween X inf_le_right).map b) (overlapIso U V E).hom := h

/-- Equational form of compatibility of local morphisms on the overlap. -/
@[stacks 08DG "two-open local morphism compatibility equation"]
theorem Compatible.w {U V : Opens X.carrier}
    {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    {c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B}
    {E : ModuleDerived X} {a : A ⟶ (moduleRestrictionToOpenDerived X U).obj E}
    {b : B ⟶ (moduleRestrictionToOpenDerived X V).obj E}
    (h : Compatible c a b) :
    c.hom ≫ (derivedBetween X inf_le_right).map b =
      (derivedBetween X inf_le_left).map a ≫ (overlapIso U V E).hom := CommSq.w h

/- The maps used below are defined before any invertibility certificates. -/

/-- The canonical map from the direct image on `U` to the direct image on `W`.
It is adjoint to the restriction of the counit on `U`, with restriction coherence. -/
def toOverlap {W U : Opens X.carrier} (h : W ≤ U) (A : moduleDerivedOnOpen X U) :
    (modulePushforwardFromOpenDerived U).obj A ⟶
      (modulePushforwardFromOpenDerived W).obj ((derivedBetween X h).obj A) :=
  (OpenSubspace.Pushforward.derivedAdjunction X W).homEquiv _ _
    ((derivedCompIso X h).inv.app ((modulePushforwardFromOpenDerived U).obj A) ≫
      (derivedBetween X h).map
        ((OpenSubspace.Pushforward.derivedAdjunction X U).counit.app A))

/-- The local projection associated to a map into the direct image on `U`. -/
def localProjection (U : Opens X.carrier) {F : ModuleDerived X}
    {A : moduleDerivedOnOpen X U} (a : F ⟶ (modulePushforwardFromOpenDerived U).obj A) :
    (moduleRestrictionToOpenDerived X U).obj F ⟶ A :=
  (moduleRestrictionToOpenDerived X U).map a ≫
    (OpenSubspace.Pushforward.derivedAdjunction X U).counit.app A

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint of a local projection restricted to the overlap is its composite
with the canonical direct-image comparison. -/
theorem toOverlap_localProjection {W U : Opens X.carrier} (h : W ≤ U)
    {F : ModuleDerived X} {A : moduleDerivedOnOpen X U}
    (a : F ⟶ (modulePushforwardFromOpenDerived U).obj A) :
    (OpenSubspace.Pushforward.derivedAdjunction X W).homEquiv _ _
        ((derivedCompIso X h).inv.app F ≫
          (derivedBetween X h).map (localProjection U a)) =
      a ≫ toOverlap h A := by
  have hn :
      (moduleRestrictionToOpenDerived X W).map a ≫
          (derivedCompIso X h).inv.app ((modulePushforwardFromOpenDerived U).obj A) =
        (derivedCompIso X h).inv.app F ≫
          (derivedBetween X h).map ((moduleRestrictionToOpenDerived X U).map a) :=
    (derivedCompIso X h).inv.naturality a
  unfold localProjection toOverlap
  rw [Functor.map_comp, ← Category.assoc, ← hn, Category.assoc]
  exact (OpenSubspace.Pushforward.derivedAdjunction X W).homEquiv_naturality_left a _

/-- The two direct images map to the direct image of `B` on the intersection.
The sign makes the fiber's two projections agree through `c`. -/
def gluingDifference {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (modulePushforwardFromOpenDerived U).obj A ⊞
        (modulePushforwardFromOpenDerived V).obj B ⟶
      (modulePushforwardFromOpenDerived (U ⊓ V)).obj
        ((derivedBetween X inf_le_right).obj B) :=
  biprod.desc
    (toOverlap inf_le_left A ≫ (modulePushforwardFromOpenDerived (U ⊓ V)).map c.hom)
    (-toOverlap inf_le_right B)

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The chain-level overlap map is compatible with the specified derived
augmentation.  The final factor is the exact-restriction localization
comparison, so the statement keeps the ordinary and derived overlap targets
distinct. -/
theorem complexToOverlap_forwardAugmentation {W U : Opens X.carrier} (h : W ≤ U)
    (A : CochainComplex (openSubspaceModuleCategory X U) ℤ) :
    DerivedCategory.Q.map (complexToOverlap (X := X) h A) ≫
        pushforwardDerivedComparison W ((betweenComplex (X := X) h).obj A) =
      AlgebraicGeometry.RingedSpace.OpenSubspace.Pushforward.forwardAugmentation X U A ≫
        toOverlap h (DerivedCategory.Q.obj A) ≫
        (modulePushforwardFromOpenDerived W).map
          ((betweenExact X h).obj.mapDerivedCategoryFactors.hom.app A) := by
  unfold toOverlap
  erw [← (OpenSubspace.Pushforward.derivedAdjunction X W).homEquiv_naturality_right,
    ← (OpenSubspace.Pushforward.derivedAdjunction X W).homEquiv_naturality_left]
  apply (OpenSubspace.Pushforward.derivedAdjunction X W).homEquiv _ _ |>.symm.injective
  erw [Equiv.symm_apply_apply]
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  change (moduleRestrictionToOpenDerived X W).map (DerivedCategory.Q.map (complexToOverlap h A)) ≫
      (moduleRestrictionToOpenDerived X W).map (OpenSubspace.Pushforward.forwardAugmentation X W ((betweenComplex h).obj A)) ≫
        (OpenSubspace.Pushforward.derivedAdjunction X W).counit.app _ = _
  erw [OpenSubspace.Pushforward.forwardAugmentation_counit,
    ← Category.assoc, derivedFactors_naturality]
  erw [Category.assoc, ← DerivedCategory.Q.map_comp]
  have hc : (moduleRestrictionComplexToOpen X W).map (complexToOverlap h A) ≫
      (cochainOpenAdjunction (X := X) W).counit.app
        ((betweenComplex (X := X) h).obj A) =
      (complexRestrictionCompIso (X := X) h).inv.app
        ((pushforwardComplex (X := X) U).obj A) ≫
      (betweenComplex (X := X) h).map
        ((cochainOpenAdjunction (X := X) U).counit.app A) := by
    exact ((cochainOpenAdjunction (X := X) W).homEquiv _ _).symm_apply_apply _
  erw [hc, Functor.map_comp]
  have haug := (derivedCompIso X h).inv.naturality
    (OpenSubspace.Pushforward.forwardAugmentation X U A)
  dsimp only [Functor.comp_map] at haug
  erw [← Category.assoc, ← Category.assoc, haug, Category.assoc]
  simp only [Category.assoc]
  erw [← (derivedBetween X h).map_comp_assoc,
    OpenSubspace.Pushforward.forwardAugmentation_counit X U A]
  erw [(derivedBetween X h).map_comp]
  simp only [Category.assoc]
  have hn := (betweenExact X h).obj.mapDerivedCategoryFactors.hom.naturality
    ((cochainOpenAdjunction (X := X) U).counit.app A)
  dsimp only [Functor.comp_map] at hn
  erw [hn]
  have hh := derivedCompIso_hom_app_Q X h
    ((pushforwardComplex (X := X) U).obj A)
  apply (cancel_epi ((derivedCompIso X h).hom.app
    (DerivedCategory.Q.obj ((pushforwardComplex (X := X) U).obj A)))).1
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  simp only [Category.assoc]
  erw [reassoc_of% hh]
  simp [complexRestrictionCompIso, Category.assoc, ← Functor.map_comp]
  erw [Iso.hom_inv_id_app_assoc] <;> rfl



set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The localized signed difference is the derived `gluingDifference`, after
transporting the overlap target through the canonical exact-restriction
factor. -/
theorem ComplexGluingData.derived_difference_eq_gluingDifference
    {U V : Opens X.carrier}
    {A : CochainComplex (openSubspaceModuleCategory X U) ℤ}
    {B : CochainComplex (openSubspaceModuleCategory X V) ℤ}
    (d : ComplexGluingData X U V A B) :
    let c' :=
      (betweenExact X (show U ⊓ V ≤ U from inf_le_left)).obj.mapDerivedCategoryFactors.app A ≪≫
        (DerivedCategory.Q.mapIso d.c) ≪≫
        ((betweenExact X (show U ⊓ V ≤ V from inf_le_right)).obj.mapDerivedCategoryFactors.app B).symm
    biprod.map (AlgebraicGeometry.RingedSpace.OpenSubspace.Pushforward.forwardAugmentation X U A)
      (AlgebraicGeometry.RingedSpace.OpenSubspace.Pushforward.forwardAugmentation X V B) ≫
        gluingDifference (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B) c' ≫
        (modulePushforwardFromOpenDerived (U ⊓ V)).map
          ((betweenExact X (show U ⊓ V ≤ V from inf_le_right)).obj.mapDerivedCategoryFactors.hom.app B) =
      biprod.desc (DerivedCategory.Q.map biprod.inl) (DerivedCategory.Q.map biprod.inr) ≫
        DerivedCategory.Q.map d.difference ≫
        pushforwardDerivedComparison (U ⊓ V) ((betweenComplex (X := X) inf_le_right).obj B) := by
  dsimp only
  erw [d.derived_difference]
  apply biprod.hom_ext'
  · simp only [biprod.inl_map_assoc, gluingDifference, biprod.inl_desc_assoc,
      biprod.inl_desc, Category.assoc]
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom]
    erw [← Functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    erw [Functor.map_comp]
    erw [Category.comp_id]
    try simp only [Category.assoc]
    erw [← reassoc_of% complexToOverlap_forwardAugmentation (X := X) inf_le_left A]
    dsimp only [ComplexGluingData.toOverlapU]
    erw [DerivedCategory.Q.map_comp (complexToOverlap (X := X) inf_le_left A)
      ((pushforwardComplex (X := X) (U ⊓ V)).map d.c.hom)]
    simpa only [Category.assoc, pushforwardDerivedComparison, pushforwardComplex,
      OpenSubspace.Pushforward.forwardAugmentation] using congrArg
      (fun t ↦ DerivedCategory.Q.map (complexToOverlap (X := X) inf_le_left A) ≫ t)
      (OpenSubspace.Pushforward.forwardAugmentation_naturality X (U ⊓ V) d.c.hom).symm
  · simp only [biprod.inr_map_assoc, gluingDifference, biprod.inr_desc_assoc,
      biprod.inr_desc, Category.assoc, Preadditive.comp_neg, Preadditive.neg_comp]
    erw [← complexToOverlap_forwardAugmentation]



/-! ### The fixed comparisons for the row restricted to `U` -/

section LeftRow

open OpenSubspace.BaseChange

attribute [local instance] OpenSubspace.Restriction.additive
  OpenSubspace.Restriction.preservesFiniteLimits
  OpenSubspace.Restriction.preservesFiniteColimits

local instance leftRestriction_preservesBinaryBiproducts (U : Opens X.carrier) :
    PreservesBinaryBiproducts (moduleRestrictionToOpenDerived X U) := by
  letI : PreservesColimitsOfSize.{0, 0} (moduleRestrictionToOpenDerived X U) :=
    (OpenSubspace.Pushforward.derivedAdjunction X U).leftAdjoint_preservesColimits
  exact CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts _

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The overlap map is the unit for restriction to the preimage open, after
the specified intersection transport and the existing `derivedCompIso`. -/
theorem toOverlap_intersectionPreimagePushforwardIso (U V : Opens X.carrier)
    (B : moduleDerivedOnOpen X V) :
    toOverlap (inf_le_right : U ⊓ V ≤ V) B ≫
        (intersectionPreimagePushforwardIso X U V).hom.app
          ((derivedBetween X inf_le_right).obj B) =
      (modulePushforwardFromOpenDerived V).map
        (((OpenSubspace.Pushforward.derivedAdjunction (X.restrict V.isOpenEmbedding)
            (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).unit.app B) ≫
          (modulePushforwardFromOpenDerived
            (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).map
              (intersectionPreimageRestrictionObjIso X U V B).hom) := by
  let P := preimageOpen (X.ofRestrict V.isOpenEmbedding) U
  let R := moduleRestrictionToOpenDerived (X.restrict V.isOpenEmbedding) P
  let e := intersectionPreimageDerivedEquivalence X U V
  let q := intersectionPreimageRestrictionIso X U V
  let aV := OpenSubspace.Pushforward.derivedAdjunction X V
  let aP := OpenSubspace.Pushforward.derivedAdjunction (X.restrict V.isOpenEmbedding) P
  let aW := OpenSubspace.Pushforward.derivedAdjunction X (U ⊓ V)
  let a := (aV.comp aP).comp e.toAdjunction
  let ε := aV.counit.app B
  have hn := q.hom.naturality ε
  dsimp only [Functor.comp_map] at hn
  have hh :
      (intersectionPreimageCompIso X U V).inv.app
          ((modulePushforwardFromOpenDerived V).obj B) ≫
        e.functor.map (R.map ε) ≫ q.hom.app B =
      (derivedCompIso X (inf_le_right : U ⊓ V ≤ V)).inv.app
          ((modulePushforwardFromOpenDerived V).obj B) ≫
        (derivedBetween X inf_le_right).map ε := by
    simp only [intersectionPreimageCompIso, Iso.trans_inv, NatTrans.comp_app,
      Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
      Functor.associator_inv_app, Category.comp_id, Category.assoc]
    erw [hn, Iso.inv_hom_id_app_assoc]
  have ht := Adjunction.rightAdjointIsoOfLeftIso_homEquiv_apply
    (intersectionPreimageCompIso X U V).symm aW a
    ((modulePushforwardFromOpenDerived V).obj B)
    ((derivedBetween X inf_le_right).obj B)
    (e.functor.map (R.map ε) ≫ q.hom.app B)
  rw [Iso.symm_hom, hh] at ht
  change toOverlap (inf_le_right : U ⊓ V ≤ V) B ≫
    (intersectionPreimagePushforwardIso X U V).hom.app _ = _ at ht
  rw [ht]
  dsimp only [a]
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
  change (aV.homEquiv _ _) ((aP.homEquiv _ _)
    ((e.toAdjunction.homEquiv _ _) (e.functor.map (R.map ε) ≫ q.hom.app B))) = _
  rw [e.toAdjunction.homEquiv_naturality_left,
    aP.homEquiv_naturality_left, aV.homEquiv_naturality_right]
  rw [show ε = (aV.homEquiv _ _).symm
      (𝟙 ((modulePushforwardFromOpenDerived V).obj B)) from (aV.homEquiv_symm_id B).symm]
  erw [Equiv.apply_symm_apply, Category.id_comp]
  simp only [Adjunction.homEquiv_unit]
  rfl

/-- The common local overlap target, expressed on the actual preimage-open
model of the canonical open base-change square. -/
abbrev overlapImageInLeft (U V : Opens X.carrier)
    (K : moduleDerivedOnOpen X (U ⊓ V)) : moduleDerivedOnOpen X U :=
  (moduleDerivedPushforward
    (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).obj
      ((intersectionPreimageDerivedEquivalence X U V).inverse.obj K)

/-- Restrict direct image from the actual intersection to `U`: first use the
fixed adjoint comparison, then the fixed base-change mate, then the counit
for the preimage open. All three factors have specified inverses. -/
def overlapImageRestrictionIso (U V : Opens X.carrier)
    (K : moduleDerivedOnOpen X (U ⊓ V)) :
    (moduleRestrictionToOpenDerived X U).obj
        ((modulePushforwardFromOpenDerived (U ⊓ V)).obj K) ≅
      overlapImageInLeft U V K :=
  (moduleRestrictionToOpenDerived X U).mapIso
      ((intersectionPreimagePushforwardIso X U V).app K) ≪≫
    (derivedOpenBaseChangeIso V U).app
      ((modulePushforwardFromOpenDerived
        (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).obj
          ((intersectionPreimageDerivedEquivalence X U V).inverse.obj K)) ≪≫
    (moduleDerivedPushforward
      (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).mapIso
        ((OpenSubspace.Pushforward.derivedCounitIso (X.restrict V.isOpenEmbedding)
          (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).app
            ((intersectionPreimageDerivedEquivalence X U V).inverse.obj K))

/-- The other summand restricted to `U`, with precisely the same overlap
target and the specified canonical open-base-change comparison. -/
def otherSummandRestrictionIso (U V : Opens X.carrier) (B : moduleDerivedOnOpen X V) :
    (moduleRestrictionToOpenDerived X U).obj
        ((modulePushforwardFromOpenDerived V).obj B) ≅
      overlapImageInLeft U V ((derivedBetween X inf_le_right).obj B) :=
  (derivedOpenBaseChangeIso V U).app B ≪≫
    (moduleDerivedPushforward
      (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).mapIso
        (intersectionPreimageRestrictionObjIso X U V B)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Before the final intersection transport, the other-summand comparison
computes the actual right-derived augmentation of the original open square. -/
theorem otherSummandRestrictionIso_augmentation (U V : Opens X.carrier)
    (B : CochainComplex (openSubspaceModuleCategory X V) ℤ) :
    (moduleRestrictionToOpenDerived X U).map
        (OpenSubspace.Pushforward.forwardAugmentation X V B) ≫
        (otherSummandRestrictionIso U V (DerivedCategory.Q.obj B)).hom ≫
        (moduleDerivedPushforward
          (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).map
            ((intersectionPreimageRestrictionObjIso X U V (DerivedCategory.Q.obj B)).inv ≫
              (moduleRestrictionToOpenDerivedFactors (X.restrict V.isOpenEmbedding)
                (preimageOpen (X.ofRestrict V.isOpenEmbedding) U) B).hom) =
      (moduleRestrictionToOpenDerivedFactors X U
        (((modulePushforwardFromOpen V).mapHomologicalComplex (ComplexShape.up ℤ)).obj B)).hom ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (canonicalComparison (X.ofRestrict V.isOpenEmbedding) U)
            (ComplexShape.up ℤ)).app B) ≫
        (moduleDerivedPushforward.unit
          (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).app
            ((moduleRestrictionComplexToOpen (X.restrict V.isOpenEmbedding)
              (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).obj B) := by
  simp only [otherSummandRestrictionIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.map_hom_inv_id_assoc]
  exact derivedOpenBaseChangeIso_augmentation X U V B

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The other-summand comparison has the specified unit normalization of
the canonical mate; the inverse intersection transport only changes its model. -/
theorem otherSummandRestrictionIso_unit (U V : Opens X.carrier) (E : ModuleDerived X) :
    (moduleRestrictionToOpenDerived X U).map
        ((OpenSubspace.Pushforward.derivedAdjunction X V).unit.app E) ≫
        (otherSummandRestrictionIso U V
          ((moduleRestrictionToOpenDerived X V).obj E)).hom ≫
        (moduleDerivedPushforward
          (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).map
            ((intersectionPreimageRestrictionObjIso X U V
              ((moduleRestrictionToOpenDerived X V).obj E)).inv ≫
              (moduleRestrictionToOpenDerived (X.restrict V.isOpenEmbedding)
                (preimageOpen (X.ofRestrict V.isOpenEmbedding) U)).map
                  ((OpenSubspace.Restriction.derivedPullbackComparison X V).app E)) =
      (moduleDerivedAdjunction
        (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).unit.app
          ((moduleRestrictionToOpenDerived X U).obj E) ≫
        (moduleDerivedPushforward
          (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)).map
            ((derivedPullbackSquare (X.ofRestrict V.isOpenEmbedding) U).app E) := by
  simp only [otherSummandRestrictionIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    Iso.map_hom_inv_id_assoc]
  exact derivedOpenBaseChangeIso_unit X U V E

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The obvious overlap map is the identity under the two fixed comparisons.
The calculation uses naturality of the specified mate and the preimage-open
adjunction triangle; no comparison or invertibility is an input. -/
theorem toOverlap_otherSummandRestrictionIso (U V : Opens X.carrier)
    (B : moduleDerivedOnOpen X V) :
    (moduleRestrictionToOpenDerived X U).map
        (toOverlap (inf_le_right : U ⊓ V ≤ V) B) ≫
        (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom =
      (otherSummandRestrictionIso U V B).hom := by
  let P := preimageOpen (X.ofRestrict V.isOpenEmbedding) U
  let R := moduleRestrictionToOpenDerived X U
  let G := moduleDerivedPushforward
    (restrictedMorphismToOpen (X.ofRestrict V.isOpenEmbedding) U)
  let q := (intersectionPreimageRestrictionObjIso X U V B).hom
  let a := OpenSubspace.Pushforward.derivedAdjunction (X.restrict V.isOpenEmbedding) P
  let h := a.unit.app B ≫ (modulePushforwardFromOpenDerived P).map q
  have hq : (moduleRestrictionToOpenDerived (X.restrict V.isOpenEmbedding) P).map
        (a.unit.app B ≫ (modulePushforwardFromOpenDerived P).map q) ≫
        a.counit.app _ = q := by
    simpa only [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] using
      (a.homEquiv _ _).symm_apply_apply q
  dsimp only [overlapImageRestrictionIso, otherSummandRestrictionIso,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  rw [← R.map_comp_assoc, toOverlap_intersectionPreimagePushforwardIso]
  change R.map ((modulePushforwardFromOpenDerived V).map h) ≫
      (derivedOpenBaseChangeIso V U).hom.app _ ≫ G.map (a.counit.app _) =
    (derivedOpenBaseChangeIso V U).hom.app B ≫ G.map q
  have hn := (derivedOpenBaseChangeIso V U).hom.naturality h
  dsimp only [Functor.comp_map] at hn
  erw [reassoc_of% hn]
  rw [← G.map_comp]
  erw [hq] <;> rfl

/-- In particular, the specified overlap map itself becomes invertible on
`U`; this is a consequence of the fixed comparison calculation. -/
theorem toOverlap_restrict_left_isIso (U V : Opens X.carrier)
    (B : moduleDerivedOnOpen X V) :
    IsIso ((moduleRestrictionToOpenDerived X U).map
      (toOverlap (inf_le_right : U ⊓ V ≤ V) B)) := by
  haveI : IsIso ((moduleRestrictionToOpenDerived X U).map
        (toOverlap (inf_le_right : U ⊓ V ≤ V) B) ≫
        (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom) := by
    rw [toOverlap_otherSummandRestrictionIso]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom

/-- The fixed first component of the restricted difference. The inverse is
the explicitly constructed inverse counit on `U`. -/
def leftDifferenceComponent {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    A ⟶ overlapImageInLeft U V ((derivedBetween X inf_le_right).obj B) :=
  (OpenSubspace.Pushforward.derivedCounitIso X U).inv.app A ≫
    (moduleRestrictionToOpenDerived X U).map
      (toOverlap inf_le_left A ≫ (modulePushforwardFromOpenDerived (U ⊓ V)).map c.hom) ≫
    (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom

/-- The first component uses exactly the specified derived counit. -/
theorem leftDifferenceComponent_counit {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (OpenSubspace.Pushforward.derivedCounit X U).app A ≫ leftDifferenceComponent A B c =
      (moduleRestrictionToOpenDerived X U).map
        (toOverlap inf_le_left A ≫ (modulePushforwardFromOpenDerived (U ⊓ V)).map c.hom) ≫
      (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom := by
  change (OpenSubspace.Pushforward.derivedCounitIso X U).hom.app A ≫ _ = _
  simp only [leftDifferenceComponent, Category.assoc]
  erw [Iso.hom_inv_id_app_assoc]
  rfl

/-- The source comparison for the restricted row, using the canonical
biproduct comparison and the two already specified summand comparisons. -/
def leftSourceRestrictionIso (U V : Opens X.carrier)
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V) :
    (moduleRestrictionToOpenDerived X U).obj
        ((modulePushforwardFromOpenDerived U).obj A ⊞
          (modulePushforwardFromOpenDerived V).obj B) ≅
      A ⊞ overlapImageInLeft U V ((derivedBetween X inf_le_right).obj B) :=
  (moduleRestrictionToOpenDerived X U).mapBiprod _ _ ≪≫
    biprod.mapIso ((OpenSubspace.Pushforward.derivedCounitIso X U).app A)
      (otherSummandRestrictionIso U V B)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Componentwise calculation of the original difference restricted to `U`.
Its second component is minus the identity, with the fixed common target. -/
theorem gluingDifference_restrict_left {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (moduleRestrictionToOpenDerived X U).map (gluingDifference A B c) ≫
        (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom =
      (leftSourceRestrictionIso U V A B).hom ≫
        biprod.desc (leftDifferenceComponent A B c) (-𝟙 _) := by
  let R := moduleRestrictionToOpenDerived X U
  let e := R.mapBiprod ((modulePushforwardFromOpenDerived U).obj A)
    ((modulePushforwardFromOpenDerived V).obj B)
  apply (cancel_epi e.inv).mp
  change e.inv ≫ R.map (gluingDifference A B c) ≫
      (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom =
    e.inv ≫ (e.hom ≫
      biprod.map ((OpenSubspace.Pushforward.derivedCounitIso X U).hom.app A)
        (otherSummandRestrictionIso U V B).hom) ≫
      biprod.desc (leftDifferenceComponent A B c) (-𝟙 _)
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  rw [gluingDifference, ← Category.assoc, biprod.mapBiprod_inv_map_desc]
  apply biprod.hom_ext'
  · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inl_map_assoc,
      biprod.inl_desc]
    exact (leftDifferenceComponent_counit A B c).symm
  · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.inr_map_assoc,
      biprod.inr_desc, Functor.map_neg, Preadditive.neg_comp,
      Preadditive.comp_neg, Category.comp_id]
    rw [toOverlap_otherSummandRestrictionIso]

/-- The `U` row in split form, ready for transportation of the original
distinguished triangle. The comparison is entirely fixed by the open square. -/
theorem gluingDifference_restrict_left_split {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (leftSourceRestrictionIso U V A B).inv ≫
        (moduleRestrictionToOpenDerived X U).map (gluingDifference A B c) ≫
        (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom =
      biprod.desc (leftDifferenceComponent A B c) (-𝟙 _) := by
  apply (cancel_epi (leftSourceRestrictionIso U V A B).hom).mp
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using
    gluingDifference_restrict_left A B c

/-- The transported first arrow on `U` has exactly the original local projection. -/
theorem leftSourceRestrictionIso_fst (U V : Opens X.carrier)
    {F : ModuleDerived X} {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    (a : F ⟶ (modulePushforwardFromOpenDerived U).obj A ⊞
      (modulePushforwardFromOpenDerived V).obj B) :
    (moduleRestrictionToOpenDerived X U).map a ≫
        (leftSourceRestrictionIso U V A B).hom ≫ biprod.fst =
      localProjection U (a ≫ biprod.fst) := by
  simp only [localProjection, Functor.map_comp, leftSourceRestrictionIso,
    Iso.trans_hom, biprod.mapIso, Functor.mapBiprod_hom,
    Category.assoc, biprod.map_fst, biprod.lift_fst_assoc]
  rfl

/-- Transport the fixed overlap comparison along an equality of opens.
The equality is eliminated before constructing any categorical data. -/
def overlapImageRestrictionIso_of_eq (U V W : Opens X.carrier)
    (h : W ≤ U) (hW : W = V ⊓ U) (A : moduleDerivedOnOpen X U) :
    (moduleRestrictionToOpenDerived X V).obj
        ((modulePushforwardFromOpenDerived W).obj ((derivedBetween X h).obj A)) ≅
      overlapImageInLeft V U ((derivedBetween X inf_le_right).obj A) := by
  subst W
  exact overlapImageRestrictionIso V U ((derivedBetween X inf_le_right).obj A)

/-- The overlap computation respects this equality transport, including the
original restriction compositor inside `toOverlap`. -/
theorem toOverlap_overlapImageRestrictionIso_of_eq (U V W : Opens X.carrier)
    (h : W ≤ U) (hW : W = V ⊓ U) (A : moduleDerivedOnOpen X U) :
    (moduleRestrictionToOpenDerived X V).map (toOverlap h A) ≫
        (overlapImageRestrictionIso_of_eq U V W h hW A).hom =
      (otherSummandRestrictionIso V U A).hom := by
  subst W
  exact toOverlap_otherSummandRestrictionIso V U A

/-- The overlap target on `V`, in the fixed preimage-open model, using the
original `c.inv` before the fixed intersection/base-change/counit comparison. -/
def rightOverlapRestrictionIso {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (moduleRestrictionToOpenDerived X V).obj
        ((modulePushforwardFromOpenDerived (U ⊓ V)).obj
          ((derivedBetween X inf_le_right).obj B)) ≅
      overlapImageInLeft V U ((derivedBetween X inf_le_right).obj A) := by
  exact (moduleRestrictionToOpenDerived X V).mapIso
    ((modulePushforwardFromOpenDerived (U ⊓ V)).mapIso c.symm) ≪≫
      overlapImageRestrictionIso_of_eq U V (U ⊓ V) inf_le_left (inf_comm U V) A

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The first V component is the fixed other-summand comparison: `c` cancels
its displayed inverse, leaving the already proved open-base-change calculation. -/
theorem toOverlap_rightOverlapRestrictionIso {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (moduleRestrictionToOpenDerived X V).map
        (toOverlap inf_le_left A ≫ (modulePushforwardFromOpenDerived (U ⊓ V)).map c.hom) ≫
        (rightOverlapRestrictionIso A B c).hom =
      (otherSummandRestrictionIso V U A).hom := by
  simp only [rightOverlapRestrictionIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [← (moduleRestrictionToOpenDerived X V).map_comp_assoc
      ((modulePushforwardFromOpenDerived (U ⊓ V)).map c.hom)
      ((modulePushforwardFromOpenDerived (U ⊓ V)).map c.inv),
    ← (modulePushforwardFromOpenDerived (U ⊓ V)).map_comp,
    Iso.hom_inv_id]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  exact toOverlap_overlapImageRestrictionIso_of_eq U V (U ⊓ V)
    inf_le_left (inf_comm U V) A

/-- The second V component uses the inverse of the specified derived counit. -/
def rightDifferenceComponent {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    B ⟶ overlapImageInLeft V U ((derivedBetween X inf_le_right).obj A) :=
  (OpenSubspace.Pushforward.derivedCounitIso X V).inv.app B ≫
    (moduleRestrictionToOpenDerived X V).map (toOverlap inf_le_right B) ≫
    (rightOverlapRestrictionIso A B c).hom

/-- The V component is normalized by the original counit. -/
theorem rightDifferenceComponent_counit {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (OpenSubspace.Pushforward.derivedCounit X V).app B ≫ rightDifferenceComponent A B c =
      (moduleRestrictionToOpenDerived X V).map (toOverlap inf_le_right B) ≫
        (rightOverlapRestrictionIso A B c).hom := by
  change (OpenSubspace.Pushforward.derivedCounitIso X V).hom.app B ≫ _ = _
  simp only [rightDifferenceComponent, Category.assoc]
  erw [Iso.hom_inv_id_app_assoc]
  rfl

/-- The fixed V source comparison retains the original order of summands. -/
def rightSourceRestrictionIso (U V : Opens X.carrier)
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V) :
    (moduleRestrictionToOpenDerived X V).obj
        ((modulePushforwardFromOpenDerived U).obj A ⊞
          (modulePushforwardFromOpenDerived V).obj B) ≅
      overlapImageInLeft V U ((derivedBetween X inf_le_right).obj A) ⊞ B :=
  (moduleRestrictionToOpenDerived X V).mapBiprod _ _ ≪≫
    biprod.mapIso (otherSummandRestrictionIso V U A)
      ((OpenSubspace.Pushforward.derivedCounitIso X V).app B)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Componentwise calculation of the original V row as `[id,-s]`. -/
theorem gluingDifference_restrict_right {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (moduleRestrictionToOpenDerived X V).map (gluingDifference A B c) ≫
        (rightOverlapRestrictionIso A B c).hom =
      (rightSourceRestrictionIso U V A B).hom ≫
        biprod.desc (𝟙 _) (-rightDifferenceComponent A B c) := by
  let R := moduleRestrictionToOpenDerived X V
  let e := R.mapBiprod ((modulePushforwardFromOpenDerived U).obj A)
    ((modulePushforwardFromOpenDerived V).obj B)
  apply (cancel_epi e.inv).mp
  change e.inv ≫ R.map (gluingDifference A B c) ≫
      (rightOverlapRestrictionIso A B c).hom =
    e.inv ≫ (e.hom ≫ biprod.map (otherSummandRestrictionIso V U A).hom
      ((OpenSubspace.Pushforward.derivedCounitIso X V).hom.app B)) ≫
        biprod.desc (𝟙 _) (-rightDifferenceComponent A B c)
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  rw [gluingDifference, ← Category.assoc, biprod.mapBiprod_inv_map_desc]
  apply biprod.hom_ext'
  · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inl_map_assoc,
      biprod.inl_desc, Category.comp_id]
    exact toOverlap_rightOverlapRestrictionIso A B c
  · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.inr_map_assoc,
      biprod.inr_desc, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
    exact congrArg Neg.neg (rightDifferenceComponent_counit A B c).symm

/-- The V row in split form, with no new comparison or invertibility input. -/
theorem gluingDifference_restrict_right_split {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    (rightSourceRestrictionIso U V A B).inv ≫
        (moduleRestrictionToOpenDerived X V).map (gluingDifference A B c) ≫
        (rightOverlapRestrictionIso A B c).hom =
      biprod.desc (𝟙 _) (-rightDifferenceComponent A B c) := by
  apply (cancel_epi (rightSourceRestrictionIso U V A B).hom).mp
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] using
    gluingDifference_restrict_right A B c

/-- The transported first arrow on V has exactly the original local projection. -/
theorem rightSourceRestrictionIso_snd (U V : Opens X.carrier)
    {F : ModuleDerived X} {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    (a : F ⟶ (modulePushforwardFromOpenDerived U).obj A ⊞
      (modulePushforwardFromOpenDerived V).obj B) :
    (moduleRestrictionToOpenDerived X V).map a ≫
        (rightSourceRestrictionIso U V A B).hom ≫ biprod.snd =
      localProjection V (a ≫ biprod.snd) := by
  simp only [localProjection, Functor.map_comp, rightSourceRestrictionIso,
    Iso.trans_hom, biprod.mapIso, Functor.mapBiprod_hom,
    Category.assoc, biprod.map_snd, biprod.lift_snd_assoc]
  rfl

end LeftRow

namespace FiberProjectionAux

variable {C : Type u} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasBinaryBiproducts C]

/-- Change the second and third objects of a distinguished triangle, keeping
its first object fixed and transporting all three arrows. -/
theorem distinguished_transport (T : Triangle C) (hT : T ∈ distTriang C)
    {Y Z : C} (e₂ : T.obj₂ ≅ Y) (e₃ : T.obj₃ ≅ Z) :
    Triangle.mk (T.mor₁ ≫ e₂.hom) (e₂.inv ≫ T.mor₂ ≫ e₃.hom)
      (e₃.inv ≫ T.mor₃) ∈ distTriang C := by
  let S := Triangle.mk (T.mor₁ ≫ e₂.hom) (e₂.inv ≫ T.mor₂ ≫ e₃.hom)
    (e₃.inv ≫ T.mor₃)
  exact (distinguished_iff_of_iso
    (Triangle.isoMk T S (Iso.refl _) e₂ e₃
      (by
        change T.mor₁ ≫ e₂.hom = 𝟙 _ ≫ (T.mor₁ ≫ e₂.hom)
        rw [Category.id_comp])
      (by
        change T.mor₂ ≫ e₃.hom = e₂.hom ≫ (e₂.inv ≫ T.mor₂ ≫ e₃.hom)
        rw [Iso.hom_inv_id_assoc])
      (by
        change T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 T.obj₁) =
          e₃.hom ≫ (e₃.inv ≫ T.mor₃)
        rw [CategoryTheory.Functor.map_id, Category.comp_id, Iso.hom_inv_id_assoc]))).mp hT

theorem fst_isIso_of_desc_neg_id
    {A F D : C} (t : A ⟶ D) (a : F ⟶ A ⊞ D)
    (δ : D ⟶ F⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a (biprod.desc t (-𝟙 D)) δ ∈ distTriang C) :
    IsIso (a ≫ biprod.fst) := by
  let T := Triangle.mk a (biprod.desc t (-𝟙 D)) δ
  have hδ : δ = 0 := by
    have hz := comp_distTriang_mor_zero₂₃ T hT
    change biprod.desc t (-𝟙 D) ≫ δ = 0 at hz
    have hs : (-biprod.inr : D ⟶ A ⊞ D) ≫ biprod.desc t (-𝟙 D) = 𝟙 D := by simp
    calc
      δ = (-biprod.inr : D ⟶ A ⊞ D) ≫
          biprod.desc t (-𝟙 D) ≫ δ := by
            rw [← Category.assoc, hs]
            simp
      _ = 0 := by rw [hz, comp_zero]
  have hδ' : T.mor₃ = 0 := by change δ = 0; exact hδ
  have hmono : Mono a := T.mono₁ hT hδ'
  let j : A ⟶ A ⊞ D := biprod.lift (𝟙 A) t
  have hj : j ≫ biprod.desc t (-𝟙 D) = 0 := by
    simp [j, Preadditive.comp_neg]
  obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₂ T hT j hj
  change A ⟶ F at q
  change j = q ≫ a at hq
  let p := a ≫ biprod.fst
  have hqp : q ≫ p = 𝟙 A := by
    calc
      q ≫ p = (q ≫ a) ≫ biprod.fst := by simp [p, Category.assoc]
      _ = j ≫ biprod.fst := by rw [← hq]
      _ = 𝟙 A := by simp [j]
  have hap : a ≫ biprod.desc t (-𝟙 D) = 0 := comp_distTriang_mor_zero₁₂ T hT
  have hpa : p ≫ j = a := by
    have hrel : a ≫ biprod.fst ≫ t = a ≫ biprod.snd := by
      apply sub_eq_zero.mp
      simpa [sub_eq_add_neg, biprod.desc_eq, Category.assoc] using hap
    apply biprod.hom_ext
    · simp [p, j]
    · simp [p, j, hrel]
  have hpq : p ≫ q = 𝟙 F := by
    apply (cancel_mono a).1
    have he : (p ≫ q) ≫ a = a := by
      calc
        (p ≫ q) ≫ a = p ≫ (q ≫ a) := Category.assoc _ _ _
        _ = p ≫ j := by rw [hq]
        _ = a := hpa
    simpa only [Category.id_comp] using he
  exact ⟨⟨q, hpq, hqp⟩⟩

theorem snd_isIso_of_desc_id_neg
    {D A F : C} (s : A ⟶ D) (a : F ⟶ D ⊞ A)
    (δ : D ⟶ F⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a (biprod.desc (𝟙 D) (-s)) δ ∈ distTriang C) :
    IsIso (a ≫ biprod.snd) := by
  let T := Triangle.mk a (biprod.desc (𝟙 D) (-s)) δ
  have hδ : δ = 0 := by
    have hz := comp_distTriang_mor_zero₂₃ T hT
    change biprod.desc (𝟙 D) (-s) ≫ δ = 0 at hz
    have hs : (biprod.inl : D ⟶ D ⊞ A) ≫ biprod.desc (𝟙 D) (-s) = 𝟙 D := by simp
    calc
      δ = (biprod.inl : D ⟶ D ⊞ A) ≫
          biprod.desc (𝟙 D) (-s) ≫ δ := by
            rw [← Category.assoc, hs]
            simp
      _ = 0 := by rw [hz, comp_zero]
  have hδ' : T.mor₃ = 0 := by change δ = 0; exact hδ
  have hmono : Mono a := T.mono₁ hT hδ'
  let j : A ⟶ D ⊞ A := biprod.lift s (𝟙 A)
  have hj : j ≫ biprod.desc (𝟙 D) (-s) = 0 := by
    simp [j, Preadditive.comp_neg]
  obtain ⟨q, hq⟩ := Triangle.coyoneda_exact₂ T hT j hj
  change A ⟶ F at q
  change j = q ≫ a at hq
  let p := a ≫ biprod.snd
  have hqp : q ≫ p = 𝟙 A := by
    calc
      q ≫ p = (q ≫ a) ≫ biprod.snd := by simp [p, Category.assoc]
      _ = j ≫ biprod.snd := by rw [← hq]
      _ = 𝟙 A := by simp [j]
  have hap : a ≫ biprod.desc (𝟙 D) (-s) = 0 := comp_distTriang_mor_zero₁₂ T hT
  have hpa : p ≫ j = a := by
    have hrel : a ≫ biprod.snd ≫ s = a ≫ biprod.fst := by
      symm
      apply sub_eq_zero.mp
      simpa [sub_eq_add_neg, biprod.desc_eq, Category.assoc] using hap
    apply biprod.hom_ext
    · simp [p, j, hrel]
    · simp [p, j]
  have hpq : p ≫ q = 𝟙 F := by
    apply (cancel_mono a).1
    have he : (p ≫ q) ≫ a = a := by
      calc
        (p ≫ q) ≫ a = p ≫ (q ≫ a) := Category.assoc _ _ _
        _ = p ≫ j := by rw [hq]
        _ = a := hpa
    simpa only [Category.id_comp] using he
  exact ⟨⟨q, hpq, hqp⟩⟩

end FiberProjectionAux

/-- D1 certificates for the two fixed local projections of a distinguished fiber
of the difference map. Derived open base change identifies the other summand
with the intersection image; its identity component splits the restricted row. -/
theorem fiberLocalProjections_isIso {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B)
    {F : ModuleDerived X}
    (a : F ⟶ (modulePushforwardFromOpenDerived U).obj A ⊞
      (modulePushforwardFromOpenDerived V).obj B)
    (δ : (modulePushforwardFromOpenDerived (U ⊓ V)).obj
      ((derivedBetween X inf_le_right).obj B) ⟶ F⟦(1 : ℤ)⟧)
    (hT : Triangle.mk a (gluingDifference A B c) δ ∈ distTriang (ModuleDerived X)) :
    IsIso (localProjection U (a ≫ biprod.fst)) ∧
      IsIso (localProjection V (a ≫ biprod.snd)) := by
  constructor
  · let R := moduleRestrictionToOpenDerived X U
    let T := R.mapTriangle.obj (Triangle.mk a (gluingDifference A B c) δ)
    have h := FiberProjectionAux.distinguished_transport T
      (R.map_distinguished _ hT) (leftSourceRestrictionIso U V A B)
      (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B))
    change Triangle.mk (R.map a ≫ (leftSourceRestrictionIso U V A B).hom)
      ((leftSourceRestrictionIso U V A B).inv ≫ R.map (gluingDifference A B c) ≫
        (overlapImageRestrictionIso U V ((derivedBetween X inf_le_right).obj B)).hom)
      _ ∈ distTriang _ at h
    rw [gluingDifference_restrict_left_split A B c] at h
    have hi := FiberProjectionAux.fst_isIso_of_desc_neg_id
      (leftDifferenceComponent A B c) _ _ h
    rw [← leftSourceRestrictionIso_fst U V a]
    simpa only [Category.assoc] using hi
  · let R := moduleRestrictionToOpenDerived X V
    let T := R.mapTriangle.obj (Triangle.mk a (gluingDifference A B c) δ)
    have h := FiberProjectionAux.distinguished_transport T
      (R.map_distinguished _ hT) (rightSourceRestrictionIso U V A B)
      (rightOverlapRestrictionIso A B c)
    change Triangle.mk (R.map a ≫ (rightSourceRestrictionIso U V A B).hom)
      ((rightSourceRestrictionIso U V A B).inv ≫ R.map (gluingDifference A B c) ≫
        (rightOverlapRestrictionIso A B c).hom)
      _ ∈ distTriang _ at h
    rw [gluingDifference_restrict_right_split A B c] at h
    have hi := FiberProjectionAux.snd_isIso_of_desc_id_neg
      (rightDifferenceComponent A B c) _ _ h
    rw [← rightSourceRestrictionIso_snd U V a]
    simpa only [Category.assoc] using hi

set_option backward.isDefEq.respectTransparency false in
/-- The fiber equation gives the full overlap equation for the specified local
projections, before using their invertibility. -/
theorem fiber_overlap {U V : Opens X.carrier}
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B)
    {F : ModuleDerived X}
    (a : F ⟶ (modulePushforwardFromOpenDerived U).obj A ⊞
      (modulePushforwardFromOpenDerived V).obj B)
    (ha : a ≫ gluingDifference A B c = 0) :
    (overlapIso U V F).hom ≫
        (derivedBetween X inf_le_right).map (localProjection V (a ≫ biprod.snd)) =
      (derivedBetween X inf_le_left).map (localProjection U (a ≫ biprod.fst)) ≫ c.hom := by
  have hw : (a ≫ biprod.fst) ≫ toOverlap inf_le_left A ≫
        (modulePushforwardFromOpenDerived (U ⊓ V)).map c.hom =
      (a ≫ biprod.snd) ≫ toOverlap inf_le_right B := by
    apply sub_eq_zero.mp
    simpa only [gluingDifference, biprod.desc_eq, Preadditive.comp_add,
      Preadditive.comp_neg, Category.assoc, sub_eq_add_neg] using ha
  have he :
      (derivedCompIso X (inf_le_left : U ⊓ V ≤ U)).inv.app F ≫
          (derivedBetween X inf_le_left).map (localProjection U (a ≫ biprod.fst)) ≫
            c.hom =
        (derivedCompIso X (inf_le_right : U ⊓ V ≤ V)).inv.app F ≫
          (derivedBetween X inf_le_right).map (localProjection V (a ≫ biprod.snd)) := by
    apply (OpenSubspace.Pushforward.derivedAdjunction X (U ⊓ V)).homEquiv _ _ |>.injective
    rw [← Category.assoc,
      (OpenSubspace.Pushforward.derivedAdjunction X (U ⊓ V)).homEquiv_naturality_right,
      toOverlap_localProjection, toOverlap_localProjection]
    simpa only [Category.assoc] using hw
  have hh := congrArg
    (fun t ↦ (derivedCompIso X (inf_le_left : U ⊓ V ≤ U)).hom.app F ≫ t) he.symm
  simpa only [overlapIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc, Iso.hom_inv_id_app_assoc] using hh

/-- Lemma 20.45.1 (1): compatible derived modules on two opens covering a ringed space glue to
an ambient derived module. -/
@[stacks 08DG "two-open derived gluing existence"]
theorem existsObj (U V : Opens X.carrier) (hUV : U ⊔ V = ⊤)
    (A : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B) :
    ∃ (F : ModuleDerived X) (eU : (moduleRestrictionToOpenDerived X U).obj F ≅ A)
      (eV : (moduleRestrictionToOpenDerived X V).obj F ≅ B), IsGluing c eU eV := by
  obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ (gluingDifference A B c)
  obtain ⟨hU, hV⟩ := fiberLocalProjections_isIso A B c a δ hT
  letI := hU
  letI := hV
  refine ⟨F, asIso (localProjection U (a ≫ biprod.fst)),
    asIso (localProjection V (a ≫ biprod.snd)), ?_⟩
  exact ⟨fiber_overlap A B c a (comp_distTriang_mor_zero₁₂ _ hT)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 20.45.1 (2): compatible local morphisms out of a fixed two-open gluing extend to an
ambient morphism. -/
@[stacks 08DG "extension of compatible morphisms from a two-open derived gluing"]
theorem existsHom (U V : Opens X.carrier) (hUV : U ⊔ V = ⊤)
    {A : moduleDerivedOnOpen X U} {B : moduleDerivedOnOpen X V}
    {c : (derivedBetween X inf_le_left).obj A ≅
      (derivedBetween X inf_le_right).obj B}
    {F : ModuleDerived X} (eU : (moduleRestrictionToOpenDerived X U).obj F ≅ A)
    (eV : (moduleRestrictionToOpenDerived X V).obj F ≅ B) (hF : IsGluing c eU eV)
    {E : ModuleDerived X} (a : A ⟶ (moduleRestrictionToOpenDerived X U).obj E)
    (b : B ⟶ (moduleRestrictionToOpenDerived X V).obj E) (h : Compatible c a b) :
    ∃ f : F ⟶ E,
      (moduleRestrictionToOpenDerived X U).map f = eU.hom ≫ a ∧
        (moduleRestrictionToOpenDerived X V).map f = eV.hom ≫ b := by
  apply moduleDerived_mayerVietoris_existsHom U V hUV (eU.hom ≫ a) (eV.hom ≫ b)
  have hw :
      (derivedBetween X inf_le_left).map (eU.hom ≫ a) ≫ (overlapIso U V E).hom =
        (overlapIso U V F).hom ≫ (derivedBetween X inf_le_right).map (eV.hom ≫ b) := by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← Compatible.w h,
      ← Category.assoc, ← IsGluing.w hF, Category.assoc]
  have ht := congrArg
    (fun t ↦ (derivedCompIso X (inf_le_left : U ⊓ V ≤ U)).inv.app F ≫ t ≫
      (derivedCompIso X (inf_le_right : U ⊓ V ≤ V)).hom.app E) hw
  simpa only [MayerVietoris.restrictHom, overlapIso, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app, Category.comp_id] using ht

/-- Glue a stabilized source and its map, retaining the original summand and
its map to the target. All witnesses are taken inside this existence proof. -/
theorem exists_retract_map (U V : Opens X.carrier) (hUV : U ⊔ V = ⊤)
    (P P' : moduleDerivedOnOpen X U) (B : moduleDerivedOnOpen X V)
    (c : (derivedBetween X inf_le_left).obj (P ⊞ P') ≅
      (derivedBetween X inf_le_right).obj B)
    (E : ModuleDerived X) (α : P ⟶ (moduleRestrictionToOpenDerived X U).obj E)
    (b : B ⟶ (moduleRestrictionToOpenDerived X V).obj E)
    (h : Compatible c (biprod.fst ≫ α) b) :
    ∃ (F : ModuleDerived X)
      (eU : (moduleRestrictionToOpenDerived X U).obj F ≅ P ⊞ P')
      (eV : (moduleRestrictionToOpenDerived X V).obj F ≅ B)
      (f : F ⟶ E)
      (r : Retract P ((moduleRestrictionToOpenDerived X U).obj F)),
      IsGluing c eU eV ∧
      (moduleRestrictionToOpenDerived X U).map f = eU.hom ≫ biprod.fst ≫ α ∧
      (moduleRestrictionToOpenDerived X V).map f = eV.hom ≫ b ∧
      r.i ≫ (moduleRestrictionToOpenDerived X U).map f = α := by
  obtain ⟨F, eU, eV, hF⟩ := existsObj U V hUV (P ⊞ P') B c
  obtain ⟨f, hfU, hfV⟩ := existsHom U V hUV eU eV hF (biprod.fst ≫ α) b h
  let r : Retract P ((moduleRestrictionToOpenDerived X U).obj F) :=
    { i := biprod.inl ≫ eU.inv
      r := eU.hom ≫ biprod.fst
      retract := by simp [Category.assoc] }
  refine ⟨F, eU, eV, f, r, hF, hfU, hfV, ?_⟩
  change (biprod.inl ≫ eU.inv) ≫ _ = α
  rw [hfU]
  simp [Category.assoc]

end AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.TwoOpen

end
