module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import ReasLib.CategoryTheory.DerivedCategory.Ext
public import ReasLib.CategoryTheory.DerivedCategory.Ext.Single
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProductBaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.MayerVietoris.Complex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction.Restriction

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.ComposableArrows
open CategoryTheory.Limits
open CategoryTheory.Preadditive
open CategoryTheory.Pretriangulated
open TopologicalSpace
open scoped DerivedExt
open scoped Pretriangulated.Opposite

noncomputable section

universe u

/-!
# Mayer--Vietoris triangles and represented Hom for two opens

The first two edges use the extension--restriction adjunction and have explicit computation
rules. Yoneda exactness identifies their represented maps with restriction and overlap
difference. The specified triangle is transported from the actual short exact cochain row.
-/

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.MayerVietoris

open OpenSubspace.Restriction
variable {X : RingedSpace.{u}}

/-- Restriction followed by the canonical derived extension by zero. -/
abbrev lowerShriek (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] : ModuleDerived X ⥤ ModuleDerived X :=
  moduleRestrictionToOpenDerived X U ⋙ moduleExtensionByZeroFromOpenDerived X U

/-- Transport the unit on `U` to a smaller open `W`. -/
def overlapUnit {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (E : ModuleDerived X) :
    (moduleRestrictionToOpenDerived X W).obj E ⟶
      (moduleRestrictionToOpenDerived X W).obj ((lowerShriek U).obj E) :=
  ((derivedCompIso X h).app E).inv ≫
    (derivedBetween X h).map
      ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).unit.app
        ((moduleRestrictionToOpenDerived X U).obj E)) ≫
    ((derivedCompIso X h).app ((lowerShriek U).obj E)).hom

/-- The canonical lower-shriek inclusion, obtained by the adjunction formula. -/
def inclusion {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (E : ModuleDerived X) :
    (lowerShriek W).obj E ⟶ (lowerShriek U).obj E :=
  ((OpenSubspace.ExtensionByZero.derivedAdjunction X W).homEquiv _ _).symm
    (overlapUnit h E)

/-- The first edge has two positive lower-shriek components. -/
def firstMap (U V : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] (E : ModuleDerived X) :
    (lowerShriek (U ⊓ V)).obj E ⟶ (lowerShriek U).obj E ⊞ (lowerShriek V).obj E :=
  biprod.lift (inclusion (W := U ⊓ V) (U := U) inf_le_left E)
    (inclusion (W := U ⊓ V) (U := V) inf_le_right E)

/-- The second edge is the difference of the two counits. -/
def secondMap (U V : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] (E : ModuleDerived X) :
    (lowerShriek U).obj E ⊞ (lowerShriek V).obj E ⟶ E :=
  biprod.desc ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app E)
    (- (OpenSubspace.ExtensionByZero.derivedAdjunction X V).counit.app E)

variable (U V : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem firstMap_fst (E : ModuleDerived X) :
    (OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homEquiv _ _
      (firstMap U V E ≫ biprod.fst) = overlapUnit (W := U ⊓ V) (U := U) inf_le_left E := by
  simp [firstMap, inclusion]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem firstMap_snd (E : ModuleDerived X) :
    (OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homEquiv _ _
      (firstMap U V E ≫ biprod.snd) = overlapUnit (W := U ⊓ V) (U := V) inf_le_right E := by
  simp [firstMap, inclusion]

omit [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})] in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem inl_secondMap (E : ModuleDerived X) :
    biprod.inl ≫ secondMap U V E =
      (OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app E := by
  simp [secondMap]

omit [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})] in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem inr_secondMap (E : ModuleDerived X) :
    -(biprod.inr ≫ secondMap U V E) =
      (OpenSubspace.ExtensionByZero.derivedAdjunction X V).counit.app E := by
  simp [secondMap]

set_option backward.isDefEq.respectTransparency false in
/-- Under adjunction, postcomposition with a lower-shriek inclusion is restriction of a Hom. -/
theorem inclusion_comp {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (E F : ModuleDerived X) (g : (lowerShriek U).obj E ⟶ F) :
    (OpenSubspace.ExtensionByZero.derivedAdjunction X W).homEquiv _ _
        (inclusion h E ≫ g) =
      ((derivedCompIso X h).app E).inv ≫
        (derivedBetween X h).map
          ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).homEquiv _ _ g) ≫
        ((derivedCompIso X h).app F).hom := by
  rw [Adjunction.homEquiv_naturality_right]
  simp only [inclusion, Equiv.apply_symm_apply, overlapUnit, Category.assoc,
    Adjunction.homEquiv_unit, Functor.map_comp, Iso.app_hom]
  rw [← (derivedCompIso X h).hom.naturality g]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A supported inclusion commutes with the counit to the ambient object. -/
theorem inclusion_counit {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (E : ModuleDerived X) :
    inclusion h E ≫ (OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app E =
      (OpenSubspace.ExtensionByZero.derivedAdjunction X W).counit.app E := by
  apply ((OpenSubspace.ExtensionByZero.derivedAdjunction X W).homEquiv _ _).injective
  rw [inclusion_comp]
  simp only [CategoryTheory.Functor.id_obj, Adjunction.homEquiv_unit,
    Adjunction.right_triangle_components]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
/-- On a smaller open, the counit of extension from the larger open is invertible. -/
theorem restrict_counit_isIso {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (F : ModuleDerived X) :
    IsIso ((moduleRestrictionToOpenDerived X W).map
      ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app F)) := by
  letI : IsIso ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).unit.app
      ((moduleRestrictionToOpenDerived X U).obj F)) :=
    ((OpenSubspace.ExtensionByZero.derivedUnitIso X U).app
      ((moduleRestrictionToOpenDerived X U).obj F)).isIso_hom
  haveI : IsIso ((moduleRestrictionToOpenDerived X U).map
      ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app F)) :=
    isIso_of_hom_comp_eq_id
      ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).unit.app
        ((moduleRestrictionToOpenDerived X U).obj F))
      ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).right_triangle_components F)
  apply (NatIso.isIso_map_iff (derivedCompIso X h) _).mp
  change IsIso ((derivedBetween X h).map _)
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Maps between supported objects can be compared after their counit to the ambient object.
The restriction of that counit to the source open is invertible. -/
theorem lowerShriek_hom_ext {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) {E F : ModuleDerived X}
    (f g : (lowerShriek W).obj E ⟶ (lowerShriek U).obj F)
    (w : f ≫ (OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app F =
      g ≫ (OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app F) : f = g := by
  apply ((OpenSubspace.ExtensionByZero.derivedAdjunction X W).homEquiv _ _).injective
  letI := restrict_counit_isIso h F
  apply (cancel_mono ((moduleRestrictionToOpenDerived X W).map
    ((OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app F))).mp
  rw [← Adjunction.homEquiv_naturality_right, ← Adjunction.homEquiv_naturality_right, w]

set_option backward.isDefEq.respectTransparency false in
/-- The specified derived inclusions are natural in the ambient derived object. -/
@[reassoc] theorem inclusion_naturality {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) {E F : ModuleDerived X} (f : E ⟶ F) :
    (lowerShriek W).map f ≫ inclusion h F = inclusion h E ≫ (lowerShriek U).map f := by
  apply lowerShriek_hom_ext h
  rw [Category.assoc, inclusion_counit, Category.assoc,
    (OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.naturality,
    ← Category.assoc, inclusion_counit]
  exact (OpenSubspace.ExtensionByZero.derivedAdjunction X W).counit.naturality f

set_option backward.isDefEq.respectTransparency false in
/-- The specified derived inclusion is the localization of the degreewise inclusion,
under the canonical comparisons for restriction followed by extension by zero. -/
@[reassoc] theorem derivedLowerShriekFactors_inclusion {W U : Opens X.carrier}
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (h : W ≤ U) (K : CochainComplex X.Modules ℤ) :
    inclusion h (DerivedCategory.Q.obj K) ≫ (Underived.derivedLowerShriekFactors U K).hom =
      (Underived.derivedLowerShriekFactors W K).hom ≫
        DerivedCategory.Q.map (Underived.cochainInclusion h K) := by
  have hc : (Underived.derivedLowerShriekFactors W K).hom ≫
      DerivedCategory.Q.map (Underived.cochainInclusion h K) ≫
        (Underived.derivedLowerShriekFactors U K).inv = inclusion h (DerivedCategory.Q.obj K) := by
    apply lowerShriek_hom_ext h
    rw [inclusion_counit, ← Underived.derivedLowerShriekFactors_counit U K]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← DerivedCategory.Q.map_comp, Underived.cochainInclusion_counit,
      Underived.derivedLowerShriekFactors_counit]
  rw [← hc]
  simp


/-- The ordinary restriction of a local Hom to a smaller open, with both comparison maps. -/
def restrictHom {W U : Opens X.carrier} (h : W ≤ U) {E F : ModuleDerived X}
    (f : (moduleRestrictionToOpenDerived X U).obj E ⟶
      (moduleRestrictionToOpenDerived X U).obj F) :
    (moduleRestrictionToOpenDerived X W).obj E ⟶
      (moduleRestrictionToOpenDerived X W).obj F :=
  ((derivedCompIso X h).app E).inv ≫ (derivedBetween X h).map f ≫
    ((derivedCompIso X h).app F).hom

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem restrictHom_map {W U : Opens X.carrier} (h : W ≤ U)
    {E F : ModuleDerived X} (f : E ⟶ F) :
    restrictHom h ((moduleRestrictionToOpenDerived X U).map f) =
      (moduleRestrictionToOpenDerived X W).map f := by
  exact NatIso.naturality_1 (derivedCompIso X h) f

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem restrictHom_id {W U : Opens X.carrier} (h : W ≤ U)
    (E : ModuleDerived X) : restrictHom h (𝟙 ((moduleRestrictionToOpenDerived X U).obj E)) =
      𝟙 ((moduleRestrictionToOpenDerived X W).obj E) := by
  calc
    _ = restrictHom h ((moduleRestrictionToOpenDerived X U).map (𝟙 E)) :=
      congrArg (restrictHom h) ((moduleRestrictionToOpenDerived X U).map_id E).symm
    _ = (moduleRestrictionToOpenDerived X W).map (𝟙 E) := restrictHom_map h (𝟙 E)
    _ = 𝟙 _ := (moduleRestrictionToOpenDerived X W).map_id E

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction identifies composition with the counit with restriction. -/
theorem counit_comp (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    {E F : ModuleDerived X} (f : E ⟶ F) :
    (OpenSubspace.ExtensionByZero.derivedAdjunction X W).homEquiv _ _
      ((OpenSubspace.ExtensionByZero.derivedAdjunction X W).counit.app E ≫ f) =
      (moduleRestrictionToOpenDerived X W).map f := by
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    Adjunction.right_triangle_components, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing after restriction is detected by the specified counit. -/
theorem restriction_eq_zero_iff_counit_comp (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    {E F : ModuleDerived X} (f : E ⟶ F) :
    (moduleRestrictionToOpenDerived X W).map f = 0 ↔
      (OpenSubspace.ExtensionByZero.derivedAdjunction X W).counit.app E ≫ f = 0 := by
  rw [← counit_comp W f]
  let e := (OpenSubspace.ExtensionByZero.derivedAdjunction X W).homAddEquiv
    ((moduleRestrictionToOpenDerived X W).obj E) F
  change e _ = 0 ↔ _
  constructor
  · intro h
    exact e.injective (h.trans (map_zero e).symm)
  · intro h
    exact (congrArg e h).trans (map_zero e)

set_option backward.isDefEq.respectTransparency false in
/-- Scalar multiplication commutes with precomposition by the canonical counit.
This uses only linearity on the ambient derived category. -/
theorem counit_comp_smul {R : Type*} [CommRing R] [Linear R (ModuleDerived X)]
    (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    {E F : ModuleDerived X} (r : R) (f : E ⟶ F) :
    (OpenSubspace.ExtensionByZero.derivedAdjunction X W).counit.app E ≫ (r • f) =
      r • ((OpenSubspace.ExtensionByZero.derivedAdjunction X W).counit.app E ≫ f) :=
  by rw [Linear.comp_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The represented first edge is exactly the overlap-difference map. -/
theorem firstMap_comp_desc (E F : ModuleDerived X)
    (a : (moduleRestrictionToOpenDerived X U).obj E ⟶
      (moduleRestrictionToOpenDerived X U).obj F)
    (b : (moduleRestrictionToOpenDerived X V).obj E ⟶
      (moduleRestrictionToOpenDerived X V).obj F) :
    (OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homEquiv _ _
      (firstMap U V E ≫ biprod.desc
        (((OpenSubspace.ExtensionByZero.derivedAdjunction X U).homEquiv _ _).symm a)
        (-((OpenSubspace.ExtensionByZero.derivedAdjunction X V).homEquiv _ _).symm b)) =
      restrictHom (W := U ⊓ V) inf_le_left a -
        restrictHom (W := U ⊓ V) inf_le_right b := by
  simp only [firstMap, biprod.lift_desc, Adjunction.homAddEquiv_add, inclusion_comp,
    Adjunction.homAddEquiv_neg, Equiv.apply_symm_apply,
    Preadditive.comp_neg, restrictHom, sub_eq_add_neg]

set_option backward.isDefEq.respectTransparency false in
/-- The two canonical Mayer--Vietoris edges compose to zero, before assuming a cover. -/
theorem firstMap_secondMap (E : ModuleDerived X) :
    firstMap U V E ≫ secondMap U V E = 0 := by
  apply ((OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homAddEquiv _ _).injective
  simpa only [Adjunction.homAddEquiv_apply, Adjunction.homEquiv_symm_id,
    restrictHom_id, sub_self, Adjunction.homAddEquiv_zero, secondMap] using
    firstMap_comp_desc U V E E (𝟙 _) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The four edge formulas determine the first two maps uniquely. -/
theorem eq_firstMap
    (E : ModuleDerived X)
    (α : (lowerShriek (U ⊓ V)).obj E ⟶ (lowerShriek U).obj E ⊞ (lowerShriek V).obj E)
    (hU : (OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homEquiv _ _
      (α ≫ biprod.fst) = overlapUnit (W := U ⊓ V) (U := U) inf_le_left E)
    (hV : (OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homEquiv _ _
      (α ≫ biprod.snd) = overlapUnit (W := U ⊓ V) (U := V) inf_le_right E) :
    α = firstMap U V E := by
  apply biprod.hom_ext
  · apply ((OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homEquiv _ _).injective
    simpa only [firstMap_fst] using hU
  · apply ((OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homEquiv _ _).injective
    simpa only [firstMap_snd] using hV

omit [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})] in
set_option backward.isDefEq.respectTransparency false in
theorem eq_secondMap
    (E : ModuleDerived X) (β : (lowerShriek U).obj E ⊞ (lowerShriek V).obj E ⟶ E)
    (hU : biprod.inl ≫ β = (OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.app E)
    (hV : -(biprod.inr ≫ β) =
      (OpenSubspace.ExtensionByZero.derivedAdjunction X V).counit.app E) :
    β = secondMap U V E := by
  apply biprod.hom_ext'
  · simpa only [inl_secondMap] using hU
  · simpa only [secondMap, biprod.inr_desc] using (neg_eq_iff_eq_neg.mp hV)

set_option backward.isDefEq.respectTransparency false in
/-- Yoneda exactness of the specified triangle extends compatible local morphisms, with both
restriction equations. -/
theorem existsHom_of_triangle (E F : ModuleDerived X)
    (δ : E ⟶ ((lowerShriek (U ⊓ V)).obj E)⟦(1 : ℤ)⟧)
    (hdist : Triangle.mk (firstMap U V E) (secondMap U V E) δ ∈ distTriang (ModuleDerived X))
    (a : (moduleRestrictionToOpenDerived X U).obj E ⟶
      (moduleRestrictionToOpenDerived X U).obj F)
    (b : (moduleRestrictionToOpenDerived X V).obj E ⟶
      (moduleRestrictionToOpenDerived X V).obj F)
    (h : restrictHom (W := U ⊓ V) inf_le_left a =
      restrictHom (W := U ⊓ V) inf_le_right b) :
    ∃ f : E ⟶ F, (moduleRestrictionToOpenDerived X U).map f = a ∧
      (moduleRestrictionToOpenDerived X V).map f = b := by
  let t : (lowerShriek U).obj E ⊞ (lowerShriek V).obj E ⟶ F :=
    biprod.desc
      (((OpenSubspace.ExtensionByZero.derivedAdjunction X U).homEquiv _ _).symm a)
      (-((OpenSubspace.ExtensionByZero.derivedAdjunction X V).homEquiv _ _).symm b)
  have ht : firstMap U V E ≫ t = 0 := by
    apply ((OpenSubspace.ExtensionByZero.derivedAdjunction X (U ⊓ V)).homAddEquiv _ _).injective
    simpa only [Adjunction.homAddEquiv_apply, t, firstMap_comp_desc,
      h, sub_self, Adjunction.homAddEquiv_zero]
  obtain ⟨f, hf⟩ :=
    (Triangle.mk (firstMap U V E) (secondMap U V E) δ).yoneda_exact₂ hdist t ht
  refine ⟨f, ?_, ?_⟩
  · have hu := congrArg (fun g ↦
      (OpenSubspace.ExtensionByZero.derivedAdjunction X U).homEquiv _ _ (biprod.inl ≫ g)) hf
    simpa [t, ← Category.assoc, secondMap, counit_comp] using hu.symm
  · have hv := congrArg (fun g ↦
      (OpenSubspace.ExtensionByZero.derivedAdjunction X V).homEquiv _ _ (biprod.inr ≫ g)) hf
    simpa [t, ← Category.assoc, secondMap, counit_comp] using hv.symm


/-- The additive restriction map on represented Hom. -/
def restrictHomAddHom {W U : Opens X.carrier} (h : W ≤ U) (E F : ModuleDerived X) :
    ((moduleRestrictionToOpenDerived X U).obj E ⟶
      (moduleRestrictionToOpenDerived X U).obj F) →+
    ((moduleRestrictionToOpenDerived X W).obj E ⟶
      (moduleRestrictionToOpenDerived X W).obj F) :=
  (leftComp _ ((derivedCompIso X h).app E).inv).comp
    ((rightComp _ ((derivedCompIso X h).app F).hom).comp (derivedBetween X h).mapAddHom)

@[simp] theorem restrictHomAddHom_apply {W U : Opens X.carrier} (h : W ≤ U)
    (E F : ModuleDerived X) (a) : restrictHomAddHom h E F a = restrictHom h a := rfl

/-- The two restriction maps in the represented-Hom sequence. -/
def homRestriction (E F : ModuleDerived X) :
    AddCommGrpCat.of (E ⟶ F) ⟶
      AddCommGrpCat.of ((moduleRestrictionToOpenDerived X U).obj E ⟶
        (moduleRestrictionToOpenDerived X U).obj F) ⊞
      AddCommGrpCat.of ((moduleRestrictionToOpenDerived X V).obj E ⟶
        (moduleRestrictionToOpenDerived X V).obj F) :=
  biprod.lift
    (AddCommGrpCat.ofHom (moduleRestrictionToOpenDerived X U).mapAddHom)
    (AddCommGrpCat.ofHom (moduleRestrictionToOpenDerived X V).mapAddHom)

/-- The overlap difference in the represented-Hom sequence. -/
def homDifference (E F : ModuleDerived X) :
    AddCommGrpCat.of ((moduleRestrictionToOpenDerived X U).obj E ⟶
        (moduleRestrictionToOpenDerived X U).obj F) ⊞
      AddCommGrpCat.of ((moduleRestrictionToOpenDerived X V).obj E ⟶
        (moduleRestrictionToOpenDerived X V).obj F) ⟶
    AddCommGrpCat.of ((moduleRestrictionToOpenDerived X (U ⊓ V)).obj E ⟶
        (moduleRestrictionToOpenDerived X (U ⊓ V)).obj F) :=
  biprod.desc
    (AddCommGrpCat.ofHom (restrictHomAddHom (W := U ⊓ V) inf_le_left E F))
    (-AddCommGrpCat.ofHom (restrictHomAddHom (W := U ⊓ V) inf_le_right E F))


set_option backward.isDefEq.respectTransparency false in
private theorem biprod_element_ext {P Q : AddCommGrpCat} (z w : ↥(P ⊞ Q))
    (hP : (biprod.fst : P ⊞ Q ⟶ P) z = (biprod.fst : P ⊞ Q ⟶ P) w)
    (hQ : (biprod.snd : P ⊞ Q ⟶ Q) z = (biprod.snd : P ⊞ Q ⟶ Q) w) : z = w := by
  have htotal := fun x : ↥(P ⊞ Q) ↦ ConcreteCategory.congr_hom
    (biprod.total (X := P) (Y := Q)) x
  have hz := htotal z
  have hw := htotal w
  simp only [AddCommGrpCat.hom_add_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply, hP, hQ] at hz hw
  exact hz.symm.trans hw

omit [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]
  [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
    (forget₂ CommRingCat RingCat.{u})]
  [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
    (forget₂ CommRingCat RingCat.{u})] in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem homRestriction_fst (E F : ModuleDerived X) (f : E ⟶ F) :
    (biprod.fst : _ ⟶ AddCommGrpCat.of
      ((moduleRestrictionToOpenDerived X U).obj E ⟶ (moduleRestrictionToOpenDerived X U).obj F))
        (homRestriction U V E F f) = (moduleRestrictionToOpenDerived X U).map f := by
  change (homRestriction U V E F ≫ biprod.fst) f = _
  simp only [homRestriction, biprod.lift_fst]
  rfl

omit [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]
  [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
    (forget₂ CommRingCat RingCat.{u})]
  [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
    (forget₂ CommRingCat RingCat.{u})] in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem homRestriction_snd (E F : ModuleDerived X) (f : E ⟶ F) :
    (biprod.snd : _ ⟶ AddCommGrpCat.of
      ((moduleRestrictionToOpenDerived X V).obj E ⟶ (moduleRestrictionToOpenDerived X V).obj F))
        (homRestriction U V E F f) = (moduleRestrictionToOpenDerived X V).map f := by
  change (homRestriction U V E F ≫ biprod.snd) f = _
  simp only [homRestriction, biprod.lift_snd]
  rfl

omit [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]
  [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
    (forget₂ CommRingCat RingCat.{u})]
  [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
    (forget₂ CommRingCat RingCat.{u})] in
set_option backward.isDefEq.respectTransparency false in
@[simp] theorem homDifference_apply (E F : ModuleDerived X)
    (z : ↥(AddCommGrpCat.of ((moduleRestrictionToOpenDerived X U).obj E ⟶
        (moduleRestrictionToOpenDerived X U).obj F) ⊞
      AddCommGrpCat.of ((moduleRestrictionToOpenDerived X V).obj E ⟶
        (moduleRestrictionToOpenDerived X V).obj F))) :
    homDifference U V E F z =
      restrictHom (W := U ⊓ V) inf_le_left ((biprod.fst : _ ⟶ AddCommGrpCat.of _) z) -
        restrictHom (W := U ⊓ V) inf_le_right ((biprod.snd : _ ⟶ AddCommGrpCat.of _) z) := by
  rw [homDifference, biprod.desc_eq, AddCommGrpCat.hom_add_apply]
  change restrictHom _ _ + -restrictHom _ _ = _
  exact (sub_eq_add_neg _ _).symm


omit [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})] in
set_option backward.isDefEq.respectTransparency false in
theorem homRestriction_eq_zero_iff (E F : ModuleDerived X) (f : E ⟶ F) :
    homRestriction U V E F f = 0 ↔ secondMap U V E ≫ f = 0 := by
  let GU := AddCommGrpCat.of ((moduleRestrictionToOpenDerived X U).obj E ⟶
    (moduleRestrictionToOpenDerived X U).obj F)
  let GV := AddCommGrpCat.of ((moduleRestrictionToOpenDerived X V).obj E ⟶
    (moduleRestrictionToOpenDerived X V).obj F)
  let pU : GU ⊞ GV ⟶ GU := biprod.fst
  let pV : GU ⊞ GV ⟶ GV := biprod.snd
  have hcounit (W : Opens X.carrier)
      [ (Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
          (forget₂ CommRingCat RingCat.{u})] :
      (OpenSubspace.ExtensionByZero.derivedAdjunction X W).counit.app E ≫ f = 0 ↔
        (moduleRestrictionToOpenDerived X W).map f = 0 := by
    rw [← (OpenSubspace.ExtensionByZero.derivedAdjunction X W).homAddEquiv
      ((moduleRestrictionToOpenDerived X W).obj E) F |>.injective.eq_iff]
    simp only [Adjunction.homAddEquiv_apply, counit_comp, Adjunction.homAddEquiv_zero]
  constructor
  · intro h
    apply biprod.hom_ext'
    · rw [← Category.assoc, inl_secondMap, comp_zero]
      apply (hcounit U).mpr
      exact (homRestriction_fst U V E F f).symm.trans
        ((congrArg (fun z ↦ pU z) h).trans pU.hom.map_zero)
    · simp only [secondMap, biprod.inr_desc_assoc, Preadditive.neg_comp, comp_zero]
      rw [(hcounit V).mpr (by
        exact (homRestriction_snd U V E F f).symm.trans
          ((congrArg (fun z ↦ pV z) h).trans pV.hom.map_zero)), neg_zero]
  · intro h
    apply biprod_element_ext
    · rw [homRestriction_fst, map_zero]
      apply (hcounit U).mp
      simpa only [← Category.assoc, inl_secondMap, comp_zero] using
        congrArg (fun g ↦ biprod.inl ≫ g) h
    · rw [homRestriction_snd, map_zero]
      apply (hcounit V).mp
      have hv := congrArg (fun g ↦ biprod.inr ≫ g) h
      simpa only [secondMap, biprod.inr_desc_assoc, Preadditive.neg_comp,
        comp_zero, neg_eq_zero] using hv

set_option backward.isDefEq.respectTransparency false in
/-- The local Ext group is identified with maps from the shifted lower-shriek object by
explicit shift-adjunction and extension-restriction formulas. -/
def shiftedHomEquiv (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] (E F : ModuleDerived X) :
    (((lowerShriek W).obj E)⟦(1 : ℤ)⟧ ⟶ F) ≃+
      CategoryTheory.ShiftedHom ((moduleRestrictionToOpenDerived X W).obj E)
        ((moduleRestrictionToOpenDerived X W).obj F) (-1 : ℤ) := by
  letI : (shiftEquiv (ModuleDerived X) (1 : ℤ)).functor.Additive :=
    inferInstanceAs (shiftFunctor (ModuleDerived X) (1 : ℤ)).Additive
  exact ((shiftEquiv (ModuleDerived X) (1 : ℤ)).toAdjunction.homAddEquiv _ _).trans
    (((OpenSubspace.ExtensionByZero.derivedAdjunction X W).homAddEquiv _ _).trans
      { toFun := fun g ↦ g ≫ ((moduleRestrictionToOpenDerived X W).commShiftIso (-1 : ℤ)).hom.app F
        invFun := fun g ↦ g ≫ ((moduleRestrictionToOpenDerived X W).commShiftIso (-1 : ℤ)).inv.app F
        left_inv := by
          intro g
          exact (Category.assoc g _ _).trans
            ((congrArg (fun t ↦ g ≫ t)
              (((moduleRestrictionToOpenDerived X W).commShiftIso (-1 : ℤ)).hom_inv_id_app F)).trans
                (Category.comp_id g))
        right_inv := by
          intro g
          exact (Category.assoc g _ _).trans
            ((congrArg (fun t ↦ g ≫ t)
              (((moduleRestrictionToOpenDerived X W).commShiftIso (-1 : ℤ)).inv_hom_id_app F)).trans
                (Category.comp_id g))
        map_add' := by intro g g'; simp [Preadditive.add_comp] })


set_option backward.isDefEq.respectTransparency false in
/-- The shift-adjunction comparison is natural in its target. -/
theorem shiftedHomEquiv_comp (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (E F G : ModuleDerived X)
    (β : ((lowerShriek W).obj E)⟦(1 : ℤ)⟧ ⟶ F) (g : F ⟶ G) :
    shiftedHomEquiv W E G (β ≫ g) =
      shiftedHomEquiv W E F β ≫
        (shiftFunctor (moduleDerivedOnOpen X W) (-1 : ℤ)).map
          ((moduleRestrictionToOpenDerived X W).map g) := by
  change
    (OpenSubspace.ExtensionByZero.derivedAdjunction X W).homEquiv _ _
      ((shiftEquiv (ModuleDerived X) (1 : ℤ)).toAdjunction.homEquiv _ _ (β ≫ g)) ≫
        ((moduleRestrictionToOpenDerived X W).commShiftIso (-1 : ℤ)).hom.app G =
      ((OpenSubspace.ExtensionByZero.derivedAdjunction X W).homEquiv _ _
        ((shiftEquiv (ModuleDerived X) (1 : ℤ)).toAdjunction.homEquiv _ _ β) ≫
          ((moduleRestrictionToOpenDerived X W).commShiftIso (-1 : ℤ)).hom.app F) ≫ _
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  simpa only [shiftEquiv, shiftEquiv', Category.assoc, Functor.comp_map] using congrArg
    (fun t ↦ (OpenSubspace.ExtensionByZero.derivedAdjunction X W).homEquiv _ _
      ((shiftEquiv (ModuleDerived X) (1 : ℤ)).toAdjunction.homEquiv _ _ β) ≫ t)
    (((moduleRestrictionToOpenDerived X W).commShiftIso (-1 : ℤ)).hom.naturality g)

set_option backward.isDefEq.respectTransparency false in
/-- Under the explicit comparison, an ambient scalar acts by the restriction of
its multiplication endomorphism, shifted on the local target. -/
theorem shiftedHomEquiv_smul {R : Type*} [CommRing R] [Linear R (ModuleDerived X)]
    (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (E F : ModuleDerived X) (r : R)
    (β : ((lowerShriek W).obj E)⟦(1 : ℤ)⟧ ⟶ F) :
    shiftedHomEquiv W E F (r • β) = shiftedHomEquiv W E F β ≫
      (shiftFunctor (moduleDerivedOnOpen X W) (-1 : ℤ)).map
        ((moduleRestrictionToOpenDerived X W).map (r • 𝟙 F)) := by
  simpa only [Linear.comp_smul, Category.comp_id] using
    shiftedHomEquiv_comp W E F F β (r • 𝟙 F)

/-- Elementwise torsion on the actual shifted local Hom, expressed by the
restricted multiplication endomorphism, implies torsion on lower-shriek Hom. -/
theorem lowerShriek_pow_torsion_of_shiftedHom
    {R : Type*} [CommRing R] [Linear R (ModuleDerived X)]
    (W : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of W)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (E F : ModuleDerived X) (r : R)
    (h : ∀ γ : CategoryTheory.ShiftedHom
        ((moduleRestrictionToOpenDerived X W).obj E)
        ((moduleRestrictionToOpenDerived X W).obj F) (-1 : ℤ),
      ∃ n : ℕ, γ ≫ (shiftFunctor (moduleDerivedOnOpen X W) (-1 : ℤ)).map
        ((moduleRestrictionToOpenDerived X W).map (r ^ n • 𝟙 F)) = 0)
    (β : ((lowerShriek W).obj E)⟦(1 : ℤ)⟧ ⟶ F) :
    ∃ n : ℕ, r ^ n • β = 0 := by
  obtain ⟨n, hn⟩ := h (shiftedHomEquiv W E F β)
  refine ⟨n, (shiftedHomEquiv W E F).injective ?_⟩
  rw [shiftedHomEquiv_smul, hn, map_zero]


set_option backward.isDefEq.respectTransparency false in
/-- The represented-Hom exact segment of the canonical first two Mayer--Vietoris edges.
The connecting map uses only the explicit additive shift/adjunction equivalence. -/
theorem hom_exact_of_triangle (E F : ModuleDerived X)
    (δ : E ⟶ ((lowerShriek (U ⊓ V)).obj E)⟦(1 : ℤ)⟧)
    (hdist : Triangle.mk (firstMap U V E) (secondMap U V E) δ ∈ distTriang (ModuleDerived X)) :
    ∃ d : AddCommGrpCat.of
        (CategoryTheory.ShiftedHom ((moduleRestrictionToOpenDerived X (U ⊓ V)).obj E)
          ((moduleRestrictionToOpenDerived X (U ⊓ V)).obj F) (-1 : ℤ)) ⟶
        AddCommGrpCat.of (E ⟶ F),
      (CategoryTheory.ComposableArrows.mk₃ d
        (homRestriction U V E F) (homDifference U V E F)).Exact := by
  let e := shiftedHomEquiv (U ⊓ V) E F
  let d := AddCommGrpCat.ofHom ((leftComp F δ).comp e.symm.toAddMonoidHom)
  let r := homRestriction U V E F
  let q := homDifference U V E F
  have wdr : d ≫ r = 0 := by
    ext x
    change homRestriction U V E F (δ ≫ e.symm x) = 0
    apply (homRestriction_eq_zero_iff U V E F _).mpr
    have hzero : secondMap U V E ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hdist
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ t ≫ e.symm x) hzero).trans zero_comp)
  have wrq : r ≫ q = 0 := by
    ext f
    change homDifference U V E F (homRestriction U V E F f) = 0
    calc
      _ = restrictHom (W := U ⊓ V) inf_le_left ((moduleRestrictionToOpenDerived X U).map f) -
          restrictHom (W := U ⊓ V) inf_le_right ((moduleRestrictionToOpenDerived X V).map f) :=
        (homDifference_apply U V E F _).trans
          (congrArg₂ (fun a b ↦ restrictHom (W := U ⊓ V) inf_le_left a -
            restrictHom (W := U ⊓ V) inf_le_right b)
              (homRestriction_fst U V E F f) (homRestriction_snd U V E F f))
      _ = (moduleRestrictionToOpenDerived X (U ⊓ V)).map f -
          (moduleRestrictionToOpenDerived X (U ⊓ V)).map f :=
        congrArg₂ (· - ·) (restrictHom_map inf_le_left f) (restrictHom_map inf_le_right f)
      _ = 0 := sub_self _
  have hdr : (ShortComplex.mk d r wdr).Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro f hf
    obtain ⟨g, hg⟩ :=
      (Triangle.mk (firstMap U V E) (secondMap U V E) δ).yoneda_exact₃ hdist f
        ((homRestriction_eq_zero_iff U V E F f).mp hf)
    refine ⟨e g, ?_⟩
    change δ ≫ e.symm (e g) = f
    rw [e.symm_apply_apply]
    exact hg.symm
  have hrq : (ShortComplex.mk r q wrq).Exact := by
    rw [ShortComplex.ab_exact_iff]
    intro z hz
    change homDifference U V E F z = 0 at hz
    have hz' := (homDifference_apply U V E F z).symm.trans hz
    obtain ⟨f, hfU, hfV⟩ := existsHom_of_triangle U V E F δ hdist
      ((biprod.fst : _ ⟶ AddCommGrpCat.of _) z)
      ((biprod.snd : _ ⟶ AddCommGrpCat.of _) z) (sub_eq_zero.mp hz')
    refine ⟨f, biprod_element_ext _ _ ?_ ?_⟩
    · exact (homRestriction_fst U V E F f).trans hfU
    · exact (homRestriction_snd U V E F f).trans hfV
  refine ⟨d, CategoryTheory.ComposableArrows.exact_of_δ₀ ?_ ?_⟩
  · exact CategoryTheory.ComposableArrows.exact₂_mk _ wdr hdr
  · exact CategoryTheory.ComposableArrows.exact₂_mk _ wrq hrq

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified first Mayer--Vietoris edge. -/
theorem firstMap_naturality {E F : ModuleDerived X} (f : E ⟶ F) :
    (lowerShriek (U ⊓ V)).map f ≫ firstMap U V F =
      firstMap U V E ≫ biprod.map ((lowerShriek U).map f) ((lowerShriek V).map f) := by
  apply biprod.hom_ext <;>
    simp only [firstMap, Category.assoc, biprod.map_fst, biprod.map_snd,
      biprod.lift_fst, biprod.lift_snd, biprod.lift_fst_assoc, biprod.lift_snd_assoc,
      inclusion_naturality]

omit [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})] in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the difference of the two counits. -/
theorem secondMap_naturality {E F : ModuleDerived X} (f : E ⟶ F) :
    biprod.map ((lowerShriek U).map f) ((lowerShriek V).map f) ≫ secondMap U V F =
      secondMap U V E ≫ f := by
  apply biprod.hom_ext'
  · simpa only [secondMap, lowerShriek, CategoryTheory.Functor.id_map,
      CategoryTheory.Functor.id_obj, biprod.inl_map_assoc, biprod.inl_desc,
      biprod.inl_desc_assoc] using
      (OpenSubspace.ExtensionByZero.derivedAdjunction X U).counit.naturality f
  · simpa only [secondMap, lowerShriek, CategoryTheory.Functor.id_map,
      CategoryTheory.Functor.id_obj, biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
      Preadditive.comp_neg, Preadditive.neg_comp] using
      congrArg Neg.neg ((OpenSubspace.ExtensionByZero.derivedAdjunction X V).counit.naturality f)

/-- The middle-vertex comparison with the actual Mayer--Vietoris cochain row. -/
def cochainBiprodFactors (K : CochainComplex X.Modules ℤ) :
    (lowerShriek U).obj (DerivedCategory.Q.obj K) ⊞
        (lowerShriek V).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (Underived.cochainShortComplex U V K).X₂ := by
  letI := OpenSubspace.Restriction.additive X U
  letI := OpenSubspace.Restriction.additive X V
  let KU := ((Underived.lowerShriek U).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let KV := ((Underived.lowerShriek V).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  exact biprod.mapIso (Underived.derivedLowerShriekFactors U K)
    (Underived.derivedLowerShriekFactors V K) ≪≫
      (@Functor.mapBiprod _ _ _ _ _ _ DerivedCategory.Q KU KV inferInstance inferInstance
        (preservesBinaryBiproduct_of_preservesBiproduct DerivedCategory.Q KU KV)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The specified first edge is the first arrow of the localized short exact cochain row. -/
theorem cochainBiprodFactors_firstMap (K : CochainComplex X.Modules ℤ) :
    firstMap U V (DerivedCategory.Q.obj K) ≫ (cochainBiprodFactors U V K).hom =
      (Underived.derivedLowerShriekFactors (U ⊓ V) K).hom ≫
        DerivedCategory.Q.map (Underived.cochainShortComplex U V K).f := by
  letI := OpenSubspace.Restriction.additive X U
  letI := OpenSubspace.Restriction.additive X V
  letI := OpenSubspace.Restriction.additive X (U ⊓ V)
  have hi : firstMap U V (DerivedCategory.Q.obj K) ≫
      (biprod.mapIso (Underived.derivedLowerShriekFactors U K)
        (Underived.derivedLowerShriekFactors V K)).hom =
      (Underived.derivedLowerShriekFactors (U ⊓ V) K).hom ≫
        biprod.lift (DerivedCategory.Q.map (Underived.cochainInclusion inf_le_left K))
          (DerivedCategory.Q.map (Underived.cochainInclusion inf_le_right K)) := by
    apply biprod.hom_ext <;>
      simp only [firstMap, biprod.mapIso_hom, Category.assoc, biprod.map_fst, biprod.map_snd,
        biprod.lift_fst_assoc, biprod.lift_snd_assoc, biprod.lift_fst, biprod.lift_snd,
        derivedLowerShriekFactors_inclusion]
  simp only [cochainBiprodFactors, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, hi, Category.assoc, biprod.lift_mapBiprod]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified second edge is the difference of the two actual cochain counits. -/
theorem cochainBiprodFactors_secondMap (K : CochainComplex X.Modules ℤ) :
    (cochainBiprodFactors U V K).hom ≫
        DerivedCategory.Q.map (Underived.cochainShortComplex U V K).g =
      secondMap U V (DerivedCategory.Q.obj K) := by
  letI := OpenSubspace.Restriction.additive X U
  letI := OpenSubspace.Restriction.additive X V
  simp only [cochainBiprodFactors, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc]
  change (biprod.mapIso (Underived.derivedLowerShriekFactors U K)
      (Underived.derivedLowerShriekFactors V K)).hom ≫ _ ≫
        DerivedCategory.Q.map (biprod.desc (Underived.cochainCounit U K)
          (-Underived.cochainCounit V K)) = _
  rw [biprod.mapBiprod_inv_map_desc]
  apply biprod.hom_ext' <;>
    simp [Category.assoc, Underived.derivedLowerShriekFactors_counit, secondMap]

set_option backward.isDefEq.respectTransparency false in
/-- The short exact cochain row gives the specified triangle on a localized complex. -/
theorem exists_distinguishedTriangle_Q (hUV : U ⊔ V = ⊤)
    (K : CochainComplex X.Modules ℤ) :
    ∃ δ : DerivedCategory.Q.obj K ⟶
        ((lowerShriek (U ⊓ V)).obj (DerivedCategory.Q.obj K))⟦(1 : ℤ)⟧,
      Triangle.mk (firstMap U V (DerivedCategory.Q.obj K))
        (secondMap U V (DerivedCategory.Q.obj K)) δ ∈ distTriang (ModuleDerived X) := by
  obtain ⟨δK, hδK⟩ := Underived.exists_cochain_distinguishedTriangle U V hUV K
  let eW := Underived.derivedLowerShriekFactors (U ⊓ V) K
  let δ := δK ≫ (shiftFunctor (ModuleDerived X) (1 : ℤ)).map eW.inv
  refine ⟨δ, isomorphic_distinguished _ hδK _ ?_⟩
  refine Triangle.isoMk _ _ eW (cochainBiprodFactors U V K) (Iso.refl _) ?_ ?_ ?_
  · exact cochainBiprodFactors_firstMap U V K
  · change secondMap U V (DerivedCategory.Q.obj K) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact (cochainBiprodFactors_secondMap U V K).symm
  · simp [δ, ← Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical Mayer--Vietoris edges complete to a distinguished triangle for any derived
object, by transport of the actual short exact cochain row. -/
theorem exists_distinguishedTriangle (hUV : U ⊔ V = ⊤) (E : ModuleDerived X) :
    ∃ δ : E ⟶ ((lowerShriek (U ⊓ V)).obj E)⟦(1 : ℤ)⟧,
      Triangle.mk (firstMap U V E) (secondMap U V E) δ ∈ distTriang (ModuleDerived X) := by
  obtain ⟨K, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (DerivedCategory.Q : CochainComplex X.Modules ℤ ⥤ ModuleDerived X) E
  obtain ⟨δK, hδK⟩ := exists_distinguishedTriangle_Q U V hUV K
  let eW := (lowerShriek (U ⊓ V)).mapIso e.symm
  let eB := biprod.mapIso ((lowerShriek U).mapIso e.symm) ((lowerShriek V).mapIso e.symm)
  let δ := e.inv ≫ δK ≫ (shiftFunctor (ModuleDerived X) (1 : ℤ)).map eW.inv
  refine ⟨δ, isomorphic_distinguished _ hδK _ ?_⟩
  refine Triangle.isoMk _ _ eW eB e.symm ?_ ?_ ?_
  · exact (firstMap_naturality U V e.inv).symm
  · exact (secondMap_naturality U V e.inv).symm
  · simp [δ, ← Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Two-open power-torsion gluing. The local hypotheses are stated by restricting
ambient scalar multiples, so this lemma does not presume a scalar structure on
restriction functors. The overlap hypothesis is on the shifted lower-shriek Hom. -/
theorem exists_pow_smul_eq_zero_of_two_open
    {R : Type*} [CommRing R] [Linear R (ModuleDerived X)]
    (hUV : U ⊔ V = ⊤) (r : R) {E F : ModuleDerived X} (α : E ⟶ F)
    (hU : ∃ n : ℕ, (moduleRestrictionToOpenDerived X U).map (r ^ n • α) = 0)
    (hV : ∃ n : ℕ, (moduleRestrictionToOpenDerived X V).map (r ^ n • α) = 0)
    (hUVtorsion : ∀ β : ((lowerShriek (U ⊓ V)).obj E)⟦(1 : ℤ)⟧ ⟶ F,
      ∃ n : ℕ, r ^ n • β = 0) :
    ∃ n : ℕ, r ^ n • α = 0 := by
  obtain ⟨n, hn⟩ := hU
  obtain ⟨m, hm⟩ := hV
  have hU' := (restriction_eq_zero_iff_counit_comp U _).mp hn
  have hV' := (restriction_eq_zero_iff_counit_comp V _).mp hm
  have hz : secondMap U V E ≫ (r ^ (m + n) • α) = 0 := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, inl_secondMap, comp_zero, pow_add, mul_smul,
        Linear.comp_smul, hU', smul_zero]
    · simp only [secondMap, biprod.inr_desc_assoc, Preadditive.neg_comp, comp_zero]
      rw [Nat.add_comm m n, pow_add, mul_smul, Linear.comp_smul, hV', smul_zero,
        neg_zero]
  obtain ⟨δ, hδ⟩ := exists_distinguishedTriangle U V hUV E
  obtain ⟨β, hβ⟩ :=
    (Triangle.mk (firstMap U V E) (secondMap U V E) δ).yoneda_exact₃ hδ
      (r ^ (m + n) • α) hz
  obtain ⟨k, hk⟩ := hUVtorsion β
  refine ⟨k + (m + n), ?_⟩
  rw [pow_add, mul_smul, hβ, ← Linear.comp_smul, hk, comp_zero]

end AlgebraicGeometry.RingedSpace.ModuleDerived.MayerVietoris

namespace AlgebraicGeometry.RingedSpace

open OpenSubspace.Restriction

section

variable {X : RingedSpace.{u}}

local notation "DModX" => ModuleDerived X
local notation "DRes[" U "]" => moduleRestrictionToOpenDerived X U
local notation "DRes≤[" h "]" => derivedBetween X h
local notation "DExt[" U "]" => moduleExtensionByZeroFromOpenDerived X U
local notation "DLowerShriek[" U "]" => DRes[U] ⋙ DExt[U]
local notation "DExtAdj[" U "]" =>
  OpenSubspace.ExtensionByZero.derivedAdjunction X U

-- Proof sketch: represent `E` by a complex of `𝒪_X`-modules, apply restriction and extension by
-- zero termwise, use the classical short exact Mayer-Vietoris sequence of complexes for the cover
-- `X = U ∪ V`, and pass to the associated distinguished triangle in the derived category.
/-- Lemma 20.33.1: if a ringed space `X` is covered by two opens `U` and `V`, then every object
`E` of `D(𝒪_X)` fits into a Mayer-Vietoris distinguished triangle whose first two maps satisfy
the expected lower-shriek restriction formulas on the two projections from
`j_{U ∩ V,!}(E|_{U ∩ V})`, and the expected counit formulas on the two components of
`j_{U,!}(E|_U) ⊞ j_{V,!}(E|_V) ⟶ E`. Here `j_{W,!}` is formalized by the canonical Chapter 20
owner `moduleRestrictionToOpenDerived X W ⋙ moduleExtensionByZeroFromOpenDerived X W`. -/
@[stacks 08BU]
theorem moduleDerived_mayerVietoris_distinguishedTriangle
    (U V : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (hUV : U ⊔ V = ⊤) (E : DModX) :
    let ηU :
        (DRes[U ⊓ V]).obj E ⟶ (DRes[U ⊓ V]).obj ((DLowerShriek[U]).obj E) := by
      let η' : (DRes[U ⊓ V]).obj E ⟶ (DRes[U ⊓ V]).obj ((DLowerShriek[U]).obj E) := by
        let ηU : (DRes[U]).obj E ⟶ (DRes[U]).obj ((DLowerShriek[U]).obj E) :=
          (DExtAdj[U]).unit.app ((DRes[U]).obj E)
        let e₁ := (derivedCompIso X (inf_le_left : U ⊓ V ≤ U)).app E
        let e₂ :=
          (derivedCompIso X (inf_le_left : U ⊓ V ≤ U)).app
            ((DLowerShriek[U]).obj E)
        exact e₁.inv ≫ (DRes≤[(inf_le_left : U ⊓ V ≤ U)]).map ηU ≫ e₂.hom
      exact η'
    let ηV :
        (DRes[U ⊓ V]).obj E ⟶ (DRes[U ⊓ V]).obj ((DLowerShriek[V]).obj E) := by
      let η' : (DRes[U ⊓ V]).obj E ⟶ (DRes[U ⊓ V]).obj ((DLowerShriek[V]).obj E) := by
        let ηV : (DRes[V]).obj E ⟶ (DRes[V]).obj ((DLowerShriek[V]).obj E) :=
          (DExtAdj[V]).unit.app ((DRes[V]).obj E)
        let e₁ := (derivedCompIso X (inf_le_right : U ⊓ V ≤ V)).app E
        let e₂ :=
          (derivedCompIso X (inf_le_right : U ⊓ V ≤ V)).app
            ((DLowerShriek[V]).obj E)
        exact e₁.inv ≫ (DRes≤[(inf_le_right : U ⊓ V ≤ V)]).map ηV ≫ e₂.hom
      exact η'
    let εU : (DLowerShriek[U]).obj E ⟶ E :=
      (DExtAdj[U]).counit.app E
    let εV : (DLowerShriek[V]).obj E ⟶ E :=
      (DExtAdj[V]).counit.app E
    ∃ α : ((DLowerShriek[U ⊓ V]).obj E) ⟶ ((DLowerShriek[U]).obj E ⊞ (DLowerShriek[V]).obj E),
      ∃ β : ((DLowerShriek[U]).obj E ⊞ (DLowerShriek[V]).obj E) ⟶ E,
        ∃ δ : E ⟶ ((DLowerShriek[U ⊓ V]).obj E)⟦(1 : ℤ)⟧,
          ((DExtAdj[U ⊓ V]).homEquiv ((DRes[U ⊓ V]).obj E) ((DLowerShriek[U]).obj E))
              (α ≫ biprod.fst) = ηU ∧
            ((DExtAdj[U ⊓ V]).homEquiv ((DRes[U ⊓ V]).obj E) ((DLowerShriek[V]).obj E))
              (α ≫ biprod.snd) = ηV ∧
            biprod.inl ≫ β = εU ∧
            -(biprod.inr ≫ β) = εV ∧
            Triangle.mk α β δ ∈ distTriang DModX := by
  obtain ⟨δ, hδ⟩ := ModuleDerived.MayerVietoris.exists_distinguishedTriangle U V hUV E
  exact ⟨ModuleDerived.MayerVietoris.firstMap U V E,
    ModuleDerived.MayerVietoris.secondMap U V E, δ,
    ModuleDerived.MayerVietoris.firstMap_fst U V E,
    ModuleDerived.MayerVietoris.firstMap_snd U V E,
    ModuleDerived.MayerVietoris.inl_secondMap U V E,
    ModuleDerived.MayerVietoris.inr_secondMap U V E, hδ⟩


/-- The represented-Hom bridge for a lower-shriek Mayer--Vietoris triangle.

The four edge formulas determine the first two maps. The proof identifies their represented
maps with restriction and overlap difference and applies Yoneda exactness at both middle terms.
-/
theorem moduleDerivedMayerVietorisHomSequence_exact
    (U V : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (E F : DModX)
    (α : ((DLowerShriek[U ⊓ V]).obj E) ⟶
      ((DLowerShriek[U]).obj E ⊞ (DLowerShriek[V]).obj E))
    (β : ((DLowerShriek[U]).obj E ⊞ (DLowerShriek[V]).obj E) ⟶ E)
    (δ : E ⟶ ((DLowerShriek[U ⊓ V]).obj E)⟦(1 : ℤ)⟧)
    (hαU :
      let ηU :
          (DRes[U ⊓ V]).obj E ⟶ (DRes[U ⊓ V]).obj ((DLowerShriek[U]).obj E) := by
        let η' : (DRes[U ⊓ V]).obj E ⟶ (DRes[U ⊓ V]).obj ((DLowerShriek[U]).obj E) := by
          let ηU : (DRes[U]).obj E ⟶ (DRes[U]).obj ((DLowerShriek[U]).obj E) :=
            (DExtAdj[U]).unit.app ((DRes[U]).obj E)
          let e₁ := (derivedCompIso X (inf_le_left : U ⊓ V ≤ U)).app E
          let e₂ := (derivedCompIso X (inf_le_left : U ⊓ V ≤ U)).app
            ((DLowerShriek[U]).obj E)
          exact e₁.inv ≫ (DRes≤[(inf_le_left : U ⊓ V ≤ U)]).map ηU ≫ e₂.hom
        exact η'
      (DExtAdj[U ⊓ V]).homEquiv ((DRes[U ⊓ V]).obj E) ((DLowerShriek[U]).obj E)
          (α ≫ biprod.fst) = ηU)
    (hαV :
      let ηV :
          (DRes[U ⊓ V]).obj E ⟶ (DRes[U ⊓ V]).obj ((DLowerShriek[V]).obj E) := by
        let η' : (DRes[U ⊓ V]).obj E ⟶ (DRes[U ⊓ V]).obj ((DLowerShriek[V]).obj E) := by
          let ηV : (DRes[V]).obj E ⟶ (DRes[V]).obj ((DLowerShriek[V]).obj E) :=
            (DExtAdj[V]).unit.app ((DRes[V]).obj E)
          let e₁ := (derivedCompIso X (inf_le_right : U ⊓ V ≤ V)).app E
          let e₂ := (derivedCompIso X (inf_le_right : U ⊓ V ≤ V)).app
            ((DLowerShriek[V]).obj E)
          exact e₁.inv ≫ (DRes≤[(inf_le_right : U ⊓ V ≤ V)]).map ηV ≫ e₂.hom
        exact η'
      (DExtAdj[U ⊓ V]).homEquiv ((DRes[U ⊓ V]).obj E) ((DLowerShriek[V]).obj E)
          (α ≫ biprod.snd) = ηV)
    (hβU :
      let εU : (DLowerShriek[U]).obj E ⟶ E := (DExtAdj[U]).counit.app E
      biprod.inl ≫ β = εU)
    (hβV :
      let εV : (DLowerShriek[V]).obj E ⟶ E := (DExtAdj[V]).counit.app E
      (- (biprod.inr ≫ β)) = εV)
    (hdist : Triangle.mk α β δ ∈ distTriang DModX) :
    ∃ δHom :
        AddCommGrpCat.of (Ext⁽(-1 : ℤ)⁾((DRes[U ⊓ V]).obj E, (DRes[U ⊓ V]).obj F)) ⟶
          AddCommGrpCat.of (E ⟶ F),
      (mk₃ δHom
          (biprod.lift
            (AddCommGrpCat.ofHom ((DRes[U]).mapAddHom : (E ⟶ F) →+ _))
            (AddCommGrpCat.ofHom ((DRes[V]).mapAddHom : (E ⟶ F) →+ _)))
          (biprod.desc
            (AddCommGrpCat.ofHom <|
              (leftComp _ (((derivedCompIso X
                (inf_le_left : U ⊓ V ≤ U)).app E).inv)).comp <|
                (rightComp _ (((derivedCompIso X
                  (inf_le_left : U ⊓ V ≤ U)).app F).hom)).comp <|
                  (DRes≤[(inf_le_left : U ⊓ V ≤ U)]).mapAddHom)
            (-(AddCommGrpCat.ofHom <|
              (leftComp _ (((derivedCompIso X
                (inf_le_right : U ⊓ V ≤ V)).app E).inv)).comp <|
                (rightComp _ (((derivedCompIso X
                  (inf_le_right : U ⊓ V ≤ V)).app F).hom)).comp <|
                  (DRes≤[(inf_le_right : U ⊓ V ≤ V)]).mapAddHom)))).Exact := by
  have hα := ModuleDerived.MayerVietoris.eq_firstMap U V E α hαU hαV
  have hβ := ModuleDerived.MayerVietoris.eq_secondMap U V E β hβU hβV
  rw [hα, hβ] at hdist
  exact ModuleDerived.MayerVietoris.hom_exact_of_triangle U V E F δ hdist


/-- Lemma 20.33.3: if a ringed space `X` is covered by two opens `U` and `V`, then for every
`E, F ∈ D(𝒪_X)` there exists a connecting morphism `δHom` such that the source-facing
Mayer-Vietoris Hom segment
`Ext⁻¹(E|_{U ∩ V}, F|_{U ∩ V}) ⟶ Hom(E, F) ⟶
 Hom(E|_U, F|_U) ⊞ Hom(E|_V, F|_V) ⟶ Hom(E|_{U ∩ V}, F|_{U ∩ V})`
with the canonical restriction and overlap-difference maps is exact. -/
@[stacks 08BW]
theorem module_derived_mayer_vietoris_hom_exact_segment
    (U V : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of V)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    [(Opens.grothendieckTopology (TopCat.of ((U ⊓ V : Opens X.carrier)))).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})]
    (hUV : U ⊔ V = ⊤) (E F : DModX) :
    ∃ δHom :
        AddCommGrpCat.of (Ext⁽(-1 : ℤ)⁾((DRes[U ⊓ V]).obj E, (DRes[U ⊓ V]).obj F)) ⟶
          AddCommGrpCat.of (E ⟶ F),
      (mk₃ δHom
          (biprod.lift
            (AddCommGrpCat.ofHom ((DRes[U]).mapAddHom : (E ⟶ F) →+ _))
            (AddCommGrpCat.ofHom ((DRes[V]).mapAddHom : (E ⟶ F) →+ _)))
          (biprod.desc
            (AddCommGrpCat.ofHom <|
              (leftComp _
                  (((derivedCompIso X
                    (inf_le_left : U ⊓ V ≤ U)).app E).inv)).comp <|
                (rightComp _
                    (((derivedCompIso X
                      (inf_le_left : U ⊓ V ≤ U)).app F).hom)).comp <|
                  (DRes≤[(inf_le_left : U ⊓ V ≤ U)]).mapAddHom)
            (-(AddCommGrpCat.ofHom <|
              (leftComp _
                  (((derivedCompIso X
                    (inf_le_right : U ⊓ V ≤ V)).app E).inv)).comp <|
                (rightComp _
                  (((derivedCompIso X
                      (inf_le_right : U ⊓ V ≤ V)).app F).hom)).comp <|
                  (DRes≤[(inf_le_right : U ⊓ V ≤ V)]).mapAddHom)))).Exact := by
  obtain ⟨α, β, δ, hαU, hαV, hβU, hβV, hdist⟩ :=
    moduleDerived_mayerVietoris_distinguishedTriangle U V hUV E
  exact moduleDerivedMayerVietorisHomSequence_exact U V E F α β δ hαU hαV hβU hβV hdist


/-- Two-open Hom lifting for prescribed local morphisms between fixed global objects. -/
theorem moduleDerived_mayerVietoris_existsHom (U V : Opens X.carrier)
    (hUV : U ⊔ V = ⊤) {E F : DModX}
    (a : (DRes[U]).obj E ⟶ (DRes[U]).obj F)
    (b : (DRes[V]).obj E ⟶ (DRes[V]).obj F)
    (h : ModuleDerived.MayerVietoris.restrictHom (W := U ⊓ V) inf_le_left a =
      ModuleDerived.MayerVietoris.restrictHom (W := U ⊓ V) inf_le_right b) :
    ∃ f : E ⟶ F, (DRes[U]).map f = a ∧ (DRes[V]).map f = b := by
  letI := OpenSubspace.preservesSheafificationForgetCommRing X U
  letI := OpenSubspace.preservesSheafificationForgetCommRing X V
  letI := OpenSubspace.preservesSheafificationForgetCommRing X (U ⊓ V)
  obtain ⟨δ, hδ⟩ := ModuleDerived.MayerVietoris.exists_distinguishedTriangle U V hUV E
  exact ModuleDerived.MayerVietoris.existsHom_of_triangle U V E F δ hδ a b h

end

end AlgebraicGeometry.RingedSpace

end

namespace CategoryTheory.ObjectProperty

noncomputable section

universe v w
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {C : Type w} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    (P : ObjectProperty C) [P.IsStableUnderShift ℤ]

/-- Shifted Hom in a full subcategory is the actual ambient shifted Hom.
Both maps are explicit: forget, then apply the canonical shift comparison; in the
reverse direction compose with its inverse and use `homMk`. -/
def shiftedHomAmbientEquiv (E F : P.FullSubcategory) (m : ℤ) :
    ShiftedHom E F m ≃+ ShiftedHom E.obj F.obj m where
  toFun γ := P.ι.map γ ≫ (P.ι.commShiftIso m).hom.app F
  invFun γ := homMk (γ ≫ (P.ι.commShiftIso m).inv.app F)
  left_inv γ := by
    apply hom_ext
    exact (Category.assoc γ.hom _ _).trans
      ((congrArg (fun t => γ.hom ≫ t)
        ((P.ι.commShiftIso m).hom_inv_id_app F)).trans
          (Category.comp_id γ.hom))
  right_inv γ := by
    exact (Category.assoc γ _ _).trans
      ((congrArg (fun t => γ ≫ t)
        ((P.ι.commShiftIso m).inv_hom_id_app F)).trans
          (Category.comp_id γ))
  map_add' γ δ := by
    exact (congrArg (fun t => t ≫ (P.ι.commShiftIso m).hom.app F)
      (P.ι.map_add (f := γ) (g := δ))).trans (Preadditive.add_comp _ _ _ _ _ _)

@[simp] theorem shiftedHomAmbientEquiv_apply
    (E F : P.FullSubcategory) (m : ℤ) (γ : ShiftedHom E F m) :
    shiftedHomAmbientEquiv P E F m γ =
      P.ι.map γ ≫ (P.ι.commShiftIso m).hom.app F := rfl

/-- The comparison preserves the given scalar action, rather than transporting a new one. -/
theorem shiftedHomAmbientEquiv_smul
    {R : Type*} [Ring R] [Linear R C]
    (E F : P.FullSubcategory) (m : ℤ) (r : R) (γ : ShiftedHom E F m) :
    shiftedHomAmbientEquiv P E F m (r • γ) =
      r • shiftedHomAmbientEquiv P E F m γ := by
  exact (congrArg (fun t => t ≫ (P.ι.commShiftIso m).hom.app F)
    (P.ι.map_smul r γ)).trans (Linear.smul_comp _ _ _ _ _ _)

end
end CategoryTheory.ObjectProperty
