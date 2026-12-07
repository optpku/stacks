module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Homeomorph.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicStack.AtlasLift
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points
public import ReasLib.AlgebraicGeometry.GroupoidsOver.MorphismProperty
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.BaseChange
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.Fpqc
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc.Comparison
import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Equivalence

/-!
# Canonical topology on algebraic-stack points

The topology on points is tested by preimages along smooth surjective scheme
atlases. Such atlases present the point space as a quotient space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Topology
open FiberedCategoryOver.Groupoids (overMap)
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Points

/-- The map on points induced by a morphism `p : GroupoidsOver.slice U ⟶ X` from a
scheme over `S`. It sends a point `x` of `U` to the class of the residue-field
point of `x`, postcomposed with `p`. -/
def mapOfSlice {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    {U : Over S} (p : GroupoidsOver.slice U ⟶ X) : U.left → Points X :=
  fun x ↦
    mk ((FieldValuedPoint.of (U.left.residueField x : Type u)
        (U.left.fromSpecResidueField x ≫ U.hom)
        (overMap (Over.homMk (U.left.fromSpecResidueField x)))).map p)

/-- `mapOfSlice p x` is the class of the residue-field point of `x`, postcomposed
with `p`. -/
theorem mapOfSlice_apply {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} (p : GroupoidsOver.slice U ⟶ X)
    (x : U.left) :
    mapOfSlice p x =
      mk ((FieldValuedPoint.of (U.left.residueField x : Type u)
          (U.left.fromSpecResidueField x ≫ U.hom)
          (overMap (Over.homMk (U.left.fromSpecResidueField x)))).map p) :=
  rfl

/-- The slice-to-points map is natural in morphisms of algebraic stacks. -/
theorem map_mapOfSlice {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {U : Over S}
    (p : GroupoidsOver.slice U ⟶ X) (f : X ⟶ Y) (x : U.left) :
    map f (mapOfSlice p x) = mapOfSlice (p ≫ f) x :=
  rfl

/-- Isomorphic slice morphisms induce the same map on scheme points. -/
theorem mapOfSlice_eq_of_iso {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} {p q : GroupoidsOver.slice U ⟶ X}
    (e : p ≅ q) (x : U.left) : mapOfSlice p x = mapOfSlice q x := by
  let a := (FieldValuedPoint.ofResidue x).map p
  let b := (FieldValuedPoint.ofResidue x).map q
  apply Quotient.sound
  refine ⟨⟨a, FieldValuedPoint.Factorization.refl a, ⟨𝟙 _, Category.id_comp _, ?_⟩⟩⟩
  exact (FieldValuedPoint.Factorization.refl b).fac_iso ≪≫
    Bicategory.whiskerLeftIso (FieldValuedPoint.ofResidue x).hom e.symm

/-- The map on scheme points commutes with a change of the source scheme. -/
theorem mapOfSlice_overMap {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U V : Over S} (f : U ⟶ V)
    (p : GroupoidsOver.slice V ⟶ X) (x : U.left) :
    mapOfSlice (overMap f ≫ p) x = mapOfSlice p (f.left x) := by
  let a := (FieldValuedPoint.ofResidue (U := U) x).map (overMap f ≫ p)
  let b := (FieldValuedPoint.ofResidue (U := V) (f.left x)).map p
  let g := Spec.map (f.left.residueFieldMap x)
  have hg : g ≫ b.structureHom = a.structureHom := by
    change g ≫ (V.left.fromSpecResidueField (f.left x) ≫ V.hom) =
      U.left.fromSpecResidueField x ≫ U.hom
    rw [← Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc, Over.w f]
  let c : a.overObj ⟶ b.overObj := Over.homMk g hg
  let ru : a.overObj ⟶ U := Over.homMk (U.left.fromSpecResidueField x) rfl
  let rv : b.overObj ⟶ V := Over.homMk (V.left.fromSpecResidueField (f.left x)) rfl
  have he : c ≫ rv = ru ≫ f := by
    apply Over.OverMorphism.ext
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f.left x
  have hi : overMap c ≫ b.hom ≅ a.hom := by
    change overMap c ≫ (overMap rv ≫ p) ≅ overMap ru ≫ (overMap f ≫ p)
    refine (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (eqToIso ?_) p ≪≫ α_ _ _ _
    rw [← overMap.comp, ← overMap.comp, he]
  exact Quotient.sound (show FieldValuedPoint.Equivalent a b from
    ⟨⟨a, FieldValuedPoint.Factorization.refl a, ⟨g, hg, hi⟩⟩⟩)

/-- The scheme and algebraic-space point maps agree under the slice comparison. -/
theorem mapSpace_ofOverSliceEquiv {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} (p : GroupoidsOver.slice U ⟶ X) (x : U.left) :
    mapSpace ((AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p)
      (AlgebraicSpace.ofOver.pointsEquiv U x) = mapOfSlice p x :=
  rfl

end Points

/-- A smooth scheme chart remains flat and locally of finite presentation when
its source is viewed as an algebraic space. -/
private theorem spaceChart_flat_lfp {S : Scheme.{u}} {X : GroupoidsOver S}
    {U : Over S} (p : GroupoidsOver.slice U ⟶ X) (hp : Groupoids.Hom.Smooth p) :
    Groupoids.Hom.Flat ((AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p) ∧
      Groupoids.Hom.LocallyOfFinitePresentation
        ((AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p) := by
  have hle : AlgebraicSpace.fppfPrecoverage S ≤ AlgebraicSpace.fpqcPrecoverage S := by
    intro F R hR
    obtain ⟨ι, Fᵢ, f, rfl⟩ := R.exists_eq_ofArrows
    exact (AlgebraicSpace.ofArrows_mem_fpqcPrecoverage_iff f).mpr
      (AlgebraicSpace.fpqcCovering_of_fppfCovering
        ((AlgebraicSpace.fppfCovering_iff_mem_precoverage Fᵢ f).mpr hR))
  letI : MorphismProperty.IsLocalAtTarget (@AlgebraicSpace.Smooth S)
      (AlgebraicSpace.fppfPrecoverage S) :=
    MorphismProperty.IsLocalAtTarget.of_le hle
  let q := (AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p
  have sq : (AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p ≅
      q ≫ (Bicategory.Equivalence.id X).hom := (ρ_ q).symm
  have hrep := (relativelyRepresentableByAlgebraicSpaces.iff_of_equivalence
    (AlgebraicSpace.ofOverSliceEquiv U) (Bicategory.Equivalence.id X) p q sq).mp
      hp.representable
  have hsm := (Groupoids.Hom.has.iff_of_equivalence (@AlgebraicSpace.Smooth S)
    (AlgebraicSpace.ofOverSliceEquiv U) (Bicategory.Equivalence.id X) p q sq
      hp.representable).mp hp.of_represents
  constructor
  · refine ⟨hrep, ?_⟩
    intro V y F fy hfy
    letI := hsm y F fy hfy
    constructor
    intro A B a b h ha hb w
    letI := AlgebraicSpace.Smooth.of_etale a b h ha hb w
    infer_instance
  · refine ⟨hrep, ?_⟩
    intro V y F fy hfy
    letI := hsm y F fy hfy
    constructor
    intro A B a b h ha hb w
    letI := AlgebraicSpace.Smooth.of_etale a b h ha hb w
    infer_instance

/-- A topology on the points of an algebraic stack is the canonical one when every
smooth surjective scheme atlas is a quotient map onto those points. -/
def IsPointsTopology {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    (τ : TopologicalSpace (Points X)) : Prop :=
  ∀ (U : Over S) (p : GroupoidsOver.slice U ⟶ X),
    Groupoids.Hom.Smooth p → Groupoids.Hom.Surjective p →
      @Topology.IsQuotientMap U.left (Points X)
        (inferInstance : TopologicalSpace U.left) τ (Points.mapOfSlice p)

/-- A topology is canonical on points of an algebraic stack exactly when every
smooth surjective scheme atlas is a quotient map. -/
theorem isPointsTopology_iff {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] (τ : TopologicalSpace (Points X)) :
    IsPointsTopology X τ ↔
      ∀ (U : Over S) (p : GroupoidsOver.slice U ⟶ X),
        Groupoids.Hom.Smooth p → Groupoids.Hom.Surjective p →
          @Topology.IsQuotientMap U.left (Points X)
            (inferInstance : TopologicalSpace U.left) τ (Points.mapOfSlice p) :=
  Iff.rfl

/-- A canonical topology on points makes every smooth surjective scheme atlas a
quotient map. -/
theorem isPointsTopology_isQuotientMap {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {τ : TopologicalSpace (Points X)}
    (hτ : IsPointsTopology X τ) {U : Over S} {p : GroupoidsOver.slice U ⟶ X}
    (hp_smooth : Groupoids.Hom.Smooth p) (hp_surj : Groupoids.Hom.Surjective p) :
    @Topology.IsQuotientMap U.left (Points X)
      (inferInstance : TopologicalSpace U.left) τ (Points.mapOfSlice p) :=
  hτ U p hp_smooth hp_surj

/-- Canonical topologies on the points of an algebraic stack are unique. -/
theorem isPointsTopology_unique {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {τ τ' : TopologicalSpace (Points X)}
    (hτ : IsPointsTopology X τ) (hτ' : IsPointsTopology X τ') : τ = τ' := by
  obtain ⟨U, p, hp_smooth, hp_surj⟩ := (inferInstance : AlgebraicStack X).existsSmoothSurjectiveAtlas
  obtain ⟨⟨h⟩, _⟩ := hτ U p hp_smooth hp_surj
  obtain ⟨⟨h'⟩, _⟩ := hτ' U p hp_smooth hp_surj
  exact h.trans h'.symm

namespace Points

/-- The topology on stack points in which a subset is open precisely when its
preimage under every smooth surjective scheme atlas is open. -/
@[implicit_reducible]
def topology {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X] :
    TopologicalSpace (Points X) where
  IsOpen W := ∀ (U : Over S) (p : GroupoidsOver.slice U ⟶ X),
    Groupoids.Hom.Smooth p → Groupoids.Hom.Surjective p →
      IsOpen (mapOfSlice p ⁻¹' W)
  isOpen_univ := by
    intro U p hp_smooth hp_surj
    exact isOpen_univ
  isOpen_inter := by
    intro W V hW hV U p hp_smooth hp_surj
    exact (hW U p hp_smooth hp_surj).inter (hV U p hp_smooth hp_surj)
  isOpen_sUnion := by
    intro s hs U p hp_smooth hp_surj
    simpa only [Set.preimage_sUnion] using
      isOpen_biUnion (fun W hW ↦ hs W hW U p hp_smooth hp_surj)

end Points

/-- The atlas-tested topology on stack points makes every smooth surjective
scheme atlas a quotient map. -/
theorem isPointsTopology_pointsTopology {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicStack X] : IsPointsTopology X (Points.topology X) :=
  sorry

namespace Points

/-- A set of points of `X` is open when its preimage along every flat
locally-of-finite-presentation map from an algebraic space is open. -/
def isOpen {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    (s : Set (Points X)) : Prop :=
  ∀ ⦃U : AlgebraicSpace S⦄ (p : U.toGroupoids ⟶ X)
    [Groupoids.Hom.Flat p] [Groupoids.Hom.LocallyOfFinitePresentation p],
    IsOpen (mapSpace p ⁻¹' s)

/-- The predicate `isOpen` is the final-openness condition along flat
locally-of-finite-presentation maps from algebraic spaces. -/
theorem isOpen_eq {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    (s : Set (Points X)) :
    isOpen s ↔
      ∀ ⦃U : AlgebraicSpace S⦄ (p : U.toGroupoids ⟶ X)
        [Groupoids.Hom.Flat p] [Groupoids.Hom.LocallyOfFinitePresentation p],
        IsOpen (mapSpace p ⁻¹' s) :=
  Iff.rfl

end Points

/-- The canonical topology on the points of an algebraic stack over `S`. -/
instance instTopologicalSpacePoints {S : Scheme.{u}} (X : GroupoidsOver S)
    [AlgebraicStack X] : TopologicalSpace (Points X) :=
  Points.topology X

namespace Points

/-- Continuity can be checked on compatible smooth surjective atlases. -/
private theorem continuous_map_via_atlas {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Continuous (map f) := by
  obtain ⟨V, y, hy_smooth, hy_surj⟩ :=
    (inferInstance : AlgebraicStack Y).existsSmoothSurjectiveAtlas
  obtain ⟨U, a, x, ⟨e⟩, hx_smooth, hx_surj⟩ :=
    exists_smoothSurjective_atlas_lift f y hy_smooth hy_surj
  have hx := isPointsTopology_isQuotientMap (isPointsTopology_pointsTopology X)
    hx_smooth hx_surj
  have hy := isPointsTopology_isQuotientMap (isPointsTopology_pointsTopology Y)
    hy_smooth hy_surj
  apply hx.continuous_iff.mpr
  have h : map f ∘ mapOfSlice x = mapOfSlice y ∘ a.left := by
    funext u
    exact (map_mapOfSlice x f u).trans
      ((mapOfSlice_eq_of_iso e u).trans (mapOfSlice_overMap a y u))
  rw [h]
  exact hy.continuous.comp a.left.continuous

/-- The point map of a scheme chart is continuous. -/
private theorem continuous_mapOfSlice_via_atlas {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} (p : GroupoidsOver.slice U ⟶ X) :
    Continuous (mapOfSlice p) := by
  have h := isPointsTopology_isQuotientMap
    (isPointsTopology_pointsTopology (GroupoidsOver.slice U))
    (p := 𝟙 _) inferInstance inferInstance
  have he : map p ∘ mapOfSlice (𝟙 (GroupoidsOver.slice U)) = mapOfSlice p := by
    funext x
    rfl
  rw [← he]
  exact (continuous_map_via_atlas p).comp h.continuous

/-- Algebraic-space points map continuously to the points of the associated stack. -/
private theorem continuous_ofAlgebraicSpace {S : Scheme.{u}} (F : AlgebraicSpace S) :
    Continuous (ofAlgebraicSpace : AlgebraicSpace.Points F → Points F.toGroupoids) := by
  refine ⟨fun s hs ↦ ?_⟩
  change AlgebraicSpace.Points.isOpen (ofAlgebraicSpace ⁻¹' s)
  intro U p hp
  change IsOpen (mapOfSlice
    ((AlgebraicSpace.ofOverSliceEquiv U).inv ≫ AlgebraicSpace.toGroupoids.map p) ⁻¹' s)
  exact hs.preimage (continuous_mapOfSlice_via_atlas _)

/-- Open sets in the canonical topology are those whose preimages along every
flat locally-of-finite-presentation map from an algebraic space are open. -/
theorem isOpen_iff {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
    (s : Set (Points X)) :
    IsOpen s ↔
      ∀ ⦃U : AlgebraicSpace S⦄ (p : U.toGroupoids ⟶ X)
        [Groupoids.Hom.Flat p] [Groupoids.Hom.LocallyOfFinitePresentation p],
        IsOpen (mapSpace p ⁻¹' s) := by
  constructor
  · intro hs U p hp_flat hp_lfp
    exact hs.preimage ((continuous_map_via_atlas p).comp (continuous_ofAlgebraicSpace U))
  · intro hs
    change ∀ (U : Over S) (p : GroupoidsOver.slice U ⟶ X),
      Groupoids.Hom.Smooth p → Groupoids.Hom.Surjective p →
        IsOpen (mapOfSlice p ⁻¹' s)
    intro U p hp_smooth hp_surj
    obtain ⟨hp_flat, hp_lfp⟩ := spaceChart_flat_lfp p hp_smooth
    letI := hp_flat
    letI := hp_lfp
    exact (hs ((AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p)).preimage
      (AlgebraicSpace.ofOver.continuous_pointsEquiv U)

/-- Every 1-morphism of algebraic stacks over `S` induces a continuous map on
points. -/
theorem continuous_map {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Continuous (map f) :=
  continuous_map_via_atlas f

/-- A flat locally-of-finite-presentation 1-morphism from an algebraic space is
continuous on points. -/
theorem continuous_mapSpace {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : AlgebraicSpace S} (p : U.toGroupoids ⟶ X)
    [Groupoids.Hom.Flat p] [Groupoids.Hom.LocallyOfFinitePresentation p] :
    Continuous (mapSpace p) := by
  exact ⟨fun s hs ↦ (isOpen_iff s).mp hs p⟩

/-- A flat locally-of-finite-presentation 1-morphism from an algebraic space is
open on points. -/
theorem isOpenMap_mapSpace {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : AlgebraicSpace S} (p : U.toGroupoids ⟶ X)
    [Groupoids.Hom.Flat p] [Groupoids.Hom.LocallyOfFinitePresentation p] :
    IsOpenMap (mapSpace p) :=
  sorry

/-- The canonical topology is coinduced by any smooth surjective scheme atlas. -/
theorem eq_coinduced_mapSlice {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} (p : GroupoidsOver.slice U ⟶ X)
    [Groupoids.Hom.Smooth p] [Groupoids.Hom.Surjective p] :
    instTopologicalSpacePoints X =
      TopologicalSpace.coinduced (mapSlice p) inferInstance := by
  exact (isPointsTopology_isQuotientMap (isPointsTopology_pointsTopology X)
    (p := p) inferInstance inferInstance).eq_coinduced

/-- A smooth surjective scheme atlas is an open quotient map onto the points of
`X`. -/
theorem isOpenQuotientMap_mapSlice {S : Scheme.{u}} {X : GroupoidsOver S}
    [AlgebraicStack X] {U : Over S} (p : GroupoidsOver.slice U ⟶ X)
    [Groupoids.Hom.Smooth p] [Groupoids.Hom.Surjective p] :
    IsOpenQuotientMap (mapSlice p) := by
  obtain ⟨hp_flat, hp_lfp⟩ := spaceChart_flat_lfp p inferInstance
  letI := hp_flat
  letI := hp_lfp
  have hq := isPointsTopology_isQuotientMap (isPointsTopology_pointsTopology X)
    (p := p) inferInstance inferInstance
  refine ⟨hq.surjective, hq.continuous, ?_⟩
  exact (isOpenMap_mapSpace ((AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p)).comp
    (AlgebraicSpace.ofOver.pointsHomeomorph U).isOpenMap

/-- Evaluating a factorization of stack points recovers the algebraic-space triangle. -/
private theorem spaceFactorization_fac {S : Scheme.{u}} {F : AlgebraicSpace S}
    {r : FieldValuedPoint F.toGroupoids} {p : AlgebraicSpace.FieldValuedPoint F}
    (a : FieldValuedPoint.Factorization r (FieldValuedPoint.ofAlgebraicSpace p)) :
    AlgebraicSpace.ofOverHomMk a.schemeHom a.fac_structure ≫ p.hom =
      AlgebraicSpace.toGroupoids.eval
        ((AlgebraicSpace.ofOverSliceEquiv r.overObj).hom ≫ r.hom) := by
  have h := AlgebraicSpace.toGroupoids.eval.eq_of_isomorphic
    ⟨Bicategory.whiskerLeftIso (AlgebraicSpace.ofOverSliceEquiv r.overObj).hom a.fac_iso⟩
  change AlgebraicSpace.toGroupoids.eval
    (AlgebraicSpace.toGroupoids.map
      (AlgebraicSpace.ofOverHomMk a.schemeHom a.fac_structure ≫ p.hom)) = _ at h
  exact (AlgebraicSpace.toGroupoids.eval.map _).symm.trans h

/-- The comparison of points reflects common extensions and is surjective. -/
private theorem ofAlgebraicSpace_bijective {S : Scheme.{u}} (F : AlgebraicSpace S) :
    Function.Bijective (ofAlgebraicSpace : AlgebraicSpace.Points F → Points F.toGroupoids) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q h
    obtain ⟨e⟩ := Quotient.exact h
    let r := AlgebraicSpace.FieldValuedPoint.of e.point.K e.point.structureHom
      (AlgebraicSpace.toGroupoids.eval
        ((AlgebraicSpace.ofOverSliceEquiv e.point.overObj).hom ≫ e.point.hom))
    exact Quotient.sound (show AlgebraicSpace.FieldValuedPoint.Equivalent p q from
      ⟨⟨r, ⟨e.left.schemeHom, e.left.fac_structure, spaceFactorization_fac e.left⟩,
        ⟨e.right.schemeHom, e.right.fac_structure, spaceFactorization_fac e.right⟩⟩⟩)
  · intro x
    refine Quotient.inductionOn x ?_
    intro p
    let e := AlgebraicSpace.ofOverSliceEquiv p.overObj
    let r := AlgebraicSpace.FieldValuedPoint.of p.K p.structureHom
      (AlgebraicSpace.toGroupoids.eval (e.hom ≫ p.hom))
    obtain ⟨η⟩ := (AlgebraicSpace.toGroupoids.eval.eq_iff_isomorphic
      (AlgebraicSpace.toGroupoids.map r.hom) (e.hom ≫ p.hom)).mp
        (AlgebraicSpace.toGroupoids.eval.map r.hom)
    have hi : (FieldValuedPoint.ofAlgebraicSpace r).hom ≅ p.hom :=
      Bicategory.whiskerLeftIso e.inv η ≪≫ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso e.counit p.hom ≪≫ λ_ p.hom
    refine ⟨AlgebraicSpace.Points.mk r, Quotient.sound ?_⟩
    exact ⟨⟨p, ⟨𝟙 _, Category.id_comp _,
      (FieldValuedPoint.Factorization.refl (FieldValuedPoint.ofAlgebraicSpace r)).fac_iso ≪≫ hi⟩,
      FieldValuedPoint.Factorization.refl p⟩⟩

/-- Passage from algebraic-space points to stack points is a homeomorphism onto
the canonical topology. -/
theorem ofAlgebraicSpace_isHomeomorph {S : Scheme.{u}} (F : AlgebraicSpace S) :
    IsHomeomorph (ofAlgebraicSpace : AlgebraicSpace.Points F → Points F.toGroupoids) := by
  refine ⟨continuous_ofAlgebraicSpace F, ?_, ofAlgebraicSpace_bijective F⟩
  have h : mapSpace (𝟙 F.toGroupoids) =
      (ofAlgebraicSpace : AlgebraicSpace.Points F → Points F.toGroupoids) := by
    funext x
    refine Quotient.inductionOn x ?_
    intro p
    rfl
  rw [← h]
  exact isOpenMap_mapSpace (𝟙 F.toGroupoids)

end Points

/-- The canonical topology on points of algebraic stacks over `S`
makes every 1-morphism of algebraic stacks continuous on points, and makes every
flat locally-of-finite-presentation 1-morphism from an algebraic space continuous
and open on points. -/
theorem instTopologicalSpacePoints_spec (S : Scheme.{u}) :
    (∀ {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y),
      Continuous (Points.map f)) ∧
      ∀ {X : GroupoidsOver S} [AlgebraicStack X] {U : AlgebraicSpace S}
        (p : U.toGroupoids ⟶ X) [Groupoids.Hom.Flat p]
        [Groupoids.Hom.LocallyOfFinitePresentation p],
        Continuous (Points.mapSpace p) ∧ IsOpenMap (Points.mapSpace p) := by
  constructor
  · intro X Y hX hY f
    exact Points.continuous_map f
  · intro X hX U p hp_flat hp_lfp
    exact ⟨Points.continuous_mapSpace p, Points.isOpenMap_mapSpace p⟩

/-- A family of topologies on points of algebraic stacks over `S`
with functorial continuity and flat locally-of-finite-presentation openness from
algebraic spaces coincides with the canonical topology. -/
theorem Points.unique {S : Scheme.{u}}
    (τ : ∀ (X : GroupoidsOver S) [AlgebraicStack X], TopologicalSpace (Points X))
    (h_continuous : ∀ {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
      (f : X ⟶ Y), Continuous[τ X, τ Y] (Points.map f))
    (h_fppf : ∀ {X : GroupoidsOver S} [AlgebraicStack X] {U : AlgebraicSpace S}
      (p : U.toGroupoids ⟶ X) [Groupoids.Hom.Flat p]
      [Groupoids.Hom.LocallyOfFinitePresentation p],
      Continuous[inferInstance, τ X] (Points.mapSpace p) ∧
        @IsOpenMap (AlgebraicSpace.Points U) (Points X) inferInstance (τ X)
          (Points.mapSpace p))
    (X : GroupoidsOver S) [AlgebraicStack X] :
    τ X = instTopologicalSpacePoints X := by
  apply isPointsTopology_unique (τ := τ X) (τ' := instTopologicalSpacePoints X)
    ?_ (isPointsTopology_pointsTopology X)
  intro U p hp_smooth hp_surj
  obtain ⟨hp_flat, hp_lfp⟩ := spaceChart_flat_lfp p hp_smooth
  letI := hp_flat
  letI := hp_lfp
  have hsurj : Function.Surjective (Points.mapOfSlice p) := by
    obtain ⟨_, hsurj⟩ := isPointsTopology_isQuotientMap
      (isPointsTopology_pointsTopology X) hp_smooth hp_surj
    exact hsurj
  have hc : Continuous[inferInstance, τ X] (Points.mapOfSlice p) :=
    (h_fppf ((AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p)).1.comp
      (AlgebraicSpace.ofOver.continuous_pointsEquiv U)
  have ho : @IsOpenMap U.left (Points X) inferInstance (τ X) (Points.mapOfSlice p) :=
    (h_fppf ((AlgebraicSpace.ofOverSliceEquiv U).hom ≫ p)).2.comp
      (AlgebraicSpace.ofOver.pointsHomeomorph U).isOpenMap
  exact ho.isQuotientMap hc hsurj

end AlgebraicGeometry.AlgebraicStack
