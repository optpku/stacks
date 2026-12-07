module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.ClosedImmersion
import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Lifting
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Monomorphism
import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.ClosedImmersion.Factorization
public import Mathlib.Topology.Sets.Closeds

/-!
# Closed substacks with prescribed points

Closed replete object properties determine literal restricted algebraic stacks.
Their inclusions define the underlying subsets of the ambient point space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Groupoids.Hom
open FiberedCategoryOver.Groupoids (toFunctor)
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace Substack

/-- The groupoid fibration obtained by restricting to a closed object property. -/
def closedCategory (X : GroupoidsOver S) (P : ObjectProperty X.total)
    (hP : IsClosed X P) : GroupoidsOver S :=
  category X P (by
    obtain ⟨h, _⟩ := hP.2
    exact h)

/-- The literal inclusion of the category of a closed object property. -/
def closedInclusion (X : GroupoidsOver S) (P : ObjectProperty X.total)
    (hP : IsClosed X P) : closedCategory X P hP ⟶ X :=
  inclusion X P (by
    obtain ⟨h, _⟩ := hP.2
    exact h)

/-- The category restricted to a closed object property is an algebraic stack. -/
instance instAlgebraicStack_closedCategory (X : GroupoidsOver S)
    (P : ObjectProperty X.total) (hP : IsClosed X P) :
    AlgebraicStack (closedCategory X P hP) := by
  obtain ⟨h, hA, _⟩ := hP.2
  exact hA

/-- The inclusion of a closed object property is a closed immersion. -/
instance instClosedImmersion_closedInclusion (X : GroupoidsOver S)
    (P : ObjectProperty X.total) (hP : IsClosed X P) :
    ClosedImmersion (closedInclusion X P hP) := by
  obtain ⟨h, _, hI⟩ := hP.2
  exact hI

/-- The essential image of the literal inclusion of a closed object property
is that object property. -/
theorem closedInclusion_essImage (X : GroupoidsOver S) (P : ObjectProperty X.total)
    (hP : IsClosed X P) : (toFunctor (closedInclusion X P hP)).essImage = P := by
  letI : P.IsClosedUnderIsomorphisms := hP.1
  ext x
  constructor
  · rintro ⟨y, ⟨e⟩⟩
    exact P.prop_of_iso e y.property
  · intro hx
    exact ⟨⟨x, hx⟩, ⟨Iso.refl x⟩⟩

/-- The underlying point-set of a closed object property is the range of its inclusion. -/
def pointsSet (X : GroupoidsOver S) [AlgebraicStack X] (P : ObjectProperty X.total)
    (hP : IsClosed X P) : Set (Points X) :=
  Set.range (Points.map (closedInclusion X P hP))

/-- Passing from a closed immersion to its essential-image substack preserves
its range on points. -/
theorem pointsSet_essImage {X Y : GroupoidsOver S} [AlgebraicStack X]
    [AlgebraicStack Y] (i : Y ⟶ X) [ClosedImmersion i] :
    pointsSet X (toFunctor i).essImage (image_isClosed i) =
      Set.range (Points.map i) := by
  obtain ⟨h, j, hj, ⟨e⟩⟩ := (existsUnique_image i).2.1
  obtain ⟨q⟩ := hj.nonempty
  let k : closedCategory X (toFunctor i).essImage (image_isClosed i) ⟶ Y :=
    FiberedCategoryOver.Groupoids.ofBasedFunctor q.inverse
  have ε : k ≫ j ≅ 𝟙 _ := Bicategory.InducedBicategory.isoMk q.counitIso
  have δ : k ≫ i ≅ closedInclusion X (toFunctor i).essImage (image_isClosed i) :=
    Bicategory.whiskerLeftIso k e.symm ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso ε _ ≪≫ (λ_ _)
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := Quotient.exists_rep y
    exact Points.mem_range_map_of_iso p.structureHom _ (p.hom ≫ k)
      ⟨(α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso p.hom δ⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := Quotient.exists_rep y
    exact Points.mem_range_map_of_iso p.structureHom _ (p.hom ≫ j)
      ⟨(α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso p.hom e⟩

end Substack

variable {X : GroupoidsOver S} [AlgebraicStack X]

/-- A structure on a closed subset of the point space is a closed replete
object property with exactly that underlying point-set. -/
def ClosedSubstackStructure (Z : Closeds (Points X)) :=
  {P : ObjectProperty X.total // ∃ hP : Substack.IsClosed X P,
    Substack.pointsSet X P hP = Z.carrier}

namespace ClosedSubstackStructure

variable {Z : Closeds (Points X)}

/-- A closed object property with a prescribed point-set gives a structure on that set. -/
def ofProperty (P : ObjectProperty X.total) (hP : Substack.IsClosed X P)
    (hZ : Substack.pointsSet X P hP = Z.carrier) : ClosedSubstackStructure Z :=
  ⟨P, hP, hZ⟩

/-- The underlying stack of a structure is the literal restricted category. -/
abbrev Y (T : ClosedSubstackStructure Z) : GroupoidsOver S :=
  Substack.closedCategory X T.val (by
    obtain ⟨hP, _⟩ := T.property
    exact hP)

/-- The inclusion of a structure is the literal full-subcategory inclusion. -/
abbrev ι (T : ClosedSubstackStructure Z) : T.Y ⟶ X :=
  Substack.closedInclusion X T.val (by
    obtain ⟨hP, _⟩ := T.property
    exact hP)

/-- A structure includes by a closed immersion whose range is the prescribed point-set. -/
theorem spec (T : ClosedSubstackStructure Z) :
    ClosedImmersion T.ι ∧ Set.range (Points.map T.ι) = Z.carrier := by
  refine ⟨inferInstance, ?_⟩
  obtain ⟨hP, hZ⟩ := T.property
  exact hZ

/-- A field-valued point supported on a closed substack takes every object of
its source slice into that substack. -/
theorem fieldValuedPoint_mem (T : ClosedSubstackStructure Z) (p : FieldValuedPoint X)
    (hp : Points.mk p ∈ Z.carrier) (a : (GroupoidsOver.slice p.overObj).total) :
    T.val ((toFunctor p.hom).obj a) := by
  letI : Subsingleton p.overObj.left := by
    change Subsingleton (PrimeSpectrum p.K)
    exact Ring.KrullDimLE.subsingleton_primeSpectrum p.K
  letI : AlgebraicGeometry.IsReduced p.overObj.left := by
    change AlgebraicGeometry.IsReduced (Spec (.of p.K))
    infer_instance
  have hs := (Points.isOpenQuotientMap_mapSlice
    (𝟙 (GroupoidsOver.slice p.overObj))).surjective
  haveI : Subsingleton (Points (GroupoidsOver.slice p.overObj)) := by
    constructor
    intro x y
    obtain ⟨x', rfl⟩ := hs x
    obtain ⟨y', rfl⟩ := hs y
    exact congrArg _ (Subsingleton.elim x' y')
  have hrange : Set.range (Points.map p.hom) ⊆ Set.range (Points.map T.ι) := by
    rintro z ⟨w, rfl⟩
    let q : FieldValuedPoint (GroupoidsOver.slice p.overObj) :=
      FieldValuedPoint.of p.K p.structureHom (𝟙 _)
    have hw : w = Points.mk q := Subsingleton.elim _ _
    rw [hw]
    have hq : Points.map p.hom (Points.mk q) = Points.mk p := by
      cases p
      rfl
    rw [hq, (spec T).2]
    exact hp
  obtain ⟨g, ⟨e⟩⟩ :=
    (ClosedImmersion.factorsThrough_iff_range_subset T.ι p.hom).mpr hrange
  letI : T.val.IsClosedUnderIsomorphisms := (by
    obtain ⟨hP, _⟩ := T.property
    exact hP.1)
  let ea : (toFunctor (g ≫ T.ι)).obj a ≅ (toFunctor p.hom).obj a :=
    { hom := (FiberedCategoryOver.Groupoids.toNatTrans e.hom).app a
      inv := (FiberedCategoryOver.Groupoids.toNatTrans e.inv).app a
      hom_inv_id := congrArg
        (fun η => (FiberedCategoryOver.Groupoids.toNatTrans η).app a) e.hom_inv_id
      inv_hom_id := congrArg
        (fun η => (FiberedCategoryOver.Groupoids.toNatTrans η).app a) e.inv_hom_id }
  exact T.val.prop_of_iso ea ((toFunctor g).obj a).property

/-- Lift a supported field-valued point by restricting its actual functor to
the full subcategory, preserving its field and structure morphism. -/
def liftFieldValuedPoint (T : ClosedSubstackStructure Z) (p : FieldValuedPoint X)
    (hp : Points.mk p ∈ Z.carrier) : FieldValuedPoint T.Y :=
  FieldValuedPoint.of p.K p.structureHom
    (FiberedCategoryOver.Groupoids.ofBasedFunctor
      { toFunctor := T.val.lift (toFunctor p.hom) (fieldValuedPoint_mem T p hp)
        w := FiberedCategoryOver.Groupoids.comm p.hom })

/-- Postcomposing the literal lift with the inclusion recovers the original
field-valued point. -/
@[simp]
theorem liftFieldValuedPoint_map (T : ClosedSubstackStructure Z) (p : FieldValuedPoint X)
    (hp : Points.mk p ∈ Z.carrier) : (liftFieldValuedPoint T p hp).map T.ι = p := by
  cases p
  rfl

end ClosedSubstackStructure

end AlgebraicGeometry.AlgebraicStack
