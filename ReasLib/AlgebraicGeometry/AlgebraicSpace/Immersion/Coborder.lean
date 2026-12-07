module

public import Mathlib.Topology.Defs.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Structure
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Cancellation

/-!
# Coborder factorization of immersions of algebraic spaces

An immersion `f : Z ⟶ X` of algebraic spaces has locally closed image in
`Points X`. Its coborder is therefore open, and `f` lifts uniquely through the
corresponding open subspace as a closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsImmersion

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S}

/-- The boundary of the image of `|Z|` in `|X|` along a morphism of algebraic
spaces. -/
def imageBoundary (f : Z ⟶ X) : Set (Points X) :=
  closure (Set.range (Points.map f)) \ Set.range (Points.map f)

/-- `imageBoundary f` is the complement of the image of `Points.map f` in its
closure. -/
theorem imageBoundary_eq (f : Z ⟶ X) :
    imageBoundary f =
      closure (Set.range (Points.map f)) \ Set.range (Points.map f) :=
  rfl

/-- The image boundary is the complement of the coborder of the image of
points. -/
theorem imageBoundary_eq_compl_coborder (f : Z ⟶ X) :
    imageBoundary f = (coborder (Set.range (Points.map f)))ᶜ :=
  by simp [imageBoundary, coborder]

variable (f : Z ⟶ X) [IsImmersion f]

/-- The image of an immersion is locally closed, so its boundary in `|X|` is
closed. -/
instance imageBoundary_isClosed : IsClosed (imageBoundary f) := by
  rw [imageBoundary_eq_compl_coborder]
  exact (AlgebraicGeometry.AlgebraicSpace.IsImmersion.isLocallyClosed_range_points f).isOpen_coborder.isClosed_compl

/-- The image boundary of an immersion, as a closed subset of `|X|`. -/
def imageBoundaryCloseds : Closeds (Points X) :=
  ⟨imageBoundary f, imageBoundary_isClosed f⟩

/-- The carrier of `imageBoundaryCloseds f` is `imageBoundary f`. -/
theorem imageBoundaryCloseds_carrier :
    (imageBoundaryCloseds f).carrier = imageBoundary f :=
  rfl

/-- The reduced induced closed subspace `∂Z` of `X` supported on the image
boundary of `f`. -/
def imageBoundarySubspace : ClosedSubspaceStructure (imageBoundaryCloseds f) :=
  ClosedSubspaceStructure.reduced (imageBoundaryCloseds f)

/-- `imageBoundarySubspace f` is the reduced induced closed subspace of `X` with
point-set `imageBoundary f`. -/
theorem imageBoundarySubspace_spec :
    (imageBoundarySubspace f).subspace.pointsSet = imageBoundary f ∧
      hasEtaleLocal (AlgebraicGeometry.IsReduced : ObjectProperty Scheme.{u})
        (imageBoundarySubspace f).space ∧
      IsClosedImmersion (imageBoundarySubspace f).ι :=
  by exact ⟨(ClosedSubspaceStructure.reduced_spec (imageBoundaryCloseds f)).1,
    (ClosedSubspaceStructure.reduced_spec (imageBoundaryCloseds f)).2,
    (imageBoundarySubspace f).subspace.isClosedImmersion⟩

/-- The inclusion of the reduced image-boundary subspace is a closed
immersion. -/
instance isClosedImmersion_imageBoundarySubspace_ι :
    IsClosedImmersion (imageBoundarySubspace f).ι :=
  (imageBoundarySubspace f).subspace.isClosedImmersion

/-- The coborder of the image of an immersion is open in `|X|`. -/
theorem isOpen_coborder_range :
    IsOpen (coborder (Set.range (Points.map f))) :=
  (AlgebraicGeometry.AlgebraicSpace.IsImmersion.isLocallyClosed_range_points f).isOpen_coborder

/-- The open subspace `X \ ∂Z` of `X` whose points are the coborder of the
image of `f`. -/
def coborderRange : OpenSubspace X :=
  OpenSubspace.fromOpens
    ⟨coborder (Set.range (Points.map f)), isOpen_coborder_range f⟩

/-- The point-set of `coborderRange f` is the coborder of the image of
`Points.map f`. -/
theorem coborderRange_pointsSet :
    (coborderRange f).pointsSet = coborder (Set.range (Points.map f)) :=
  OpenSubspace.fromOpens_pointsSet _

/-- The coborder range is an open subspace complementary to the reduced image
boundary. -/
theorem coborderRange_spec :
    IsOpenImmersion (coborderRange f).ι ∧
      (coborderRange f).pointsSet =
        (imageBoundarySubspace f).subspace.pointsSetᶜ :=
  ⟨(coborderRange f).isOpenImmersion,
    (coborderRange_pointsSet f).trans <| by
      rw [imageBoundarySubspace_spec f |>.1, imageBoundary_eq_compl_coborder]
      simp⟩

/-- The inclusion of the coborder range of an immersion is an open immersion. -/
instance isOpenImmersion_coborderRange_ι :
    IsOpenImmersion (coborderRange f).ι :=
  (coborderRange f).isOpenImmersion

/-- The image of an immersion lands in its coborder range. -/
theorem range_subset_coborderRange :
    Set.range (Points.map f) ⊆ (coborderRange f).pointsSet :=
  (coborderRange_pointsSet f).symm ▸ subset_coborder

/-- An immersion factors uniquely through its coborder open subspace. -/
theorem exists_liftCoborder :
    ∃ g : Z ⟶ (coborderRange f).X, g ≫ (coborderRange f).ι = f :=
  ⟨OpenSubspace.Construction.lift f (by
      change Set.range (Points.map f) ⊆ coborder (Set.range (Points.map f))
      exact subset_coborder),
    OpenSubspace.Construction.lift_ι f (by
      change Set.range (Points.map f) ⊆ coborder (Set.range (Points.map f))
      exact subset_coborder)⟩

/-- The closed-immersion stage of the coborder factorization of `f`. -/
def liftCoborder : Z ⟶ (coborderRange f).X :=
  OpenSubspace.Construction.lift f (by
    change Set.range (Points.map f) ⊆ coborder (Set.range (Points.map f))
    exact subset_coborder)

/-- The coborder lift composed with the coborder inclusion recovers `f`. -/
theorem liftCoborder_comp : liftCoborder f ≫ (coborderRange f).ι = f :=
  OpenSubspace.Construction.lift_ι f (by
    change Set.range (Points.map f) ⊆ coborder (Set.range (Points.map f))
    exact subset_coborder)

/-- The coborder lift of an immersion is a closed immersion. -/
instance isClosedImmersion_liftCoborder : IsClosedImmersion (liftCoborder f) :=
  by
  letI : IsImmersion (liftCoborder f ≫ (coborderRange f).ι) := by
    rw [liftCoborder_comp]
    infer_instance
  letI : LocallySeparated ((coborderRange f).ι) :=
    LocallySeparated.of_separated _
  letI : IsImmersion (liftCoborder f) :=
    IsImmersion.of_comp_of_locallySeparated (liftCoborder f) (coborderRange f).ι
  apply IsImmersion.of_isClosed_range_points (liftCoborder f)
  let e := Points.map ((coborderRange f).ι)
  let m := Points.map f
  let l := Points.map (liftCoborder f)
  have he : Topology.IsEmbedding e := IsImmersion.isEmbedding_points _
  have hrange : Set.range l = e ⁻¹' Set.range m := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      dsimp [e, l, m]
      rw [← Points.map_comp, liftCoborder_comp]
    · rintro ⟨y, hy⟩
      have h' : e (l y) = e z := by
        dsimp [e, l]
        rw [← Points.map_comp, liftCoborder_comp]
        exact hy
      exact ⟨y, he.injective h'⟩
  have hpre : e ⁻¹' Set.range m = e ⁻¹' closure (Set.range m) := by
    ext z
    constructor
    · intro hz
      exact subset_closure hz
    · intro hz
      have hz' : e z ∈ coborder (Set.range m) := by
        rw [← coborderRange_pointsSet f]
        exact ⟨z, rfl⟩
      rw [← coborder_inter_closure (s := Set.range m)]
      exact ⟨hz', hz⟩
  rw [hrange, hpre]
  exact isClosed_closure.preimage he.continuous

/-- The image of the coborder lift is closed in the coborder range. -/
instance isClosed_range_points_liftCoborder :
    IsClosed (Set.range (Points.map (liftCoborder f))) :=
  IsClosedImmersion.isClosed_range_points (liftCoborder f)

end IsImmersion

end AlgebraicGeometry.AlgebraicSpace
