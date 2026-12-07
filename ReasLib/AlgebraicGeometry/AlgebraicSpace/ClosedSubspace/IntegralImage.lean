module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dominant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Factorization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.Cancellation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyOpen

/-!
# Integral images of closed subspaces

The integral image is the reduced induced structure on the closure of the image
of the generic point, characterized by dominant factorization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ClosedSubspace

/-- The generic point of the integral algebraic space `Z.X`, determined by the
irreducible closed subset of its identity closed subspace. -/
noncomputable abbrev integralGenericPoint {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) [h : IsIntegral Z.X] : Points Z.X :=
  irreducibleSetEquivPoints.toEquiv (@irreducibleClosed S Z.X (id Z.X) h)

/-- `integralGenericPoint Z` is a generic point of `|Z.X|`. -/
theorem isGenericPoint_integralGenericPoint {S : Scheme.{u}} {X : AlgebraicSpace S}
    (Z : ClosedSubspace X) [IsIntegral Z.X] :
    IsGenericPoint (integralGenericPoint Z) (Set.univ : Set (Points Z.X)) := by
  let T := @irreducibleClosed S Z.X (id Z.X) (inferInstance : IsIntegral Z.X)
  have h := T.isIrreducible.isGenericPoint_genericPoint T.isClosed
  change IsGenericPoint (integralGenericPoint Z) (Set.range (Points.map (𝟙 Z.X))) at h
  have hr : Set.range (Points.map (𝟙 Z.X)) = Set.univ :=
    Set.range_eq_univ.mpr (fun x ↦ ⟨x, Points.map_id x⟩)
  rw [hr] at h
  exact h

/-- The integral closed subspace of `Y` obtained as the reduced induced structure
on the closure of the image of the generic point of `Z` along `f`. -/
noncomputable def integralImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [IsDecent Y] (Z : ClosedSubspace X) [IsIntegral Z.X] (f : X ⟶ Y) :
    ClosedSubspace Y :=
  ofIrreducibleClosed
    (irreducibleSetEquivPoints.toEquiv.symm
      (Points.map (Z.ι ≫ f) (integralGenericPoint Z)))

/-- The integral image is an integral closed subspace of `Y` whose underlying
point-set is the closure of the image of the generic point of `Z`. -/
theorem integralImage_spec {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [IsDecent Y] (Z : ClosedSubspace X) [IsIntegral Z.X] (f : X ⟶ Y) :
    IsIntegral (Z.integralImage f).X ∧
      IsGenericPoint (Points.map (Z.ι ≫ f) (integralGenericPoint Z))
        (Z.integralImage f).pointsSet ∧
      (Z.integralImage f).pointsSet =
        closure {Points.map (Z.ι ≫ f) (integralGenericPoint Z)} := by
  have hs := ofIrreducibleClosed_spec
    (irreducibleSetEquivPoints.toEquiv.symm
      (Points.map (Z.ι ≫ f) (integralGenericPoint Z)))
  change IsIntegral (Z.integralImage f).X ∧
    (Z.integralImage f).pointsSet =
      closure {Points.map (Z.ι ≫ f) (integralGenericPoint Z)} at hs
  exact ⟨hs.1, hs.2.symm ▸ isGenericPoint_closure, hs.2⟩

/-- The underlying point-set of the integral image is the closure of the image
of the generic point of `Z`. -/
theorem pointsSet_integralImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [IsDecent Y] (Z : ClosedSubspace X) [IsIntegral Z.X] (f : X ⟶ Y) :
    (Z.integralImage f).pointsSet =
      closure {Points.map (Z.ι ≫ f) (integralGenericPoint Z)} := by
  exact (integralImage_spec Z f).2.2

/-- The image of the generic point of `Z` is a generic point of the integral
image. -/
theorem isGenericPoint_integralImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [IsDecent Y] (Z : ClosedSubspace X) [IsIntegral Z.X] (f : X ⟶ Y) :
    IsGenericPoint (Points.map (Z.ι ≫ f) (integralGenericPoint Z))
      (Z.integralImage f).pointsSet := by
  exact (integralImage_spec Z f).2.1

/-- There is a unique morphism `g : Z.X ⟶ (Z.integralImage f).X` over `Y`
factoring `Z.ι ≫ f` through the inclusion of the integral image. -/
theorem existsUnique_hom_integralImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [IsDecent Y] (Z : ClosedSubspace X) [IsIntegral Z.X] (f : X ⟶ Y) :
    ∃! g : Z.X ⟶ (Z.integralImage f).X,
      g ≫ (Z.integralImage f).ι = Z.ι ≫ f := by
  letI := (Z.integralImage f).isClosedImmersion
  apply (IsClosedImmersion.existsUnique_lift_iff_range_subset
    (Z.integralImage f).ι (Z.ι ≫ f)).2
  change Set.range (Points.map (Z.ι ≫ f)) ⊆ (Z.integralImage f).pointsSet
  rw [pointsSet_integralImage]
  have h := image_closure_subset_closure_image
    (Points.continuous_map (Z.ι ≫ f)) (s := {integralGenericPoint Z})
  rw [(isGenericPoint_integralGenericPoint Z).def, Set.image_univ,
    Set.image_singleton] at h
  exact h

/-- Any integral closed subspace of `Y` admitting a dominant factorization of
`Z.ι ≫ f` has a unique morphism over `Y` to the integral image. -/
theorem unique_integralImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [IsDecent Y] (Z : ClosedSubspace X) [IsIntegral Z.X] (f : X ⟶ Y)
    (W : ClosedSubspace Y) [IsIntegral W.X]
    (h_factor : ∃ g : Z.X ⟶ W.X, g ≫ W.ι = Z.ι ≫ f ∧ Dominant g) :
    ∃! φ : W.X ⟶ (Z.integralImage f).X, φ ≫ (Z.integralImage f).ι = W.ι := by
  letI := (Z.integralImage f).isClosedImmersion
  apply (IsClosedImmersion.existsUnique_lift_iff_range_subset
    (Z.integralImage f).ι W.ι).2
  obtain ⟨g, hg, hdom⟩ := h_factor
  letI := hdom
  have hd : Dense (Set.range (Points.map g)) :=
    Dominant.spec (isPointsTopology_canonical W.X)
  obtain ⟨k, hk, _⟩ := existsUnique_hom_integralImage Z f
  have hr : Points.map W.ι '' Set.range (Points.map g) ⊆
      (Z.integralImage f).pointsSet := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨Points.map k z, ?_⟩
    simpa only [← Points.map_comp, hg, hk]
  exact (Points.continuous_map W.ι).range_subset_closure_image_dense hd |>.trans
    (closure_minimal hr (Z.integralImage f).isClosed_pointsSet)

/-- Any morphism `g : Z.X ⟶ (Z.integralImage f).X` over `Y` is dominant. -/
theorem dominant_hom_integralImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    [IsDecent Y] (Z : ClosedSubspace X) [IsIntegral Z.X] (f : X ⟶ Y)
    {g : Z.X ⟶ (Z.integralImage f).X}
    (hg : g ≫ (Z.integralImage f).ι = Z.ι ≫ f) :
    Dominant g := by
  letI := (Z.integralImage f).isClosedImmersion
  apply Dominant.of
  intro τ hτ
  have hτeq := isPointsTopology_eq_canonical hτ
  subst τ
  apply (isDenseRangeOnPoints_iff _ g).2
  have he := IsImmersion.isEmbedding_points (Z.integralImage f).ι
  have hc : closure {Points.map g (integralGenericPoint Z)} = Set.univ := by
    rw [he.closure_eq_preimage_closure_image, Set.image_singleton]
    have hp : Points.map (Z.integralImage f).ι
        (Points.map g (integralGenericPoint Z)) =
        Points.map (Z.ι ≫ f) (integralGenericPoint Z) := by
      rw [← Points.map_comp, hg]
    rw [hp, ← pointsSet_integralImage]
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨x, rfl⟩
  have hs : ({Points.map g (integralGenericPoint Z)} : Set _) ⊆
      Set.range (Points.map g) := by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨integralGenericPoint Z, rfl⟩
  intro x
  exact closure_mono hs (hc.symm ▸ Set.mem_univ x)

/-- If `f` is proper, then any dominant factorization of `Z.ι ≫ f` through an
integral closed subspace of `Y` is proper. -/
theorem proper_hom_integralImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f : X ⟶ Y} [Proper f] (Z : ClosedSubspace X) [IsIntegral Z.X]
    (Z' : ClosedSubspace Y) [IsIntegral Z'.X] (g : Z.X ⟶ Z'.X)
    (hg : g ≫ Z'.ι = Z.ι ≫ f) (h_dom : Dominant g) :
    Proper g := by
  letI := Z.isClosedImmersion
  letI := Z'.isClosedImmersion
  haveI : Proper (g ≫ Z'.ι) := by
    rw [hg]
    infer_instance
  exact Proper.of_comp g Z'.ι

/-- If `f` is proper, then any dominant factorization of `Z.ι ≫ f` through an
integral closed subspace of `Y` is surjective. -/
theorem surjective_hom_integralImage {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f : X ⟶ Y} [Proper f] (Z : ClosedSubspace X) [IsIntegral Z.X]
    (Z' : ClosedSubspace Y) [IsIntegral Z'.X] (g : Z.X ⟶ Z'.X)
    (hg : g ≫ Z'.ι = Z.ι ≫ f) (h_dom : Dominant g) :
    Surjective g := by
  letI := proper_hom_integralImage Z Z' g hg h_dom
  letI := h_dom
  have htop : IsPointsTopology Z'.X (instTopologicalSpacePoints Z'.X) := by
    intro U p hp hs
    exact (Points.isOpenQuotientMap_mapOfOver p hp hs).isQuotientMap
  have hd : Dense (Set.range (Points.map g)) := Dominant.spec htop
  have hc : IsClosed (Set.range (Points.map g)) :=
    (Closed.isClosedMap (f := g)).isClosed_range
  constructor
  intro y
  have heq : Set.range (Points.map g) = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  change y ∈ Set.range (Points.map g)
  rw [heq]
  exact Set.mem_univ y

/-- An integral closed subspace has an integral closed image under a morphism
with decent target, admitting a dominant factorization and a unique comparison
over the target from every integral closed subspace with such a factorization. -/
theorem existsUnique_integralImage {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} [IsDecent Y] (f : X ⟶ Y)
    (Z : ClosedSubspace X) [IsIntegral Z.X] :
    ∃ Z' : ClosedSubspace Y,
      IsIntegral Z'.X ∧
        (∃ g : Z.X ⟶ Z'.X, g ≫ Z'.ι = Z.ι ≫ f ∧ Dominant g) ∧
          ∀ (W : ClosedSubspace Y),
            IsIntegral W.X →
              (∃ g : Z.X ⟶ W.X, g ≫ W.ι = Z.ι ≫ f ∧ Dominant g) →
                ∃! φ : W.X ⟶ Z'.X, φ ≫ Z'.ι = W.ι := by
  refine ⟨Z.integralImage f, (integralImage_spec Z f).1, ?_, ?_⟩
  · obtain ⟨g, hg, _⟩ := existsUnique_hom_integralImage Z f
    exact ⟨g, hg, dominant_hom_integralImage Z f hg⟩
  · intro W hW hfactor
    letI := hW
    exact unique_integralImage Z f W hfactor

end AlgebraicGeometry.AlgebraicSpace.ClosedSubspace
