module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Types
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder.Vanishing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood

/-!
# Canonical infinitesimal stages of formal algebraic spaces

The stages are the subfunctors defined by vanishing of successive powers of
the pulled-back reduction ideal. Stage `n` uses the power `n + 1`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.ReductionData

variable {S : Scheme.{u}}

/-- A morphism `ξ : T ⟶ X` from a scheme over `S` factors through the `n`th
infinitesimal stage of `X` when `X_red ×_X T ⟶ T` is an `n`th-order
thickening, i.e. when `I^{n+1} = 0` for the ideal sheaf of that closed
immersion. -/
def factorsThroughStage {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    (R : ReductionData X) (n : ℕ) {U : Over S} (ξ : yoneda.obj U ⟶ X) : Prop :=
  AlgebraicSpace.IsNthOrderThickening n
    (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom R.representable ξ)

/-- Factoring through the `n`th infinitesimal stage is `n`th-order thickening of
the reduction pullback. -/
theorem factorsThroughStage_iff {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] (R : ReductionData X) (n : ℕ) {U : Over S}
    (ξ : yoneda.obj U ⟶ X) :
    factorsThroughStage R n ξ ↔
      AlgebraicSpace.IsNthOrderThickening n
        (AlgebraicSpace.representableByAlgebraicSpaces.pullbackHom
          R.representable ξ) :=
  Iff.rfl

/-- Restriction of a test morphism along a map of schemes preserves factoring
through an infinitesimal stage. -/
theorem factorsThroughStage_map {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] (R : ReductionData X) (n : ℕ) {T T' : (Over S)ᵒᵖ}
    (φ : T ⟶ T') {x : X.obj T}
    (hx : factorsThroughStage R n (yonedaEquiv.symm x)) :
    factorsThroughStage R n (yonedaEquiv.symm (X.map φ x)) :=
  sorry

/-- If a morphism factors through stage `n` and `n ≤ m`, then it factors through
stage `m`. -/
theorem factorsThroughStage_of_le {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m)
    {U : Over S} {ξ : yoneda.obj U ⟶ X} (hξ : factorsThroughStage R n ξ) :
    factorsThroughStage R m ξ := by
  apply (AlgebraicSpace.isNthOrderThickening_iff m _).2
  refine ⟨hξ.toIsFiniteOrderThickening.isClosedImmersion, ?_⟩
  intro U
  apply le_bot_iff.mp
  exact (Ideal.pow_le_pow_right (Nat.add_le_add_right hnm 1)).trans
    (le_of_eq (hξ.pow_succ_eq_zero U))

/-- Points of the reduction, composed with `R.ι`, factor through every
infinitesimal stage. -/
theorem factorsThroughStage_of_reduction {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] (R : ReductionData X) (n : ℕ) {T : (Over S)ᵒᵖ}
    (y : (R.space).functorOfPoints.obj T) :
    factorsThroughStage R n (yonedaEquiv.symm ((R.ι).app T y)) :=
  sorry

/-- The subfunctor of `X` whose `T`-points are morphisms `T ⟶ X` that factor
through the `n`th infinitesimal stage. -/
def stageFunctor {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    (R : ReductionData X) (n : ℕ) : (Over S)ᵒᵖ ⥤ Type u where
  obj T := {x : X.obj T // factorsThroughStage R n (yonedaEquiv.symm x)}
  map φ := TypeCat.ofHom fun x ↦ ⟨X.map φ x.val, factorsThroughStage_map R n φ x.property⟩
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change X.map (𝟙 T) x.val = x.val
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change X.map (f ≫ g) x.val = X.map g (X.map f x.val)
    simp

/-- The value of `stageFunctor R n` at a test object is the subtype of points
factoring through stage `n`. -/
theorem stageFunctor_obj {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    (R : ReductionData X) (n : ℕ) (T : (Over S)ᵒᵖ) :
    (stageFunctor R n).obj T =
      {x : X.obj T // factorsThroughStage R n (yonedaEquiv.symm x)} :=
  rfl

/-- A `T`-point of `X` lies on `stageFunctor R n` if and only if it factors
through the `n`th infinitesimal stage. -/
theorem mem_stageFunctor {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    (R : ReductionData X) {n : ℕ} {T : (Over S)ᵒᵖ} {x : X.obj T} :
    (∃ p : (stageFunctor R n).obj T, p.val = x) ↔
      factorsThroughStage R n (yonedaEquiv.symm x) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact p.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The `n`th infinitesimal stage of the reduction of `X` is an algebraic
space. -/
theorem isAlgebraicSpace_stageFunctor {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    AlgebraicSpace.IsAlgebraicSpace (stageFunctor R n) :=
  sorry

/-- The `n`th infinitesimal neighbourhood of `X_red` in `X`, as an algebraic
space over `S`. Stage `n` is cut out by `I^{n+1} = 0`, matching
`IsNthOrderThickening n`. -/
def infinitesimalStage {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) : AlgebraicSpace S :=
  AlgebraicSpace.ofFunctor (stageFunctor R n)
    (isAlgebraicSpace_stageFunctor R n).isSheaf
    (isAlgebraicSpace_stageFunctor R n).representableDiagonal
    (isAlgebraicSpace_stageFunctor R n).atlas

/-- The functor of points of `infinitesimalStage R n` is `stageFunctor R n`. -/
theorem infinitesimalStage_functorOfPoints {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    (infinitesimalStage R n).functorOfPoints = stageFunctor R n :=
  rfl

/-- The canonical morphism from the `n`th infinitesimal stage to `X`. -/
def stageι {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    (infinitesimalStage R n).functorOfPoints ⟶ X where
  app T := TypeCat.ofHom fun x ↦ x.val
  naturality T T' f := by
    rfl

/-- On `T`-points, `stageι R n` forgets the factoring witness. -/
theorem stageι_app {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) (T : (Over S)ᵒᵖ)
    (x : (infinitesimalStage R n).functorOfPoints.obj T) :
    (stageι R n).app T x = x.val :=
  rfl

/-- The transition morphism of infinitesimal stages for `n ≤ m`. -/
def stageHom {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    infinitesimalStage R n ⟶ infinitesimalStage R m where
  app T := TypeCat.ofHom fun x ↦ ⟨x.val, factorsThroughStage_of_le R hnm x.property⟩
  naturality T T' f := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- The canonical immersion of Lean object `0` into object `m`. -/
def stageHomZero {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) (m : ℕ) :
    infinitesimalStage R 0 ⟶ infinitesimalStage R m :=
  stageHom R (Nat.zero_le m)

/-- `stageHomZero R m` is the stage transition along `0 ≤ m`. -/
theorem stageHomZero_eq {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (m : ℕ) :
    stageHomZero R m = stageHom R (Nat.zero_le m) :=
  rfl

/-- The canonical map `X_red ⟶ X_n` over `X`. -/
def fromReduction {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    R.space ⟶ infinitesimalStage R n where
  app T := TypeCat.ofHom fun y ↦
    ⟨(R.ι).app T y, factorsThroughStage_of_reduction R n y⟩
  naturality T T' f := by
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    exact congrArg (fun t : R.space.functorOfPoints.obj T ⟶ X.obj T' ↦ t y)
      (R.ι.naturality f)

/-- The diagram of infinitesimal stages, indexed by `ℕ`. -/
def infinitesimalStages {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) : ℕ ⥤ AlgebraicSpace S where
  obj n := infinitesimalStage R n
  map f := stageHom R (leOfHom f)
  map_id n := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- Objects of `infinitesimalStages R` are the infinitesimal stages. -/
theorem infinitesimalStages_obj {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    (infinitesimalStages R).obj n = infinitesimalStage R n :=
  rfl

/-- Transition maps of `infinitesimalStages R` are `stageHom`. -/
theorem infinitesimalStages_map {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X)
    {n m : ℕ} (f : n ⟶ m) :
    (infinitesimalStages R).map f = stageHom R (leOfHom f) :=
  rfl

/-- Stage inclusions are compatible with the canonical maps to `X`. -/
theorem stageι_comp {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    AlgebraicSpace.forgetToPresheaf.map (stageHom R hnm) ≫ stageι R m =
      stageι R n := by
  rfl

/-- The reduction triangle: `fromReduction R n` then `stageι R n` recovers
`R.ι`. -/
theorem fromReduction_comp_stageι {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    AlgebraicSpace.forgetToPresheaf.map (fromReduction R n) ≫ stageι R n =
      R.ι := by
  rfl

/-- The cocone of infinitesimal stages with vertex `X`. -/
def infinitesimalCocone {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) :
    Cocone (infinitesimalStages R ⋙ AlgebraicSpace.forgetToPresheaf) where
  pt := X
  ι :=
    { app n := stageι R n
      naturality n m f := by
        change AlgebraicSpace.forgetToPresheaf.map (stageHom R (leOfHom f)) ≫
          stageι R m = stageι R n ≫ 𝟙 X
        simpa using stageι_comp R (leOfHom f) }

/-- Components of `infinitesimalCocone R` are the morphisms `stageι R n`. -/
theorem infinitesimalCocone_ι {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    (infinitesimalCocone R).ι.app n = stageι R n :=
  rfl

/-- The canonical map from the reduction to the `n`th infinitesimal stage is an
`n`th-order thickening. -/
theorem isNthOrderThickening_fromReduction {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    AlgebraicSpace.IsNthOrderThickening n (fromReduction R n) :=
  sorry

private theorem fromReduction_zero_isIso {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) :
    IsIso (fromReduction R 0) := by
  let i := fromReduction R 0
  let I := AlgebraicSpace.Hom.idealSheafSubobject i
  let J := AlgebraicSpace.Modules.toCommSubobject I
  have h := isNthOrderThickening_fromReduction R 0
  have hz (U) : SheafOfModules.RingedSite.IdealSheaf.sections J U = ⊥ := by
    simpa only [Nat.zero_add, pow_one] using h.pow_succ_eq_zero U
  have hzero : IsZero (AlgebraicSpace.Hom.idealSheaf i) := by
    have hcomm : IsZero
        (J :
          _root_.RingedSite.ModuleCat (AlgebraicSpace.commRingedSite (infinitesimalStage R 0))) := by
      apply IsZero.of_mono_eq_zero J.arrow
      ext U s
      have hs := SheafOfModules.RingedSite.IdealSheaf.inclusionApp_mem_sections J U s
      rw [hz U] at hs
      exact hs
    have hrec := hcomm.of_iso
      (Subobject.underlyingIso (AlgebraicSpace.Modules.toCommArrow I)).symm
    exact hrec
  letI : AlgebraicSpace.IsFirstOrderThickening i :=
    { toIsClosedImmersion := h.toIsFiniteOrderThickening.isClosedImmersion
      square_zero := hzero.eq_of_tgt _ _ }
  exact (AlgebraicSpace.Hom.isZero_idealSheaf_iff_isIso i).mp hzero

/-- The transition from stage `0` to stage `m` is a closed immersion. -/
theorem isClosedImmersion_stageHomZero {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (m : ℕ) :
    AlgebraicSpace.IsClosedImmersion (stageHomZero R m) := by
  letI := fromReduction_zero_isIso R
  haveI : IsIso (AlgebraicSpace.forgetToPresheaf.map (fromReduction R 0)) := inferInstance
  refine ⟨?_⟩
  apply ((MorphismProperty.over
    (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u})).presheaf.cancel_left_of_respectsIso
      (AlgebraicSpace.forgetToPresheaf.map (fromReduction R 0))
      (AlgebraicSpace.forgetToPresheaf.map (stageHomZero R m))).mp
  exact (isNthOrderThickening_fromReduction R m).toIsFiniteOrderThickening.isClosedImmersion.presheaf

/-- The canonical infinitesimal neighbourhood of stage zero inside stage `m`. -/
def neighbourhoodSpace {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) (m n : ℕ) : AlgebraicSpace S := by
  -- Local instance justification (defeq pin): Pin the proof-class dictionary for this fixed stage immersion so the canonical neighbourhood object and its maps have definitionally matching types; proof irrelevance ensures coherence.
  letI := isClosedImmersion_stageHomZero R m
  exact AlgebraicSpace.Hom.InfinitesimalNeighbourhood.space (stageHomZero R m) n

/-- The canonical map from stage zero to its neighbourhood inside stage `m`. -/
def neighbourhoodFromSource {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) (m n : ℕ) :
    infinitesimalStage R 0 ⟶ neighbourhoodSpace R m n := by
  -- Local instance justification (defeq pin): Pin the proof-class dictionary for this fixed stage immersion so the canonical neighbourhood object and its maps have definitionally matching types; proof irrelevance ensures coherence.
  letI := isClosedImmersion_stageHomZero R m
  exact AlgebraicSpace.Hom.InfinitesimalNeighbourhood.fromSource (stageHomZero R m) n

/-- The canonical map from a neighbourhood of stage zero to stage `m`. -/
def neighbourhoodToAmbient {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) (m n : ℕ) :
    neighbourhoodSpace R m n ⟶ infinitesimalStage R m := by
  -- Local instance justification (defeq pin): Pin the proof-class dictionary for this fixed stage immersion so the canonical neighbourhood object and its maps have definitionally matching types; proof irrelevance ensures coherence.
  letI := isClosedImmersion_stageHomZero R m
  exact AlgebraicSpace.Hom.InfinitesimalNeighbourhood.toAmbient (stageHomZero R m) n

theorem infinitesimalStageIsoNeighbourhood_hom_mem
    {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m)
    [hI : AlgebraicSpace.IsClosedImmersion (stageHomZero R m)]
    (T : (Over S)ᵒᵖ) (x : (infinitesimalStage R n).functorOfPoints.obj T) :
    AlgebraicSpace.vanishes
      (AlgebraicSpace.homOfPoint
        ((AlgebraicSpace.OpenSubspace.Construction.lift
        (stageHom R hnm) (by
          simp only [_root_.coborder,
            (AlgebraicSpace.IsClosedImmersion.isClosed_range_points
              (stageHomZero R m)).closure_eq, Set.sdiff_self, Set.compl_empty]
          exact Set.subset_univ _)).app T x))
      (AlgebraicSpace.Hom.InfinitesimalNeighbourhood.ideal (stageHomZero R m) n) := by
  sorry

theorem infinitesimalStageIsoNeighbourhood_inv_mem
    {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m)
    [hI : AlgebraicSpace.IsClosedImmersion (stageHomZero R m)]
    (T : (Over S)ᵒᵖ) (y : (neighbourhoodSpace R m n).functorOfPoints.obj T) :
    factorsThroughStage R n
      (yonedaEquiv.symm ((stageι R m).app T ((neighbourhoodToAmbient R m n).app T y))) := by
  sorry

/-- The comparison to the canonical neighbourhood retains each transition
section through the concrete coborder open-subspace lift. -/
def infinitesimalStageIsoNeighbourhood_hom {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    infinitesimalStage R n ⟶ neighbourhoodSpace R m n where
  app T := by
    letI := isClosedImmersion_stageHomZero R m
    exact TypeCat.ofHom fun x ↦
      ⟨(AlgebraicSpace.OpenSubspace.Construction.lift
        (stageHom R hnm) (by
          simp only [_root_.coborder,
            (AlgebraicSpace.IsClosedImmersion.isClosed_range_points
              (stageHomZero R m)).closure_eq, Set.sdiff_self, Set.compl_empty]
          exact Set.subset_univ _)).app T x,
        infinitesimalStageIsoNeighbourhood_hom_mem R hnm T x⟩
  naturality T T' f := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- The inverse neighbourhood comparison sends a section to its ambient
section of the formal algebraic space. -/
def infinitesimalStageIsoNeighbourhood_inv {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    neighbourhoodSpace R m n ⟶ infinitesimalStage R n where
  app T := by
    letI := isClosedImmersion_stageHomZero R m
    exact TypeCat.ofHom fun y ↦
      ⟨(stageι R m).app T ((neighbourhoodToAmbient R m n).app T y),
        infinitesimalStageIsoNeighbourhood_inv_mem R hnm T y⟩
  naturality T T' f := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- Every earlier stage is canonically isomorphic to the corresponding
infinitesimal neighbourhood of stage zero in a later stage. -/
def infinitesimalStageIsoNeighbourhood {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    infinitesimalStage R n ≅ neighbourhoodSpace R m n where
  hom := infinitesimalStageIsoNeighbourhood_hom R hnm
  inv := infinitesimalStageIsoNeighbourhood_inv R hnm
  hom_inv_id := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- The neighbourhood comparison commutes with the maps from the reduction. -/
theorem infinitesimalStageIsoNeighbourhood_fromSource
    {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    fromReduction R 0 ≫ neighbourhoodFromSource R m n =
      fromReduction R n ≫ (infinitesimalStageIsoNeighbourhood R hnm).hom := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- The neighbourhood comparison followed by its ambient map is the stage
transition. -/
theorem infinitesimalStageIsoNeighbourhood_toAmbient
    {X : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace X]
    [IsLocallyNoetherian X] (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    (infinitesimalStageIsoNeighbourhood R hnm).hom ≫
        neighbourhoodToAmbient R m n = stageHom R hnm := by
  rfl

/-- The comparison from a presheaf colimit of the canonical stages is an
fppf-local isomorphism. -/
theorem eq_colimit_infinitesimalStages {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X)
    {c : Cocone (infinitesimalStages R ⋙ AlgebraicSpace.forgetToPresheaf)}
    (hc : IsColimit c) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
        (hc.desc (infinitesimalCocone R)) ∧
      Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
        (hc.desc (infinitesimalCocone R)) :=
  sorry

/-- Every canonical infinitesimal stage is locally Noetherian. -/
theorem isLocallyNoetherian_infinitesimalStage {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) (n : ℕ) :
    AlgebraicSpace.IsLocallyNoetherian (infinitesimalStage R n) :=
  sorry

/-- Every transition of canonical infinitesimal stages is a finite-order thickening. -/
theorem isFiniteOrderThickening_stageHom {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    AlgebraicSpace.IsFiniteOrderThickening (stageHom R hnm) := by
  letI := isClosedImmersion_stageHomZero R m
  let e := infinitesimalStageIsoNeighbourhood R hnm
  letI : AlgebraicSpace.IsImmersion (neighbourhoodToAmbient R m n) :=
    AlgebraicSpace.Hom.InfinitesimalNeighbourhood.toAmbient_isImmersion (stageHomZero R m) n
  haveI : IsIso (AlgebraicSpace.forgetToPresheaf.map e.hom) := inferInstance
  -- Transfer the neighbourhood immersion along the canonical comparison.
  haveI : AlgebraicSpace.IsImmersion (stageHom R hnm) := by
    refine ⟨?_⟩
    apply ((MorphismProperty.over
      (@AlgebraicGeometry.IsImmersion : MorphismProperty Scheme.{u})).presheaf.cancel_left_of_respectsIso
        (AlgebraicSpace.forgetToPresheaf.map e.hom)
        (AlgebraicSpace.forgetToPresheaf.map (neighbourhoodToAmbient R m n))).mpr
    exact AlgebraicSpace.IsImmersion.presheaf (f := neighbourhoodToAmbient R m n)
  let h := isNthOrderThickening_fromReduction R m
  letI := h.toIsFiniteOrderThickening
  have hs : Function.Surjective (AlgebraicSpace.Points.map (stageHom R hnm)) := by
    intro x
    obtain ⟨y, hy⟩ := AlgebraicSpace.Surjective.spec (fromReduction R m) x
    refine ⟨AlgebraicSpace.Points.map (fromReduction R n) y, ?_⟩
    rw [← AlgebraicSpace.Points.map_comp]
    exact hy
  letI : AlgebraicSpace.IsClosedImmersion (stageHom R hnm) :=
    AlgebraicSpace.IsImmersion.of_isClosed_range_points _ (by
      rw [Set.range_eq_univ.mpr hs]
      exact isClosed_univ)
  let Z : AlgebraicSpace.ClosedSubspace (infinitesimalStage R m) :=
    { X := R.space, ι := fromReduction R m, isClosedImmersion := inferInstance }
  let W : AlgebraicSpace.ClosedSubspace (infinitesimalStage R m) :=
    { X := infinitesimalStage R n, ι := stageHom R hnm, isClosedImmersion := inferInstance }
  -- The reduction factors through the stage, so its kernel contains the stage kernel.
  have hle := (AlgebraicSpace.ClosedSubspace.idealSheaf_le_iff Z W).mpr
    ⟨fromReduction R n, rfl⟩
  have hcomm : AlgebraicSpace.Modules.toCommSubobject W.idealSheaf ≤
      AlgebraicSpace.Modules.toCommSubobject Z.idealSheaf := by
    apply Subobject.mk_le_mk_of_comm
      (AlgebraicSpace.Modules.toCommMap (Subobject.ofLE _ _ hle))
    change Subobject.ofLE _ _ hle ≫ Z.idealSheaf.arrow = W.idealSheaf.arrow
    exact Subobject.ofLE_arrow hle
  refine ⟨inferInstance, m, ?_⟩
  intro U
  apply le_bot_iff.mp
  exact (pow_le_pow_left' (SheafOfModules.RingedSite.IdealSheaf.sections_mono hcomm U) (m + 1)).trans
    (le_of_eq (h.pow_succ_eq_zero U))

/-- The canonical map from the reduction to stage zero is an isomorphism. -/
theorem infinitesimalStage_zero {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] (R : ReductionData X) :
    IsIso (fromReduction R 0) :=
  fromReduction_zero_isIso R

/-- The canonical neighbourhood comparison commutes with both the reduction
and the ambient transition. -/
theorem infinitesimalStageIsoNeighbourhood_spec {X : (Over S)ᵒᵖ ⥤ Type u}
    [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X]
    (R : ReductionData X) {n m : ℕ} (hnm : n ≤ m) :
    fromReduction R 0 ≫ neighbourhoodFromSource R m n =
        fromReduction R n ≫ (infinitesimalStageIsoNeighbourhood R hnm).hom ∧
      (infinitesimalStageIsoNeighbourhood R hnm).hom ≫
        neighbourhoodToAmbient R m n = stageHom R hnm :=
  ⟨infinitesimalStageIsoNeighbourhood_fromSource R hnm,
    infinitesimalStageIsoNeighbourhood_toAmbient R hnm⟩

end AlgebraicGeometry.FormalAlgebraicSpace.ReductionData

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- A locally Noetherian formal algebraic space is the fppf-sheaf colimit of
the canonical finite-order thickenings of its reduction. Every stage is locally
Noetherian, stage zero is the reduction, and earlier stages are the canonical
infinitesimal neighbourhoods of stage zero inside later stages. -/
theorem exists_infinitesimalStages {S : Scheme.{u}}
    (X : (Over S)ᵒᵖ ⥤ Type u) [IsFormalAlgebraicSpace X] [IsLocallyNoetherian X] :
    ∃ (R : ReductionData X)
      (c : Cocone (R.infinitesimalStages ⋙ AlgebraicSpace.forgetToPresheaf))
      (hc : IsColimit c),
      (Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
        (hc.desc R.infinitesimalCocone) ∧
       Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
        (hc.desc R.infinitesimalCocone)) ∧
      (∀ n, AlgebraicSpace.IsLocallyNoetherian (R.infinitesimalStage n)) ∧
      (∀ (n m : ℕ) (hnm : n ≤ m),
        AlgebraicSpace.IsFiniteOrderThickening (R.stageHom hnm)) ∧
      IsIso (R.fromReduction 0) ∧
      (∀ (n m : ℕ) (hnm : n ≤ m),
        R.fromReduction 0 ≫ R.neighbourhoodFromSource m n =
            R.fromReduction n ≫ (R.infinitesimalStageIsoNeighbourhood hnm).hom ∧
          (R.infinitesimalStageIsoNeighbourhood hnm).hom ≫
            R.neighbourhoodToAmbient m n = R.stageHom hnm) := by
  let R := ReductionData.canonical X
  let F := R.infinitesimalStages ⋙ AlgebraicSpace.forgetToPresheaf
  refine ⟨R, colimit.cocone F, colimit.isColimit F, ?_, ?_, ?_, ?_, ?_⟩
  · exact R.eq_colimit_infinitesimalStages (colimit.isColimit F)
  · exact R.isLocallyNoetherian_infinitesimalStage
  · intro n m hnm
    exact R.isFiniteOrderThickening_stageHom hnm
  · exact R.infinitesimalStage_zero
  · intro n m hnm
    exact R.infinitesimalStageIsoNeighbourhood_spec hnm

end AlgebraicGeometry.FormalAlgebraicSpace
