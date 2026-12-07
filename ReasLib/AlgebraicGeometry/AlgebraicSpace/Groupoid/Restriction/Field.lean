module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Restriction.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyOpen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat

/-!
# Field-homomorphism restriction of groupoids in algebraic spaces

This module records the restriction of a groupoid in algebraic spaces along an
explicit field homomorphism `ι : k →+* k'` of its object space, together with
the induced identification of the restricted object space with `Spec(k')`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

/-- The morphism `Spec(k') ⟶ U` of algebraic spaces induced by a field homomorphism
`ι : k →+* k'` and an identification `U ≅ Spec(k)` over `S`. -/
abbrev fieldRestrictionOfHomMap {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    ofOver (Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ σ)) ⟶ G.U.left :=
  ofOverHomMk (Spec.map (CommRingCat.ofHom ι)) rfl ≫ eU.inv

/-- The object space over `B` obtained by extending the field of objects along `ι`. -/
abbrev fieldRestrictionOfHomOver {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    Over B :=
  Over.mk (fieldRestrictionOfHomMap G eU ι ≫ G.U.hom)

/-- The canonical morphism over `B` from the field-homomorphism object space to the
original object space. -/
abbrev fieldRestrictionOfHom {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    fieldRestrictionOfHomOver G eU ι ⟶ G.U :=
  Over.homMk (fieldRestrictionOfHomMap G eU ι) rfl

/-- The underlying algebraic-space map of `fieldRestrictionOfHom` is
`fieldRestrictionOfHomMap`. -/
theorem fieldRestrictionOfHom_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    (fieldRestrictionOfHom G eU ι).left = fieldRestrictionOfHomMap G eU ι :=
  rfl

/-- The restricted object space is `Spec(k')` as an algebraic space over `S`. -/
theorem fieldRestrictionOfHomOver_left {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {k k' : Type u} [Field k] [Field k']
    {σ : Spec (.of k) ⟶ S} (eU : G.U.left ≅ ofOver (Over.mk σ)) (ι : k →+* k') :
    (fieldRestrictionOfHomOver G eU ι).left =
      ofOver (Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ σ)) :=
  rfl

-- These computation rules follow directly from the quotient construction of points.
private theorem fieldRestriction_points_map_id {S : Scheme.{u}} {X : AlgebraicSpace S}
    (x : Points X) : Points.map (𝟙 X) x = x := by
  refine Quotient.inductionOn x ?_
  intro p
  rfl

private theorem fieldRestriction_points_map_comp {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Points X) :
    Points.map (f ≫ g) x = Points.map g (Points.map f x) := by
  refine Quotient.inductionOn x ?_
  intro p
  rfl

/- The underlying spectrum of a field has only one point, also when its
   structure morphism to the base is not the identity. -/
private theorem fieldRestriction_ofOver_points_subsingleton {S : Scheme.{u}}
    {k : Type u} [Field k] {τ : Spec (.of k) ⟶ S} :
    ∀ x y : Points (ofOver (Over.mk τ)), x = y := by
  intro x y
  apply (ofOver.pointsEquiv (Over.mk τ)).symm.injective
  have huniq : ∀ a b : PrimeSpectrum k, a = b := fun a b =>
    ((inferInstance : Unique (PrimeSpectrum k)).uniq a).trans
      ((inferInstance : Unique (PrimeSpectrum k)).uniq b).symm
  exact huniq _ _

section FieldRestriction

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k k' : Type u} [Field k] [Field k'] {σ : Spec (.of k) ⟶ S}
variable (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) (ι : k →+* k')

/-- The field-extension morphism `U' ⟶ U` is affine. -/
theorem fieldRestriction_affine :
    AlgebraicSpace.Affine (fieldRestrictionOfHom G eU ι).left :=
  sorry

/-- The canonical map from the restricted arrows to the source pullback square is
surjective. -/
theorem pullbackToSourceSquare_surjective :
    AlgebraicSpace.Surjective (pullbackToSourceSquare G (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The canonical map from the restricted arrows to the source pullback square is
flat. -/
theorem pullbackToSourceSquare_flat :
    AlgebraicSpace.Flat (pullbackToSourceSquare G (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The canonical map from the restricted arrows to the source pullback square is
universally open. -/
theorem pullbackToSourceSquare_universallyOpen :
    AlgebraicSpace.UniversallyOpen (pullbackToSourceSquare G (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The canonical map from the restricted arrows to the target pullback square is
surjective. -/
theorem pullbackToTargetSquare_surjective :
    AlgebraicSpace.Surjective (pullbackToTargetSquare G (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The canonical map from the restricted arrows to the target pullback square is
flat. -/
theorem pullbackToTargetSquare_flat :
    AlgebraicSpace.Flat (pullbackToTargetSquare G (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The canonical map from the restricted arrows to the target pullback square is
universally open. -/
theorem pullbackToTargetSquare_universallyOpen :
    AlgebraicSpace.UniversallyOpen (pullbackToTargetSquare G (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The source map of the restricted groupoid is surjective. -/
theorem restrictionSource_surjective :
    AlgebraicSpace.Surjective (G.pullback (fieldRestrictionOfHom G eU ι)).s.left := by
  constructor
  intro x
  refine ⟨Points.map ((G.pullback (fieldRestrictionOfHom G eU ι)).e.left) x, ?_⟩
  rw [← fieldRestriction_points_map_comp]
  have h : (G.pullback (fieldRestrictionOfHom G eU ι)).e.left ≫ (G.pullback (fieldRestrictionOfHom G eU ι)).s.left = 𝟙 _ :=
    congrArg (fun f ↦ f.left) (G.pullback (fieldRestrictionOfHom G eU ι)).identity_source
  rw [h, fieldRestriction_points_map_id]

/-- The source map of the restricted groupoid is flat. -/
theorem restrictionSource_flat :
    AlgebraicSpace.Flat (G.pullback (fieldRestrictionOfHom G eU ι)).s.left :=
  sorry

/-- The source map of the restricted groupoid is universally open. -/
theorem restrictionSource_universallyOpen :
    AlgebraicSpace.UniversallyOpen (G.pullback (fieldRestrictionOfHom G eU ι)).s.left :=
  sorry

/-- The target map of the restricted groupoid is surjective. -/
theorem restrictionTarget_surjective :
    AlgebraicSpace.Surjective (G.pullback (fieldRestrictionOfHom G eU ι)).t.left := by
  constructor
  intro x
  refine ⟨Points.map ((G.pullback (fieldRestrictionOfHom G eU ι)).e.left) x, ?_⟩
  rw [← fieldRestriction_points_map_comp]
  have h : (G.pullback (fieldRestrictionOfHom G eU ι)).e.left ≫ (G.pullback (fieldRestrictionOfHom G eU ι)).t.left = 𝟙 _ :=
    congrArg (fun f ↦ f.left) (G.pullback (fieldRestrictionOfHom G eU ι)).identity_target
  rw [h, fieldRestriction_points_map_id]

/-- The target map of the restricted groupoid is flat. -/
theorem restrictionTarget_flat :
    AlgebraicSpace.Flat (G.pullback (fieldRestrictionOfHom G eU ι)).t.left :=
  sorry

/-- The target map of the restricted groupoid is universally open. -/
theorem restrictionTarget_universallyOpen :
    AlgebraicSpace.UniversallyOpen (G.pullback (fieldRestrictionOfHom G eU ι)).t.left :=
  sorry

/-- The projection `R ×_{s, U} U' ⟶ R` is surjective. -/
theorem sourcePullbackFst_surjective :
    AlgebraicSpace.Surjective (pullback.fst G.s (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The projection `R ×_{s, U} U' ⟶ R` is flat. -/
theorem sourcePullbackFst_flat :
    AlgebraicSpace.Flat (pullback.fst G.s (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The projection `R ×_{s, U} U' ⟶ R` is universally open. -/
theorem sourcePullbackFst_universallyOpen :
    AlgebraicSpace.UniversallyOpen (pullback.fst G.s (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The projection `R ×_{s, U} U' ⟶ U'` is surjective. -/
theorem sourcePullbackSnd_surjective :
    AlgebraicSpace.Surjective (pullback.snd G.s (fieldRestrictionOfHom G eU ι)).left := by
  let j := pullback.lift (f := G.s) (g := fieldRestrictionOfHom G eU ι)
    (fieldRestrictionOfHom G eU ι ≫ G.e) (𝟙 _) (by simp [Category.assoc, G.identity_source])
  have h : j ≫ pullback.snd G.s (fieldRestrictionOfHom G eU ι) = 𝟙 _ := by
    exact Limits.pullback.lift_snd _ _ _
  constructor
  intro x
  refine ⟨Points.map j.left x, ?_⟩
  rw [← fieldRestriction_points_map_comp]
  have hleft : j.left ≫ (pullback.snd G.s (fieldRestrictionOfHom G eU ι)).left = 𝟙 _ :=
    congrArg (fun f ↦ f.left) h
  rw [hleft, fieldRestriction_points_map_id]

/-- The projection `R ×_{s, U} U' ⟶ U'` is flat. -/
theorem sourcePullbackSnd_flat :
    AlgebraicSpace.Flat (pullback.snd G.s (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The projection `R ×_{s, U} U' ⟶ U'` is universally open. -/
theorem sourcePullbackSnd_universallyOpen :
    AlgebraicSpace.UniversallyOpen (pullback.snd G.s (fieldRestrictionOfHom G eU ι)).left :=
  sorry

/-- The projection `U' ×_{U, t} R ⟶ U'` is surjective. -/
theorem targetPullbackFst_surjective :
    AlgebraicSpace.Surjective (pullback.fst (fieldRestrictionOfHom G eU ι) G.t).left := by
  let j := pullback.lift (f := fieldRestrictionOfHom G eU ι) (g := G.t)
    (𝟙 _) (fieldRestrictionOfHom G eU ι ≫ G.e) (by simp [Category.assoc, G.identity_target])
  have h : j ≫ pullback.fst (fieldRestrictionOfHom G eU ι) G.t = 𝟙 _ := by
    exact Limits.pullback.lift_fst _ _ _
  constructor
  intro x
  refine ⟨Points.map j.left x, ?_⟩
  rw [← fieldRestriction_points_map_comp]
  have hleft : j.left ≫ (pullback.fst (fieldRestrictionOfHom G eU ι) G.t).left = 𝟙 _ :=
    congrArg (fun f ↦ f.left) h
  rw [hleft, fieldRestriction_points_map_id]

/-- The projection `U' ×_{U, t} R ⟶ U'` is flat. -/
theorem targetPullbackFst_flat :
    AlgebraicSpace.Flat (pullback.fst (fieldRestrictionOfHom G eU ι) G.t).left :=
  sorry

/-- The projection `U' ×_{U, t} R ⟶ U'` is universally open. -/
theorem targetPullbackFst_universallyOpen :
    AlgebraicSpace.UniversallyOpen (pullback.fst (fieldRestrictionOfHom G eU ι) G.t).left :=
  sorry

/-- The projection `U' ×_{U, t} R ⟶ R` is surjective. -/
theorem targetPullbackSnd_surjective :
    AlgebraicSpace.Surjective (pullback.snd (fieldRestrictionOfHom G eU ι) G.t).left :=
  sorry

/-- The projection `U' ×_{U, t} R ⟶ R` is flat. -/
theorem targetPullbackSnd_flat :
    AlgebraicSpace.Flat (pullback.snd (fieldRestrictionOfHom G eU ι) G.t).left :=
  sorry

/-- The projection `U' ×_{U, t} R ⟶ R` is universally open. -/
theorem targetPullbackSnd_universallyOpen :
    AlgebraicSpace.UniversallyOpen (pullback.snd (fieldRestrictionOfHom G eU ι) G.t).left :=
  sorry

/-- The field-extension morphism `U' ⟶ U` is surjective. -/
theorem fieldRestriction_surjective :
    AlgebraicSpace.Surjective (fieldRestrictionOfHom G eU ι).left :=
  by
    constructor
    intro x
    have hsub : ∀ a b : Points G.U.left, a = b := by
      intro a b
      calc
        a = Points.map eU.inv (Points.map eU.hom a) := by
          rw [← fieldRestriction_points_map_comp, eU.hom_inv_id, fieldRestriction_points_map_id]
        _ = Points.map eU.inv (Points.map eU.hom b) := by
          apply congrArg (Points.map eU.inv)
          exact fieldRestriction_ofOver_points_subsingleton _ _
        _ = b := by
          rw [← fieldRestriction_points_map_comp, eU.hom_inv_id, fieldRestriction_points_map_id]
    let τ' := Spec.map (CommRingCat.ofHom ι) ≫ σ
    let y : Points (fieldRestrictionOfHomOver G eU ι).left :=
      Points.mk (FieldValuedPoint.of k' τ' (𝟙 _))
    exact ⟨y, hsub _ x⟩

/-- The field-extension morphism `U' ⟶ U` is flat. -/
theorem fieldRestriction_flat :
    AlgebraicSpace.Flat (fieldRestrictionOfHom G eU ι).left :=
  sorry

/-- The field-extension morphism `U' ⟶ U` is universally open. -/
theorem fieldRestriction_universallyOpen :
    AlgebraicSpace.UniversallyOpen (fieldRestrictionOfHom G eU ι).left :=
  sorry

end FieldRestriction

section FieldBase

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k : Type u} [Field k] {σ : Spec (.of k) ⟶ S}

/-- The source map of a groupoid in algebraic spaces on a field is surjective. -/
theorem source_surjective_of_field
    (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) :
    AlgebraicSpace.Surjective G.s.left := by
  constructor
  intro x
  refine ⟨Points.map (G.e.left) x, ?_⟩
  rw [← fieldRestriction_points_map_comp]
  have h : G.e.left ≫ G.s.left = 𝟙 _ :=
    congrArg (fun f ↦ f.left) G.identity_source
  rw [h, fieldRestriction_points_map_id]

/-- The source map of a groupoid in algebraic spaces on a field is flat. -/
theorem source_flat_of_field
    (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) :
    AlgebraicSpace.Flat G.s.left :=
  sorry

/-- The source map of a groupoid in algebraic spaces on a field is universally open. -/
theorem source_universallyOpen_of_field
    (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) :
    AlgebraicSpace.UniversallyOpen G.s.left :=
  sorry

/-- The target map of a groupoid in algebraic spaces on a field is surjective. -/
theorem target_surjective_of_field
    (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) :
    AlgebraicSpace.Surjective G.t.left := by
  constructor
  intro x
  refine ⟨Points.map (G.e.left) x, ?_⟩
  rw [← fieldRestriction_points_map_comp]
  have h : G.e.left ≫ G.t.left = 𝟙 _ :=
    congrArg (fun f ↦ f.left) G.identity_target
  rw [h, fieldRestriction_points_map_id]

/-- The target map of a groupoid in algebraic spaces on a field is flat. -/
theorem target_flat_of_field
    (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) :
    AlgebraicSpace.Flat G.t.left :=
  sorry

/-- The target map of a groupoid in algebraic spaces on a field is universally open. -/
theorem target_universallyOpen_of_field
    (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) :
    AlgebraicSpace.UniversallyOpen G.t.left :=
  sorry

end FieldBase

section FieldRestrictionArrow

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)
variable {k k' : Type u} [Field k] [Field k'] {σ : Spec (.of k) ⟶ S}
variable (eU : G.U.left ≅ AlgebraicSpace.ofOver (Over.mk σ)) (ι : k →+* k')

/-- The arrow component of the restriction morphism is surjective. -/
theorem pullbackHom_arrow_surjective :
    AlgebraicSpace.Surjective (G.pullbackHom (fieldRestrictionOfHom G eU ι)).arrow.left := by
  have h : (G.pullbackHom (fieldRestrictionOfHom G eU ι)).arrow.left =
      (pullbackToSourceSquare G (fieldRestrictionOfHom G eU ι)).left ≫
        (pullback.fst G.s (fieldRestrictionOfHom G eU ι)).left := by
    change (pullbackArrow G (fieldRestrictionOfHom G eU ι)).left = _
    have hh : pullbackToSourceSquare G (fieldRestrictionOfHom G eU ι) ≫
        pullback.fst G.s (fieldRestrictionOfHom G eU ι) =
        pullbackArrow G (fieldRestrictionOfHom G eU ι) := by
      exact Limits.pullback.lift_fst _ _ _
    exact (congrArg (fun f ↦ f.left) hh).symm
  rw [h]
  constructor
  intro x
  obtain ⟨y, hy⟩ := (sourcePullbackFst_surjective G eU ι).map_surjective x
  obtain ⟨z, hz⟩ := (pullbackToSourceSquare_surjective G eU ι).map_surjective y
  refine ⟨z, ?_⟩
  exact (fieldRestriction_points_map_comp
    (X := (G.toPreRelation.pullback (fieldRestrictionOfHom G eU ι)).left.left)
    (Y := (Limits.pullback G.s (fieldRestrictionOfHom G eU ι)).left)
    (Z := G.R.left) _ _ z).trans (by rw [hz, hy])

/-- The arrow component of the restriction morphism is flat. -/
theorem pullbackHom_arrow_flat :
    AlgebraicSpace.Flat (G.pullbackHom (fieldRestrictionOfHom G eU ι)).arrow.left :=
  sorry

/-- The arrow component of the restriction morphism is universally open. -/
theorem pullbackHom_arrow_universallyOpen :
    AlgebraicSpace.UniversallyOpen (G.pullbackHom (fieldRestrictionOfHom G eU ι)).arrow.left :=
  sorry

/-- The dotted arrow `R' ⟶ R` is affine. -/
theorem pullbackHom_arrow_affine :
    AlgebraicSpace.Affine (G.pullbackHom (fieldRestrictionOfHom G eU ι)).arrow.left :=
  sorry

end FieldRestrictionArrow

end AlgebraicGeometry.GroupoidAlgebraicSpace
