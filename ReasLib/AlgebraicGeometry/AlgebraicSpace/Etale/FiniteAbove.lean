module

public import Mathlib.Data.Set.Finite.Lattice
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.FiniteFibers
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiberDegree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.RelationFiniteFibre
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.PairFiber.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.QuasiCompact

/-!
# Fibres of a self-pullback over a point of an algebraic space

The fibre of `|U ×_X U| → |X|` over a point is the preimage of that point under
the composite of a self-pullback projection with the chart morphism. This module
records that fibre, its finiteness, and the equivalent existence of a
monomorphism from the spectrum of a field in the point class whose represented
fibre is a finite nonempty scheme over the field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The fibre of `|U ×_X U| → |X|` over `x`, for the chosen self-pullback of `φ`. -/
def selfPullbackFibreOver {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}
    (φ : ofOver U ⟶ X) (x : Points X) : Set (Points (pullback φ φ)) :=
  Points.map (pullback.fst φ φ ≫ φ) ⁻¹' {x}

/-- `selfPullbackFibreOver φ x` is the preimage of `x` under
`Points.map (pullback.fst φ φ ≫ φ)`. -/
theorem selfPullbackFibreOver_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) :
    selfPullbackFibreOver φ x = Points.map (pullback.fst φ φ ≫ φ) ⁻¹' {x} :=
  rfl

/-- Membership in `selfPullbackFibreOver φ x` is the point-mapping equation along
`pullback.fst φ φ ≫ φ`. -/
theorem mem_selfPullbackFibreOver_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) (w : Points (pullback φ φ)) :
    w ∈ selfPullbackFibreOver φ x ↔ Points.map (pullback.fst φ φ ≫ φ) w = x :=
  Iff.rfl

/-- The chosen self-pullback fibre of `|U ×_X U| → |X|` over `x` agrees with the
preimage along `pullback.snd φ φ ≫ φ`. -/
theorem selfPullbackFibreOver_eq_snd {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) :
    selfPullbackFibreOver φ x = Points.map (pullback.snd φ φ ≫ φ) ⁻¹' {x} := by
  unfold selfPullbackFibreOver
  rw [pullback.condition]

/-- The fibre of `|U ×_X U| → |X|` over `x` is finite. -/
def selfPullbackFibreFiniteOver {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) : Prop :=
  (selfPullbackFibreOver φ x).Finite

/-- `selfPullbackFibreFiniteOver φ x` is finiteness of `selfPullbackFibreOver φ x`. -/
theorem selfPullbackFibreFiniteOver_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) :
    selfPullbackFibreFiniteOver φ x ↔ (selfPullbackFibreOver φ x).Finite :=
  Iff.rfl

/-- A finite chart fibre and finite relation fibres over pairs in that chart
fibre give a finite self-pullback fibre. No affineness or étaleness is needed
for this finite-union step. -/
theorem selfPullbackFibreFiniteOver_of_finiteFibreOver_of_selfRelationFibreFinite
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}
    (φ : ofOver U ⟶ X) (x : Points X) (hchart : finiteFibreOver φ x)
    (hpair : ∀ u u' : U.left, Points.mapOfOver φ u = x →
      Points.mapOfOver φ u' = x → selfRelationFibreFinite φ u u') :
    selfPullbackFibreFiniteOver φ x := by
  have hunion : (⋃ u ∈ Points.mapOfOver φ ⁻¹' {x},
      ⋃ u' ∈ Points.mapOfOver φ ⁻¹' {x}, selfRelationFibre φ u u').Finite :=
    hchart.biUnion fun u hu ↦ hchart.biUnion fun u' hu' ↦ hpair u u' hu hu'
  apply hunion.subset
  intro w hw
  change Points.map (pullback.fst φ φ ≫ φ) w = x at hw
  let u := (ofOver.pointsEquiv U).symm (Points.map (pullback.fst φ φ) w)
  let u' := (ofOver.pointsEquiv U).symm (Points.map (pullback.snd φ φ) w)
  have hu : Points.mapOfOver φ u = x := by
    simpa [u, Points.mapOfOver, Points.map_comp] using hw
  have hu' : Points.mapOfOver φ u' = x := by
    have hw' : Points.map (pullback.snd φ φ ≫ φ) w = x := by
      rw [← pullback.condition]
      exact hw
    simpa [u', Points.mapOfOver, Points.map_comp] using hw'
  exact Set.mem_iUnion.2 ⟨u, Set.mem_iUnion.2 ⟨hu, Set.mem_iUnion.2
    ⟨u', Set.mem_iUnion.2 ⟨hu', by simp [selfRelationFibre, relationFibre, u, u']⟩⟩⟩⟩

/-- A quasi-compact monomorphic field-valued representative makes the fibre of an
étale affine chart finite. This is the chart-fibre part of the direct decency
argument. The represented pullback is quasi-compact and étale over the
field, so its discrete space of points is finite; its image covers the chart
fibre. -/
theorem finiteFibreOver_of_quasiCompact_mono_fieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S} [IsAffine U.left]
    (φ : ofOver U ⟶ X) [Etale φ] (p : FieldValuedPoint X)
    [QuasiCompact p.hom] [Mono p.hom] (x : Points X)
    (hx : Points.mk p = x) : finiteFibreOver φ x := by
  have hφ : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf φ := by
    simpa using Etale.of_etale (f := φ) (𝟙 _) (ofOver_id_presheaf_etale U)
  let V := hφ.rep.pullback p.hom
  let a : ofOver V ⟶ ofOver U := hφ.rep.fst p.hom
  let b : V ⟶ p.overObj := hφ.rep.snd p.hom
  have sq : IsPullback a (ofOverMap b) φ p.hom := by
    let F : AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
      { obj := fun Z ↦ Z.functorOfPoints, map := fun k ↦ k }
    letI : F.Full := ⟨fun k ↦ ⟨k, rfl⟩⟩
    letI : F.Faithful := ⟨fun hk ↦ hk⟩
    exact (hφ.rep.isPullback p.hom).of_map F (hφ.rep.isPullback p.hom).w
  letI : IsQuasiCompact (ofOver V) :=
    QuasiCompact.pullback_isQuasiCompact (f := p.hom) sq
  letI : CompactSpace (Points (ofOver V)) :=
    (isQuasiCompact_iff_compactSpace (ofOver V)).mp inferInstance
  letI : CompactSpace V.left := (ofOver.pointsHomeomorph V).symm.compactSpace
  letI : AlgebraicGeometry.Etale b.left := hφ.property_snd p.hom
  letI : IsLocallyArtinian p.overObj.left :=
    inferInstanceAs (IsLocallyArtinian (Spec (@CommRingCat.of p.K p.field.toCommRing)))
  letI : IsLocallyArtinian V.left :=
    IsLocallyArtinian.of_locallyQuasiFinite b.left
  have hfinite : (Set.univ : Set (Points (ofOver V))).Finite := by
    letI : Finite V.left := finite_of_compact_of_discrete
    letI : Finite (Points (ofOver V)) := Finite.of_equiv V.left (ofOver.pointsEquiv V)
    exact Set.finite_univ
  let z : Points (ofOver p.overObj) :=
    Points.mk (FieldValuedPoint.of p.K p.structureHom (𝟙 _))
  have hz : Points.map p.hom z = x := by
    rw [← hx]
    change Points.mk (FieldValuedPoint.of p.K p.structureHom (𝟙 _ ≫ p.hom)) = _
    simp only [Category.id_comp]
    apply congrArg Points.mk
    cases p
    rfl
  apply (hfinite.image (fun v ↦ (ofOver.pointsEquiv U).symm (Points.map a v))).subset
  intro u hu
  obtain ⟨v, hv, _⟩ := Points.exists_of_map_eq sq (ofOver.pointsEquiv U u) z
    (hu.trans hz.symm)
  exact ⟨v, Set.mem_univ _, by simp [hv]⟩

/-- A monomorphic field-valued representative of a decent target makes every
self-relation fibre of an étale chart finite. -/
theorem selfRelationFibreFinite_of_mono_fieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}
    (φ : ofOver U ⟶ X) [Etale φ] [IsDecent X]
    (p : FieldValuedPoint X) [Mono p.hom] (x : Points X)
    (hx : Points.mk p = x) (u u' : U.left)
    (hu : Points.mapOfOver φ u = x) (hu' : Points.mapOfOver φ u' = x) :
    selfRelationFibreFinite φ u u' := by
  have hg : QuasiFiniteAt φ (ofOver.pointsEquiv U u') := by
    refine ⟨ofOver U, 𝟙 _, inferInstance, ?_, ?_⟩
    · exact ⟨ofOver.pointsEquiv U u', by simp⟩
    · simpa using (inferInstance : LocallyQuasiFinite φ)
  have h := AlgebraicGeometry.AlgebraicSpace.Points.fibre_finite_of_mono_quasiFiniteAt
    (IsPullback.of_hasPullback φ φ).flip
    (ofOver.pointsEquiv U u) (ofOver.pointsEquiv U u') x hu hu' p hx hg
  change (AlgebraicGeometry.AlgebraicSpace.Points.fibre
    (pullback.fst φ φ) (pullback.snd φ φ)
    (ofOver.pointsEquiv U u) (ofOver.pointsEquiv U u')).Finite
  exact h

/-- Finiteness of the chosen self-pullback fibre over `x` is equivalent to
finiteness of the fibre of any `IsPullback` presentation of `U ×_X U`. -/
theorem selfPullbackFibreFiniteOver_iff_isPullback {S : Scheme.{u}}
    {X : AlgebraicSpace S} {U : Over S} (φ : ofOver U ⟶ X) {R : AlgebraicSpace S}
    (fst snd : R ⟶ ofOver U) (h : IsPullback fst snd φ φ) (x : Points X) :
    selfPullbackFibreFiniteOver φ x ↔ (Points.map (fst ≫ φ) ⁻¹' {x}).Finite :=
  sorry

/-- There is a monomorphism `Spec(k) ⟶ X` in the class of `x` whose represented
fibre `Spec(k) ×_X U` is a finite nonempty scheme over `k`. -/
def existsMonoFieldValuedFiniteNonemptyFibre {S : Scheme.{u}}
    {X : AlgebraicSpace S} {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
    IsFinite (fieldValuedPointPullbackSnd φ p) ∧
      Nonempty (fieldValuedPointPullback φ p).left

/-- `existsMonoFieldValuedFiniteNonemptyFibre φ x` unpacks to a monomorphism from
the spectrum of a field in the class of `x` whose represented fibre is a finite
nonempty scheme over that field. -/
theorem existsMonoFieldValuedFiniteNonemptyFibre_iff {S : Scheme.{u}}
    {X : AlgebraicSpace S} {U : Over S} (φ : ofOver U ⟶ X) (x : Points X) :
    existsMonoFieldValuedFiniteNonemptyFibre φ x ↔
      ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
        IsFinite (fieldValuedPointPullbackSnd φ p) ∧
          Nonempty (fieldValuedPointPullback φ p).left :=
  Iff.rfl

namespace existsMonoFieldValuedFiniteNonemptyFibre

/-- A monomorphism `Spec(k) ⟶ X` in the class of `x` whose represented fibre is a
finite nonempty scheme over `k` witnesses
`existsMonoFieldValuedFiniteNonemptyFibre`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}
    (φ : ofOver U ⟶ X) {x : Points X} (p : FieldValuedPoint X) [Mono p.hom]
    (hx : Points.mk p = x) (hfin : IsFinite (fieldValuedPointPullbackSnd φ p))
    (hne : Nonempty (fieldValuedPointPullback φ p).left) :
    existsMonoFieldValuedFiniteNonemptyFibre φ x :=
  ⟨p, inferInstance, hx, hfin, hne⟩

/-- `existsMonoFieldValuedFiniteNonemptyFibre φ x` supplies a monomorphism from
the spectrum of a field in the class of `x` whose represented fibre is a finite
nonempty scheme over that field. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}
    (φ : ofOver U ⟶ X) {x : Points X}
    (h : existsMonoFieldValuedFiniteNonemptyFibre φ x) :
    ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
      IsFinite (fieldValuedPointPullbackSnd φ p) ∧
        Nonempty (fieldValuedPointPullback φ p).left :=
  h

end existsMonoFieldValuedFiniteNonemptyFibre

/-- `existsMonoFieldValuedFiniteNonemptyFibre φ x` implies existence of a
monomorphism from the spectrum of a field in the class of `x`. -/
theorem existsMonoFieldValuedFiniteNonemptyFibre.existsMonoFieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S} (φ : ofOver U ⟶ X)
    {x : Points X} (h : existsMonoFieldValuedFiniteNonemptyFibre φ x) :
    existsMonoFieldValuedPoint X x :=
  h.elim fun p hp ↦ ⟨p, hp.1, hp.2.1⟩

/-- For an étale morphism from a scheme to an algebraic space, image membership
and finiteness of the chart and self-pullback fibres over a point are equivalent
to a monomorphic field-valued representative whose scheme fibre is finite and
nonempty over its field. -/
theorem etaleChartFiniteAbove_iff {S : Scheme.{u}} {X : AlgebraicSpace S}
    {U : Over S} (φ : ofOver U ⟶ X) [Etale φ] (x : Points X) :
    (x ∈ Set.range (Points.mapOfOver φ) ∧ finiteFibreOver φ x ∧
      selfPullbackFibreFiniteOver φ x) ↔
      existsMonoFieldValuedFiniteNonemptyFibre φ x :=
  sorry

/-- Every étale morphism from an affine scheme to `X` has finite fibres of both
`|U| → |X|` and `|U ×_X U| → |X|` over `x`. -/
def forallAffineEtaleFiniteAbove {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) : Prop :=
  ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
    finiteFibreOver φ x ∧ selfPullbackFibreFiniteOver φ x

/-- `forallAffineEtaleFiniteAbove X x` unpacks to finiteness of both fibres over
`x` for every affine étale morphism to `X`. -/
theorem forallAffineEtaleFiniteAbove_iff {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) :
    forallAffineEtaleFiniteAbove X x ↔
      ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
        finiteFibreOver φ x ∧ selfPullbackFibreFiniteOver φ x :=
  Iff.rfl

namespace forallAffineEtaleFiniteAbove

/-- A universal finite-fibre condition on affine étale morphisms to `X` witnesses
`forallAffineEtaleFiniteAbove`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
      finiteFibreOver φ x ∧ selfPullbackFibreFiniteOver φ x) :
    forallAffineEtaleFiniteAbove X x :=
  h

/-- Under `forallAffineEtaleFiniteAbove X x`, every étale morphism from an affine
scheme to `X` has finite fibres of both `|U| → |X|` and `|U ×_X U| → |X|` over
`x`. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : forallAffineEtaleFiniteAbove X x) (U : Over S) [IsAffine U.left]
    (φ : ofOver U ⟶ X) [Etale φ] :
    finiteFibreOver φ x ∧ selfPullbackFibreFiniteOver φ x :=
  h U φ

end forallAffineEtaleFiniteAbove

/-- The affine chart test and the pointwise relation test combine to give both
finite fibres. This isolates the finite-union step from the geometric inputs. -/
theorem forallAffineEtaleFiniteAbove_of_chart_and_relation
    {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (hchart : forallAffineEtaleFiniteFibre X x)
    (hpair : forallEtaleRelationFiniteFibre X x) :
    forallAffineEtaleFiniteAbove X x := by
  intro U _ φ _
  exact ⟨hchart U φ,
    selfPullbackFibreFiniteOver_of_finiteFibreOver_of_selfRelationFibreFinite
      φ x (hchart U φ) (hpair U φ)⟩

/-- There is a family of étale morphisms from schemes covering `X` with finite
fibres of both `|U i| → |X|` and `|U i ×_X U i| → |X|` over `x`. -/
def existsEtaleCoverFiniteAbove {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) : Prop :=
  ∃ (I : Type u) (U : I → Over S) (φ : (i : I) → ofOver (U i) ⟶ X),
    (∀ i, Etale (φ i)) ∧
      (∀ y : Points X, ∃ i, y ∈ Set.range (Points.mapOfOver (φ i))) ∧
        ∀ i, finiteFibreOver (φ i) x ∧ selfPullbackFibreFiniteOver (φ i) x

/-- `existsEtaleCoverFiniteAbove X x` unpacks to an étale family of schemes
covering the points of `X` with both fibres finite over `x`. -/
theorem existsEtaleCoverFiniteAbove_iff {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) :
    existsEtaleCoverFiniteAbove X x ↔
      ∃ (I : Type u) (U : I → Over S) (φ : (i : I) → ofOver (U i) ⟶ X),
        (∀ i, Etale (φ i)) ∧
          (∀ y : Points X, ∃ i, y ∈ Set.range (Points.mapOfOver (φ i))) ∧
            ∀ i, finiteFibreOver (φ i) x ∧ selfPullbackFibreFiniteOver (φ i) x :=
  Iff.rfl

namespace existsEtaleCoverFiniteAbove

/-- An étale family of schemes whose images cover the points of `X` and whose
`|U i|` and `|U i ×_X U i|` fibres over `x` are finite witnesses
`existsEtaleCoverFiniteAbove`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X} {I : Type u}
    {U : I → Over S} (φ : (i : I) → ofOver (U i) ⟶ X) [∀ i, Etale (φ i)]
    (hcover : ∀ y : Points X, ∃ i, y ∈ Set.range (Points.mapOfOver (φ i)))
    (hfin : ∀ i, finiteFibreOver (φ i) x ∧ selfPullbackFibreFiniteOver (φ i) x) :
    existsEtaleCoverFiniteAbove X x :=
  ⟨I, U, φ, fun _ ↦ inferInstance, hcover, hfin⟩

/-- `existsEtaleCoverFiniteAbove X x` supplies an étale family of schemes covering
the points of `X` with both fibres finite over `x`. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsEtaleCoverFiniteAbove X x) :
    ∃ (I : Type u) (U : I → Over S) (φ : (i : I) → ofOver (U i) ⟶ X),
      (∀ i, Etale (φ i)) ∧
        (∀ y : Points X, ∃ i, y ∈ Set.range (Points.mapOfOver (φ i))) ∧
          ∀ i, finiteFibreOver (φ i) x ∧ selfPullbackFibreFiniteOver (φ i) x :=
  h

end existsEtaleCoverFiniteAbove

/-- The covering clause of `existsEtaleCoverFiniteAbove` is equivalent to
surjectivity of the induced coproduct morphism `∐ φ i`. -/
theorem existsEtaleCoverFiniteAbove_iff_coproductDesc {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    existsEtaleCoverFiniteAbove X x ↔
      ∃ (I : Type u) (U : I → Over S) (φ : (i : I) → ofOver (U i) ⟶ X),
        (∀ i, Etale (φ i)) ∧ Surjective (coproductDesc φ) ∧
          ∀ i, finiteFibreOver (φ i) x ∧ selfPullbackFibreFiniteOver (φ i) x :=
  sorry

/-- There is a monomorphism `Spec(k) ⟶ X` in the class of `x` such that
`Spec(k) ×_X U` is a finite scheme over `k` for every affine étale morphism
`U → X`. -/
def existsMonoFieldValuedFiniteAffineFibres {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
    ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
      IsFinite (fieldValuedPointPullbackSnd φ p)

/-- `existsMonoFieldValuedFiniteAffineFibres X x` unpacks to a monomorphism from
the spectrum of a field in the class of `x` whose affine étale fibres are finite
over that field. -/
theorem existsMonoFieldValuedFiniteAffineFibres_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    existsMonoFieldValuedFiniteAffineFibres X x ↔
      ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
        ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
          IsFinite (fieldValuedPointPullbackSnd φ p) :=
  Iff.rfl

namespace existsMonoFieldValuedFiniteAffineFibres

/-- A monomorphism `Spec(k) ⟶ X` in the class of `x` whose affine étale fibres
are finite over `k` witnesses `existsMonoFieldValuedFiniteAffineFibres`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (p : FieldValuedPoint X) [Mono p.hom] (hx : Points.mk p = x)
    (hfin : ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
      IsFinite (fieldValuedPointPullbackSnd φ p)) :
    existsMonoFieldValuedFiniteAffineFibres X x :=
  ⟨p, inferInstance, hx, hfin⟩

/-- `existsMonoFieldValuedFiniteAffineFibres X x` supplies a monomorphism from
the spectrum of a field in the class of `x` whose affine étale fibres are finite
over that field. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsMonoFieldValuedFiniteAffineFibres X x) :
    ∃ p : FieldValuedPoint X, Mono p.hom ∧ Points.mk p = x ∧
      ∀ (U : Over S) [IsAffine U.left] (φ : ofOver U ⟶ X) [Etale φ],
        IsFinite (fieldValuedPointPullbackSnd φ p) :=
  h

end existsMonoFieldValuedFiniteAffineFibres

/-- `existsMonoFieldValuedFiniteAffineFibres X x` implies existence of a
monomorphism from the spectrum of a field in the class of `x`. -/
theorem existsMonoFieldValuedFiniteAffineFibres.existsMonoFieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsMonoFieldValuedFiniteAffineFibres X x) :
    existsMonoFieldValuedPoint X x :=
  h.elim fun p hp ↦ ⟨p, hp.1, hp.2.1⟩

/-- There is a quasi-compact monomorphism from the spectrum of a field in the
equivalence class of `x`. -/
def existsQuasiCompactMonoFieldValuedPoint {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Mono p.hom ∧ Points.mk p = x

/-- `existsQuasiCompactMonoFieldValuedPoint X x` unpacks to a quasi-compact
monomorphism from the spectrum of a field in the class of `x`. -/
theorem existsQuasiCompactMonoFieldValuedPoint_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    existsQuasiCompactMonoFieldValuedPoint X x ↔
      ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Mono p.hom ∧ Points.mk p = x :=
  Iff.rfl

namespace existsQuasiCompactMonoFieldValuedPoint

/-- A quasi-compact monomorphism `Spec(k) ⟶ X` in the class of `x` witnesses
`existsQuasiCompactMonoFieldValuedPoint`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (p : FieldValuedPoint X) [QuasiCompact p.hom] [Mono p.hom]
    (hx : Points.mk p = x) : existsQuasiCompactMonoFieldValuedPoint X x :=
  ⟨p, inferInstance, inferInstance, hx⟩

/-- `existsQuasiCompactMonoFieldValuedPoint X x` supplies a quasi-compact
monomorphism from the spectrum of a field in the class of `x`. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsQuasiCompactMonoFieldValuedPoint X x) :
    ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Mono p.hom ∧ Points.mk p = x :=
  h

end existsQuasiCompactMonoFieldValuedPoint

/-- `existsQuasiCompactMonoFieldValuedPoint X x` implies existence of a
monomorphism from the spectrum of a field in the class of `x`. -/
theorem existsQuasiCompactMonoFieldValuedPoint.existsMonoFieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsQuasiCompactMonoFieldValuedPoint X x) :
    existsMonoFieldValuedPoint X x :=
  h.elim fun p hp ↦ ⟨p, hp.2.1, hp.2.2⟩

/-- There is a quasi-compact morphism from the spectrum of a field in the
equivalence class of `x`. -/
def existsQuasiCompactFieldValuedPoint {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) : Prop :=
  ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Points.mk p = x

/-- `existsQuasiCompactFieldValuedPoint X x` unpacks to a quasi-compact morphism
from the spectrum of a field in the class of `x`. -/
theorem existsQuasiCompactFieldValuedPoint_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    existsQuasiCompactFieldValuedPoint X x ↔
      ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Points.mk p = x :=
  Iff.rfl

namespace existsQuasiCompactFieldValuedPoint

/-- A quasi-compact morphism `Spec(k) ⟶ X` in the class of `x` witnesses
`existsQuasiCompactFieldValuedPoint`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (p : FieldValuedPoint X) [QuasiCompact p.hom] (hx : Points.mk p = x) :
    existsQuasiCompactFieldValuedPoint X x :=
  ⟨p, inferInstance, hx⟩

/-- `existsQuasiCompactFieldValuedPoint X x` supplies a quasi-compact morphism
from the spectrum of a field in the class of `x`. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsQuasiCompactFieldValuedPoint X x) :
    ∃ p : FieldValuedPoint X, QuasiCompact p.hom ∧ Points.mk p = x :=
  h

end existsQuasiCompactFieldValuedPoint

/-- `existsQuasiCompactMonoFieldValuedPoint X x` implies existence of a
quasi-compact field-valued point in the class of `x`. -/
theorem existsQuasiCompactMonoFieldValuedPoint.existsQuasiCompactFieldValuedPoint
    {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : existsQuasiCompactMonoFieldValuedPoint X x) :
    existsQuasiCompactFieldValuedPoint X x :=
  h.elim fun p hp ↦ ⟨p, hp.1, hp.2.2⟩

/-- Every field-valued point in the class of `x` is a quasi-compact morphism. -/
def forallFieldValuedPointQuasiCompact {S : Scheme.{u}} (X : AlgebraicSpace S)
    (x : Points X) : Prop :=
  ∀ p : FieldValuedPoint X, Points.mk p = x → QuasiCompact p.hom

/-- `forallFieldValuedPointQuasiCompact X x` unpacks to quasi-compactness of every
field-valued point in the class of `x`. -/
theorem forallFieldValuedPointQuasiCompact_iff {S : Scheme.{u}}
    (X : AlgebraicSpace S) (x : Points X) :
    forallFieldValuedPointQuasiCompact X x ↔
      ∀ p : FieldValuedPoint X, Points.mk p = x → QuasiCompact p.hom :=
  Iff.rfl

namespace forallFieldValuedPointQuasiCompact

/-- A universal quasi-compactness condition on field-valued points in the class of
`x` witnesses `forallFieldValuedPointQuasiCompact`. -/
theorem of {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : ∀ p : FieldValuedPoint X, Points.mk p = x → QuasiCompact p.hom) :
    forallFieldValuedPointQuasiCompact X x :=
  h

/-- Under `forallFieldValuedPointQuasiCompact X x`, every field-valued point in
the class of `x` is quasi-compact. -/
theorem spec {S : Scheme.{u}} {X : AlgebraicSpace S} {x : Points X}
    (h : forallFieldValuedPointQuasiCompact X x) {p : FieldValuedPoint X}
    (hp : Points.mk p = x) : QuasiCompact p.hom :=
  h p hp

end forallFieldValuedPointQuasiCompact

/-- For a point of an algebraic space, finiteness of affine étale chart and
self-pullback fibres, an étale covering with finite fibres, a monomorphic
field-valued representative with finite affine étale fibres, and the three
quasi-compactness conditions on field-valued representatives are equivalent. -/
theorem finiteAbove_tfae {S : Scheme.{u}} (X : AlgebraicSpace S) (x : Points X) :
    List.TFAE
      [ forallAffineEtaleFiniteAbove X x
      , existsEtaleCoverFiniteAbove X x
      , existsMonoFieldValuedFiniteAffineFibres X x
      , existsQuasiCompactMonoFieldValuedPoint X x
      , existsQuasiCompactFieldValuedPoint X x
      , forallFieldValuedPointQuasiCompact X x ] :=
  sorry

/-- Affine étale finite fibres over `x` are equivalent to existence of an étale
scheme covering with both fibres finite over `x`. -/
theorem forallAffineEtaleFiniteAbove_iff_existsEtaleCoverFiniteAbove
    {S : Scheme.{u}} (X : AlgebraicSpace S) (x : Points X) :
    forallAffineEtaleFiniteAbove X x ↔ existsEtaleCoverFiniteAbove X x :=
  (finiteAbove_tfae X x).out 0 1

/-- Affine étale finite fibres over `x` are equivalent to existence of a
monomorphism from the spectrum of a field in the class of `x` with finite affine
étale fibres over that field. -/
theorem forallAffineEtaleFiniteAbove_iff_existsMonoFieldValuedFiniteAffineFibres
    {S : Scheme.{u}} (X : AlgebraicSpace S) (x : Points X) :
    forallAffineEtaleFiniteAbove X x ↔
      existsMonoFieldValuedFiniteAffineFibres X x :=
  (finiteAbove_tfae X x).out 0 2

namespace existsMonoFieldValuedFiniteAffineFibres

/-- Existence of a monomorphism from the spectrum of a field with finite affine
étale fibres is equivalent to existence of a quasi-compact monomorphism in the
class of `x`. -/
theorem iff_existsQuasiCompactMonoFieldValuedPoint
    {S : Scheme.{u}} (X : AlgebraicSpace S) (x : Points X) :
    existsMonoFieldValuedFiniteAffineFibres X x ↔
      existsQuasiCompactMonoFieldValuedPoint X x :=
  (finiteAbove_tfae X x).out 2 3

end existsMonoFieldValuedFiniteAffineFibres

namespace finiteAbove

/-- Existence of a quasi-compact monomorphism in the class of `x` is equivalent to
existence of a quasi-compact field-valued point in that class. -/
theorem quasiCompactMono_iff_quasiCompact
    {S : Scheme.{u}} (X : AlgebraicSpace S) (x : Points X) :
    existsQuasiCompactMonoFieldValuedPoint X x ↔
      existsQuasiCompactFieldValuedPoint X x :=
  (finiteAbove_tfae X x).out 3 4

/-- Existence of a quasi-compact monomorphism in the class of `x` is equivalent to
quasi-compactness of every field-valued point in that class. -/
theorem quasiCompactMono_iff_forallQuasiCompact
    {S : Scheme.{u}} (X : AlgebraicSpace S) (x : Points X) :
    existsQuasiCompactMonoFieldValuedPoint X x ↔
      forallFieldValuedPointQuasiCompact X x :=
  (finiteAbove_tfae X x).out 3 5

end finiteAbove

end AlgebraicGeometry.AlgebraicSpace
