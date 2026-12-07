module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Surjective.BaseChange
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleCover
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleSite.AffineComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Local tests for surjective morphisms of formal algebraic spaces

Surjectivity on reductions can be tested after scheme or affine scheme base
change, on an affine étale target covering, or along a surjective morphism
of formal algebraic spaces to the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.Surjective

variable {S : Scheme.{u}} {X Y : (Over S)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)

/-- The projection of every scheme-valued base change of `f` is surjective. -/
def forallScheme : Prop :=
  ∀ {Z : Over S} {P : (Over S)ᵒᵖ ⥤ Type u} {g : yoneda.obj Z ⟶ Y}
    {pZ : P ⟶ yoneda.obj Z} {pX : P ⟶ X}
    [hP : IsFormalAlgebraicSpace P] (RZ : ReductionData (yoneda.obj Z)) (RP : ReductionData P),
    IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ

/-- `forallScheme f` means every scheme-valued pullback projection of `f` is
surjective. -/
theorem forallScheme_iff : forallScheme f ↔
    ∀ (Z : Over S) (P : (Over S)ᵒᵖ ⥤ Type u) (g : yoneda.obj Z ⟶ Y)
      (pZ : P ⟶ yoneda.obj Z) (pX : P ⟶ X)
      [hP : IsFormalAlgebraicSpace P] (RZ : ReductionData (yoneda.obj Z)) (RP : ReductionData P),
      IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ := Iff.rfl

namespace forallScheme

/-- A universal scheme-valued pullback condition witnesses `forallScheme f`. -/
theorem of (h : ∀ {Z : Over S} {P : (Over S)ᵒᵖ ⥤ Type u} {g : yoneda.obj Z ⟶ Y}
    {pZ : P ⟶ yoneda.obj Z} {pX : P ⟶ X}
    [hP : IsFormalAlgebraicSpace P] (RZ : ReductionData (yoneda.obj Z)) (RP : ReductionData P),
    IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ) : forallScheme f := h

/-- Under `forallScheme f`, the test-leg of any scheme-valued pullback of `f` is
surjective. -/
theorem spec (h : forallScheme f) {Z : Over S} {P : (Over S)ᵒᵖ ⥤ Type u}
    {g : yoneda.obj Z ⟶ Y} {pZ : P ⟶ yoneda.obj Z} {pX : P ⟶ X}
    [hP : IsFormalAlgebraicSpace P] (RZ : ReductionData (yoneda.obj Z)) (RP : ReductionData P)
    (sq : IsPullback pZ pX g f) : ReductionData.Surjective RP RZ pZ := h RZ RP sq

/-- The chosen pullback projection `pullback.snd f g` along a morphism from a
scheme is surjective whenever `forallScheme f` holds. -/
theorem pullback_snd {Z : Over S} (RZ : ReductionData (yoneda.obj Z))
    (h : forallScheme f) (g : yoneda.obj Z ⟶ Y) [HasPullback f g]
    [hP : IsFormalAlgebraicSpace (pullback f g)] (RP : ReductionData (pullback f g)) :
    ReductionData.Surjective RP RZ (pullback.snd f g) :=
  h RZ RP (IsPullback.of_hasPullback f g).flip

end forallScheme

/-- The projection of every affine-scheme-valued base change of `f` is
surjective. -/
def forallAffine : Prop :=
  ∀ {Z : Over S} [hZ : AlgebraicGeometry.IsAffine Z.left]
    {P : (Over S)ᵒᵖ ⥤ Type u} {g : yoneda.obj Z ⟶ Y}
    {pZ : P ⟶ yoneda.obj Z} {pX : P ⟶ X}
    [hP : IsFormalAlgebraicSpace P] (RZ : ReductionData (yoneda.obj Z)) (RP : ReductionData P),
    IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ

/-- `forallAffine f` means every affine-scheme-valued pullback projection of `f`
is surjective. -/
theorem forallAffine_iff : forallAffine f ↔
    ∀ (Z : Over S) [hZ : AlgebraicGeometry.IsAffine Z.left]
      (P : (Over S)ᵒᵖ ⥤ Type u) (g : yoneda.obj Z ⟶ Y)
      (pZ : P ⟶ yoneda.obj Z) (pX : P ⟶ X)
      [hP : IsFormalAlgebraicSpace P] (RZ : ReductionData (yoneda.obj Z)) (RP : ReductionData P),
      IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ := Iff.rfl

namespace forallAffine

/-- A universal affine-scheme-valued pullback condition witnesses
`forallAffine f`. -/
theorem of (h : ∀ {Z : Over S} [hZ : AlgebraicGeometry.IsAffine Z.left]
    {P : (Over S)ᵒᵖ ⥤ Type u} {g : yoneda.obj Z ⟶ Y}
    {pZ : P ⟶ yoneda.obj Z} {pX : P ⟶ X}
    [hP : IsFormalAlgebraicSpace P] (RZ : ReductionData (yoneda.obj Z)) (RP : ReductionData P),
    IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ) : forallAffine f := h

/-- Under `forallAffine f`, the test-leg of any affine-scheme-valued pullback of
`f` is surjective. -/
theorem spec (h : forallAffine f) {Z : Over S}
    [hZ : AlgebraicGeometry.IsAffine Z.left] {P : (Over S)ᵒᵖ ⥤ Type u}
    {g : yoneda.obj Z ⟶ Y} {pZ : P ⟶ yoneda.obj Z} {pX : P ⟶ X}
    [hP : IsFormalAlgebraicSpace P] (RZ : ReductionData (yoneda.obj Z)) (RP : ReductionData P)
    (sq : IsPullback pZ pX g f) : ReductionData.Surjective RP RZ pZ := h RZ RP sq

/-- The chosen pullback projection `pullback.snd f g` along a morphism from an
affine scheme is surjective whenever `forallAffine f` holds. -/
theorem pullback_snd {Z : Over S} [hZ : AlgebraicGeometry.IsAffine Z.left]
    (RZ : ReductionData (yoneda.obj Z)) (h : forallAffine f) (g : yoneda.obj Z ⟶ Y)
    [HasPullback f g] [hP : IsFormalAlgebraicSpace (pullback f g)]
    (RP : ReductionData (pullback f g)) : ReductionData.Surjective RP RZ (pullback.snd f g) :=
  h RZ RP (IsPullback.of_hasPullback f g).flip

end forallAffine

/-- The scheme test includes the affine scheme test. -/
theorem forallScheme.forallAffine (h : forallScheme f) : forallAffine f := by
  intro Z hZ P g pZ pX hP RZ RP sq
  exact h RZ RP sq

/-- Surjectivity on reductions implies the scheme-valued base-change test. -/
theorem forallScheme_of_surjective
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y)
    (hf : ReductionData.Surjective RX RY f) : forallScheme f := by
  intro Z P g pZ pX hP RZ RP sq
  exact ReductionData.Surjective.of_isPullback RZ RX RP RY sq.flip hf

/-- Some affine étale covering of the target has surjective pullback
projections on every pair of reductions. -/
def existsCoverOnTarget : Prop :=
  ∃ (ι : Type u) (Y_ : ι → ((Over S)ᵒᵖ ⥤ Type u)) (π : ∀ j, Y_ j ⟶ Y),
    IsEtaleAffineCover π ∧
      ∀ j {P : (Over S)ᵒᵖ ⥤ Type u} {pY : P ⟶ Y_ j} {pX : P ⟶ X}
        [hY : IsFormalAlgebraicSpace (Y_ j)] [hP : IsFormalAlgebraicSpace P]
        (RYj : ReductionData (Y_ j)) (RP : ReductionData P),
        IsPullback pY pX (π j) f → ReductionData.Surjective RP RYj pY

/-- The target-cover test is equivalent to existence of an affine étale
covering with surjective pullback projections. -/
theorem existsCoverOnTarget_iff : existsCoverOnTarget f ↔
    ∃ (ι : Type u) (Y_ : ι → ((Over S)ᵒᵖ ⥤ Type u)) (π : ∀ j, Y_ j ⟶ Y),
      IsEtaleAffineCover π ∧
        ∀ j {P : (Over S)ᵒᵖ ⥤ Type u} {pY : P ⟶ Y_ j} {pX : P ⟶ X}
          [hY : IsFormalAlgebraicSpace (Y_ j)] [hP : IsFormalAlgebraicSpace P]
          (RYj : ReductionData (Y_ j)) (RP : ReductionData P),
          IsPullback pY pX (π j) f → ReductionData.Surjective RP RYj pY := Iff.rfl

namespace existsCoverOnTarget

/-- An affine étale target covering with surjective pullback projections
implies the target-cover test. -/
theorem of {ι : Type u} {Y_ : ι → ((Over S)ᵒᵖ ⥤ Type u)}
    (π : ∀ j, Y_ j ⟶ Y) (hCover : IsEtaleAffineCover π)
    (hSurj : ∀ j {P : (Over S)ᵒᵖ ⥤ Type u} {pY : P ⟶ Y_ j} {pX : P ⟶ X}
      [hY : IsFormalAlgebraicSpace (Y_ j)] [hP : IsFormalAlgebraicSpace P]
      (RYj : ReductionData (Y_ j)) (RP : ReductionData P),
      IsPullback pY pX (π j) f → ReductionData.Surjective RP RYj pY) :
    existsCoverOnTarget f := ⟨ι, Y_, π, hCover, hSurj⟩

/-- The target-cover test supplies an affine étale covering and
surjectivity of all its pullback projections. -/
theorem spec (h : existsCoverOnTarget f) :
    ∃ (ι : Type u) (Y_ : ι → ((Over S)ᵒᵖ ⥤ Type u)) (π : ∀ j, Y_ j ⟶ Y),
      IsEtaleAffineCover π ∧
        ∀ j {P : (Over S)ᵒᵖ ⥤ Type u} {pY : P ⟶ Y_ j} {pX : P ⟶ X}
          [hY : IsFormalAlgebraicSpace (Y_ j)] [hP : IsFormalAlgebraicSpace P]
          (RYj : ReductionData (Y_ j)) (RP : ReductionData P),
          IsPullback pY pX (π j) f → ReductionData.Surjective RP RYj pY := h

end existsCoverOnTarget

section SurjectiveTarget

variable [hY : IsFormalAlgebraicSpace Y] (RY : ReductionData Y)

/-- Some surjective morphism of formal algebraic spaces to the target
has surjective pullback projections on all reductions. -/
def existsSurjectiveOnTarget (RY : ReductionData Y) (f : X ⟶ Y) : Prop :=
  ∃ (Z : (Over S)ᵒᵖ ⥤ Type u) (hZ : IsFormalAlgebraicSpace Z)
    (RZ : ReductionData Z) (g : Z ⟶ Y),
    ReductionData.Surjective RZ RY g ∧
      ∀ {P : (Over S)ᵒᵖ ⥤ Type u} {pZ : P ⟶ Z} {pX : P ⟶ X}
        [hP : IsFormalAlgebraicSpace P] (RP : ReductionData P),
        IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ

/-- The surjective-target test is equivalent to existence of a surjective
formal-space morphism with surjective pullback projections. -/
theorem existsSurjectiveOnTarget_iff : existsSurjectiveOnTarget RY f ↔
    ∃ (Z : (Over S)ᵒᵖ ⥤ Type u) (hZ : IsFormalAlgebraicSpace Z)
      (RZ : ReductionData Z) (g : Z ⟶ Y),
      ReductionData.Surjective RZ RY g ∧
        ∀ {P : (Over S)ᵒᵖ ⥤ Type u} {pZ : P ⟶ Z} {pX : P ⟶ X}
          [hP : IsFormalAlgebraicSpace P] (RP : ReductionData P),
          IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ := Iff.rfl

namespace existsSurjectiveOnTarget

/-- A surjective morphism to the target with surjective pullback projections
implies the surjective-target test. -/
theorem of {Z : (Over S)ᵒᵖ ⥤ Type u} [hZ : IsFormalAlgebraicSpace Z]
    (RZ : ReductionData Z) (g : Z ⟶ Y) (hg : ReductionData.Surjective RZ RY g)
    (h : ∀ {P : (Over S)ᵒᵖ ⥤ Type u} {pZ : P ⟶ Z} {pX : P ⟶ X}
      [hP : IsFormalAlgebraicSpace P] (RP : ReductionData P),
      IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ) :
    existsSurjectiveOnTarget RY f := ⟨Z, hZ, RZ, g, hg, h⟩

/-- The surjective-target test supplies a surjective formal-space morphism
and surjectivity of all its pullback projections. -/
theorem spec (h : existsSurjectiveOnTarget RY f) :
    ∃ (Z : (Over S)ᵒᵖ ⥤ Type u) (hZ : IsFormalAlgebraicSpace Z)
      (RZ : ReductionData Z) (g : Z ⟶ Y),
      ReductionData.Surjective RZ RY g ∧
        ∀ {P : (Over S)ᵒᵖ ⥤ Type u} {pZ : P ⟶ Z} {pX : P ⟶ X}
          [hP : IsFormalAlgebraicSpace P] (RP : ReductionData P),
          IsPullback pZ pX g f → ReductionData.Surjective RP RZ pZ := h

end existsSurjectiveOnTarget

end SurjectiveTarget

/-- Surjectivity descends along a commutative square whose test leg and test projection
are surjective. No cartesian hypothesis is needed. -/
theorem of_surjective_square [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    {Z P : (Over S)ᵒᵖ ⥤ Type u} [IsFormalAlgebraicSpace Z] [IsFormalAlgebraicSpace P]
    (RX : ReductionData X) (RY : ReductionData Y)
    (RZ : ReductionData Z) (RP : ReductionData P)
    {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X}
    (sq : CommSq pZ pX g f) (hg : ReductionData.Surjective RZ RY g)
    (hp : ReductionData.Surjective RP RZ pZ) : ReductionData.Surjective RX RY f := by
  refine ⟨?_⟩
  intro y
  obtain ⟨z, hz⟩ := hg.map_surjective y
  obtain ⟨p, hpz⟩ := hp.map_surjective z
  refine ⟨AlgebraicSpace.Points.map (RP.map RX pX) p, ?_⟩
  rw [← AlgebraicSpace.Points.map_comp, ← ReductionData.map_comp,
    ← sq.w, ReductionData.map_comp, AlgebraicSpace.Points.map_comp, hpz, hz]

set_option backward.isDefEq.respectTransparency false in
/-- The affine test detects every point of the target reduction. -/
theorem surjective_of_forallAffine [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y) (h : forallAffine f) :
    ReductionData.Surjective RX RY f := by
  refine ⟨?_⟩
  intro y
  induction y using Quotient.inductionOn with
  | h q =>
    let U := q.overObj
    letI : _root_.IsReduced q.K := isReduced_of_noZeroDivisors
    haveI : IsReduced U.left := by
      change IsReduced (Spec (.of q.K))
      infer_instance
    haveI : AlgebraicGeometry.IsAffine U.left := by
      change AlgebraicGeometry.IsAffine (Spec (.of q.K))
      infer_instance
    let g : yoneda.obj U ⟶ Y := q.hom ≫ RY.ι
    let RZ := ReductionData.canonical (yoneda.obj U)
    let RP := ReductionData.canonical (pullback g f)
    have hU : AlgebraicSpace.existsSurjectiveEtale
        (IsReduced : ObjectProperty Scheme.{u}) (AlgebraicSpace.ofOver U) :=
      ⟨U, 𝟙 _, AlgebraicSpace.ofOver_id_presheaf_etale _,
        AlgebraicSpace.ofOver_id_locallySurjective _, inferInstance⟩
    obtain ⟨i, hi, _⟩ := RZ.liftUnique hU (𝟙 _)
    have hp := h RZ RP (IsPullback.of_hasPullback g f)
    let q0 : AlgebraicSpace.FieldValuedPoint (AlgebraicSpace.ofOver U) :=
      AlgebraicSpace.FieldValuedPoint.of q.K q.structureHom (𝟙 _)
    obtain ⟨p, hp⟩ := hp.map_surjective
      (AlgebraicSpace.Points.map i (AlgebraicSpace.Points.mk q0))
    let a : RZ.space ⟶ RY.space := RZ.ι ≫ q.hom
    have ha : RP.map RX (pullback.snd g f) ≫ RX.map RY f =
        RP.map RZ (pullback.fst g f) ≫ a := by
      rw [← ReductionData.map_comp]
      symm
      apply ReductionData.map_unique RP RY (pullback.snd g f ≫ f)
      change NatTrans.vcomp
          (NatTrans.vcomp (RP.map RZ (pullback.fst g f)) (NatTrans.vcomp RZ.ι q.hom))
          RY.ι = NatTrans.vcomp RP.ι (NatTrans.vcomp (pullback.snd g f) f)
      calc
        _ = NatTrans.vcomp (NatTrans.vcomp (RP.map RZ (pullback.fst g f)) RZ.ι) g := rfl
        _ = NatTrans.vcomp (NatTrans.vcomp RP.ι (pullback.fst g f)) g :=
          congrArg (fun k : RP.space.functorOfPoints ⟶ yoneda.obj U ↦ NatTrans.vcomp k g)
            (RP.map_spec RZ (pullback.fst g f))
        _ = NatTrans.vcomp RP.ι (NatTrans.vcomp (pullback.snd g f) f) :=
          congrArg (fun k : pullback g f ⟶ Y ↦ NatTrans.vcomp RP.ι k)
            (pullback.condition (f := g) (g := f))
    refine ⟨AlgebraicSpace.Points.map (RP.map RX (pullback.snd g f)) p, ?_⟩
    rw [← AlgebraicSpace.Points.map_comp, ha, AlgebraicSpace.Points.map_comp, hp,
      ← AlgebraicSpace.Points.map_comp]
    have hi' : (i : AlgebraicSpace.ofOver U ⟶ RZ.space) ≫ a = q.hom := by
      change NatTrans.vcomp i (NatTrans.vcomp RZ.ι q.hom) = _
      exact congrArg (fun k : yoneda.obj U ⟶ yoneda.obj U ↦ NatTrans.vcomp k q.hom) hi
    refine (congrArg (fun k : AlgebraicSpace.ofOver U ⟶ RY.space ↦
      AlgebraicSpace.Points.map k (AlgebraicSpace.Points.mk q0)) hi').trans ?_
    change AlgebraicSpace.Points.mk
      (AlgebraicSpace.FieldValuedPoint.of q.K q.structureHom (𝟙 _ ≫ q.hom)) = _
    rw [Category.id_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- An atlas of the target provides the target-cover test for a surjection. -/
theorem existsCoverOnTarget_of_surjective
    [IsFormalAlgebraicSpace X] [hY : IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y)
    (hf : ReductionData.Surjective RX RY f) : existsCoverOnTarget f := by
  obtain ⟨ι, Y_, π, hAffine, hRep, hEtale, hCover⟩ := hY.exists_atlas
  have he (j : ι) : Etale (π j) := ⟨hRep j, fun {_} ξ ↦ hEtale j (hRep j) ξ⟩
  have hfml (j : ι) : IsFormalAlgebraicSpace (Y_ j) := by
    letI := he j
    exact instIsFormalAlgebraicSpace_affineEtaleOver
      (AlgebraicGeometry.AffineFormalAlgebraicSpace.AffineEtaleOver.mk (π j) (hAffine j))
  refine ⟨ι, Y_, π, ⟨fun j ↦ ⟨hAffine j⟩, hfml, he, hCover⟩, ?_⟩
  intro j P pY pX hYj hP RYj RP sq
  exact ReductionData.Surjective.of_isPullback RYj RX RP RY sq.flip hf

set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity descends from an affine étale target covering. -/
theorem surjective_of_existsCoverOnTarget
    [IsFormalAlgebraicSpace X] [IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y) (h : existsCoverOnTarget f) :
    ReductionData.Surjective RX RY f := by
  obtain ⟨ι, Y_, π, hCover, hSurj⟩ := h
  refine ⟨?_⟩
  intro y
  induction y using Quotient.inductionOn with
  | h q =>
    let g : yoneda.obj q.overObj ⟶ Y := q.hom ≫ RY.ι
    letI : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsMultiplicative :=
      { toContainsIdentities := ⟨fun U ↦ ⟨MorphismProperty.id_mem (@Flat) U,
          locallyOfFinitePresentation_of_isOpenImmersion (𝟙 U)⟩⟩
        toIsStableUnderComposition := inferInstance }
    have hc := hCover.isCover.imageSieve_mem (yonedaEquiv g)
    obtain ⟨𝒰, h𝒰, hle⟩ :=
      (Scheme.mem_overGrothendieckTopology
        (P := (@Flat ⊓ @LocallyOfFinitePresentation)) q.overObj _).1 hc
    letI := h𝒰
    obtain ⟨i, v, hv⟩ := 𝒰.exists_eq (IsLocalRing.closedPoint q.K)
    obtain ⟨⟨j, x⟩, hx⟩ := hle _ _ (Presieve.ofArrows.mk i)
    letI : IsFormalAlgebraicSpace (Y_ j) := hCover.isFormal j
    let Rj := ReductionData.canonical (Y_ j)
    let V := (𝒰.X i).asOver S
    let K := ((𝒰.X i).residueField v).carrier
    let k : Spec (.of K) ⟶ V.left := (𝒰.X i).fromSpecResidueField v
    let T : Over S := Over.mk (k ≫ V.hom)
    let k' : T ⟶ V := Over.homMk k
    let b : T ⟶ q.overObj := k' ≫ (𝒰.f i).asOver S
    let ξ : yoneda.obj T ⟶ Y_ j := yoneda.map k' ≫ yonedaEquiv.symm x
    have hx' : yonedaEquiv.symm x ≫ π j = yoneda.map ((𝒰.f i).asOver S) ≫ g := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← yonedaEquiv_naturality]
      exact hx
    have hξ : ξ ≫ π j = yoneda.map b ≫ g := by
      dsimp only [ξ, b]
      rw [Category.assoc, hx', ← Category.assoc, ← yoneda.map_comp]
    letI : _root_.IsReduced K := isReduced_of_noZeroDivisors
    haveI : IsReduced T.left := by
      change IsReduced (Spec (.of K))
      infer_instance
    have hT : AlgebraicSpace.existsSurjectiveEtale
        (IsReduced : ObjectProperty Scheme.{u}) (AlgebraicSpace.ofOver T) :=
      ⟨T, 𝟙 _, AlgebraicSpace.ofOver_id_presheaf_etale _,
        AlgebraicSpace.ofOver_id_locallySurjective _, inferInstance⟩
    obtain ⟨l, hl, _⟩ := Rj.liftUnique hT ξ
    have hl' : l ≫ Rj.map RY (π j) = yoneda.map b ≫ q.hom := by
      obtain ⟨a, ha, hu⟩ := RY.liftUnique hT (ξ ≫ π j)
      apply (hu _ ?_).trans (hu _ ?_).symm
      · change NatTrans.vcomp (NatTrans.vcomp l (Rj.map RY (π j))) RY.ι =
          NatTrans.vcomp ξ (π j)
        exact (congrArg (fun k : Rj.space.functorOfPoints ⟶ Y ↦ NatTrans.vcomp l k)
          (Rj.map_spec RY (π j))).trans
            (congrArg (fun k : yoneda.obj T ⟶ Y_ j ↦ NatTrans.vcomp k (π j)) hl)
      · exact hξ.symm
    let qj := AlgebraicSpace.FieldValuedPoint.of K T.hom l
    have hqj : AlgebraicSpace.Points.map (Rj.map RY (π j))
        (AlgebraicSpace.Points.mk qj) = AlgebraicSpace.Points.mk q := by
      apply (AlgebraicSpace.Points.mk_eq_mk_iff _ _).mpr
      refine ⟨⟨qj.map (Rj.map RY (π j)),
        AlgebraicSpace.FieldValuedPoint.Factorization.refl _, ⟨b.left, b.w, ?_⟩⟩⟩
      have hb : Over.homMk b.left b.w = b := Over.OverMorphism.ext rfl
      change AlgebraicSpace.ofOverHomMk b.left b.w ≫ q.hom = l ≫ Rj.map RY (π j)
      rw [AlgebraicSpace.ofOverHomMk_eq, AlgebraicSpace.ofOverMap_eq, hb]
      exact hl'.symm
    let RP := ReductionData.canonical (pullback (π j) f)
    have hp := hSurj j Rj RP (IsPullback.of_hasPullback (π j) f)
    obtain ⟨p, hp⟩ := hp.map_surjective (AlgebraicSpace.Points.mk qj)
    refine ⟨AlgebraicSpace.Points.map (RP.map RX (pullback.snd (π j) f)) p, ?_⟩
    rw [← AlgebraicSpace.Points.map_comp, ← ReductionData.map_comp,
      ← pullback.condition, ReductionData.map_comp, AlgebraicSpace.Points.map_comp, hp]
    exact hqj

/-- Surjectivity on reductions is equivalent to the scheme test, the affine
scheme test, the affine étale target-cover test, and the surjective-target test. -/
theorem tfae [hX : IsFormalAlgebraicSpace X] [hY : IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y) (f : X ⟶ Y) :
    List.TFAE [ReductionData.Surjective RX RY f, forallScheme f, forallAffine f,
      existsCoverOnTarget f, existsSurjectiveOnTarget RY f] := by
  tfae_have 1 → 2 := forallScheme_of_surjective f RX RY
  tfae_have 2 → 3 := forallScheme.forallAffine f
  tfae_have 3 → 1 := surjective_of_forallAffine f RX RY
  tfae_have 1 → 4 := existsCoverOnTarget_of_surjective f RX RY
  tfae_have 4 → 1 := surjective_of_existsCoverOnTarget f RX RY
  tfae_have 1 → 5 := by
    intro hf
    refine ⟨Y, hY, RY, 𝟙 Y, ?_, ?_⟩
    · change AlgebraicSpace.Surjective (RY.map RY (𝟙 Y))
      have hid := ReductionData.map_unique RY RY (𝟙 Y) (g := 𝟙 RY.space) rfl
      rw [← hid]
      infer_instance
    · intro P pY pX hP RP sq
      exact ReductionData.Surjective.of_isPullback RY RX RP RY sq.flip hf
  tfae_have 5 → 1 := by
    rintro ⟨Z, hZ, RZ, g, hg, h⟩
    letI : IsFormalAlgebraicSpace Z := hZ
    let RP := ReductionData.canonical (pullback g f)
    exact of_surjective_square f RX RY RZ RP
      (IsPullback.of_hasPullback g f).toCommSq hg
      (h RP (IsPullback.of_hasPullback g f))
  tfae_finish

/-- Surjectivity on reductions is equivalent to surjectivity of every
scheme-valued base-change projection. -/
theorem iff_forallScheme [hX : IsFormalAlgebraicSpace X] [hY : IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y) (f : X ⟶ Y) :
    ReductionData.Surjective RX RY f ↔ forallScheme f := (tfae RX RY f).out 0 1

/-- Surjectivity on reductions is equivalent to surjectivity of every
affine-scheme-valued base-change projection. -/
theorem iff_forallAffine [hX : IsFormalAlgebraicSpace X] [hY : IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y) (f : X ⟶ Y) :
    ReductionData.Surjective RX RY f ↔ forallAffine f := (tfae RX RY f).out 0 2

/-- Surjectivity on reductions is equivalent to existence of an affine étale
target covering with surjective pullback projections. -/
theorem iff_existsCoverOnTarget
    [hX : IsFormalAlgebraicSpace X] [hY : IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y) (f : X ⟶ Y) :
    ReductionData.Surjective RX RY f ↔ existsCoverOnTarget f := (tfae RX RY f).out 0 3

/-- Surjectivity on reductions is equivalent to existence of a surjective
formal-space morphism to the target with surjective pullback projections. -/
theorem iff_existsSurjectiveOnTarget
    [hX : IsFormalAlgebraicSpace X] [hY : IsFormalAlgebraicSpace Y]
    (RX : ReductionData X) (RY : ReductionData Y) (f : X ⟶ Y) :
    ReductionData.Surjective RX RY f ↔ existsSurjectiveOnTarget RY f := (tfae RX RY f).out 0 4

end AlgebraicGeometry.FormalAlgebraicSpace.Surjective
