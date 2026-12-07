module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Topology.Connected.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation

/-!
# Formal disk maps into the affine-line involution quotient

The coordinate and its negative define unequal maps from the formal disk into the
punctured-negation quotient of the affine line, although they agree on all field-valued
points. The identity and negation pre-relation on the disk therefore gives a
set-theoretically invariant map that is not invariant.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

/-- The structure morphism `Spec (PowerSeries k) ⟶ Spec k`. -/
def formalDiskHom (k : Type u) [Field k] :
    Spec (CommRingCat.of (PowerSeries k)) ⟶ base k :=
  Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k))

/-- `formalDiskHom k` is `Spec.map` of the constant-series homomorphism. -/
theorem formalDiskHom_eq (k : Type u) [Field k] :
    formalDiskHom k =
      Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k)) := rfl

/-- The formal disk `Y = Spec (PowerSeries k)` as a scheme over `Spec k`. -/
def formalDisk (k : Type u) [Field k] : Over (base k) :=
  Over.mk (formalDiskHom k)

/-- The underlying scheme of the formal disk is `Spec (PowerSeries k)`. -/
theorem formalDisk_left (k : Type u) [Field k] :
    (formalDisk k).left = Spec (CommRingCat.of (PowerSeries k)) := rfl

/-- The structure morphism of the formal disk is `formalDiskHom k`. -/
theorem formalDisk_hom (k : Type u) [Field k] :
    (formalDisk k).hom = formalDiskHom k := rfl

/-- The global coordinate section of `Spec (PowerSeries k)`, the image of
`PowerSeries.X`. -/
def formalDiskCoord (k : Type u) [Field k] : Γ((formalDisk k).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).inv PowerSeries.X

/-- `formalDiskCoord k` is the image of `PowerSeries.X` under `ΓSpecIso`. -/
theorem formalDiskCoord_eq (k : Type u) [Field k] :
    formalDiskCoord k =
      (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).inv PowerSeries.X := rfl

/-- The map from the formal disk to the affine line over `Spec k` induced by its coordinate. -/
def toCover (k : Type u) [Field k] : formalDisk k ⟶ cover k :=
  Over.homMk
    (AffineSpace.homOfVector (formalDisk k).hom
      (fun _ : ULift.{u} (Fin 1) ↦ formalDiskCoord k))
    (AffineSpace.homOfVector_over (formalDisk k).hom
      (fun _ : ULift.{u} (Fin 1) ↦ formalDiskCoord k))

/-- The underlying scheme map of `toCover k` is `homOfVector` of `formalDiskCoord k`. -/
theorem toCover_eq (k : Type u) [Field k] :
    (toCover k).left =
      AffineSpace.homOfVector (formalDisk k).hom
        (fun _ : ULift.{u} (Fin 1) ↦ formalDiskCoord k) := rfl

/-- The map from the formal disk to the affine line over `Spec k` induced by the negative
formal coordinate. -/
def toCoverNeg (k : Type u) [Field k] : formalDisk k ⟶ cover k :=
  toCover k ≫ involution k

/-- `toCoverNeg k` is `toCover k` followed by coordinatewise negation. -/
theorem toCoverNeg_eq (k : Type u) [Field k] :
    toCoverNeg k = toCover k ≫ involution k := rfl

/-- The morphism `a : Y ⟶ X` induced by `x ↦ x` on `𝔸¹_k`, as a morphism of
fppf sheaves into `sheafOfPoints k`. -/
def fromDisk (k : Type u) [Field k] [NeZero (2 : k)] :
    (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.obj (formalDisk k) ⟶
      sheafOfPoints k :=
  (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map (toCover k) ≫ atlas k

/-- `fromDisk k` is the composite of `uliftYoneda.map (toCover k)` with the
existing atlas of `sheafOfPoints k`. -/
theorem fromDisk_eq (k : Type u) [Field k] [NeZero (2 : k)] :
    fromDisk k =
      (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map (toCover k) ≫
        atlas k := rfl

/-- The morphism `b : Y ⟶ X` induced by `x ↦ -x` on `𝔸¹_k`, as a morphism of
fppf sheaves into `sheafOfPoints k`. -/
def fromDiskNeg (k : Type u) [Field k] [NeZero (2 : k)] :
    (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.obj (formalDisk k) ⟶
      sheafOfPoints k :=
  (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map (toCoverNeg k) ≫
    atlas k

/-- `fromDiskNeg k` is the composite of `uliftYoneda.map (toCoverNeg k)` with the
existing atlas of `sheafOfPoints k`. -/
theorem fromDiskNeg_eq (k : Type u) [Field k] [NeZero (2 : k)] :
    fromDiskNeg k =
      (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map (toCoverNeg k) ≫
        atlas k := rfl

/-- The scheme endomorphism of `Spec (PowerSeries k)` sending a series `f(X)` to
`f(-X)`. -/
def formalDiskNegHom (k : Type u) [Field k] :
    (formalDisk k).left ⟶ (formalDisk k).left :=
  Spec.map (CommRingCat.ofHom (PowerSeries.evalNegHom : PowerSeries k →+* PowerSeries k))

/-- `formalDiskNegHom k` is `Spec.map` of `PowerSeries.evalNegHom`. -/
theorem formalDiskNegHom_eq (k : Type u) [Field k] :
    formalDiskNegHom k =
      Spec.map (CommRingCat.ofHom
        (PowerSeries.evalNegHom : PowerSeries k →+* PowerSeries k)) := rfl

/-- Negation of the formal coordinate commutes with the structure morphism to
`Spec k`. -/
theorem formalDiskNeg_w (k : Type u) [Field k] :
    formalDiskNegHom k ≫ (formalDisk k).hom = (formalDisk k).hom := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext a n
  cases n <;> simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_C]

/-- The automorphism `-1` of the formal disk over `Spec k`. -/
def formalDiskNeg (k : Type u) [Field k] : formalDisk k ⟶ formalDisk k :=
  Over.homMk (formalDiskNegHom k) (formalDiskNeg_w k)

/-- The underlying scheme map of `formalDiskNeg k` is `formalDiskNegHom k`. -/
theorem formalDiskNeg_left (k : Type u) [Field k] :
    (formalDiskNeg k).left = formalDiskNegHom k := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Negation on the formal disk followed by its coordinate-induced map to the quotient
equals the map induced by the negative coordinate. -/
theorem formalDiskNeg_comp (k : Type u) [Field k] [NeZero (2 : k)] :
    (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map (formalDiskNeg k) ≫
      fromDisk k =
      fromDiskNeg k := by
  have hc : (formalDiskNeg k).left.appTop (formalDiskCoord k) = -formalDiskCoord k := by
    change (Spec.map (CommRingCat.ofHom
      (PowerSeries.evalNegHom : PowerSeries k →+* PowerSeries k))).appTop
        ((Scheme.ΓSpecIso _).inv PowerSeries.X) = _
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    change (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).inv
      (PowerSeries.evalNegHom (PowerSeries.X : PowerSeries k)) = _
    rw [PowerSeries.evalNegHom_X, map_neg]
    rfl
  have h : formalDiskNeg k ≫ toCover k = toCoverNeg k := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (Over.w _).trans (Over.w _).symm
    · intro i
      change (formalDiskNeg k).left.appTop
          ((AffineSpace.homOfVector _ _).appTop (AffineSpace.coord (base k) i)) =
        (toCover k).left.appTop
          ((AffineSpace.negLeft _ _).appTop (AffineSpace.coord (base k) i))
      rw [AffineSpace.homOfVector_appTop_coord]
      change _ = (toCover k).left.appTop
        ((AffineSpace.homOfVector _ _).appTop (AffineSpace.coord (base k) i))
      rw [AffineSpace.homOfVector_appTop_coord, map_neg]
      change _ = -((AffineSpace.homOfVector _ _).appTop (AffineSpace.coord (base k) i))
      rw [AffineSpace.homOfVector_appTop_coord]
      exact hc
  rw [fromDisk, ← Category.assoc, ← Functor.map_comp, h]
  rfl

/-- The involution quotient sheaf admits a representable étale locally-surjective atlas
from a reduced scheme. -/
theorem isReduced_sheafOfPoints (k : Type u) [Field k] [NeZero (2 : k)] :
    ∃ (U : Over (base k))
      (p : (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.obj U ⟶
        sheafOfPoints k),
      (MorphismProperty.over (@Etale)).relative uliftYoneda.{u + 1} p.hom ∧
        Presheaf.IsLocallySurjective (Scheme.etaleTopology.over (base k)) p.hom ∧
          AlgebraicGeometry.IsReduced U.left := by
  refine ⟨cover k, atlas k, (sheafOfPoints_spec k).1, (sheafOfPoints_spec k).2.1, ?_⟩
  change AlgebraicGeometry.IsReduced (AffineSpaceOverField k 1)
  infer_instance

/-- The formal disk, as an algebraic space, is reduced. -/
instance instIsReduced_formalDisk (k : Type u) [Field k] :
    IsReduced (ofOver (formalDisk k)) := by
  haveI : AlgebraicGeometry.IsReduced (formalDisk k).left := by
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (PowerSeries k)))
    infer_instance
  infer_instance

/-- The formal disk, as an algebraic space, is quasi-separated. -/
instance instIsQuasiSeparated_formalDisk (k : Type u) [Field k] :
    IsQuasiSeparated (ofOver (formalDisk k)) := by
  haveI : AlgebraicGeometry.IsSeparated (formalDisk k).hom := by
    change AlgebraicGeometry.IsSeparated (Spec.map _)
    infer_instance
  infer_instance

/-- The pre-relation on `Y` with source `R = Y`, first projection `t = -1`, and
second projection `s = 1`. -/
def involutionPreRelation (k : Type u) [Field k] :
    Scheme.PreRelation (formalDisk k) :=
  Scheme.PreRelation.ofHom (prod.lift (formalDiskNeg k) (𝟙 (formalDisk k)))

/-- The defining map of `involutionPreRelation k` is the pair `(-1, 1)`. -/
theorem involutionPreRelation_hom (k : Type u) [Field k] :
    (involutionPreRelation k).hom =
      prod.lift (formalDiskNeg k) (𝟙 (formalDisk k)) := rfl

/-- The first projection of `involutionPreRelation k` is `-1`. -/
theorem involutionPreRelation_t (k : Type u) [Field k] :
    (involutionPreRelation k).t = formalDiskNeg k := by
  exact prod.lift_fst _ _

/-- The second projection of `involutionPreRelation k` is the identity. -/
theorem involutionPreRelation_s (k : Type u) [Field k] :
    (involutionPreRelation k).s = 𝟙 (formalDisk k) := by
  exact prod.lift_snd _ _

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate and negative-coordinate maps from the formal disk to the involution
quotient agree after pullback along every field-valued point. -/
@[stacks 048Z]
theorem eq_on_fieldValuedPoints (k : Type u) [Field k] [NeZero (2 : k)]
    (K : Type u) [Field K] (σ : Spec (.of K) ⟶ base k)
    (p : Over.mk σ ⟶ formalDisk k) :
    (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map p ≫ fromDisk k =
      (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map p ≫
        fromDiskNeg k := by
  let J := Scheme.fppfTopology.over (base k)
  let F := J.uliftYoneda.{u + 1}
  let a : Over.mk σ ⟶ cover k := p ≫ toCover k
  let c := a.left.appTop (coord k)
  have hq : F.map a ≫ atlas k = F.map (a ≫ involution k) ≫ atlas k := by
    by_cases hc : c = 0
    · have ha : a = a ≫ involution k := by
        apply Over.OverMorphism.ext
        apply AffineSpace.hom_ext
        · exact (Over.w _).trans (Over.w _).symm
        · intro i
          change a.left.appTop (AffineSpace.coord (base k) i) =
            a.left.appTop ((AffineSpace.negLeft _ _).appTop (AffineSpace.coord (base k) i))
          rw [AffineSpace.negLeft, AffineSpace.homOfVector_appTop_coord]
          change _ = a.left.appTop.hom (-AffineSpace.coord (base k) i)
          rw [map_neg]
          have hi : i = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
          subst i
          change c = -c
          rw [hc, neg_zero]
      exact congrArg (fun f ↦ F.map f ≫ atlas k) ha
    · let e := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
      have hK : e c ≠ 0 := by
        intro hz
        apply hc
        exact e.injective (hz.trans (map_zero e).symm)
      have hu : IsUnit c := by
        simpa using
          (isUnit_iff_ne_zero.mpr hK).map e.symm.toMonoidHom
      have htop : a.left ⁻¹ᵁ puncturedOpen k = ⊤ := by
        change a.left ⁻¹ᵁ ((cover k).left.basicOpen (coord k)) = _
        rw [Scheme.preimage_basicOpen_top]
        exact Scheme.basicOpen_of_isUnit _ hu
      have hrange : Set.range a.left ⊆ Set.range (puncturedOpen k).ι := by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨x, rfl⟩
        change x ∈ a.left ⁻¹ᵁ puncturedOpen k
        rw [htop]
        trivial
      let l := AlgebraicGeometry.IsOpenImmersion.lift (puncturedOpen k).ι a.left hrange
      have hl : l ≫ (puncturedOpen k).ι = a.left :=
        AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hrange
      let b : Over.mk σ ⟶ puncturedOver k := Over.homMk l (by
        change l ≫ ((puncturedOpen k).ι ≫ (cover k).hom) = σ
        rw [← Category.assoc, hl]
        exact Over.w a)
      have hb : b ≫ puncturedι k = a := by
        apply Over.OverMorphism.ext
        exact hl
      have hrel : F.map (puncturedι k) ≫ atlas k =
          F.map (puncturedι k ≫ involution k) ≫ atlas k := by
        apply J.uliftYonedaEquiv.injective
        change (atlas k).hom.app (Opposite.op (puncturedOver k))
            (ULift.up (puncturedι k)) =
          (atlas k).hom.app (Opposite.op (puncturedOver k))
            (ULift.up (puncturedι k ≫ involution k))
        refine ((preRelation k).quotientMap_app J (puncturedι k)).trans ?_
        refine Eq.trans ?_ ((preRelation k).quotientMap_app J
          (puncturedι k ≫ involution k)).symm
        unfold Scheme.PreRelation.quotientClass
        apply congrArg ((CategoryTheory.toSheafify J
          ((preRelation k).quotientPresheaf ⋙ CategoryTheory.uliftFunctor.{u + 1, u})).app
            (Opposite.op (puncturedOver k)))
        apply congrArg ULift.up
        exact Quot.sound ⟨Sigma.ι (relationComponent k) true,
          preRelation_t_true k, preRelation_s_true k⟩
      calc
        F.map a ≫ atlas k = F.map b ≫ (F.map (puncturedι k) ≫ atlas k) := by
          rw [← CategoryTheory.Functor.map_comp_assoc, hb]
        _ = F.map b ≫ (F.map (puncturedι k ≫ involution k) ≫ atlas k) := by
          rw [hrel]
        _ = F.map (a ≫ involution k) ≫ atlas k := by
          rw [← CategoryTheory.Functor.map_comp_assoc, ← Category.assoc, hb]
  simpa only [a, fromDisk, fromDiskNeg, toCoverNeg,
    CategoryTheory.Functor.map_comp, Category.assoc] using hq

/-- The coordinate-induced map pulls back the affine coordinate to the formal coordinate. -/
theorem toCover_appTop_coord (k : Type u) [Field k] :
    (toCover k).left.appTop (coord k) = formalDiskCoord k := by
  exact AffineSpace.homOfVector_appTop_coord _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The negative-coordinate map pulls back the affine coordinate to the negative formal coordinate. -/
theorem toCoverNeg_appTop_coord (k : Type u) [Field k] :
    (toCoverNeg k).left.appTop (coord k) = -formalDiskCoord k := by
  change (toCover k).left.appTop
    ((AffineSpace.negLeft _ _).appTop
      (AffineSpace.coord (base k) (ULift.up (0 : Fin 1)))) = _
  rw [AffineSpace.negLeft, AffineSpace.homOfVector_appTop_coord, map_neg]
  change -(toCover k).left.appTop (coord k) = _
  rw [toCover_appTop_coord]

set_option backward.isDefEq.respectTransparency false in
/-- The formal coordinate is not a unit, since its constant coefficient vanishes. -/
theorem formalDiskCoord_not_isUnit (k : Type u) [Field k] :
    ¬ IsUnit (formalDiskCoord k) := by
  intro h
  have h' := (h.map (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).hom.hom).map
    (PowerSeries.constantCoeff : PowerSeries k →+* k)
  change IsUnit (PowerSeries.constantCoeff
    ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).inv PowerSeries.X))) at h'
  rw [Iso.inv_hom_id_apply, PowerSeries.constantCoeff_X] at h'
  exact not_isUnit_zero h'

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate and negative-coordinate maps to the affine line are distinct. -/
theorem toCover_ne_toCoverNeg (k : Type u) [Field k] [NeZero (2 : k)] :
    toCover k ≠ toCoverNeg k := by
  intro h
  have hc := congrArg (fun f : formalDisk k ⟶ cover k ↦ f.left.appTop (coord k)) h
  rw [toCover_appTop_coord, toCoverNeg_appTop_coord] at hc
  have hx := congrArg (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).hom hc
  change (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).inv PowerSeries.X) =
    (Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).hom
      (-((Scheme.ΓSpecIso (CommRingCat.of (PowerSeries k))).inv PowerSeries.X)) at hx
  rw [map_neg, Iso.inv_hom_id_apply] at hx
  have hcoeff := congrArg (PowerSeries.coeff 1) hx
  have h1 : (1 : k) = -1 := by simpa [formalDiskCoord] using hcoeff
  exact NeZero.ne (2 : k) (by simpa only [one_add_one_eq_two] using
    (eq_neg_iff_add_eq_zero.mp h1))

set_option backward.isDefEq.respectTransparency false in
/-- A map from a preconnected scheme to the relation factors through one of its two summands. -/
theorem exists_relationComponent_factorization (k : Type u) [Field k]
    {Y : Over (base k)} [PreconnectedSpace Y.left] (r : Y ⟶ relationOver k) :
    ∃ (i : relationIndex) (b : Y ⟶ relationComponent k i),
      b ≫ Sigma.ι (relationComponent k) i = r := by
  let A := fun i : relationIndex ↦ (relationComponent k i).left
  let e := (asIso (sigmaComparison (Over.forget (base k)) (relationComponent k))).symm
  let g : Y.left ⟶ ∐ A := r.left ≫ e.hom
  haveI (i : relationIndex) : AlgebraicGeometry.IsOpenImmersion (Sigma.ι A i) := by
    change AlgebraicGeometry.IsOpenImmersion ((sigmaOpenCover A).f i)
    infer_instance
  let U := g ⁻¹ᵁ (Sigma.ι A false).opensRange
  let V := g ⁻¹ᵁ (Sigma.ι A true).opensRange
  have hcov : Set.univ ⊆ (U : Set Y.left) ∪ (V : Set Y.left) := by
    intro x _
    obtain ⟨y, hy⟩ := (sigmaOpenCover A).covers (g x)
    have hex : ∃ (i : relationIndex) (y : A i), Sigma.ι A i y = g x :=
      ⟨(sigmaOpenCover A).idx (g x), y, hy⟩
    obtain ⟨i, y, hy⟩ := hex
    cases i with
    | false => exact Or.inl ⟨y, hy⟩
    | true => exact Or.inr ⟨y, hy⟩
  have hdisj : Disjoint (U : Set Y.left) (V : Set Y.left) := by
    apply Set.disjoint_left.mpr
    intro x hxU hxV
    exact eq_bot_iff.mp
      (disjoint_iff.mp (disjoint_opensRange_sigmaι A false true Bool.false_ne_true))
      ⟨hxU, hxV⟩
  have hrange : ∃ i : relationIndex, Set.range g ⊆ Set.range (Sigma.ι A i) := by
    rcases isPreconnected_univ.subset_or_subset U.isOpen V.isOpen hdisj hcov with hU | hV
    · exact ⟨false, fun _ ⟨x, hx⟩ ↦ hx ▸ hU (Set.mem_univ x)⟩
    · exact ⟨true, fun _ ⟨x, hx⟩ ↦ hx ▸ hV (Set.mem_univ x)⟩
  obtain ⟨i, hi⟩ := hrange
  let l := AlgebraicGeometry.IsOpenImmersion.lift (Sigma.ι A i) g hi
  have hl : l ≫ Sigma.ι A i = g := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hi
  have hι : (Sigma.ι (relationComponent k) i).left ≫ e.hom = Sigma.ι A i :=
    map_ι_comp_inv_sigmaComparison (Over.forget (base k)) (relationComponent k) i
  have hleft : l ≫ (Sigma.ι (relationComponent k) i).left = r.left := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, hι, hl]
  let b : Y ⟶ relationComponent k i := Over.homMk l (by
    rw [← Over.w (Sigma.ι (relationComponent k) i), ← Category.assoc, hleft]
    exact Over.w r)
  exact ⟨i, b, Over.OverMorphism.ext hleft⟩

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate and negative-coordinate maps from the formal disk to the involution
quotient are unequal. -/
@[stacks 048Z]
theorem fromDisk_ne_fromDiskNeg (k : Type u) [Field k] [NeZero (2 : k)] :
    fromDisk k ≠ fromDiskNeg k := by
  intro h
  let J := Scheme.fppfTopology.over (base k)
  let F := J.uliftYoneda.{u + 1}
  letI : IsEquivalenceRelation (preRelation k).t (preRelation k).s :=
    Scheme.PreRelation.IsEtaleEquivalenceRelation.isEquivalenceRelation (P := preRelation k)
  have hkp := (preRelation k).isKernelPair_quotientMap
  let l := hkp.lift (F.map (toCover k)) (F.map (toCoverNeg k)) h
  let r : formalDisk k ⟶ relationOver k := F.preimage l
  have ht : r ≫ (preRelation k).t = toCover k := by
    apply F.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact hkp.lift_fst _ _ h
  have hs : r ≫ (preRelation k).s = toCoverNeg k := by
    apply F.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    exact hkp.lift_snd _ _ h
  haveI : ConnectedSpace (formalDisk k).left := by
    change ConnectedSpace (PrimeSpectrum (PowerSeries k))
    exact IrreducibleSpace.connectedSpace _
  obtain ⟨i, b, hb⟩ := exists_relationComponent_factorization k r
  cases i with
  | false =>
    change formalDisk k ⟶ cover k at b
    have ht' : b = toCover k := by
      have ht' : b ≫ 𝟙 (cover k) = toCover k := by
        simpa only [← hb, Category.assoc, preRelation_t_false] using ht
      exact (Category.comp_id b).symm.trans ht'
    have hs' : b = toCoverNeg k := by
      have hs' : b ≫ 𝟙 (cover k) = toCoverNeg k := by
        simpa only [← hb, Category.assoc, preRelation_s_false] using hs
      exact (Category.comp_id b).symm.trans hs'
    exact toCover_ne_toCoverNeg k (ht'.symm.trans hs')
  | true =>
    have ht' : b ≫ puncturedι k = toCover k := by
      simpa only [← hb, Category.assoc, preRelation_t_true] using ht
    have htop : (formalDisk k).left.basicOpen (formalDiskCoord k) = ⊤ := by
      rw [← toCover_appTop_coord, ← Scheme.preimage_basicOpen_top]
      change (toCover k).left ⁻¹ᵁ puncturedOpen k = ⊤
      rw [← ht']
      ext x
      constructor
      · intro _; trivial
      · intro _
        exact (b.left x).property
    apply formalDiskCoord_not_isUnit k
    apply RingedSpace.isUnit_of_isUnit_germ (formalDisk k).left.toRingedSpace ⊤
    intro x hx
    apply (Scheme.mem_basicOpen_top _ _ _).mp
    rw [htop]
    trivial

/-- Every geometric point of the formal disk equalizes the identity and negation
after postcomposition with the coordinate-induced map to the involution quotient. -/
@[stacks 048Z]
theorem eq_on_geometricPoints (k : Type u) [Field k] [NeZero (2 : k)]
    (K : Type u) [Field K] [IsAlgClosed K] (σ : Spec (.of K) ⟶ base k)
    (p : Over.mk σ ⟶ formalDisk k) :
    (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map
        (p ≫ (involutionPreRelation k).s) ≫ fromDisk k =
      (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map
        (p ≫ (involutionPreRelation k).t) ≫ fromDisk k := by
  rw [involutionPreRelation_s, involutionPreRelation_t, Category.comp_id,
    Functor.map_comp, Category.assoc, formalDiskNeg_comp]
  exact eq_on_fieldValuedPoints k K σ p

/-- The identity and negation on the formal disk induce unequal morphisms after
postcomposition with the coordinate-induced map to the involution quotient. -/
@[stacks 048Z]
theorem not_t_fromDisk_eq_s_fromDisk (k : Type u) [Field k] [NeZero (2 : k)] :
    (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map
        (involutionPreRelation k).t ≫ fromDisk k ≠
      (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map
        (involutionPreRelation k).s ≫ fromDisk k := by
  rw [involutionPreRelation_t, involutionPreRelation_s]
  change (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map
      (formalDiskNeg k) ≫ fromDisk k ≠
    (Scheme.fppfTopology.over (base k)).uliftYoneda.{u + 1}.map
      (𝟙 (formalDisk k)) ≫ fromDisk k
  rw [CategoryTheory.Functor.map_id, Category.id_comp, formalDiskNeg_comp]
  exact Ne.symm (fromDisk_ne_fromDiskNeg k)

end AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution
