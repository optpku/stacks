module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.FinitePresentation
import Mathlib.Tactic.FinCases
public import ReasLib.AlgebraicGeometry.Scheme.DescentData.Effectivity
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.AffineSpace
public import ReasLib.CategoryTheory.Limits.ChosenPullback.Canonical
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent.Quotient

/-!
# Doubled-origin base change and non-effective descent

This module records the finite étale base change of the quadratic quotient along `U → S`,
its identification with affine line with doubled origin, the scalar extension to `k'`, and
the non-effective descent datum for schemes along `{Spec(k') → Spec(k)}`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.DescentData

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent

/-- Comparison from relative affine 1-space over `k'` to `Spec(k'[x])`. -/
@[expose] def affineLineHom (k' : Type u) [Field k'] :
    DoubledOrigin.affineSpace k' 1 ⟶ Spec (CommRingCat.of (Polynomial k')) :=
  (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
    Spec.map (CommRingCat.ofHom (Polynomial.toMvPolynomial (ULift.up (0 : Fin 1))).toRingHom)

/-- `affineLineHom` is the composite of `coordinateModelIso` with `Spec` of `toMvPolynomial`. -/
theorem affineLineHom_eq (k' : Type u) [Field k'] :
    affineLineHom k' =
      (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
        Spec.map
          (CommRingCat.ofHom (Polynomial.toMvPolynomial (ULift.up (0 : Fin 1))).toRingHom) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from relative affine 1-space to `Spec(k'[x])` is an isomorphism. -/
theorem isIso_affineLineHom (k' : Type u) [Field k'] : IsIso (affineLineHom k') := by
  have h : (Polynomial.toMvPolynomial (ULift.up (0 : Fin 1))).toRingHom =
      (MvPolynomial.uniqueAlgEquiv k' (ULift.{u} (Fin 1))).symm.toRingEquiv.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [MvPolynomial.uniqueAlgEquiv]
    · simp [MvPolynomial.uniqueAlgEquiv] <;> exact Subsingleton.elim _ _
  unfold affineLineHom
  rw [h]
  change IsIso ((PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
    Spec.map (MvPolynomial.uniqueAlgEquiv k' (ULift.{u} (Fin 1))).symm.toRingEquiv.toCommRingCatIso.hom)
  infer_instance

/-- Affine 1-space with doubled origin, as a scheme over `U = Spec(k'[x])`. -/
@[expose] def doubledOriginOver (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Over (cover k k').left :=
  Over.mk (DoubledOrigin.fold k' 1 ≫ affineLineHom k')

/-- The structure morphism of `doubledOriginOver` is the fold followed by `affineLineHom`. -/
theorem doubledOriginOver_hom (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (doubledOriginOver k k').hom = DoubledOrigin.fold k' 1 ≫ affineLineHom k' := rfl

/-- The base change of `X` along `U → S`, as an fppf sheaf on schemes over `U`. -/
@[expose] def baseChangeSheaf (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Sheaf (Scheme.fppfTopology.over (cover k k').left) (Type (u + 1)) :=
  ((Over.map (cover k k').hom).sheafPushforwardContinuous (Type (u + 1))
      (Scheme.fppfTopology.over (cover k k').left) (Scheme.fppfTopology.over (base k))).obj
    (sheafOfPoints k k' hdeg)

/-- `baseChangeSheaf` is the sheaf pushforward of `sheafOfPoints` along `Over.map (U → S)`. -/
theorem baseChangeSheaf_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    baseChangeSheaf k k' hdeg =
      ((Over.map (cover k k').hom).sheafPushforwardContinuous (Type (u + 1))
          (Scheme.fppfTopology.over (cover k k').left) (Scheme.fppfTopology.over (base k))).obj
        (sheafOfPoints k k' hdeg) := rfl

/-- After base change along `U → S`, the quotient becomes the affine line with `0` doubled. -/
theorem iso_doubledOrigin (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Nonempty
      (baseChangeSheaf k k' hdeg ≅
        (Scheme.fppfTopology.over (cover k k').left).uliftYoneda.{u + 1}.obj
          (doubledOriginOver k k')) :=
  sorry

/-- The ground scheme `Spec(k)`. -/
abbrev ground (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of k)

/-- The ground scheme is the spectrum of `k`. -/
theorem ground_eq (k : Type u) [Field k] : ground k = Spec (CommRingCat.of k) := rfl

/-- The covering morphism `Spec(k') → Spec(k)`. -/
@[expose] def groundCover (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Spec (CommRingCat.of k') ⟶ ground k :=
  Spec.map (CommRingCat.ofHom (algebraMap k k'))

/-- The covering morphism is `Spec` of the algebra map. -/
theorem groundCover_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    groundCover k k' = Spec.map (CommRingCat.ofHom (algebraMap k k')) := rfl

/-- `Spec(k') → Spec(k)` is étale. -/
theorem etale_groundCover (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    Etale (groundCover k k') := by
  letI : FiniteDimensional k k' := FiniteDimensional.of_finrank_eq_succ hdeg
  letI : Algebra.FormallyEtale k k' := Algebra.FormallyEtale.of_isSeparable k k'
  letI : Algebra.FinitePresentation k k' := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra.Etale k k' := ⟨inferInstance, inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)

/-- `Spec(k') → Spec(k)` is finite. -/
theorem isFinite_groundCover (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    IsFinite (groundCover k k') := by
  letI : FiniteDimensional k k' := FiniteDimensional.of_finrank_eq_succ hdeg
  exact IsFinite.SpecMap_iff _ |>.mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- `Spec(k') → Spec(k)` is surjective. -/
theorem surjective_groundCover (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    Surjective (groundCover k k') := by
  exact inferInstanceAs (Surjective (Spec.map (CommRingCat.ofHom (algebraMap k k'))))

/-- Affine 1-space with doubled origin, as a scheme over `Spec(k')`. -/
@[expose] def descentObject (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Over (Spec (CommRingCat.of k')) :=
  Over.mk (DoubledOrigin.fold k' 1 ≫ PuncturedAffineSpace.toBase (ULift.{u} (Fin 1)) k')

/-- The structure morphism of `descentObject` is the fold to affine 1-space over `k'`. -/
theorem descentObject_hom (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (descentObject k k').hom =
      DoubledOrigin.fold k' 1 ≫ PuncturedAffineSpace.toBase (ULift.{u} (Fin 1)) k' :=
  rfl

/-- The chosen self-overlap `Spec(k') ×_k Spec(k')` of the covering morphism. -/
private def groundOverlap (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    ChosenPullback (groundCover k k') (groundCover k k') :=
  ChosenPullback.ofHasPullback (groundCover k k') (groundCover k k')

/-- `groundOverlap` is the canonical pullback of `groundCover` with itself. -/
private theorem groundOverlap_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    groundOverlap k k' = ChosenPullback.ofHasPullback (groundCover k k') (groundCover k k') :=
  rfl

/-- The two projections of `groundOverlap` agree after composing with `groundCover`. -/
private theorem identityComponent_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    𝟙 (Spec (CommRingCat.of k')) ≫ groundCover k k' =
      𝟙 (Spec (CommRingCat.of k')) ≫ groundCover k k' := rfl

/-- The identity component of `Spec(k') ×_k Spec(k')`, as the diagonal. -/
private def identityComponent (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    Spec (CommRingCat.of k') ⟶ (groundOverlap k k').pullback :=
  pullback.lift (𝟙 _) (𝟙 _) (identityComponent_w k k')

/-- The identity component projects to the identity on each factor. -/
private theorem identityComponent_fst (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    identityComponent k k' ≫ (groundOverlap k k').p₁ = 𝟙 _ := by
  exact pullback.lift_fst _ _ _

/-- The identity component projects to the identity on the second factor. -/
private theorem identityComponent_snd (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    identityComponent k k' ≫ (groundOverlap k k').p₂ = 𝟙 _ := by
  exact pullback.lift_snd _ _ _

/-- The automorphism of `Spec(k')` induced by `galConj`. -/
@[expose] def galBaseAut (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Spec (CommRingCat.of k') ⟶ Spec (CommRingCat.of k') :=
  Spec.map (CommRingCat.ofHom (galConj k k' hdeg).toRingHom)

/-- `galBaseAut` is `Spec` of `galConj`. -/
theorem galBaseAut_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galBaseAut k k' hdeg = Spec.map (CommRingCat.ofHom (galConj k k' hdeg).toRingHom) := rfl

/-- The graph of `galConj` lies over `Spec(k)`. -/
private theorem galComponent_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    𝟙 (Spec (CommRingCat.of k')) ≫ groundCover k k' =
      galBaseAut k k' hdeg ≫ groundCover k k' := by
  rw [Category.id_comp]
  unfold galBaseAut groundCover
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  exact ((galConj k k' hdeg).commutes a).symm

/-- The non-identity component of `Spec(k') ×_k Spec(k')`, as the graph of `galConj`. -/
private def galComponent (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Spec (CommRingCat.of k') ⟶ (groundOverlap k k').pullback :=
  pullback.lift (𝟙 _) (galBaseAut k k' hdeg) (galComponent_w k k' hdeg)

/-- The non-identity component projects to the identity on the first factor. -/
private theorem galComponent_fst (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galComponent k k' hdeg ≫ (groundOverlap k k').p₁ = 𝟙 _ := by
  exact pullback.lift_fst _ _ _

/-- The non-identity component projects to `galBaseAut` on the second factor. -/
private theorem galComponent_snd (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galComponent k k' hdeg ≫ (groundOverlap k k').p₂ = galBaseAut k k' hdeg := by
  exact pullback.lift_snd _ _ _

/-- The chosen triple overlap of `groundCover` with itself. -/
private def groundTripleMiddle (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    ChosenPullback (groundOverlap k k').p₂ (groundOverlap k k').p₁ :=
  ChosenPullback.ofHasPullback (groundOverlap k k').p₂ (groundOverlap k k').p₁

/-- The first wide projection from the triple overlap. -/
private def groundTripleFirst (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').pullback ⟶ Spec (CommRingCat.of k') :=
  (groundTripleMiddle k k').p₁ ≫ (groundOverlap k k').p₁

/-- The third wide projection from the triple overlap. -/
private def groundTripleThird (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').pullback ⟶ Spec (CommRingCat.of k') :=
  (groundTripleMiddle k k').p₂ ≫ (groundOverlap k k').p₂

/-- The first and third triple-overlap projections agree over `Spec(k)`. -/
private theorem groundTripleLift_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    groundTripleFirst k k' ≫ groundCover k k' =
      groundTripleThird k k' ≫ groundCover k k' := by
  unfold groundTripleFirst groundTripleThird
  simp only [Category.assoc]
  rw [(groundOverlap k k').condition,
    ← Category.assoc, (groundTripleMiddle k k').condition, Category.assoc,
    (groundOverlap k k').condition]

/-- The map from the triple overlap to the pairwise overlap. -/
private def groundTripleLift (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').pullback ⟶ (groundOverlap k k').pullback :=
  (groundOverlap k k').isPullback.lift (groundTripleFirst k k') (groundTripleThird k k')
    (groundTripleLift_w k k')

/-- The triple-to-pair map has the prescribed first projection. -/
private theorem groundTripleLift_p₁ (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    groundTripleLift k k' ≫ (groundOverlap k k').p₁ = groundTripleFirst k k' := by
  exact (groundOverlap k k').isPullback.lift_fst _ _ _

/-- The triple-to-pair map has the prescribed second projection. -/
private theorem groundTripleLift_p₂ (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    groundTripleLift k k' ≫ (groundOverlap k k').p₂ = groundTripleThird k k' := by
  exact (groundOverlap k k').isPullback.lift_snd _ _ _

/-- The triple-to-pair map is compatible with the common map to `Spec(k)`. -/
private theorem groundTripleLift_p (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    groundTripleLift k k' ≫ (groundOverlap k k').p =
      groundTripleFirst k k' ≫ groundCover k k' := by
  rw [← (groundOverlap k k').hp₁, ← Category.assoc, groundTripleLift_p₁]

/-- The first displayed projection of the triple overlap is the chosen one. -/
private theorem groundTriple_hp₁ (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').p₁ ≫ (groundOverlap k k').p₁ = groundTripleFirst k k' := rfl

/-- The third displayed projection of the triple overlap is the chosen one. -/
private theorem groundTriple_hp₃ (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTripleMiddle k k').p₂ ≫ (groundOverlap k k').p₂ = groundTripleThird k k' := rfl

/-- The chosen triple overlap of the singleton covering family. -/
private def groundTriple (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    ChosenPullback₃ (groundOverlap k k') (groundOverlap k k') (groundOverlap k k') where
  chosenPullback := groundTripleMiddle k k'
  p := groundTripleFirst k k' ≫ groundCover k k'
  p₁ := groundTripleFirst k k'
  p₃ := groundTripleThird k k'
  l :=
    { f := groundTripleLift k k'
      f_p₁ := groundTripleLift_p₁ k k'
      f_p₂ := groundTripleLift_p₂ k k'
      f_p := groundTripleLift_p k k' }
  hp₁ := groundTriple_hp₁ k k'
  hp₃ := groundTriple_hp₃ k k'

/-- `groundTriple` is assembled from the canonical middle pullback of `groundOverlap`. -/
private theorem groundTriple_chosenPullback (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    (groundTriple k k').chosenPullback = groundTripleMiddle k k' := rfl

/-- The Galois action on affine 1-space over `k'`, covering `galBaseAut`. -/
@[expose] def galActAffineLine (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    DoubledOrigin.affineSpace k' 1 ⟶ DoubledOrigin.affineSpace k' 1 :=
  (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (galConj k k' hdeg).toRingHom)) ≫
      (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').inv

/-- `galActAffineLine` is conjugation of `MvPolynomial.map galConj` by `coordinateModelIso`. -/
theorem galActAffineLine_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galActAffineLine k k' hdeg =
      (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').hom ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (galConj k k' hdeg).toRingHom)) ≫
          (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').inv := rfl

private theorem galActAffineLine_preimage_puncturedOpen (k k' : Type u) [Field k] [Field k']
    [Algebra k k'] [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    galActAffineLine k k' hdeg ⁻¹ᵁ PuncturedAffineSpace.puncturedOpen (ULift.{u} (Fin 1)) k' =
      PuncturedAffineSpace.puncturedOpen (ULift.{u} (Fin 1)) k' := by
  have hinv : (PuncturedAffineSpace.coordinateModelIso (ULift.{u} (Fin 1)) k').inv ⁻¹ᵁ
      PuncturedAffineSpace.puncturedOpen (ULift.{u} (Fin 1)) k' =
        PuncturedAffineSpace.coordinatePuncturedOpen (ULift.{u} (Fin 1)) k' := by
    rw [← PuncturedAffineSpace.coordinateModelIso.preimage_puncturedOpen,
      ← Scheme.Hom.comp_preimage, Iso.inv_hom_id]
    rfl
  have hmap : Spec.map (CommRingCat.ofHom (MvPolynomial.map (galConj k k' hdeg).toRingHom)) ⁻¹ᵁ
      PuncturedAffineSpace.coordinatePuncturedOpen (ULift.{u} (Fin 1)) k' =
        PuncturedAffineSpace.coordinatePuncturedOpen (ULift.{u} (Fin 1)) k' := by
    simp only [PuncturedAffineSpace.coordinatePuncturedOpen, Scheme.Hom.preimage_iSup]
    apply iSup_congr
    intro i
    rw [SpecMap_preimage_basicOpen]
    simp [PuncturedAffineSpace.coordinate]
  unfold galActAffineLine
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, hinv, hmap,
    PuncturedAffineSpace.coordinateModelIso.preimage_puncturedOpen]

private theorem galActAffineLine_toBase (k k' : Type u) [Field k] [Field k']
    [Algebra k k'] [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    galActAffineLine k k' hdeg ≫ PuncturedAffineSpace.toBase (ULift.{u} (Fin 1)) k' =
      PuncturedAffineSpace.toBase (ULift.{u} (Fin 1)) k' ≫ galBaseAut k k' hdeg := by
  rw [galActAffineLine, ← PuncturedAffineSpace.coordinateModelIso.hom_toBase]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [PuncturedAffineSpace.coordinateSpectrumToBase, galBaseAut, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  simp

/-- Compatibility of the Galois origin-swap on the punctured overlap. -/
private theorem galActSwap_compatible (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    (PuncturedAffineSpace.puncturedOpen (ULift.{u} (Fin 1)) k').ι ≫
        galActAffineLine k k' hdeg ≫ DoubledOrigin.chartMap k' 1 (1 - 0) =
      (PuncturedAffineSpace.puncturedOpen (ULift.{u} (Fin 1)) k').ι ≫
        galActAffineLine k k' hdeg ≫ DoubledOrigin.chartMap k' 1 (1 - 1) := by
  let U := PuncturedAffineSpace.puncturedOpen (ULift.{u} (Fin 1)) k'
  have hU : U ≤ galActAffineLine k k' hdeg ⁻¹ᵁ U :=
    (galActAffineLine_preimage_puncturedOpen k k' hdeg).symm.le
  let g := (galActAffineLine k k' hdeg).resLE U U hU
  have hg : g ≫ U.ι = U.ι ≫ galActAffineLine k k' hdeg :=
    Scheme.Hom.resLE_comp_ι _ _
  change U.ι ≫ galActAffineLine k k' hdeg ≫ Scheme.DoubleAlong.chartMap U 1 =
    U.ι ≫ galActAffineLine k k' hdeg ≫ Scheme.DoubleAlong.chartMap U 0
  rw [← Category.assoc, ← Category.assoc, ← hg]
  simpa only [Category.assoc, Scheme.DoubleAlong.overlapMap] using
    congrArg (fun f ↦ g ≫ f) (Scheme.DoubleAlong.overlapMap_eq_secondChart U).symm

/-- The Galois origin-swap of affine 1-space with doubled origin: apply `galConj` and swap the
two origins. -/
def galActSwap (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    DoubledOrigin.scheme k' 1 ⟶ DoubledOrigin.scheme k' 1 :=
  Scheme.DoubleAlong.desc (PuncturedAffineSpace.puncturedOpen (ULift.{u} (Fin 1)) k')
    (fun i ↦ galActAffineLine k k' hdeg ≫ DoubledOrigin.chartMap k' 1 (1 - i))
    (galActSwap_compatible k k' hdeg)

/-- `galActSwap` restricts to Galois action followed by the opposite chart. -/
theorem galActSwap_chartMap (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) (i : Fin 2) :
    DoubledOrigin.chartMap k' 1 i ≫ galActSwap k k' hdeg =
      galActAffineLine k k' hdeg ≫ DoubledOrigin.chartMap k' 1 (1 - i) := by
  unfold galActSwap
  exact Scheme.DoubleAlong.chartMap_desc _ _ _ i

/-- The identity-component section of the `p₁`-pullback of the descent object. -/
private theorem identitySection_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    𝟙 (DoubledOrigin.scheme k' 1) ≫ (descentObject k k').hom =
      ((descentObject k k').hom ≫ identityComponent k k') ≫ (groundOverlap k k').p₁ := by
  rw [Category.id_comp, Category.assoc, identityComponent_fst, Category.comp_id]

/-- The identity-component open of the `p₁`-pullback of the descent object. -/
private def identitySection (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    DoubledOrigin.scheme k' 1 ⟶
      ((Over.pullback (groundOverlap k k').p₁).obj (descentObject k k')).left :=
  pullback.lift (𝟙 _) ((descentObject k k').hom ≫ identityComponent k k')
    (identitySection_w k k')

@[reassoc (attr := simp)]
private theorem identitySection_fst (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    identitySection k k' ≫ pullback.fst (descentObject k k').hom (groundOverlap k k').p₁ =
      𝟙 (DoubledOrigin.scheme k' 1) := by
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem identitySection_snd (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    identitySection k k' ≫ pullback.snd (descentObject k k').hom (groundOverlap k k').p₁ =
      (descentObject k k').hom ≫ identityComponent k k' := by
  exact pullback.lift_snd _ _ _

/-- The identity-component section of the `p₂`-pullback of the descent object. -/
private theorem identityToCodomain_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    𝟙 (DoubledOrigin.scheme k' 1) ≫ (descentObject k k').hom =
      ((descentObject k k').hom ≫ identityComponent k k') ≫ (groundOverlap k k').p₂ := by
  rw [Category.id_comp, Category.assoc, identityComponent_snd, Category.comp_id]

/-- The identity comparison on the identity component. -/
private def identityToCodomain (k k' : Type u) [Field k] [Field k'] [Algebra k k'] :
    DoubledOrigin.scheme k' 1 ⟶
      ((Over.pullback (groundOverlap k k').p₂).obj (descentObject k k')).left :=
  pullback.lift (𝟙 _) ((descentObject k k').hom ≫ identityComponent k k')
    (identityToCodomain_w k k')

/-- The non-identity-component section of the `p₁`-pullback of the descent object. -/
private theorem galSection_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    𝟙 (DoubledOrigin.scheme k' 1) ≫ (descentObject k k').hom =
      ((descentObject k k').hom ≫ galComponent k k' hdeg) ≫ (groundOverlap k k').p₁ := by
  rw [Category.id_comp, Category.assoc, galComponent_fst, Category.comp_id]

/-- The non-identity-component open of the `p₁`-pullback of the descent object. -/
private def galSection (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    DoubledOrigin.scheme k' 1 ⟶
      ((Over.pullback (groundOverlap k k').p₁).obj (descentObject k k')).left :=
  pullback.lift (𝟙 _) ((descentObject k k').hom ≫ galComponent k k' hdeg) (galSection_w k k' hdeg)

@[reassoc (attr := simp)]
private theorem galSection_fst (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galSection k k' hdeg ≫ pullback.fst (descentObject k k').hom (groundOverlap k k').p₁ =
      𝟙 (DoubledOrigin.scheme k' 1) := by
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem galSection_snd (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galSection k k' hdeg ≫ pullback.snd (descentObject k k').hom (groundOverlap k k').p₁ =
      (descentObject k k').hom ≫ galComponent k k' hdeg := by
  exact pullback.lift_snd _ _ _

/-- The origin-swapping Galois comparison covers `galBaseAut`. -/
private theorem galToCodomain_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    galActSwap k k' hdeg ≫ (descentObject k k').hom =
      ((descentObject k k').hom ≫ galComponent k k' hdeg) ≫ (groundOverlap k k').p₂ := by
  rw [Category.assoc, galComponent_snd]
  apply Scheme.DoubleAlong.hom_ext (PuncturedAffineSpace.puncturedOpen (ULift.{u} (Fin 1)) k')
  intro i
  change DoubledOrigin.chartMap k' 1 i ≫
      galActSwap k k' hdeg ≫ DoubledOrigin.fold k' 1 ≫
        PuncturedAffineSpace.toBase (ULift.{u} (Fin 1)) k' =
    DoubledOrigin.chartMap k' 1 i ≫ DoubledOrigin.fold k' 1 ≫
      PuncturedAffineSpace.toBase (ULift.{u} (Fin 1)) k' ≫ galBaseAut k k' hdeg
  simp only [← Category.assoc, galActSwap_chartMap]
  simpa only [Category.assoc, Scheme.DoubleAlong.chartMap_fold_assoc, Category.id_comp] using
    galActAffineLine_toBase k k' hdeg

/-- The origin-swapping comparison on the non-identity component. -/
private def galToCodomain (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    DoubledOrigin.scheme k' 1 ⟶
      ((Over.pullback (groundOverlap k k').p₂).obj (descentObject k k')).left :=
  pullback.lift (galActSwap k k' hdeg) ((descentObject k k').hom ≫ galComponent k k' hdeg)
    (galToCodomain_w k k' hdeg)

private theorem fieldHom_eq_or_gal (k k' L : Type u) [Field k] [Field k'] [Field L]
    [Algebra k k'] [IsGalois k k'] (hdeg : Module.finrank k k' = 2)
    (φ ψ : k' →+* L) (h : φ.comp (algebraMap k k') = ψ.comp (algebraMap k k')) :
    ψ = φ ∨ ψ = φ.comp (galConj k k' hdeg).toRingHom := by
  letI : Algebra k L := (φ.comp (algebraMap k k')).toAlgebra
  letI : Algebra k' L := φ.toAlgebra
  letI : IsScalarTower k k' L := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let ψ' : k' →ₐ[k] L := { ψ with commutes' := fun a ↦ (RingHom.congr_fun h a).symm }
  let σ : Gal(k'/k) := Normal.algHomEquivAut k L k' ψ'
  have hσ : ψ = φ.comp σ.toRingHom := by
    exact congrArg AlgHom.toRingHom ((Normal.algHomEquivAut k L k').symm_apply_apply ψ').symm
  rcases eq_one_or_galConj k k' hdeg σ with h₁ | h₁
  · left
    ext a
    have ha := RingHom.congr_fun hσ a
    change ψ a = φ (σ a) at ha
    simpa only [h₁, AlgEquiv.one_apply] using ha
  · right
    simpa [h₁] using hσ

private theorem specHom_eq_or_gal (k k' L : Type u) [Field k] [Field k'] [Field L]
    [Algebra k k'] [IsGalois k k'] (hdeg : Module.finrank k k' = 2)
    (f g : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k'))
    (h : f ≫ groundCover k k' = g ≫ groundCover k k') :
    g = f ∨ g = f ≫ galBaseAut k k' hdeg := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective g
  have h' : CommRingCat.ofHom (algebraMap k k') ≫ φ =
      CommRingCat.ofHom (algebraMap k k') ≫ ψ := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, groundCover] using h
  rcases fieldHom_eq_or_gal k k' L hdeg φ.hom ψ.hom
      (congrArg CommRingCat.Hom.hom h') with he | he
  · left
    exact congrArg Spec.map (CommRingCat.hom_ext he)
  · right
    rw [galBaseAut, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext he)

set_option backward.isDefEq.respectTransparency false in
/-- The two components cover the `p₁`-pullback of the descent object. -/
private theorem descentComparisonCover_covers (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2)
    (x : ((Over.pullback (groundOverlap k k').p₁).obj (descentObject k k')).left) :
    ∃ j : Fin 2,
      ∃ y,
        (if j = 0 then identitySection k k' else galSection k k' hdeg) y = x := by
  let P := ((Over.pullback (groundOverlap k k').p₁).obj (descentObject k k')).left
  let z := P.fromSpecResidueField x
  let a := z ≫ pullback.fst (descentObject k k').hom (groundOverlap k k').p₁
  let b := z ≫ pullback.snd (descentObject k k').hom (groundOverlap k k').p₁
  have hab : a ≫ (descentObject k k').hom = b ≫ (groundOverlap k k').p₁ := by
    dsimp [a, b]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
  have hbase : (a ≫ (descentObject k k').hom) ≫ groundCover k k' =
      (b ≫ (groundOverlap k k').p₂) ≫ groundCover k k' := by
    rw [hab, Category.assoc, (groundOverlap k k').condition, ← Category.assoc]
  rcases specHom_eq_or_gal k k' (P.residueField x) hdeg
      (a ≫ (descentObject k k').hom) (b ≫ (groundOverlap k k').p₂) hbase with h | h
  · have hb : b = a ≫ (descentObject k k').hom ≫ identityComponent k k' := by
      apply (groundOverlap k k').isPullback.hom_ext
      · simpa only [Category.assoc, identityComponent_fst, Category.comp_id] using hab.symm
      · simpa only [Category.assoc, identityComponent_snd, Category.comp_id] using h
    have hz : a ≫ identitySection k k' = z := by
      apply pullback.hom_ext
      · simp only [Category.assoc, identitySection_fst]
        rfl
      · simpa only [Category.assoc, identitySection_snd] using hb.symm
    refine ⟨0, a (IsLocalRing.closedPoint (P.residueField x)), ?_⟩
    change identitySection k k' (a (IsLocalRing.closedPoint (P.residueField x))) = x
    exact (congrArg (fun f ↦ f (IsLocalRing.closedPoint (P.residueField x))) hz).trans
      (Scheme.fromSpecResidueField_apply (X := P) x _)
  · have hb : b = a ≫ (descentObject k k').hom ≫ galComponent k k' hdeg := by
      apply (groundOverlap k k').isPullback.hom_ext
      · simpa only [Category.assoc, galComponent_fst, Category.comp_id] using hab.symm
      · simpa only [Category.assoc, galComponent_snd] using h
    have hz : a ≫ galSection k k' hdeg = z := by
      apply pullback.hom_ext
      · simp only [Category.assoc, galSection_fst]
        rfl
      · simpa only [Category.assoc, galSection_snd] using hb.symm
    refine ⟨1, a (IsLocalRing.closedPoint (P.residueField x)), ?_⟩
    change galSection k k' hdeg (a (IsLocalRing.closedPoint (P.residueField x))) = x
    exact (congrArg (fun f ↦ f (IsLocalRing.closedPoint (P.residueField x))) hz).trans
      (Scheme.fromSpecResidueField_apply (X := P) x _)

set_option backward.isDefEq.respectTransparency false in
/-- Each component inclusion of the comparison cover is an open immersion. -/
private theorem descentComparisonCover_isOpenImmersion (k k' : Type u) [Field k] [Field k']
    [Algebra k k'] [IsGalois k k'] (hdeg : Module.finrank k k' = 2) (j : Fin 2) :
    IsOpenImmersion (if j = 0 then identitySection k k' else galSection k k' hdeg) := by
  letI : Etale (groundCover k k') := etale_groundCover k k' hdeg
  letI : MorphismProperty.HasOfPostcompProperty @IsOpenImmersion @Etale := by
    apply (MorphismProperty.hasOfPostcompProperty_iff_le_diagonal
      (P := @IsOpenImmersion)).mpr
    intro X Y f hf
    letI := hf
    exact inferInstanceAs (IsOpenImmersion (pullback.diagonal f))
  apply MorphismProperty.of_postcomp @IsOpenImmersion (W' := @Etale)
    (if j = 0 then identitySection k k' else galSection k k' hdeg)
    (pullback.fst (descentObject k k').hom (groundOverlap k k').p₁)
    (inferInstanceAs (Etale (pullback.fst (descentObject k k').hom
      (pullback.fst (groundCover k k') (groundCover k k')))))
  split_ifs
  · rw [identitySection_fst]
    infer_instance
  · rw [galSection_fst]
    infer_instance

/-- The open cover of the `p₁`-pullback by the identity and `galConj` components. -/
private def descentComparisonCover (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Scheme.OpenCover ((Over.pullback (groundOverlap k k').p₁).obj (descentObject k k')).left :=
  Scheme.Cover.mkOfCovers (Fin 2) (fun _ ↦ DoubledOrigin.scheme k' 1)
    (fun j ↦ if j = 0 then identitySection k k' else galSection k k' hdeg)
    (descentComparisonCover_covers k k' hdeg)
    (descentComparisonCover_isOpenImmersion k k' hdeg)

/-- The local comparison maps on the two components of `descentComparisonCover`. -/
private def descentComparisonOnCover (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) (j : Fin 2) :
    DoubledOrigin.scheme k' 1 ⟶
      ((Over.pullback (groundOverlap k k').p₂).obj (descentObject k k')).left :=
  if j = 0 then identityToCodomain k k' else galToCodomain k k' hdeg

private theorem isEmpty_of_galBaseAut_comp_eq (k k' : Type u) [Field k] [Field k']
    [Algebra k k'] [IsGalois k k'] (hdeg : Module.finrank k k' = 2)
    {T : Scheme.{u}} (f : T ⟶ Spec (CommRingCat.of k'))
    (hf : f ≫ galBaseAut k k' hdeg = f) : IsEmpty T := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (T.fromSpecResidueField x ≫ f)
  have h : CommRingCat.ofHom (galConj k k' hdeg).toRingHom ≫ φ = φ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, Category.assoc]
    exact congrArg (fun g ↦ T.fromSpecResidueField x ≫ g) hf
  apply galConj_ne_one k k' hdeg
  apply AlgEquiv.ext
  intro a
  change galConj k k' hdeg a = a
  apply φ.hom.injective
  exact congrArg (fun g : CommRingCat.of k' ⟶ T.residueField x ↦ g a) h

set_option backward.isDefEq.respectTransparency false in
private theorem isEmpty_pullback_identitySection_galSection (k k' : Type u) [Field k] [Field k']
    [Algebra k k'] [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    IsEmpty (pullback (C := Scheme.{u}) (identitySection k k') (galSection k k' hdeg)) := by
  have hfst := congrArg (fun f ↦ f ≫
      pullback.fst (descentObject k k').hom (groundOverlap k k').p₁)
    (pullback.condition (f := identitySection k k') (g := galSection k k' hdeg))
  have hsame : pullback.fst (identitySection k k') (galSection k k' hdeg) =
      pullback.snd (identitySection k k') (galSection k k' hdeg) := by
    simpa only [Category.assoc, identitySection_fst, galSection_fst,
      Category.comp_id] using hfst
  have hsnd := congrArg (fun f ↦ f ≫
      pullback.snd (descentObject k k').hom (groundOverlap k k').p₁ ≫ (groundOverlap k k').p₂)
    (pullback.condition (f := identitySection k k') (g := galSection k k' hdeg))
  apply isEmpty_of_galBaseAut_comp_eq k k' hdeg
    (pullback.snd (identitySection k k') (galSection k k' hdeg) ≫ (descentObject k k').hom)
  have h : pullback.fst (identitySection k k') (galSection k k' hdeg) ≫
        (descentObject k k').hom =
      pullback.snd (identitySection k k') (galSection k k' hdeg) ≫
        (descentObject k k').hom ≫ galBaseAut k k' hdeg := by
    simpa only [Category.assoc, identitySection_snd_assoc, galSection_snd_assoc,
      identityComponent_snd, galComponent_snd, Category.comp_id] using hsnd
  rw [hsame] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The local comparison maps agree on overlaps. -/
private theorem descentComparisonOnCover_compat (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    ∀ j ℓ,
      pullback.fst ((descentComparisonCover k k' hdeg).f j)
          ((descentComparisonCover k k' hdeg).f ℓ) ≫
        descentComparisonOnCover k k' hdeg j =
      pullback.snd ((descentComparisonCover k k' hdeg).f j)
          ((descentComparisonCover k k' hdeg).f ℓ) ≫
        descentComparisonOnCover k k' hdeg ℓ := by
  letI : IsOpenImmersion (identitySection k k') := by
    simpa using descentComparisonCover_isOpenImmersion k k' hdeg (0 : Fin 2)
  letI : IsOpenImmersion (galSection k k' hdeg) := by
    simpa using descentComparisonCover_isOpenImmersion k k' hdeg (1 : Fin 2)
  letI := isEmpty_pullback_identitySection_galSection k k' hdeg
  intro j ℓ
  change Fin 2 at j ℓ
  fin_cases j <;> fin_cases ℓ
  · change pullback.fst (identitySection k k') (identitySection k k') ≫ identityToCodomain k k' =
      pullback.snd (identitySection k k') (identitySection k k') ≫ identityToCodomain k k'
    exact congrArg (fun f ↦ f ≫ identityToCodomain k k')
      ((cancel_mono (identitySection k k')).mp pullback.condition)
  · change pullback.fst (identitySection k k') (galSection k k' hdeg) ≫ identityToCodomain k k' =
      pullback.snd (identitySection k k') (galSection k k' hdeg) ≫ galToCodomain k k' hdeg
    exact isInitialOfIsEmpty.hom_ext _ _
  · change pullback.fst (galSection k k' hdeg) (identitySection k k') ≫ galToCodomain k k' hdeg =
      pullback.snd (galSection k k' hdeg) (identitySection k k') ≫ identityToCodomain k k'
    letI : IsEmpty (pullback (C := Scheme.{u}) (galSection k k' hdeg) (identitySection k k')) :=
      (pullbackSymmetry (galSection k k' hdeg) (identitySection k k')).hom.base.hom.1.isEmpty
    exact isInitialOfIsEmpty.hom_ext _ _
  · change pullback.fst (galSection k k' hdeg) (galSection k k' hdeg) ≫ galToCodomain k k' hdeg =
      pullback.snd (galSection k k' hdeg) (galSection k k' hdeg) ≫ galToCodomain k k' hdeg
    exact congrArg (fun f ↦ f ≫ galToCodomain k k' hdeg)
      ((cancel_mono (galSection k k' hdeg)).mp pullback.condition)

/-- The underlying scheme morphism of the pairwise descent comparison. -/
private def descentComparisonLeft (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    ((Over.pullback (groundOverlap k k').p₁).obj (descentObject k k')).left ⟶
      ((Over.pullback (groundOverlap k k').p₂).obj (descentObject k k')).left :=
  Scheme.Cover.glueMorphisms (descentComparisonCover k k' hdeg)
    (descentComparisonOnCover k k' hdeg) (descentComparisonOnCover_compat k k' hdeg)

/-- The glued comparison is a morphism over the overlap. -/
private theorem descentComparison_w (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    descentComparisonLeft k k' hdeg ≫
        ((Over.pullback (groundOverlap k k').p₂).obj (descentObject k k')).hom =
      ((Over.pullback (groundOverlap k k').p₁).obj (descentObject k k')).hom := by
  apply (descentComparisonCover k k' hdeg).hom_ext
  intro j
  change Fin 2 at j
  rw [← Category.assoc]
  change ((descentComparisonCover k k' hdeg).f j ≫
    (descentComparisonCover k k' hdeg).glueMorphisms
      (descentComparisonOnCover k k' hdeg) (descentComparisonOnCover_compat k k' hdeg)) ≫ _ = _
  rw [Scheme.Cover.ι_glueMorphisms]
  change (if j = 0 then identityToCodomain k k' else galToCodomain k k' hdeg) ≫
      pullback.snd (descentObject k k').hom (groundOverlap k k').p₂ =
    (if j = 0 then identitySection k k' else galSection k k' hdeg) ≫
      pullback.snd (descentObject k k').hom (groundOverlap k k').p₁
  split_ifs
  · calc
      _ = (descentObject k k').hom ≫ identityComponent k k' := pullback.lift_snd _ _ _
      _ = _ := (identitySection_snd k k').symm
  · calc
      _ = (descentObject k k').hom ≫ galComponent k k' hdeg := pullback.lift_snd _ _ _
      _ = _ := (galSection_snd k k' hdeg).symm

/-- Pairwise comparison of the doubled-origin object over `Spec(k') ×_k Spec(k')`: identity on
the identity component, and the Galois origin-swap on the non-identity component. -/
def descentComparison (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    (Over.pullback (pullback.fst (groundCover k k') (groundCover k k'))).obj (descentObject k k') ⟶
      (Over.pullback (pullback.snd (groundCover k k') (groundCover k k'))).obj (descentObject k k') :=
  Over.homMk (descentComparisonLeft k k' hdeg) (descentComparison_w k k' hdeg)

/-- The underlying scheme morphism of `descentComparison` is `descentComparisonLeft`. -/
private theorem descentComparison_left (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    (descentComparison k k' hdeg).left = descentComparisonLeft k k' hdeg := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackComparison_fst {X Y Z : Scheme.{u}}
    (f : Y ⟶ Z) (g : X ⟶ Y) (h : X ⟶ Z) (w : g ≫ f = h) (V : Over Z) :
    let e : (Over.pullback h).obj V ≅ (Over.pullback g).obj ((Over.pullback f).obj V) :=
      (Cat.Hom.toNatIso (Scheme.overPseudofunctor.mapComp'
      f.op.toLoc g.op.toLoc h.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, w]))).app V
    (e.hom.left ≫ pullback.fst (pullback.snd V.hom f) g ≫ pullback.fst V.hom f =
      pullback.fst V.hom h) ∧
    (e.inv.left ≫ pullback.fst V.hom h =
      pullback.fst (pullback.snd V.hom f) g ≫ pullback.fst V.hom f) := by
  subst h
  dsimp only
  change
    (((Over.pullbackComp g f).hom.app V).left ≫
        pullback.fst (pullback.snd V.hom f) g ≫ pullback.fst V.hom f =
      pullback.fst V.hom (g ≫ f)) ∧
    (((Over.pullbackComp g f).inv.app V).left ≫ pullback.fst V.hom (g ≫ f) =
      pullback.fst (pullback.snd V.hom f) g ≫ pullback.fst V.hom f)
  have hh : ((Over.pullbackComp g f).hom.app V).left ≫
        pullback.fst (pullback.snd V.hom f) g ≫ pullback.fst V.hom f =
      pullback.fst V.hom (g ≫ f) := by
    have t := conjugateEquiv_counit (Over.mapPullbackAdj (g ≫ f))
      ((Over.mapPullbackAdj g).comp (Over.mapPullbackAdj f))
      (Over.mapComp g f).symm.hom V
    have ht := congrArg (fun t ↦ t.left) t
    change ((Over.pullbackComp g f).hom.app V).left ≫
        (pullback.fst (pullback.snd V.hom f) g ≫ pullback.fst V.hom f) =
      𝟙 _ ≫ pullback.fst V.hom (g ≫ f) at ht
    simpa only [Category.id_comp] using ht
  refine ⟨hh, ?_⟩
  rw [← hh]
  simp only [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id_app, Over.id_left,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison restricts to the identity along the diagonal of the covering. -/
private theorem descentComparison_self (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) (i : PUnit.{1}) :
    Pseudofunctor.DescentData'.pullHom'
      (F := Scheme.overPseudofunctor)
      (X := fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k'))
      (f := fun _ ↦ groundCover k k') (sq := fun _ _ ↦ groundOverlap k k')
      (obj := fun _ ↦ descentObject k k') (obj' := fun _ ↦ descentObject k k')
      (fun _ _ ↦ descentComparison k k' hdeg) (i₁ := i) (i₂ := i)
      (groundCover k k') (𝟙 (Spec (CommRingCat.of k'))) (𝟙 _) = 𝟙 _ := by
  let V := descentObject k k'
  let d := identityComponent k k'
  let p₁ := (groundOverlap k k').p₁
  let p₂ := (groundOverlap k k').p₂
  have hd₁ : d ≫ p₁ = 𝟙 _ := identityComponent_fst k k'
  have hd₂ : d ≫ p₂ = 𝟙 _ := identityComponent_snd k k'
  let e₁ : (Over.pullback (𝟙 (Spec (CommRingCat.of k')))).obj V ≅
      (Over.pullback d).obj ((Over.pullback p₁).obj V) := (Cat.Hom.toNatIso (Scheme.overPseudofunctor.mapComp'
    p₁.op.toLoc d.op.toLoc (𝟙 (Spec (CommRingCat.of k'))).op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hd₁]))).app V
  let e₂ : (Over.pullback (𝟙 (Spec (CommRingCat.of k')))).obj V ≅
      (Over.pullback d).obj ((Over.pullback p₂).obj V) := (Cat.Hom.toNatIso (Scheme.overPseudofunctor.mapComp'
    p₂.op.toLoc d.op.toLoc (𝟙 (Spec (CommRingCat.of k'))).op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hd₂]))).app V
  have he₁ := (pullbackComparison_fst p₁ d (𝟙 _) hd₁ V).1
  have he₂ := (pullbackComparison_fst p₂ d (𝟙 _) hd₂ V).2
  have hsec : identitySection k k' ≫ pullback.fst V.hom p₁ = 𝟙 V.left :=
    identitySection_fst k k'
  have hs : e₁.hom.left ≫ pullback.fst (pullback.snd V.hom p₁) d =
      pullback.fst V.hom (𝟙 _) ≫ identitySection k k' := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, hsec, Category.comp_id] using he₁
    · calc
        _ = e₁.hom.left ≫ pullback.snd (pullback.snd V.hom p₁) d ≫ d := by
          rw [Category.assoc, pullback.condition]
        _ = pullback.snd V.hom (𝟙 _) ≫ d := by
          exact congrArg (fun f ↦ f ≫ d) (Over.w e₁.hom)
        _ = _ := by
          simp only [V, p₁, d, Category.assoc, identitySection_snd]
          rw [← Category.assoc, pullback.condition, Category.comp_id]
  have hrestrict : identitySection k k' ≫ (descentComparison k k' hdeg).left =
      identityToCodomain k k' := by
    change (descentComparisonCover k k' hdeg).f (0 : Fin 2) ≫
      (descentComparisonCover k k' hdeg).glueMorphisms
        (descentComparisonOnCover k k' hdeg) (descentComparisonOnCover_compat k k' hdeg) = _
    rw [Scheme.Cover.ι_glueMorphisms]
    rfl
  have hmap : ((Over.pullback d).map (descentComparison k k' hdeg)).left ≫
      pullback.fst (pullback.snd V.hom p₂) d =
        pullback.fst (pullback.snd V.hom p₁) d ≫ (descentComparison k k' hdeg).left := by
    exact pullback.lift_fst _ _ _
  have hcod : identityToCodomain k k' ≫ pullback.fst V.hom p₂ = 𝟙 V.left := by
    exact pullback.lift_fst _ _ _
  rw [Pseudofunctor.DescentData'.pullHom'_eq_pullHom _ _ _ _ d
    (hp₁ := hd₁) (hp₂ := hd₂)]
  apply Over.OverMorphism.ext
  apply (cancel_mono (pullback.fst V.hom (𝟙 _))).mp
  change (e₁.hom ≫ (Over.pullback d).map (descentComparison k k' hdeg) ≫ e₂.inv).left ≫
    pullback.fst V.hom (𝟙 _) = pullback.fst V.hom (𝟙 _)
  simp only [Over.comp_left, Category.assoc]
  rw [he₂, ← Category.assoc ((Over.pullback d).map (descentComparison k k' hdeg)).left, hmap]
  simp only [Category.assoc]
  rw [← Category.assoc e₁.hom.left, hs, Category.assoc,
    ← Category.assoc (identitySection k k'), hrestrict, hcod, Category.comp_id]

/-- The three pullbacks of the comparison satisfy the cocycle equation. -/
private theorem descentComparison_cocycle (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) (i j ℓ : PUnit.{1}) :
    Pseudofunctor.DescentData'.pullHom'
      (F := Scheme.overPseudofunctor)
      (X := fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k'))
      (f := fun _ ↦ groundCover k k') (sq := fun _ _ ↦ groundOverlap k k')
      (obj := fun _ ↦ descentObject k k') (obj' := fun _ ↦ descentObject k k')
      (fun _ _ ↦ descentComparison k k' hdeg) (i₁ := i) (i₂ := j)
      (groundTriple k k').p (groundTriple k k').p₁ (groundTriple k k').p₂ ≫
    Pseudofunctor.DescentData'.pullHom'
      (F := Scheme.overPseudofunctor)
      (X := fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k'))
      (f := fun _ ↦ groundCover k k') (sq := fun _ _ ↦ groundOverlap k k')
      (obj := fun _ ↦ descentObject k k') (obj' := fun _ ↦ descentObject k k')
      (fun _ _ ↦ descentComparison k k' hdeg) (i₁ := j) (i₂ := ℓ)
      (groundTriple k k').p (groundTriple k k').p₂ (groundTriple k k').p₃ =
    Pseudofunctor.DescentData'.pullHom'
      (F := Scheme.overPseudofunctor)
      (X := fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k'))
      (f := fun _ ↦ groundCover k k') (sq := fun _ _ ↦ groundOverlap k k')
      (obj := fun _ ↦ descentObject k k') (obj' := fun _ ↦ descentObject k k')
      (fun _ _ ↦ descentComparison k k' hdeg) (i₁ := i) (i₂ := ℓ)
      (groundTriple k k').p (groundTriple k k').p₁ (groundTriple k k').p₃ := sorry

/-- The chosen presentation of the non-effective descent datum along `{Spec(k') → Spec(k)}`. -/
private def descentDataChosen (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Chosen (fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k')) (fun _ ↦ groundCover k k')
      (fun _ _ ↦ groundOverlap k k') (fun _ _ _ ↦ groundTriple k k') where
  obj _ := descentObject k k'
  hom _ _ := descentComparison k k' hdeg
  pullHom'_hom_self := descentComparison_self k k' hdeg
  pullHom'_hom_comp := descentComparison_cocycle k k' hdeg

/-- The unique component of `descentDataChosen` is the doubled-origin scheme over `Spec(k')`. -/
private theorem descentDataChosen_obj (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) (i : PUnit.{1}) :
    (descentDataChosen k k' hdeg).obj i = descentObject k k' := rfl

/-- The descent datum for schemes along `{Spec(k') → Spec(k)}` with object the affine line
with `0` doubled and pairwise comparison the Galois origin-swap on the non-identity
component of `Spec(k') ×_k Spec(k')`. -/
def descentData (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    DescentData (fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k')) (fun _ ↦ groundCover k k') :=
  (Chosen.equivalence (fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k'))
      (fun _ ↦ groundCover k k') (fun _ _ ↦ groundOverlap k k')
      (fun _ _ _ ↦ groundTriple k k')).functor.obj
    (descentDataChosen k k' hdeg)

/-- `descentData` is the image of `descentDataChosen` under the chosen-to-canonical
equivalence. -/
private theorem descentData_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    descentData k k' hdeg =
      (Chosen.equivalence (fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k'))
          (fun _ ↦ groundCover k k') (fun _ _ ↦ groundOverlap k k')
          (fun _ _ _ ↦ groundTriple k k')).functor.obj
        (descentDataChosen k k' hdeg) := rfl

/-- The unique component of `descentData` is the doubled-origin scheme over `Spec(k')`. -/
theorem descentData_obj (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) (i : PUnit.{1}) :
    (descentData k k' hdeg).obj i = descentObject k k' := by
  unfold descentData
  exact Chosen.equivalence_functor_obj_obj _ _ _ _ _ i

/-- The descent datum along `{Spec(k') → Spec(k)}` is not effective. -/
theorem not_isEffective_descentData (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    ¬ (descentData k k' hdeg).IsEffective := sorry

/-- Non-effectivity means the datum is not isomorphic to the canonical pullback of any scheme
over `Spec(k)`. -/
theorem not_isEffective_descentData_iff (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    ¬ ∃ U : Over (ground k),
        Nonempty
          (ofObj (fun _ : PUnit.{1} ↦ Spec (CommRingCat.of k')) (fun _ ↦ groundCover k k') U ≅
            descentData k k' hdeg) := by
  exact fun h ↦ not_isEffective_descentData k k' hdeg
    ((Scheme.DescentData.isEffective_iff _).2 h)

/-- Viewing `X` over `Spec(k)` via `S → Spec(k)`. -/
@[expose] def toGround (k : Type u) [Field k] : base k ⟶ ground k :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

/-- The morphism `S → Spec(k)` is `Spec` of the constant-coefficient map. -/
theorem toGround_eq (k : Type u) [Field k] :
    toGround k = Spec.map (CommRingCat.ofHom Polynomial.C) := rfl

/-- The cover of the quotient has finite type over the ground field: its structure map
is locally of finite type and quasi-compact. Together with the étale, locally surjective
atlas, this is a finite-type atlas certificate for the quotient. -/
theorem finiteType_overGround (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    LocallyOfFiniteType ((cover k k').hom ≫ toGround k) ∧
      QuasiCompact ((cover k k').hom ≫ toGround k) := by
  letI : FiniteDimensional k k' := FiniteDimensional.of_finrank_eq_succ hdeg
  have hcomp : (cover k k').hom ≫ toGround k = toGround k' ≫ groundCover k k' := by
    change Spec.map (coverAlgebraMap k k') ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : k' →+* Polynomial k')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k'))
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    simp [coverAlgebraMap]
  letI : LocallyOfFiniteType (toGround k') :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  letI : IsFinite (groundCover k k') := isFinite_groundCover k k' hdeg
  constructor
  · rw [hcomp]
    exact MorphismProperty.comp_mem @LocallyOfFiniteType _ _ ‹_›
      (inferInstanceAs (LocallyOfFiniteType (groundCover k k')))
  · change QuasiCompact (Spec.map (coverAlgebraMap k k') ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
    infer_instance

/-- The quotient viewed as an fppf sheaf over the ground spectrum via the affine line. -/
@[expose] def sheafOverGround (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Sheaf (Scheme.fppfTopology.over (ground k)) (Type (u + 1)) :=
  ((Over.map (toGround k)).sheafPullback (Type (u + 1)) (Scheme.fppfTopology.over (base k))
      (Scheme.fppfTopology.over (ground k))).obj
    (sheafOfPoints k k' hdeg)

/-- `sheafOverGround` is `sheafOfPoints` extended along `S → Spec(k)`. -/
theorem sheafOverGround_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    sheafOverGround k k' hdeg =
      ((Over.map (toGround k)).sheafPullback (Type (u + 1)) (Scheme.fppfTopology.over (base k))
          (Scheme.fppfTopology.over (ground k))).obj
        (sheafOfPoints k k' hdeg) := rfl

/-- The scalar extension of `X` along `Spec(k') → Spec(k)`, as an fppf sheaf over `Spec(k')`. -/
@[expose] def scalarExtensionSheaf (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
    (hdeg : Module.finrank k k' = 2) :
    Sheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of k'))) (Type (u + 1)) :=
  ((Over.map (groundCover k k')).sheafPushforwardContinuous (Type (u + 1))
      (Scheme.fppfTopology.over (Spec (CommRingCat.of k')))
      (Scheme.fppfTopology.over (ground k))).obj
    (sheafOverGround k k' hdeg)

/-- `scalarExtensionSheaf` is the sheaf pushforward of `sheafOverGround` to `Spec(k')`. -/
theorem scalarExtensionSheaf_eq (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    scalarExtensionSheaf k k' hdeg =
      ((Over.map (groundCover k k')).sheafPushforwardContinuous (Type (u + 1))
          (Scheme.fppfTopology.over (Spec (CommRingCat.of k')))
          (Scheme.fppfTopology.over (ground k))).obj
        (sheafOverGround k k' hdeg) :=
  rfl

/-- After scalar extension to `k'`, the space becomes representable (a scheme). -/
theorem scalarExtension_isRepresentable (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    ∃ T : Over (Spec (CommRingCat.of k')),
      Nonempty
        (scalarExtensionSheaf k k' hdeg ≅
          (Scheme.fppfTopology.over (Spec (CommRingCat.of k'))).uliftYoneda.{u + 1}.obj T) :=
  sorry

/-- Viewed over `Spec(k)`, the space `X` is still not representable by a scheme. -/
theorem not_isRepresentable_overGround (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    [IsGalois k k'] (hdeg : Module.finrank k k' = 2) :
    ¬ ∃ T : Over (ground k),
        Nonempty
          (sheafOverGround k k' hdeg ≅
            (Scheme.fppfTopology.over (ground k)).uliftYoneda.{u + 1}.obj T) :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent
