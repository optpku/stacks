module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# The affine representative of a general thickening

The underlying scheme is `Spec Γ(Y, O_Y)`. Its structure morphism to an
arbitrary base is recovered from the inverse of the absolute affinization map,
not by choosing a scheme from a representability assertion.

The general case uses surjective integral affine descent (Stacks, 05ZK,
05ZR and Limits of Spaces, Proposition `affine`), not a finite order hypothesis.
The named invertibility obligations below are still proof debts.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsScheme.ThickeningAffine

/-- The absolute affinization map of a thickening of an affine scheme is invertible.
This is the general, locally nilpotent case of affine descent; no uniform
nilpotence exponent or condition on the base is imposed. -/
theorem toSpecA_isIso {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] : IsIso (toSpecA Y) := by
  sorry

/-- The inverse is taken only for the specified canonical absolute affinization map. -/
def absoluteInverse {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] :
    ofOver (overSpecZ (Spec (globalSectionsRing Y))) ⟶
      extendBase (specULiftZIsTerminal.from S) Y := by
  letI := toSpecA_isIso T j
  exact inv (toSpecA Y)

/-- Evaluate the inverse on the identity of the spectrum. The coproduct index
is exactly the structural map to `S`, and the second component is its `Y`-point. -/
def spectrumPoint {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] :
    (extendBasePresheaf (specULiftZIsTerminal.from S) Y.functorOfPoints).obj
      (op (overSpecZ (Spec (globalSectionsRing Y)))) :=
  (absoluteInverse T j).app _ (𝟙 _)

/-- The actual affine scheme over `S`, with underlying scheme `Spec Γ(Y, O_Y)`. -/
def representative {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] : Over S :=
  Over.mk (spectrumPoint T j).1.left

@[simp]
theorem representative_left {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] :
    (representative T j).left = Spec (globalSectionsRing Y) := rfl

instance representative_isAffine {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] :
    AlgebraicGeometry.IsAffine (representative T j).left := by
  change AlgebraicGeometry.IsAffine (Spec (globalSectionsRing Y))
  infer_instance

/-- The comparison to `Y` is the Yoneda morphism of the recovered spectrum point. -/
def fromRepresentative {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] : ofOver (representative T j) ⟶ Y :=
  yonedaEquiv.symm (spectrumPoint T j).2

/-- The relative comparison recovered from the absolute inverse is invertible. -/
theorem fromRepresentative_isIso {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] : IsIso (fromRepresentative T j) := by
  sorry

/-- The other direction of comparison is the unique inverse of the specified map. -/
def toRepresentative {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] : Y ⟶ ofOver (representative T j) := by
  letI := fromRepresentative_isIso T j
  exact inv (fromRepresentative T j)

@[simp]
theorem from_to {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] :
    fromRepresentative T j ≫ toRepresentative T j = 𝟙 _ := by
  letI := fromRepresentative_isIso T j
  exact (asIso (fromRepresentative T j)).hom_inv_id

@[simp]
theorem to_from {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] :
    toRepresentative T j ≫ fromRepresentative T j = 𝟙 _ := by
  letI := fromRepresentative_isIso T j
  exact (asIso (fromRepresentative T j)).inv_hom_id

/-- The induced morphism of schemes over `S`, recovered by Yoneda full faithfulness. -/
def immersion {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] : T ⟶ representative T j :=
  ofOverPreimage (j ≫ toRepresentative T j)

/-- The comparison recovers the original thickening map. -/
theorem immersion_comp {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] :
    ofOverMap (immersion T j) ≫ fromRepresentative T j = j := by
  rw [immersion, ofOverMap_preimage, Category.assoc, to_from, Category.comp_id]

/-- The induced scheme morphism is a general thickening. -/
theorem immersion_isThickening {S : Scheme.{u}} (T : Over S)
    [AlgebraicGeometry.IsAffine T.left] {Y : AlgebraicSpace S}
    (j : ofOver T ⟶ Y) [IsThickening j] :
    AlgebraicGeometry.IsThickening (immersion T j).left := by
  let e : yoneda.obj (representative T j) ≅ Y.functorOfPoints :=
    { hom := fromRepresentative T j
      inv := toRepresentative T j
      hom_inv_id := from_to T j
      inv_hom_id := to_from T j }
  letI := e.isIso_hom
  have sq : CategoryTheory.IsPullback (𝟙 (yoneda.obj T))
      (yoneda.map (immersion T j)) j e.hom :=
    CategoryTheory.IsPullback.of_horiz_isIso
      ⟨by
        ext V x
        exact congrArg (fun f : ofOver T ⟶ Y => f.app V x) (immersion_comp T j).symm⟩
  have hc : AlgebraicGeometry.IsClosedImmersion (immersion T j).left :=
    (IsClosedImmersion.presheaf (f := j)).property
      (fromRepresentative T j) (𝟙 _) (immersion T j) sq
  have hs : AlgebraicGeometry.Surjective (immersion T j).left :=
    (ofOver_presheaf_surjective_of_map (Surjective.spec j)).property
      (fromRepresentative T j) (𝟙 _) (immersion T j) sq
  exact { toIsClosedImmersion := hc, toSurjective := hs }

end AlgebraicGeometry.AlgebraicSpace.IsScheme.ThickeningAffine
