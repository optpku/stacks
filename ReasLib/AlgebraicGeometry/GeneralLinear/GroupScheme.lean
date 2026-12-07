module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.RingTheory.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.GeneralLinear.Scheme

/-!
# The general linear group scheme

This module equips the determinant-localized general linear scheme with its canonical group
object structure, records the matrix-multiplication comultiplication on its coordinate ring, and
constructs its base changes.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open scoped AlgebraicGeometry CategoryTheory.MonObj TensorProduct CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.GeneralLinear

/-- The group of invertible matrices over the global sections of an object over `Spec(R)`. -/
def functorOfPointsObj {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (T : (Over (Spec (CommRingCat.of R)))ᵒᵖ) : GrpCat.{u} :=
  GrpCat.of (Matrix.GeneralLinearGroup I Γ((unop T).left, ⊤))

/-- The point-group map induced by pullback of global sections. -/
def functorOfPointsMap {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] {T T' : (Over (Spec (CommRingCat.of R)))ᵒᵖ}
    (f : T ⟶ T') : functorOfPointsObj I T ⟶ functorOfPointsObj I T' :=
  GrpCat.ofHom (Matrix.GeneralLinearGroup.map (Scheme.Γ.map f.unop.left.op).hom)

/-- Pullback of matrix-valued points preserves identity morphisms. -/
theorem functorOfPointsMap_id {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (T : (Over (Spec (CommRingCat.of R)))ᵒᵖ) :
    functorOfPointsMap I (𝟙 T) = 𝟙 (functorOfPointsObj I T) := by
  simp [functorOfPointsMap, functorOfPointsObj]

/-- Pullback of matrix-valued points preserves composition. -/
theorem functorOfPointsMap_comp {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] {T T' T'' : (Over (Spec (CommRingCat.of R)))ᵒᵖ}
    (f : T ⟶ T') (g : T' ⟶ T'') :
    functorOfPointsMap I (f ≫ g) = functorOfPointsMap I f ≫ functorOfPointsMap I g := by
  simp [functorOfPointsMap, functorOfPointsObj]

/-- The group-valued functor of invertible matrices over global sections. -/
def functorOfPoints (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] :
    (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ GrpCat.{u} where
  obj := functorOfPointsObj I
  map := functorOfPointsMap I
  map_id := functorOfPointsMap_id I
  map_comp := functorOfPointsMap_comp I

/-- The value of the matrix-valued functor on an object is its general linear group. -/
theorem functorOfPoints_obj (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (T : (Over (Spec (CommRingCat.of R)))ᵒᵖ) :
    (functorOfPoints R I).obj T =
      GrpCat.of (Matrix.GeneralLinearGroup I Γ((unop T).left, ⊤)) := rfl

/-- The matrix-valued functor acts by applying the induced map on global sections entrywise. -/
theorem functorOfPoints_map_apply (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] {T T' : (Over (Spec (CommRingCat.of R)))ᵒᵖ}
    (f : T ⟶ T') (M : Matrix.GeneralLinearGroup I Γ((unop T).left, ⊤)) :
    (functorOfPoints R I).map f M =
      Matrix.GeneralLinearGroup.map (Scheme.Γ.map f.unop.left.op).hom M := rfl

/-- The universal-matrix equivalence is natural under precomposition. -/
theorem functorOfPoints_homEquiv_comp {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I]
    {T T' : Over (Spec (CommRingCat.of R))} (f : T ⟶ T') (g : T' ⟶ schemeOver R I) :
    HomOver.equiv I T (f ≫ g) =
      (functorOfPoints R I ⋙ forget GrpCat).map f.op (HomOver.equiv I T' g) := by
  change HomOver.equiv I T (f ≫ g) =
    Matrix.GeneralLinearGroup.map (Scheme.Γ.map f.left.op).hom (HomOver.equiv I T' g)
  exact HomOver.matrixOfHom_comp I f g

/-- The general linear scheme represents the underlying set-valued matrix functor. -/
def functorOfPointsRepresentableBy (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] :
    (functorOfPoints R I ⋙ forget GrpCat).RepresentableBy (schemeOver R I) where
  homEquiv := HomOver.equiv I _
  homEquiv_comp := functorOfPoints_homEquiv_comp I

/-- The representing equivalence evaluates morphisms on the universal invertible matrix. -/
theorem functorOfPointsRepresentableBy_homEquiv (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (T : Over (Spec (CommRingCat.of R))) :
    (functorOfPointsRepresentableBy R I).homEquiv = HomOver.equiv I T := rfl

/-- The canonical group-object structure on the general linear scheme over `Spec(R)`. -/
noncomputable instance instGrpObjSchemeOver (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] : GrpObj (schemeOver R I) :=
  GrpObj.ofRepresentableBy (schemeOver R I) (functorOfPoints R I)
    (functorOfPointsRepresentableBy R I)

/-- The general linear group scheme over `Spec(R)`. -/
def groupScheme (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] : Grp (Over (Spec (CommRingCat.of R))) :=
  { X := schemeOver R I }

/-- The underlying object of the general linear group scheme is `schemeOver R I`. -/
theorem groupScheme_X (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] : (groupScheme R I).X = schemeOver R I := rfl

/-- The underlying scheme of the general linear group scheme is the determinant-localized
spectrum. -/
theorem groupScheme_left (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] :
    (groupScheme R I).X.left = Spec (CommRingCat.of (coordinateRing R I)) := rfl

namespace CoordinateRing

/-- The coordinate-ring comultiplication induced by multiplication of the two universal
invertible matrices. -/
def comul (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] :
    coordinateRing R I →ₐ[R] coordinateRing R I ⊗[R] coordinateRing R I :=
  algHomOfMatrix I
    (Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeLeft :
          coordinateRing R I →ₐ[R] coordinateRing R I ⊗[R] coordinateRing R I).toRingHom
        (universalMatrix R I) *
      Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeRight :
          coordinateRing R I →ₐ[R] coordinateRing R I ⊗[R] coordinateRing R I).toRingHom
        (universalMatrix R I))

/-- On matrix coordinates, comultiplication is the formula
`xᵢⱼ ↦ ∑ k, xᵢₖ ⊗ xₖⱼ`. -/
theorem comul_localizedCoordinate (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (i j : I) :
    comul R I (localizedCoordinate R I i j) =
      ∑ k, (Algebra.TensorProduct.includeLeft :
          coordinateRing R I →ₐ[R] coordinateRing R I ⊗[R] coordinateRing R I)
          (localizedCoordinate R I i k) *
        (Algebra.TensorProduct.includeRight :
          coordinateRing R I →ₐ[R] coordinateRing R I ⊗[R] coordinateRing R I)
          (localizedCoordinate R I k j) := by
  change (CoordinateRing.homOfMatrix I (algebraMap _ _)
      ((Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeLeft :
          coordinateRing R I →ₐ[R] coordinateRing R I ⊗[R] coordinateRing R I).toRingHom
        (universalMatrix R I)) *
      Matrix.GeneralLinearGroup.map
        (Algebra.TensorProduct.includeRight :
          coordinateRing R I →ₐ[R] coordinateRing R I ⊗[R] coordinateRing R I).toRingHom
        (universalMatrix R I))) (localizedCoordinate R I i j) = _
  rw [CoordinateRing.homOfMatrix_localizedCoordinate]
  rfl

end CoordinateRing

namespace HomOver

/-- Evaluation of the universal matrix respects multiplication of points. -/
theorem matrixOfHom_mul {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] {T : Over (Spec (CommRingCat.of R))}
    (f g : T ⟶ schemeOver R I) :
    matrixOfHom I (f * g) = matrixOfHom I f * matrixOfHom I g := by
  exact ((yonedaGrpObjIsoOfRepresentableBy (schemeOver R I) (functorOfPoints R I)
    (functorOfPointsRepresentableBy R I)).hom.app (op T)).hom.map_mul f g

/-- Entrywise, multiplication of points is ordinary matrix multiplication. -/
theorem matrixOfHom_mul_apply {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] {T : Over (Spec (CommRingCat.of R))}
    (f g : T ⟶ schemeOver R I) (i j : I) :
    matrixOfHom I (f * g) i j =
      ∑ k, matrixOfHom I f i k * matrixOfHom I g k j := by
  rw [matrixOfHom_mul]
  rfl

/-- Morphisms into the general linear scheme are multiplicatively equivalent to invertible
matrices over global sections. -/
def mulEquiv {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (T : Over (Spec (CommRingCat.of R))) :
    (T ⟶ schemeOver R I) ≃* Matrix.GeneralLinearGroup I Γ(T.left, ⊤) where
  toEquiv := equiv I T
  map_mul' := matrixOfHom_mul I

/-- The forward map of `mulEquiv` evaluates the universal invertible matrix. -/
theorem mulEquiv_apply {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (T : Over (Spec (CommRingCat.of R)))
    (f : T ⟶ schemeOver R I) : mulEquiv I T f = matrixOfHom I f := rfl

/-- The inverse of `mulEquiv` is the morphism classified by an invertible matrix. -/
theorem mulEquiv_symm_apply {R : Type u} [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] (T : Over (Spec (CommRingCat.of R)))
    (M : Matrix.GeneralLinearGroup I Γ(T.left, ⊤)) :
    (mulEquiv I T).symm M = ofMatrix I M := rfl

end HomOver

/-- The scheme morphism dual to comultiplication on the coordinate ring of the general linear
scheme. -/
noncomputable def specMapComul (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] :
    (schemeOver R I ⊗ schemeOver R I).left ⟶ (schemeOver R I).left :=
  (pullbackSpecIso R (coordinateRing R I) (coordinateRing R I)).hom ≫
    Spec.map (CommRingCat.ofHom (CoordinateRing.comul R I).toRingHom)

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Categorical multiplication on the general linear group scheme is dual to the displayed
coordinate-ring comultiplication. -/
theorem mul_eq_specMap_comul (R : Type u) [CommRing R] (I : Type u)
    [Fintype I] [DecidableEq I] :
    μ[schemeOver R I].left = specMapComul R I := by
  let A := coordinateRing R I
  let X := schemeOver R I
  let e := pullbackSpecIso R A A
  have hbase :
      CommRingCat.ofHom (algebraMap R A) ≫
          CommRingCat.ofHom (CoordinateRing.comul R I).toRingHom =
        CommRingCat.ofHom (algebraMap R (A ⊗[R] A)) := by
    ext r
    exact (CoordinateRing.comul R I).commutes r
  have hw : specMapComul R I ≫ X.hom = (X ⊗ X).hom := by
    change (e.hom ≫ Spec.map (CommRingCat.ofHom
      (CoordinateRing.comul R I).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R A)) = _
    rw [Category.assoc, ← Spec.map_comp, hbase]
    exact pullbackSpecIso_hom_base R A A
  let c : X ⊗ X ⟶ X := Over.homMk (specMapComul R I) hw
  let γ : CommRingCat.of (A ⊗[R] A) ⟶ Γ((X ⊗ X).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] A))).inv ≫ e.hom.appTop
  have hl :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toRingHom ≫ γ =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          (CartesianMonoidalCategory.fst X X).left.appTop := by
    change _ ≫ ((Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] A))).inv ≫ e.hom.appTop) = _
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun k : (X ⊗ X).left ⟶ X.left =>
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ k.appTop)
        (pullbackSpecIso_hom_fst R A A)
  have hr :
      CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom ≫ γ =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
          (CartesianMonoidalCategory.snd X X).left.appTop := by
    change _ ≫ ((Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] A))).inv ≫ e.hom.appTop) = _
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop]
    exact congrArg (fun k : (X ⊗ X).left ⟶ X.left =>
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ k.appTop)
        (pullbackSpecIso_hom_snd R A A)
  have heval {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ X) (i j : I) :
      HomOver.matrixOfHom I g i j =
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ g.left.appTop)
          (localizedCoordinate R I i j) := by
    rfl
  have hc : HomOver.matrixOfHom I c =
      HomOver.matrixOfHom I (CartesianMonoidalCategory.fst X X) *
        HomOver.matrixOfHom I (CartesianMonoidalCategory.snd X X) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change _ = ∑ k, HomOver.matrixOfHom I (CartesianMonoidalCategory.fst X X) i k *
      HomOver.matrixOfHom I (CartesianMonoidalCategory.snd X X) k j
    rw [heval]
    change ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (e.hom ≫ Spec.map (CommRingCat.ofHom
          (CoordinateRing.comul R I).toRingHom)).appTop)
          (localizedCoordinate R I i j) = _
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
    change γ ((CoordinateRing.comul R I) (localizedCoordinate R I i j)) = _
    rw [CoordinateRing.comul_localizedCoordinate]
    simp only [map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    · change (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A).toRingHom ≫ γ)
          (localizedCoordinate R I i k) = _
      rw [hl]
      exact (heval (CartesianMonoidalCategory.fst X X) i k).symm
    · change (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A).toRingHom ≫ γ)
          (localizedCoordinate R I k j) = _
      rw [hr]
      exact (heval (CartesianMonoidalCategory.snd X X) k j).symm
  have hm : μ[X] = c := by
    apply (HomOver.equiv I (X ⊗ X)).injective
    change HomOver.matrixOfHom I μ[X] = HomOver.matrixOfHom I c
    rw [MonObj.mul_eq_mul, HomOver.matrixOfHom_mul, hc]
  exact congrArg (fun k : X ⊗ X ⟶ X => k.left) hm

/-- Base change of the general linear group scheme along an explicit morphism. -/
def baseChange {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) (I : Type u) [Fintype I] [DecidableEq I] :
    Grp (Over S) :=
  (Over.pullback f).mapGrp.obj (groupScheme R I)

/-- The underlying object of `baseChange f I` is the canonical pullback of `schemeOver R I`. -/
theorem baseChange_X {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) (I : Type u) [Fintype I] [DecidableEq I] :
    (baseChange f I).X = (Over.pullback f).obj (schemeOver R I) := rfl

namespace BaseChange

/-- The pullback adjunction identifies points after base change with points over `Spec(R)`. -/
def pullbackHomEquiv {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) (I : Type u) [Fintype I] [DecidableEq I]
    (T : Over S) :
    (T ⟶ (baseChange f I).X) ≃
      ((Over.map f).obj T ⟶ (groupScheme R I).X) :=
  (Over.mapPullbackAdj f).homEquiv T (groupScheme R I).X |>.symm

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback-adjunction equivalence respects multiplication of points. -/
theorem pullbackHomEquiv_map_mul {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) (I : Type u) [Fintype I] [DecidableEq I]
    (T : Over S) (g h : T ⟶ (baseChange f I).X) :
    pullbackHomEquiv f I T (g * h) =
      pullbackHomEquiv f I T g * pullbackHomEquiv f I T h := by
  have hp (k : T ⟶ (baseChange f I).X) :
      (pullbackHomEquiv f I T k).left = k.left ≫ pullback.fst _ _ := by
    simp only [pullbackHomEquiv, Over.mapPullbackAdj,
      Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  apply Over.OverMorphism.ext
  rw [hp]
  change ((CartesianMonoidalCategory.lift g h).left ≫
      ((Functor.LaxMonoidal.μ (Over.pullback f) (schemeOver R I) (schemeOver R I)).left ≫
        ((Over.pullback f).map μ[schemeOver R I]).left)) ≫ pullback.fst _ _ =
    (CartesianMonoidalCategory.lift (pullbackHomEquiv f I T g)
      (pullbackHomEquiv f I T h)).left ≫ μ[schemeOver R I].left
  simp only [Over.pullback_map_left]
  erw [Category.assoc, Category.assoc, pullback.lift_fst]
  have hproj :
      (CartesianMonoidalCategory.lift g h).left ≫
          (Functor.LaxMonoidal.μ (Over.pullback f) (schemeOver R I) (schemeOver R I)).left ≫
            pullback.fst (schemeOver R I ⊗ schemeOver R I).hom f =
        (CartesianMonoidalCategory.lift (pullbackHomEquiv f I T g)
          (pullbackHomEquiv f I T h)).left := by
    apply pullback.hom_ext
    · simp only [Over.lift_left, hp]
      erw [Category.assoc, Category.assoc,
        Over.μ_pullback_left_fst_fst (f := f) (schemeOver R I) (schemeOver R I),
        pullback.lift_fst_assoc, pullback.lift_fst]
      rfl
    · simp only [Over.lift_left, hp]
      erw [Category.assoc, Category.assoc,
        Over.μ_pullback_left_fst_snd (f := f) (schemeOver R I) (schemeOver R I),
        pullback.lift_snd_assoc, pullback.lift_snd]
      rfl
  simpa only [Category.assoc] using
    congrArg (fun k => k ≫ μ[schemeOver R I].left) hproj

/-- The multiplicative point equivalence supplied by the pullback adjunction. -/
def pullbackHomMulEquiv {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) (I : Type u) [Fintype I] [DecidableEq I]
    (T : Over S) :
    (T ⟶ (baseChange f I).X) ≃*
      ((Over.map f).obj T ⟶ (groupScheme R I).X) where
  toEquiv := pullbackHomEquiv f I T
  map_mul' := pullbackHomEquiv_map_mul f I T

/-- Points of a base-changed general linear group scheme are invertible matrices over global
sections. -/
def homMulEquiv {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) (I : Type u) [Fintype I] [DecidableEq I]
    (T : Over S) :
    (T ⟶ (baseChange f I).X) ≃* Matrix.GeneralLinearGroup I Γ(T.left, ⊤) :=
  (pullbackHomMulEquiv f I T).trans (HomOver.mulEquiv I ((Over.map f).obj T))

/-- The base-changed points equivalence first projects along the pullback and then evaluates the
universal matrix. -/
theorem homMulEquiv_apply {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) (I : Type u) [Fintype I] [DecidableEq I]
    (T : Over S) (g : T ⟶ (baseChange f I).X) :
    homMulEquiv f I T g =
      HomOver.mulEquiv I ((Over.map f).obj T) (pullbackHomEquiv f I T g) := rfl

/-- The base-changed matrix-valued point is natural under precomposition over the base. -/
theorem homMulEquiv_naturality {R : Type u} [CommRing R] {S : Scheme.{u}}
    (f : S ⟶ Spec (CommRingCat.of R)) (I : Type u) [Fintype I] [DecidableEq I]
    {T T' : Over S} (g : T' ⟶ T) (h : T ⟶ (baseChange f I).X) :
    homMulEquiv f I T' (g ≫ h) =
      Matrix.GeneralLinearGroup.map (Scheme.Γ.map g.left.op).hom (homMulEquiv f I T h) := by
  change HomOver.matrixOfHom I
      (((Over.mapPullbackAdj f).homEquiv T' (groupScheme R I).X).symm (g ≫ h)) =
    Matrix.GeneralLinearGroup.map (Scheme.Γ.map g.left.op).hom
      (HomOver.matrixOfHom I
        (((Over.mapPullbackAdj f).homEquiv T (groupScheme R I).X).symm h))
  rw [Adjunction.homEquiv_naturality_left_symm]
  exact HomOver.matrixOfHom_comp I ((Over.map f).map g) _

end BaseChange

end AlgebraicGeometry.GeneralLinear
