module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.Scheme.DescentData
public import ReasLib.AlgebraicGeometry.SimplicialScheme.CechNerve
public import ReasLib.AlgebraicTopology.Cech.Nerve.LowDegree
public import ReasLib.AlgebraicTopology.SimplicialObject.CartesianOver

/-!
# Descent data from a cartesian morphism over a Čech nerve

A cartesian morphism `π : Y ⟶ (X/S)_•` determines `V = Y _⦋0⦌` as a scheme over `X`
and comparison isomorphisms `Y _⦋1⦌ ≅ V ×_S X` and `Y _⦋1⦌ ≅ X ×_S V`, hence an
isomorphism `φ : V ×_S X ≅ X ×_S V` over `X ×_S X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Simplicial
open CategoryTheory.SimplicialObject CategoryTheory.Arrow

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.DescentData

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable {Y : SimplicialObject Scheme.{u}} (π : Y ⟶ f.simplicialScheme)

/-- The degree-zero scheme `V = Y _⦋0⦌`, viewed as a scheme over `X` via `π.app (op ⦋0⦌)`
and the identification `(X/S)_0 ≅ X`. -/
def schemeOver : Over X :=
  Over.mk (π.app (op ⦋0⦌) ≫ (cechNerve.degreeZero.iso (Arrow.mk f)).hom)

/-- The underlying scheme of `schemeOver f π` is `Y _⦋0⦌`. -/
theorem schemeOver_left : (schemeOver f π).left = Y _⦋0⦌ := rfl

/-- The structure morphism of `schemeOver f π` is `π.app (op ⦋0⦌)` followed by the
degree-zero Čech identification. -/
theorem schemeOver_hom :
    (schemeOver f π).hom =
      π.app (op ⦋0⦌) ≫ (cechNerve.degreeZero.iso (Arrow.mk f)).hom := rfl

/-- Čech identification of the `δ 1` cospan with the cospan for `V ×_X (X ×_S X)`. -/
def faceOneCechIso :
    pullback (f.simplicialScheme.δ (1 : Fin 2)) (π.app (op ⦋0⦌)) ≅
      pullback (pullback.fst f f) (schemeOver f π).hom where
  hom :=
    pullback.map (f.simplicialScheme.δ (1 : Fin 2)) (π.app (op ⦋0⦌))
      (pullback.fst f f) (schemeOver f π).hom
      (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).hom (𝟙 _)
      (cechNerve.degreeZero.iso (Arrow.mk f)).hom
      (by
        calc
          f.simplicialScheme.δ (1 : Fin 2) ≫
              (cechNerve.degreeZero.iso (Arrow.mk f)).hom =
              cechNerve.degreeOne.fst (Arrow.mk f) :=
            cechNerve.degreeOne.face_one_iso_hom (Arrow.mk f)
          _ = (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).hom ≫
              pullback.fst f f :=
            (cechNerve.degreeOne.pullbackIso.hom_fst (Arrow.mk f)).symm)
      (by
        change π.app (op ⦋0⦌) ≫ (cechNerve.degreeZero.iso (Arrow.mk f)).hom =
          𝟙 _ ≫ (schemeOver f π).hom
        rw [schemeOver_hom, Category.id_comp])
  inv :=
    pullback.map (pullback.fst f f) (schemeOver f π).hom
      (f.simplicialScheme.δ (1 : Fin 2)) (π.app (op ⦋0⦌))
      (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).inv (𝟙 _)
      (cechNerve.degreeZero.iso (Arrow.mk f)).inv
      (by
        change pullback.fst (Arrow.mk f).hom (Arrow.mk f).hom ≫
            (cechNerve.degreeZero.iso (Arrow.mk f)).inv = _
        calc
          pullback.fst (Arrow.mk f).hom (Arrow.mk f).hom ≫
              (cechNerve.degreeZero.iso (Arrow.mk f)).inv =
              ((cechNerve.degreeOne.pullbackIso (Arrow.mk f)).inv ≫
                cechNerve.degreeOne.fst (Arrow.mk f)) ≫
                (cechNerve.degreeZero.iso (Arrow.mk f)).inv := by
              rw [cechNerve.degreeOne.pullbackIso.inv_fst (Arrow.mk f)]
          _ = (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).inv ≫
                f.simplicialScheme.δ (1 : Fin 2) := by
              rw [Category.assoc, cechNerve.degreeOne.fst_iso_inv])
      (by
        change (schemeOver f π).hom ≫ (cechNerve.degreeZero.iso (Arrow.mk f)).inv =
          𝟙 _ ≫ π.app (op ⦋0⦌)
        change (π.app (op ⦋0⦌) ≫ (cechNerve.degreeZero.iso (Arrow.mk f)).hom) ≫
          (cechNerve.degreeZero.iso (Arrow.mk f)).inv = _
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The degree-one face comparison `(Y.δ 1, pr₁ ∘ π₁) : Y _⦋1⦌ ⟶ V ×_S X`. -/
def faceOneIso (hπ : IsCartesian π) :
    Y _⦋1⦌ ≅ pullback ((schemeOver f π).hom ≫ f) f where
  hom :=
    pullback.lift (Y.δ (1 : Fin 2))
      (π.app (op ⦋1⦌) ≫ cechNerve.degreeOne.snd (Arrow.mk f)) sorry
  inv :=
    ((hπ.isPullback (SimplexCategory.δ (1 : Fin 2))).isoPullback ≪≫
        faceOneCechIso f π ≪≫
        pullbackSymmetry (pullback.fst f f) (schemeOver f π).hom ≪≫
        pullbackRightPullbackFstIso f f (schemeOver f π).hom).inv
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The first projection of `faceOneIso` is the face `Y.δ 1`. -/
theorem faceOneIso_hom_fst (hπ : IsCartesian π) :
    (faceOneIso f π hπ).hom ≫ pullback.fst ((schemeOver f π).hom ≫ f) f =
      Y.δ (1 : Fin 2) := by
  apply pullback.lift_fst

/-- The second projection of `faceOneIso` is `pr₁ ∘ π₁`. -/
theorem faceOneIso_hom_snd (hπ : IsCartesian π) :
    (faceOneIso f π hπ).hom ≫ pullback.snd ((schemeOver f π).hom ≫ f) f =
      π.app (op ⦋1⦌) ≫ cechNerve.degreeOne.snd (Arrow.mk f) := by
  apply pullback.lift_snd

/-- Čech identification of the `δ 0` cospan with the cospan for `(X ×_S X) ×_X V`. -/
def faceZeroCechIso :
    pullback (f.simplicialScheme.δ (0 : Fin 2)) (π.app (op ⦋0⦌)) ≅
      pullback (pullback.snd f f) (schemeOver f π).hom where
  hom :=
    pullback.map (f.simplicialScheme.δ (0 : Fin 2)) (π.app (op ⦋0⦌))
      (pullback.snd f f) (schemeOver f π).hom
      (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).hom (𝟙 _)
      (cechNerve.degreeZero.iso (Arrow.mk f)).hom
      (by
        calc
          f.simplicialScheme.δ (0 : Fin 2) ≫
              (cechNerve.degreeZero.iso (Arrow.mk f)).hom =
              cechNerve.degreeOne.snd (Arrow.mk f) :=
            cechNerve.degreeOne.face_zero_iso_hom (Arrow.mk f)
          _ = (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).hom ≫
              pullback.snd f f :=
            (cechNerve.degreeOne.pullbackIso.hom_snd (Arrow.mk f)).symm)
      (by
        change π.app (op ⦋0⦌) ≫ (cechNerve.degreeZero.iso (Arrow.mk f)).hom =
          𝟙 _ ≫ (schemeOver f π).hom
        rw [schemeOver_hom, Category.id_comp])
  inv :=
    pullback.map (pullback.snd f f) (schemeOver f π).hom
      (f.simplicialScheme.δ (0 : Fin 2)) (π.app (op ⦋0⦌))
      (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).inv (𝟙 _)
      (cechNerve.degreeZero.iso (Arrow.mk f)).inv
      (by
        change pullback.snd (Arrow.mk f).hom (Arrow.mk f).hom ≫
            (cechNerve.degreeZero.iso (Arrow.mk f)).inv = _
        calc
          pullback.snd (Arrow.mk f).hom (Arrow.mk f).hom ≫
              (cechNerve.degreeZero.iso (Arrow.mk f)).inv =
              ((cechNerve.degreeOne.pullbackIso (Arrow.mk f)).inv ≫
                cechNerve.degreeOne.snd (Arrow.mk f)) ≫
                (cechNerve.degreeZero.iso (Arrow.mk f)).inv := by
              rw [cechNerve.degreeOne.pullbackIso.inv_snd (Arrow.mk f)]
          _ = (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).inv ≫
                f.simplicialScheme.δ (0 : Fin 2) := by
              rw [Category.assoc, cechNerve.degreeOne.snd_iso_inv])
      (by
        change (schemeOver f π).hom ≫ (cechNerve.degreeZero.iso (Arrow.mk f)).inv =
          𝟙 _ ≫ π.app (op ⦋0⦌)
        change (π.app (op ⦋0⦌) ≫ (cechNerve.degreeZero.iso (Arrow.mk f)).hom) ≫
          (cechNerve.degreeZero.iso (Arrow.mk f)).inv = _
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The degree-one face comparison `(pr₀ ∘ π₁, Y.δ 0) : Y _⦋1⦌ ⟶ X ×_S V`. -/
def faceZeroIso (hπ : IsCartesian π) :
    Y _⦋1⦌ ≅ pullback f ((schemeOver f π).hom ≫ f) where
  hom :=
    pullback.lift (π.app (op ⦋1⦌) ≫ cechNerve.degreeOne.fst (Arrow.mk f))
      (Y.δ (0 : Fin 2)) sorry
  inv :=
    ((hπ.isPullback (SimplexCategory.δ (0 : Fin 2))).isoPullback ≪≫
        faceZeroCechIso f π ≪≫
        pullbackLeftPullbackSndIso f f (schemeOver f π).hom).inv
  hom_inv_id := sorry
  inv_hom_id := sorry

/-- The first projection of `faceZeroIso` is `pr₀ ∘ π₁`. -/
theorem faceZeroIso_hom_fst (hπ : IsCartesian π) :
    (faceZeroIso f π hπ).hom ≫ pullback.fst f ((schemeOver f π).hom ≫ f) =
      π.app (op ⦋1⦌) ≫ cechNerve.degreeOne.fst (Arrow.mk f) := by
  apply pullback.lift_fst

/-- The second projection of `faceZeroIso` is the face `Y.δ 0`. -/
theorem faceZeroIso_hom_snd (hπ : IsCartesian π) :
    (faceZeroIso f π hπ).hom ≫ pullback.snd f ((schemeOver f π).hom ≫ f) =
      Y.δ (0 : Fin 2) := by
  apply pullback.lift_snd

/-- The resulting isomorphism `φ : V ×_S X ≅ X ×_S V`. -/
def iso (hπ : IsCartesian π) :
    pullback ((schemeOver f π).hom ≫ f) f ≅
      pullback f ((schemeOver f π).hom ≫ f) :=
  (faceOneIso f π hπ).symm ≪≫ faceZeroIso f π hπ

/-- `iso f π hπ` is the composite of the two degree-one face identifications. -/
theorem iso_eq (hπ : IsCartesian π) :
    iso f π hπ = (faceOneIso f π hπ).symm ≪≫ faceZeroIso f π hπ := rfl

/-- The left morphism of the comparison of face pullbacks of `V` over `X ×_S X`. -/
def overIso_left (hπ : IsCartesian π) :
    pullback (schemeOver f π).hom (pullback.fst f f) ≅
      pullback (schemeOver f π).hom (pullback.snd f f) :=
  pullbackRightPullbackFstIso f f (schemeOver f π).hom ≪≫
    iso f π hπ ≪≫
    (pullbackLeftPullbackSndIso f f (schemeOver f π).hom).symm ≪≫
    pullbackSymmetry (pullback.snd f f) (schemeOver f π).hom

/-- The isomorphism `φ` as a morphism of schemes over `X ×_S X`. -/
def overIso (hπ : IsCartesian π) :
    (Over.pullback (pullback.fst f f)).obj (schemeOver f π) ≅
      (Over.pullback (pullback.snd f f)).obj (schemeOver f π) :=
  Over.isoMk (overIso_left f π hπ) sorry

/-- The left morphism of `overIso` is `overIso_left`. -/
theorem overIso_hom_left (hπ : IsCartesian π) :
    (overIso f π hπ).hom.left = (overIso_left f π hπ).hom := rfl

/-- Reidentify `Over.pullback` along an equality of base morphisms. -/
def recodePullback {A B : Scheme.{u}} {g h : A ⟶ B} (e : g = h) :
    Over.pullback g ≅ Over.pullback h :=
  eqToIso (congrArg (fun t ↦ Over.pullback t) e)

/-- The descent comparison over a test object `Y'` with a pair of maps to `X` over `S`. -/
def comparisonHom (hπ : IsCartesian π) {Y' : Scheme.{u}} (g₁ g₂ : Y' ⟶ X)
    (hg : g₁ ≫ f = g₂ ≫ f) :
    (Over.pullback g₁).obj (schemeOver f π) ⟶
      (Over.pullback g₂).obj (schemeOver f π) :=
  (recodePullback (pullback.lift_fst g₁ g₂ hg).symm).hom.app (schemeOver f π) ≫
    (Over.pullbackComp (pullback.lift g₁ g₂ hg) (pullback.fst f f)).hom.app
      (schemeOver f π) ≫
    (Over.pullback (pullback.lift g₁ g₂ hg)).map (overIso f π hπ).hom ≫
    (Over.pullbackComp (pullback.lift g₁ g₂ hg) (pullback.snd f f)).inv.app
      (schemeOver f π) ≫
    (recodePullback (pullback.lift_snd g₁ g₂ hg)).hom.app (schemeOver f π)

/-- `recodePullback` along `rfl` is the identity functor isomorphism. -/
theorem recodePullback_refl {A B : Scheme.{u}} (g : A ⟶ B) :
    recodePullback (rfl : g = g) = Iso.refl (Over.pullback g) := by rfl

/-- The first projection of `faceOneCechIso` is the degree-one Čech comparison. -/
theorem faceOneCechIso_hom_fst :
    (faceOneCechIso f π).hom ≫ pullback.fst (pullback.fst f f) (schemeOver f π).hom =
      pullback.fst (f.simplicialScheme.δ (1 : Fin 2)) (π.app (op ⦋0⦌)) ≫
        (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).hom := by
  unfold faceOneCechIso
  simp only [pullback.map, pullback.lift_fst]
  rfl

/-- The first projection of `faceZeroCechIso` is the degree-one Čech comparison. -/
theorem faceZeroCechIso_hom_fst :
    (faceZeroCechIso f π).hom ≫ pullback.fst (pullback.snd f f) (schemeOver f π).hom =
      pullback.fst (f.simplicialScheme.δ (0 : Fin 2)) (π.app (op ⦋0⦌)) ≫
        (cechNerve.degreeOne.pullbackIso (Arrow.mk f)).hom := by
  unfold faceZeroCechIso
  simp only [pullback.map, pullback.lift_fst]
  rfl

/-- `comparisonHom` along a repeated map to `X` is the identity. -/
theorem comparisonHom_self (hπ : IsCartesian π) {Y' : Scheme.{u}} (g : Y' ⟶ X) :
    comparisonHom f π hπ g g rfl = 𝟙 _ := sorry

/-- `overIso_left` pastes the binary comparison `iso` with the two fibre-product identifications. -/
theorem overIso_left_eq (hπ : IsCartesian π) :
    overIso_left f π hπ =
      pullbackRightPullbackFstIso f f (schemeOver f π).hom ≪≫
        iso f π hπ ≪≫
        (pullbackLeftPullbackSndIso f f (schemeOver f π).hom).symm ≪≫
        pullbackSymmetry (pullback.snd f f) (schemeOver f π).hom := rfl

/-- A cartesian morphism of simplicial schemes over the Čech nerve of `f : X ⟶ S`
determines descent data with degree-zero component `schemeOver f π` and comparison
induced by the degree-one face isomorphisms. -/
def ofCartesianHom (hπ : IsCartesian π) :
    DescentData (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ f) where
  obj _ := schemeOver f π
  hom _ _ _ _ g₁ g₂ hf₁ hf₂ := comparisonHom f π hπ g₁ g₂ (hf₁.trans hf₂.symm)
  pullHom_hom := sorry
  hom_self := sorry
  hom_comp := sorry

/-- The unique component object of `ofCartesianHom f π hπ` is `schemeOver f π`. -/
theorem ofCartesianHom_obj (hπ : IsCartesian π) (i : PUnit.{v + 1}) :
    (ofCartesianHom f π hπ).obj i = schemeOver f π := rfl

/-- Descent data attached to an object cartesian over the Čech nerve of `f`. -/
def ofCartesianOver (Y : CartesianOver f.simplicialScheme) :
    DescentData (fun _ : PUnit.{v + 1} ↦ X) (fun _ ↦ f) :=
  @ofCartesianHom _ _ f _ Y.obj.hom Y.property

/-- `ofCartesianOver` is `ofCartesianHom` of the underlying cartesian structure morphism. -/
theorem ofCartesianOver_eq (Y : CartesianOver f.simplicialScheme) :
    ofCartesianOver f Y = @ofCartesianHom _ _ f _ Y.obj.hom Y.property := rfl

end AlgebraicGeometry.Scheme.DescentData
