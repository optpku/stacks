module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.Conormal
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Solution

/-! # First-order scheme thickenings and their underlying ringed spaces -/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

/-- The structure-map and ideal properties of a scheme first-order thickening,
viewed on its underlying ringed spaces. -/
theorem firstOrderThickening_toShHom_properties {X Y : Scheme.{u}} (h : X ⟶ Y)
    [IsFirstOrderThickening h] :
    TopCat.Presheaf.IsLocallySurjective h.toShHom.hom.c ∧
    (RingedSpace.Hom.kernelIdealSubobject h.toShHom).IsLocallyNilpotent ∧
    SheafOfModules.RingedSite.KernelIdeal.IsSquareZero
      (RingedSpace.Hom.commRingSheafPushforwardMap h.toShHom) := sorry

/-- A first-order thickening of schemes is a first-order thickening of the underlying
ringed spaces. Its underlying topological isomorphism follows from the square-zero
ideal and closed embedding, independently of the remaining ideal comparison proofs. -/
instance instIsFirstOrderThickening_toShHom {X Y : Scheme.{u}} (h : X ⟶ Y)
    [IsFirstOrderThickening h] :
    RingedSpace.IsFirstOrderThickening h.toShHom where
  base_isIso := by
    letI : IsClosedImmersion h := IsFiniteOrderThickening.isClosedImmersion (i := h)
    have hpow : h.ker ^ 2 = 0 := IsNthOrderThickening.ker_pow_succ (i := h)
    have hs : h.ker.support = ⊤ := by
      rw [← Scheme.IdealSheafData.support_pow h.ker 2 (by decide), hpow]
      rfl
    have hc : closure (Set.range h) = Set.univ := by
      rw [← h.support_ker, hs]
      rfl
    have hr : Set.range h = Set.univ := by
      rwa [h.isClosedEmbedding.isClosed_range.closure_eq] at hc
    exact TopCat.isIso_of_bijective_of_isClosedMap h.toShHom.hom.base
      ⟨h.isClosedEmbedding.injective, Set.range_eq_univ.mp hr⟩
      h.isClosedEmbedding.isClosedMap
  c_locallySurjective := (firstOrderThickening_toShHom_properties h).1
  kernel_locallyNilpotent := (firstOrderThickening_toShHom_properties h).2.1
  square_zero := (firstOrderThickening_toShHom_properties h).2.2

end AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Thickening

open AlgebraicGeometry.RingedSpace.Hom (conormalSheaf idealModule)

/-- The square-zero identification of the inverse-image conormal sheaf with the
kernel ideal module of a first-order thickening of schemes. -/
def conormalToIdeal {Y Y' : Scheme.{u}} (h : Y ⟶ Y') [IsFirstOrderThickening h] :
    conormalSheaf h.toShHom ⟶ idealModule h.toShHom :=
  RingedSpace.Thickening.conormalToIdealDirect h.toShHom

/-- The reverse comparison transports kernel sections directly to their square-zero
conormal classes and takes the module adjoint. -/
def idealToConormal {Y Y' : Scheme.{u}} (h : Y ⟶ Y') [IsFirstOrderThickening h] :
    idealModule h.toShHom ⟶ conormalSheaf h.toShHom :=
  RingedSpace.Thickening.idealToConormalDirect h.toShHom

/-- The square-zero conormal comparison and its sectionwise reverse are inverse. -/
theorem conormalToIdeal_inverse_laws {Y Y' : Scheme.{u}} (h : Y ⟶ Y')
    [IsFirstOrderThickening h] :
    conormalToIdeal h ≫ idealToConormal h = 𝟙 _ ∧
      idealToConormal h ≫ conormalToIdeal h = 𝟙 _ := sorry

/-- Canonical isomorphism between the conormal sheaf and the kernel ideal module of a
first-order thickening. -/
def conormalIdealIso {Y Y' : Scheme.{u}} (h : Y ⟶ Y') [IsFirstOrderThickening h] :
    conormalSheaf h.toShHom ≅ idealModule h.toShHom :=
  { hom := conormalToIdeal h
    inv := idealToConormal h
    hom_inv_id := (conormalToIdeal_inverse_laws h).1
    inv_hom_id := (conormalToIdeal_inverse_laws h).2 }

/-- The forward isomorphism is the direct conormal-section comparison. -/
@[simp] theorem conormalIdealIso_hom {Y Y' : Scheme.{u}} (h : Y ⟶ Y')
    [IsFirstOrderThickening h] : (conormalIdealIso h).hom = conormalToIdeal h := rfl

/-- The inverse isomorphism is the direct kernel-to-conormal adjoint. -/
@[simp] theorem conormalIdealIso_inv {Y Y' : Scheme.{u}} (h : Y ⟶ Y')
    [IsFirstOrderThickening h] : (conormalIdealIso h).inv = idealToConormal h := rfl

/-- The comparison `conormalToIdeal` is an isomorphism, with inverse supplied by
`idealToConormal` in `conormalIdealIso`; no inverse is extracted from an `IsIso` witness. -/
instance instIsIso_conormalToIdeal {Y Y' : Scheme.{u}} (h : Y ⟶ Y')
    [IsFirstOrderThickening h] : IsIso (conormalToIdeal h) :=
  (conormalIdealIso h).isIso_hom

end AlgebraicGeometry.Scheme.Thickening
