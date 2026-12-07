module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.StalkQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.TangentSpace.Basic

/-!
# Tangent spaces of scheme-theoretic fibers

This file compares the relative tangent space of a scheme morphism at a point
with the tangent space of its scheme-theoretic fiber at the distinguished point.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The tangent space of the scheme-theoretic fiber over `f x` at the point
`f.asFiber x`, modeled by derivations from its fiber stalk to `κ(x)`. -/
abbrev fiberRelativeTangentSpaceAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Type _ :=
  Derivation (Y.residueField (f x)) (fiberStalkAt f x) (X.residueField x)

/-- Linear forms on the fiber-relative Kähler differentials are canonically
fiber-relative tangent vectors. -/
noncomputable def fiberRelativeTangentLinearDualAux
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (CommRingCat.KaehlerDifferential (fiberBaseResidueFieldToStalk f x) →ₗ[fiberStalkAt f x]
      X.residueField x) ≃ₗ[fiberStalkAt f x] fiberRelativeTangentSpaceAt f x :=
  by
    exact
      KaehlerDifferential.linearMapEquivDerivation
        (Y.residueField (f x))
        (fiberStalkAt f x)

/-- The map on Kähler differentials induced by the canonical stalk square at a
distinguished point of a scheme-theoretic fiber. -/
noncomputable def relativeToFiberCotangentMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    let _ : Module (X.presheaf.stalk x)
        (CommRingCat.KaehlerDifferential (fiberBaseResidueFieldToStalk f x)) :=
      Module.compHom _ (sourceStalkToFiberStalk f x).hom
    CommRingCat.KaehlerDifferential (f.stalkMap x) →ₗ[X.presheaf.stalk x]
      CommRingCat.KaehlerDifferential (fiberBaseResidueFieldToStalk f x) :=
  let fac := fiberBaseResidueFieldToStalk_fac f x
  ModuleCat.Hom.hom <|
    @CommRingCat.KaehlerDifferential.map
      (Y.presheaf.stalk (f x))
      (X.presheaf.stalk x)
      (Y.residueField (f x))
      (fiberStalkAt f x)
      (f.stalkMap x)
      (fiberBaseResidueFieldToStalk f x)
      (Y.residue (f x))
      (sourceStalkToFiberStalk f x)
      fac

/-- Restriction of fiber-relative linear forms along the source-to-fiber stalk
map is compatible with the `κ(x)`-action. -/
instance fiberCotangentCompatibleSMul
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    let _ : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
    let _ : Module (X.presheaf.stalk x)
        (CommRingCat.KaehlerDifferential (fiberBaseResidueFieldToStalk f x)) :=
      Module.compHom _ (sourceStalkToFiberStalk f x).hom
    LinearMap.CompatibleSMul
      (CommRingCat.KaehlerDifferential (fiberBaseResidueFieldToStalk f x)) (X.residueField x)
      (X.presheaf.stalk x) (fiberStalkAt f x) := sorry

/-- The linear map that sends a tangent vector of the distinguished fiber point
to the corresponding relative tangent vector. -/
noncomputable def fiberToRelativeTangentLinearMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    fiberRelativeTangentSpaceAt f x →ₗ[X.residueField x] relativeTangentSpaceAt f x :=
  -- Local instance justification (defeq pin): pin the base-to-source stalk action to
  -- the algebra map used by `relativeTangentSpaceAt f x`.
  let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  -- Local instance justification (defeq pin): pin the source-stalk action on `κ(x)` to
  -- the residue map used by `relativeTangentSpaceAt f x`.
  let _ : Algebra (X.presheaf.stalk x) (X.residueField x) := (X.residue x).hom.toAlgebra
  -- Local instance justification (defeq pin): pin the composite base-stalk action on `κ(x)`
  -- to the composite in `relativeTangentSpaceAt f x`.
  let _ : Algebra (Y.presheaf.stalk (f x)) (X.residueField x) :=
    ((X.residue x).hom.comp (f.stalkMap x).hom).toAlgebra
  -- Local instance justification (defeq pin): identify the composite scalar action required by
  -- `KaehlerDifferential.linearMapEquivDerivation` with the preceding composite algebra map.
  let _ : IsScalarTower (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq' rfl
  -- Local instance justification (defeq pin): restrict the fiber differential's module action
  -- along exactly `sourceStalkToFiberStalk f x`, the map used by `relativeToFiberCotangentMap`.
  let _ : Module (X.presheaf.stalk x)
      (CommRingCat.KaehlerDifferential (fiberBaseResidueFieldToStalk f x)) :=
    Module.compHom _ (sourceStalkToFiberStalk f x).hom
  { toFun := fun D ↦
      KaehlerDifferential.linearMapEquivDerivation
        (Y.presheaf.stalk (f x))
        (X.presheaf.stalk x)
        ((((fiberRelativeTangentLinearDualAux f x).symm D).restrictScalars
          (X.presheaf.stalk x)).comp (relativeToFiberCotangentMap f x))
    map_add' := sorry
    map_smul' := sorry }

/-- A relative derivation is constant on classes modulo the extended base maximal ideal:
it vanishes on base scalars, and that ideal acts trivially on the residue field. -/
theorem relativeTangent_respects_quotient
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (D : relativeTangentSpaceAt f x) (a b : X.presheaf.stalk x)
    (h : Submodule.quotientRel (sourceStalkBaseMaximalIdeal f x) a b) :
    D a = D b := sorry

/-- Descend a relative derivation to the source-stalk quotient, then pull it back along
the explicit map from the fibre stalk supplied by the quotient spectrum. -/
def relativeToFiberTangentFun
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (D : relativeTangentSpaceAt f x) (b : fiberStalkAt f x) : X.residueField x :=
  Quotient.lift (fun a ↦ D a) (relativeTangent_respects_quotient f x D)
    ((fiberStalkAtToSourceStalkQuotient f x).hom b)

/-- The descended function is a derivation over the base residue field. -/
theorem relativeToFiberTangentFun_laws
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (D : relativeTangentSpaceAt f x) :
    (∀ a b, relativeToFiberTangentFun f x D (a + b) =
      relativeToFiberTangentFun f x D a + relativeToFiberTangentFun f x D b) ∧
    (∀ (r : Y.residueField (f x)) a, relativeToFiberTangentFun f x D (r • a) =
      r • relativeToFiberTangentFun f x D a) ∧
    relativeToFiberTangentFun f x D 1 = 0 ∧
    (∀ a b, relativeToFiberTangentFun f x D (a * b) =
      a • relativeToFiberTangentFun f x D b + b • relativeToFiberTangentFun f x D a) := sorry

/-- The explicit relative-to-fibre tangent map, obtained by descent of derivations. -/
def relativeToFiberTangentLinearMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    relativeTangentSpaceAt f x →ₗ[X.residueField x] fiberRelativeTangentSpaceAt f x where
  toFun D :=
    { toFun := relativeToFiberTangentFun f x D
      map_add' := (relativeToFiberTangentFun_laws f x D).1
      map_smul' := (relativeToFiberTangentFun_laws f x D).2.1
      map_one_eq_zero' := (relativeToFiberTangentFun_laws f x D).2.2.1
      leibniz' := (relativeToFiberTangentFun_laws f x D).2.2.2 }
  map_add' := by
    intro D E
    ext b
    change relativeToFiberTangentFun f x (D + E) b =
      relativeToFiberTangentFun f x D b + relativeToFiberTangentFun f x E b
    unfold relativeToFiberTangentFun
    generalize (fiberStalkAtToSourceStalkQuotient f x).hom b = q
    induction q using Quotient.inductionOn
    rfl
  map_smul' := by
    intro r D
    ext b
    change relativeToFiberTangentFun f x (r • D) b =
      r • relativeToFiberTangentFun f x D b
    unfold relativeToFiberTangentFun
    generalize (fiberStalkAtToSourceStalkQuotient f x).hom b = q
    induction q using Quotient.inductionOn
    rfl

/-- Descent and restriction of tangent derivations are mutually inverse. -/
theorem relativeToFiberTangent_inverse_laws
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    Function.LeftInverse (fiberToRelativeTangentLinearMap f x)
      (relativeToFiberTangentLinearMap f x) ∧
    Function.RightInverse (fiberToRelativeTangentLinearMap f x)
      (relativeToFiberTangentLinearMap f x) := sorry

/-- The comparison map from the tangent space of the distinguished fiber point
to the relative tangent space is bijective. -/
theorem fiberToRelativeTangentLinearMap_bijective
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    Function.Bijective (fiberToRelativeTangentLinearMap f x) :=
  ⟨(relativeToFiberTangent_inverse_laws f x).2.injective,
    (relativeToFiberTangent_inverse_laws f x).1.surjective⟩

/-- The relative tangent space of a scheme morphism at a point is canonically
linearly equivalent over `κ(x)` to the tangent space of the scheme-theoretic
fiber at its distinguished point. -/
@[stacks 0BEA]
noncomputable def relativeTangentSpaceAt_eq_fiberRelativeTangentSpaceAt
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    relativeTangentSpaceAt f x ≃ₗ[X.residueField x] fiberRelativeTangentSpaceAt f x :=
  { relativeToFiberTangentLinearMap f x with
    invFun := fiberToRelativeTangentLinearMap f x
    left_inv := (relativeToFiberTangent_inverse_laws f x).1
    right_inv := (relativeToFiberTangent_inverse_laws f x).2 }

/-- The inverse linear map of the relative-to-fiber tangent-space equivalence is
the explicit fiber-to-relative tangent comparison. -/
theorem relativeTangentSpaceAt_eq_fiberRelativeTangentSpaceAt_symm_toLinearMap
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (relativeTangentSpaceAt_eq_fiberRelativeTangentSpaceAt f x).symm.toLinearMap =
      fiberToRelativeTangentLinearMap f x := rfl

end AlgebraicGeometry.Scheme.Hom
