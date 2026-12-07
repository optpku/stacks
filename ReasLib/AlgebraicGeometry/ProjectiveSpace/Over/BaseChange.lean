module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over

/-!
# Base change of standard projective space in a slice

This file records the canonical slice-object comparison between standard
projective spaces after changing coefficients.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

theorem schemeOver_baseChange_over
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    pullback.lift (coefficientMap φ n) (toSpec S n)
        (coefficientMap_toSpec φ n) ≫
      pullback.snd (schemeOver R n).hom (Spec.map (CommRingCat.ofHom φ)) =
      (schemeOver S n).hom := by
  exact pullback.lift_snd _ _ _

/- The canonical slice morphism from standard projective space over `S` to the pullback of the
standard projective space over `R`.  Its underlying map is the pullback lift of the coefficient
map induced by `MvPolynomial.map`. -/
noncomputable def schemeOver_baseChange
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    schemeOver S n ⟶
      (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj (schemeOver R n) :=
  Over.homMk
    (pullback.lift (coefficientMap φ n) (toSpec S n)
      (coefficientMap_toSpec φ n))
    (schemeOver_baseChange_over φ n)

@[simp] theorem schemeOver_baseChange_left
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (schemeOver_baseChange φ n).left =
      pullback.lift (coefficientMap φ n) (toSpec S n)
        (coefficientMap_toSpec φ n) := rfl

theorem schemeOver_baseChange_fst
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (schemeOver_baseChange φ n).left ≫ pullback.fst
        (schemeOver R n).hom (Spec.map (CommRingCat.ofHom φ)) =
      coefficientMap φ n := by
  change pullback.lift (coefficientMap φ n) (toSpec S n)
      (coefficientMap_toSpec φ n) ≫
    pullback.fst (schemeOver R n).hom (Spec.map (CommRingCat.ofHom φ)) = _
  exact pullback.lift_fst _ _ _

theorem schemeOver_baseChange_snd
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (schemeOver_baseChange φ n).left ≫ pullback.snd
        (schemeOver R n).hom (Spec.map (CommRingCat.ofHom φ)) =
      toSpec S n := by
  change pullback.lift (coefficientMap φ n) (toSpec S n)
      (coefficientMap_toSpec φ n) ≫
    pullback.snd (schemeOver R n).hom (Spec.map (CommRingCat.ofHom φ)) = _
  exact pullback.lift_snd _ _ _

/- The fact that this canonical map is an isomorphism is the remaining projective gluing theorem;
the proposition is named so downstream code can register the obligation without selecting an
anonymous inverse. -/
theorem schemeOver_baseChange_isIso
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    IsIso (schemeOver_baseChange φ n) := sorry

/-- The base-change isomorphism whose forward map is the specified coefficient-map lift.
The inverse uses only the named `IsIso` obligation for that map (D1). -/
noncomputable def schemeOver_baseChangeIso
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    schemeOver S n ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom φ))).obj (schemeOver R n) :=
  letI := schemeOver_baseChange_isIso φ n
  asIso (schemeOver_baseChange φ n)

@[simp] theorem schemeOver_baseChangeIso_hom
    {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) :
    (schemeOver_baseChangeIso φ n).hom = schemeOver_baseChange φ n := rfl

end AlgebraicGeometry.ProjectiveSpace
