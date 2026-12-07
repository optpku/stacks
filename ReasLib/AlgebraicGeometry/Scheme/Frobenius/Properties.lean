module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Cancellation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Radicial

/-!
# Properties of absolute and relative Frobenius

This leaf gathers the standard universal-homeomorphism, integrality,
pure-inseparability, and finite-type consequences of Frobenius morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section

variable {p : ℕ} [Fact p.Prime]
variable {X : Scheme.{u}} [Scheme.IsCharP X p]

/-- The absolute Frobenius of a scheme of prime characteristic is a universal
homeomorphism. -/
@[stacks 0CC8]
instance absoluteFrobenius_universalHomeomorphism :
    UniversalHomeomorphism (Scheme.absoluteFrobenius p X) := by
  constructor
  intro A B i₁ i₂ g h
  letI : Scheme.IsCharP A p := Scheme.Hom.isCharP_of_target (p := p) i₁
  letI : Scheme.IsCharP B p := Scheme.Hom.isCharP_of_target (p := p) i₂
  let t : B ⟶ A := h.lift (Scheme.absoluteFrobenius p B) i₂
    (absoluteFrobenius_commSq i₂).w
  have ht : t ≫ g = Scheme.absoluteFrobenius p B := h.lift_fst _ _ _
  have hi : t ≫ i₁ = i₂ := h.lift_snd _ _ _
  have hg : g ≫ t = Scheme.absoluteFrobenius p A := by
    apply h.hom_ext
    · rw [Category.assoc, ht]
      exact (absoluteFrobenius_commSq g).w.symm
    · rw [Category.assoc, hi, h.w]
      exact (absoluteFrobenius_commSq i₁).w.symm
  let e : A ≃ₜ B :=
    { toFun := g
      invFun := t
      left_inv := fun x ↦ by
        change (g ≫ t) x = x
        rw [hg]
        rfl
      right_inv := fun x ↦ by
        change (t ≫ g) x = x
        rw [ht]
        rfl
      continuous_toFun := g.continuous
      continuous_invFun := t.continuous }
  exact e.isHomeomorph

/-- The absolute Frobenius of a scheme of prime characteristic is integral. -/
@[stacks 0CC8]
instance absoluteFrobenius_isIntegralHom :
    IsIntegralHom (Scheme.absoluteFrobenius p X) := sorry

/-- The absolute Frobenius of a scheme of prime characteristic induces purely inseparable
extensions on residue fields. -/
@[stacks 0CC8]
instance absoluteFrobenius_residueField_isPurelyInseparable (x : X) :
    IsPurelyInseparable
      (X.residueField ((Scheme.absoluteFrobenius p X) x))
      (X.residueField x) := sorry

end

namespace Scheme.Hom

section

variable {p : ℕ} [Fact p.Prime]
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Scheme.IsCharP S p]

/-- The relative Frobenius of a scheme morphism in prime characteristic is a universal
homeomorphism. -/
@[stacks 0CCB]
instance relativeFrobenius_universalHomeomorphism :
    UniversalHomeomorphism (relativeFrobenius (p := p) f) := by
  constructor
  intro A B i₁ i₂ g h
  letI : Scheme.IsCharP X p := isCharP_of_target (p := p) f
  letI : Scheme.IsCharP A p := isCharP_of_target (p := p) i₁
  letI : Scheme.IsCharP B p := isCharP_of_target (p := p)
    (i₂ ≫ pullback.snd f (Scheme.absoluteFrobenius p S))
  let r : B ⟶ X := i₂ ≫ pullback.fst f (Scheme.absoluteFrobenius p S)
  have hr : Scheme.absoluteFrobenius p B ≫ i₂ = r ≫ relativeFrobenius (p := p) f := by
    apply pullback.hom_ext
    · simpa only [r, relativeFrobenius, Category.assoc, pullback.lift_fst] using
        (absoluteFrobenius_commSq r).w
    · simpa only [r, relativeFrobenius, Category.assoc, pullback.lift_snd,
        pullback.condition] using
        (absoluteFrobenius_commSq
          (i₂ ≫ pullback.snd f (Scheme.absoluteFrobenius p S))).w
  let t : B ⟶ A := h.lift (Scheme.absoluteFrobenius p B) r hr
  have ht : t ≫ g = Scheme.absoluteFrobenius p B := h.lift_fst _ _ _
  have hi : t ≫ i₁ = r := h.lift_snd _ _ _
  have hg : g ≫ t = Scheme.absoluteFrobenius p A := by
    apply h.hom_ext
    · rw [Category.assoc, ht]
      exact (absoluteFrobenius_commSq g).w.symm
    · rw [Category.assoc, hi]
      calc
        g ≫ r = (i₁ ≫ relativeFrobenius (p := p) f) ≫
            pullback.fst f (Scheme.absoluteFrobenius p S) := by
          dsimp only [r]
          rw [← Category.assoc, h.w]
        _ = i₁ ≫ Scheme.absoluteFrobenius p X := by
          simp only [Category.assoc, relativeFrobenius, pullback.lift_fst]
        _ = Scheme.absoluteFrobenius p A ≫ i₁ :=
          (absoluteFrobenius_commSq i₁).w.symm
  let e : A ≃ₜ B :=
    { toFun := g
      invFun := t
      left_inv := fun x ↦ by
        change (g ≫ t) x = x
        rw [hg]
        rfl
      right_inv := fun x ↦ by
        change (t ≫ g) x = x
        rw [ht]
        rfl
      continuous_toFun := g.continuous
      continuous_invFun := t.continuous }
  exact e.isHomeomorph

/-- The relative Frobenius of a scheme morphism in prime characteristic is integral. -/
@[stacks 0CCB]
instance relativeFrobenius_isIntegralHom :
    IsIntegralHom (relativeFrobenius (p := p) f) := sorry

/-- The relative Frobenius of a scheme morphism in prime characteristic induces purely
inseparable extensions on residue fields. -/
@[stacks 0CCB]
instance relativeFrobenius_residueField_isPurelyInseparable (x : X) :
    IsPurelyInseparable
      ((relativeFrobeniusTarget (p := p) f).residueField
        ((relativeFrobenius (p := p) f) x))
      (X.residueField x) := sorry

end

section

variable {p : ℕ} [Fact p.Prime]
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Scheme.IsCharP S p]

/-- The relative Frobenius of a locally finite type scheme morphism in prime characteristic
is finite. -/
@[stacks 0CCD]
instance relativeFrobenius_isFinite [LocallyOfFiniteType f] :
    IsFinite (relativeFrobenius (p := p) f) := sorry

end

end Scheme.Hom
end AlgebraicGeometry
