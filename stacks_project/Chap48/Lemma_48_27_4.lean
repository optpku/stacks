module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.PerfectPairing

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

local instance lemma48274CanonicalMonoidal {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace] :
    MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace) :=
  @RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace hX₀ hX₁ hX₂

local instance lemma48274CanonicalSymmetric {X : Scheme.{u}}
    [hX₀ : RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
    [hX₁ : RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
    [hX₂ : RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace] :
    SymmetricCategory (RingedSpace.ModuleDerived X.toRingedSpace) :=
  @RingedSpace.ModuleDerived.symmetricCategory X.toRingedSpace hX₀ hX₁ hX₂

/- Lemma 48.27.4
For a proper morphism `f : X ⟶ Spec k` and a perfect complex `E` on `X`, the trace pairing
`Hⁱ(X, ω_X ⊗ᴸ Eᵛ) × H⁻ⁱ(X, E) ⟶ k` given by `t((1_ω ⊗ ε)(ξ ∪ η))` is perfect in every
degree `i`. -/
@[stacks 0FVY]
#check (AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex.pairingWith_isPerfPair_of_perfect :
  {k : Type u} → [Field k] → {X : Scheme.{u}} →
  [hX₀ : AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace] →
  [hX₁ : AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace] →
  [hX₂ : AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace] →
  [HX : @MonoidalClosed (AlgebraicGeometry.RingedSpace.ModuleDerived X.toRingedSpace) _
    (@AlgebraicGeometry.RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace hX₀ hX₁ hX₂)] →
  (e : AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex.fieldObject k ≅
    ModuleCat.of k k) →
  (f : X ⟶ Spec (CommRingCat.of k)) → [IsProper f] →
  (E : @AlgebraicGeometry.RingedSpace.ModuleDerived.Perfect X.toRingedSpace) →
  (i : ℤ) →
  LinearMap.IsPerfPair
    (AlgebraicGeometry.Scheme.DerivedQCoh.ProperDualizingComplex.perfectPairingWith e f E i))
