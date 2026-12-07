module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

universe u

/-- The globally finite-injective-dimension dualizing predicate on a ringed space.
The closed structure must use the canonical K-flat derived tensor product, rather than an
arbitrary monoidal structure on the underlying category. On schemes, the affine-local
definition is `Scheme.IsDualizingComplex`; the comparison with this globally bounded version
is `Scheme.IsDualizingComplex.iff_canonicalModuleDerived`. -/
structure IsDualizingComplex {X : RingedSpace.{u}} (K : ModuleDerived X)
    [M : MonoidalCategory (ModuleDerived X)] (H : MonoidalClosed (ModuleDerived X)) : Prop where
  /-- The tensor underlying `H` is the canonical derived tensor. This is only a property:
  no localization or tensor data are selected from this existential proof. -/
  canonicalTensor :
    ∃ (h₀ : KFlat.HomotopyTensorDescends X) (h₁ : @KFlat.TensorDescends X h₀)
      (h₂ : KFlat.IsLocalization X), M = @monoidalCategory X h₀ h₁ h₂
  /-- A dualizing complex is pseudo-coherent. -/
  pseudoCoherent : K.IsPseudoCoherent
  /-- A dualizing complex has finite injective dimension. -/
  finiteInjectiveDimension : DerivedCategory.HasFiniteInjectiveDimension K
  /-- The canonical homothety from the tensor unit to `RHom(K, K)` is invertible. -/
  homothetyIsIso :
    IsIso (@MonoidalClosed.curry' (ModuleDerived X) _ _ K K (H.closed K) (𝟙 K))

namespace IsDualizingComplex

/-- Construct the dualizing-complex property for the canonical derived tensor from
pseudo-coherence, finite injective dimension, and invertible homothety. -/
def ofConditions {X : RingedSpace.{u}} {K : ModuleDerived X}
    [M : MonoidalCategory (ModuleDerived X)] {H : MonoidalClosed (ModuleDerived X)}
    (hCanonicalTensor :
      ∃ (h₀ : KFlat.HomotopyTensorDescends X) (h₁ : @KFlat.TensorDescends X h₀)
        (h₂ : KFlat.IsLocalization X), M = @monoidalCategory X h₀ h₁ h₂)
    (hPseudoCoherent : K.IsPseudoCoherent)
    (hFiniteInjectiveDimension : DerivedCategory.HasFiniteInjectiveDimension K)
    (hHomothety :
      IsIso (@MonoidalClosed.curry' (ModuleDerived X) _ _ K K (H.closed K) (𝟙 K))) :
    K.IsDualizingComplex H :=
  ⟨hCanonicalTensor, hPseudoCoherent, hFiniteInjectiveDimension, hHomothety⟩

end IsDualizingComplex

/-- The three dualizing conditions, with the required identification of the tensor product. -/
theorem isDualizingComplex_iff {X : RingedSpace.{u}} (K : ModuleDerived X)
    [M : MonoidalCategory (ModuleDerived X)] (H : MonoidalClosed (ModuleDerived X)) :
    K.IsDualizingComplex H ↔
      (∃ (h₀ : KFlat.HomotopyTensorDescends X) (h₁ : @KFlat.TensorDescends X h₀)
        (h₂ : KFlat.IsLocalization X), M = @monoidalCategory X h₀ h₁ h₂) ∧
      K.IsPseudoCoherent ∧ DerivedCategory.HasFiniteInjectiveDimension K ∧
        IsIso (@MonoidalClosed.curry' (ModuleDerived X) _ _ K K (H.closed K) (𝟙 K)) := by
  constructor
  · intro h
    exact ⟨h.canonicalTensor, h.pseudoCoherent, h.finiteInjectiveDimension, h.homothetyIsIso⟩
  · rintro ⟨hCanonicalTensor, hPseudoCoherent, hFiniteInjectiveDimension, hHomothety⟩
    exact IsDualizingComplex.ofConditions hCanonicalTensor hPseudoCoherent
      hFiniteInjectiveDimension hHomothety

end AlgebraicGeometry.RingedSpace.ModuleDerived
