module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.TensorPower

/-! # Lax monoidal restriction of algebraic-space modules to schemes -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}} (Z : Over S)

/-- Coherence of the specified sectionwise restriction maps.
The equations follow by evaluating the original comparisons on pure tensor sections. -/
theorem restrictionLaxMonoidal_laws :
      (∀ {A B A' B' : (ofOver Z).Modules} (f : A ⟶ B) (g : A' ⟶ B'),
        ((restrictToScheme Z).map f ⊗ₘ (restrictToScheme Z).map g) ≫ restrictTensorLax B B' = restrictTensorLax A A' ≫ (restrictToScheme Z).map (f ⊗ₘ g)) ∧
      (∀ A B C : (ofOver Z).Modules,
        (restrictTensorLax A B ⊗ₘ 𝟙 ((restrictToScheme Z).obj C)) ≫ restrictTensorLax (A ⊗ B) C ≫ (restrictToScheme Z).map (α_ A B C).hom =
          (α_ ((restrictToScheme Z).obj A) ((restrictToScheme Z).obj B) ((restrictToScheme Z).obj C)).hom ≫
            (𝟙 ((restrictToScheme Z).obj A) ⊗ₘ restrictTensorLax B C) ≫ restrictTensorLax A (B ⊗ C)) ∧
      (∀ A : (ofOver Z).Modules,
        (λ_ ((restrictToScheme Z).obj A)).hom = ((restrictMonoidalUnitIso Z).inv ⊗ₘ 𝟙 ((restrictToScheme Z).obj A)) ≫ restrictTensorLax (𝟙_ (ofOver Z).Modules) A ≫
          (restrictToScheme Z).map (λ_ A).hom) ∧
      (∀ A : (ofOver Z).Modules,
        (ρ_ ((restrictToScheme Z).obj A)).hom = (𝟙 ((restrictToScheme Z).obj A) ⊗ₘ (restrictMonoidalUnitIso Z).inv) ≫ restrictTensorLax A (𝟙_ (ofOver Z).Modules) ≫
          (restrictToScheme Z).map (ρ_ A).hom) := by
  exact ⟨fun f g ↦ restrictTensorLax_naturality f g,
    fun A B C ↦ restrictTensorLax_associativity A B C,
    fun A ↦ restrictTensorLax_leftUnitor A,
    fun A ↦ restrictTensorLax_rightUnitor A⟩

/-- Restriction to a scheme is lax monoidal through the sectionwise tensor comparison
and the inverse of the monoidal unit comparison. -/
instance laxMonoidal : (restrictToScheme Z).LaxMonoidal := by
  let F := restrictToScheme Z
  let ε : 𝟙_ Z.left.Modules ⟶ F.obj (𝟙_ (ofOver Z).Modules) :=
    (restrictMonoidalUnitIso Z).inv
  let μ := fun A B : (ofOver Z).Modules ↦ restrictTensorLax A B
  have laws := restrictionLaxMonoidal_laws Z
  exact Functor.LaxMonoidal.ofTensorHom ε μ laws.1 laws.2.1 laws.2.2.1 laws.2.2.2

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
