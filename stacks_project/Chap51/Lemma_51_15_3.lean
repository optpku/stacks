module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth.Improvement
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

-- Printed 0DX5 existence is false: on Spec k[u,v,w], Z = V(u,v), F = (u,v)~ ⊕ (k[u,v,w]/(u,w))~.
/- Lemma 51.15.3 (1), corrected existence: assume there are no immediate
specializations from associated points outside `Z` into `Z`. -/
@[stacks 0DX5]
#check (AlgebraicGeometry.Scheme.Modules.IsDepthImprovement.existsUniqueIso :
    ∀ {X : Scheme.{u}}
    [IsNoetherian X] [UniversallyCatenary X]
    (Z : TopologicalSpace.Closeds X) (F : X.Modules) [F.IsCoherent]
    (h_formal : ∀ x : X,
      (FieldAlgebraProperty.serreConditionS 1).HoldsOnFormalFibers
        (X.presheaf.stalk x))
    (h_no_boundary : ∀ x : X, x ∈ Z →
      ¬ ∃ x' : X, IsImmediateSpecialization x' x ∧ x' ∉ Z ∧
        x' ∈ F.associatedPoints),
    ∃ (G : X.Modules) (hG : G.IsCoherent) (φ : F ⟶ G),
      IsDepthImprovement Z φ ∧
        ∀ (H : X.Modules) (hH : H.IsCoherent) (ψ : F ⟶ H),
          IsDepthImprovement Z ψ →
            ∃! e : G ≅ H, φ ≫ e.hom = ψ)

/- The uniqueness part of 0DX5 holds without the new existence criterion. -/
@[stacks 0DX5]
#check (AlgebraicGeometry.Scheme.Modules.IsDepthImprovement.uniqueIso :
    ∀ {X : Scheme.{u}} [IsNoetherian X]
    (Z : TopologicalSpace.Closeds X) (F G H : X.Modules)
    [F.IsCoherent] [G.IsCoherent] [H.IsCoherent]
    (φ : F ⟶ G) (ψ : F ⟶ H)
    (hφ : IsDepthImprovement Z φ) (hψ : IsDepthImprovement Z ψ),
    ∃! e : G ≅ H, φ ≫ e.hom = ψ)

/- Lemma 51.15.3 (2): Cohen–Macaulay pullback preserves a depth improvement over the
inverse-image closed subset. -/
@[stacks 0DX5]
#check (AlgebraicGeometry.Scheme.Modules.IsDepthImprovement.pullback_of_cohenMacaulay :
    ∀ {X Y : Scheme.{u}}
    [IsNoetherian X] [UniversallyCatenary X] [IsNoetherian Y]
    (Z : TopologicalSpace.Closeds X) (F G : X.Modules)
    [F.IsCoherent] [G.IsCoherent] (φ : F ⟶ G)
    (hφ : IsDepthImprovement Z φ)
    (h_formal : ∀ x : X,
      (FieldAlgebraProperty.serreConditionS 1).HoldsOnFormalFibers
        (X.presheaf.stalk x))
    (f : Y ⟶ X) [AlgebraicGeometry.CohenMacaulay f],
    IsDepthImprovement (Z.preimage f.continuous) ((pullback f).map φ))

end AlgebraicGeometry.Scheme.Modules
