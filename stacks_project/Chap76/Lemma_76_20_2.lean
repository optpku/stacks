module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.InfinitesimalLifting
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.20.2: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Assume `Y` is locally Noetherian and `f` is
locally of finite type. Then smoothness of `f` is equivalent to the
infinitesimal lifting property against small extensions of Artinian local
rings whose bottom arrow `β` is locally of finite type. -/
-- The printed finite-type statement is false: the zero point of A¹_ℚ/ℤ (translation) is a counterexample.
@[stacks 0APP] #check
  (AlgebraicGeometry.AlgebraicSpace.smooth_iff_smallExtensionLifting :
    ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
      [IsLocallyNoetherian Y] [LocallyOfFiniteType f],
      Smooth f ↔
        ∀ (B' B : Type u) [CommRing B'] [CommRing B]
          (π : B' →+* B) [π.IsSmallExtension]
          (σ : Spec (CommRingCat.of B') ⟶ S)
          (α : ofOver (Over.mk (Spec.map (CommRingCat.ofHom π) ≫ σ)) ⟶ X)
          (β : ofOver (Over.mk σ) ⟶ Y) [LocallyOfFiniteType β],
          CommSq α (ofOverSpecMap π σ) f β →
            ∃ γ : ofOver (Over.mk σ) ⟶ X,
              ofOverSpecMap π σ ≫ γ = α ∧ γ ≫ f = β)

end AlgebraicGeometry.AlgebraicSpace
