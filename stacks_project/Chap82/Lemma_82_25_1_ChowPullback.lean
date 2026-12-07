module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.FlatPullback

/-! # Compatibility notation for flat pullback on Chow groups -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

#check (AlgebraicGeometry.AlgebraicSpace.ChowGroup.flatPullback_mem_boundaries :
  ∀ {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) (r : ℕ) [Flat f] [RelativeDimension f r]
    (hf : f ≫ pY = pX) (k : ℤ),
    RationalEquivalence.boundaries pY δ k ≤
      (RationalEquivalence.boundaries pX δ (k + (r : ℤ))).comap
        (flatPullbackHom pY pX δ f r hf k))

#check (AlgebraicGeometry.AlgebraicSpace.ChowGroup.flatPullback_chowMk :
  ∀ {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
    (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (f : X ⟶ Y) (r : ℕ) [Flat f] [RelativeDimension f r]
    (hf : f ≫ pY = pX) (k : ℤ) (α : cycleGroup pY δ k),
    ChowGroup.flatPullback pY pX δ f r hf k (chowMk pY δ k α) =
      chowMk pX δ (k + (r : ℤ)) (flatPullbackHom pY pX δ f r hf k α))

end AlgebraicGeometry.AlgebraicSpace.Hom
