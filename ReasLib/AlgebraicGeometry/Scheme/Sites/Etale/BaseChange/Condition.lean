module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Map

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

namespace BaseChange

/-- The canonical condition `BC(f, n, bound)`: after every base change of `f`,
the canonical maps `(f')⁻¹ R^q g_* F ⟶ R^q h_* e⁻¹ F` are isomorphisms for
`q ≤ bound`, every quasi-compact quasi-separated `g`, and every abelian sheaf
`F` annihilated by `n`. -/
def Holds {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) (bound : ℕ) : Prop :=
  ∀ {X' Y S' T : Scheme.{u}}
    (p : X' ⟶ X) (f' : X' ⟶ S') (s : S' ⟶ S)
    (h : Y ⟶ X') (e : Y ⟶ T) (g : T ⟶ S')
    [QuasiCompact g] [QuasiSeparated g]
    [HasSheafify T.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasSheafify S'.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasSheafify X'.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
    [HasInjectiveResolutions
      (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1})]
    [HasInjectiveResolutions
      (Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1})]
    (sq₁ : IsPullback p f' f s) (sq₂ : IsPullback h e f' g),
    ∀ (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}),
      (n : ℤ) • 𝟙 F = 0 →
      ∀ q : ℕ, q ≤ bound → IsIso (higherMap f' h e g sq₂ q F)

end BaseChange

/-- The étale base-change condition `BC(f, n, q₀)`, using the canonical
inverse images and comparison maps of `BaseChange.Holds`. -/
abbrev baseChangeCondition
    {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) (q₀ : ℕ) : Prop :=
  BaseChange.Holds f n q₀

/-- The étale base-change condition through degree `q₁` implies the condition
through every smaller degree bound `q₀ ≤ q₁`. -/
theorem baseChangeCondition_mono
    {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) {q₀ q₁ : ℕ}
    (hbound : q₀ ≤ q₁) :
    baseChangeCondition f n q₁ → baseChangeCondition f n q₀ := by
  intro hBC X' Y S' T p f' s h e g _ _ _ _ _ _ _ _ sq₁ sq₂ F hF q hq
  exact hBC p f' s h e g sq₁ sq₂ F hF q (hq.trans hbound)

end AlgebraicGeometry.Scheme.Etale

end

end
