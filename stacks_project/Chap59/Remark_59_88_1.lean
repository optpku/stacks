module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Condition
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

export AlgebraicGeometry.Scheme.Etale (baseChangeCondition baseChangeCondition_mono)

/- Remark 59.88.1: for `f : X ⟶ S`, the condition `BC(f, n, q₀)` requires that in
every pair of cartesian squares

`X' ⟶ X`, `X' ⟶ S' ⟶ S` and `Y ⟶ X'`, `Y ⟶ T ⟶ S'`,

the base-change map
`(f')⁻¹ R^q g_* F ⟶ R^q h_* e⁻¹ F` is an isomorphism for `q ≤ q₀` and every
abelian sheaf `F` on `Tₑₜ` annihilated by `n`, with `g` quasi-compact and
quasi-separated. -/
@[stacks 0F02] #check
  (AlgebraicGeometry.Scheme.Etale.BaseChange.Holds :
    ∀ {X S : Scheme.{u}}, (X ⟶ S) → ℤ → ℕ → Prop)

end
