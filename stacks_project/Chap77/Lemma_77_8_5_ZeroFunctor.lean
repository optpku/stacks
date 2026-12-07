module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.ZeroFunctor

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)
variable {ℱ 𝒢 : X.Modules} [ℱ.IsQuasicoherent] [𝒢.IsQuasicoherent]
variable (u : ℱ ⟶ 𝒢)

/- The vanishing functor records base changes on which the module morphism is zero. -/
#check (AlgebraicGeometry.AlgebraicSpace.Modules.zeroOverSFunctor f u :
  (Over S)ᵒᵖ ⥤ Type u)
