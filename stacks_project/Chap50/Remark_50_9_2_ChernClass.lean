module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ChernClass

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

#check (hodgeSource : ∀ {X S : Scheme.{u}} (f : X ⟶ S) (p n : ℤ), Type u)
#check (hodgeCohomology : ∀ {X S : Scheme.{u}} (f : X ⟶ S) (p q : ℕ), Type u)
#check (hodgeFiltrationStage : ∀ {X S : Scheme.{u}} (f : X ⟶ S) (n p : ℤ), Type u)
#check (gammaOne : ∀ {X S : Scheme.{u}} (f : X ⟶ S)
  (L : X.Modules) [Scheme.Modules.Invertible L], hodgeSource f 1 2)
#check (gammaCupProduct : ∀ {X S : Scheme.{u}} (f : X ⟶ S)
  {a : ℕ} (L : Fin a → X.Modules)
  [∀ i, Scheme.Modules.Invertible (L i)], hodgeSource f (a : ℤ) (2 * (a : ℤ)))
#check (hodgeMap_gammaOne : ∀ {X S : Scheme.{u}} (f : X ⟶ S)
  (L : X.Modules) [Scheme.Modules.Invertible L],
  (hodgeMap f 1 2).hom (gammaOne f L) =
    firstChernClass f L)
#check (hodgeProjection_gammaOne : ∀ {X S : Scheme.{u}} (f : X ⟶ S)
  (L : X.Modules) [Scheme.Modules.Invertible L],
  CanonicalChern.hodgeProjection f 1 (gammaOne f L) =
    CanonicalChern.hodgeFirstChern f (Scheme.Modules.picardClass L))
#check (hodgeMap_gammaCupProduct : ∀ {X S : Scheme.{u}} (f : X ⟶ S)
  {a : ℕ} (L : Fin a → X.Modules)
  [∀ i, Scheme.Modules.Invertible (L i)],
  (hodgeMap f (a : ℤ) (2 * (a : ℤ))).hom (gammaCupProduct f L) =
    canonicalDeRhamCupProduct f
      (fun i ↦ firstChernClass f (L i)))
#check (hodgeProjection_gammaCupProduct : ∀ {X S : Scheme.{u}} (f : X ⟶ S)
  {a : ℕ} (L : Fin a → X.Modules)
  [∀ i, Scheme.Modules.Invertible (L i)],
  CanonicalChern.hodgeProjection f a (gammaCupProduct f L) =
    CanonicalChern.hodgeCupProduct f
      (fun i ↦ CanonicalChern.hodgeFirstChern f (Scheme.Modules.picardClass (L i))))

end AlgebraicGeometry.Scheme.DeRham
