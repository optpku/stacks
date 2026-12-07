module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalSections
public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil.SchemeAxiomA8

/-! Axiom A8 for the scheme-valued pre-Weil owner. -/

@[expose] public section

noncomputable section

open CategoryTheory
open AlgebraicGeometry

universe u v w x y z

#check (AlgebraicGeometry.SchemeOverField.globalSectionsSpec :
  ∀ {k : Type u} [Field k], SchemeOverField k → SchemeOverField k)

#check (AlgebraicGeometry.SchemeOverField.toSpecΓ_over :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k),
    X.left.toSpecΓ ≫
      (AlgebraicGeometry.SchemeOverField.globalSectionsSpec X).hom = X.hom)

#check (AlgebraicGeometry.SchemeOverField.toGlobalSectionsSpec :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k),
    X ⟶ AlgebraicGeometry.SchemeOverField.globalSectionsSpec X)

#check (AlgebraicGeometry.SchemeOverField.toGlobalSectionsSpec_left :
  ∀ {k : Type u} [Field k] (X : SchemeOverField k),
    (AlgebraicGeometry.SchemeOverField.toGlobalSectionsSpec X).left = X.left.toSpecΓ)

namespace WeilCohomology.SchemePreWeilTheory

#check (SatisfiesAxiomA8 :
  ∀ {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard), Prop)

#check (satisfiesAxiomA8_iff :
  ∀ {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard),
    T.SatisfiesAxiomA8 ↔
      ∀ (X G : V) (g : X ⟶ G)
        (eG : T.scheme.obj G ≅ SchemeOverField.globalSectionsSpec (T.scheme.obj X)),
        (T.scheme.map g).left =
            (SchemeOverField.toGlobalSectionsSpec (T.scheme.obj X)).left ≫ eG.inv.left →
          Function.Bijective (T.pullbackGrade g 0))

end WeilCohomology.SchemePreWeilTheory
