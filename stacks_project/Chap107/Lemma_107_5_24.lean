module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SchemeTheoreticImage.Dimension
import StacksCheckRecall

/-!
# Dimensions of scheme-theoretic images of quasi-DM morphisms

A quasi-compact locally of finite type quasi-DM morphism of Jacobson, pseudo-catenary,
locally Noetherian algebraic stacks, with irreducible source and
quasi-separated target, cannot raise dimension on passage to the
scheme-theoretic image, and the inequality is strict precisely when every
finite-type fibre has positive dimension, provided `dimension T ≠ ⊤`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

-- The printed bound is false: infinitely many origins thickened by (ε, δ)^n can have image A² and source dimension 1.
/- Lemma 107.5.24: the dimension of the scheme-theoretic image is at most that of the source. -/
@[stacks 0DS6] #check (AlgebraicGeometry.AlgebraicStack.dimension_schemeTheoreticImage_le :
    ∀ {S : Scheme.{u}}
    {T X Z : GroupoidsOver S}
    [AlgebraicStack T] [AlgebraicStack X] [AlgebraicStack Z]
    [IsLocallyNoetherian T] [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    [IsJacobson T] [IsJacobson X] [IsPseudoCatenary T] [IsPseudoCatenary X]
    [IsIrreducible T] {f : T ⟶ X} [LocallyOfFiniteType f] [QuasiCompact f] [QuasiDM f]
    [IsQuasiSeparated X]
    {toImage : T ⟶ Z} {ι : Z ⟶ X} [IsSchemeTheoreticImage f toImage ι],
    dimension Z ≤ dimension T)

-- The printed dichotomy is false: A¹ over Nagata’s infinite-dimensional Noetherian ring has positive fibres and both dimensions ⊤.
/- Lemma 107.5.24: assuming `dimension T ≠ ⊤`, exactly one of fibre positivity and equality of dimensions holds. -/
@[stacks 0DS6] #check (AlgebraicGeometry.AlgebraicStack.dimension_schemeTheoreticImage_xor :
    ∀ {S : Scheme.{u}}
    {T X Z : GroupoidsOver S}
    [AlgebraicStack T] [AlgebraicStack X] [AlgebraicStack Z]
    [IsLocallyNoetherian T] [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    [IsJacobson T] [IsJacobson X] [IsPseudoCatenary T] [IsPseudoCatenary X]
    [IsIrreducible T] {f : T ⟶ X} [LocallyOfFiniteType f] [QuasiCompact f] [QuasiDM f]
    [IsQuasiSeparated X]
    {toImage : T ⟶ Z} {ι : Z ⟶ X} [IsSchemeTheoreticImage f toImage ι]
    (hfinite : dimension T ≠ ⊤),
    Xor (∀ t : Points T, IsFiniteTypePoint t →
        (0 : EInt) < relativeDimensionAt f t)
      (dimension T = dimension Z))

/- Lemma 107.5.24: fibre positivity is equivalent to strict dimension drop. -/
@[stacks 0DS6] #check (AlgebraicGeometry.AlgebraicStack.dimension_schemeTheoreticImage_lt_iff :
    ∀ {S : Scheme.{u}}
    {T X Z : GroupoidsOver S}
    [AlgebraicStack T] [AlgebraicStack X] [AlgebraicStack Z]
    [IsLocallyNoetherian T] [IsLocallyNoetherian X] [IsLocallyNoetherian Z]
    [IsJacobson T] [IsJacobson X] [IsPseudoCatenary T] [IsPseudoCatenary X]
    [IsIrreducible T] {f : T ⟶ X} [LocallyOfFiniteType f] [QuasiCompact f] [QuasiDM f]
    [IsQuasiSeparated X]
    {toImage : T ⟶ Z} {ι : Z ⟶ X} [IsSchemeTheoreticImage f toImage ι]
    (hfinite : dimension T ≠ ⊤),
    (∀ t : Points T, IsFiniteTypePoint t →
        (0 : EInt) < relativeDimensionAt f t) ↔
      dimension Z < dimension T)

end AlgebraicGeometry.AlgebraicStack
