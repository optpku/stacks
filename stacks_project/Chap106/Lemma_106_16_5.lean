module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.DirectImage.Kunneth
import StacksCheckRecall

/-! Easy Künneth formula for quasi-coherent structure sheaves. -/

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.AlgebraicStack AlgebraicGeometry.GroupoidsOver
open scoped Bicategory
noncomputable section
universe u

/- Lemma 106.16.5, corrected by requiring `a` affine. -/
-- The printed statement is false: the two punctured planes in Spec k[x,y,z,w]/(xz,xw,yz,yw) give source k ≠ 0 and target 0.
@[stacks 0GRN] #check (AlgebraicGeometry.GroupoidsOver.QCoh.kunnethMap_isIso :
  ∀ {S : Scheme.{u}} {X Y Z : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z]
    (a : Y ⟶ X) (b : Z ⟶ X)
    (ha : FiberedCategoryOver.Groupoids.relativelyRepresentable a)
    (hb : FiberedCategoryOver.Groupoids.relativelyRepresentable b)
    [AlgebraicStack.QuasiCompact a] [AlgebraicStack.QuasiSeparated a]
    [Groupoids.Hom.Affine a] [AlgebraicStack.Flat a]
    [AlgebraicStack.QuasiCompact b] [AlgebraicStack.QuasiSeparated b]
    [AlgebraicStack.Flat b]
    [AlgebraicStack (TwoFibreProduct.apex.{u + 1, u, u + 1, u} a b)]
    [AlgebraicStack.QuasiCompact (AlgebraicGeometry.GroupoidsOver.QCoh.fibreProductHom a b)]
    [AlgebraicStack.QuasiSeparated (AlgebraicGeometry.GroupoidsOver.QCoh.fibreProductHom a b)],
    IsIso (AlgebraicGeometry.GroupoidsOver.QCoh.kunnethMap a b))

