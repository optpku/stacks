module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Serre
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Limits CategoryTheory.ObjectProperty GroupoidsOver

universe u

variable {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] [IsLocallyNoetherian X]

/- Lemma 103.17.7: let `X` be a locally Noetherian algebraic stack. Then
`Coh(𝒪_X)` is a Serre subcategory of `QCoh(𝒪_X)`. -/
@[stacks 0GRB]
#check (AlgebraicGeometry.AlgebraicStack.Coh.isSerreClass :
  ((coherentModuleProperty X).inverseImage (QCoh.inclusion X)).IsSerreClass)

variable {F G : QCoh X} (φ : F ⟶ G) [Epi φ] [AlgebraicStack.IsCoherent F.obj] in
/- Lemma 103.17.7 (1): if `F` is coherent and `φ` is surjective, then `G` is
coherent. -/
@[stacks 0GRB]
#check (AlgebraicGeometry.AlgebraicStack.isCoherent_of_epi φ :
  AlgebraicStack.IsCoherent G.obj)

variable {F G : QCoh X} (φ : F ⟶ G) [AlgebraicStack.IsCoherent F.obj] in
/- Lemma 103.17.7 (2): if `F` is coherent, then the image in `QCoh` is coherent. -/
@[stacks 0GRB]
#check (AlgebraicGeometry.AlgebraicStack.isCoherent_image_of_qCohHom φ :
  AlgebraicStack.IsCoherent ((QCoh.inclusion X).obj (Abelian.image φ)))

variable {F G : QCoh X} (φ : F ⟶ G) [AlgebraicStack.IsCoherent G.obj]
  [IsParasitic (kernel ((QCoh.inclusion X).map φ)).val] in
/- Lemma 103.17.7 (3): if `G` is coherent and `Ker(φ)` is parasitic, then `F`
is coherent. -/
@[stacks 0GRB]
#check (AlgebraicGeometry.AlgebraicStack.isCoherent_of_isParasitic_kernel φ :
  AlgebraicStack.IsCoherent F.obj)
