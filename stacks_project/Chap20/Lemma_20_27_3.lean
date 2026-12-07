module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Tensor
import StacksCheckRecall

@[expose] public section

/- Lemma 20.27.3: the unique bifunctorial pullback--tensor isomorphism is specified by the
ordinary pullback tensorator and the canonical derived-functor counits. -/

open AlgebraicGeometry CategoryTheory
open scoped RingedSpaceDerivedPullback RingedTensor

universe u

namespace AlgebraicGeometry.RingedSpace

@[stacks 079U "derived pullback--tensor comparison"]
#check @ModuleDerived.Pullback.existsTensorIso

#check @ModuleDerived.Pullback.IsTensorComparison
#check @ModuleDerived.Pullback.existsFixedRightTensorIso

#check @ModuleDerived.Pullback.sourceCounit
#check @ModuleDerived.Pullback.targetCounit

end AlgebraicGeometry.RingedSpace

end
