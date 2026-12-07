module

import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.Composition
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 31.33.6 (1): for two successive blowups whose composite center has the prescribed
support, the direct strict transform of a quasicoherent module is isomorphic to the transported
iterated strict transform. -/
@[stacks 080I] #check
  AlgebraicGeometry.Scheme.Modules.strictTransformModule_isomorphic_pushforward_iteratedStrictTransform

/- Lemma 31.33.6 (2): under the same hypotheses, the direct strict transform of a scheme is
isomorphic to its iterated strict transform formed using the canonical structure morphism of
the first strict transform. -/
@[stacks 080I] #check
  AlgebraicGeometry.strictTransform_isomorphic_iteratedStrictTransform
