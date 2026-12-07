module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.AffineEvaluation
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

/- Lemma 46.5.2 -/
@[stacks 06VI] #check (SheafOfModules.IsAdequate.affineEvaluation :
    ∀ {ℱ : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)},
      IsAdequate ModuleValuedFunctor.tensorExtensionFunctor
        SheafOfModules.affineEvaluationBundled ℱ →
      (A : CommRingCat.{u}) → (f : Scheme.Spec.obj (op A) ⟶ S) →
        ModuleValuedFunctor.TensorAdequate
          (SheafOfModules.affineEvaluationBundled ℱ A f))

end SheafOfModules
