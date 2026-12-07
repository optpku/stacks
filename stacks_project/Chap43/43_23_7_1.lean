module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.Action
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpace.VectorSpace
open scoped AlgebraicGeometry

universe u

/- 43.23.7.1: for `P = scheme k (Module.Dual k (Module.End k V))`, the universal evaluation `ψ`
induces a scheme morphism `rψ : U(ψ) ⟶ P × ℙ(V)`. -/
@[stacks 0B2W] #check
  (AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.action :
    ∀ (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V]
      {ι : Type u} [Fintype ι] (b : Module.Basis ι k V)
      (L : (ProjectiveEndomorphism.ambientScheme k V).Modules)
      [Scheme.Modules.Invertible L]
      (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
      (e : L ≅ ProjectiveEndomorphism.evaluationSheaf k V)
      (hevaluation : ProjectiveEndomorphism.IsUniversalEvaluation k V b L evaluation e)
      (P : ProjTwistPresentation (grading k V))
      (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
      (hcanonical : c.IsCanonical),
      (ProjectiveEndomorphism.actionDomain k V b L evaluation e hevaluation).toScheme ⟶
        ProjectiveEndomorphism.ambientScheme k V)

/- The open-subscheme domain fibre and the two components of the restricted action. -/
@[stacks 0B2W] #check
  AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.actionDomain_fiber

@[stacks 0B2W] #check
  AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.actionDomain_fiber_isPullback

@[stacks 0B2W] #check
  AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.fiberDomain_isPullback

@[stacks 0B2W] #check
  AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.action_fiber_fst

@[stacks 0B2W] #check
  AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.action_fiber_snd

/- Degree-one nonvanishing opens describe the domain and its scheme fibre. -/
@[stacks 0B2W] #check
  AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.actionDomain_eq_iSup_degreeOne

@[stacks 0B2W] #check
  AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.actionDomain_fiber_eq_iSup_degreeOne
