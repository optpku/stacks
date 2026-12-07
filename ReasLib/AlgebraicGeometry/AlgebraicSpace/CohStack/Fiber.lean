module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver.Fiber

/-!
# Fibers over schemes of a morphism of algebraic spaces

Compatibility names for the common scheme-test fiber API in `SchemeOver.Fiber`.
The pullback constructions and their proofs are owned by `SchemeOver`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

/-- Schemes over an algebraic space, using the common `SchemeOver` category. -/
abbrev SchemesOver {S : Scheme.{u}} (B : AlgebraicSpace S) := SchemeOver B

abbrev fiber := @SchemeOver.fiber
abbrev fiberToBase := @SchemeOver.fiberToBase
abbrev fiberMap := @SchemeOver.fiberMap
alias fiberMap_fst := SchemeOver.fiberMap_fst
alias fiberMap_snd := SchemeOver.fiberMap_snd
abbrev fiberMap_id_eq := @SchemeOver.fiberMap_id_eq
abbrev fiberMap_comp_eq := @SchemeOver.fiberMap_comp_eq
abbrev fiberComparison := @SchemeOver.fiberComparison
alias fiberComparison_fst := SchemeOver.fiberComparison_fst
alias fiberComparison_snd := SchemeOver.fiberComparison_snd
alias fiberComparison_spec := SchemeOver.fiberComparison_spec
alias fiberComparison_comm := SchemeOver.fiberComparison_comm
alias fiberComparison_isPullback := SchemeOver.fiberComparison_isPullback

end AlgebraicGeometry.AlgebraicSpace.CohStack
