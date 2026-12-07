module

public import ReasLib.AlgebraicGeometry.Scheme.Normalization.LocallyNoetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.RingTheory.Localization.FractionRing.IntegralClosure

/-!
# The normalized base change diagram

For a Dedekind domain `A`, a finite extension `L` of its fraction field, and
`B = integralClosure A L`, Stacks, Tag 09IK displays the normalization of
`X ×[Spec A] Spec B` over the base change square.

Commutativity of this diagram is just `pullback.condition`, composed on the
left with the normalization morphism. It requires no separate theorem about
integral closure or normalization. The source specialization is recorded in
`stacks_project/Chap37/37_65_0_1.lean` using that general identity directly.
-/
