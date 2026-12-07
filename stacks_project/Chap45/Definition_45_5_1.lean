module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.ChowMotive.ChowGroup
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence

universe u

/- Definition 45.5.1: for a Chow motive `M = (X, p, m)` over `k`, the `i`th Chow
 group is `p (CH^(i + m)(X) ⊗ ℚ)` under the concrete rational Chow realization. -/
@[stacks 0FGL] #check
  (ChowMotive.chowGroup :
    ∀ {k : Type u} [Field k],
      CategoryTheory.Idempotents.Karoubi
        (AlgebraicGeometry.Correspondence.GradedCategory k) →
        ℤ → ModuleCat.{u + 1} ℚ)

#check (ChowMotive.chowRealization :
  ∀ (k : Type u) [Field k] (i : ℤ),
    Correspondence.GradedCategory k ⥤ ModuleCat.{u + 1} ℚ)

#check (ChowMotive.chowGroup_eq_range :
  ∀ {k : Type u} [Field k],
    ∀ (M : CategoryTheory.Idempotents.Karoubi
        (AlgebraicGeometry.Correspondence.GradedCategory k)) (i : ℤ),
      ChowMotive.chowGroup M i =
        ModuleCat.of ℚ
          (LinearMap.range ((ChowMotive.chowRealization k i).map M.p).hom))

/- Degree transport in the realization uses the actual dimension blocks. -/
#check (ChowMotive.strataMatrixCastDegree :
  ∀ {k : Type u} [Field k] {X Y : SchemeOverField k}
    [Smooth X.hom] [Projective X.hom] [Smooth Y.hom] [Projective Y.hom]
    {r s : ℤ}, r = s → Rational X Y r →
      ∀ a : Strata.Index X, ∀ b : Strata.Index Y,
        Rational (Strata.object X a) (Strata.object Y b) s)

#check (ChowMotive.strataMatrixCastDegree_apply :
  ∀ {k : Type u} [Field k] {X Y : SchemeOverField k}
    [Smooth X.hom] [Projective X.hom] [Smooth Y.hom] [Projective Y.hom]
    {r s : ℤ} (h : r = s) (c : Rational X Y r)
    (a : Strata.Index X) (b : Strata.Index Y),
      ChowMotive.strataMatrixCastDegree h c a b =
        castDegree h (Strata.block X Y r a b c))
