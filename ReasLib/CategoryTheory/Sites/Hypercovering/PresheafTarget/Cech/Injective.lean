module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Augmentation
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.FreeAbelianResolution
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.CategoryTheory.Preadditive.Yoneda.Injective
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
import Mathlib.CategoryTheory.Abelian.Exact
public import ReasLib.CategoryTheory.Sites.Simplicial.Homology
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.Homology

/-!
# Injective coefficients for presheaf-target hypercoverings

For an injective abelian sheaf, the augmented Cech sections complex of a presheaf-target
hypercovering has no positive cohomology.

The degrees here are `p : ℕ`: H⁰ is identified by the actual augmentation, and vanishing
holds for every `p > 0`. Applying this rowwise to a bounded-below injective resolution gives
a double complex with finite diagonals, the setting of the comparison in Stacks 09VX in
`D⁺`. An unbounded totalization requires additional convergence or completeness arguments;
degreewise vanishing alone does not supply that comparison.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf.Cech

open Limits

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]
variable {G : Cᵒᵖ ⥤ Type (max w v)}

/-- Lemma 25.6.3 [stacks 09VW] (1), degree-zero part: with coefficients in an injective
abelian sheaf, degree-zero Cech cohomology of a presheaf-target hypercovering is canonically
isomorphic to the coefficient sections over the target presheaf. -/
@[stacks 09VW "degree-zero injective presheaf-target hypercovering Cech cohomology"]
theorem cohomology_zero_isomorphic_targetSections_of_injective
    (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) [Injective I] :
    IsIsomorphic (cohomology K I 0) (targetSections G I) :=
  cohomology_zero_isomorphic_targetSections K I

/-! Positive-degree vanishing using only weak sheafification. -/
theorem cohomology_isZero_of_injective_pos_of_weakSheafify
    (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) [Injective I]
    {p : ℕ} (hp : 0 < p) :
    IsZero (cohomology K I p) := by
  cases p with
  | zero => exact (Nat.not_lt_zero _ hp).elim
  | succ n =>
      apply CategoryTheory.HypercoveringOf.Cech.FreeAbelianResolution.cohomology_isZero_of_exactAt
        K I (n + 1)
      exact CategoryTheory.HypercoveringOf.Cech.FreeAbelianResolution.complex_exactAt_succ_of_isLocalHypercover
        K n

set_option backward.isDefEq.respectTransparency false in
/-- Applying Hom into an injective coefficient sheaf carries exactness of the free abelian
sheaf complex to vanishing of the actual Čech cohomology. This separates injective Hom
exactness from the local-hypercover acyclicity theorem. -/
theorem cohomology_isZero_of_injective_of_exactAt
    [HasSheafify J AddCommGrpCat.{max w v}]
    (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) [Injective I] (p : ℕ)
    (h : ((SimplicialPresheaf.Homology.complexFunctor J).obj
      (hypercoveringPresheaf K.simplicial)).ExactAt p) :
    IsZero (cohomology K I p) := by
  let F := preadditiveYoneda.obj I
  let L := (SimplicialPresheaf.Homology.complexFunctor J).obj
    (hypercoveringPresheaf K.simplicial)
  letI : F.PreservesEpimorphisms :=
    (Injective.injective_iff_preservesEpimorphisms_preadditiveYoneda_obj I).mp
      inferInstance
  letI : F.PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels F
  have hHom : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (HomologicalComplex.op L)).ExactAt p := by
    change (((HomologicalComplex.op L).sc p).map F).Exact
    exact (show ((HomologicalComplex.op L).sc p).Exact from h.op).map F
  exact (hHom.of_iso
    (CategoryTheory.HypercoveringOf.Cech.FreeAbelianResolution.homComplexIso K I).symm).isZero_homology

/-- Lemma 25.6.3 [stacks 09VW] (2), positive-degree part: the Cech cohomology of a
presheaf-target hypercovering with coefficients in an injective abelian sheaf vanishes in every
strictly positive degree. Together with
`cohomology_zero_isomorphic_targetSections_of_injective`, this gives the full degreewise
statement. -/
@[stacks 09VW "positive-degree presheaf-target hypercovering Cech cohomology"]
theorem cohomology_isZero_of_injective_pos
    [HasSheafify J AddCommGrpCat.{max w v}]
    (K : HypercoveringOf J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) [Injective I]
    {p : ℕ} (hp : 0 < p) :
    IsZero (cohomology K I p) := by
  exact cohomology_isZero_of_injective_pos_of_weakSheafify K I hp

end CategoryTheory.HypercoveringOf.Cech
