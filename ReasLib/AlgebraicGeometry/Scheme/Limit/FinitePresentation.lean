module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation.Gluing

/-!
# Finite-presentation objects along affine limits

The stage morphism, equality, and open-subscheme interfaces are re-exported
from `FinitePresentation.StageHom`, independently of general object descent.
Finite affine chart models and their common-stage gluing are re-exported
from `FinitePresentation.Gluing`; object descent uses their specified
base-change comparison.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Limit.FinitePresentation

/-- Every finitely presented scheme over a directed affine limit of quasi-compact,
quasi-separated schemes descends to a finitely presented scheme over some stage, whose pullback
to the limit is isomorphic to the original scheme over the limit. -/
theorem exists_stage
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j).carrier]
    [∀ j, QuasiSeparatedSpace (D.obj j).carrier]
    [∀ {j j' : I} (hjj' : j ≤ j'), IsAffineHom (D.map (homOfLE hjj'))]
    (X : Over c.pt) (hX : Scheme.Hom.FinitePresentation X.hom) :
    ∃ (i : I) (Xi : Over (D.obj i)),
      Scheme.Hom.FinitePresentation Xi.hom ∧
        Nonempty ((Over.pullback (c.π.app i)).obj Xi ≅ X) := by
  haveI {j k : OrderDual I} (f : j ⟶ k) : IsAffineHom (D.map f) :=
    inferInstanceAs (IsAffineHom (D.map (homOfLE (leOfHom f))))
  exact exists_stage_via_gluing D c hc X hX

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Refining a specified qcqs stage model makes its source affine when its
specified limit pullback is affine. A base-change-stable property of the
structure map is retained, with the canonical pullback-composition comparison. -/
theorem exists_affine_stage_refinement
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i : I) (M : Over (D.obj i)) [CompactSpace M.left] [QuasiSeparatedSpace M.left]
    (X : Over c.pt) [IsAffine X.left]
    (hcomp : Nonempty ((Over.pullback (c.π.app i)).obj M ≅ X))
    (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    (hQ : Q M.hom) :
    ∃ (j : Over i) (N : Over (D.obj j.left)), IsAffine N.left ∧ Q N.hom ∧
      Nonempty ((Over.pullback (c.π.app j.left)).obj N ≅ X) := by
  obtain ⟨e⟩ := hcomp
  let F := baseChangeDiagram D i M ⋙ Over.forget _
  let t := (Over.forget _).mapCone (baseChangeCone D i M c)
  have ht : IsLimit t := isLimitOfPreserves (Over.forget _)
    (baseChangeConeIsLimit D i M c hc)
  haveI {j k : Over i} (f : j ⟶ k) : IsAffineHom (F.map f) :=
    baseChangeDiagram_isAffineHom D i M f
  haveI (j : Over i) : CompactSpace (F.obj j) :=
    baseChangeDiagram_compactSpace_of_source D i M j
  haveI (j : Over i) : QuasiSeparatedSpace (F.obj j) :=
    baseChangeDiagram_quasiSeparatedSpace_of_source D i M j
  haveI : IsIso e.hom.left := Functor.map_isIso (Over.forget c.pt) e.hom
  haveI : IsAffine ((Over.pullback (c.π.app i)).obj M).left := IsAffine.of_isIso e.hom.left
  haveI : IsAffine (pullback M.hom (c.π.app i)) :=
    inferInstanceAs (IsAffine ((Over.pullback (c.π.app i)).obj M).left)
  haveI : IsAffine t.pt := IsAffine.of_isIso (pullbackSymmetry (c.π.app i) M.hom).hom
  obtain ⟨j, hj⟩ := Scheme.exists_isAffine_of_isLimit F t ht
  letI : IsAffine (F.obj j) := hj
  letI : IsAffine (pullback (D.map j.hom) M.hom) := hj
  let N := (Over.pullback (D.map j.hom)).obj M
  haveI : IsAffine N.left := IsAffine.of_isIso (pullbackSymmetry M.hom (D.map j.hom)).hom
  refine ⟨j, N, inferInstance, MorphismProperty.pullback_snd _ _ hQ, ?_⟩
  exact ⟨(Over.pullbackComp (c.π.app j.left) (D.map j.hom)).symm.app M ≪≫
    pullbackCongrIso _ _ (c.w j.hom) M ≪≫ e⟩

end AlgebraicGeometry.Scheme.Limit.FinitePresentation
