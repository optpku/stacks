module

public import ReasLib.CategoryTheory.Sites.Over.SheafFiber
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Continuity on slice sites

This leaf records the canonical continuity consequences of passage to a slice
site.  It is separate from flatness and morphisms of sites so it remains useful
for an arbitrary continuous functor.
-/

@[expose] public section

universe uC vC uD vD w

namespace CategoryTheory

/-- A fully faithful cover-dense inclusion remains cover-dense on these slices. -/
theorem Functor.IsCoverDense.overPost_slice
    {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D]
    (u : C ⥤ D) (K : GrothendieckTopology D) [u.Full] [u.IsCoverDense K] (U : C) :
    (Over.post (X := U) u).IsCoverDense (K.over (u.obj U)) := by
  constructor
  intro V
  rw [GrothendieckTopology.mem_over_iff]
  apply K.superset_covering _ (u.is_cover_of_isCoverDense K V.left)
  rintro W f ⟨⟨i, a, b, hab⟩⟩
  rw [Sieve.overEquiv_iff]
  let c : i ⟶ U := u.preimage (b ≫ V.hom)
  refine ⟨⟨Over.mk c,
    Over.homMk a (by
      change a ≫ u.map c = f ≫ V.hom
      dsimp only [c]
      rw [u.map_preimage, ← Category.assoc, hab]),
    Over.homMk b (by
      change b ≫ V.hom = u.map c
      dsimp only [c]
      rw [u.map_preimage]), ?_⟩⟩
  ext
  exact hab

/-- Continuous restriction to slices of a fully faithful cover-dense inclusion. -/
theorem Functor.IsContinuous.overPost_of_coverDense
    {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D]
    (u : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.Full] [u.Faithful] [u.IsCoverDense K] [u.IsContinuous J K] (U : C) :
    (Over.post (X := U) u).IsContinuous (J.over U) (K.over (u.obj U)) := by
  letI := Functor.IsCoverDense.overPost_slice u K U
  exact Functor.isContinuous_of_coverPreserving
    (Functor.IsCoverDense.compatiblePreserving _ _)
    ((CoverPreserving.of_isContinuous u J K).overPost U)

/-- A continuous functor remains continuous after passing to the slice sites
over an object and its image.  All inputs are determined by the target
slice-site functor, so this canonical fact is available to typeclass search. -/
@[stacks 03CF]
instance Functor.IsContinuous.overPost
    {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D]
    (u : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [u.IsContinuous J K] (U : C) :
    (Over.post u).IsContinuous (J.over U) (K.over (u.obj U)) where
  op_comp_isSheaf_of_types P :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Over.SheafFiber.post_isSheaf u J K P.obj P.property)

/-- Composing the canonical slice forgetful functor with a continuous functor is continuous.
Unlike general composition, the intermediate topology `J` is determined by the source
`J.over U`, so this specialization is safe for typeclass search. -/
@[stacks 03CF "slice forget composite"]
instance Functor.IsContinuous.overForgetComp
    {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D]
    (u : C ⥤ D) {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} [u.IsContinuous J K] (U : C) :
    (Over.forget U ⋙ u).IsContinuous (J.over U) K :=
  Functor.isContinuous_comp _ _ _ J _

/-- Precomposition along `Over.post u` preserves the sheaf condition when
`u` is continuous. -/
theorem Functor.IsContinuous.overPost_op_comp_isSheaf
    {C : Type uC} {D : Type uD}
    [Category.{vC} C] [Category.{vD} D]
    (u : C ⥤ D) {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [u.IsContinuous J K] {U : C}
    (P : (Over (u.obj U))ᵒᵖ ⥤ Type w)
    (hP : Presheaf.IsSheaf (K.over (u.obj U)) P) :
    Presheaf.IsSheaf (J.over U) ((Over.post u).op ⋙ P) :=
  (Over.post u).op_comp_isSheaf_of_isSheaf (J.over U) (K.over (u.obj U)) P hP

end CategoryTheory
