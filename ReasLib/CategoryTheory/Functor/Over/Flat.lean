module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat functors on slice categories

This leaf records stability of representable flatness under the functor between
over categories induced by an arbitrary functor.  It has no site-topology
dependency.

Source use: slice flatness is an ingredient in the site-localization statement
of Stacks Tag 03CF. The site-level statement is
`CategoryTheory.IsMorphismOfSites.overPost`, recalled by `stacks_project.Chap07.Lemma_7_28_1`.
-/

@[expose] public section

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

set_option backward.isDefEq.respectTransparency false in
/-- Representable flatness is stable under the functor on slice categories induced by a
functor. This supplies the slice-flatness ingredient used by the site-localization statement
of Stacks Tag 03CF. -/
theorem RepresentablyFlat.overPost
    (u : C ⥤ D) [RepresentablyFlat u] (U : C) :
    RepresentablyFlat (Over.post (X := U) u) := by
  constructor
  intro X
  let A : StructuredArrow X.left u := StructuredArrow.mk X.hom
  let G : StructuredArrow X (Over.post (X := U) u) ⥤ Over A :=
    { obj := fun Y ↦ Over.mk (X := A)
        (StructuredArrow.homMk (f := StructuredArrow.mk Y.hom.left)
          Y.right.hom (by exact Over.w Y.hom))
      map := fun f ↦ Over.homMk
        (StructuredArrow.homMk f.right.left (by
          exact congrArg (fun k ↦ k.left) (StructuredArrow.w f))) (by
            ext
            exact Over.w f.right) }
  let H : Over A ⥤ StructuredArrow X (Over.post (X := U) u) :=
    { obj := fun Y ↦ StructuredArrow.mk
        (Y := Over.mk Y.hom.right)
        (Over.homMk Y.left.hom (by exact StructuredArrow.w Y.hom))
      map := fun f ↦ StructuredArrow.homMk
        (Over.homMk f.left.right (by
          exact congrArg (fun k ↦ k.right) (Over.w f))) (by
            ext
            exact StructuredArrow.w f.left) }
  let e : Over A ≌ StructuredArrow X (Over.post (X := U) u) :=
    { functor := H
      inverse := G
      unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
        intros
        ext
        simp [G, H, Iso.refl, Category.comp_id, Category.id_comp])
      counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
        intros
        ext
        simp [G, H, Iso.refl, Category.comp_id, Category.id_comp]) }
  exact IsCofiltered.of_equivalence e

end CategoryTheory
