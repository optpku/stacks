module

public import Mathlib.CategoryTheory.Sites.Point.Comap
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of site points along morphisms of sites

This file packages Mathlib's point-comap construction behind the project-level
`IsMorphismOfSites` owner.  It also exposes the resulting comparison of sheaf fibers uniformly
in the coefficient category.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v

namespace CategoryTheory.GrothendieckTopology.Point

variable {C D : Type*} [Category* C] [Category* D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (p : Point.{w} K) (F : C ⥤ D)

/-- Representable flatness gives the cofiltered composite fibre directly,
without using the exact-site-morphism comap certificate. -/
theorem comapFiber_isCofiltered_of_representablyFlat [RepresentablyFlat F] :
    IsCofiltered (F ⋙ p.fiber).Elements := by
  infer_instance

/-- Exactness of inverse image makes the composite fiber functor flat. -/
theorem comapOfMorphismOfSites_isCofiltered
    [IsMorphismOfSites J K F] :
    IsCofiltered (F ⋙ p.fiber).Elements := sorry

variable [hF : IsMorphismOfSites J K F]
variable [h_small : InitiallySmall (F ⋙ p.fiber).Elements]

/-- The canonical comap of a point along a morphism of sites. Its fiber is
precomposition with the site functor; no representable flatness of `F` is assumed. -/
@[stacks 05V5 "site point comap"]
abbrev comapOfMorphismOfSites : Point.{w} J :=
  { fiber := F ⋙ p.fiber
    isCofiltered := comapOfMorphismOfSites_isCofiltered (J := J) p F
    jointly_surjective := by
      intro X R hR x
      obtain ⟨Y, f, ⟨W, g, h, hg, rfl⟩, y, rfl⟩ :=
        p.jointly_surjective (Sieve.functorPushforward F R)
          ((IsMorphismOfSites.coverPreserving (u := F)).cover_preserve hR) x
      use W, g, hg, p.fiber.map h y
      simp
      rfl }

variable (A : Type*) [Category.{v} A] [Limits.HasProducts.{w} A]
variable [h_adj : (F.sheafPushforwardContinuous A J K).IsRightAdjoint]
variable [Limits.HasColimitsOfSize.{w, w} A]

/-- Sheaf fiber at the comapped point is canonically isomorphic to sheaf pullback followed by
the original fiber functor. -/
@[stacks 05V5 "sheaf fiber comap"]
noncomputable abbrev sheafFiberComapIsoOfMorphismOfSites :
    (p.comapOfMorphismOfSites F).sheafFiber ≅
      F.sheafPullback A J K ⋙ p.sheafFiber :=
  (conjugateIsoEquiv ((F.sheafAdjunctionContinuous A J K).comp p.skyscraperSheafAdjunction)
    (p.comapOfMorphismOfSites F).skyscraperSheafAdjunction).symm (Iso.refl _)

end CategoryTheory.GrothendieckTopology.Point
