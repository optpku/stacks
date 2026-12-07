module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.ExactSequence
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

noncomputable section

universe u

namespace StacksProject

open AlgebraicGeometry AlgebraicGeometry.RelativePicard

variable (𝒞 : SchAlphaBigSite.{u, u + 1} Scheme.fppfPrecoverage)
  {S : 𝒞.carrier}

/- The site is the actual `Sch_α` presentation fixed in Tag 0B9L.
The structure-sheaf premise quantifies only over `Over S` in this carrier.
The Picard classes, maps, sheafification unit and basepoint are those of
`RelativePicard.Chosen`, restricted from the shared Picard presheaf. -/

@[stacks 0B9N] #check
  (Chosen.picardPullback_injective_of_structureSheafPushforward_iso
    𝒞.toChosenBigSite (S := S))

@[stacks 0B9N] #check
  (Chosen.toSheafify_eq_basepoint_iff_mem_range_picardPullback
    𝒞.toChosenBigSite (S := S))

@[stacks 0B9N] #check
  (Chosen.toSheafify_surjective_of_structureSheafPushforward_iso_of_splitEpi
    𝒞.toChosenBigSite (S := S))

@[stacks 0B9N] #check
  (Chosen.picardPullback_pullbackFst_leftInverse
    𝒞.toChosenBigSite (S := S))

end StacksProject
