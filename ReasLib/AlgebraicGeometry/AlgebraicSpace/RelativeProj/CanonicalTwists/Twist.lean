module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Descent

/-! # The canonical affine restriction facade

This file gives the canonical name used by the twist consumers for the actual
restriction to the affine-etale basis.  It is definitionally the restriction
functor constructed by `Descent`; the named fully-faithful witness keeps
descent maps tied to that same functor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

variable {S : Scheme.{u}}

/-- The actual restriction of module sheaves to the affine-etale basis. -/
abbrev affineRestriction (P : AlgebraicSpace S) :
    P.Modules ⥤ SheafOfModules.{u} (affineStructureSheaf P) :=
  (affineInclusionRingedHom P).modulePushforward.{u}

/-- The fully faithful witness for the canonical affine restriction. -/
noncomputable def affineRestrictionFullyFaithful (P : AlgebraicSpace S) :
    (affineRestriction P).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (affineRestriction P)

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
