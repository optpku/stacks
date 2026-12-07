module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Tensor

/-!
# Coherence of twists on a projective spectrum

This leaf records the generic closure of coherent modules under tensoring by
an actual twist from `ProjTwistPresentation`, assuming that twist is coherent.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u

namespace AlgebraicGeometry.ProjTwistPresentation

variable {A sigma : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
variable {calA : Nat -> sigma} [GradedRing calA]
variable [IsLocallyNoetherian (Proj calA)]

/-- Tensoring a coherent module by a coherent actual twist is coherent.
A presentation only guarantees quasi-coherence of its twists, so coherence of the
twist in the specified degree is an explicit hypothesis (Stacks Tag 01Y2). -/
theorem tensorTwist_isCoherent
    (P : ProjTwistPresentation calA) (F : (Proj calA).Modules) [F.IsCoherent] (d : Int)
    [(P.actualTwist d).IsCoherent] :
    (P.tensorTwist F d).IsCoherent :=
  Scheme.Modules.isCoherent_tensor

end AlgebraicGeometry.ProjTwistPresentation
