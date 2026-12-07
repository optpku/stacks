module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ApproximationByPerfectComplexes
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Induction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Permanence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ApproximationByPerfectComplexes.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ApproximationByPerfectComplexes.ElementaryDistinguishedSquare

/-!
# Approximation by perfect complexes on qcqs algebraic spaces

Every quasi-compact, quasi-separated algebraic space admits approximation by
perfect complexes.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace HasApproximationByPerfectComplexes

/-- Every quasi-compact, quasi-separated algebraic space admits approximation by
perfect complexes. -/
theorem of_qcqs {S : Scheme.{u}} (X : AlgebraicSpace S)
    [IsQuasiCompact X] [IsAbsolutelyQuasiSeparated X] :
    HasApproximationByPerfectComplexes X := by
  apply qcqsSpacesEtale_induction_self X
    (fun W ↦ HasApproximationByPerfectComplexes W.left)
  · intro W _
    exact of_isAffine W.left
  · intro U V W j f _ _ _ _ _ _ hU _ _
    have hV : IsQuasiCompact V.left := by
      obtain ⟨T, hT, ⟨e⟩⟩ := (inferInstance : IsAffine V.left).exists_affineScheme
      letI := hT
      exact QuasiCompact.isQuasiCompact e.hom
    letI := hV
    exact of_isElementaryDistinguishedSquare j.left f.left hU

end HasApproximationByPerfectComplexes

end AlgebraicGeometry.AlgebraicSpace
