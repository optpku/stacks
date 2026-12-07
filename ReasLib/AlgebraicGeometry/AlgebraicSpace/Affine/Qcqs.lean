module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.AbsoluteAffineDiagonal

/-!
# Quasi-compactness and quasi-separatedness of affine morphisms

Affine morphisms of algebraic spaces are quasi-compact and quasi-separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Affine

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

private theorem isQuasiCompact_of_isAffine (X : AlgebraicSpace S) [IsAffine X] :
    IsQuasiCompact X := by
  obtain ⟨T, hT, ⟨e⟩⟩ := IsAffine.spec X
  letI := hT
  exact IsQuasiCompact.of_iso e.symm

/-- An affine morphism of algebraic spaces is quasi-compact. -/
instance quasiCompact (f : X ⟶ Y) [Affine f] : QuasiCompact f :=
  (QuasiCompact.iff_forall_affine f).mpr (by
    intro Z _ g
    letI : IsAffine (Limits.pullback f g) := inferInstance
    exact isQuasiCompact_of_isAffine _)

/-- An affine morphism of algebraic spaces is quasi-separated. -/
instance quasiSeparated (f : X ⟶ Y) [Affine f] : QuasiSeparated f :=
  (QuasiSeparated.iff_forallAffineSpace f).mpr (by
    intro Z _ P g pZ pX h
    letI : IsAffine P := Affine.spec h
    infer_instance)

end AlgebraicGeometry.AlgebraicSpace.Affine
