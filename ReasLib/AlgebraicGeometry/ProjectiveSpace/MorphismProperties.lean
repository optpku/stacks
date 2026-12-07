module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProjectiveSpace

universe u

/-- The integral projective-space model is proper over the terminal scheme. -/
private theorem integralModel_isProper (n : ℕ) :
    IsProper (terminal.from (scheme (ULift.{u} ℤ) n)) := by
  classical
  letI : Algebra.FiniteType (grading (ULift.{u} ℤ) n 0)
      (MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ)) := by
    refine ⟨⟨Finset.univ.image
      (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) (ULift.{u} ℤ)), ?_⟩⟩
    simpa using coordinates_generate (R := ULift.{u} ℤ) n
  let e := specULiftZIsTerminal.uniqueUpToIso (terminalIsTerminal (C := Scheme.{u}))
  haveI : IsProper (toSpec (ULift.{u} ℤ) n) := by
    dsimp [toSpec]
    infer_instance
  rw [show terminal.from (scheme (ULift.{u} ℤ) n) =
    toSpec (ULift.{u} ℤ) n ≫ e.hom from Subsingleton.elim _ _]
  infer_instance

/-- The canonical projection from projective `n`-space over a scheme is of finite type. -/
instance toBase_finiteType (n : ℕ) (S : Scheme.{u}) :
    Scheme.Hom.FiniteType (toBase n S) := by
  letI := integralModel_isProper n
  haveI : IsProper (toBase n S) := by
    change IsProper (pullback.fst (terminal.from S)
      (terminal.from (scheme (ULift.{u} ℤ) n)))
    infer_instance
  infer_instance

/-- The canonical projection from projective `n`-space over a scheme is smooth. -/
instance toBase_smooth (n : ℕ) (S : Scheme.{u}) : Smooth (toBase n S) := by
  let eZ := specULiftZIsTerminal.uniqueUpToIso (terminalIsTerminal (C := Scheme.{u}))
  haveI : Smooth (terminal.from (scheme (ULift.{u} ℤ) n)) := by
    rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) _
      (iSup_coordinateBasicOpen_eq_top (R := ULift.{u} ℤ) n)]
    intro i
    let e := Proj.basicOpenIsoSpec (grading (ULift.{u} ℤ) n)
        (coordinate (R := ULift.{u} ℤ) n i)
        (MvPolynomial.isHomogeneous_X (ULift.{u} ℤ) i) Nat.zero_lt_one ≪≫
      (Scheme.Spec.mapIso
        (CoordinateChart.ringEquiv (R := ULift.{u} ℤ) n i
          Equiv.ulift.symm).toCommRingCatIso.op).symm
    let p := Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MvPolynomial (ULift.{u} (Fin n)) (ULift.{u} ℤ))))
    haveI : Smooth p := by
      apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
    rw [show (coordinateBasicOpen (R := ULift.{u} ℤ) n i).1.ι ≫
        terminal.from (scheme (ULift.{u} ℤ) n) = e.hom ≫ p ≫ eZ.hom from
      Subsingleton.elim _ _]
    rw [MorphismProperty.cancel_left_of_respectsIso (P := @Smooth) e.hom]
    change Smooth (p ≫ eZ.hom)
    exact (MorphismProperty.cancel_right_of_respectsIso (P := @Smooth) p eZ.hom).mpr
      inferInstance
  change Smooth (pullback.fst (terminal.from S)
    (terminal.from (scheme (ULift.{u} ℤ) n)))
  infer_instance

/-- The canonical projection from projective `n`-space over a scheme is separated. -/
instance toBase_isSeparated (n : ℕ) (S : Scheme.{u}) : IsSeparated (toBase n S) := by
  letI := integralModel_isProper n
  change IsSeparated (pullback.fst (terminal.from S)
    (terminal.from (scheme (ULift.{u} ℤ) n)))
  infer_instance

/-- The canonical projection from projective `n`-space over a scheme is universally closed. -/
instance toBase_universallyClosed (n : ℕ) (S : Scheme.{u}) :
    UniversallyClosed (toBase n S) := by
  letI := integralModel_isProper n
  change UniversallyClosed (pullback.fst (terminal.from S)
    (terminal.from (scheme (ULift.{u} ℤ) n)))
  infer_instance

end AlgebraicGeometry.ProjectiveSpace
