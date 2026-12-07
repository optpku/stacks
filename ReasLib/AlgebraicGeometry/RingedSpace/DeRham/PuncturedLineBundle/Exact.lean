module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.CanonicalResidue
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The residue sequence of a punctured line bundle

This file defines the residue sequence associated to a weight-zero presentation and
specializes its exactness to the canonical presentation of a punctured line bundle.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
variable [Scheme.Modules.Invertible ℒ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
variable [Scheme.IsRelativeSpectrumOver P]

/-- The weight-zero pushed-forward de Rham complex selected by an explicit presentation. -/
noncomputable abbrev degreeZeroComplex (D : WeightZeroDeRham f ℒ P) :
    CochainComplex (Modules f.toLRSHom.toShHom) ℤ :=
  D.complex

/-- The inclusion whose section images are the actual generated weight-zero forms. -/
noncomputable abbrev zeroInclusion (D : WeightZeroDeRham f ℒ P) :
    degreeZeroComplex f ℒ P D ⟶ pushedForwardDeRham f ℒ P :=
  D.zeroInclusion

/-- The degree-`p` weight-zero homogeneous summand as a subobject of the pushed-forward
forms. -/
noncomputable def degreeZeroForm (D : WeightZeroDeRham f ℒ P) (p : ℤ) :
    Subobject ((pushedForwardDeRham f ℒ P).X p) :=
  @Subobject.mk _ _ _ _ _ (D.zeroInclusion_mono p)

/-- The selected subobject has exactly the section images of the independently generated
weight-zero piece. In particular, choosing another monomorphism with a different image
cannot produce a weight-zero presentation. -/
theorem degreeZeroForm_sections (D : WeightZeroDeRham f ℒ P) (p : ℕ) (U : X.Opens) :
    (SheafOfModules.Subobject.sections (degreeZeroForm f ℒ P D (p : ℤ)) (op U) :
      Set (((pushedForwardDeRham f ℒ P).X (p : ℤ)).val.obj (op U))) =
        puncturedWeightSections f ℒ P p 0 U := by
  letI := D.zeroInclusion_mono (p : ℤ)
  change Set.range (fun m => (Subobject.mk (D.zeroInclusion.f (p : ℤ))).arrow.val.app
    (op U) m) = _
  rw [← D.zeroInclusion_range p U]
  ext m
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨(Subobject.underlyingIso (D.zeroInclusion.f (p : ℤ))).hom.val.app (op U) a, ?_⟩
    change ((Subobject.underlyingIso (D.zeroInclusion.f (p : ℤ))).hom ≫
      D.zeroInclusion.f (p : ℤ)).val.app (op U) a = _
    rw [Subobject.underlyingIso_hom_comp_eq_mk]
  · rintro ⟨a, rfl⟩
    refine ⟨(Subobject.underlyingIso (D.zeroInclusion.f (p : ℤ))).inv.val.app (op U) a, ?_⟩
    change ((Subobject.underlyingIso (D.zeroInclusion.f (p : ℤ))).inv ≫
      (Subobject.mk (D.zeroInclusion.f (p : ℤ))).arrow).val.app (op U) a = _
    rw [Subobject.underlyingIso_arrow]

/-- The inclusion of ordinary relative forms into the selected weight-zero complex. -/
noncomputable abbrev ordinaryInclusion (D : WeightZeroDeRham f ℒ P) :
    ordinaryComplex f ⟶ degreeZeroComplex f ℒ P D :=
  D.ordinaryInclusion

/-- The inclusion of ordinary forms agrees, after the homogeneous inclusion, with the
functorial map to all pushed-forward forms. -/
theorem ordinaryInclusion_zeroInclusion (D : WeightZeroDeRham f ℒ P) :
    ordinaryInclusion f ℒ P D ≫ zeroInclusion f ℒ P D =
      ordinaryToPushedForward f ℒ P := D.ordinaryInclusion_zeroInclusion

/-- The residue morphism from the selected weight-zero complex to ordinary forms shifted
by `-1`. -/
noncomputable abbrev residue (D : WeightZeroDeRham f ℒ P) :
    degreeZeroComplex f ℒ P D ⟶ (ordinaryComplex f)⟦(-1 : ℤ)⟧ :=
  D.residue

/-- Inclusion of ordinary forms followed by residue is zero. -/
theorem inclusion_residue (D : WeightZeroDeRham f ℒ P) :
    ordinaryInclusion f ℒ P D ≫ residue f ℒ P D = 0 := D.inclusion_residue

/-- The residue short complex
`Ωᵧ_[X/S] ⟶ Ωᵧ_[L⋆/S, 0] ⟶ Ωᵧ_[X/S]⟦-1⟧`. -/
noncomputable def sequence (D : WeightZeroDeRham f ℒ P) :
    ShortComplex (CochainComplex (Modules f.toLRSHom.toShHom) ℤ) :=
  ShortComplex.mk (ordinaryInclusion f ℒ P D) (residue f ℒ P D)
    (inclusion_residue f ℒ P D)

/-- The residue sequence of the canonical weight-zero presentation, constructed from
the geometric inputs. -/
noncomputable def canonicalSequence :
    ShortComplex (CochainComplex (Modules f.toLRSHom.toShHom) ℤ) :=
  sequence f ℒ P (WeightZeroDeRham.canonicalPresentation f ℒ P)

/-- The first term of the residue sequence is the ordinary relative de Rham complex. -/
theorem sequence_X₁ (D : WeightZeroDeRham f ℒ P) :
    (sequence f ℒ P D).X₁ = ordinaryComplex f := rfl

/-- The middle term of the residue sequence is the selected weight-zero pushed-forward de
Rham complex. -/
theorem sequence_X₂ (D : WeightZeroDeRham f ℒ P) :
    (sequence f ℒ P D).X₂ = degreeZeroComplex f ℒ P D := rfl

/-- The third term is the ordinary relative de Rham complex shifted by `-1`. -/
theorem sequence_X₃ (D : WeightZeroDeRham f ℒ P) :
    (sequence f ℒ P D).X₃ = (ordinaryComplex f)⟦(-1 : ℤ)⟧ := rfl

/-- Locally, residue sends `dlog(s) ∧ ω` to `ω` under the shift identification. -/
theorem residue_local_formula (D : WeightZeroDeRham f ℒ P)
    (q p : ℤ) (h_qp : q = p + (-1 : ℤ)) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (h_s : IsStalkGenerator ℒ x s) :
    D.dlogWedge q p h_qp x s h_s ≫
        (stalkFunctor f x).map (D.residue.f p) =
      (shiftedFormIso f q p h_qp x).inv := D.residue_dlogWedge q p h_qp x s h_s

/-- The local direct-sum formula is compatible with replacing one generator of `ℒ` by
another. -/
theorem dlogWedge_changeGenerator (D : WeightZeroDeRham f ℒ P)
    (q p : ℤ) (h_qp : q = p + (-1 : ℤ)) (x : X)
    (s t : RingedSpace.stalkModuleCat ℒ x)
    (h_s : IsStalkGenerator ℒ x s) (h_t : IsStalkGenerator ℒ x t) :
    ∃ correction :
        (stalkFunctor f x).obj ((ordinaryComplex f).X q) ⟶
          (stalkFunctor f x).obj ((ordinaryComplex f).X p),
      D.dlogWedge q p h_qp x s h_s =
        correction ≫ (stalkFunctor f x).map (D.ordinaryInclusion.f p) +
          D.dlogWedge q p h_qp x t h_t := D.changeGenerator q p h_qp x s t h_s h_t

end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

/-- The residue sequence associated to an explicit weight-zero presentation of a punctured
line bundle is short exact. -/
theorem puncturedLineBundleSequence_shortExact_of_presentation
    {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
    [Scheme.IsRelativeSpectrumOver P]
    (D : RingedSpace.DeRham.PuncturedLineBundle.WeightZeroDeRham f ℒ P) :
    (RingedSpace.DeRham.PuncturedLineBundle.sequence f ℒ P D).ShortExact := sorry

/-- The canonical residue sequence of a punctured line bundle is short exact. -/
theorem puncturedLineBundleSequence_shortExact
    {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ]
    (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
    [Scheme.IsRelativeSpectrumOver P] :
    (RingedSpace.DeRham.PuncturedLineBundle.canonicalSequence f ℒ P).ShortExact :=
  puncturedLineBundleSequence_shortExact_of_presentation f ℒ P
    (RingedSpace.DeRham.PuncturedLineBundle.WeightZeroDeRham.canonicalPresentation f ℒ P)
