module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.AffineOpenComposition
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Basis.Basic
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionRing

/-!
# Realizations of relative projective spectra

This module constructs basis-indexed scheme gluing data from compatible projective spectra of
graded section-ring models on affine opens.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- The basis-indexed gluing datum whose local scheme over an affine open `U` is the projective
spectrum of a compatible graded-ring model for the nonnegative sections of `𝒜` on `U`. -/
noncomputable def relativeProjGluingDataOfSections
    {S : Scheme.{u}}
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (A σ : S.affineOpens → Type u)
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (model : ∀ (U : S.affineOpens) (d : ℕ),
      (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d)
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel
        (sectionGrading U) 𝒜 U (model U))
    (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
      (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
    (sectionRestrict_spec :
      ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
        (d : ℕ) (x : sectionGrading U' d),
        model U d
            ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model U' d).symm x)) =
          (sectionRestrict h).gradedAddHom d x) :
    BasisSchemeGluing S where
  ι := S.affineOpens
  U U := U
  isBasis := by
    rw [Subtype.range_coe]
    exact S.isBasis_affineOpens
  X U := Proj (sectionGrading U)
  f U := AffineOpenSectionProj.toAffineOpen
    (sectionGrading U) 𝒜 U (model U) (hModel U)
  rho {U U'} h :=
    let hTop := AffineOpenSectionProj.domain_eq_top
      (sectionGrading U) (sectionGrading U') h 𝒜 hqc
      (model U) (model U') (hModel U) (hModel U')
      (sectionRestrict h) (sectionRestrict_spec h)
    projMapOnTarget (sectionRestrict h)
      (projMapMap (sectionRestrict h)) hTop
  isPullback_rho {U U'} h := by
    first
    | exact AffineOpenSectionProj.isPullback
        (sectionGrading U) (sectionGrading U') h 𝒜 hqc
        (model U) (model U') (hModel U) (hModel U')
        (sectionRestrict h) (sectionRestrict_spec h)
    | obtain ⟨PU, _⟩ := ProjTwistPresentation.exists_serrePresentation (sectionGrading U)
      obtain ⟨PU', _⟩ := ProjTwistPresentation.exists_serrePresentation (sectionGrading U')
      exact AffineOpenSectionProj.isPullback
        (sectionGrading U) (sectionGrading U') h 𝒜 hqc
        (model U) (model U') (hModel U) (hModel U')
        PU PU' (sectionRestrict h) (sectionRestrict_spec h)
  cocycle {U U' U''} h h' := by
    let hTop := AffineOpenSectionProj.domain_eq_top
      (sectionGrading U) (sectionGrading U') h 𝒜 hqc
      (model U) (model U') (hModel U) (hModel U')
      (sectionRestrict h) (sectionRestrict_spec h)
    let hTop' := AffineOpenSectionProj.domain_eq_top
      (sectionGrading U') (sectionGrading U'') h' 𝒜 hqc
      (model U') (model U'') (hModel U') (hModel U'')
      (sectionRestrict h') (sectionRestrict_spec h')
    let hTopComp := AffineOpenSectionProj.domain_eq_top
      (sectionGrading U) (sectionGrading U'') (h.trans h') 𝒜 hqc
      (model U) (model U'') (hModel U) (hModel U'')
      (sectionRestrict (h.trans h')) (sectionRestrict_spec (h.trans h'))
    first
    | exact affineOpenSectionProj_map_comp
          (sectionGrading U) (sectionGrading U') (sectionGrading U'')
          𝒜 hqc h h'
          (fun d ↦ (model U d).toEquiv)
          (fun d ↦ (model U' d).toEquiv)
          (fun d ↦ (model U'' d).toEquiv)
          (sectionRestrict h) (sectionRestrict_spec h)
          (sectionRestrict h') (sectionRestrict_spec h')
          (sectionRestrict (h.trans h')) (sectionRestrict_spec (h.trans h'))
          hTop hTop' hTopComp
    | obtain ⟨PU, _⟩ := ProjTwistPresentation.exists_serrePresentation (sectionGrading U)
      obtain ⟨PU', _⟩ := ProjTwistPresentation.exists_serrePresentation (sectionGrading U')
      obtain ⟨PU'', _⟩ := ProjTwistPresentation.exists_serrePresentation (sectionGrading U'')
      exact affineOpenSectionProj_map_comp
          (sectionGrading U) (sectionGrading U') (sectionGrading U'')
          PU PU' PU''
          𝒜 hqc h h'
          (fun d ↦ (model U d).toEquiv)
          (fun d ↦ (model U' d).toEquiv)
          (fun d ↦ (model U'' d).toEquiv)
          (sectionRestrict h) (sectionRestrict_spec h)
          (sectionRestrict h') (sectionRestrict_spec h')
          (sectionRestrict (h.trans h')) (sectionRestrict_spec (h.trans h'))
          hTop hTop' hTopComp

/-- The canonical scheme gluing datum of affine section models, independent of twist presentations. -/
noncomputable abbrev relativeProjGluingData
    {S : Scheme.{u}}
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (A σ : S.affineOpens → Type u)
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (model : ∀ (U : S.affineOpens) (d : ℕ),
      (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d)
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel
        (sectionGrading U) 𝒜 U (model U))
    (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
      (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
    (sectionRestrict_spec :
      ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
        (d : ℕ) (x : sectionGrading U' d),
        model U d
            ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model U' d).symm x)) =
          (sectionRestrict h).gradedAddHom d x) :
    BasisSchemeGluing S :=
  relativeProjGluingDataOfSections 𝒜 hqc A σ sectionGrading model hModel
    sectionRestrict sectionRestrict_spec

/-- An equipped relative-projective-spectrum realization consists of a scheme over the base,
its structure morphism, and compatible identifications with the affine projective models. -/
abbrev RelativeProjRealization
    {S : Scheme.{u}}
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (A σ : S.affineOpens → Type u)
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (model : ∀ (U : S.affineOpens) (d : ℕ),
      (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d)
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel
        (sectionGrading U) 𝒜 U (model U))
    (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
      (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
    (sectionRestrict_spec :
      ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
        (d : ℕ) (x : sectionGrading U' d),
        model U d
            ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model U' d).symm x)) =
          (sectionRestrict h).gradedAddHom d x) :=
  (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
    sectionRestrict sectionRestrict_spec).Realization

/-- The scheme underlying an equipped relative-projective-spectrum realization. -/
abbrev relativeProj
    {S : Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ}
    [𝒜.IsCommutative]
    {hqc : 𝒜.IsQuasicoherent}
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {model : ∀ (U : S.affineOpens) (d : ℕ),
      (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d}
    {hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel
        (sectionGrading U) 𝒜 U (model U)}
    {sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
      (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U}
    {sectionRestrict_spec :
      ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
        (d : ℕ) (x : sectionGrading U' d),
        model U d
            ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model U' d).symm x)) =
          (sectionRestrict h).gradedAddHom d x}
    (R : RelativeProjRealization 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec) : Scheme.{u} :=
  R.Y

/-- The structural morphism from an equipped relative projective spectrum to its base scheme. -/
abbrev relativeProjπ
    {S : Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ}
    [𝒜.IsCommutative]
    {hqc : 𝒜.IsQuasicoherent}
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {model : ∀ (U : S.affineOpens) (d : ℕ),
      (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d}
    {hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel
        (sectionGrading U) 𝒜 U (model U)}
    {sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
      (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U}
    {sectionRestrict_spec :
      ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
        (d : ℕ) (x : sectionGrading U' d),
        model U d
            ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model U' d).symm x)) =
          (sectionRestrict h).gradedAddHom d x}
    (R : RelativeProjRealization 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec) : relativeProj R ⟶ S :=
  R.toBase

namespace RelativeProjRealization

/-- Construct the relative projective spectrum from its affine section models by the
relative-gluing colimit. No realization is selected from an existence theorem. -/
noncomputable def glue
    {S : Scheme.{u}}
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ)
    [𝒜.IsCommutative]
    (hqc : 𝒜.IsQuasicoherent)
    (A σ : S.affineOpens → Type u)
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    (sectionGrading : ∀ U : S.affineOpens, ℕ → σ U)
    [∀ U, GradedRing (sectionGrading U)]
    (model : ∀ (U : S.affineOpens) (d : ℕ),
      (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d)
    (hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel
        (sectionGrading U) 𝒜 U (model U))
    (sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
      (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U)
    (sectionRestrict_spec :
      ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
        (d : ℕ) (x : sectionGrading U' d),
        model U d
            ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model U' d).symm x)) =
          (sectionRestrict h).gradedAddHom d x) :
    RelativeProjRealization 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec :=
  BasisSchemeGluing.Realization.glue
    (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec)

/-- Forgetting the chosen affine-local identifications gives the underlying realization
property for the structural morphism. -/
theorem realizes
    {S : Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ}
    [𝒜.IsCommutative]
    {hqc : 𝒜.IsQuasicoherent}
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {model : ∀ (U : S.affineOpens) (d : ℕ),
      (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d}
    {hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel
        (sectionGrading U) 𝒜 U (model U)}
    {sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
      (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U}
    {sectionRestrict_spec :
      ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
        (d : ℕ) (x : sectionGrading U' d),
        model U d
            ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model U' d).symm x)) =
          (sectionRestrict h).gradedAddHom d x}
    (R : RelativeProjRealization 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec) :
    (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec).Realizes (relativeProjπ R) :=
  BasisSchemeGluing.Realization.realizes
    (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec) R

section Descent

variable
    {S : Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ}
    [𝒜.IsCommutative]
    {hqc : 𝒜.IsQuasicoherent}
    {A σ : S.affineOpens → Type u}
    [∀ U, CommRing (A U)] [∀ U, SetLike (σ U) (A U)]
    [∀ U, AddSubgroupClass (σ U) (A U)]
    {sectionGrading : ∀ U : S.affineOpens, ℕ → σ U}
    [∀ U, GradedRing (sectionGrading U)]
    {model : ∀ (U : S.affineOpens) (d : ℕ),
      (𝒜 (Int.ofNat d)).val.obj (Opposite.op (U : S.Opens)) ≃+ sectionGrading U d}
    {hModel : ∀ U : S.affineOpens,
      AffineOpenSectionProj.IsAffineOpenSectionModel
        (sectionGrading U) 𝒜 U (model U)}
    {sectionRestrict : ∀ ⦃U U' : S.affineOpens⦄,
      (U : S.Opens) ≤ (U' : S.Opens) → sectionGrading U' →+*ᵍ sectionGrading U}
    {sectionRestrict_spec :
      ∀ ⦃U U' : S.affineOpens⦄ (h : (U : S.Opens) ≤ (U' : S.Opens))
        (d : ℕ) (x : sectionGrading U' d),
        model U d
            ((((𝒜 (Int.ofNat d)).val.map (homOfLE h).op).hom)
              ((model U' d).symm x)) =
          (sectionRestrict h).gradedAddHom d x}
    (R : RelativeProjRealization 𝒜 hqc A σ sectionGrading model hModel
      sectionRestrict sectionRestrict_spec)

/-- The affine Proj chart inclusion supplied by the equipped realization. -/
abbrev chartι (U : S.affineOpens) : Proj (sectionGrading U) ⟶ relativeProj R :=
  BasisSchemeGluing.Realization.chartι R U

/-- Descend a compatible family of full morphisms on the affine Proj charts.
The compatibility is with the actual transitions of the section-model gluing datum. -/
abbrev desc {Z : Scheme.{u}} (m : ∀ U, Proj (sectionGrading U) ⟶ Z)
    (hm : ∀ ⦃U V : S.affineOpens⦄ (h : (U : S.Opens) ≤ (V : S.Opens)),
      (relativeProjGluingData 𝒜 hqc A σ sectionGrading model hModel
        sectionRestrict sectionRestrict_spec).rho h ≫ m V = m U) :
    relativeProj R ⟶ Z :=
  BasisSchemeGluing.Realization.desc R m hm

end Descent

end RelativeProjRealization

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.RelativeProjRealization.CanonicalSections

open RelativeProjAffineSectionRing Opposite
open scoped DirectSum

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}}
variable (A : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf ℤ)
variable [A.IsCommutative]

/-- The actual nonnegative section ring on each affine open. -/
abbrev sectionRing (U : S.affineOpens) :=
  OpenSections.ring (nonnegativeAlgebra A) (U : S.Opens)

/-- The grading consists of the actual homogeneous DirectSum inclusions. -/
abbrev sectionGrading (U : S.affineOpens) :=
  OpenSections.grading (nonnegativeAlgebra A) (U : S.Opens)

/-- A homogeneous section is included into the direct sum; the inverse reads its coordinate. -/
def model (U : S.affineOpens) (n : ℕ) :
    (A (Int.ofNat n)).val.obj (op (U : S.Opens)) ≃+ sectionGrading A U n where
  toFun x := ⟨DirectSum.of _ n x, ⟨x, rfl⟩⟩
  invFun x := x.1 n
  left_inv x := by simp
  right_inv x := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := x.2
    change DirectSum.of _ n (x.1 n) = x.1
    simp only [← ha, DirectSum.of_eq_same]
  map_add' x y := Subtype.ext (map_add _ x y)

/-- The decomposition is the coordinatewise homogeneous inclusion, with no selection. -/
instance decomposition (U : S.affineOpens) : DirectSum.Decomposition (sectionGrading A U) where
  decompose' := DirectSum.congrAddEquiv (model A U)
  left_inv := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n a =>
      change (DirectSum.coeAddMonoidHom (sectionGrading A U))
        (DirectSum.map (fun n ↦ (model A U n).toAddMonoidHom) (DirectSum.of _ n a)) = _
      rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
      rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  right_inv := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of n a =>
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, rfl⟩ := ha
      rw [DirectSum.coeAddMonoidHom_of]
      change DirectSum.map (fun n ↦ (model A U n).toAddMonoidHom)
        (DirectSum.of _ n b) = _
      rw [DirectSum.map_of]
      rfl
    | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy

instance gradedMonoid (U : S.affineOpens) : SetLike.GradedMonoid (sectionGrading A U) where
  one_mem := ⟨A.one (op (U : S.Opens)), rfl⟩
  mul_mem := by
    rintro i j x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (DirectSum.of_mul_of a b).symm⟩

instance gradedRing (U : S.affineOpens) : GradedRing (sectionGrading A U) :=
  { decomposition A U, gradedMonoid A U with }

private theorem transportBilinear_apply_heq
    {R J M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    (F : J → Type*) [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    {a b : J} (h : a = b) (f : M →ₗ[R] N →ₗ[R] F a) (x : M) (y : N) :
    HEq ((Eq.mp (congrArg (fun j ↦ M →ₗ[R] N →ₗ[R] F j) h) f) x y) (f x y) := by
  cases h
  rfl

/-- The canonical section inclusions preserve the sheaf unit and homogeneous products. -/
theorem model_compatible (U : S.affineOpens) :
    AffineOpenSectionProj.IsAffineOpenSectionModel
      (sectionGrading A U) A U (model A U) := by
  constructor
  · apply Subtype.ext
    rfl
  · intro d e x y
    have hv : (model A U (d + e)).symm
        ((SetLike.gMul (sectionGrading A U)).mul (model A U d x) (model A U e y)) =
        (nonnegativeAlgebra A).mul (op (U : S.Opens)) d e x y := by
      change (DirectSum.of (OpenSections.degree (nonnegativeAlgebra A) (U : S.Opens)) d x *
        DirectSum.of (OpenSections.degree (nonnegativeAlgebra A) (U : S.Opens)) e y) (d + e) = _
      rw [DirectSum.of_mul_of, DirectSum.of_eq_same]
      rfl
    rw [hv]
    exact (transportBilinear_apply_heq
      (fun k : ℤ ↦ (A k).val.obj (op (U : S.Opens)))
      ((Nat.castAddMonoidHom ℤ).map_add d e).symm
      (A.mul (op (U : S.Opens)) (d : ℤ) (e : ℤ)) x y).symm

/-- Restriction is the original section restriction in every homogeneous coordinate. -/
def sectionRestrict {U V : S.affineOpens} (h : (U : S.Opens) ≤ (V : S.Opens)) :
    sectionGrading A V →+*ᵍ sectionGrading A U where
  toRingHom := OpenSections.restriction (nonnegativeAlgebra A) (V : S.Opens) h
  map_mem := fun hx ↦ OpenSections.restriction_mem _ _ h _ hx

@[simp]
theorem sectionRestrict_spec {U V : S.affineOpens} (h : (U : S.Opens) ≤ (V : S.Opens))
    (n : ℕ) (x : sectionGrading A V n) :
    model A U n ((((A (Int.ofNat n)).val.map (homOfLE h).op).hom)
      ((model A V n).symm x)) = (sectionRestrict A h).gradedAddHom n x := by
  apply Subtype.ext
  obtain ⟨a, ha⟩ := x.2
  change DirectSum.of _ n
    ((((A (Int.ofNat n)).val.map (homOfLE h).op).hom) (x.1 n)) =
      OpenSections.restriction _ _ h x.1
  simp only [← ha, DirectSum.of_eq_same, OpenSections.restriction_of]
  rfl

/-- Standard gluing data determined entirely by the given algebra sheaf. -/
abbrev datum (hqc : A.IsQuasicoherent) : BasisSchemeGluing S :=
  relativeProjGluingData A hqc (sectionRing A)
    (fun U ↦ AddSubgroup (sectionRing A U)) (sectionGrading A) (model A)
    (model_compatible A) (fun {_ _} h ↦ sectionRestrict A h)
    (fun {_ _} h ↦ sectionRestrict_spec A h)

/-- The standard relative Proj, constructed by gluing the actual affine section spectra. -/
def realization (hqc : A.IsQuasicoherent) : (datum A hqc).Realization :=
  RelativeProjRealization.glue A hqc (sectionRing A)
    (fun U ↦ AddSubgroup (sectionRing A U)) (sectionGrading A) (model A)
    (model_compatible A) (fun {_ _} h ↦ sectionRestrict A h)
    (fun {_ _} h ↦ sectionRestrict_spec A h)

/-- The standard structural morphism. -/
abbrev π (hqc : A.IsQuasicoherent) := (realization A hqc).toBase

/-- The standard transition is induced by actual restriction of homogeneous sections. -/
abbrev rho (hqc : A.IsQuasicoherent) {U V : S.affineOpens}
    (h : (U : S.Opens) ≤ (V : S.Opens)) := (datum A hqc).rho h

/-- The full natural domain for the actual restriction of section rings. -/
theorem sectionRestrict_domain_eq_top (hqc : A.IsQuasicoherent) {U V : S.affineOpens}
    (h : (U : S.Opens) ≤ (V : S.Opens)) : projMapDomain (sectionRestrict A h) = ⊤ :=
  AffineOpenSectionProj.domain_eq_top (sectionGrading A U) (sectionGrading A V) h A hqc
    (model A U) (model A V) (model_compatible A U) (model_compatible A V)
    (sectionRestrict A h) (sectionRestrict_spec A h)

/-- The standard transition is exactly the full Proj map of actual homogeneous restriction. -/
theorem rho_eq_sectionRestrict (hqc : A.IsQuasicoherent) {U V : S.affineOpens}
    (h : (U : S.Opens) ≤ (V : S.Opens)) :
    rho A hqc h = projMapOnTarget (sectionRestrict A h) (projMapMap (sectionRestrict A h))
      (sectionRestrict_domain_eq_top A hqc h) := rfl

/-- The standard transitions obey the cocycle law on all nested affine opens. -/
theorem rho_cocycle (hqc : A.IsQuasicoherent) {U V W : S.affineOpens}
    (h : (U : S.Opens) ≤ (V : S.Opens)) (h' : (V : S.Opens) ≤ (W : S.Opens)) :
    rho A hqc (h.trans h') = rho A hqc h ≫ rho A hqc h' := (datum A hqc).cocycle h h'

@[reassoc (attr := simp)]
theorem rho_chartι (hqc : A.IsQuasicoherent) {U V : S.affineOpens}
    (h : (U : S.Opens) ≤ (V : S.Opens)) :
    rho A hqc h ≫ (realization A hqc).chartι V = (realization A hqc).chartι U :=
  BasisSchemeGluing.Realization.rho_chartι _ h

end AlgebraicGeometry.Scheme.RelativeProjRealization.CanonicalSections
