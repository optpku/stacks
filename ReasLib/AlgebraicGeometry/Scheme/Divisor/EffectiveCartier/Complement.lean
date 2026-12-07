module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal.Complement
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Retrocompact

/-!
# Complements of effective Cartier divisors

This file records affineness and scheme-theoretic density of the open complement of an effective
Cartier divisor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.IsEffectiveCartierDivisor

/-- The inclusion of the open complement of an effective Cartier divisor is affine. -/
theorem isAffineHom_closedImmersionComplement {S D : Scheme.{u}} (i : D ⟶ S)
    [AlgebraicGeometry.IsEffectiveCartierDivisor i] :
    IsAffineHom (closedImmersionComplement i).ι := by
  infer_instance

/-- The open complement of an effective Cartier divisor is scheme-theoretically dense. -/
theorem schemeTheoreticallyDense_closedImmersionComplement {S D : Scheme.{u}} (i : D ⟶ S)
    [AlgebraicGeometry.IsEffectiveCartierDivisor i] :
    schemeTheoreticallyDense (closedImmersionComplement i) := sorry

end AlgebraicGeometry.IsEffectiveCartierDivisor

namespace AlgebraicGeometry

/-- A locally principal closed subscheme with scheme-theoretically dense complement is an
effective Cartier divisor. Locally, injectivity into the localization at a generator forces
that generator to be a nonzerodivisor. No finiteness or Noetherian hypothesis is needed. -/
theorem IsEffectiveCartierDivisor.of_locallyPrincipal_of_dense_complement
    {S D : Scheme.{u}} (i : D ⟶ S) [IsLocallyPrincipalClosedSubscheme i]
    (hdense : schemeTheoreticallyDense (closedImmersionComplement i)) :
    IsEffectiveCartierDivisor i := sorry

namespace Scheme.IdealSheafData

variable {S : Scheme.{u}}

/-- Taking the complement of an ideal support commutes with pullback along the specified
morphism. In particular a boundary ideal remains a boundary ideal of the inverse-image open. -/
@[simp]
theorem openComplement_comap {X : Scheme.{u}} (I : S.IdealSheafData) (f : X ⟶ S) :
    (I.comap f).openComplement = f ⁻¹ᵁ I.openComplement := by
  ext x
  change x ∉ (I.comap f).support ↔ f x ∉ I.support
  rw [support_comap]
  rfl

/-- The support complement of specified ideal-sheaf data is the complement of its canonical
closed immersion. This identifies the two existing constructions without choosing an ideal. -/
@[simp]
theorem openComplement_eq_closedImmersionComplement (I : S.IdealSheafData) :
    I.openComplement = closedImmersionComplement I.subschemeι := by
  ext x
  change x ∉ I.support ↔ x ∉ Set.range I.subschemeι
  rw [I.range_subschemeι]
  rfl

/-- The canonical identification of the complement of a specified boundary ideal with its
specified open. Both maps are transports along equality of opens, not chosen isomorphisms. -/
def boundaryComplementIso (I : S.IdealSheafData) (U : S.Opens)
    (hboundary : I.openComplement = U) : I.openComplement.toScheme ≅ U.toScheme :=
  eqToIso (congrArg (fun V : S.Opens ↦ V.toScheme) hboundary)

/-- The boundary-complement comparison is a morphism over the ambient scheme. -/
@[reassoc (attr := simp)]
theorem boundaryComplementIso_hom_ι (I : S.IdealSheafData) (U : S.Opens)
    (hboundary : I.openComplement = U) :
    (I.boundaryComplementIso U hboundary).hom ≫ U.ι = I.openComplement.ι := by
  subst U
  simp [boundaryComplementIso]

/-- Local principality already suffices for affineness of the ideal-support complement. -/
theorem isAffineHom_openComplement (I : S.IdealSheafData)
    [IsLocallyPrincipalClosedSubscheme I.subschemeι] :
    IsAffineHom I.openComplement.ι := by
  rw [openComplement_eq_closedImmersionComplement]
  infer_instance

/-- The support complement of an effective Cartier ideal is scheme-theoretically dense. -/
theorem schemeTheoreticallyDense_openComplement (I : S.IdealSheafData)
    [IsEffectiveCartierDivisor I.subschemeι] :
    schemeTheoreticallyDense I.openComplement := by
  rw [openComplement_eq_closedImmersionComplement]
  exact IsEffectiveCartierDivisor.schemeTheoreticallyDense_closedImmersionComplement _

/-- The effective-Cartier boundary criterion separates local principality from density.
It applies to arbitrary schemes, hence in particular to qcqs schemes and quasi-compact opens. -/
theorem isEffectiveCartierDivisor_iff_locallyPrincipal_and_dense_openComplement
    (I : S.IdealSheafData) :
    IsEffectiveCartierDivisor I.subschemeι ↔
      IsLocallyPrincipalClosedSubscheme I.subschemeι ∧
        schemeTheoreticallyDense I.openComplement := by
  constructor
  · intro h
    letI := h
    exact ⟨inferInstance, I.schemeTheoreticallyDense_openComplement⟩
  · rintro ⟨hprincipal, hdense⟩
    letI := hprincipal
    apply IsEffectiveCartierDivisor.of_locallyPrincipal_of_dense_complement
    rwa [← openComplement_eq_closedImmersionComplement]

/-- A specified locally principal boundary ideal of a scheme-theoretically dense open defines
an effective Cartier divisor. The ideal and its closed subscheme are retained verbatim; no
existence proposition is used to select geometric data. Density is an essential hypothesis. -/
theorem isEffectiveCartierDivisor_of_boundary
    (I : S.IdealSheafData) (U : S.Opens)
    (hboundary : I.openComplement = U)
    [IsLocallyPrincipalClosedSubscheme I.subschemeι]
    (hdense : schemeTheoreticallyDense U) :
    IsEffectiveCartierDivisor I.subschemeι := by
  apply (I.isEffectiveCartierDivisor_iff_locallyPrincipal_and_dense_openComplement).2
  exact ⟨inferInstance, hboundary.symm ▸ hdense⟩

end Scheme.IdealSheafData

/-- A quasi-compact open of a qcqs scheme admits a finite-type boundary ideal. This is an
existence theorem only: callers supplying geometric data must specify the ideal, rather than
selecting it from this proposition. Cartier-ness is supplied separately by a blowup or the
local-principality and density criterion above. -/
theorem Scheme.exists_finiteType_boundaryIdeal
    {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (U : S.Opens) [QuasiCompact U.ι] :
    ∃ I : S.IdealSheafData, I.IsFiniteType ∧ I.openComplement = U := by
  letI : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace U.ι
  have hcompact : IsCompact (U : Set S) := by
    rw [← Scheme.Opens.range_ι]
    exact isCompact_range U.ι.continuous
  obtain ⟨I, hfinite, hsupport⟩ := (Scheme.retrocompactOpen_tfae U).out 1 3 |>.mp hcompact
  refine ⟨I, hfinite, ?_⟩
  ext x
  change x ∉ I.support ↔ x ∈ U
  rw [hsupport]
  change (¬ ¬ x ∈ U) ↔ x ∈ U
  exact not_not

end AlgebraicGeometry
