module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedImmersion.Locality
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.GlobalSections.AffineKernel
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.OpenImmersion
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Affine models of closed immersions

Closed immersions into affine schemes are classified using the canonical
kernel ideal on global sections. The same API applies after restriction to
an affine chart of an arbitrary target scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

namespace AffineQuotient

/-- The map from the coordinate ring of an affine target to the global
sections of the source. -/
@[stacks 01IN "global-sections map of an affine closed subspace"]
def sectionsMap
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    CommRingCat.of R ⟶ LocallyRingedSpace.Γ.obj (Opposite.op Z) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ LocallyRingedSpace.Γ.map i.op

/-- The spectrum of the quotient by the global-sections kernel ideal. -/
@[stacks 01IN "canonical affine quotient spectrum"]
abbrev spec
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) : Scheme.{u} :=
  Spec (CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal))

/-- The map from the quotient coordinate ring to the global sections of the
source, induced by the universal property of the quotient by a kernel. -/
@[stacks 01IN "affine quotient-to-sections map"]
def quotientToSections
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal) ⟶
      LocallyRingedSpace.Γ.obj (Opposite.op Z) :=
  CommRingCat.ofHom (sectionsMap i).hom.kerLift

/-- The canonical inclusion of the affine quotient into the original affine
target. -/
@[stacks 01IN "canonical affine quotient inclusion"]
def ι
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    (spec i).toLocallyRingedSpace ⟶
      (Spec (CommRingCat.of R)).toLocallyRingedSpace :=
  (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk i.globalSectionsKernelIdeal))).toLRSHom

/-- The canonical comparison from a locally ringed space over `Spec R` to the
spectrum of the quotient by its global-sections kernel. -/
@[stacks 01IN "canonical affine quotient comparison"]
def comparison
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    Z ⟶ (spec i).toLocallyRingedSpace :=
  ΓSpec.locallyRingedSpaceAdjunction.homEquiv Z
    (Opposite.op (CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal)))
    (quotientToSections i).op

set_option backward.isDefEq.respectTransparency false in
/-- The canonical affine quotient comparison followed by the quotient
inclusion is the original morphism. -/
@[stacks 01IN "canonical affine quotient factorization", reassoc]
theorem comparison_ι
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    comparison i ≫ ι i = i := by
  apply (ΓSpec.locallyRingedSpaceAdjunction.homEquiv Z
    (Opposite.op (CommRingCat.of R))).symm.injective
  change (ΓSpec.locallyRingedSpaceAdjunction.homEquiv Z
    (Opposite.op (CommRingCat.of R))).symm
      (comparison i ≫ Spec.toLocallyRingedSpace.map
        (CommRingCat.ofHom (Ideal.Quotient.mk i.globalSectionsKernelIdeal)).op) = _
  rw [ΓSpec.locallyRingedSpaceAdjunction.homEquiv_naturality_right_symm,
    comparison, Equiv.symm_apply_apply]
  change (CommRingCat.ofHom (Ideal.Quotient.mk i.globalSectionsKernelIdeal) ≫
    quotientToSections i).op = (sectionsMap i).op
  rfl

/-- A morphism to the canonical affine quotient lying over `Spec R` is the canonical
comparison. -/
@[stacks 01IN "canonical affine quotient uniqueness"]
theorem comparison_unique
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace)
    (f : Z ⟶ (spec i).toLocallyRingedSpace) (hf : f ≫ ι i = i) :
    f = comparison i := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk i.globalSectionsKernelIdeal)
  haveI : Epi q := ConcreteCategory.epi_of_surjective q (Ideal.Quotient.mk_surjective)
  haveI : Mono (ι i) :=
    show Mono (Spec.toLocallyRingedSpace.map q.op) by infer_instance
  exact (cancel_mono (ι i)).1 (hf.trans (comparison_ι i).symm)

/-- For a closed immersion into an affine scheme, the canonical affine quotient comparison is
an open immersion. -/
@[stacks 01IN "canonical affine quotient open immersion"]
instance comparison_isOpenImmersion
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace)
    [IsClosedImmersion i] : IsOpenImmersion (comparison i) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The canonical affine quotient comparison of a closed immersion is surjective on points. -/
@[stacks 01IN "canonical affine quotient surjectivity"]
theorem comparison_surjective
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace)
    [IsClosedImmersion i] :
    Function.Surjective (comparison i).base := by
  have hi : Topology.IsClosedEmbedding i.base :=
    RingedSpace.IsClosedImmersion.isClosedEmbedding (i := i.toShHom)
  have hι : Topology.IsClosedEmbedding (ι i).base :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hc : Topology.IsClosedEmbedding (comparison i).base :=
    Topology.IsClosedEmbedding.of_comp hι.isEmbedding (by
      change Topology.IsClosedEmbedding (comparison i ≫ ι i).base
      rw [comparison_ι]
      exact hi)
  let Y := PresheafedSpace.IsOpenImmersion.toScheme (spec i) (comparison i).toHom
  let j : Y ⟶ spec i :=
    PresheafedSpace.IsOpenImmersion.toSchemeHom (spec i) (comparison i).toHom
  haveI : CompactSpace Y := hi.compactSpace
  have hs : sectionsMap (comparison i) = quotientToSections i := by
    apply Quiver.Hom.op_inj
    change (ΓSpec.locallyRingedSpaceAdjunction.homEquiv Z
      (Opposite.op (CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal)))).symm
        (comparison i) = (quotientToSections i).op
    exact Equiv.symm_apply_apply _ _
  have hg : LocallyRingedSpace.Γ.map (comparison i).op =
      (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal))).hom ≫
        quotientToSections i := by
    rw [← hs, sectionsMap]
    simp
  have hinj : Function.Injective j.appTop := by
    change Function.Injective (LocallyRingedSpace.Γ.map (comparison i).op)
    rw [hg]
    exact (RingHom.kerLift_injective (sectionsMap i).hom).comp
      (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ i.globalSectionsKernelIdeal))).hom).injective
  haveI : IsDominant j := isDominant_of_of_appTop_injective hinj
  exact Set.range_eq_univ.mp
    (hc.isClosed_range.closure_eq.symm.trans j.denseRange.closure_range)

/-- The canonical affine quotient comparison of a closed immersion into an affine scheme is an
isomorphism. -/
@[stacks 01IN "canonical affine quotient comparison is invertible"]
theorem comparison_isIso
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace)
    [IsClosedImmersion i] : IsIso (comparison i) := by
  haveI : Epi (comparison i).base :=
    (TopCat.epi_iff_surjective _).2 (comparison_surjective i)
  exact IsOpenImmersion.to_iso (comparison i)

/-- The kernel ideal sheaf of a closed immersion into an affine spectrum is the tilde sheaf of
its global-sections kernel ideal. -/
@[stacks 01IN "kernel ideal sheaf of an affine closed immersion"]
theorem kernelSheafIsomorphicTilde
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) [IsClosedImmersion i] :
    IsIsomorphic (Hom.kernelIdealSheaf i)
      (tilde (ModuleCat.of R i.globalSectionsKernelIdeal) :
        (Spec (CommRingCat.of R)).Modules) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- Any affine quotient presentation of a closed immersion uses its canonical kernel ideal. -/
@[stacks 01IH "uniqueness of the affine quotient ideal"]
theorem ideal_eq_of_isIsomorphic
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) [IsClosedImmersion i]
    (I : Ideal R)
    (hI : IsIsomorphic (Over.mk i)
      (Over.mk ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom))) :
    I = i.globalSectionsKernelIdeal := by
  obtain ⟨e⟩ := hI
  let g := e.hom.left
  haveI : IsIso g := (Over.forget _).map_isIso e.hom
  have hcomp : g ≫ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom = i :=
    Over.w e.hom
  have hs : sectionsMap i =
      CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv ≫
          LocallyRingedSpace.Γ.map g.op := by
    rw [sectionsMap, ← hcomp, op_comp, Functor.map_comp, ← Category.assoc]
    change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).appTop) ≫
        LocallyRingedSpace.Γ.map g.op = _
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  change I = RingHom.ker (sectionsMap i).hom
  rw [hs]
  have hg := (ConcreteCategory.bijective_of_isIso
    (LocallyRingedSpace.Γ.map g.op)).injective
  have hΓ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv).injective
  ext r
  change r ∈ I ↔
    (LocallyRingedSpace.Γ.map g.op).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv.hom
        (Ideal.Quotient.mk I r)) = 0
  rw [← map_zero (LocallyRingedSpace.Γ.map g.op).hom, hg.eq_iff,
    ← map_zero (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv.hom, hΓ.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

set_option backward.isDefEq.respectTransparency false in
/-- Closed immersions into an affine scheme are classified by a unique ideal. -/
@[stacks 01IH "classification by the global-sections kernel ideal"]
theorem existsUniqueIdeal
    {R : Type u} [CommRing R] {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ (Spec (CommRingCat.of R)).toLocallyRingedSpace) [IsClosedImmersion i] :
    ∃! I : Ideal R,
      IsIsomorphic (Over.mk i)
        (Over.mk ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom)) := by
  haveI : IsIso (comparison i) := comparison_isIso i
  refine ⟨i.globalSectionsKernelIdeal, ?_, ?_⟩
  · exact ⟨Over.isoMk (asIso (comparison i)) (comparison_ι i)⟩
  · intro I hI
    exact ideal_eq_of_isIsomorphic i I hI

end AffineQuotient

namespace AffineChart

/-- The canonical restriction of a morphism to a chosen affine chart, followed by the chart
identification with an affine spectrum. -/
@[stacks 01IN "canonical morphism over an affine chart"]
noncomputable abbrev restrictedMap
    {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X) {R : Type u} [CommRing R]
    (U : Opens X) (eU : X.restrict U.isOpenEmbedding ≅
      (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    Z.restrict (i.preimageOpen U).isOpenEmbedding ⟶
      (Spec (CommRingCat.of R)).toLocallyRingedSpace :=
  i.restrictToPreimageOpen U ≫ eU.hom

/-- The canonical restriction of a closed immersion to an affine chart, followed by the chart
identification, is again a closed immersion. -/
@[stacks 01IN "canonical affine-chart restriction is closed"]
noncomputable instance restrictedMap_isClosedImmersion
    {X Z : LocallyRingedSpace.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {R : Type u} [CommRing R] (U : Opens X)
    (eU : X.restrict U.isOpenEmbedding ≅
      (Spec (CommRingCat.of R)).toLocallyRingedSpace) :
    IsClosedImmersion (restrictedMap i U eU) := by
  haveI : IsClosedImmersion (i.restrictToPreimageOpen U) :=
    IsClosedImmersion.restrict i U
  change RingedSpace.IsClosedImmersion.morphismProperty
    ((i.restrictToPreimageOpen U).toShHom ≫ eU.hom.toShHom)
  exact (RingedSpace.IsClosedImmersion.morphismProperty.cancel_right_of_respectsIso
    _ _).2 inferInstance

end AffineChart

namespace AffineOpen

/-- The canonical locally-ringed-space identification of an affine open with the spectrum of its
section ring. -/
@[stacks 01IN "affine-open target identification"]
noncomputable abbrev targetIso {X : Scheme.{u}} (U : X.affineOpens) :
    X.toLocallyRingedSpace.restrict U.1.isOpenEmbedding ≅
      (Spec (CommRingCat.of Γ(X, U))).toLocallyRingedSpace :=
  Scheme.forgetToLocallyRingedSpace.mapIso U.2.isoSpec

/-- The canonical restriction to an affine open, viewed as a morphism to the spectrum of its
section ring. -/
@[stacks 01IN "canonical morphism over an affine open"]
noncomputable abbrev restrictedMap
    {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ X.toLocallyRingedSpace) (U : X.affineOpens) :
    Z.restrict (i.preimageOpen U.1).isOpenEmbedding ⟶
      (Spec (CommRingCat.of Γ(X, U))).toLocallyRingedSpace :=
  AffineChart.restrictedMap i U.1 (targetIso U)

set_option backward.isDefEq.respectTransparency false in
/-- The global-sections kernel of the canonical affine-open restriction is the intrinsic kernel
ideal on that target open. -/
@[stacks 01IN "canonical affine-open kernel comparison"]
theorem globalSectionsKernelIdeal_eq
    {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ X.toLocallyRingedSpace) (U : X.affineOpens) :
    (restrictedMap i U).globalSectionsKernelIdeal = affineOpenKernelIdeal i U := by
  let f := i.restrictToPreimageOpen U.1
  have ht : (Opens.map (X.toLocallyRingedSpace.ofRestrict U.1.isOpenEmbedding).base).obj U.1 = ⊤ :=
    Opens.inclusion'_map_eq_top U.1
  have h := PresheafedSpace.congr_app
    (congrArg LocallyRingedSpace.Hom.toHom (LocallyRingedSpace.Hom.restrictToPreimageOpen.fac i U.1)) (Opposite.op U.1)
  rw [LocallyRingedSpace.comp_c_app, LocallyRingedSpace.comp_c_app] at h
  have hn := f.c.naturality (eqToHom ht.symm).op
  change (X.toLocallyRingedSpace.restrict U.1.isOpenEmbedding).presheaf.map
      (eqToHom ht.symm).op ≫ f.c.app (Opposite.op ⊤) =
    f.c.app (Opposite.op ((Opens.map (X.toLocallyRingedSpace.ofRestrict U.1.isOpenEmbedding).base).obj U.1)) ≫
      (Z.restrict (i.preimageOpen U.1).isOpenEmbedding).presheaf.map
        ((Opens.map f.base).map (eqToHom ht.symm)).op at hn
  have h' := congrArg (fun k => k ≫
    (Z.restrict (i.preimageOpen U.1).isOpenEmbedding).presheaf.map
      ((Opens.map f.base).map (eqToHom ht.symm)).op) h
  rw [Category.assoc, ← hn, ← Category.assoc] at h'
  change (X.presheaf.map _ ≫ X.presheaf.map _) ≫ f.c.app (Opposite.op ⊤) =
    ((i.c.app (Opposite.op U.1) ≫ Z.presheaf.map _) ≫ Z.presheaf.map _) ≫ Z.presheaf.map _ at h'
  have hsec : U.1.topIso.inv ≫ LocallyRingedSpace.Γ.map f.op =
      i.c.app (Opposite.op U.1) ≫ Z.presheaf.map
        (eqToHom (Opens.isOpenEmbedding_obj_top (i.preimageOpen U.1))).op := by
    simpa only [Scheme.Opens.topIso_inv, LocallyRingedSpace.Γ_map_op, Category.assoc,
      ← Functor.map_comp_assoc, ← Functor.map_comp] using! h'
  have htarget : (Scheme.ΓSpecIso Γ(X, U)).inv ≫
      LocallyRingedSpace.Γ.map (targetIso U).hom.op =
      U.1.topIso.inv := by
    change (Scheme.ΓSpecIso Γ(X, U)).inv ≫ U.2.isoSpec.hom.appTop = _
    rw [IsAffineOpen.isoSpec_hom_appTop]
    simp
  have hm : (Scheme.ΓSpecIso Γ(X, U)).inv ≫
      LocallyRingedSpace.Γ.map (restrictedMap i U).op =
      i.c.app (Opposite.op U.1) ≫ Z.presheaf.map
        (eqToHom (Opens.isOpenEmbedding_obj_top (i.preimageOpen U.1))).op := by
    change (Scheme.ΓSpecIso Γ(X, U)).inv ≫
      (LocallyRingedSpace.Γ.map (targetIso U).hom.op ≫
        LocallyRingedSpace.Γ.map (i.restrictToPreimageOpen U.1).op) = _
    rw [← Category.assoc, htarget]
    exact hsec
  ext r
  change ((Scheme.ΓSpecIso Γ(X, U)).inv ≫
    LocallyRingedSpace.Γ.map (restrictedMap i U).op).hom r = 0 ↔
      (i.c.app (Opposite.op U.1)).hom r = 0
  rw [hm]
  let e := Z.presheaf.mapIso
    (eqToIso (Opens.isOpenEmbedding_obj_top (i.preimageOpen U.1))).op
  have he := (ConcreteCategory.bijective_of_isIso e.hom).injective
  change e.hom.hom ((i.c.app (Opposite.op U.1)).hom r) = 0 ↔ _
  rw [← map_zero e.hom.hom, he.eq_iff]

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, the canonical restriction of a closed immersion is the quotient by its
intrinsic affine-open kernel ideal. -/
@[stacks 01IN "closed immersion over an affine open"]
theorem isIsomorphicQuotient
    {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ X.toLocallyRingedSpace) [IsClosedImmersion i] (U : X.affineOpens) :
    IsIsomorphic (Over.mk (restrictedMap i U))
      (Over.mk (Scheme.Hom.toLRSHom (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (affineOpenKernelIdeal i U)))))) := by
  haveI : IsClosedImmersion (restrictedMap i U) :=
    AffineChart.restrictedMap_isClosedImmersion i U.1 (targetIso U)
  obtain ⟨I, hI, _⟩ := AffineQuotient.existsUniqueIdeal (restrictedMap i U)
  have hIeq := AffineQuotient.ideal_eq_of_isIsomorphic (restrictedMap i U) I hI
  rw [globalSectionsKernelIdeal_eq i U] at hIeq
  subst I
  exact hI

set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, the kernel ideal sheaf of the canonical restriction is the tilde sheaf
of its intrinsic affine-open kernel ideal. -/
@[stacks 01IN "kernel ideal sheaf over an affine open"]
theorem kernelSheafIsomorphicTilde
    {X : Scheme.{u}} {Z : LocallyRingedSpace.{u}}
    (i : Z ⟶ X.toLocallyRingedSpace) [IsClosedImmersion i] (U : X.affineOpens) :
    IsIsomorphic (Hom.kernelIdealSheaf (restrictedMap i U))
      (tilde (ModuleCat.of Γ(X, U) (affineOpenKernelIdeal i U)) :
        (Spec (CommRingCat.of Γ(X, U))).Modules) := by
  haveI : IsClosedImmersion (restrictedMap i U) :=
    AffineChart.restrictedMap_isClosedImmersion i U.1 (targetIso U)
  rw [← globalSectionsKernelIdeal_eq i U]
  exact AffineQuotient.kernelSheafIsomorphicTilde (restrictedMap i U)

end AffineOpen

end AlgebraicGeometry.LocallyRingedSpace.Hom
