module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.TwistedGlobalSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.QuasiCompact
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.QuasiCompact
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOneCover
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Localization.QuasiCompact

/-!
# Twisted global sections on quasi-compact projective spectra

On a quasi-compact projective spectrum, the canonical counit from the associated sheaf of all
twisted global sections reconstructs a quasi-coherent module. Under a degree-one standard-open
cover, its induced map on every homogeneous component is the identity.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjTwistedGlobalSections

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (F : (Proj 𝒜).Modules)

/-- For a quasi-compact projective spectrum and a quasi-coherent module sheaf, the canonical
counit from the sheaf associated to all twisted global sections is an isomorphism. -/
theorem counit_isIso [CompactSpace (Proj 𝒜)] [F.IsQuasicoherent]
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F) :
    IsIso C.counit := by
  rw [← oldCounit_transport_eq_canonical_of_quasiCompact 𝒜 F C]
  exact IsIso.comp_isIso' (associatedSheafTransport_isIso 𝒜 F C)
    (canonicalCounit_isIso 𝒜 F)

/-- If the degree-one projective standard opens cover the projective spectrum, every map on a
homogeneous component induced by the canonical counit is the identity. -/
theorem degreeMap_eq_id_of_degreeOpen_one_eq_top
    [CompactSpace (Proj 𝒜)] [F.IsQuasicoherent]
    (C : AlgebraicGeometry.ProjTwistedGlobalSections 𝒜 F)
    (hcover : Proj.degreeOpen 𝒜 1 = ⊤) (n : ℤ) :
    C.degreeMap n = AddMonoidHom.id (degree 𝒜 F n) := by
  apply AddMonoidHom.ext
  intro x
  apply TopCat.Presheaf.IsSheaf.section_ext
    (tensorObj F (Proj.AssociatedModule.twistingSheaf 𝒜 n)).isSheaf
  intro p hp
  have hp' : p ∈ Proj.degreeOpen 𝒜 1 := by rw [hcover]; trivial
  obtain ⟨f, hf⟩ := TopologicalSpace.Opens.mem_iSup.mp hp'
  obtain ⟨hf, hpf⟩ := TopologicalSpace.Opens.mem_iSup.mp hf
  exact ⟨Proj.basicOpen 𝒜 f, le_top, hpf,
    degreeMap_standardOpen_formula 𝒜 F C ⟨f, hf⟩ n x⟩

end AlgebraicGeometry.ProjTwistedGlobalSections
