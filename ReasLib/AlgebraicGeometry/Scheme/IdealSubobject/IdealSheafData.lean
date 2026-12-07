module

public import ReasLib.AlgebraicGeometry.RingedSpace.IdealSubobject.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject

/-!
# Ideal-sheaf data from locally generated ideal subobjects

The ideals are the actual images of sections under the subobject inclusion.
Local generation is used only to establish the localization law on basic opens;
no ideal-sheaf datum is selected from an existence theorem.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSubobject

variable {X : Scheme.{u}}

/-- The image ideal of the subobject inclusion on an affine open. -/
abbrev affineSectionIdeal (I : Scheme.IdealSubobject X) (U : X.affineOpens) :
    Ideal Γ(X, U) :=
  SheafOfModules.RingedSite.IdealSheaf.sections I (Opposite.op U.1)

/-- Membership records the actual subobject inclusion, rather than just an
abstract isomorphism of the modules of sections. -/
theorem mem_affineSectionIdeal_iff (I : Scheme.IdealSubobject X)
    (U : X.affineOpens) (x : Γ(X, U)) :
    x ∈ affineSectionIdeal I U ↔
      ∃ s : I.toModule.val.obj (Opposite.op U.1),
        SheafOfModules.Subobject.inclusionApp I (Opposite.op U.1) s = x :=
  SheafOfModules.RingedSite.IdealSheaf.mem_sections I (Opposite.op U.1) x

/-- A locally generated ideal subobject satisfies the localization law required by
`Scheme.IdealSheafData`. The local-generation hypothesis is essential. -/
theorem affineSectionIdeal_map_basicOpen
    (I : Scheme.IdealSubobject X) (hI : I.IsLocallyGeneratedBySections)
    (U : X.affineOpens) (f : Γ(X, U)) :
    (affineSectionIdeal I U).map
        (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
      affineSectionIdeal I (X.affineBasicOpen f) := sorry

/-- Build ideal-sheaf data from the actual affine section ideals. The support is
Mathlib's default intersection of their zero loci. -/
def toIdealSheafData (I : Scheme.IdealSubobject X)
    (hI : I.IsLocallyGeneratedBySections) : X.IdealSheafData where
  ideal := affineSectionIdeal I
  map_ideal_basicOpen := affineSectionIdeal_map_basicOpen I hI

/-- The constructed datum has exactly the original affine section ideals. -/
@[simp]
theorem toIdealSheafData_ideal (I : Scheme.IdealSubobject X)
    (hI : I.IsLocallyGeneratedBySections) (U : X.affineOpens) :
    (toIdealSheafData I hI).ideal U = affineSectionIdeal I U := rfl

/-- Restriction along any inclusion of affine opens extends the section ideal. -/
theorem affineSectionIdeal_map (I : Scheme.IdealSubobject X)
    (hI : I.IsLocallyGeneratedBySections) {U V : X.affineOpens} (h : U ≤ V) :
    (affineSectionIdeal I V).map (X.presheaf.map (homOfLE h).op).hom =
      affineSectionIdeal I U :=
  (toIdealSheafData I hI).map_ideal h

/-- Inclusions of ideal subobjects can be tested on the affine basis. This
criterion holds even for ideal subobjects which are not quasi-coherent. -/
theorem le_iff_affineSectionIdeal_le (I K : Scheme.IdealSubobject X) :
    I ≤ K ↔ ∀ U : X.affineOpens, affineSectionIdeal I U ≤ affineSectionIdeal K U := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The affine section image of the canonical kernel subobject is the original
ideal in the datum. -/
@[simp]
theorem affineSectionIdeal_toSubobject (J : X.IdealSheafData) (U : X.affineOpens) :
    affineSectionIdeal J.toSubobject U = J.ideal U := by
  exact (SheafOfModules.RingedSite.KernelIdeal.sections_eq_sectionIdeal.{u, u, u}
    (RingedSpace.Hom.commRingSheafPushforwardMap J.subschemeι.toShHom)
      (Opposite.op U.1)).trans (J.ker_subschemeι_app U)

/-- Returning to the canonical kernel subobject recovers the original subobject. -/
@[simp]
theorem toIdealSheafData_toSubobject (I : Scheme.IdealSubobject X)
    (hI : I.IsLocallyGeneratedBySections) :
    (toIdealSheafData I hI).toSubobject = I := by
  apply le_antisymm
  · apply (le_iff_affineSectionIdeal_le _ _).mpr
    intro U
    rw [affineSectionIdeal_toSubobject]
    exact le_rfl
  · apply (le_iff_affineSectionIdeal_le _ _).mpr
    intro U
    rw [affineSectionIdeal_toSubobject]
    exact le_rfl

/-- Reconstruction preserves and reflects inclusion on locally generated ideals. -/
theorem toIdealSheafData_le_iff (I K : Scheme.IdealSubobject X)
    (hI : I.IsLocallyGeneratedBySections) (hK : K.IsLocallyGeneratedBySections) :
    toIdealSheafData I hI ≤ toIdealSheafData K hK ↔ I ≤ K :=
  (le_iff_affineSectionIdeal_le I K).symm

end AlgebraicGeometry.Scheme.IdealSubobject

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The existing kernel construction preserves and reflects inclusion. -/
theorem toSubobject_le_toSubobject_iff (J K : X.IdealSheafData) :
    J.toSubobject ≤ K.toSubobject ↔ J ≤ K := by
  rw [Scheme.IdealSubobject.le_iff_affineSectionIdeal_le]
  simp only [Scheme.IdealSubobject.affineSectionIdeal_toSubobject]
  rfl

/-- Reconstructing from a datum's kernel subobject returns that datum. -/
@[simp]
theorem toSubobject_toIdealSheafData (J : X.IdealSheafData)
    (hJ : J.toSubobject.IsLocallyGeneratedBySections) :
    Scheme.IdealSubobject.toIdealSheafData J.toSubobject hJ = J := by
  apply IdealSheafData.ext
  funext U
  exact Scheme.IdealSubobject.affineSectionIdeal_toSubobject J U

end AlgebraicGeometry.Scheme.IdealSheafData
