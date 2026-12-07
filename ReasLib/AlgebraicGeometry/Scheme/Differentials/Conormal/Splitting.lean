module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Retraction
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Differentials.Composition
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Sections
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Differentials

/-!
# Splittings of conormal sequences

Retractions of an immersion over a base split its canonical conormal-differentials complex.
The same condition on target-open neighborhoods gives a local splitting, and a section makes
the canonical conormal map an isomorphism.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal.Differentials

variable {Z X S : Scheme.{u}}

/-- The canonical conormal-differentials complex of an immersion is split on target-open
neighborhoods of the images of all source points. -/
def IsLocallySplit (i : Z ⟶ X) [IsImmersion i] (f : X ⟶ S) : Prop :=
  ∀ z : Z, ∃ U : X.Opens, i.base z ∈ U ∧
    Nonempty ((complex (i ∣_ U) (U.ι ≫ f)).Splitting)

/-- Local splitting of the canonical conormal-differentials complex is equivalent to the
existence of a splitting on a target-open neighborhood of every source point. -/
theorem isLocallySplit_iff (i : Z ⟶ X) [IsImmersion i] (f : X ⟶ S) :
    IsLocallySplit i f ↔
      ∀ z : Z, ∃ U : X.Opens, i.base z ∈ U ∧
        Nonempty ((complex (i ∣_ U) (U.ι ≫ f)).Splitting) :=
  Iff.rfl

/-- A retraction of an immersion over a base splits its canonical
conormal-differentials complex. -/
theorem complex_splitting_of_hasRetraction
    (i : Z ⟶ X) [IsImmersion i] (f : X ⟶ S)
    (h : HasRetractionOver i f) :
    Nonempty ((complex i f).Splitting) := sorry

/-- Target-locally defined retractions of an immersion over a base yield target-local
splittings of its canonical conormal-differentials complex. -/
theorem locallySplit_of_locallyHasRetraction
    (i : Z ⟶ X) [IsImmersion i] (f : X ⟶ S)
    (h : LocallyHasRetractionOver i f) :
    IsLocallySplit i f := sorry

variable (f : X ⟶ S) (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)

/-- Inverse image along the section of the structure map of `f`. -/
abbrev sectionBaseMap :=
  (InverseImage.ringPullback (J := Opens.grothendieckTopology X)
    (K := Opens.grothendieckTopology S) (Opens.map s.base)).map
      (RingedSpace.Hom.inverseImageStructureSheafHomComm f.toShHom)

/-- The inverse of the base structure map, formed from the identity adjunction unit
and pullback composition, rather than selected from an invertibility proof. -/
def sectionBaseRetraction : S.sheaf ⟶
    (TopCat.Sheaf.pullback CommRingCat.{u} s.base).obj
      ((TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj S.sheaf) := by
  let unit : S.sheaf ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} (𝟙 S.toTopCat)).obj S.sheaf :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (𝟙 S.toTopCat)).unit.app S.sheaf
  exact unit ≫
    (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun q : S ⟶ S ↦ q.base) hs).symm).hom.app S.sheaf ≫
    (TopCat.Sheaf.pullbackComp (A := CommRingCat.{u}) s.base f.base).inv.app S.sheaf

/-- The ring-sheaf section induced by the given scheme retraction. -/
def sectionRingSection : S.sheaf ⟶
    (TopCat.Sheaf.pullback CommRingCat.{u} s.base).obj X.sheaf :=
  sectionBaseRetraction f s hs ≫ sectionBaseMap f s

/-- The ring section retracts the inverse-image structure-sheaf map. -/
theorem sectionRingSection_comp :
    sectionRingSection f s hs ≫ RingedSpace.Hom.inverseImageStructureSheafHomComm s.toShHom =
      𝟙 S.sheaf := sorry

/-- The ring section is compatible with the relative base ring. -/
theorem sectionBaseMap_comp_sectionRingSection :
    sectionBaseMap f s ≫ RingedSpace.Hom.inverseImageStructureSheafHomComm s.toShHom ≫
      sectionRingSection f s hs = sectionBaseMap f s := sorry

/-- The explicit section conormal inverse, obtained from `b ↦ [b - σ(ε(b))]`.
The pullback/tensor identification is the existing canonical differential comparison. -/
def sectionMapInv : (RingedSpace.Hom.pullback s.toShHom).obj Ω[f.toShHom] ⟶
    Scheme.Hom.conormalSheaf s :=
  (pullbackIso s f).hom ≫
    SheafOfModules.RingedSite.Conormal.splitInverse (sectionBaseMap f s)
      (RingedSpace.Hom.inverseImageStructureSheafHomComm s.toShHom)
      (sectionRingSection f s hs) (sectionRingSection_comp f s hs)
      (sectionBaseMap_comp_sectionRingSection f s hs)

/-- Applying the differential to a kernel class and subtracting its base part recovers it. -/
theorem sectionMap_hom_inv_id : map s f ≫ sectionMapInv f s hs = 𝟙 _ := sorry

/-- The kernel-class derivation recovers relative differential generators after scalar extension. -/
theorem sectionMap_inv_hom_id : sectionMapInv f s hs ≫ map s f = 𝟙 _ := sorry

/-- The section conormal isomorphism with its inverse supplied by the kernel-class formula. -/
def sectionMapIso : Scheme.Hom.conormalSheaf s ≅
    (RingedSpace.Hom.pullback s.toShHom).obj Ω[f.toShHom] where
  hom := map s f
  inv := sectionMapInv f s hs
  hom_inv_id := sectionMap_hom_inv_id f s hs
  inv_hom_id := sectionMap_inv_hom_id f s hs

/-- The forward map is the original canonical conormal map. -/
@[simp] theorem sectionMapIso_hom : (sectionMapIso f s hs).hom = map s f := rfl

/-- The inverse projection exposes the specified kernel-class construction. -/
@[simp] theorem sectionMapIso_inv :
    (sectionMapIso f s hs).inv = sectionMapInv f s hs := rfl

/-- For a section of a scheme morphism, the canonical conormal map to the pullback of relative
differentials is an isomorphism. -/
theorem map_isIso_of_section
    (f : X ⟶ S) (s : S ⟶ X) (hs : s ≫ f = 𝟙 S) :
    IsIso (map s f) :=
  (sectionMapIso f s hs).isIso_hom

end AlgebraicGeometry.Scheme.Hom.Conormal.Differentials
