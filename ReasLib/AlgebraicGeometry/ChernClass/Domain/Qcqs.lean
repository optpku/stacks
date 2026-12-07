module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Clopen

/-!
# Quasi-compact and quasi-separated schemes

The full subcategory used in Stacks 0FW9 and the clopen closure data from Stacks 0FI4.
The clopen objects are the actual open restrictions, and all morphisms are inherited from
schemes. Projective-bundle closure additionally needs a canonical projective-bundle construction.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme is qcqs when its underlying space is quasi-compact and quasi-separated. -/
class IsQcqs (X : Scheme.{u}) : Prop extends CompactSpace X, QuasiSeparatedSpace X

/-- The full subcategory of quasi-compact and quasi-separated schemes. -/
def Qcqs : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : Scheme.{u} ↦ IsQcqs X)

namespace Qcqs

/-- The category structure inherited by the full subcategory of qcqs schemes. -/
instance category : Category.{u} Qcqs.{u} :=
  inferInstanceAs
    (Category.{u} (ObjectProperty.FullSubcategory (fun X : Scheme.{u} ↦ IsQcqs X)))

/-- Regard a scheme with its canonical qcqs properties as an object of `Scheme.Qcqs`. -/
def of (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] : Qcqs.{u} :=
  ⟨X, IsQcqs.mk⟩

/-- The scheme underlying `Qcqs.of X` is `X`. -/
theorem of_obj (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    (of X).obj = X := rfl

/-- Every object of `Scheme.Qcqs` carries its defining qcqs property. -/
instance (X : Qcqs.{u}) : IsQcqs X.obj := X.property

/-- The inclusion of qcqs schemes into all schemes. -/
def toScheme : Qcqs.{u} ⥤ Scheme.{u} :=
  ObjectProperty.ι (fun X : Scheme.{u} ↦ IsQcqs X)

/-- The qcqs inclusion sends an object to its underlying scheme. -/
theorem toScheme_obj (X : Qcqs.{u}) : toScheme.obj X = X.obj := rfl

end Qcqs

namespace Qcqs

/-- The inclusion acts on morphisms by forgetting the full-subcategory wrapper. -/
@[simp] theorem toScheme_map {X Y : Qcqs.{u}} (f : X ⟶ Y) :
    toScheme.map f = f.hom := rfl

/-- A clopen restriction of a qcqs scheme is again qcqs. -/
theorem clopen_isQcqs (X : Qcqs.{u}) (U : X.obj.Opens)
    (hU : IsClopen (U : Set X.obj)) : IsQcqs U.toScheme := by
  letI : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hU.isClosed.isCompact
  letI : QuasiSeparatedSpace U.toScheme := quasiSeparatedSpace_of_quasiSeparated U.ι
  exact IsQcqs.mk

/-- The actual open restriction, regarded as a qcqs scheme. -/
def clopenObject (X : Qcqs.{u}) (U : X.obj.Opens)
    (hU : IsClopen (U : Set X.obj)) : Qcqs.{u} :=
  ⟨U.toScheme, clopen_isQcqs X U hU⟩

/-- The underlying scheme of a clopen object is the open restriction. -/
@[simp] theorem clopenObject_obj (X : Qcqs.{u}) (U : X.obj.Opens)
    (hU : IsClopen (U : Set X.obj)) :
    (clopenObject X U hU).obj = U.toScheme := rfl

/-- No transport of scheme data is needed for a clopen restriction. -/
def clopenIso (X : Qcqs.{u}) (U : X.obj.Opens)
    (hU : IsClopen (U : Set X.obj)) :
    toScheme.obj (clopenObject X U hU) ≅ U.toScheme :=
  Iso.refl _

/-- The usual open inclusion, lifted to the full subcategory. -/
def clopenInclusion (X : Qcqs.{u}) (U : X.obj.Opens)
    (hU : IsClopen (U : Set X.obj)) : clopenObject X U hU ⟶ X :=
  ObjectProperty.homMk U.ι

/-- Forgetting the clopen inclusion gives the usual inclusion. -/
@[simp] theorem clopenInclusion_map (X : Qcqs.{u}) (U : X.obj.Opens)
    (hU : IsClopen (U : Set X.obj)) :
    toScheme.map (clopenInclusion X U hU) = (clopenIso X U hU).hom ≫ U.ι := by
  exact (Category.id_comp U.ι).symm

/-- A supplied factor through a clopen restriction is already a morphism of the full
subcategory. The triangle hypothesis matches the geometric-domain interface. -/
def clopenFactor {X' X : Qcqs.{u}} (f : X' ⟶ X) (U : X.obj.Opens)
    (hU : IsClopen (U : Set X.obj)) (g : X'.obj ⟶ U.toScheme)
    (_h_g : g ≫ U.ι = toScheme.map f) : X' ⟶ clopenObject X U hU :=
  ObjectProperty.homMk g

/-- Forgetting the categorical factor gives the supplied scheme factor. -/
theorem clopenFactor_map {X' X : Qcqs.{u}} (f : X' ⟶ X) (U : X.obj.Opens)
    (hU : IsClopen (U : Set X.obj)) (g : X'.obj ⟶ U.toScheme)
    (h_g : g ≫ U.ι = toScheme.map f) :
    toScheme.map (clopenFactor f U hU g h_g) = g ≫ (clopenIso X U hU).inv := by
  exact (Category.comp_id g).symm

/-- The factor and inclusion recover the original morphism. -/
theorem clopenFactor_comp_inclusion {X' X : Qcqs.{u}} (f : X' ⟶ X)
    (U : X.obj.Opens) (hU : IsClopen (U : Set X.obj))
    (g : X'.obj ⟶ U.toScheme) (h_g : g ≫ U.ι = toScheme.map f) :
    clopenFactor f U hU g h_g ≫ clopenInclusion X U hU = f := by
  apply ObjectProperty.hom_ext
  exact h_g

end Qcqs

end AlgebraicGeometry.Scheme
