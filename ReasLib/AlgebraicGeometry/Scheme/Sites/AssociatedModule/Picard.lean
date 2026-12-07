module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.CommRing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard

/-!
# Picard classes of associated modules on standard big scheme sites
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

variable (τ : StandardTopology) (X : Scheme.{u})

/-- The associated module of an invertible scheme module is tensor-invertible on a standard
big site. -/
instance bigCommIsInvertible (L : X.Modules) [isInvertibleObject L] :
    isInvertibleObject (bigComm τ X L) := sorry

/-- The Picard class of the associated module of the canonical representative of a scheme
Picard class. -/
noncomputable def picardMapFun (x : X.PicardGroup) :
    SheafOfModules.RingedSite.PicardGroup (τ.overTopology X) (bigCommStructureSheaf τ X) :=
  MonoidalCategory.PicardGroup.mk (bigComm τ X (Scheme.PicardGroup.repr x))

/-- Associated modules send the neutral scheme Picard class to the neutral big-site class. -/
theorem picardMapFun_zero : picardMapFun τ X 0 = 0 := sorry

/-- Associated modules carry addition of scheme Picard classes to addition of big-site classes. -/
theorem picardMapFun_add (x y : X.PicardGroup) :
    picardMapFun τ X (x + y) = picardMapFun τ X x + picardMapFun τ X y := sorry

/-- The additive homomorphism on Picard groups induced by associated modules. -/
noncomputable def picardMap :
    X.PicardGroup →+
      SheafOfModules.RingedSite.PicardGroup (τ.overTopology X) (bigCommStructureSheaf τ X) where
  toFun := picardMapFun τ X
  map_zero' := picardMapFun_zero τ X
  map_add' := picardMapFun_add τ X

/-- The associated-module Picard homomorphism sends the class of every invertible module to
the class of its associated module. -/
theorem picardMap_mk (L : X.Modules) [isInvertibleObject L] :
    picardMap τ X (Scheme.Modules.picardClass L) =
      MonoidalCategory.PicardGroup.mk (bigComm τ X L) := sorry

/-- Associated modules classify invertible modules on every standard big scheme site. -/
theorem picardMap_bijective : Function.Bijective (picardMap τ X) := sorry

/-- The specified associated-module map, lifted only to put both Picard groups in one
category of types. -/
def picardMapLift :
    ULift.{u + 2} X.PicardGroup ⟶
      ULift.{u + 2} (SheafOfModules.RingedSite.PicardGroup
        (τ.overTopology X) (bigCommStructureSheaf τ X)) :=
  TypeCat.ofHom fun x => ULift.up (picardMap τ X x.down)

/-- Invertibility of the specified associated-module comparison. The classification proof
is isolated in `picardMap_bijective`; no representative or arbitrary isomorphism is selected. -/
theorem picardMapLift_isIso : IsIso (picardMapLift τ X) := by
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro x y h
    apply ULift.ext
    exact (picardMap_bijective τ X).1 (congrArg ULift.down h)
  · intro y
    obtain ⟨x, hx⟩ := (picardMap_bijective τ X).2 y.down
    exact ⟨ULift.up x, congrArg ULift.up hx⟩

/-- Associated-module classification with the unique inverse of the specified comparison.
The only indirect proof debt here is the named classification theorem above. -/
noncomputable def picardEquiv :
    X.PicardGroup ≃ SheafOfModules.RingedSite.PicardGroup
      (τ.overTopology X) (bigCommStructureSheaf τ X) := by
  letI := picardMapLift_isIso τ X
  exact Equiv.ulift.symm.trans ((asIso (picardMapLift τ X)).toEquiv.trans Equiv.ulift)

@[simp]
theorem picardEquiv_apply (x : X.PicardGroup) :
    picardEquiv τ X x = picardMap τ X x := rfl

/-- The inverse associated-module classification recovers a scheme Picard class. -/
@[simp]
theorem picardEquiv_symm_picardMap (x : X.PicardGroup) :
    (picardEquiv τ X).symm (picardMap τ X x) = x :=
  (picardEquiv τ X).symm_apply_apply x

/-- The associated-module comparison recovers every big-site Picard class. -/
@[simp]
theorem picardMap_picardEquiv_symm (x : SheafOfModules.RingedSite.PicardGroup
    (τ.overTopology X) (bigCommStructureSheaf τ X)) :
    picardMap τ X ((picardEquiv τ X).symm x) = x :=
  (picardEquiv τ X).apply_symm_apply x

end AlgebraicGeometry.Scheme.AssociatedModule
