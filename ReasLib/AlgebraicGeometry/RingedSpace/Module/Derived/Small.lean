module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.SmallHom.Grothendieck
public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Localization.LocallySmall
import Mathlib.Tactic.CrossRefAttribute

/-!
# Small homs for the standard derived category of a ringed space

The standard derived category attached to a ringed space uses the original
universe of module sheaves.  This file records the corresponding local
smallness explicitly.  The module-sheaf hom is encoded by its maps on all
open sections; the sheaf extensionality theorem makes this encoding
injective, so it is a genuine smallness witness rather than a resized
choice of representatives.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSpace

private def sectionFunctions {X : RingedSpace.{u}} {M N : X.Modules}
    (f : M ⟶ N) :
    ∀ U : TopologicalSpace.Opens X.carrier,
      M.val.obj (Opposite.op U) → N.val.obj (Opposite.op U) :=
  fun U x ↦ (f.val.app (Opposite.op U)).hom x

private theorem sectionFunctions_injective {X : RingedSpace.{u}} (M N : X.Modules) :
    Function.Injective (sectionFunctions (M := M) (N := N)) := by
  intro f g h
  apply SheafOfModules.hom_ext
  ext U x
  exact congrFun (congrFun h U.unop) x

/-- Morphisms of module sheaves on a ringed space are small in the ringed-space
universe.  The witness is the injective map to all section functions. -/
instance modules_locallySmall (X : RingedSpace.{u}) :
    LocallySmall.{u} X.Modules where
  hom_small M N := small_of_injective (sectionFunctions_injective M N)

/-- The standard derived category keeps the same small hom universe as its
module-sheaf owner. -/
instance moduleDerived_locallySmall (X : RingedSpace.{u}) :
    LocallySmall.{u} X.ModuleDerived := by
  letI : IsGrothendieckAbelian.{u} X.Modules := inferInstance
  constructor
  intro K L
  let K₀ := (DerivedCategory.Q (C := X.Modules)).objPreimage K
  let L₀ := (DerivedCategory.Q (C := X.Modules)).objPreimage L
  let K' : HomotopyCategory X.Modules (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K₀
  let L' : HomotopyCategory X.Modules (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj L₀
  letI : Localization.HasSmallLocalizedHom.{u}
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) K' L' :=
    DerivedCategory.HomotopyLocalizedHom.of_grothendieck K' L'
  let eK := (DerivedCategory.quotientCompQhIso X.Modules).app K₀ ≪≫
    (DerivedCategory.Q (C := X.Modules)).objObjPreimageIso K
  let eL := (DerivedCategory.quotientCompQhIso X.Modules).app L₀ ≪≫
    (DerivedCategory.Q (C := X.Modules)).objObjPreimageIso L
  have hs : Small.{u} ((DerivedCategory.Qh (C := X.Modules)).obj K' ⟶
      (DerivedCategory.Qh (C := X.Modules)).obj L') :=
    Localization.small_of_hasSmallLocalizedHom
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))
      (DerivedCategory.Qh (C := X.Modules)) K' L'
  letI : Small.{u} ((DerivedCategory.Qh (C := X.Modules)).obj K' ⟶
      (DerivedCategory.Qh (C := X.Modules)).obj L') := hs
  let map : (K ⟶ L) →
      ((DerivedCategory.Qh (C := X.Modules)).obj K' ⟶
        (DerivedCategory.Qh (C := X.Modules)).obj L') :=
    fun f ↦ eK.hom ≫ f ≫ eL.inv
  exact small_of_injective (f := map) (by
    intro f g h
    apply (cancel_mono eL.inv).mp
    apply (cancel_epi eK.hom).mp
    change (eK.hom ≫ f ≫ eL.inv) = (eK.hom ≫ g ≫ eL.inv) at h
    simpa only [Category.assoc] using h)

/-- Compactness in the standard derived category is tested using the ringed-space universe,
which is also the universe of the actual coproducts.  The reduction of larger existing
coproducts shrinks their nonzero support; local smallness alone does not shrink their index. -/
theorem moduleDerived_isCompactObject_iff_preservesCoproducts
    (X : RingedSpace.{u}) (K : X.ModuleDerived) :
    IsCompactObject K ↔
      ∀ I : Type u, PreservesColimitsOfShape (Discrete I)
        (preadditiveCoyoneda.obj (Opposite.op K)) :=
  isCompactObject_iff_preservesCoproducts_of_locallySmall.{u} K

/-- The same small-coproduct criterion holds in every full subcategory of the standard
derived category.  Applying it to the quasi-coherent cohomology property gives the `u`-indexed
criterion for `Scheme.DerivedQCoh`, without changing its compact-object owner. -/
theorem moduleDerived_fullSubcategory_isCompactObject_iff_preservesCoproducts
    (X : RingedSpace.{u}) (P : ObjectProperty X.ModuleDerived) (K : P.FullSubcategory) :
    IsCompactObject K ↔
      ∀ I : Type u, PreservesColimitsOfShape (Discrete I)
        (preadditiveCoyoneda.obj (Opposite.op K)) :=
  isCompactObject_iff_preservesCoproducts_of_locallySmall.{u} K

end AlgebraicGeometry.RingedSpace
