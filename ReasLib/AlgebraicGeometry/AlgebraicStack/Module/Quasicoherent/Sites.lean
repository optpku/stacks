module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.LowerShriek
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Quasicoherent

/-!
# Quasi-coherent modules on the étale, lisse-étale, and flat-fppf sites

The category `QCoh(𝒪_X)` of an algebraic stack may be read on the associated
étale site, and likewise after restriction to the lisse-étale and flat-fppf
sites. Independent section universes use the literal coefficient-and-section
lift in `SheafOfModules.CoefficientLift`. The original aliases specialize this
native property to `z = u`; the membership lemmas prove compatibility with
`SheafOfModules.IsQuasicoherent` through explicit local-presentation transport.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/-- Native quasi-coherence on the étale site with independent section universe. -/
abbrev etaleNativeQuasiCoherent (X : GroupoidsOver S)
    [∀ x, HasWeakSheafify (X.etaleTopology.over x) AddCommGrpCat.{max u z}]
    [∀ x, (X.etaleTopology.over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :
    ObjectProperty (SheafOfModules.{z} (etaleStructureSheaf X)) :=
  SheafOfModules.CoefficientLift.nativeQuasicoherent (etaleStructureSheaf X)

/-- The native quasi-coherent étale category in any section universe. -/
abbrev etaleNativeQCoh (X : GroupoidsOver S)
    [∀ x, HasWeakSheafify (X.etaleTopology.over x) AddCommGrpCat.{max u z}]
    [∀ x, (X.etaleTopology.over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :=
  (etaleNativeQuasiCoherent.{u, z} X).FullSubcategory

namespace etaleNativeQCoh

/-- Inclusion into étale modules in the original section universe. -/
abbrev inclusion (X : GroupoidsOver S)
    [∀ x, HasWeakSheafify (X.etaleTopology.over x) AddCommGrpCat.{max u z}]
    [∀ x, (X.etaleTopology.over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :
    etaleNativeQCoh.{u, z} X ⥤ SheafOfModules.{z} (etaleStructureSheaf X) :=
  (etaleNativeQuasiCoherent.{u, z} X).ι

end etaleNativeQCoh

/-- The object property of quasi-coherent étale `𝒪_X`-modules. -/
abbrev etaleQuasiCoherent (X : GroupoidsOver S) :
    ObjectProperty (etaleModules X) :=
  etaleNativeQuasiCoherent.{u, u} X

/-- An étale `𝒪_X`-module lies in `etaleQuasiCoherent` if and only if it is
quasi-coherent. -/
theorem mem_etaleQCoh_iff {X : GroupoidsOver S} (F : etaleModules X) :
    etaleQuasiCoherent X F ↔ F.IsQuasicoherent :=
  SheafOfModules.CoefficientLift.nativeQuasicoherent_iff _ F

/-- The category of quasi-coherent modules on the associated étale site of `X`. -/
abbrev etaleQCoh (X : GroupoidsOver S) :=
  (etaleQuasiCoherent X).FullSubcategory

namespace etaleQCoh

/-- Compatibility with the original native quasi-coherence class. -/
instance (priority := 100) obj_isQuasicoherent {X : GroupoidsOver S} (F : etaleQCoh X) :
    F.obj.IsQuasicoherent :=
  (mem_etaleQCoh_iff F.obj).mp F.property

/-- The inclusion of quasi-coherent étale modules into all étale `𝒪_X`-modules. -/
abbrev inclusion (X : GroupoidsOver S) :
    etaleQCoh X ⥤ etaleModules X :=
  (etaleQuasiCoherent X).ι

end etaleQCoh

/-- Native quasi-coherence on the lisse-étale site, for independent section
universe `z`, computed after the canonical section-and-coefficient lift. -/
abbrev lisseEtaleNativeQuasiCoherent (X : GroupoidsOver S) [AlgebraicStack X]
    [∀ x, HasWeakSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((lisseEtaleTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :
    ObjectProperty (SheafOfModules.{z} (lisseEtaleStructureSheaf X)) :=
  SheafOfModules.CoefficientLift.nativeQuasicoherent (lisseEtaleStructureSheaf X)

/-- Native lisse-étale quasi-coherent modules, with independent section universe. -/
abbrev lisseEtaleNativeQCoh (X : GroupoidsOver S) [AlgebraicStack X]
    [∀ x, HasWeakSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((lisseEtaleTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :=
  (lisseEtaleNativeQuasiCoherent.{u, z} X).FullSubcategory

/-- The native inclusion uses the original coefficient sheaf and section universe. -/
abbrev lisseEtaleNativeQCoh.inclusion (X : GroupoidsOver S) [AlgebraicStack X]
    [∀ x, HasWeakSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((lisseEtaleTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :
    lisseEtaleNativeQCoh.{u, z} X ⥤ SheafOfModules.{z} (lisseEtaleStructureSheaf X) :=
  (lisseEtaleNativeQuasiCoherent.{u, z} X).ι

/-- Native quasi-coherence on the flat-fppf site, for independent section universe. -/
abbrev flatFppfNativeQuasiCoherent (X : GroupoidsOver S) [AlgebraicStack X]
    [∀ x, HasWeakSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((flatFppfTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :
    ObjectProperty (SheafOfModules.{z} (flatFppfStructureSheaf X)) :=
  SheafOfModules.CoefficientLift.nativeQuasicoherent (flatFppfStructureSheaf X)

/-- Native flat-fppf quasi-coherent modules, with independent section universe. -/
abbrev flatFppfNativeQCoh (X : GroupoidsOver S) [AlgebraicStack X]
    [∀ x, HasWeakSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((flatFppfTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :=
  (flatFppfNativeQuasiCoherent.{u, z} X).FullSubcategory

/-- The native inclusion uses the original coefficient sheaf and section universe. -/
abbrev flatFppfNativeQCoh.inclusion (X : GroupoidsOver S) [AlgebraicStack X]
    [∀ x, HasWeakSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((flatFppfTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :
    flatFppfNativeQCoh.{u, z} X ⥤ SheafOfModules.{z} (flatFppfStructureSheaf X) :=
  (flatFppfNativeQuasiCoherent.{u, z} X).ι

/-- The object property of quasi-coherent modules on the lisse-étale site of an
algebraic stack. -/
abbrev lisseEtaleQuasiCoherent (X : GroupoidsOver S) [AlgebraicStack X] :
    ObjectProperty (SheafOfModules.{u} (lisseEtaleStructureSheaf X)) :=
  lisseEtaleNativeQuasiCoherent.{u, u} X

/-- A lisse-étale `𝒪`-module lies in `lisseEtaleQuasiCoherent` if and only if it
is quasi-coherent. -/
theorem mem_lisseEtaleQCoh_iff {X : GroupoidsOver S} [AlgebraicStack X]
    (H : SheafOfModules.{u} (lisseEtaleStructureSheaf X)) :
    lisseEtaleQuasiCoherent X H ↔ H.IsQuasicoherent :=
  SheafOfModules.CoefficientLift.nativeQuasicoherent_iff _ H

/-- The category of quasi-coherent modules on the lisse-étale site of an
algebraic stack. -/
abbrev lisseEtaleQCoh (X : GroupoidsOver S) [AlgebraicStack X] :=
  (lisseEtaleQuasiCoherent X).FullSubcategory

namespace lisseEtaleQCoh

/-- Compatibility with the original native quasi-coherence class. -/
instance (priority := 100) obj_isQuasicoherent {X : GroupoidsOver S} [AlgebraicStack X]
    (F : lisseEtaleQCoh X) : F.obj.IsQuasicoherent :=
  (mem_lisseEtaleQCoh_iff F.obj).mp F.property

/-- The inclusion of quasi-coherent lisse-étale modules into all lisse-étale
`𝒪`-modules. -/
abbrev inclusion (X : GroupoidsOver S) [AlgebraicStack X] :
    lisseEtaleQCoh X ⥤ SheafOfModules.{u} (lisseEtaleStructureSheaf X) :=
  (lisseEtaleQuasiCoherent X).ι

end lisseEtaleQCoh

/-- The object property of quasi-coherent modules on the flat-fppf site of an
algebraic stack. -/
abbrev flatFppfQuasiCoherent (X : GroupoidsOver S) [AlgebraicStack X] :
    ObjectProperty (SheafOfModules.{u} (flatFppfStructureSheaf X)) :=
  flatFppfNativeQuasiCoherent.{u, u} X

/-- A flat-fppf `𝒪`-module lies in `flatFppfQuasiCoherent` if and only if it is
quasi-coherent. -/
theorem mem_flatFppfQCoh_iff {X : GroupoidsOver S} [AlgebraicStack X]
    (H : SheafOfModules.{u} (flatFppfStructureSheaf X)) :
    flatFppfQuasiCoherent X H ↔ H.IsQuasicoherent :=
  SheafOfModules.CoefficientLift.nativeQuasicoherent_iff _ H

/-- The category of quasi-coherent modules on the flat-fppf site of an
algebraic stack. -/
abbrev flatFppfQCoh (X : GroupoidsOver S) [AlgebraicStack X] :=
  (flatFppfQuasiCoherent X).FullSubcategory

namespace flatFppfQCoh

/-- Compatibility with the original native quasi-coherence class. -/
instance (priority := 100) obj_isQuasicoherent {X : GroupoidsOver S} [AlgebraicStack X]
    (F : flatFppfQCoh X) : F.obj.IsQuasicoherent :=
  (mem_flatFppfQCoh_iff F.obj).mp F.property

/-- The inclusion of quasi-coherent flat-fppf modules into all flat-fppf
`𝒪`-modules. -/
abbrev inclusion (X : GroupoidsOver S) [AlgebraicStack X] :
    flatFppfQCoh X ⥤ SheafOfModules.{u} (flatFppfStructureSheaf X) :=
  (flatFppfQuasiCoherent X).ι

end flatFppfQCoh

end AlgebraicGeometry.AlgebraicStack
