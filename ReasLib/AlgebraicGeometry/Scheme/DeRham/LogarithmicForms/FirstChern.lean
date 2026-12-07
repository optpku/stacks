module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.LocallyRinged
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

namespace LogarithmicForms

instance schemeSheafIsLocallyRinged (X : Scheme.{u}) : X.sheaf.IsLocallyRinged :=
  RingedSpace.StalkLocalRing.instIsLocallyRinged X.toRingedSpace

noncomputable instance hasExtAddCommGrpSheaf (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  CategoryTheory.hasExt_of_enoughInjectives _

/-- Cohomology of the additive logarithmic-form subsheaf. -/
abbrev H (f : X ⟶ S) (i q : ℕ) : Type u :=
  Sheaf.H.{u} (logarithmicForms f i :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) q

/-- Logarithmic-form cohomology is sheaf cohomology of `logarithmicForms f i`. -/
theorem H_def (f : X ⟶ S) (i q : ℕ) :
    H f i q = Sheaf.H.{u} (logarithmicForms f i :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) q := rfl

/-- The canonical homomorphism from the Picard group to first logarithmic-form cohomology. -/
noncomputable def firstChernHom (f : X ⟶ S) : X.PicardGroup →+ H f 1 1 :=
  (Sheaf.H.map (AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.dlog f) 1).comp
    (SheafOfModules.RingedSite.PicardGroup.cohomologyClass X.sheaf)

/-- The logarithmic first-Chern homomorphism is the Picard cohomology class followed by
the cohomology map induced by `dlog`. -/
theorem firstChernHom_apply (f : X ⟶ S) (x : X.PicardGroup) :
    firstChernHom f x = Sheaf.H.map
      (AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.dlog f) 1
      (SheafOfModules.RingedSite.PicardGroup.cohomologyClass X.sheaf x) := rfl

/-- The logarithmic first Chern class of an invertible module. -/
noncomputable def firstChernClass (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] : H f 1 1 :=
  firstChernHom f (Scheme.Modules.picardClass L)

/-- The logarithmic first Chern class is obtained by applying `firstChernHom` to the
Picard class. -/
theorem firstChernClass_eq (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    firstChernClass f L = firstChernHom f (Scheme.Modules.picardClass L) := rfl

end LogarithmicForms

end AlgebraicGeometry.Scheme.DeRham
