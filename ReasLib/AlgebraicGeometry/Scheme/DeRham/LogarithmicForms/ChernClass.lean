module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ChernClass
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.LogarithmicForms.Realization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LogarithmicForms

variable {X S : Scheme.{u}}

/-- The map on cohomology induced by the inclusion of logarithmic forms into all relative
differential forms. -/
noncomputable def toAmbientCohomology (f : X ⟶ S) (i q : ℕ) :
    H f i q →+ Sheaf.H.{u} (additiveTerm f i) q :=
  Sheaf.H.map (logarithmicForms f i).arrow q

/-- The logarithmic-to-ambient cohomology map is induced by the subsheaf inclusion. -/
theorem toAmbientCohomology_apply (f : X ⟶ S) (i q : ℕ) (x : H f i q) :
    toAmbientCohomology f i q x =
      Sheaf.H.map (logarithmicForms f i).arrow q x := rfl

/-- The inclusion of logarithmic one-forms is compatible with `dlog` on cohomology. -/
theorem toAmbientCohomology_dlog (f : X ⟶ S) :
    (toAmbientCohomology f 1 1).comp (Sheaf.H.map (dlog f) 1) =
      Sheaf.H.map (ambientDlog f) 1 := by
  apply AddMonoidHom.ext
  intro x
  change Sheaf.H.map (logarithmicForms f 1).arrow 1
    (Sheaf.H.map (dlog f) 1 x) = Sheaf.H.map (ambientDlog f) 1 x
  rw [← Sheaf.H.map_comp_apply, dlog_arrow]

/-- The actual logarithmic cochain map and the fixed coefficient bridge induce the
comparison with truncated hypercohomology. -/
noncomputable def toTruncated (f : X ⟶ S) : H f 1 1 →+ hodgeSource f 1 2 :=
  (canonicalToTruncatedCohomology f).hom

/-- Inclusion into ambient one-forms followed by the canonical Hodge comparison. -/
noncomputable def toHodge (f : X ⟶ S) : H f 1 1 →+ hodgeCohomology f 1 1 :=
  (CanonicalChern.ambientToHodge f 1 1).comp (toAmbientCohomology f 1 1)

/-- The logarithmic-to-Hodge map applies by first passing to ambient one-forms. -/
theorem toHodge_apply (f : X ⟶ S) (x : H f 1 1) :
    toHodge f x = CanonicalChern.ambientToHodge f 1 1
      (toAmbientCohomology f 1 1 x) := rfl

/-- The canonical truncation comparison sends the logarithmic first Chern class to
`gammaOne`. -/
theorem firstChern_toTruncated (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    toTruncated f (firstChernClass f L) = gammaOne f L := sorry

/-- The canonical de Rham comparison sends the logarithmic first Chern class to the relative
de Rham first Chern class. -/
theorem firstChern_toDeRham (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    toDeRhamCohomology f (firstChernClass f L) =
      DeRham.firstChernClass f L := rfl

/-- The realization through the actual logarithmic cochain map sends the logarithmic
first Chern class to the relative de Rham first Chern class. -/
theorem firstChern_canonicalToDeRham (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    canonicalToDeRhamCohomology f (firstChernClass f L) =
      DeRham.firstChernClass f L := by
  rw [canonicalToDeRhamCohomology_eq_toDeRhamCohomology, firstChern_toDeRham]

/-- The canonical inclusion and Hodge comparison send the logarithmic first Chern class to
the Hodge first Chern class. -/
theorem firstChern_toHodge (f : X ⟶ S)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    toHodge f (firstChernClass f L) =
      CanonicalChern.hodgeFirstChern f (Scheme.Modules.picardClass L) := by
  change CanonicalChern.ambientToHodge f 1 1
    (((toAmbientCohomology f 1 1).comp (Sheaf.H.map (dlog f) 1))
      (SheafOfModules.RingedSite.PicardGroup.cohomologyClass X.sheaf
        (Scheme.Modules.picardClass L))) = _
  rw [toAmbientCohomology_dlog]
  rfl

end LogarithmicForms

end DeRham

end Scheme

end AlgebraicGeometry
