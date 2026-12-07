module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.Topology.Sheaf.Cohomology.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Global-sections modules on scheme cohomology

This leaf gives the canonical module structure on cohomology over the global
section ring, and its restriction along a morphism to an affine scheme.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R]
variable {X : Scheme.{u}}
variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
variable [HasExt (Sheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u})]

/-- Degree-`p` cohomology with scalars restricted along
`f : X ⟶ Spec R`, functorially in the scheme module. -/
noncomputable abbrev cohomologyFunctor
    (f : X ⟶ Spec (CommRingCat.of R)) (p : ℕ) : X.Modules ⥤ ModuleCat R :=
  Scheme.Modules.cohomologyFunctor X p ⋙
    ModuleCat.restrictScalars (globalSectionsMap f)

/-- The degree-`p` cohomology of a scheme module, viewed as an `R`-module by
restriction of scalars along a morphism `f : X ⟶ Spec R`. -/
noncomputable abbrev cohomology
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) : ModuleCat R :=
  (cohomologyFunctor f p).obj F

/-- Forgetting the affine-base scalar action agrees with forgetting the canonical
`Γ(X, ⊤)`-module structure. -/
@[simp]
theorem cohomology_forget
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) :
    (forget₂ (ModuleCat R) AddCommGrpCat.{u}).obj (cohomology f F p) =
      (forget₂ (ModuleCat Γ(X, ⊤)) AddCommGrpCat.{u}).obj
        (Scheme.Modules.cohomology F p) := by
  rfl

/-- Restricting scalars changes neither the additive comparison nor its normalization. -/
noncomputable abbrev cohomologyForgetIso
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) :
    (forget₂ (ModuleCat R) AddCommGrpCat.{u}).obj (cohomology f F p) ≅
      RingedSpace.moduleCohomology F p :=
  Scheme.Modules.cohomologyForgetIso F p

/-- The additive object of affine-base cohomology is canonically isomorphic to
ordinary cohomology; no strict equality between the two constructions is asserted. -/
theorem cohomologyForget_obj_eq
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) :
    IsIsomorphic
      ((forget₂ (ModuleCat R) AddCommGrpCat.{u}).obj (cohomology f F p))
      (RingedSpace.moduleCohomology F p) := by
  exact ⟨cohomologyForgetIso f F p⟩

/-- The specified forward resolution comparison from affine-base module cohomology to
cohomology of the underlying additive sheaf. Its construction uses no inverse of a comparison. -/
noncomputable def cohomologyUnderlyingComparison
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) :
    (forget₂ (ModuleCat R) AddCommGrpCat.{u}).obj (cohomology f F p) ⟶
      RingedSpace.moduleCohomology F p :=
  (RingedSpace.moduleCohomologyAtOpenForgetComparison (⊤ : X.Opens) p).app F

/-- The forward resolution comparison is the forward map of the existing canonical
comparison isomorphism. -/
@[simp]
theorem cohomologyUnderlyingComparison_eq
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) :
    cohomologyUnderlyingComparison f F p = (cohomologyForgetIso f F p).hom := rfl

/-- The specified comparison is invertible. This property is not used to choose data in
`cohomologyUnderlyingComparison` or `cohomologyMapToUnderlying`. -/
theorem cohomologyUnderlyingComparison_isIso
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) :
    IsIso (cohomologyUnderlyingComparison f F p) := by
  rw [cohomologyUnderlyingComparison_eq]
  infer_instance

/-- An actual sheaf map `F ⟶ π_* G` induces a canonical additive cohomology arrow.
The source comparison is the forward resolution map, and change of space is exact
additive pullback on Ext followed by the adjunction counit. The target is additive sheaf
cohomology, so no inverse resolution comparison is needed. -/
noncomputable def cohomologyMapToUnderlying
    {Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (π : Y ⟶ X)
    {F : X.Modules} {G : Y.Modules}
    (θ : F ⟶ (Scheme.Modules.pushforward π).obj G) (p : ℕ) :
    (forget₂ (ModuleCat R) AddCommGrpCat.{u}).obj (cohomology f F p) ⟶
      RingedSpace.moduleCohomology G p :=
  cohomologyUnderlyingComparison f F p ≫
    CategoryTheory.Sheaf.cohomologyMap
      ((SheafOfModules.toSheaf X.ringCatSheaf).map θ) p ⊤ ≫
    CategoryTheory.Sheaf.pushforwardCohomologyMap π.base
      ((SheafOfModules.toSheaf Y.ringCatSheaf).obj G) p ⊤

/-- The dimension of scheme-module cohomology for the canonical scalar action induced by an
affine-base morphism.  This packages the morphism-dependent module datum so numerical clients do
not need to reconstruct a local instance. -/
noncomputable def cohomologyFinrank
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) : ℕ :=
  Module.finrank R (cohomology f F p)

/-- `cohomologyFinrank` is the ordinary module finrank for the scalar action induced by the
specified affine-base morphism. -/
theorem cohomologyFinrank_def
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) (p : ℕ) :
    cohomologyFinrank f F p =
      Module.finrank R (cohomology f F p) := sorry

end AlgebraicGeometry.Scheme.Hom
