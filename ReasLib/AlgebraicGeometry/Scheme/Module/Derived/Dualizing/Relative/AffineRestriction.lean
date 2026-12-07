module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AffineOpenSquare
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Monoidal
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

noncomputable section

universe u

attribute [local instance] SheafOfModules.RingedSite.moduleCategoryHasMapBifunctor

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

variable {X S : Scheme.{u}} {f : X ⟶ S}
variable [Flat f] [LocallyOfFinitePresentation f]
variable [∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase f.toShHom).carrier,
  DerivedCategory.DerivedTensor.Right.Has
    (C := RingedSpace.Modules
      ((RingedSpace.Hom.inverseImageBase f.toShHom).restrict U.isOpenEmbedding))]
variable {W : (pullback f f).Opens} {δ : X ⟶ W.toScheme} [IsClosedImmersion δ]
variable {hδ : δ ≫ W.ι = pullback.diagonal f}
variable [MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace)]
variable [MonoidalCategory (RingedSpace.ModuleDerived W.toScheme.toRingedSpace)]
variable [(RingedSpace.moduleDerivedPushforward δ.toShHom).LaxMonoidal]
variable {H : MonoidalClosed (RingedSpace.ModuleDerived W.toScheme.toRingedSpace)}

/-- Regard the complex underlying a scheme-relative dualizing complex as a derived module
with quasicoherent cohomology. -/
noncomputable def toDerivedQCoh (C : RelativeDualizingComplex f W δ hδ H) :
    AlgebraicGeometry.Scheme.DerivedQCoh X :=
  ⟨C.complex,
    ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty
      ((ModuleDerived.isPerfectRelativeTo_iff f C.complex).mp C.isPerfect).1⟩

/-- The derived module underlying `C.toDerivedQCoh` is `C.complex`. -/
theorem toDerivedQCoh_obj (C : RelativeDualizingComplex f W δ hδ H) :
    C.toDerivedQCoh.obj = C.complex := sorry

/-- Restrict a scheme-relative dualizing complex to an affine open and take derived affine
global sections. -/
noncomputable def affineRestriction
    {A : Type u} [CommRing A] (C : RelativeDualizingComplex f W δ hδ H)
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j] :
    DerivedCategory (ModuleCat A) :=
  (AlgebraicGeometry.Scheme.DerivedQCoh.affineGlobalSections (CommRingCat.of A)).obj
    ((AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion.pullback j).obj C.toDerivedQCoh)

/-- `C.affineRestriction j` is affine global sections of the derived open restriction of
`C.toDerivedQCoh`. -/
theorem affineRestriction_def
    {A : Type u} [CommRing A] (C : RelativeDualizingComplex f W δ hδ H)
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j] :
    C.affineRestriction j =
      (AlgebraicGeometry.Scheme.DerivedQCoh.affineGlobalSections (CommRingCat.of A)).obj
        ((AlgebraicGeometry.Scheme.DerivedQCoh.OpenImmersion.pullback j).obj C.toDerivedQCoh) := sorry

section CanonicalStructure

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable [DerivedCategory.InternalHom.RHom.Has (A := A ⊗[R] A)]
variable {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
variable [∀ U : TopologicalSpace.Opens (RingedSpace.Hom.inverseImageBase f.toShHom).carrier,
  DerivedCategory.DerivedTensor.Right.Has
    (C := RingedSpace.Modules
      ((RingedSpace.Hom.inverseImageBase f.toShHom).restrict U.isOpenEmbedding))]
variable (W : (pullback f f).Opens) (δ : X ⟶ W.toScheme) [IsClosedImmersion δ]
variable (hδ : δ ≫ W.ι = pullback.diagonal f)
variable [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends W.toScheme.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.TensorDescends W.toScheme.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.IsLocalization W.toScheme.toRingedSpace]
variable [RingedSite.Hom.ModuleDerived.KFlat.TermwiseFlat.IsLocalization.{u, u, u}
  W.toScheme.toRingedSpace.sheaf]

local instance canonicalMappedTensorTotals :
    Functor.Cochain.HasMappedTensorTotals
      (RingedSpace.opensRingedSiteHom δ.toShHom).modulePullback.{u} :=
  fun _ _ ↦ inferInstance

variable [Functor.Homotopy.Cochain.TensorComparison.IsInvertible
  (RingedSpace.opensRingedSiteHom δ.toShHom).modulePullback.{u}]
variable [IsIso (RingedSite.Hom.modulePullbackDerived.GoodModels.comparison
  (RingedSpace.opensRingedSiteHom δ.toShHom))]

local instance canonicalMonoidalX :
    MonoidalCategory (RingedSpace.ModuleDerived X.toRingedSpace) :=
  RingedSpace.ModuleDerived.monoidalCategory X.toRingedSpace

local instance canonicalMonoidalW :
    MonoidalCategory (RingedSpace.ModuleDerived W.toScheme.toRingedSpace) :=
  RingedSpace.ModuleDerived.monoidalCategory W.toScheme.toRingedSpace

local instance canonicalPushforwardLax :
    (RingedSpace.moduleDerivedPushforward δ.toShHom).LaxMonoidal := by
  letI : (RingedSpace.modulePullbackDerived δ.toShHom).OplaxMonoidal :=
    (RingedSite.Hom.modulePullbackDerived.monoidal
      (RingedSpace.opensRingedSiteHom δ.toShHom)).toOplaxMonoidal
  exact (RingedSpace.moduleDerivedAdjunction δ.toShHom).rightAdjointLaxMonoidal

variable (H : MonoidalClosed (RingedSpace.ModuleDerived W.toScheme.toRingedSpace))

/-- Restriction of a relative dualizing complex to a commutative square of affine open
immersions is relative dualizing for the induced affine algebra map.  The ambient derived
tensor and the lax structure on the closed immersion are fixed to the canonical K-flat/open-site
owners, so a shifted tensor cannot satisfy the scheme-side premise. The good-flat-model
localization and invertibility of the two specified canonical comparisons are explicit proof
boundaries; no deferred theorem is installed to select localization or inverse data. -/
theorem affineRestriction_isRelativeDualizingComplex
    (C : Scheme.RelativeDualizingComplex f W δ hδ H)
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (i : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion i]
    (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ i) :
    @CategoryTheory.DerivedCategory.IsRelativeDualizingComplex R _ A _ _
      (Scheme.Hom.flatOfOpenSquare f j i hcomm)
      (Scheme.Hom.finitePresentationOfOpenSquare f j i hcomm) inferInstance
      (C.affineRestriction j) := sorry

end CanonicalStructure

end AlgebraicGeometry.Scheme.RelativeDualizingComplex
