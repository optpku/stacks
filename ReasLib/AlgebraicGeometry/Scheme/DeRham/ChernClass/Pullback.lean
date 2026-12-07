module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ChernClass
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X' X S' S : Scheme.{u}}
variable {f : X' ⟶ X} {h' : X' ⟶ S'} {h : X ⟶ S} {g : S' ⟶ S}

-- Local instance justification: use the canonical coefficient-site derived direct image and
-- the canonical strong monoidal structure on pullback of scheme modules.
attribute [local instance] CanonicalTensor.coefficientPushforward_hasRightDerived
  Scheme.Modules.pullbackMonoidal

/-- Geometric pullback along any commutative square carries the canonical de Rham first
Chern class to that of the pulled-back invertible module (Stacks, Tag 0FMD).
No smoothness, affineness, or cartesian hypothesis on the square is needed. -/
theorem firstChernClass_pullback (sq : CommSq f h' h g)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    (Cohomology.restrictedPullback sq 2).hom (firstChernClass h L) =
      firstChernClass h' ((Scheme.Modules.pullback f).obj L) := sorry

/-- The direct-sum even realization carries the same canonical first-Chern pullback formula. -/
theorem canonicalEvenFirstChern_pullback (sq : CommSq f h' h g)
    (L : X.Modules) [Scheme.Modules.Invertible L] :
    Cohomology.Even.pullback sq (Cohomology.Even.firstChern h L) =
      Cohomology.Even.firstChern h' ((Scheme.Modules.pullback f).obj L) := by
  exact Cohomology.Even.pullback_firstChern sq L

namespace CanonicalChern

open ComplexShape RingedSite.Hom
open Functor.RightDerived.Homotopy

-- Use the same canonical derived-category and sections models as `hodgeSource`.
attribute [local instance] RingedSite.Hom.moduleCat_hasDerivedCategory
  SheafOfModules.RingedSite.moduleCategoryHasDerivedCategory
  RingedSite.Hom.moduleGlobalSectionsFunctor_additive
  RingedSite.Hom.moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor

/-- A geometric cochain map induces pullback on hypercohomology: localize it, apply
right-derived direct image and the canonical global-sections comparison, then take homology.
Restriction of scalars only changes the module structure, so the result is an additive map. -/
def cochainPullback (sq : CommSq f h' h g)
    {K : CochainComplex (RingedSite.ModuleCat.{u}
      (RingedSpace.DeRham.coefficientSite h.toLRSHom.toShHom)) ℤ}
    {L : CochainComplex (RingedSite.ModuleCat.{u}
      (RingedSpace.DeRham.coefficientSite h'.toLRSHom.toShHom)) ℤ}
    (φ : K ⟶ (modulePushforwardComplex (Cohomology.coefficientHom sq)).obj L)
    (n : ℤ) :
    cochainCohomology (B := _root_.ModuleCat.{u} (coefficientRing h))
      (moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite h.toLRSHom.toShHom)) K n →+
    cochainCohomology (B := _root_.ModuleCat.{u} (coefficientRing h'))
      (moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite h'.toLRSHom.toShHom)) L n := by
  let t :=
    (moduleLocalization.{u}
      (RingedSpace.DeRham.coefficientSite h.toLRSHom.toShHom)).map
        ((HomotopyCategory.quotient _ (up ℤ)).map φ) ≫
    (Functor.totalRightDerivedUnit
      (modulePushforwardToDerived.{u} (Cohomology.coefficientHom sq))
      (moduleLocalization.{u}
        (RingedSpace.DeRham.coefficientSite h'.toLRSHom.toShHom))
      (ModuleQis.{u}
        (RingedSpace.DeRham.coefficientSite h'.toLRSHom.toShHom))).app
      ((HomotopyCategory.quotient _ (up ℤ)).obj L)
  let tΓ :=
    (moduleDerivedGlobalSections.{u}
      (RingedSpace.DeRham.coefficientSite h.toLRSHom.toShHom)).map t ≫
    (Cohomology.derivedGlobalComparisonInv sq).app (DerivedCategory.Q.obj L)
  exact ((DerivedCategory.homologyFunctor (ModuleCat.{u} (coefficientRing h)) n).map tΓ ≫
    (Functor.MapDerivedCategory.homologyIso
      (globalSectionsRestriction.{u, u, u, u, u, u} (Cohomology.coefficientHom sq))
      ((moduleDerivedGlobalSections.{u}
        (RingedSpace.DeRham.coefficientSite h'.toLRSHom.toShHom)).obj
        (DerivedCategory.Q.obj L)) n).hom).hom.toAddMonoidHom

/-- Geometric pullback of relative `a`-forms, placed in degree `i`. -/
def formSinglePullback (sq : CommSq f h' h g) (a : ℕ) (i : ℤ) :
    formSingle h a i ⟶
      (modulePushforwardComplex (Cohomology.coefficientHom sq)).obj (formSingle h' a i) :=
  (CochainComplex.singleFunctor _ i).map
    ((RingedSpace.DeRham.map
      (sq.map (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace))).f a) ≫
  (HomologicalComplex.singleMapHomologicalComplex
    (modulePushforward (Cohomology.coefficientHom sq)) (up ℤ) i).inv.app
      ((RingedSpace.DeRham.complex h'.toLRSHom.toShHom).X a)

/-- Pullback on Hodge cohomology is induced by the actual geometric map on relative forms. -/
def hodgePullback (sq : CommSq f h' h g) (a q : ℕ) :
    hodgeCohomology h a q →+ hodgeCohomology h' a q :=
  cochainPullback sq (formSinglePullback sq a 0) q

/-- The component of truncated pullback keeps the geometric component in active degrees
and is zero below the cutoff. Only the explicit stage term isomorphisms are used. -/
def truncatedPullbackComponent (sq : CommSq f h' h g) (p i : ℤ) :
    (LogarithmicForms.truncatedComplex h p).X i ⟶
      ((modulePushforwardComplex (Cohomology.coefficientHom sq)).obj
        (LogarithmicForms.truncatedComplex h' p)).X i :=
  if hpi : p ≤ i then
    (CochainComplex.Brutal.Stage.xIso
      (LogarithmicForms.coefficientComplex h) p i hpi).hom ≫
    (Cohomology.extendedPullback sq).f i ≫
    (modulePushforward (Cohomology.coefficientHom sq)).map
      (CochainComplex.Brutal.Stage.xIso
        (LogarithmicForms.coefficientComplex h') p i hpi).inv
  else 0

/-- Restricting the geometric cochain map to active degrees commutes with differentials. -/
theorem truncatedPullbackComponent_comm (sq : CommSq f h' h g) (p i j : ℤ)
    (hij : (up ℤ).Rel i j) :
    (LogarithmicForms.truncatedComplex h p).d i j ≫
        truncatedPullbackComponent sq p j =
      truncatedPullbackComponent sq p i ≫
        ((modulePushforwardComplex (Cohomology.coefficientHom sq)).obj
          (LogarithmicForms.truncatedComplex h' p)).d i j := sorry

/-- The geometric map of brutal truncations, with component formula fixed above. -/
def truncatedComplexPullback (sq : CommSq f h' h g) (p : ℤ) :
    LogarithmicForms.truncatedComplex h p ⟶
      (modulePushforwardComplex (Cohomology.coefficientHom sq)).obj
        (LogarithmicForms.truncatedComplex h' p) where
  f := truncatedPullbackComponent sq p
  comm' := fun i j hij ↦ (truncatedPullbackComponent_comm sq p i j hij).symm

/-- The truncated geometric pullback commutes with inclusion in the full de Rham complex. -/
theorem truncatedComplexPullback_comp_inclusion (sq : CommSq f h' h g) (p : ℤ) :
    truncatedComplexPullback sq p ≫
        (modulePushforwardComplex (Cohomology.coefficientHom sq)).map
          (CochainComplex.Brutal.Stage.ι (LogarithmicForms.coefficientComplex h') p) =
      CochainComplex.Brutal.Stage.ι (LogarithmicForms.coefficientComplex h) p ≫
        Cohomology.extendedPullback sq := sorry

/-- The truncated geometric pullback commutes with projection onto the leading form. -/
theorem truncatedComplexPullback_comp_projection (sq : CommSq f h' h g) (a : ℕ) :
    truncatedComplexPullback sq a ≫
        (modulePushforwardComplex (Cohomology.coefficientHom sq)).map
          (LogarithmicForms.truncatedProjection h' a) =
      LogarithmicForms.truncatedProjection h a ≫ formSinglePullback sq a a := sorry

/-- Pullback on truncated hypercohomology, induced by the specified geometric cochain map. -/
def truncatedPullback (sq : CommSq f h' h g) (p n : ℤ) :
    hodgeSource h p n →+ hodgeSource h' p n :=
  cochainPullback sq (truncatedComplexPullback sq p) n

/-- The truncated `dlog` map is natural for the canonical Picard pullback. -/
theorem dlogNaturality (sq : CommSq f h' h g) (x : X.PicardGroup) :
    truncatedPullback sq 1 2 (dlogCohomologyMap h x) =
      dlogCohomologyMap h' (Scheme.Hom.picardPullback f x) := sorry

/-- The canonical truncated pullback commutes with the de Rham inclusion on cohomology. -/
theorem deRhamComparison (sq : CommSq f h' h g) (z : hodgeSource h 1 2) :
    (Cohomology.restrictedPullback sq 2).hom ((hodgeMap h 1 2).hom z) =
      (hodgeMap h' 1 2).hom (truncatedPullback sq 1 2 z) := sorry

/-- The canonical truncated pullback commutes with the Hodge projection on cohomology. -/
theorem hodgeComparison (sq : CommSq f h' h g) (z : hodgeSource h 1 2) :
    hodgePullback sq 1 1 (hodgeProjection h 1 z) =
      hodgeProjection h' 1 (truncatedPullback sq 1 2 z) := sorry

/-- Naturality of the canonical de Rham first Chern homomorphism. -/
theorem deRhamFirstChern_naturality (sq : CommSq f h' h g) :
    ((Cohomology.restrictedPullback sq 2).hom.toAddMonoidHom).comp
        (firstChernClassOfPicard h) =
      (firstChernClassOfPicard h').comp (Scheme.Hom.picardPullback f) := by
  ext x
  change (Cohomology.restrictedPullback sq 2).hom (firstChernClassOfPicard h x) =
    firstChernClassOfPicard h' (Scheme.Hom.picardPullback f x)
  rw [← hodgeMap_dlog h x, deRhamComparison, dlogNaturality, hodgeMap_dlog]

/-- Naturality of the Hodge first Chern homomorphism for geometric pullback. -/
theorem hodgeFirstChern_naturality (sq : CommSq f h' h g) :
    (hodgePullback sq 1 1).comp (hodgeFirstChern h) =
      (hodgeFirstChern h').comp (Scheme.Hom.picardPullback f) := by
  ext x
  change hodgePullback sq 1 1 (hodgeFirstChern h x) =
    hodgeFirstChern h' (Scheme.Hom.picardPullback f x)
  rw [← hodgeProjection_dlog h x, hodgeComparison, dlogNaturality, hodgeProjection_dlog]

/-- Pointwise canonical de Rham first Chern naturality. -/
theorem deRhamFirstChern_naturality_apply (sq : CommSq f h' h g) (x : X.PicardGroup) :
    (Cohomology.restrictedPullback sq 2).hom (firstChernClassOfPicard h x) =
      firstChernClassOfPicard h' (Scheme.Hom.picardPullback f x) :=
  DFunLike.congr_fun (deRhamFirstChern_naturality sq) x

/-- Pointwise canonical Hodge first Chern naturality. -/
theorem hodgeFirstChern_naturality_apply (sq : CommSq f h' h g) (x : X.PicardGroup) :
    hodgePullback sq 1 1 (hodgeFirstChern h x) =
      hodgeFirstChern h' (Scheme.Hom.picardPullback f x) :=
  DFunLike.congr_fun (hodgeFirstChern_naturality sq) x

end CanonicalChern

end AlgebraicGeometry.Scheme.DeRham
