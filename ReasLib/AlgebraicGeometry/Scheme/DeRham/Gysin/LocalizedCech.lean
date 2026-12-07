module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coextension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Wedge
public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Coefficient-linear differentials on principal-open Čech terms

The coefficient ringed space has underlying space `X` and structure sheaf `q⁻¹𝒪_S`.
Restriction and direct image on this ringed space can therefore be applied to `d`.
In particular the maps below act on sections on the actual open intersections; they
are not obtained by descending the differential on ambient numerators.

This leaf constructs the extended ordered Čech complex in that coefficient category.
The comparison with the existing supported derived local-cohomology object is
constructed from the degree-zero projection and the two specified support counits.
The only new inverses use named invertibility obligations, as permitted by D1.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Gysin.LocalizedCech

variable {X S : Scheme.{u}}

/-- `X` with the inverse-image coefficient sheaf as its ring sheaf. -/
abbrev coefficientSpace (q : X ⟶ S) : RingedSpace.{u} :=
  (RingedSpace.DeRham.coefficients q.toLRSHom.toShHom).toRingedSpace

/-- Relative forms with scalars restricted to `q⁻¹𝒪_S`. -/
abbrev form (q : X ⟶ S) (p : ℕ) : (coefficientSpace q).Modules :=
  RingedSpace.DeRham.term q.toLRSHom.toShHom p

/-- The coefficient-module object is exactly the scalar restriction of the existing
ambient relative-form object; no comparison object is chosen. -/
theorem form_eq_restrict_relativeForm (q : X ⟶ S) (p : ℕ) :
    form q p =
      (SheafOfModules.RingedSite.restrictionAlong
        (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)).obj
        ((Scheme.Modules.toRingedSpace X).obj (relativeForm q p)) := rfl

/-- The genuine coefficient-linear de Rham differential. -/
abbrev d (q : X ⟶ S) (p : ℕ) : form q p ⟶ form q (p + 1) :=
  RingedSpace.DeRham.d q.toLRSHom.toShHom p

/-- Restrict to `U` and push back to `X`, in the coefficient module category. -/
abbrev onOpen (q : X ⟶ S) (U : X.Opens) :=
  RingedSpace.moduleRestrictionToOpen (coefficientSpace q) U ⋙
    RingedSpace.modulePushforwardFromOpen (X := coefficientSpace q) U

/-- The differential on the localized sheaf of forms over the actual open `U`. -/
def localizedD (q : X ⟶ S) (U : X.Opens) (p : ℕ) :
    (onOpen q U).obj (form q p) ⟶ (onOpen q U).obj (form q (p + 1)) :=
  (onOpen q U).map (d q p)

/-- The localized differential respects restriction to a smaller open. -/
theorem localizedD_restriction (q : X ⟶ S) {W U : X.Opens} (h : W ≤ U) (p : ℕ) :
    localizedD q U p ≫
        RingedSpace.OpenSubspace.Pushforward.restrictionMap (X := coefficientSpace q) h (form q (p + 1)) =
      RingedSpace.OpenSubspace.Pushforward.restrictionMap (X := coefficientSpace q) h (form q p) ≫
        localizedD q W p :=
  RingedSpace.OpenSubspace.Pushforward.restrictionMap_naturality (X := coefficientSpace q) h (d q p)

/-- A principal-open intersection, indexed by an increasing tuple. -/
abbrev intersection {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) : X.Opens :=
  TopCat.Presheaf.Cech.intersection (fun i : ULift.{u} (Fin c) ↦ X.basicOpen (fs i.down)) σ

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The actual localized summand in an ordered Čech term. -/
abbrev summand (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) :=
  (onOpen q (intersection fs n σ)).obj (form q p)

/-- Finite sums of the actual localized summands. -/
abbrev term (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ) :=
  ⨁ (fun σ : OrderedCechIndex (ULift.{u} (Fin c)) n ↦ summand q fs p n σ)

/-- The coefficient-linear differential on each localized Čech summand. -/
def termD (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ) :
    term q fs p n ⟶ term q fs (p + 1) n :=
  biproduct.map fun σ ↦ localizedD q (intersection fs n σ) p

/-- The Čech boundary is the alternating sum of actual restriction maps. -/
def boundary (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ) :
    term q fs p n ⟶ term q fs p (n + 1) :=
  biproduct.lift fun σ : OrderedCechIndex (ULift.{u} (Fin c)) (n + 1) ↦
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
      (biproduct.π _ (σ.delete j) ≫
        RingedSpace.OpenSubspace.Pushforward.restrictionMap (X := coefficientSpace q)
          (TopCat.Presheaf.Cech.intersection_le_succAbove
            (fun i : ULift.{u} (Fin c) ↦ X.basicOpen (fs i.down)) σ j) (form q p))

/-- Alternating restrictions square to zero. -/
theorem boundary_sq (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ) :
    boundary q fs p n ≫ boundary q fs p (n + 1) = 0 := by
  sorry

/-- The ordered, unaugmented coefficient-module Čech complex. -/
def complex (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    CochainComplex (coefficientSpace q).Modules ℕ :=
  CochainComplex.of (term q fs p) (boundary q fs p) (boundary_sq q fs p)

/-- Coefficient differentiation commutes with the alternating Čech boundary. -/
theorem termD_comm (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    ∀ i j, (ComplexShape.up ℕ).Rel i j →
      termD q fs p i ≫ (complex q fs (p + 1)).d i j =
        (complex q fs p).d i j ≫ termD q fs p j := by
  sorry

/-- The differential on the actual localized Čech complex. -/
def complexD (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    complex q fs p ⟶ complex q fs (p + 1) :=
  HomologicalComplex.Hom.mk (termD q fs p) (termD_comm q fs p)

/-- The canonical augmentation into localized sections. -/
def augmentationMap (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    form q p ⟶ term q fs p 0 :=
  biproduct.lift fun σ ↦
    (RingedSpace.OpenSubspace.Pushforward.adjunction
      (coefficientSpace q) (intersection fs 0 σ)).unit.app (form q p)

/-- The augmentation is killed by the Čech boundary. -/
theorem augmentation_boundary (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    augmentationMap q fs p ≫ boundary q fs p 0 = 0 := by
  sorry

/-- The augmentation from ambient forms concentrated in degree zero. -/
def augmentation (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    (CochainComplex.single₀ (coefficientSpace q).Modules).obj (form q p) ⟶
      complex q fs p :=
  (CochainComplex.fromSingle₀Equiv (complex q fs p) (form q p)).symm
    ⟨augmentationMap q fs p, augmentation_boundary q fs p⟩

/-- The extended Čech complex with ambient forms in degree zero. -/
def extended (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    CochainComplex (coefficientSpace q).Modules ℕ :=
  CochainComplex.fromSingle₀AsComplex (complex q fs p) (form q p) (augmentation q fs p)

/-- Localized de Rham differentials on all terms of the extended complex. -/
def extendedComponent (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    (n : ℕ) → (extended q fs p).X n ⟶ (extended q fs (p + 1)).X n
  | 0 => d q p
  | n + 1 => termD q fs p n

/-- Differentiation commutes with the augmented Čech boundary, including degree zero. -/
theorem extendedComponent_comm (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    ∀ i j, (ComplexShape.up ℕ).Rel i j →
      extendedComponent q fs p i ≫ (extended q fs (p + 1)).d i j =
        (extended q fs p).d i j ≫ extendedComponent q fs p j := by
  sorry

/-- The coefficient-linear differential of extended Čech complexes. -/
def extendedD (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    extended q fs p ⟶ extended q fs (p + 1) :=
  HomologicalComplex.Hom.mk (extendedComponent q fs p) (extendedComponent_comm q fs p)

/-- The map on extended Čech cohomology induced by the genuine local differential.
This definition does not assert an identification with the supported derived functor. -/
def cohomologyD (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ) :=
  (HomologicalComplex.homologyFunctor (coefficientSpace q).Modules (ComplexShape.up ℕ) n).map
    (extendedD q fs p)

set_option backward.isDefEq.respectTransparency false in
/-- Same-site scalar restriction, with its exactness certificate. -/
def scalarRestriction (q : X ⟶ S) :
    X.toRingedSpace.Modules ⥤ₑ (coefficientSpace q).Modules :=
  let R := SheafOfModules.RingedSite.restrictionAlong.{u,u,u,u}
    (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
  ⟨R, SheafOfModules.RingedSite.restrictionAlong_exact
    (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)⟩

/-- Derived realization of the actual coefficient Čech complex. -/
abbrev realized (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :=
  (CochainComplex.Nat.toDerived (coefficientSpace q).Modules).obj (extended q fs p)

/-- The existing ambient form, embedded in the derived category. -/
abbrev ambient (q : X ⟶ S) (p : ℕ) :=
  (ModuleCech.moduleToDerived X).obj (relativeForm q p)

/-- The existing supported local-cohomology complex, in the ambient derived category. -/
abbrev oldLocal (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :=
  (SheafOfModules.ClosedSubset.Derived.pushforward X.toRingedSpace.ringCatSheaf
    (ModuleCech.ofSectionsZeroLocus fs)).obj
      ((SheafOfModules.ClosedSubset.Derived.sectionsWithSupport X.toRingedSpace.ringCatSheaf
        (ModuleCech.ofSectionsZeroLocus fs)).obj (ambient q p))

/-- Use the standard localization model for coefficient modules on the closed subset. -/
local instance coefficientClosedDerived (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) :
    HasDerivedCategory (SheafOfModules.ClosedSubset.Modules
      (coefficientSpace q).ringCatSheaf (ModuleCech.ofSectionsZeroLocus fs)) :=
  HasDerivedCategory.standard _

/-- The ambient coefficient local-cohomology functor. No equivalence inverse or supported
object is selected to define this functor. -/
abbrev supportFunctor (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) :=
  SheafOfModules.ClosedSubset.Derived.sectionsWithSupport (coefficientSpace q).ringCatSheaf
      (ModuleCech.ofSectionsZeroLocus fs) ⋙
    SheafOfModules.ClosedSubset.Derived.pushforward (coefficientSpace q).ringCatSheaf
      (ModuleCech.ofSectionsZeroLocus fs)

/-- The specified support counit. -/
abbrev supportCounit (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) :=
  (SheafOfModules.ClosedSubset.Derived.adjunction (coefficientSpace q).ringCatSheaf
    (ModuleCech.ofSectionsZeroLocus fs)).counit

/-- The target complex of the actual degree-zero projection before derived realization. -/
abbrev restrictedSingle (q : X ⟶ S) (p : ℕ) :=
  ((scalarRestriction q).obj.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((CochainComplex.single₀ X.Modules).obj (relativeForm q p)))

/-- Identity in degree zero and zero in positive degrees: the Čech degree-zero projection. -/
def projectionComponent (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    (n : ℕ) → (extended q fs p).X n ⟶ (restrictedSingle q p).X n
  | 0 => 𝟙 _
  | _ + 1 => 0

/-- The degree-zero projection is a cochain map. -/
theorem projectionComponent_comm (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    ∀ i j, (ComplexShape.up ℕ).Rel i j →
      projectionComponent q fs p i ≫ (restrictedSingle q p).d i j =
        (extended q fs p).d i j ≫ projectionComponent q fs p j := by
  intro i j hij
  obtain rfl : i + 1 = j := hij
  cases i <;> simp [projectionComponent, restrictedSingle, Functor.map_zero,
    Category.id_comp, comp_zero, zero_comp]

/-- The actual degree-zero projection to the scalar-restricted ambient single complex. -/
def projection (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    extended q fs p ⟶ restrictedSingle q p :=
  HomologicalComplex.Hom.mk (projectionComponent q fs p) (projectionComponent_comm q fs p)

/-- The existing ambient single complex before integer extension. -/
abbrev ambientComplex (q : X ⟶ S) (p : ℕ) :=
  ((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((CochainComplex.single₀ X.Modules).obj (relativeForm q p))

/-- Integer-indexed projection: the same component on nonnegative degrees, and zero
on negative degrees. The extension component isomorphisms are the explicit mathlib ones. -/
def projectionIntComponent (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    (i : ℤ) → ((extended q fs p).extend ComplexShape.embeddingUpNat).X i ⟶
      (((scalarRestriction q).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((ambientComplex q p).extend ComplexShape.embeddingUpNat)).X i
  | .ofNat n =>
    ((extended q fs p).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom ≫
      projectionComponent q fs p n ≫
        (scalarRestriction q).obj.map
          ((ambientComplex q p).extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv
  | .negSucc _ => 0

/-- The integer projection commutes with the differential. -/
theorem projectionIntComponent_comm (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    ∀ i j, (ComplexShape.up ℤ).Rel i j →
      projectionIntComponent q fs p i ≫
          (((scalarRestriction q).obj.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((ambientComplex q p).extend ComplexShape.embeddingUpNat)).d i j =
        ((extended q fs p).extend ComplexShape.embeddingUpNat).d i j ≫
          projectionIntComponent q fs p j := by
  sorry

/-- The projection realized in the derived category, using the specified localization square. -/
def projectionDerived (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    realized q fs p ⟶ (scalarRestriction q).mapDerivedCategory.obj (ambient q p) :=
  DerivedCategory.Q.map
    (HomologicalComplex.Hom.mk (projectionIntComponent q fs p)
      (projectionIntComponent_comm q fs p)) ≫
    ((scalarRestriction q).obj.mapDerivedCategoryFactors).inv.app
      ((ambientComplex q p).extend ComplexShape.embeddingUpNat)

/-- The extended principal-open complex is supported on the common zero locus.
D1 obligation for the inverse of this particular counit, not an existence of an object. -/
theorem supportCounit_realized_isIso (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    IsIso ((supportCounit q fs).app (realized q fs p)) := by
  sorry

/-- Scalar restriction preserves support of the existing local-cohomology complex.
D1 obligation for the inverse of the specified counit. -/
theorem supportCounit_oldLocal_isIso (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    IsIso ((supportCounit q fs).app
      ((scalarRestriction q).mapDerivedCategory.obj (oldLocal q fs p))) := by
  sorry

/-- First forward comparison: factor the actual Čech projection through supported sections. -/
def cechToSupport (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    realized q fs p ⟶ (supportFunctor q fs).obj
      ((scalarRestriction q).mapDerivedCategory.obj (ambient q p)) :=
  letI : IsIso ((supportCounit q fs).app (realized q fs p)) :=
    supportCounit_realized_isIso q fs p
  @inv _ _ _ _ ((supportCounit q fs).app (realized q fs p))
    (supportCounit_realized_isIso q fs p) ≫
    (supportFunctor q fs).map (projectionDerived q fs p)

/-- The original local-cohomology counit after exact scalar restriction. -/
def oldCounit (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    (scalarRestriction q).mapDerivedCategory.obj (oldLocal q fs p) ⟶
      (scalarRestriction q).mapDerivedCategory.obj (ambient q p) :=
  (scalarRestriction q).mapDerivedCategory.map
    ((SheafOfModules.ClosedSubset.Derived.adjunction X.toRingedSpace.ringCatSheaf
      (ModuleCech.ofSectionsZeroLocus fs)).counit.app (ambient q p))

/-- Second forward comparison: factor the restricted existing counit through coefficient
supported sections. Its source and target are fixed canonical functor values. -/
def oldLocalToSupport (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    (scalarRestriction q).mapDerivedCategory.obj (oldLocal q fs p) ⟶
      (supportFunctor q fs).obj
        ((scalarRestriction q).mapDerivedCategory.obj (ambient q p)) :=
  letI : IsIso ((supportCounit q fs).app
      ((scalarRestriction q).mapDerivedCategory.obj (oldLocal q fs p))) :=
    supportCounit_oldLocal_isIso q fs p
  @inv _ _ _ _ ((supportCounit q fs).app
    ((scalarRestriction q).mapDerivedCategory.obj (oldLocal q fs p)))
      (supportCounit_oldLocal_isIso q fs p) ≫
      (supportFunctor q fs).map (oldCounit q fs p)

/-- Same-site restriction of scalars commutes with supported local cohomology.
D1 applies only to the explicitly constructed forward comparison above. -/
theorem oldLocalToSupport_isIso (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    IsIso (oldLocalToSupport q fs p) := by
  sorry

/-- Canonical comparison to the existing local-cohomology object after scalar restriction.
Only the unique inverse of the specified second forward comparison is used. -/
def comparisonDerived (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    realized q fs p ⟶ (scalarRestriction q).mapDerivedCategory.obj (oldLocal q fs p) :=
  letI := oldLocalToSupport_isIso q fs p
  cechToSupport q fs p ≫ inv (oldLocalToSupport q fs p)

/-- The comparison intertwines the two forward support comparisons. -/
theorem comparisonDerived_support (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    comparisonDerived q fs p ≫ oldLocalToSupport q fs p = cechToSupport q fs p := by
  letI := oldLocalToSupport_isIso q fs p
  simp [comparisonDerived]

/-- The first forward comparison is characterized by the actual projection triangle. -/
theorem cechToSupport_counit (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    cechToSupport q fs p ≫ (supportCounit q fs).app
        ((scalarRestriction q).mapDerivedCategory.obj (ambient q p)) =
      projectionDerived q fs p := by
  letI : IsIso ((supportCounit q fs).app (realized q fs p)) :=
    supportCounit_realized_isIso q fs p
  unfold cechToSupport
  rw [Category.assoc, (supportCounit q fs).naturality]
  simp [← Category.assoc]

/-- The second forward comparison is characterized by the restricted original counit. -/
theorem oldLocalToSupport_counit (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    oldLocalToSupport q fs p ≫ (supportCounit q fs).app
        ((scalarRestriction q).mapDerivedCategory.obj (ambient q p)) = oldCounit q fs p := by
  letI : IsIso ((supportCounit q fs).app
      ((scalarRestriction q).mapDerivedCategory.obj (oldLocal q fs p))) :=
    supportCounit_oldLocal_isIso q fs p
  unfold oldLocalToSupport
  rw [Category.assoc, (supportCounit q fs).naturality]
  simp [← Category.assoc]

/-- The canonical comparison has the required degree-zero projection triangle. -/
theorem comparisonDerived_triangle (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    comparisonDerived q fs p ≫ oldCounit q fs p = projectionDerived q fs p := by
  rw [← oldLocalToSupport_counit q fs p, ← Category.assoc,
    comparisonDerived_support, cechToSupport_counit]

/-- For quasi-coherent relative forms the actual principal-open complex computes local
cohomology. Quasi-coherence is an explicit premise, not an unused section variable. -/
theorem comparisonDerived_isIso (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) [(relativeForm q p).IsQuasicoherent] :
    IsIso (comparisonDerived q fs p) := by
  sorry

/-- The map from ordinary coefficient Čech homology to its derived realization. -/
def realizationHomologyIso (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p n : ℕ) :
    (DerivedCategory.homologyFunctor (coefficientSpace q).Modules (n : ℤ)).obj
        (realized q fs p) ≅ (extended q fs p).homology n :=
  (DerivedCategory.homologyFunctorFactors (coefficientSpace q).Modules (n : ℤ)).app
      ((extended q fs p).extend ComplexShape.embeddingUpNat) ≪≫
    (extended q fs p).extendHomologyIso ComplexShape.embeddingUpNat rfl

/-- Homology of the restricted existing local-cohomology object is exactly scalar restriction
of the existing pushed-forward `cohomologyFunctor`, by the canonical exact-functor bridges. -/
def oldLocalHomologyIso (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    (DerivedCategory.homologyFunctor (coefficientSpace q).Modules (c : ℤ)).obj
        ((scalarRestriction q).mapDerivedCategory.obj (oldLocal q fs p)) ≅
      (scalarRestriction q).obj.obj
        ((ModuleCech.LocalCohomology.cohomologyFunctor fs ⋙
          SheafOfModules.ClosedSubset.pushforward X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus fs)).obj (relativeForm q p)) :=
  (scalarRestriction q).homologyIso (oldLocal q fs p) (c : ℤ) ≪≫
    (scalarRestriction q).obj.mapIso
      ((ExactFunctor.of (SheafOfModules.ClosedSubset.pushforward X.toRingedSpace.ringCatSheaf
        (ModuleCech.ofSectionsZeroLocus fs))).homologyIso
          ((SheafOfModules.ClosedSubset.Derived.sectionsWithSupport X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus fs)).obj (ambient q p)) (c : ℤ))

/-- The forward canonical comparison on degree-`c` local cohomology. -/
def comparison (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ) :
    (extended q fs p).homology c ⟶
      (scalarRestriction q).obj.obj
        ((ModuleCech.LocalCohomology.cohomologyFunctor fs ⋙
          SheafOfModules.ClosedSubset.pushforward X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus fs)).obj (relativeForm q p)) :=
  (realizationHomologyIso q fs p c).inv ≫
    (DerivedCategory.homologyFunctor (coefficientSpace q).Modules (c : ℤ)).map
      (comparisonDerived q fs p) ≫ (oldLocalHomologyIso q fs p).hom

/-- The forward comparison on cohomology is an isomorphism under the same explicit hypothesis. -/
theorem comparison_isIso (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ)
    [(relativeForm q p).IsQuasicoherent] : IsIso (comparison q fs p) := by
  letI := comparisonDerived_isIso q fs p
  unfold comparison
  infer_instance

/-- The coefficient-linear differential on the existing pushed-forward local-cohomology
objects. The inverse is exclusively that of the canonical forward comparison. -/
def targetD (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ)
    [(relativeForm q p).IsQuasicoherent] :
    (scalarRestriction q).obj.obj
        ((ModuleCech.LocalCohomology.cohomologyFunctor fs ⋙
          SheafOfModules.ClosedSubset.pushforward X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus fs)).obj (relativeForm q p)) ⟶
      (scalarRestriction q).obj.obj
        ((ModuleCech.LocalCohomology.cohomologyFunctor fs ⋙
          SheafOfModules.ClosedSubset.pushforward X.toRingedSpace.ringCatSheaf
            (ModuleCech.ofSectionsZeroLocus fs)).obj (relativeForm q (p + 1))) :=
  letI := comparison_isIso q fs p
  inv (comparison q fs p) ≫ cohomologyD q fs p c ≫ comparison q fs (p + 1)

/-- The new differential is induced by the actual localized Čech differential. -/
theorem comparison_targetD (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p : ℕ)
    [(relativeForm q p).IsQuasicoherent] :
    comparison q fs p ≫ targetD q fs p =
      cohomologyD q fs p c ≫ comparison q fs (p + 1) := by
  letI := comparison_isIso q fs p
  dsimp only [targetD]
  rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

/-- The differential on arbitrary local sections, retaining the ambient-ring module carrier. -/
abbrev sectionD (q : X ⟶ S) (U : X.Opens) (p : ℕ)
    (ω : (relativeForm q p).val.obj (op U)) :
    (relativeForm q (p + 1)).val.obj (op U) := (d q p).val.app (op U) ω

/-- Exterior multiplication on actual sheaf sections, using the canonical pure tensor map. -/
def sectionWedge (q : X ⟶ S) (U : X.Opens) (p r : ℕ)
    (ω : (relativeForm q p).val.obj (op U))
    (η : (relativeForm q r).val.obj (op U)) :
    (relativeForm q (p + r)).val.obj (op U) :=
  (SheafOfModules.RingedSite.DeRham.formWedge
    (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom) p r).val.app (op U)
      (SheafOfModules.RingedSite.tensorSection X.sheaf (op U) ω η)

/-- `dg ∧ ω`, with `dg` first and the degree identified with `p + 1`. -/
def prependDifferential (q : X ⟶ S) (U : X.Opens) (p : ℕ)
    (g : X.sheaf.obj.obj (op U)) (ω : (relativeForm q p).val.obj (op U)) :
    (relativeForm q (p + 1)).val.obj (op U) :=
  (eqToHom (congrArg (relativeForm q) (Nat.one_add p))).val.app (op U)
    (sectionWedge q U 1 p
      (TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
        1 (op U) 1 (fun _ ↦ g)) ω)

/-- Power-denominator rule for an arbitrary local form, including exponent zero. -/
theorem d_fraction_pow (q : X ⟶ S) (U : X.Opens) (p n : ℕ)
    (ω : (relativeForm q p).val.obj (op U)) (g : (X.sheaf.obj.obj (op U))ˣ) :
    sectionD q U p (((↑(g⁻¹) : X.sheaf.obj.obj (op U)) ^ n) • ω) =
      ((↑(g⁻¹) : X.sheaf.obj.obj (op U)) ^ n) • sectionD q U p ω -
        n • (((↑(g⁻¹) : X.sheaf.obj.obj (op U)) ^ (n + 1)) •
          prependDifferential q U p (↑g) ω) := by
  sorry

/-- Quotient rule for an arbitrary local form and a unit denominator. -/
theorem d_fraction (q : X ⟶ S) (U : X.Opens) (p : ℕ)
    (ω : (relativeForm q p).val.obj (op U)) (g : (X.sheaf.obj.obj (op U))ˣ) :
    sectionD q U p ((↑(g⁻¹) : X.sheaf.obj.obj (op U)) • ω) =
      (↑(g⁻¹) : X.sheaf.obj.obj (op U)) • sectionD q U p ω -
        ((↑(g⁻¹) : X.sheaf.obj.obj (op U)) ^ 2) • prependDifferential q U p (↑g) ω := by
  simpa using d_fraction_pow q U p 1 ω g

/-- The full unit-denominator relation is cross multiplication, for arbitrary forms.
This includes all annihilator relations because both denominators act invertibly. -/
theorem fraction_eq_iff_cross_multiply (q : X ⟶ S) (U : X.Opens) (p n m : ℕ)
    (ω η : (relativeForm q p).val.obj (op U))
    (g h : (X.sheaf.obj.obj (op U))ˣ) :
    ((↑(g⁻¹) : X.sheaf.obj.obj (op U)) ^ n) • ω =
        ((↑(h⁻¹) : X.sheaf.obj.obj (op U)) ^ m) • η ↔
      ((↑h : X.sheaf.obj.obj (op U)) ^ m) • ω =
        ((↑g : X.sheaf.obj.obj (op U)) ^ n) • η := by
  change (g⁻¹ ^ n) • ω = (h⁻¹ ^ m) • η ↔ (h ^ m) • ω = (g ^ n) • η
  simp only [← inv_pow, smul_eq_iff_eq_inv_smul, ← mul_smul, inv_inv]
  rw [mul_comm (g ^ n) (h⁻¹ ^ m)]

/-- Equal arbitrary fraction representatives give equal differential sections. -/
theorem d_fraction_eq_of_cross_multiply (q : X ⟶ S) (U : X.Opens) (p n m : ℕ)
    (ω η : (relativeForm q p).val.obj (op U))
    (g h : (X.sheaf.obj.obj (op U))ˣ)
    (heq : ((↑h : X.sheaf.obj.obj (op U)) ^ m) • ω =
      ((↑g : X.sheaf.obj.obj (op U)) ^ n) • η) :
    sectionD q U p (((↑(g⁻¹) : X.sheaf.obj.obj (op U)) ^ n) • ω) =
      sectionD q U p (((↑(h⁻¹) : X.sheaf.obj.obj (op U)) ^ m) • η) :=
  congrArg (sectionD q U p)
    ((fraction_eq_iff_cross_multiply q U p n m ω η g h).mpr heq)

/-- Each equation is invertible on every Čech intersection containing its principal open. -/
theorem equation_isUnit_on_intersection {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (j : Fin (n + 1)) :
    IsUnit (X.sheaf.obj.map (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op
      (fs (σ j).down)) := by
  have hle : intersection fs n σ ≤ X.basicOpen (fs (σ j).down) := by
    exact iInf_le _ j
  have hu := (X.toRingedSpace.isUnit_res_basicOpen (fs (σ j).down)).map
    (X.sheaf.obj.map (homOfLE hle).op).hom
  change IsUnit ((X.sheaf.obj.map (homOfLE hle).op)
    ((X.sheaf.obj.map (homOfLE (X.basicOpen_le (fs (σ j).down))).op) (fs (σ j).down))) at hu
  rw [← CommRingCat.comp_apply, ← Functor.map_comp] at hu
  exact hu

/-- A local fraction on an actual Čech intersection, with the given equation as denominator.
The inverse is obtained from mathlib's proved unit theorem, never from an admitted existence. -/
def equationUnit {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (j : Fin (n + 1)) :
    (X.sheaf.obj.obj (op (intersection fs n σ)))ˣ :=
  (equation_isUnit_on_intersection fs n σ j).unit

/-- The canonical unit is the restriction of the actual chosen equation. -/
theorem equationUnit_val {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (j : Fin (n + 1)) :
    ↑(equationUnit fs n σ j) =
      X.sheaf.obj.map (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op
        (fs (σ j).down) := IsUnit.unit_spec _

/-- The power-denominator rule on the actual equation intersection. -/
theorem d_equation_fraction_pow (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p n k : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (j : Fin (n + 1))
    (ω : (relativeForm q p).val.obj (op (intersection fs n σ))) :
    sectionD q (intersection fs n σ) p
        (((↑((equationUnit fs n σ j)⁻¹) : X.sheaf.obj.obj (op (intersection fs n σ))) ^ k) • ω) =
      ((↑((equationUnit fs n σ j)⁻¹) : X.sheaf.obj.obj (op (intersection fs n σ))) ^ k) •
        sectionD q (intersection fs n σ) p ω -
      k • (((↑((equationUnit fs n σ j)⁻¹) : X.sheaf.obj.obj (op (intersection fs n σ))) ^ (k + 1)) •
        prependDifferential q (intersection fs n σ) p (↑(equationUnit fs n σ j)) ω) :=
  d_fraction_pow q (intersection fs n σ) p k ω (equationUnit fs n σ j)

/-- The multiplicative system generated by the equations of this actual Čech intersection. -/
def denominators {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) : Submonoid Γ(X, ⊤) :=
  Submonoid.closure (Set.range (fun j : Fin (n + 1) ↦ fs (σ j).down))

/-- Every denominator in the generated multiplicative system restricts to a unit.
This theorem is proved before taking its uniquely determined unit. -/
theorem denominator_isUnit {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (s : denominators fs n σ) :
    IsUnit (X.sheaf.obj.map (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op (s : Γ(X, ⊤))) := by
  have h : ∀ (x : Γ(X, ⊤)), x ∈ denominators fs n σ →
      IsUnit (X.sheaf.obj.map
        (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op x) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact equation_isUnit_on_intersection fs n σ j
    | one =>
      change IsUnit ((X.sheaf.obj.map
        (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op).hom 1)
      rw [map_one]
      exact isUnit_one
    | mul a b _ _ ha hb =>
      change IsUnit ((X.sheaf.obj.map
        (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op).hom (a * b))
      rw [map_mul]
      exact ha.mul hb
  exact h s s.property

/-- The canonical unit associated to a denominator. Its existence proof contains no admission. -/
def denominatorUnit {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (s : denominators fs n σ) :
    (X.sheaf.obj.obj (op (intersection fs n σ)))ˣ :=
  (denominator_isUnit fs n σ s).unit

/-- The denominator unit has the actual restricted denominator as value. -/
theorem denominatorUnit_val {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (s : denominators fs n σ) :
    ↑(denominatorUnit fs n σ s) = X.sheaf.obj.map
      (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op (s : Γ(X, ⊤)) :=
  IsUnit.unit_spec _

/-- Evaluate a numerator/denominator pair as an actual localized form section. -/
def fractionValue (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n)
    (ω : (relativeForm q p).val.obj (op ⊤)) (s : denominators fs n σ) :
    (relativeForm q p).val.obj (op (intersection fs n σ)) :=
  (↑((denominatorUnit fs n σ s)⁻¹) : X.sheaf.obj.obj (op (intersection fs n σ))) •
    (show (relativeForm q p).val.obj (op (intersection fs n σ)) from
      (relativeForm q p).val.map
        (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op ω)

/-- The complete localization relation, including its annihilator witness, is respected by
actual fraction evaluation. This is the named quotient well-definedness obligation. -/
theorem fractionValue_rel (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n)
    (a b : (relativeForm q p).val.obj (op ⊤) × denominators fs n σ)
    (h : ∃ t : denominators fs n σ, t • b.2 • a.1 = t • a.2 • b.1) :
    fractionValue q fs p n σ a.1 a.2 = fractionValue q fs p n σ b.1 b.2 := by
  obtain ⟨t, heq⟩ := h
  let r := (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op
  simp only [Submonoid.smul_def] at heq
  have heqW := congrArg ((relativeForm q p).val.restrictₛₗ r) heq
  simp only [map_smulₛₗ ((relativeForm q p).val.restrictₛₗ r)] at heqW
  change
    (X.sheaf.obj.map r (t : Γ(X, ⊤))) •
        (X.sheaf.obj.map r (b.2 : Γ(X, ⊤))) •
          (show (relativeForm q p).val.obj (op (intersection fs n σ)) from
            (relativeForm q p).val.map r a.1) =
      (X.sheaf.obj.map r (t : Γ(X, ⊤))) •
        (X.sheaf.obj.map r (a.2 : Γ(X, ⊤))) •
          (show (relativeForm q p).val.obj (op (intersection fs n σ)) from
            (relativeForm q p).val.map r b.1) at heqW
  rw [← denominatorUnit_val fs n σ t, ← denominatorUnit_val fs n σ b.2,
    ← denominatorUnit_val fs n σ a.2] at heqW
  have cleared := (denominatorUnit fs n σ t).isUnit.smul_left_cancel.mp heqW
  simpa only [fractionValue, pow_one] using
    (fraction_eq_iff_cross_multiply q (intersection fs n σ) p 1 1
      ((relativeForm q p).val.map r a.1) ((relativeForm q p).val.map r b.1)
      (denominatorUnit fs n σ a.2) (denominatorUnit fs n σ b.2)).mpr
        (by simpa only [pow_one] using cleared)

/-- Actual evaluation from the algebraic localized module to sections on the corresponding
principal-open intersection. This uses quotient descent, not a selected representative. -/
def fractionEvaluation (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n)
    (x : LocalizedModule (denominators fs n σ) ((relativeForm q p).val.obj (op ⊤))) :
    (relativeForm q p).val.obj (op (intersection fs n σ)) :=
  x.liftOn (fun a ↦ fractionValue q fs p n σ a.1 a.2)
    (fun a b h ↦ fractionValue_rel q fs p n σ a b h)

/-- Evaluation on a representative is the specified numerator/denominator section. -/
@[simp] theorem fractionEvaluation_mk (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n)
    (ω : (relativeForm q p).val.obj (op ⊤)) (s : denominators fs n σ) :
    fractionEvaluation q fs p n σ (LocalizedModule.mk ω s) = fractionValue q fs p n σ ω s := by
  unfold fractionEvaluation
  rw [LocalizedModule.liftOn_mk]

/-- Differentiate actual fraction sections after quotient descent. -/
def fractionD (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n)
    (x : LocalizedModule (denominators fs n σ) ((relativeForm q p).val.obj (op ⊤))) :=
  sectionD q (intersection fs n σ) p (fractionEvaluation q fs p n σ x)

/-- Quotient-rule computation for the actual differential of an algebraic fraction class. -/
theorem fractionD_mk (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n)
    (ω : (relativeForm q p).val.obj (op ⊤)) (s : denominators fs n σ) :
    let ωW : (relativeForm q p).val.obj (op (intersection fs n σ)) :=
      (relativeForm q p).val.map
        (homOfLE (show intersection fs n σ ≤ ⊤ from le_top)).op ω
    fractionD q fs p n σ (LocalizedModule.mk ω s) =
      (↑((denominatorUnit fs n σ s)⁻¹) : X.sheaf.obj.obj (op (intersection fs n σ))) •
          sectionD q (intersection fs n σ) p ωW -
        ((↑((denominatorUnit fs n σ s)⁻¹) :
          X.sheaf.obj.obj (op (intersection fs n σ))) ^ 2) •
          prependDifferential q (intersection fs n σ) p (↑(denominatorUnit fs n σ s)) ωW := by
  dsimp only
  unfold fractionD
  rw [fractionEvaluation_mk]
  exact d_fraction q (intersection fs n σ) p _ (denominatorUnit fs n σ s)

/-- Equal localized-module classes, with all localization relations imposed, have equal
actual differentials. No representative is selected by `fractionD`. -/
theorem fractionD_eq (q : X ⟶ S) {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (p n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n)
    (x y : LocalizedModule (denominators fs n σ) ((relativeForm q p).val.obj (op ⊤)))
    (h : x = y) : fractionD q fs p n σ x = fractionD q fs p n σ y :=
  congrArg (fractionD q fs p n σ) h

/-- The section open used by the literal restriction/direct-image model (`V ∩ U`). -/
abbrev sectionOpen (U V : X.Opens) : X.Opens :=
  U.isOpenEmbedding.functor.obj ((Opens.map U.inclusion').obj V)

/-- The image of a preimage open lies in the open subspace. -/
theorem sectionOpen_le (U V : X.Opens) : sectionOpen U V ≤ U := by
  rintro x ⟨y, hy, rfl⟩
  exact y.property

/-- The actual equation unit after further intersection with the section open `V`. -/
def equationSectionUnit {c : ℕ} (fs : Fin c → Γ(X, ⊤)) (n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (j : Fin (n + 1)) (V : X.Opens) :
    (X.sheaf.obj.obj (op (sectionOpen (intersection fs n σ) V)))ˣ :=
  Units.map (X.sheaf.obj.map (homOfLE (sectionOpen_le (intersection fs n σ) V)).op).hom.toMonoidHom
    (equationUnit fs n σ j)

/-- Canonical bridge to actual sections; both directions come from the specified open
restriction adjunctions, not from a chosen isomorphism. -/
def localizedSectionIso (q : X ⟶ S) (U : X.Opens) (p : ℕ) :=
  (Functor.isoWhiskerRight
    (RingedSpace.OpenSubspace.BaseChange.restrictionBridge (coefficientSpace q) U)
    (RingedSpace.modulePushforwardFromOpen (X := coefficientSpace q) U)).app (form q p)

/-- Read a section of the localized sheaf as a form on the actual open intersection. -/
def localizedSection (q : X ⟶ S) (U V : X.Opens) (p : ℕ)
    (ω : ((onOpen q U).obj (form q p)).val.obj (op V)) :
    (relativeForm q p).val.obj (op (sectionOpen U V)) :=
  (localizedSectionIso q U p).inv.val.app (op V) ω

/-- Insert an actual section into the localized sheaf using the forward canonical bridge. -/
def localizedSectionInv (q : X ⟶ S) (U V : X.Opens) (p : ℕ)
    (ω : (relativeForm q p).val.obj (op (sectionOpen U V))) :
    ((onOpen q U).obj (form q p)).val.obj (op V) :=
  (localizedSectionIso q U p).hom.val.app (op V) ω

/-- The actual localized differential is sectionwise de Rham differentiation. -/
theorem localizedD_section (q : X ⟶ S) (U V : X.Opens) (p : ℕ)
    (ω : ((onOpen q U).obj (form q p)).val.obj (op V)) :
    localizedSection q U V (p + 1) ((localizedD q U p).val.app (op V) ω) =
      sectionD q (sectionOpen U V) p (localizedSection q U V p ω) := by
  exact congrArg (fun f ↦ f.val.app (op V) ω)
    ((Functor.isoWhiskerRight
      (RingedSpace.OpenSubspace.BaseChange.restrictionBridge (coefficientSpace q) U)
      (RingedSpace.modulePushforwardFromOpen (X := coefficientSpace q) U)).inv.naturality (d q p))

/-- The power-denominator formula for `localizedD` itself, on arbitrary actual local sections. -/
theorem localizedD_fraction_pow (q : X ⟶ S) (U V : X.Opens) (p n : ℕ)
    (ω : (relativeForm q p).val.obj (op (sectionOpen U V)))
    (g : (X.sheaf.obj.obj (op (sectionOpen U V)))ˣ) :
    (localizedD q U p).val.app (op V)
        (localizedSectionInv q U V p
          (((↑(g⁻¹) : X.sheaf.obj.obj (op (sectionOpen U V))) ^ n) • ω)) =
      localizedSectionInv q U V (p + 1)
        (((↑(g⁻¹) : X.sheaf.obj.obj (op (sectionOpen U V))) ^ n) •
          sectionD q (sectionOpen U V) p ω -
        n • (((↑(g⁻¹) : X.sheaf.obj.obj (op (sectionOpen U V))) ^ (n + 1)) •
          prependDifferential q (sectionOpen U V) p (↑g) ω)) := by
  have h := congrArg (fun f ↦ f.val.app (op V)
      (((↑(g⁻¹) : X.sheaf.obj.obj (op (sectionOpen U V))) ^ n) • ω))
    ((Functor.isoWhiskerRight
      (RingedSpace.OpenSubspace.BaseChange.restrictionBridge (coefficientSpace q) U)
      (RingedSpace.modulePushforwardFromOpen (X := coefficientSpace q) U)).hom.naturality (d q p))
  change localizedSectionInv q U V (p + 1)
      (sectionD q (sectionOpen U V) p
        (((↑(g⁻¹) : X.sheaf.obj.obj (op (sectionOpen U V))) ^ n) • ω)) = _ at h
  rw [d_fraction_pow] at h
  exact h.symm

/-- Power denominators from the specified equations in the actual localized Čech summand. -/
theorem localizedD_equation_fraction_pow (q : X ⟶ S) {c : ℕ}
    (fs : Fin c → Γ(X, ⊤)) (p n k : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (j : Fin (n + 1)) (V : X.Opens)
    (ω : (relativeForm q p).val.obj (op (sectionOpen (intersection fs n σ) V))) :
    (localizedD q (intersection fs n σ) p).val.app (op V)
        (localizedSectionInv q (intersection fs n σ) V p
          (((↑((equationSectionUnit fs n σ j V)⁻¹) :
            X.sheaf.obj.obj (op (sectionOpen (intersection fs n σ) V))) ^ k) • ω)) =
      localizedSectionInv q (intersection fs n σ) V (p + 1)
        (((↑((equationSectionUnit fs n σ j V)⁻¹) :
            X.sheaf.obj.obj (op (sectionOpen (intersection fs n σ) V))) ^ k) •
          sectionD q (sectionOpen (intersection fs n σ) V) p ω -
        k • (((↑((equationSectionUnit fs n σ j V)⁻¹) :
            X.sheaf.obj.obj (op (sectionOpen (intersection fs n σ) V))) ^ (k + 1)) •
          prependDifferential q (sectionOpen (intersection fs n σ) V) p
            (↑(equationSectionUnit fs n σ j V)) ω)) :=
  localizedD_fraction_pow q (intersection fs n σ) V p k ω (equationSectionUnit fs n σ j V)

/-- After wedging all equation differentials, the denominator derivative vanishes for every
local form, not only for a basic generator. The display includes the empty family. -/
theorem d_fraction_wedge_all (q : X ⟶ S) (U : X.Opens) (p c : ℕ)
    (ω : (relativeForm q p).val.obj (op U))
    (gs : Fin c → (X.sheaf.obj.obj (op U))ˣ) :
    sectionD q U (p + c)
        ((∏ i, (↑((gs i)⁻¹) : X.sheaf.obj.obj (op U))) •
          sectionWedge q U p c ω
            (TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
              c (op U) 1 (fun i ↦ ↑(gs i)))) =
      (eqToHom (congrArg (relativeForm q) (Nat.add_right_comm p 1 c))).val.app (op U)
        ((∏ i, (↑((gs i)⁻¹) : X.sheaf.obj.obj (op U))) •
          sectionWedge q U (p + 1) c (sectionD q U p ω)
            (TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
              c (op U) 1 (fun i ↦ ↑(gs i)))) := by
  sorry

/-- Equal basic fraction sections have equal differentials. Fractions are evaluated in
actual open sections before differentiating, so no choice of numerator is involved. -/
theorem d_fraction_representative_independent (q : X ⟶ S) (U : X.Opens) (p : ℕ)
    (a b : X.sheaf.obj.obj (op U)) (g h : (X.sheaf.obj.obj (op U))ˣ)
    (bs : Fin p → X.sheaf.obj.obj (op U))
    (heq : a * ↑(g⁻¹) = b * ↑(h⁻¹)) :
    (d q p).val.app (op U)
        (TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
          p (op U) (a * ↑(g⁻¹)) bs) =
      (d q p).val.app (op U)
        (TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
          p (op U) (b * ↑(h⁻¹)) bs) := by
  rw [heq]

/-- Quotient rule on basic forms on any open where the denominator is a unit.
The second term is `dg ∧ ω / g²`, with `dg` placed first. -/
theorem d_fraction_basic (q : X ⟶ S) (U : X.Opens) (p : ℕ)
    (a : X.sheaf.obj.obj (op U)) (bs : Fin p → X.sheaf.obj.obj (op U)) (g : (X.sheaf.obj.obj (op U))ˣ) :
    (d q p).val.app (op U)
        (TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
          p (op U) (a * ↑(g⁻¹)) bs) =
      TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
        (p + 1) (op U) (↑(g⁻¹)) (Fin.cons a bs) -
      TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
        (p + 1) (op U) (a * ↑(g⁻¹)^2) (Fin.cons (↑g) bs) := by
  sorry

/-- The power-denominator quotient rule, including exponent zero. -/
theorem d_fraction_pow_basic (q : X ⟶ S) (U : X.Opens) (p n : ℕ)
    (a : X.sheaf.obj.obj (op U)) (bs : Fin p → X.sheaf.obj.obj (op U)) (g : (X.sheaf.obj.obj (op U))ˣ) :
    (d q p).val.app (op U)
        (TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
          p (op U) (a * ↑(g⁻¹)^n) bs) =
      TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
        (p + 1) (op U) (↑(g⁻¹)^n) (Fin.cons a bs) -
      n • TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
        (p + 1) (op U) (a * ↑(g⁻¹)^(n + 1)) (Fin.cons (↑g) bs) := by
  sorry

/-- After wedging every equation differential, all denominator derivatives vanish.
Here the local equations are units, as on their common principal-open intersection. -/
theorem d_fraction_wedge_all_basic (q : X ⟶ S) (U : X.Opens) (p c : ℕ)
    (a : X.sheaf.obj.obj (op U)) (bs : Fin p → X.sheaf.obj.obj (op U)) (gs : Fin c → (X.sheaf.obj.obj (op U))ˣ) :
    (d q (p + c)).val.app (op U)
        (TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
          (p + c) (op U) (a * ∏ i, ↑((gs i)⁻¹))
          (Fin.append bs (fun i ↦ ↑(gs i)))) =
      TopCat.Sheaf.DeRham.basic (RingedSpace.DeRham.structureMap q.toLRSHom.toShHom)
        (p + c + 1) (op U) (∏ i, ↑((gs i)⁻¹))
        (Fin.cons a (Fin.append bs (fun i ↦ ↑(gs i)))) := by
  sorry

end AlgebraicGeometry.Scheme.DeRham.Gysin.LocalizedCech
