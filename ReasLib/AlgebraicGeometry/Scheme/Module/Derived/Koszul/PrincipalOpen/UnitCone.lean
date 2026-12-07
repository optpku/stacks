module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
public import ReasLib.AlgebraicGeometry.Scheme.PrincipalOpen.Cech.Product
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure

/-!
# The third vertex of the principal-open adjunction unit

For an arbitrary ring and a finite union of principal opens, every distinguished
completion of the actual restriction/direct-image unit has quasicoherent cohomology
and restricts to zero. The cone is a quantified vertex, never chosen as library data.
The quasicoherence argument uses the existing qcqs direct-image and open-pullback
certificates, compared with the actual open-subspace functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

open RingedSpace.OpenSubspace.Pushforward
open PrincipalOpenCech

/-- Exact open-subspace restriction preserves quasicoherent cohomology. The exact
open-immersion pullback and the current restriction have the same underlying functor. -/
theorem openRestriction_quasicoherent (X : Scheme.{u}) (U : X.Opens)
    (E : RingedSpace.ModuleDerived X.toRingedSpace)
    (hE : ModuleDerived.quasicoherentProperty X E) :
    ModuleDerived.quasicoherentProperty U.toScheme
      ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E) := by
  exact OpenImmersion.pullbackMapsTo U.ι E hE

/-- The actual open-subspace K-injective direct image preserves quasicoherent
cohomology for a quasi-compact open immersion. Native derived uniqueness supplies
the comparison with the ambient direct image used by the qcqs theorem. -/
theorem openPushforward_quasicoherent (X : Scheme.{u}) (U : X.Opens)
    [QuasiCompact U.ι]
    (F : RingedSpace.moduleDerivedOnOpen X.toRingedSpace U)
    (hF : ModuleDerived.quasicoherentProperty U.toScheme F) :
    ModuleDerived.quasicoherentProperty X
      ((RingedSpace.modulePushforwardFromOpenDerived U).obj F) := by
  have h := pushforwardCohomologyIn.mapsTo U.ι F hF
  exact (ModuleDerived.quasicoherentProperty X).prop_of_iso
    ((derivedPushforwardIso X.toRingedSpace U).app F).symm h

/-- The derived restriction/direct-image object has quasicoherent cohomology for
a quasi-compact open immersion, without boundedness assumptions. -/
theorem openPushforwardRestriction_quasicoherent (X : Scheme.{u}) (U : X.Opens)
    [QuasiCompact U.ι]
    (E : ModuleDerived.Quasicoherent X) :
    ModuleDerived.quasicoherentProperty X
      ((RingedSpace.modulePushforwardFromOpenDerived U).obj
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).obj E.obj)) := by
  exact openPushforward_quasicoherent X U _
    (openRestriction_quasicoherent X U E.obj E.property)

/-- A finite union of principal opens is compact, also for an empty family. -/
theorem principalOpenUnion_isCompact {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) :
    IsCompact (openSubset f : Set (Spec (CommRingCat.of A))) := by
  change IsCompact ((⨆ i, PrimeSpectrum.basicOpen (f i) :
    TopologicalSpace.Opens (PrimeSpectrum A)) : Set (PrimeSpectrum A))
  rw [TopologicalSpace.Opens.coe_iSup]
  exact isCompact_iUnion (fun i : Fin r ↦ PrimeSpectrum.isCompact_basicOpen (f i))

/-- Quasicoherence of every distinguished third vertex of the actual principal-open
unit. The two other vertices lie in the weak-Serre cohomology subcategory. -/
theorem principalOpenUnitTriangle_quasicoherent
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived.Quasicoherent (Spec (CommRingCat.of A)))
    (N : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (b : (RingedSpace.modulePushforwardFromOpenDerived (openSubset f)).obj
      ((RingedSpace.moduleRestrictionToOpenDerived
        (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)).obj E.obj) ⟶ N)
    (c : N ⟶ E.obj⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
      (openSubset f)).unit.app E.obj) b c ∈
        distTriang (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)) :
    ModuleDerived.quasicoherentProperty (Spec (CommRingCat.of A)) N := by
  let X := Spec (CommRingCat.of A)
  let U := openSubset f
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (principalOpenUnion_isCompact f)
  exact (ModuleDerived.quasicoherentProperty X).ext_of_isTriangulatedClosed₃ _ hT
    E.property (openPushforwardRestriction_quasicoherent X U E)

/-- Both properties of every distinguished completion of the actual unit.
There is no nonemptiness condition on the family or its union. -/
theorem principalOpenUnitTriangle_quasicoherent_and_restrict_isZero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived.Quasicoherent (Spec (CommRingCat.of A)))
    (N : RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (b : (RingedSpace.modulePushforwardFromOpenDerived (openSubset f)).obj
      ((RingedSpace.moduleRestrictionToOpenDerived
        (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)).obj E.obj) ⟶ N)
    (c : N ⟶ E.obj⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((derivedAdjunction (Spec (CommRingCat.of A)).toRingedSpace
      (openSubset f)).unit.app E.obj) b c ∈
        distTriang (RingedSpace.ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)) :
    ModuleDerived.quasicoherentProperty (Spec (CommRingCat.of A)) N ∧
      Limits.IsZero ((RingedSpace.moduleRestrictionToOpenDerived
        (Spec (CommRingCat.of A)).toRingedSpace (openSubset f)).obj N) := by
  exact ⟨principalOpenUnitTriangle_quasicoherent f E N b c hT,
    unitTriangle_restrict_isZero _ (openSubset f) E.obj N b c hT⟩

end AlgebraicGeometry.Scheme.DerivedQCoh
