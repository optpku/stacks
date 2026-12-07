module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.K0
public import ReasLib.AlgebraicGeometry.Scheme.K0
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.AffinePullback.Ambient
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Property.Functor
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Nested

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace CategoryTheory.K0Comparison

/-- The comparison map is normalized on the projective objects placed in degree zero.  The
condition is a proposition on the existing comparison owner; it does not introduce a second
comparison structure. -/
def IsNormalizedOnDegreeZero {R : Type u} [Ring R]
    (h : CategoryTheory.K0Comparison R) : Prop :=
  ∀ (M : ModuleCat.FiniteProjective R)
    (K : CategoryTheory.PerfectDerived R)
    (_ : K.obj ≅
      (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj),
    h.map (TriangulatedK0.of K) = ModuleCat.K0.projectiveOf R M

end CategoryTheory.K0Comparison

namespace AlgebraicGeometry.Scheme

/-- Perfect derived `O_(Spec R)`-modules have quasi-coherent cohomology. -/
theorem K0.perfect_le_derivedQuasiCoherent (R : CommRingCat.{u}) :
    RingedSpace.ModuleDerived.perfect (X := (Spec R).toRingedSpace) ≤
      DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec R).toRingedSpace) := sorry

/-- The affine derived equivalence identifies perfect objects on both sides. -/
theorem K0.affinePerfect_inverseImage (R : CommRingCat.{u}) :
    ((RingedSpace.ModuleDerived.perfect (X := (Spec R).toRingedSpace)).inverseImage
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec R).toRingedSpace)).ι).inverseImage
        (DerivedQCoh.affineFunctor R) =
      (DerivedCategory.IsPerfect :
        ObjectProperty (DerivedCategory (ModuleCat R))) := sorry

/-- Perfect objects remain closed under isomorphisms after restriction to derived
quasi-coherent modules on `Spec R`. -/
instance K0.affinePerfect_isClosedUnderIsomorphisms (R : CommRingCat.{u}) :
    ((RingedSpace.ModuleDerived.perfect (X := (Spec R).toRingedSpace)).inverseImage
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty
          (Spec R).toRingedSpace)).ι).IsClosedUnderIsomorphisms := by infer_instance

/-- The affine derived equivalence restricted to perfect objects. -/
noncomputable def K0.affinePerfectEquivalence (R : CommRingCat.{u}) :
    CategoryTheory.PerfectDerived R ≌
      RingedSpace.ModuleDerived.Perfect (X := (Spec R).toRingedSpace) :=
  (((DerivedQCoh.affineModuleEquivalence R).mapDerivedCategory.trans
      (DerivedQCoh.affineRingedSpaceExplicitEquivalence R)).congrFullSubcategory
      (Q := (RingedSpace.ModuleDerived.perfect
        (X := (Spec R).toRingedSpace)).inverseImage
          (DerivedCategory.cohomologyIn
            (RingedSpace.quasiCoherentModuleProperty (Spec R).toRingedSpace)).ι)
      (K0.affinePerfect_inverseImage R)).trans
    (ObjectProperty.nestedEquivalence
      (RingedSpace.ModuleDerived.perfect (X := (Spec R).toRingedSpace))
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec R).toRingedSpace))
      (K0.perfect_le_derivedQuasiCoherent R))

/-- The forward affine perfect equivalence is induced by the affine derived functor. -/
theorem K0.affinePerfectEquivalence_functor_obj (R : CommRingCat.{u})
    (K : CategoryTheory.PerfectDerived R) :
    ((K0.affinePerfectEquivalence R).functor.obj K).obj =
      ((DerivedQCoh.affineFunctor R).obj K.obj).obj := rfl

/-- The forward affine perfect equivalence uses the specified affine functor on morphisms. -/
theorem K0.affinePerfectEquivalence_functor_map (R : CommRingCat.{u})
    {K L : CategoryTheory.PerfectDerived R} (f : K ⟶ L) :
    ((K0.affinePerfectEquivalence R).functor.map f).hom =
      ((DerivedQCoh.affineFunctor R).map f.hom).hom := rfl

/-- Include perfect complexes into complexes with quasicoherent cohomology. -/
noncomputable def K0.perfectToDerivedQuasiCoherent (R : CommRingCat.{u}) :
    RingedSpace.ModuleDerived.Perfect (X := (Spec R).toRingedSpace) ⥤
      DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec R).toRingedSpace) :=
  (DerivedCategory.cohomologyIn
    (RingedSpace.quasiCoherentModuleProperty (Spec R).toRingedSpace)).lift
      (RingedSpace.ModuleDerived.perfect (X := (Spec R).toRingedSpace)).ι
      (fun K ↦ K0.perfect_le_derivedQuasiCoherent R K.obj K.property)

/-- The inverse affine perfect equivalence computes objects using the explicit
ringed-space comparison inverse, followed by the inverse derived module equivalence. -/
theorem K0.affinePerfectEquivalence_inverse_obj (R : CommRingCat.{u})
    (K : RingedSpace.ModuleDerived.Perfect (X := (Spec R).toRingedSpace)) :
    ((K0.affinePerfectEquivalence R).inverse.obj K).obj =
      (DerivedQCoh.affineModuleEquivalence R).mapDerivedCategory.inverse.obj
        ((DerivedQCoh.affineRingedSpaceComparisonInverse R).obj
          ((K0.perfectToDerivedQuasiCoherent R).obj K)) := rfl

/-- The inverse affine perfect equivalence computes morphisms through the same
explicit functors as its object map. -/
theorem K0.affinePerfectEquivalence_inverse_map (R : CommRingCat.{u})
    {K L : RingedSpace.ModuleDerived.Perfect (X := (Spec R).toRingedSpace)}
    (f : K ⟶ L) :
    ((K0.affinePerfectEquivalence R).inverse.map f).hom =
      (DerivedQCoh.affineModuleEquivalence R).mapDerivedCategory.inverse.map
        ((DerivedQCoh.affineRingedSpaceComparisonInverse R).map
          ((K0.perfectToDerivedQuasiCoherent R).map f)) := rfl

/-- The explicit inverse route carries a perfect sheaf complex to a perfect module complex. -/
theorem K0.affineRingedSpaceComparisonInverse_isPerfect (R : CommRingCat.{u})
    (K : RingedSpace.ModuleDerived.Perfect (X := (Spec R).toRingedSpace)) :
    DerivedCategory.IsPerfect
      ((DerivedQCoh.affineModuleEquivalence R).mapDerivedCategory.inverse.obj
        ((DerivedQCoh.affineRingedSpaceComparisonInverse R).obj
          ((K0.perfectToDerivedQuasiCoherent R).obj K))) :=
  ((K0.affinePerfectEquivalence R).inverse.obj K).property

/-- The inverse affine perfect equivalence respects the relations defining triangulated K₀. -/
theorem K0.affineDerivedRelations (R : CommRingCat.{u}) :
    TriangulatedK0.relations
        (RingedSpace.ModuleDerived.Perfect (X := (Spec R).toRingedSpace)) ≤
      (FreeAbelianGroup.lift fun K ↦
        TriangulatedK0.of ((K0.affinePerfectEquivalence R).inverse.obj K)).ker := sorry

/-- The affine perfect equivalence respects the relations defining triangulated K₀. -/
theorem K0.affinePerfectRelations (R : CommRingCat.{u}) :
    TriangulatedK0.relations (CategoryTheory.PerfectDerived R) ≤
      (FreeAbelianGroup.lift fun K ↦
        TriangulatedK0.of ((K0.affinePerfectEquivalence R).functor.obj K)).ker := sorry

/-- The homomorphism from the scheme K₀ of `Spec R` to perfect-derived K₀ induced by
the inverse affine perfect equivalence. -/
noncomputable def K0.affineDerivedToPerfect (R : CommRingCat.{u}) :
    K0 (Spec R) →+ CategoryTheory.PerfectK0 R :=
  TriangulatedK0.lift
    (fun K ↦ TriangulatedK0.of ((K0.affinePerfectEquivalence R).inverse.obj K))
    (K0.affineDerivedRelations R)

/-- The homomorphism from perfect-derived K₀ to the scheme K₀ of `Spec R` induced by
the affine perfect equivalence. -/
noncomputable def K0.perfectToAffineDerived (R : CommRingCat.{u}) :
    CategoryTheory.PerfectK0 R →+ K0 (Spec R) :=
  TriangulatedK0.lift
    (fun K ↦ TriangulatedK0.of ((K0.affinePerfectEquivalence R).functor.obj K))
    (K0.affinePerfectRelations R)

/-- The affine and perfect-derived K₀ homomorphisms are inverse on scheme K₀. -/
theorem K0.affineDerivedLeftInverse (R : CommRingCat.{u}) :
    Function.LeftInverse (K0.perfectToAffineDerived R) (K0.affineDerivedToPerfect R) := sorry

/-- The affine and perfect-derived K₀ homomorphisms are inverse on perfect-derived K₀. -/
theorem K0.affineDerivedRightInverse (R : CommRingCat.{u}) :
    Function.RightInverse (K0.perfectToAffineDerived R) (K0.affineDerivedToPerfect R) := sorry

/-- The additive equivalence from the scheme K₀ of `Spec R` to perfect-derived K₀. -/
noncomputable def K0.affineDerivedEquiv (R : CommRingCat.{u}) :
    K0 (Spec R) ≃+ CategoryTheory.PerfectK0 R where
  toFun := K0.affineDerivedToPerfect R
  invFun := K0.perfectToAffineDerived R
  left_inv := K0.affineDerivedLeftInverse R
  right_inv := K0.affineDerivedRightInverse R
  map_add' := (K0.affineDerivedToPerfect R).map_add

/-- The affine derived K₀ equivalence sends a perfect-sheaf generator to the generator
of its inverse affine image. -/
theorem K0.affineDerivedEquiv_apply_of (R : CommRingCat.{u})
    (K : RingedSpace.ModuleDerived.Perfect (X := (Spec R).toRingedSpace)) :
    K0.affineDerivedEquiv R (TriangulatedK0.of K) =
      TriangulatedK0.of ((K0.affinePerfectEquivalence R).inverse.obj K) := sorry

/-- The normalized affine comparison from scheme K₀ to projective-module K₀ associated to an
explicit perfect-derived comparison. -/
noncomputable def K0.affineEquiv (R : CommRingCat.{u})
    (h : { h : CategoryTheory.K0Comparison R //
      CategoryTheory.K0Comparison.IsNormalizedOnDegreeZero h }) :
    K0 (Spec R) ≃+ ModuleCat.K0.projective R :=
  (K0.affineDerivedEquiv R).trans h.1.equiv

/-- The normalized affine comparison is bijective. -/
theorem K0.affineEquiv_bijective (R : CommRingCat.{u})
    (h : { h : CategoryTheory.K0Comparison R //
      CategoryTheory.K0Comparison.IsNormalizedOnDegreeZero h }) :
    Function.Bijective (K0.affineEquiv R h) :=
  (K0.affineEquiv R h).bijective

/-- The affine projective K₀ comparison sends a perfect-sheaf generator through the supplied
perfect-derived comparison map. -/
theorem K0.affineEquiv_apply_of (R : CommRingCat.{u})
    (h : { h : CategoryTheory.K0Comparison R //
      CategoryTheory.K0Comparison.IsNormalizedOnDegreeZero h })
    (K : RingedSpace.ModuleDerived.Perfect (X := (Spec R).toRingedSpace)) :
    K0.affineEquiv R h (TriangulatedK0.of K) =
      h.1.map (TriangulatedK0.of ((K0.affinePerfectEquivalence R).inverse.obj K)) := by
  change h.1.map (K0.affineDerivedEquiv R (TriangulatedK0.of K)) = _
  rw [K0.affineDerivedEquiv_apply_of]

/-- The normalized affine comparison sends the class of a degree-zero projective module to its
projective-module Grothendieck class. -/
theorem K0.affineEquiv_apply_degreeZero (R : CommRingCat.{u})
    (h : { h : CategoryTheory.K0Comparison R //
      CategoryTheory.K0Comparison.IsNormalizedOnDegreeZero h })
    (M : ModuleCat.FiniteProjective R)
    (K : CategoryTheory.PerfectDerived R)
    (e : K.obj ≅
      (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj) :
    K0.affineEquiv R h
        ((K0.affineDerivedEquiv R).symm (TriangulatedK0.of K)) =
      ModuleCat.K0.projectiveOf R M := by
  simpa [K0.affineEquiv, CategoryTheory.K0Comparison.equiv] using h.2 M K e

/-- Equivalently, the inverse normalized affine comparison sends a projective generator to the
class of the corresponding degree-zero perfect object. -/
theorem K0.affineEquiv_symm_apply_projectiveOf_degreeZero (R : CommRingCat.{u})
    (h : { h : CategoryTheory.K0Comparison R //
      CategoryTheory.K0Comparison.IsNormalizedOnDegreeZero h })
    (M : ModuleCat.FiniteProjective R)
    (K : CategoryTheory.PerfectDerived R)
    (e : K.obj ≅
      (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj) :
    (K0.affineEquiv R h).symm (ModuleCat.K0.projectiveOf R M) =
      (K0.affineDerivedEquiv R).symm (TriangulatedK0.of K) := by
  apply (K0.affineEquiv R h).injective
  simpa only [AddEquiv.apply_symm_apply] using
    (K0.affineEquiv_apply_degreeZero R h M K e).symm

/-- The canonical perfect-derived comparison has the degree-zero normalization required
by the affine comparison. -/
noncomputable def K0.canonicalNormalizedK0Comparison (R : CommRingCat.{u}) :
    { h : CategoryTheory.K0Comparison R //
      CategoryTheory.K0Comparison.IsNormalizedOnDegreeZero h } :=
  ⟨CategoryTheory.canonicalK0Comparison R,
    fun M K e ↦ CategoryTheory.perfectEulerCharacteristic_degreeZero R M K e⟩

/-- The canonical affine K₀ comparison, with no comparison data required from the caller. -/
noncomputable def K0.canonicalAffineEquiv (R : CommRingCat.{u}) :
    K0 (Spec R) ≃+ ModuleCat.K0.projective R :=
  K0.affineEquiv R (K0.canonicalNormalizedK0Comparison R)

/-- The canonical affine comparison sends a degree-zero projective module to its
projective-module Grothendieck class. -/
theorem K0.canonicalAffineEquiv_apply_degreeZero (R : CommRingCat.{u})
    (M : ModuleCat.FiniteProjective R)
    (K : CategoryTheory.PerfectDerived R)
    (e : K.obj ≅
      (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj) :
    K0.canonicalAffineEquiv R
        ((K0.affineDerivedEquiv R).symm (TriangulatedK0.of K)) =
      ModuleCat.K0.projectiveOf R M :=
  K0.affineEquiv_apply_degreeZero R (K0.canonicalNormalizedK0Comparison R) M K e

/-- The inverse canonical affine comparison sends a projective generator to the class
of its degree-zero perfect object. -/
theorem K0.canonicalAffineEquiv_symm_apply_projectiveOf_degreeZero (R : CommRingCat.{u})
    (M : ModuleCat.FiniteProjective R)
    (K : CategoryTheory.PerfectDerived R)
    (e : K.obj ≅
      (DerivedCategory.singleFunctor (ModuleCat R) (0 : ℤ)).obj M.obj) :
    (K0.canonicalAffineEquiv R).symm (ModuleCat.K0.projectiveOf R M) =
      (K0.affineDerivedEquiv R).symm (TriangulatedK0.of K) :=
  K0.affineEquiv_symm_apply_projectiveOf_degreeZero R
    (K0.canonicalNormalizedK0Comparison R) M K e

/-- Coherent modules on `Spec R` are quasi-coherent. -/
theorem K0'.coherent_le_quasicoherent (R : CommRingCat.{u}) [IsNoetherianRing R] :
    SheafOfModules.isCoherent (Spec R).toRingedSpace.ringCatSheaf ≤
      SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf := sorry

/-- Under the affine module equivalence, coherence is exactly finite generation. -/
theorem K0'.affineCoherent_inverseImage (R : CommRingCat.{u}) [IsNoetherianRing R] :
    ((SheafOfModules.isCoherent (Spec R).toRingedSpace.ringCatSheaf).inverseImage
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).ι).inverseImage
          (AlgebraicGeometry.tildeEquiv : ModuleCat R ≌
            (SheafOfModules.isQuasicoherent
              (Spec R).ringCatSheaf).FullSubcategory).functor =
      ModuleCat.isFG R := sorry

/-- The affine equivalence between finite modules and coherent module sheaves. -/
noncomputable def K0'.affineCoherentEquivalence (R : CommRingCat.{u})
    [IsNoetherianRing R] :
    FGModuleCat R ≌
      (SheafOfModules.isCoherent
        (Spec R).toRingedSpace.ringCatSheaf).FullSubcategory :=
  ((AlgebraicGeometry.tildeEquiv : ModuleCat R ≌
      (SheafOfModules.isQuasicoherent
        (Spec R).ringCatSheaf).FullSubcategory).congrFullSubcategory
      (Q := (SheafOfModules.isCoherent
        (Spec R).toRingedSpace.ringCatSheaf).inverseImage
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).ι)
      (K0'.affineCoherent_inverseImage R)).trans
    (ObjectProperty.nestedEquivalence
      (SheafOfModules.isCoherent (Spec R).toRingedSpace.ringCatSheaf)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)
      (K0'.coherent_le_quasicoherent R))

/-- The inverse affine coherent equivalence respects the relations defining coherent-sheaf
K₀. -/
theorem K0'.affineCoherentRelations (R : CommRingCat.{u}) [IsNoetherianRing R] :
    ObjectProperty.GrothendieckGroup.relations
        (SheafOfModules.isCoherent (Spec R).toRingedSpace.ringCatSheaf) ≤
      (FreeAbelianGroup.lift fun F ↦
        ModuleCat.K0.finiteOf R ((K0'.affineCoherentEquivalence R).inverse.obj F)).ker := sorry

/-- The affine coherent equivalence respects the relations defining finite-module K₀. -/
theorem K0'.affineFiniteRelations (R : CommRingCat.{u}) [IsNoetherianRing R] :
    ObjectProperty.GrothendieckGroup.relations (ModuleCat.isFG R) ≤
      (FreeAbelianGroup.lift fun M ↦
        ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.isCoherent (Spec R).toRingedSpace.ringCatSheaf)
          ((K0'.affineCoherentEquivalence R).functor.obj M)).ker := sorry

/-- The homomorphism from coherent-sheaf K₀ on `Spec R` to finite-module K₀. -/
noncomputable def K0'.affineCoherentToFinite (R : CommRingCat.{u})
    [IsNoetherianRing R] : K0' (Spec R) →+ ModuleCat.K0.finite R :=
  ObjectProperty.GrothendieckGroup.lift
    (fun F ↦ ModuleCat.K0.finiteOf R ((K0'.affineCoherentEquivalence R).inverse.obj F))
    (K0'.affineCoherentRelations R)

/-- The homomorphism from finite-module K₀ to coherent-sheaf K₀ on `Spec R`. -/
noncomputable def K0'.affineFiniteToCoherent (R : CommRingCat.{u})
    [IsNoetherianRing R] : ModuleCat.K0.finite R →+ K0' (Spec R) :=
  ObjectProperty.GrothendieckGroup.lift
    (fun M ↦ ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.isCoherent (Spec R).toRingedSpace.ringCatSheaf)
      ((K0'.affineCoherentEquivalence R).functor.obj M))
    (K0'.affineFiniteRelations R)

/-- The affine coherent and finite-module K₀ homomorphisms are inverse on coherent-sheaf K₀. -/
theorem K0'.affineCoherentLeftInverse (R : CommRingCat.{u}) [IsNoetherianRing R] :
    Function.LeftInverse (K0'.affineFiniteToCoherent R)
      (K0'.affineCoherentToFinite R) := sorry

/-- The affine coherent and finite-module K₀ homomorphisms are inverse on finite-module K₀. -/
theorem K0'.affineCoherentRightInverse (R : CommRingCat.{u}) [IsNoetherianRing R] :
    Function.RightInverse (K0'.affineFiniteToCoherent R)
      (K0'.affineCoherentToFinite R) := sorry

namespace K0'

/-- The additive equivalence between coherent-sheaf K₀ on `Spec R` and finite-module K₀. -/
noncomputable def affineEquiv (R : CommRingCat.{u}) [IsNoetherianRing R] :
    K0' (Spec R) ≃+ ModuleCat.K0.finite R where
  toFun := K0'.affineCoherentToFinite R
  invFun := K0'.affineFiniteToCoherent R
  left_inv := K0'.affineCoherentLeftInverse R
  right_inv := K0'.affineCoherentRightInverse R
  map_add' := (K0'.affineCoherentToFinite R).map_add

end K0'

/-- The affine coherent K₀ equivalence sends a coherent-sheaf generator to the finite class
of its affine global-sections module. -/
theorem K0'.affineEquiv_apply_of (R : CommRingCat.{u}) [IsNoetherianRing R]
    (F : (SheafOfModules.isCoherent
      (Spec R).toRingedSpace.ringCatSheaf).FullSubcategory) :
    K0'.affineEquiv R
        (ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.isCoherent (Spec R).toRingedSpace.ringCatSheaf) F) =
      ModuleCat.K0.finiteOf R ((K0'.affineCoherentEquivalence R).inverse.obj F) := sorry

/-- The inverse affine coherent K₀ equivalence sends a finite-module generator to the class
of its associated coherent module sheaf. -/
theorem K0'.affineEquiv_symm_apply_of (R : CommRingCat.{u}) [IsNoetherianRing R]
    (M : FGModuleCat R) :
    (K0'.affineEquiv R).symm (ModuleCat.K0.finiteOf R M) =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.isCoherent (Spec R).toRingedSpace.ringCatSheaf)
        ((K0'.affineCoherentEquivalence R).functor.obj M) := sorry

end AlgebraicGeometry.Scheme
