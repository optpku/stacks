module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.RHom.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived.Hom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.InternalHom.Functor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Monoidal
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Open cohomology of derived internal Hom on ringed spaces

Degree-zero open cohomology of a derived internal Hom computes morphisms after canonical derived
restriction to the open subspace.  Companion statements transport the target to the chosen-complex
representatives used by source-facing notation. The tensor product is the canonical K-flat
localization tensor; only its right adjoint may be chosen. These choices are uniquely isomorphic,
so an arbitrary closed structure on a different tensor product is not permitted.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalClosed
open scoped CartesianClosed

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom

section ActualOpen

open Pushforward.Cohomology OpenSubspace.Restriction

/-- Compute native open hypercohomology on the specified K-flat source and
K-injective target. The inverse here is only the inverse of the actual derived
sections unit on a proved K-injective complex. -/
def actualOpenH0ModelIso (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K M : ModuleDerived X) :
    moduleOpenHypercohomology X U ((targetFunctor X K).obj M) 0 ≅
      AddCommGrpCat.of ((sheafHomSectionsComplex X U (concreteFlatModel X K)
        (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
          (J := Opens.grothendieckTopology X) (O := X.sheaf) M)).homology 0) := by
  let P := concreteFlatModel X K
  let I := RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
    (J := Opens.grothendieckTopology X) (O := X.sheaf) M
  let H := RingedSite.Hom.ModuleDerived.InternalHom.modelComplex.{u, u}
    (J := Opens.grothendieckTopology X) (O := X.sheaf) P I
  letI : H.IsKInjective :=
    RingedSite.Hom.ModuleDerived.InternalHom.Cohomology.kFlatModel_isKInjective
      X.sheaf P I (concreteFlatModel_isKFlat X K)
  letI := sectionsPresheaf_obj_additive X (op U)
  letI := derivedSectionsUnit_isIso X (op U) H
  exact (nativeOpenHypercohomologyIso X _ 0 (op U)).symm ≪≫
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
      ((nativeDerivedSectionsIso X (op U)).app _ ≪≫
        ((derivedSectionsPresheaf X).obj (op U)).mapIso (flatSourceIso X K M) ≪≫
        (asIso ((Functor.RightDerived.Cochain.unit
          ((sectionsPresheaf X).obj (op U))).app H)).symm) ≪≫
    (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0).app _

set_option backward.isDefEq.respectTransparency false in
/-- The fixed model comparison is an isomorphism of presheaves, with ordinary
section restrictions on the common K-flat/K-injective sheaf-Hom complex. -/
def actualOpenH0ModelPresheafIso (X : RingedSpace.{u}) (K M : ModuleDerived X) :
    nativeOpenHypercohomologyPresheaf X ((targetFunctor X K).obj M) 0 ≅
      sectionsComplexPresheaf X
        (RingedSite.Hom.ModuleDerived.InternalHom.modelComplex.{u, u}
          (J := Opens.grothendieckTopology X) (O := X.sheaf)
          (concreteFlatModel X K)
          (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
            (J := Opens.grothendieckTopology X) (O := X.sheaf) M)) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℤ) 0 := by
  let P := concreteFlatModel X K
  let I := RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
    (J := Opens.grothendieckTopology X) (O := X.sheaf) M
  let H := RingedSite.Hom.ModuleDerived.InternalHom.modelComplex.{u, u}
    (J := Opens.grothendieckTopology X) (O := X.sheaf) P I
  letI : H.IsKInjective :=
    RingedSite.Hom.ModuleDerived.InternalHom.Cohomology.kFlatModel_isKInjective
      X.sheaf P I (concreteFlatModel_isKFlat X K)
  let H₀ := DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0
  exact nativeOpenHypercohomologyPresheafIso X _ 0 ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (derivedSectionsPresheaf X)
        ((evaluation (ModuleDerived X) (DerivedCategory AddCommGrpCat.{u})).mapIso
          (flatSourceIso X K M))) H₀ ≪≫
    Functor.isoWhiskerRight (sectionsComplexIso X H).symm H₀ ≪≫
    Functor.isoWhiskerLeft (sectionsComplexPresheaf X H)
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 0)

set_option backward.isDefEq.respectTransparency false in
/-- Its components are the original specified model isomorphisms. -/
@[simp]
theorem actualOpenH0ModelPresheafIso_app (X : RingedSpace.{u})
    (K M : ModuleDerived X) (U : Opens X.carrier) :
    (actualOpenH0ModelPresheafIso X K M).app (op U) =
      actualOpenH0ModelIso X U K M := by
  apply Iso.ext
  simp [actualOpenH0ModelPresheafIso, actualOpenH0ModelIso,
    nativeOpenHypercohomologyPresheafIso, sectionsComplexIso, sectionsComplexUnit,
    Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Native open restriction becomes the actual restriction on sections of the
same sheaf-Hom model, under the original objectwise comparison. -/
theorem actualOpenH0ModelIso_restriction (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) (K M : ModuleDerived X) :
    (nativeOpenHypercohomologyPresheaf X ((targetFunctor X K).obj M) 0).map
        (homOfLE h).op ≫ (actualOpenH0ModelIso X W K M).hom =
      (actualOpenH0ModelIso X U K M).hom ≫
        HomologicalComplex.homologyMap
          ((sectionsComplexPresheaf X
            (RingedSite.Hom.ModuleDerived.InternalHom.modelComplex.{u, u}
              (J := Opens.grothendieckTopology X) (O := X.sheaf)
              (concreteFlatModel X K)
              (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
                (J := Opens.grothendieckTopology X) (O := X.sheaf) M))).map
            (homOfLE h).op) 0 := by
  simpa only [Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    ← actualOpenH0ModelPresheafIso_app, Iso.app_hom] using
    (actualOpenH0ModelPresheafIso X K M).hom.naturality (homOfLE h).op

/-- The specified 08DK comparison for arbitrary derived objects. Its forward
map takes cohomology of the actual section comparison and then localizes Hom
cocycles, transporting the endpoints by their fixed model isomorphisms.
No witness of `openH0_isomorphic_restrictionHom` is selected. -/
def actualOpenH0ToHom (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K M : ModuleDerived X) :
    moduleOpenHypercohomology X U ((targetFunctor X K).obj M) 0 →+
      ((moduleRestrictionToOpenDerived X U).obj K ⟶
        (moduleRestrictionToOpenDerived X U).obj M) :=
  (homologyZeroAddEquivOfIso U (concreteFlatModel X K)
    (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
      (J := Opens.grothendieckTopology X) (O := X.sheaf) M)
    (concreteFlatModelIso X K)
    (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModelIso
      (J := Opens.grothendieckTopology X) (O := X.sheaf) M)).toAddMonoidHom.comp
    ((HomologicalComplex.homologyMap (sheafHomSectionsComparison X U
      (concreteFlatModel X K)
      (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
        (J := Opens.grothendieckTopology X) (O := X.sheaf) M)) 0).hom.comp
          (actualOpenH0ModelIso X U K M).hom.hom)

/-- Bijectivity is proved for the specified map, with no perfectness hypothesis. -/
theorem actualOpenH0ToHom_bijective (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K M : ModuleDerived X) : Function.Bijective (actualOpenH0ToHom X U K M) := by
  letI := sheafHomSectionsComparison_isIso X U (concreteFlatModel X K)
    (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
      (J := Opens.grothendieckTopology X) (O := X.sheaf) M)
  exact (homologyZeroAddEquivOfIso U (concreteFlatModel X K)
    (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
      (J := Opens.grothendieckTopology X) (O := X.sheaf) M)
    (concreteFlatModelIso X K)
    (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModelIso
      (J := Opens.grothendieckTopology X) (O := X.sheaf) M)).bijective.comp
    ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
      (sheafHomSectionsComparison X U (concreteFlatModel X K)
        (RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
          (J := Opens.grothendieckTopology X) (O := X.sheaf) M)) 0)).comp
      (ConcreteCategory.bijective_of_isIso (actualOpenH0ModelIso X U K M).hom))

/-- The additive isomorphism of 08DK for the actual RHom, with its forward
map specified by `actualOpenH0ToHom`. -/
def actualOpenH0Iso (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K M : ModuleDerived X) :
    (AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (moduleOpenHypercohomology X U ((targetFunctor X K).obj M) 0) ≅
      AddCommGrpCat.of ((moduleRestrictionToOpenDerived X U).obj K ⟶
        (moduleRestrictionToOpenDerived X U).obj M) :=
  (AddEquiv.ulift.trans (AddEquiv.ofBijective (actualOpenH0ToHom X U K M)
    (actualOpenH0ToHom_bijective X U K M))).toAddCommGrpIso

/-- The forward isomorphism is exactly the specified cohomology comparison. -/
@[simp]
theorem actualOpenH0Iso_hom_apply (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K M : ModuleDerived X)
    (a : moduleOpenHypercohomology X U ((targetFunctor X K).obj M) 0) :
    (actualOpenH0Iso X U K M).hom (ULift.up a) = actualOpenH0ToHom X U K M a := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The specified comparison is natural for restriction to a smaller open.
The proof uses one common K-flat/K-injective model: first transport native
hypercohomology to its sections complex, then use the actual section-Hom
restriction square, and finally apply the representative Hom-comparison
restriction theorem. -/
theorem actualOpenH0ToHom_restriction
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (K M : ModuleDerived X)
    (a : moduleOpenHypercohomology X U ((targetFunctor X K).obj M) 0) :
    actualOpenH0ToHom X W K M
        ((nativeOpenHypercohomologyPresheaf X ((targetFunctor X K).obj M) 0).map
          (homOfLE h).op a) =
      derivedHomRestriction X h (actualOpenH0ToHom X U K M a) := by
  let P := concreteFlatModel X K
  let I := RingedSite.Hom.ModuleDerived.InternalHom.injectiveModel
    (J := Opens.grothendieckTopology X) (O := X.sheaf) M
  let eP := concreteFlatModelIso X K
  let eI := RingedSite.Hom.ModuleDerived.InternalHom.injectiveModelIso
    (J := Opens.grothendieckTopology X) (O := X.sheaf) M
  change homologyZeroAddEquivOfIso W P I eP eI
      ((HomologicalComplex.homologyMap (sheafHomSectionsComparison X W P I) 0).hom
        ((actualOpenH0ModelIso X W K M).hom
          ((nativeOpenHypercohomologyPresheaf X ((targetFunctor X K).obj M) 0).map
            (homOfLE h).op a))) =
    derivedHomRestriction X h
      (homologyZeroAddEquivOfIso U P I eP eI
        ((HomologicalComplex.homologyMap (sheafHomSectionsComparison X U P I) 0).hom
          ((actualOpenH0ModelIso X U K M).hom a)))
  have hmodel :
      (actualOpenH0ModelIso X W K M).hom
          ((nativeOpenHypercohomologyPresheaf X ((targetFunctor X K).obj M) 0).map
            (homOfLE h).op a) =
        (HomologicalComplex.homologyMap (sheafHomSectionsRestriction X h P I) 0).hom
          ((actualOpenH0ModelIso X U K M).hom a) := by
    exact congrArg (fun f => f a) (actualOpenH0ModelIso_restriction X h K M)
  rw [hmodel]
  have hcomp :
      HomologicalComplex.homologyMap
          (sheafHomSectionsComparison X U P I) 0 ≫
        HomologicalComplex.homologyMap (homComplexRestriction X h P I) 0 =
      HomologicalComplex.homologyMap (sheafHomSectionsRestriction X h P I) 0 ≫
        HomologicalComplex.homologyMap (sheafHomSectionsComparison X W P I) 0 := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      sheafHomSectionsComparison_restriction]
  have hcomp' := congrArg (fun f => f ((actualOpenH0ModelIso X U K M).hom a)) hcomp
  change
    (HomologicalComplex.homologyMap (homComplexRestriction X h P I) 0).hom
        ((HomologicalComplex.homologyMap (sheafHomSectionsComparison X U P I) 0).hom
          ((actualOpenH0ModelIso X U K M).hom a)) =
      (HomologicalComplex.homologyMap (sheafHomSectionsComparison X W P I) 0).hom
        ((HomologicalComplex.homologyMap (sheafHomSectionsRestriction X h P I) 0).hom
          ((actualOpenH0ModelIso X U K M).hom a)) at hcomp'
  rw [← hcomp']
  simpa [homologyRestriction] using
    (homologyZeroAddEquivOfIso_restriction h P I eP eI
      ((HomologicalComplex.homologyMap (sheafHomSectionsComparison X U P I) 0).hom
        ((actualOpenH0ModelIso X U K M).hom a)))

end ActualOpen

end AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.RHom.Cohomology

variable {X Y : RingedSpace.{u}}

/-- Stacks 08DK: degree-zero open cohomology of a derived internal Hom computes morphisms between
the canonical derived restrictions. Here internal Hom is right adjoint to the canonical
K-flat derived tensor product. -/
@[stacks 08DK "open derived internal-Hom cohomology"]
theorem openH0_isomorphic_restrictionHom
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] [MonoidalClosed (ModuleDerived X)]
    (U : Opens X.carrier) (K L : ModuleDerived X) :
    IsIsomorphic
      ((AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (moduleOpenHypercohomology X U (K ⟹ L) 0))
      (AddCommGrpCat.of
        ((moduleRestrictionToOpenDerived X U).obj K ⟶
          (moduleRestrictionToOpenDerived X U).obj L)) := by
  let e := (InternalHom.targetFunctorIsoIhom X
    (inferInstance : MonoidalClosed (ModuleDerived X)) K).app L
  let eH : moduleOpenHypercohomology X U ((InternalHom.targetFunctor X K).obj L) 0 ≅
      moduleOpenHypercohomology X U (K ⟹ L) 0 :=
    (forget₂ (ModuleCat (sectionsRingOnOpen X U)) AddCommGrpCat.{u}).mapIso
      ((DerivedCategory.homologyFunctor (ModuleCat (sectionsRingOnOpen X U)) 0).mapIso
        ((moduleDerivedSectionsAtOpen X U).mapIso e))
  exact ⟨((AddCommGrpCat.uliftFunctor.{u + 1, u}).mapIso eH).symm ≪≫
    InternalHom.actualOpenH0Iso X U K L⟩

/-- Source-facing companion to `openH0_isomorphic_restrictionHom`, with the restricted derived
objects represented by restrictions of chosen cochain-complex preimages. -/
@[stacks 08DK "open internal-Hom cohomology for restricted representatives"]
theorem openH0_isomorphic_representativeHom
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] [MonoidalClosed (ModuleDerived X)]
    (U : Opens X.carrier) (K L : ModuleDerived X) :
    IsIsomorphic
      ((AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (moduleOpenHypercohomology X U (K ⟹ L) 0))
      (AddCommGrpCat.of
        (restrictedModuleDerivedOnOpen X U K ⟶ restrictedModuleDerivedOnOpen X U L)) := sorry

/-- Evaluation of the degree-zero preimage internal-Hom presheaf over `V` computes morphisms
between the canonical derived restrictions to `f ⁻¹' V`. -/
@[stacks 0D66 "preimage internal-Hom presheaf over an open"]
theorem preimageH0_isomorphic_restrictionHom
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] [MonoidalClosed (ModuleDerived X)]
    (f : X ⟶ Y) (K L : ModuleDerived X) (V : Opens Y.carrier) :
    IsIsomorphic
      ((AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        ((Pushforward.Cohomology.preimagePresheaf f (K ⟹ L) 0).obj (op V)))
      (AddCommGrpCat.of
        ((moduleRestrictionToOpenDerived X (preimageOpen f V)).obj K ⟶
          (moduleRestrictionToOpenDerived X (preimageOpen f V)).obj L)) := sorry

/-- Source-facing companion to `preimageH0_isomorphic_restrictionHom`, using chosen restricted
representatives. -/
@[stacks 0D66 "preimage internal-Hom presheaf for restricted representatives"]
theorem preimageH0_isomorphic_representativeHom
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] [MonoidalClosed (ModuleDerived X)]
    (f : X ⟶ Y) (K L : ModuleDerived X) (V : Opens Y.carrier) :
    IsIsomorphic
      ((AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        ((Pushforward.Cohomology.preimagePresheaf f (K ⟹ L) 0).obj (op V)))
      (AddCommGrpCat.of
        (restrictedModuleDerivedOnOpen X (preimageOpen f V) K ⟶
          restrictedModuleDerivedOnOpen X (preimageOpen f V) L)) := sorry

end AlgebraicGeometry.RingedSpace.ModuleDerived.RHom.Cohomology

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom

open CategoryTheory.MonoidalCategory

section ActualTensorHom

variable (X : RingedSpace.{u})
variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]

/-- The normalized map from derived morphisms to actual global hypercohomology
of the K-injective sheaf Hom: curry a morphism out of the tensor unit, then apply
`H⁰ RΓ` and evaluate at the class of `1`. No inverse to a deferred bijectivity
statement is used to define this map. -/
def actualHomToGlobalH0 (K M : ModuleDerived X) (f : K ⟶ M) :
    moduleOpenHypercohomology X ⊤ ((targetFunctor X K).obj M) 0 :=
  moduleHomToGlobalHypercohomologyZero X _
    ((singleStructureModuleIsoTensorUnit X).hom ≫
      actualTensorHomEquiv X (𝟙_ (ModuleDerived X)) K M ((λ_ K).hom ≫ f))

/-- The normalized comparison realizes the global case of Stacks 08DK.
It is stated as bijectivity of the specified map; it does not choose inverse data
from the existing deferred theorem about `H⁰ RΓ`. -/
@[stacks 08DK "normalized actual sheaf-Hom global cohomology"]
theorem actualHomToGlobalH0_bijective (K M : ModuleDerived X) :
    Function.Bijective (actualHomToGlobalH0 X K M) := by
  constructor
  · intro f g h
    apply (cancel_epi (λ_ K).hom).1
    apply (actualTensorHomEquiv X (𝟙_ (ModuleDerived X)) K M).injective
    apply (cancel_epi (singleStructureModuleIsoTensorUnit X).hom).1
    exact (moduleHomToGlobalHypercohomologyZero_bijective X _).1 h
  · intro a
    obtain ⟨s, hs⟩ := (moduleHomToGlobalHypercohomologyZero_bijective X
      ((targetFunctor X K).obj M)).2 a
    refine ⟨(λ_ K).inv ≫ (actualTensorHomEquiv X (𝟙_ (ModuleDerived X)) K M).symm
      ((singleStructureModuleIsoTensorUnit X).inv ≫ s), ?_⟩
    simpa only [actualHomToGlobalH0, Iso.hom_inv_id_assoc,
      Equiv.apply_symm_apply] using hs


/-- The specified global cohomology comparison is natural in the target. -/
theorem actualHomToGlobalH0_natural_right (K : ModuleDerived X)
    {M N : ModuleDerived X} (f : K ⟶ M) (g : M ⟶ N) :
    actualHomToGlobalH0 X K N (f ≫ g) =
      ((DerivedCategory.homologyFunctor _ 0).map
        ((moduleDerivedSectionsAtOpen X ⊤).map ((targetFunctor X K).map g))).hom
          (actualHomToGlobalH0 X K M f) := by
  rw [actualHomToGlobalH0, actualHomToGlobalH0,
    ← moduleHomToGlobalHypercohomologyZero_naturality]
  congr 1
  simp only [Category.assoc, ← actualTensorHomEquiv_natural_right]

/-- The normalized 08DK comparison is contravariantly natural in its source
and covariantly natural in its target, for the existing actual sheaf-Hom action. -/
theorem actualHomToGlobalH0_naturality
    {K₁ K₂ M₁ M₂ : ModuleDerived X}
    (fK : K₂ ⟶ K₁) (fM : M₁ ⟶ M₂) (f : K₁ ⟶ M₁) :
    ((DerivedCategory.homologyFunctor _ 0).map
      ((moduleDerivedSectionsAtOpen X ⊤).map
        ((functor X).map (fK.op, fM)))).hom
          (actualHomToGlobalH0 X K₁ M₁ f) =
      actualHomToGlobalH0 X K₂ M₂ (fK ≫ f ≫ fM) := by
  sorry

/-- Taking actual `H⁰(X, -)` of the actual iterated-Hom isomorphism recovers
08DI with precisely the normalized 08DK comparison. Together with
`actualTensorHomEquiv_total`, the bottom arrow is the original explicit
`Tensor.homEquiv` on the total-derived tensor, transported by `actualTensorIso`.
This commuting square specifies the comparison, rather than merely asserting
an abstract isomorphism between the two cohomology groups. -/
@[stacks 08DJ "actual global cohomology recovers tensor--Hom currying"]
theorem actualHomToGlobalH0_internalHomTensorIso (K L M : ModuleDerived X)
    (f : K ⟶ (targetFunctor X L).obj M) :
    ((DerivedCategory.homologyFunctor _ 0).map
      ((moduleDerivedSectionsAtOpen X ⊤).map
        (actualInternalHomTensorIso X K L M).hom)).hom
          (actualHomToGlobalH0 X K ((targetFunctor X L).obj M) f) =
      actualHomToGlobalH0 X (K ⊗ L) M
        ((actualTensorHomEquiv X K L M).symm f) := by
  letI := canonicalClosed X
  rw [actualHomToGlobalH0, actualHomToGlobalH0,
    ← moduleHomToGlobalHypercohomologyZero_naturality]
  congr 1
  rw [Category.assoc]
  congr 1
  exact MonoidalClosed.internalHomTensorIso_braidedHomEquiv_unit K L M f

end ActualTensorHom

section SpecifiedRestriction

open CategoryTheory.MonoidalCategory

variable (X : RingedSpace.{u}) (U : Opens X.carrier)
variable [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
variable [KFlat.IsLocalization X]
variable [KFlat.HomotopyTensorDescends (X.restrict U.isOpenEmbedding)]
variable [KFlat.TensorDescends (X.restrict U.isOpenEmbedding)]
variable [KFlat.IsLocalization (X.restrict U.isOpenEmbedding)]

/-- Exact derived restriction carries the monoidal structure transported through
its specified comparison to the actual derived pullback along the open immersion. -/
@[implicit_reducible]
def restrictionMonoidal : (moduleRestrictionToOpenDerived X U).Monoidal := by
  letI := modulePullbackDerived.opensSiteMonoidal (X.ofRestrict U.isOpenEmbedding)
  letI := OpenSubspace.Restriction.derivedPullbackComparison_isIso X U
  exact Functor.Monoidal.transport
    (asIso (OpenSubspace.Restriction.derivedPullbackComparison X U)).symm

local instance restrictionClosedSource : MonoidalClosed (ModuleDerived X) := monoidalClosed X
local instance restrictionClosedTarget :
    MonoidalClosed (ModuleDerived (X.restrict U.isOpenEmbedding)) :=
  monoidalClosed (X.restrict U.isOpenEmbedding)
local instance restrictionMonoidalInstance : (moduleRestrictionToOpenDerived X U).Monoidal :=
  restrictionMonoidal X U

/-- The specified restriction--RHom comparison is the curry of restricted actual
evaluation, preceded by the specified tensor comparison of exact restriction. -/
def restrictionInternalHomComparison (K M : ModuleDerived X) :
    (moduleRestrictionToOpenDerived X U).obj ((targetFunctor X K).obj M) ⟶
      (targetFunctor (X.restrict U.isOpenEmbedding)
        ((moduleRestrictionToOpenDerived X U).obj K)).obj
          ((moduleRestrictionToOpenDerived X U).obj M) :=
  Functor.LaxMonoidal.InternalHom.comparison (moduleRestrictionToOpenDerived X U) K M

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- This particular comparison preserves the actual evaluation maps. -/
theorem restrictionInternalHomComparison_evaluation (K M : ModuleDerived X) :
    (moduleRestrictionToOpenDerived X U).obj K ◁ restrictionInternalHomComparison X U K M ≫
      tensorEvaluation (X.restrict U.isOpenEmbedding)
        ((moduleRestrictionToOpenDerived X U).obj K)
        ((moduleRestrictionToOpenDerived X U).obj M) =
      Functor.LaxMonoidal.μ (moduleRestrictionToOpenDerived X U) K
        ((targetFunctor X K).obj M) ≫
          (moduleRestrictionToOpenDerived X U).map (tensorEvaluation X K M) := by
  have h := Functor.LaxMonoidal.InternalHom.comparison_ev
    (moduleRestrictionToOpenDerived X U) K M
  change (moduleRestrictionToOpenDerived X U).obj K ◁
      restrictionInternalHomComparison X U K M ≫
        (tensorAdjunction (X.restrict U.isOpenEmbedding)
          ((moduleRestrictionToOpenDerived X U).obj K)).counit.app
            ((moduleRestrictionToOpenDerived X U).obj M) =
      Functor.LaxMonoidal.μ (moduleRestrictionToOpenDerived X U) K
        ((targetFunctor X K).obj M) ≫
          (moduleRestrictionToOpenDerived X U).map ((tensorAdjunction X K).counit.app M) at h
  simpa only [tensorAdjunction_counit] using h

/-- Perfectness makes the specified comparison invertible, by the existing
right-dualizable criterion. No abstract `IsIsomorphic` statement is inverted. -/
theorem restrictionInternalHomComparison_isIso (K M : ModuleDerived X)
    (hK : IsPerfect K) : IsIso (restrictionInternalHomComparison X U K M) :=
  Functor.LaxMonoidal.InternalHom.isIso_of_isRightDualizable
    (moduleRestrictionToOpenDerived X U) hK.isRightDualizable M

/-- A morphism on the open defines a unit morphism into restricted actual RHom.
The only inverse is that of the fixed evaluation comparison. -/
def restrictionHomToUnit (K M : ModuleDerived X) (hK : IsPerfect K)
    (α : (moduleRestrictionToOpenDerived X U).obj K ⟶
      (moduleRestrictionToOpenDerived X U).obj M) :
    𝟙_ (ModuleDerived (X.restrict U.isOpenEmbedding)) ⟶
      (moduleRestrictionToOpenDerived X U).obj ((targetFunctor X K).obj M) := by
  letI := restrictionInternalHomComparison_isIso X U K M hK
  exact tensorCurry (X.restrict U.isOpenEmbedding)
      ((moduleRestrictionToOpenDerived X U).obj K) _
      ((moduleRestrictionToOpenDerived X U).obj M)
      ((ρ_ ((moduleRestrictionToOpenDerived X U).obj K)).hom ≫ α) ≫
    inv (restrictionInternalHomComparison X U K M)

/-- The unit morphism recovers the supplied open morphism under the specified
comparison and actual tensor evaluation. -/
theorem restrictionHomToUnit_evaluation (K M : ModuleDerived X) (hK : IsPerfect K)
    (α : (moduleRestrictionToOpenDerived X U).obj K ⟶
      (moduleRestrictionToOpenDerived X U).obj M) :
    tensorUncurry (X.restrict U.isOpenEmbedding)
      ((moduleRestrictionToOpenDerived X U).obj K) _
      ((moduleRestrictionToOpenDerived X U).obj M)
      (restrictionHomToUnit X U K M hK α ≫ restrictionInternalHomComparison X U K M) =
        (ρ_ ((moduleRestrictionToOpenDerived X U).obj K)).hom ≫ α := by
  letI := restrictionInternalHomComparison_isIso X U K M hK
  simp only [restrictionHomToUnit, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, tensorUncurry_tensorCurry]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a stage morphism after uncurrying is computed by the fixed
tensor and RHom comparisons and the actual evaluation maps. -/
theorem restriction_tensorUncurry (K L M : ModuleDerived X)
    (g : L ⟶ (targetFunctor X K).obj M) :
    Functor.LaxMonoidal.μ (moduleRestrictionToOpenDerived X U) K L ≫
      (moduleRestrictionToOpenDerived X U).map (tensorUncurry X K L M g) =
    tensorUncurry (X.restrict U.isOpenEmbedding)
      ((moduleRestrictionToOpenDerived X U).obj K)
      ((moduleRestrictionToOpenDerived X U).obj L)
      ((moduleRestrictionToOpenDerived X U).obj M)
      ((moduleRestrictionToOpenDerived X U).map g ≫
        restrictionInternalHomComparison X U K M) := by
  dsimp only [tensorUncurry]
  rw [Functor.map_comp, ← Category.assoc,
    ← Functor.LaxMonoidal.μ_natural_right, Category.assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    restrictionInternalHomComparison_evaluation]

end SpecifiedRestriction

/-- Stacks 08I1, including its global-cohomology source and its normalization.
The tensor is the fixed K-flat tensor, and the closed owner computes the actual K-injective
sheaf RHom (`monoidalClosed_ihom_obj`). The structure module in degree zero is identified with
the tensor unit by the existing canonical comparison. Thus the displayed normalization fixes
the map uniquely, rather than merely asserting the existence of an arbitrary map between the
two groups. The family is natural in the target.

This is a proposition about the comparison; no inverse to the deferred cohomology bijection
is installed as mathematical data. No perfectness hypothesis is needed. -/
@[stacks 08I1 "normalized global hypercohomology dual comparison"]
theorem globalHypercohomologyZero_homComparison
    (X : RingedSpace.{u})
    [KFlat.HomotopyTensorDescends X] [KFlat.TensorDescends X]
    [KFlat.IsLocalization X] (L : ModuleDerived X) :
    letI := monoidalClosed X
    ∃! c : ∀ M : ModuleDerived X,
        moduleOpenHypercohomology X ⊤ (M ⊗ dual L) 0 → (L ⟶ M),
      (∀ (M : ModuleDerived X) (s : 𝟙_ (ModuleDerived X) ⟶ M ⊗ dual L),
        c M (moduleHomToGlobalHypercohomologyZero X _
          ((singleStructureModuleIsoTensorUnit X).hom ≫ s)) =
            MonoidalClosed.Dual.homComparison L M s) ∧
      (∀ (M N : ModuleDerived X) (f : M ⟶ N)
          (a : moduleOpenHypercohomology X ⊤ (M ⊗ dual L) 0),
        c N (((DerivedCategory.homologyFunctor _ 0).map
          ((moduleDerivedSectionsAtOpen X ⊤).map (f ▷ dual L))).hom a) =
            c M a ≫ f) := by
  classical
  letI := monoidalClosed X
  let toH0 (M : ModuleDerived X) (s : 𝟙_ (ModuleDerived X) ⟶ M ⊗ dual L) :=
    moduleHomToGlobalHypercohomologyZero X _
      ((singleStructureModuleIsoTensorUnit X).hom ≫ s)
  have hbij (M : ModuleDerived X) : Function.Bijective (toH0 M) := by
    constructor
    · intro s t h
      apply (cancel_epi (singleStructureModuleIsoTensorUnit X).hom).1
      exact (moduleHomToGlobalHypercohomologyZero_bijective X _).1 h
    · intro a
      obtain ⟨s, hs⟩ := (moduleHomToGlobalHypercohomologyZero_bijective X
        (M ⊗ dual L)).2 a
      refine ⟨(singleStructureModuleIsoTensorUnit X).inv ≫ s, ?_⟩
      simpa only [toH0, Category.assoc, Iso.hom_inv_id_assoc] using hs
  let e (M : ModuleDerived X) := Equiv.ofBijective (toH0 M) (hbij M)
  let c := fun (M : ModuleDerived X) (a : moduleOpenHypercohomology X ⊤
      (M ⊗ dual L) 0) ↦ MonoidalClosed.Dual.homComparison L M ((e M).symm a)
  have hc (M : ModuleDerived X) (s : 𝟙_ (ModuleDerived X) ⟶ M ⊗ dual L) :
      c M (toH0 M s) = MonoidalClosed.Dual.homComparison L M s := by
    change MonoidalClosed.Dual.homComparison L M ((e M).symm ((e M) s)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨c, ⟨hc, ?_⟩, ?_⟩
  · intro M N f a
    obtain ⟨s, rfl⟩ := (hbij M).2 a
    have hn :
        ((DerivedCategory.homologyFunctor _ 0).map
          ((moduleDerivedSectionsAtOpen X ⊤).map (f ▷ dual L))).hom (toH0 M s) =
            toH0 N (s ≫ (f ▷ dual L)) := by
      dsimp only [toH0]
      rw [← moduleHomToGlobalHypercohomologyZero_naturality]
      simp only [Category.assoc]
    rw [hn, hc, hc]
    simpa only [tensorHom_id] using
      MonoidalClosed.Dual.homComparison_natural_apply L f s
  · intro c' hc'
    funext M a
    obtain ⟨s, rfl⟩ := (hbij M).2 a
    exact (hc'.1 M s).trans (hc M s).symm

end AlgebraicGeometry.RingedSpace.ModuleDerived.InternalHom

end
