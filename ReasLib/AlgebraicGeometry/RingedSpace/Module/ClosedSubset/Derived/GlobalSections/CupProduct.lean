module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.Tensor.Bifunctor
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.CohomologyProduct
import Mathlib.CategoryTheory.CommSq
import Mathlib.Tactic.CrossRefAttribute

/-!
# Supported cup products on derived global sections

This leaf owns the source-independent interface used by the closed-support cup product.  The
supported morphism and its ambient realization are concrete fields; only compatibility equations
are propositions.  A geometric construction can fill the fields using the relative adjunction and
`Adjunction.supportTensorOfFunctors` (or a specialized mate producer), while downstream results need
only this model and its specification.  The canonical geometric producer is
`canonicalSupportedCup`: restriction to the closed subspace, the S2 cup product in its ambient
global-sections presentation, the 0G75 support mate, and the named local-to-global comparison.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open ModuleDerived.Tensor
open scoped RingedSpaceTensor
open scoped RingedSpaceDerivedGlobalSections
open scoped RingedSpaceClosedSupport

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport

variable {X : RingedSpace.{u}}
variable [ModuleDerived.Tensor.Has X]

section Canonical

variable (Z : TopologicalSpace.Closeds X)
variable [(Opens.grothendieckTopology (TopCat.of Z)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]
variable [ModuleDerived.KFlat.HomotopyTensorDescends X]
variable [ModuleDerived.KFlat.TensorDescends X]
variable [ModuleDerived.KFlat.IsLocalization X]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (ringedSpace X Z)]
variable [ModuleDerived.KFlat.TensorDescends (ringedSpace X Z)]
variable [ModuleDerived.KFlat.IsLocalization (ringedSpace X Z)]
variable [Functor.Monoidal
  (RingedSpace.modulePullbackDerived (inclusionHom X Z))]

/-- Compare the S2 derived tensor bifunctor and the K-flat monoidal tensor through
exactly the same two specified cell replacements.  No monoidality of the localization of
all homotopy complexes is required. -/
noncomputable def canonicalTensorAmbientIso (Y : RingedSpace.{u})
    [ModuleDerived.Tensor.Has Y]
    [ModuleDerived.KFlat.HomotopyTensorDescends Y]
    [ModuleDerived.KFlat.TensorDescends Y]
    [ModuleDerived.KFlat.IsLocalization Y]
    (A B : AlgebraicGeometry.RingedSpace.ModuleDerived Y) :
    (ModuleDerived.Tensor.functor Y).obj (A, B) ≅
      MonoidalCategoryStruct.tensorObj A B :=
  ModuleDerived.Tensor.globalSectionsFlatTensorComparisonIso Y A B ≪≫
    (ModuleDerived.Tensor.tensorModelIso Y A B).symm

/-- The canonical comparison from the legacy closed-subset pushforward to the intrinsic
pushforward used by the closed-embedding projection formula.  Its two factors are the
presentation-equivalence counit and the intrinsic pushforward comparison. -/
noncomputable def legacyPushforwardToIntrinsicIso
    (S : ModuleDerived X Z) :
    (Pushforward.derived X Z).obj S ≅
      (RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj
        ((moduleDerivedEquivalence X Z).inverse.obj S) :=
  (Pushforward.derived X Z).mapIso
      ((moduleDerivedEquivalence X Z).counitIso.app S).symm ≪≫
    (Intrinsic.Pushforward.comparison X Z).app
      ((moduleDerivedEquivalence X Z).inverse.obj S)

/-- The ordinary cup product on the closed subspace, written over `Γ(X, 𝒪_X)` using
its ambient pushforward model.  The tensorator is the mate of the pullback tensor comparison
followed by the pullback-pushforward counit. -/
noncomputable def canonicalClosedCupApp (U V : IntrinsicModuleDerived X Z) :
    globalSectionsObj X
        ((RΓ(X)).obj ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj U))
        ((RΓ(X)).obj ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj V)) ⟶
      (RΓ(X)).obj ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj
        (MonoidalCategoryStruct.tensorObj U V)) :=
  ModuleDerived.Tensor.globalSectionsCupProductApp X
      ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj U)
      ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj V) ≫
    (RΓ(X)).map
      ((canonicalTensorAmbientIso X
          ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj U)
          ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj V)).hom ≫
        (Inclusion.derivedAdjunction X Z).projectionFormulaMate
          ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj U) V ≫
        (RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).map
          ((MonoidalCategory.tensor (IntrinsicModuleDerived X Z)).map
            (Prod.mkHom ((Inclusion.derivedAdjunction X Z).counit.app U) (𝟙 V))))

/-- Restrict the first input to `Z` and identify the second input with sections of
`Rℋ_Z(M)` in the intrinsic closed-subspace presentation. -/
noncomputable def canonicalSupportedRestriction
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
      globalSectionsObj X
        ((RΓ(X)).obj ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj
          ((Intrinsic.Pullback.derived X Z).obj K)))
        ((RΓ(X)).obj ((RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj
          ((Intrinsic.SectionsWithSupport.derived X Z).obj M))) :=
  globalSectionsMap X
    ((RΓ(X)).map ((Inclusion.derivedAdjunction X Z).unit.app K))
    ((ambientComparison X Z).app M ≫
      (RΓ(X)).map (legacyPushforwardToIntrinsicIso (X := X) Z
        ((SectionsWithSupport.derived X Z).obj M)).hom)

/-- Transport the 0G75 support mate back to the canonical S2 tensor bifunctor and the
legacy ambient model.  Every comparison is fixed by its named geometric owner. -/
noncomputable def canonicalSupportedTensorMap
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    (RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).obj
        (MonoidalCategoryStruct.tensorObj ((Intrinsic.Pullback.derived X Z).obj K)
          ((Intrinsic.SectionsWithSupport.derived X Z).obj M)) ⟶
      (Pushforward.derived X Z).obj ((SectionsWithSupport.derived X Z).obj (K ⊗ᴸ M)) :=
  (RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).map
      ((Intrinsic.Support.tensorNatTrans X Z).app (K, M)) ≫
    (RingedSpace.moduleDerivedPushforward (inclusionHom X Z)).map
      ((Intrinsic.SectionsWithSupport.derived X Z).map
        (canonicalTensorAmbientIso X K M).inv) ≫
    (legacyPushforwardToIntrinsicIso (X := X) Z
      ((SectionsWithSupport.derived X Z).obj (K ⊗ᴸ M))).inv

/-- The canonical 0G76 composite in the ambient global-sections model: restriction,
the S2 cup product on the closed subspace, and the 0G75 support mate. -/
noncomputable def canonicalSupportedCupAmbientApp
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
      (ambientModel X Z).obj (K ⊗ᴸ M) :=
  canonicalSupportedRestriction (X := X) Z K M ≫
    canonicalClosedCupApp (X := X) Z
      ((Intrinsic.Pullback.derived X Z).obj K)
      ((Intrinsic.SectionsWithSupport.derived X Z).obj M) ≫
    (RΓ(X)).map (canonicalSupportedTensorMap (X := X) Z K M)

/-- Naturality of the ambient components in the canonical supported cup product. -/
theorem canonicalSupportedCupAmbient_naturality
    {K K' M M' : AlgebraicGeometry.RingedSpace.ModuleDerived X}
    (f : K ⟶ K') (g : M ⟶ M') :
    globalSectionsMap X
        ((RΓ(X)).map f) ((RΓₛ[Z]).map g) ≫
      canonicalSupportedCupAmbientApp (X := X) Z K' M' =
    canonicalSupportedCupAmbientApp (X := X) Z K M ≫
      (ModuleDerived.Tensor.functor X ⋙ ambientModel X Z).map
        (Prod.mkHom f g) := sorry

/-- The ambient-model canonical cup-product family. -/
noncomputable def canonicalSupportedCupAmbient :
    Functor.prod (RΓ(X)) (RΓₛ[Z]) ⋙ globalSectionsFunctor X ⟶
      ModuleDerived.Tensor.functor X ⋙ ambientModel X Z where
  app p := canonicalSupportedCupAmbientApp (X := X) Z p.1 p.2
  naturality := by
    intro K M f
    exact canonicalSupportedCupAmbient_naturality (X := X) Z f.1 f.2

/-- The canonical supported cup product natural transformation, obtained by transporting the
ambient family along the inverse of the named local-to-global comparison. -/
@[stacks 0G76 "canonical supported cup product"]
noncomputable def canonicalSupportedCup :
    Functor.prod (RΓ(X)) (RΓₛ[Z]) ⋙ globalSectionsFunctor X ⟶
      ModuleDerived.Tensor.functor X ⋙ RΓₛ[Z] :=
  canonicalSupportedCupAmbient (X := X) Z ≫
    Functor.whiskerLeft (ModuleDerived.Tensor.functor X) (ambientComparisonIso X Z).inv

/-- The component of the canonical supported family. -/
noncomputable def canonicalSupportedCupApp
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
      (RΓₛ[Z]).obj (K ⊗ᴸ M) :=
  (canonicalSupportedCup (X := X) Z).app (K, M)

/-- Naturality of the supported components follows from the composed natural transformation. -/
theorem canonicalSupportedCup_naturality
    {K K' M M' : AlgebraicGeometry.RingedSpace.ModuleDerived X}
    (f : K ⟶ K') (g : M ⟶ M') :
    globalSectionsMap X
        ((RΓ(X)).map f) ((RΓₛ[Z]).map g) ≫
      canonicalSupportedCupApp (X := X) Z K' M' =
    canonicalSupportedCupApp (X := X) Z K M ≫
      (ModuleDerived.Tensor.functor X ⋙ RΓₛ[Z]).map
        (Prod.mkHom f g) :=
  (canonicalSupportedCup (X := X) Z).naturality (Prod.mkHom f g)

/-- The 0G76 formula: restriction, S2 cup product in the closed-subspace ambient model,
the 0G75 mate `Support.tensorNatTrans`, and the local-to-global comparison. -/
@[simp, stacks 0G76 "canonical supported cup product composite specification"]
theorem canonicalSupportedCup_spec
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    (canonicalSupportedCup (X := X) Z).app (K, M) =
      let U := (Intrinsic.Pullback.derived X Z).obj K
      let V := (Intrinsic.SectionsWithSupport.derived X Z).obj M
      let P := RingedSpace.moduleDerivedPushforward (inclusionHom X Z)
      (canonicalSupportedRestriction (X := X) Z K M ≫
        (ModuleDerived.Tensor.globalSectionsCupProductApp X (P.obj U) (P.obj V) ≫
          (RΓ(X)).map
            ((canonicalTensorAmbientIso X (P.obj U) (P.obj V)).hom ≫
              (Inclusion.derivedAdjunction X Z).projectionFormulaMate (P.obj U) V ≫
              P.map ((MonoidalCategory.tensor (IntrinsicModuleDerived X Z)).map
                (Prod.mkHom ((Inclusion.derivedAdjunction X Z).counit.app U) (𝟙 V))))) ≫
        (RΓ(X)).map
          (P.map ((Intrinsic.Support.tensorNatTrans X Z).app (K, M)) ≫
            P.map ((Intrinsic.SectionsWithSupport.derived X Z).map
              (canonicalTensorAmbientIso X K M).inv) ≫
            (legacyPushforwardToIntrinsicIso (X := X) Z
              ((SectionsWithSupport.derived X Z).obj (K ⊗ᴸ M))).inv)) ≫
        (ambientComparisonIso X Z).inv.app (K ⊗ᴸ M) := rfl

end Canonical

/-- Forget support in the second input of the global-sections pairing. -/
@[stacks 0G76 "forget support in a global-sections input pair"]
noncomputable def pairForget (Z : TopologicalSpace.Closeds X) :
    Functor.prod (RΓ(X)) (RΓₛ[Z]) ⟶ Functor.prod (RΓ(X)) (RΓ(X)) :=
  NatTrans.prod (𝟙 (RΓ(X))) (forgetDerived X Z)

/-- An object-level supported cup-product realization.  The natural family owner is
`SupportedCupProduct`; this bridge is useful once `K` and `M` have been fixed. -/
@[stacks 0G76 "supported cup-product model"]
structure CupProductModel (Z : TopologicalSpace.Closeds X)
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) where
  /-- The cup-product morphism with support in `Z`. -/
  map :
    globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
      (RΓₛ[Z]).obj (K ⊗ᴸ M)
  /-- The same source map written in the iterated ambient global-sections model. -/
  ambientMap :
    globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
      (ambientModel X Z).obj (K ⊗ᴸ M)
  /-- The supported map is realized by the canonical ambient comparison. -/
  realizes :
    map ≫ (ambientComparison X Z).app (K ⊗ᴸ M) = ambientMap

/-- A natural supported cup-product family together with its ambient realization and ordinary
global cup product.  The morphism fields are concrete natural transformations; the remaining
fields are the realization and forget-support compatibility propositions. -/
@[stacks 0G76 "supported cup-product family"]
structure SupportedCupProduct (Z : TopologicalSpace.Closeds X) where
  /-- The supported cup-product natural transformation. -/
  map :
    Functor.prod (RΓ(X)) (RΓₛ[Z]) ⋙ globalSectionsFunctor X ⟶
      ModuleDerived.Tensor.functor X ⋙ (RΓₛ[Z])
  /-- The same family in the ambient iterated global-sections model. -/
  ambientMap :
    Functor.prod (RΓ(X)) (RΓₛ[Z]) ⋙ globalSectionsFunctor X ⟶
      ModuleDerived.Tensor.functor X ⋙ ambientModel X Z
  /-- The supported family is realized by the canonical ambient comparison. -/
  realizes :
    map ≫ Functor.whiskerLeft
      (ModuleDerived.Tensor.functor X)
      (ambientComparison X Z) = ambientMap
  /-- The ordinary global cup-product natural transformation. -/
  globalMap :
    Functor.prod (RΓ(X)) (RΓ(X)) ⋙ globalSectionsFunctor X ⟶
      ModuleDerived.Tensor.functor X ⋙ (RΓ(X))
  /-- The ambient model and ordinary cup products commute with forgetting support. -/
  forget_comm :
    ambientMap ≫ Functor.whiskerLeft
        (ModuleDerived.Tensor.functor X) (ambientForget X Z) =
      Functor.whiskerRight (pairForget Z) (globalSectionsFunctor X) ≫ globalMap

/-- Build a supported cup-product family from its natural transformations and compatibility laws. -/
@[stacks 0G76 "supported cup-product family constructor"]
def SupportedCupProduct.ofMaps
    (map :
      Functor.prod (RΓ(X)) (RΓₛ[Z]) ⋙ globalSectionsFunctor X ⟶
        ModuleDerived.Tensor.functor X ⋙ (RΓₛ[Z]))
    (ambientMap :
      Functor.prod (RΓ(X)) (RΓₛ[Z]) ⋙ globalSectionsFunctor X ⟶
        ModuleDerived.Tensor.functor X ⋙ ambientModel X Z)
    (hrealizes :
      map ≫ Functor.whiskerLeft
        (ModuleDerived.Tensor.functor X)
        (ambientComparison X Z) = ambientMap)
    (globalMap :
      Functor.prod (RΓ(X)) (RΓ(X)) ⋙ globalSectionsFunctor X ⟶
        ModuleDerived.Tensor.functor X ⋙ (RΓ(X)))
    (hforget :
      ambientMap ≫ Functor.whiskerLeft
          (ModuleDerived.Tensor.functor X) (ambientForget X Z) =
        Functor.whiskerRight (pairForget Z) (globalSectionsFunctor X) ≫ globalMap) :
    SupportedCupProduct Z :=
  { map := map
    ambientMap := ambientMap
    realizes := hrealizes
    globalMap := globalMap
    forget_comm := hforget }

section CanonicalOwner

variable (Z : TopologicalSpace.Closeds X)
variable [(Opens.grothendieckTopology (TopCat.of Z)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]
variable [ModuleDerived.KFlat.HomotopyTensorDescends X]
variable [ModuleDerived.KFlat.TensorDescends X]
variable [ModuleDerived.KFlat.IsLocalization X]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (ringedSpace X Z)]
variable [ModuleDerived.KFlat.TensorDescends (ringedSpace X Z)]
variable [ModuleDerived.KFlat.IsLocalization (ringedSpace X Z)]
variable [Functor.Monoidal (RingedSpace.modulePullbackDerived (inclusionHom X Z))]

/-- The canonical supported family is realized by the named ambient comparison isomorphism. -/
theorem canonicalSupportedCup_realizes :
    canonicalSupportedCup (X := X) Z ≫ Functor.whiskerLeft
        (ModuleDerived.Tensor.functor X) (ambientComparison X Z) =
      canonicalSupportedCupAmbient (X := X) Z := by
  change (canonicalSupportedCupAmbient (X := X) Z ≫
      Functor.whiskerLeft (ModuleDerived.Tensor.functor X)
        (ambientComparisonIso X Z).inv) ≫
      Functor.whiskerLeft (ModuleDerived.Tensor.functor X)
        (ambientComparisonIso X Z).hom = _
  rw [Category.assoc, ← Functor.whiskerLeft_comp, Iso.inv_hom_id,
    Functor.whiskerLeft_id', Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
omit [ModuleDerived.Tensor.Has X]
    [ModuleDerived.KFlat.HomotopyTensorDescends X]
    [ModuleDerived.KFlat.TensorDescends X]
    [ModuleDerived.KFlat.IsLocalization X]
    [ModuleDerived.KFlat.HomotopyTensorDescends (ringedSpace X Z)]
    [ModuleDerived.KFlat.TensorDescends (ringedSpace X Z)]
    [ModuleDerived.KFlat.IsLocalization (ringedSpace X Z)]
    [Functor.Monoidal (RingedSpace.modulePullbackDerived (inclusionHom X Z))] in
/-- The presentation comparison identifies the legacy support counit with the intrinsic
support counit.  This is a comparison of adjunctions, independent of cup products. -/
theorem legacyPushforwardToIntrinsicIso_comp_supportCounit
    (N : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    (legacyPushforwardToIntrinsicIso (X := X) Z
        ((SectionsWithSupport.derived X Z).obj N)).hom ≫
      (Intrinsic.Derived.pushforwardAdjunction X Z).counit.app N =
    (Derived.adjunction X Z).counit.app N := by
  let S := (SectionsWithSupport.derived X Z).obj N
  let E := moduleDerivedEquivalence X Z
  let P := Pushforward.derived X Z
  let c := Intrinsic.Pushforward.comparison X Z
  simp only [Intrinsic.Derived.pushforwardAdjunction, Adjunction.ofNatIsoLeft,
    NatTrans.comp_app, Functor.whiskerLeft_app, Intrinsic.Derived.adjunction,
    Adjunction.comp_counit_app]
  change (P.map (E.counitIso.inv.app S) ≫ c.hom.app (E.inverse.obj S)) ≫
      (c.inv.app (E.inverse.obj S) ≫
        (P.map (E.counitIso.hom.app S) ≫ (Derived.adjunction X Z).counit.app N)) =
    (Derived.adjunction X Z).counit.app N
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app]
  erw [P.map_id, Category.id_comp]

/-- Restriction followed by the pushforward tensorator and the projection-formula support
map is tensoring with the support counit.  The two tensor comparisons are the specified S2
comparisons; this equation takes place before applying global sections or any cup product. -/
theorem canonicalTensorAmbientIso_restriction_projectionFormula
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    let P := RingedSpace.moduleDerivedPushforward (inclusionHom X Z)
    let U := (Intrinsic.Pullback.derived X Z).obj K
    let V := (Intrinsic.SectionsWithSupport.derived X Z).obj M
    (ModuleDerived.Tensor.functor X).map
        (Prod.mkHom ((Inclusion.derivedAdjunction X Z).unit.app K) (𝟙 (P.obj V))) ≫
      (canonicalTensorAmbientIso X (P.obj U) (P.obj V)).hom ≫
      (Inclusion.derivedAdjunction X Z).projectionFormulaMate (P.obj U) V ≫
      P.map ((MonoidalCategory.tensor (IntrinsicModuleDerived X Z)).map
        (Prod.mkHom ((Inclusion.derivedAdjunction X Z).counit.app U) (𝟙 V))) ≫
      Intrinsic.Support.tensorPush X Z K M ≫
      (canonicalTensorAmbientIso X K M).inv =
    (ModuleDerived.Tensor.functor X).map
      (Prod.mkHom (𝟙 K) ((Intrinsic.Derived.pushforwardAdjunction X Z).counit.app M)) :=
  sorry

set_option backward.isDefEq.respectTransparency false in
/-- Transporting the supported tensor map to the ambient category and forgetting support
recovers the 0G75 pushforward map. -/
theorem canonicalSupportedTensorMap_comp_counit
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    canonicalSupportedTensorMap (X := X) Z K M ≫
        (Derived.adjunction X Z).counit.app (K ⊗ᴸ M) =
      Intrinsic.Support.tensorPush X Z K M ≫
        (canonicalTensorAmbientIso X K M).inv := by
  let P := RingedSpace.moduleDerivedPushforward (inclusionHom X Z)
  let H := Intrinsic.SectionsWithSupport.derived X Z
  let ε := (Intrinsic.Derived.pushforwardAdjunction X Z).counit
  have hε := legacyPushforwardToIntrinsicIso_comp_supportCounit (X := X) Z (K ⊗ᴸ M)
  have hn : P.map (H.map (canonicalTensorAmbientIso X K M).inv) ≫
      ε.app (K ⊗ᴸ M) =
      ε.app (MonoidalCategoryStruct.tensorObj K M) ≫
        (canonicalTensorAmbientIso X K M).inv :=
    ε.naturality (canonicalTensorAmbientIso X K M).inv
  dsimp only [canonicalSupportedTensorMap]
  rw [Category.assoc, Category.assoc, ← hε]
  simp only [Iso.inv_hom_id_assoc]
  erw [hn, ← Category.assoc, Intrinsic.Support.tensor_comp_counit]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Forget-support compatibility of the canonical composite, obtained from the support
counit, restriction/projection-formula compatibility and ordinary cup-product naturality. -/
theorem canonicalSupportedCup_forget_comm :
    canonicalSupportedCupAmbient (X := X) Z ≫
        Functor.whiskerLeft (ModuleDerived.Tensor.functor X) (ambientForget X Z) =
      Functor.whiskerRight (pairForget Z) (globalSectionsFunctor X) ≫
        ModuleDerived.Tensor.globalSectionsCupProduct X := by
  ext ⟨K, M⟩
  let P := RingedSpace.moduleDerivedPushforward (inclusionHom X Z)
  let U := (Intrinsic.Pullback.derived X Z).obj K
  let V := (Intrinsic.SectionsWithSupport.derived X Z).obj M
  let R := RΓ(X)
  let a := (ambientComparison X Z).app M ≫
    R.map (legacyPushforwardToIntrinsicIso (X := X) Z
      ((SectionsWithSupport.derived X Z).obj M)).hom
  let t := (canonicalTensorAmbientIso X (P.obj U) (P.obj V)).hom ≫
    (Inclusion.derivedAdjunction X Z).projectionFormulaMate (P.obj U) V ≫
    P.map ((MonoidalCategory.tensor (IntrinsicModuleDerived X Z)).map
      (Prod.mkHom ((Inclusion.derivedAdjunction X Z).counit.app U) (𝟙 V)))
  have hunit := ModuleDerived.Tensor.globalSectionsCupProductApp_naturality X
    ((Inclusion.derivedAdjunction X Z).unit.app K) (𝟙 (P.obj V))
  have hcounit := ModuleDerived.Tensor.globalSectionsCupProductApp_naturality X
    (𝟙 K) ((Intrinsic.Derived.pushforwardAdjunction X Z).counit.app M)
  have hforget : a ≫ R.map
      ((Intrinsic.Derived.pushforwardAdjunction X Z).counit.app M) =
      (forgetDerived X Z).app M := by
    dsimp only [a]
    rw [Category.assoc, ← Functor.map_comp,
      legacyPushforwardToIntrinsicIso_comp_supportCounit, forgetDerived_eq]
    simp only [ambientForget, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.whiskerRight_app, Category.id_comp]
    rfl
  simp only [ambientForget, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp]
  change (globalSectionsMap X (R.map ((Inclusion.derivedAdjunction X Z).unit.app K)) a ≫
      (globalSectionsCupProductApp X (P.obj U) (P.obj V) ≫ R.map t) ≫
      R.map (canonicalSupportedTensorMap (X := X) Z K M)) ≫
      R.map ((Derived.adjunction X Z).counit.app (K ⊗ᴸ M)) =
    globalSectionsMap X (𝟙 (R.obj K)) ((forgetDerived X Z).app M) ≫
      globalSectionsCupProductApp X K M
  simp only [Category.assoc]
  rw [← Functor.map_comp, canonicalSupportedTensorMap_comp_counit]
  have hpair : globalSectionsMap X
      (R.map ((Inclusion.derivedAdjunction X Z).unit.app K)) a =
      globalSectionsMap X (𝟙 (R.obj K)) a ≫
        globalSectionsMap X (R.map ((Inclusion.derivedAdjunction X Z).unit.app K))
          (𝟙 (R.obj (P.obj V))) := by
    erw [← globalSectionsMap_comp, Category.id_comp, Category.comp_id]
  rw [hpair]
  simp only [Category.assoc]
  erw [CategoryTheory.Functor.map_id] at hunit hcounit
  slice_lhs 2 3 => erw [hunit]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  dsimp only [t]
  simp only [Category.assoc]
  erw [canonicalTensorAmbientIso_restriction_projectionFormula, ← hcounit]
  rw [← Category.assoc, ← globalSectionsMap_comp]
  erw [Category.id_comp, hforget]
  rfl

/-- The canonical `SupportedCupProduct` owner for 0G76. -/
noncomputable def canonicalSupportedCupProduct : SupportedCupProduct (X := X) Z :=
  { map := canonicalSupportedCup (X := X) Z
    ambientMap := canonicalSupportedCupAmbient (X := X) Z
    realizes := canonicalSupportedCup_realizes (X := X) Z
    globalMap := ModuleDerived.Tensor.globalSectionsCupProduct X
    forget_comm := canonicalSupportedCup_forget_comm (X := X) Z }

/-- The canonical family stores exactly the 0G76 natural transformation. -/
@[simp]
theorem canonicalSupportedCupProduct_map :
    (canonicalSupportedCupProduct (X := X) Z).map =
      canonicalSupportedCup (X := X) Z := rfl

end CanonicalOwner

/-- Build the supported component of a family from its ambient realization and an explicitly
supplied comparison isomorphism.  Keeping the isomorphism as data prevents a deferred `IsIso`
proof from selecting the public cup-product morphism. -/
@[stacks 0G76 "supported cup-product family from ambient maps"]
noncomputable def SupportedCupProduct.ofAmbient
    (e : derived X Z ≅ ambientModel X Z)
    (he : e.hom = ambientComparison X Z)
    (ambientMap :
      Functor.prod (RΓ(X)) (RΓₛ[Z]) ⋙ globalSectionsFunctor X ⟶
        ModuleDerived.Tensor.functor X ⋙ ambientModel X Z)
    (globalMap :
      Functor.prod (RΓ(X)) (RΓ(X)) ⋙ globalSectionsFunctor X ⟶
        ModuleDerived.Tensor.functor X ⋙ (RΓ(X)))
    (hforget :
      ambientMap ≫ Functor.whiskerLeft
          (ModuleDerived.Tensor.functor X) (ambientForget X Z) =
        Functor.whiskerRight (pairForget Z) (globalSectionsFunctor X) ≫ globalMap) :
    SupportedCupProduct Z :=
  { map := ambientMap ≫ Functor.whiskerLeft
      (ModuleDerived.Tensor.functor X)
      e.inv
    ambientMap := ambientMap
    realizes := by
      change (ambientMap ≫ Functor.whiskerLeft
          (ModuleDerived.Tensor.functor X) e.inv) ≫
        Functor.whiskerLeft
          (ModuleDerived.Tensor.functor X) (ambientComparison X Z) = _
      rw [Category.assoc, ← he, ← Functor.whiskerLeft_comp,
        Iso.inv_hom_id, Functor.whiskerLeft_id', Category.comp_id]
    globalMap := globalMap
    forget_comm := hforget }

/-- The supported natural transformation selected by `SupportedCupProduct.ofAmbient`. -/
@[stacks 0G76 "supported cup-product family ambient-map specification"]
theorem SupportedCupProduct.ofAmbient_map
    (e : derived X Z ≅ ambientModel X Z)
    (he : e.hom = ambientComparison X Z)
    (ambientMap :
      Functor.prod (RΓ(X)) (RΓₛ[Z]) ⋙ globalSectionsFunctor X ⟶
        ModuleDerived.Tensor.functor X ⋙ ambientModel X Z)
    (globalMap :
      Functor.prod (RΓ(X)) (RΓ(X)) ⋙ globalSectionsFunctor X ⟶
        ModuleDerived.Tensor.functor X ⋙ (RΓ(X)))
    (hforget :
      ambientMap ≫ Functor.whiskerLeft
          (ModuleDerived.Tensor.functor X) (ambientForget X Z) =
        Functor.whiskerRight (pairForget Z) (globalSectionsFunctor X) ≫ globalMap) :
    (SupportedCupProduct.ofAmbient e he ambientMap globalMap hforget).map =
      ambientMap ≫ Functor.whiskerLeft
        (ModuleDerived.Tensor.functor X)
        e.inv := rfl

/-- The component realization equation of a supported cup-product family. -/
@[stacks 0G76 "supported cup-product family realization component"]
theorem SupportedCupProduct.realizes_app
    (P : SupportedCupProduct Z) (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    P.map.app (K, M) ≫ (ambientComparison X Z).app
      ((ModuleDerived.Tensor.functor X).obj (K, M)) =
      P.ambientMap.app (K, M) :=
  NatTrans.congr_app P.realizes (K, M)

/-- Forget a supported cup-product family to the object-level realization used by local bridges. -/
@[stacks 0G76 "supported cup-product family object model"]
def SupportedCupProduct.model
    (P : SupportedCupProduct Z)
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    CupProductModel Z K M :=
  { map := P.map.app (K, M)
    ambientMap := P.ambientMap.app (K, M)
    realizes := P.realizes_app K M }

section CanonicalModel

variable (Z : TopologicalSpace.Closeds X)
variable [(Opens.grothendieckTopology (TopCat.of Z)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]
variable [ModuleDerived.KFlat.HomotopyTensorDescends X]
variable [ModuleDerived.KFlat.TensorDescends X]
variable [ModuleDerived.KFlat.IsLocalization X]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (ringedSpace X Z)]
variable [ModuleDerived.KFlat.TensorDescends (ringedSpace X Z)]
variable [ModuleDerived.KFlat.IsLocalization (ringedSpace X Z)]
variable [Functor.Monoidal (RingedSpace.modulePullbackDerived (inclusionHom X Z))]

/-- The canonical object-level `CupProductModel` obtained from the 0G76 family. -/
def canonicalCupProductModel
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) : CupProductModel Z K M :=
  (canonicalSupportedCupProduct (X := X) Z).model K M

/-- The canonical object model uses the component of the canonical supported cup product. -/
@[simp]
theorem canonicalCupProductModel_map
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    (canonicalCupProductModel (X := X) Z K M).map =
      (canonicalSupportedCup (X := X) Z).app (K, M) := rfl

end CanonicalModel

/-- Build a supported cup-product model from its two maps and the ambient realization equation. -/
@[stacks 0G76 "supported cup-product model constructor"]
def CupProductModel.ofMaps
    (map :
      globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
        (RΓₛ[Z]).obj (K ⊗ᴸ M))
    (ambientMap :
      globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
        (ambientModel X Z).obj (K ⊗ᴸ M))
    (hrealizes : map ≫ (ambientComparison X Z).app (K ⊗ᴸ M) = ambientMap) :
    CupProductModel Z K M :=
  { map := map, ambientMap := ambientMap, realizes := hrealizes }

/-- Build an object-level supported cup-product model from its ambient map and an explicit
comparison isomorphism. -/
@[stacks 0G76 "supported cup-product model from ambient map"]
noncomputable def CupProductModel.ofAmbient
    (e : derived X Z ≅ ambientModel X Z)
    (he : e.hom = ambientComparison X Z)
    (ambientMap :
      globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
        (ambientModel X Z).obj (K ⊗ᴸ M)) :
    CupProductModel Z K M :=
  { map := ambientMap ≫ e.inv.app (K ⊗ᴸ M)
    ambientMap := ambientMap
    realizes := by
      change (ambientMap ≫ e.inv.app (K ⊗ᴸ M)) ≫
        (ambientComparison X Z).app (K ⊗ᴸ M) = _
      rw [← he]
      simp [Category.assoc] }

/-- The supported map selected by `CupProductModel.ofAmbient`. -/
@[stacks 0G76 "supported cup-product model ambient-map specification"]
theorem CupProductModel.ofAmbient_map
    (e : derived X Z ≅ ambientModel X Z)
    (he : e.hom = ambientComparison X Z)
    (ambientMap :
      globalSectionsObj X ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ⟶
        (ambientModel X Z).obj (K ⊗ᴸ M)) :
    (CupProductModel.ofAmbient e he ambientMap).map =
      ambientMap ≫ e.inv.app (K ⊗ᴸ M) := rfl

/-- The ambient realization of a supported cup product satisfies the forget-support square. -/
@[stacks 0G76 "supported cup-product forget-support square condition"]
def forgetCommSq
    (P : CupProductModel Z K M)
    (global :
      globalSectionsObj X ((RΓ(X)).obj K) ((RΓ(X)).obj M) ⟶
        (RΓ(X)).obj (K ⊗ᴸ M)) : Prop :=
  CommSq P.ambientMap
    (globalSectionsMap X (𝟙 ((RΓ(X)).obj K)) ((forgetDerived X Z).app M))
    ((ambientForget X Z).app (K ⊗ᴸ M))
    global

/-- The model-side forget-support square of a family, viewed through its object-level bridge. -/
@[stacks 0G76 "supported cup-product family model square"]
theorem SupportedCupProduct.forget_spec
    (P : SupportedCupProduct Z) (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    forgetCommSq (P.model K M) (P.globalMap.app (K, M)) := by
  constructor
  exact NatTrans.congr_app P.forget_comm (K, M)

set_option backward.isDefEq.respectTransparency false in
/-- The derived supported cup product commutes with forgetting support.  This is the
family-level square from which degreewise cohomology statements are obtained. -/
@[stacks 0G76 "supported derived cup-product commuting square"]
theorem SupportedCupProduct.derivedCommSq
    (P : SupportedCupProduct Z)
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    CommSq
      (P.map.app (K, M))
      (globalSectionsMap X (𝟙 ((RΓ(X)).obj K)) ((forgetDerived X Z).app M))
      ((forgetDerived X Z).app (K ⊗ᴸ M))
      (P.globalMap.app (K, M)) := by
  constructor
  change P.map.app (K, M) ≫ (forgetDerived X Z).app (K ⊗ᴸ M) =
    globalSectionsMap X (𝟙 ((RΓ(X)).obj K)) ((forgetDerived X Z).app M) ≫
      P.globalMap.app (K, M)
  have hf := NatTrans.congr_app (forgetDerived_eq X Z) (K ⊗ᴸ M)
  change (forgetDerived X Z).app (K ⊗ᴸ M) =
    (ambientComparison X Z).app (K ⊗ᴸ M) ≫
      (ambientForget X Z).app (K ⊗ᴸ M) at hf
  erw [hf, ← Category.assoc, P.realizes_app]
  exact NatTrans.congr_app P.forget_comm (K, M)

/-- A supported cup-product family transports an ordinary graded cohomology-product square through
forgetting support.  The generic graded pairing transports `derivedCommSq` to cohomology. -/
@[stacks 0G77 "supported cohomology product commuting square"]
theorem SupportedCupProduct.cohomologyCommSq
    (P : SupportedCupProduct Z)
    (product :
      CohomologyProduct
        (fun n : ℤ => globalSectionsHomology X n)
        (globalSectionsFunctor X)
        (MonoidalCategory.tensor (ModuleCat (globalSectionsRing X))))
    (i j : ℤ) (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    CommSq
      (product.map i j ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) (P.map.app (K, M)))
      ((MonoidalCategory.tensor (ModuleCat (globalSectionsRing X))).map
        (Prod.mkHom
          (𝟙 ((globalSectionsHomology X i).obj ((RΓ(X)).obj K)))
          ((globalSectionsHomology X j).map ((forgetDerived X Z).app M))))
      ((globalSectionsHomology X (i + j)).map
        ((forgetDerived X Z).app (K ⊗ᴸ M)))
      (product.map i j ((RΓ(X)).obj K) ((RΓ(X)).obj M)
        (P.globalMap.app (K, M))) := by
  exact product.map_commSq_right i j ((forgetDerived X Z).app M)
    (P.map.app (K, M)) (P.globalMap.app (K, M))
    ((forgetDerived X Z).app (K ⊗ᴸ M)) (P.derivedCommSq K M)

/-- The supported cohomology square for the standard K-flat pairing over the global-sections
ring.  This generic family version is specialized to the canonical geometric family below.
No arbitrary cohomology product is required. -/
@[stacks 0G77 "standard supported cohomology product commuting square"]
theorem SupportedCupProduct.standardCohomologyCommSq
    (P : SupportedCupProduct Z)
    (i j : ℤ) (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    CommSq
      ((ModuleCat.DerivedCohomologyProduct.standard (R := globalSectionsRing X)).map
        i j ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) (P.map.app (K, M)))
      ((MonoidalCategory.tensor (ModuleCat (globalSectionsRing X))).map
        (Prod.mkHom
          (𝟙 ((globalSectionsHomology X i).obj ((RΓ(X)).obj K)))
          ((globalSectionsHomology X j).map ((forgetDerived X Z).app M))))
      ((globalSectionsHomology X (i + j)).map
        ((forgetDerived X Z).app (K ⊗ᴸ M)))
      ((ModuleCat.DerivedCohomologyProduct.standard (R := globalSectionsRing X)).map
        i j ((RΓ(X)).obj K) ((RΓ(X)).obj M) (P.globalMap.app (K, M))) := by
  exact P.cohomologyCommSq ModuleCat.DerivedCohomologyProduct.standard i j K M

section CanonicalSquares

variable (Z : TopologicalSpace.Closeds X)
variable [(Opens.grothendieckTopology (TopCat.of Z)).PreservesSheafification
  (forget₂ CommRingCat RingCat.{u})]
variable [ModuleDerived.KFlat.HomotopyTensorDescends X]
variable [ModuleDerived.KFlat.TensorDescends X]
variable [ModuleDerived.KFlat.IsLocalization X]
variable [ModuleDerived.KFlat.HomotopyTensorDescends (ringedSpace X Z)]
variable [ModuleDerived.KFlat.TensorDescends (ringedSpace X Z)]
variable [ModuleDerived.KFlat.IsLocalization (ringedSpace X Z)]
variable [Functor.Monoidal (RingedSpace.modulePullbackDerived (inclusionHom X Z))]

/-- The derived forget-support square for the specified canonical 0G76 family. -/
theorem canonicalSupportedCupProduct_derivedCommSq
    (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    CommSq
      ((canonicalSupportedCupProduct (X := X) Z).map.app (K, M))
      (globalSectionsMap X (𝟙 ((RΓ(X)).obj K)) ((forgetDerived X Z).app M))
      ((forgetDerived X Z).app (K ⊗ᴸ M))
      ((canonicalSupportedCupProduct (X := X) Z).globalMap.app (K, M)) := by
  exact (canonicalSupportedCupProduct (X := X) Z).derivedCommSq K M

/-- The 0G77 square for the canonical supported cup product and the standard K-flat
cohomology pairing; no supported family or cohomology pairing is supplied by the caller. -/
@[stacks 0G77 "canonical supported cohomology product commuting square"]
theorem canonicalSupportedCupProduct_standardCohomologyCommSq
    (i j : ℤ) (K M : AlgebraicGeometry.RingedSpace.ModuleDerived X) :
    CommSq
      ((ModuleCat.DerivedCohomologyProduct.standard (R := globalSectionsRing X)).map
        i j ((RΓ(X)).obj K) ((RΓₛ[Z]).obj M) ((canonicalSupportedCupProduct (X := X) Z).map.app (K, M)))
      ((MonoidalCategory.tensor (ModuleCat (globalSectionsRing X))).map
        (Prod.mkHom
          (𝟙 ((globalSectionsHomology X i).obj ((RΓ(X)).obj K)))
          ((globalSectionsHomology X j).map ((forgetDerived X Z).app M))))
      ((globalSectionsHomology X (i + j)).map
        ((forgetDerived X Z).app (K ⊗ᴸ M)))
      ((ModuleCat.DerivedCohomologyProduct.standard (R := globalSectionsRing X)).map
        i j ((RΓ(X)).obj K) ((RΓ(X)).obj M) ((canonicalSupportedCupProduct (X := X) Z).globalMap.app (K, M))) := by
  exact (canonicalSupportedCupProduct (X := X) Z).standardCohomologyCommSq i j K M

end CanonicalSquares

set_option backward.isDefEq.respectTransparency false in
/-- A realized supported cup product induces the derived forget-support square. -/
@[stacks 0G76 "supported cup-product forget-support square"]
theorem map_commSq_of_forget
    (P : CupProductModel Z K M)
    (global :
      globalSectionsObj X ((RΓ(X)).obj K) ((RΓ(X)).obj M) ⟶
        (RΓ(X)).obj (K ⊗ᴸ M))
    (hglobal : forgetCommSq P global) :
    CommSq P.map
      (globalSectionsMap X (𝟙 ((RΓ(X)).obj K)) ((forgetDerived X Z).app M))
      ((forgetDerived X Z).app (K ⊗ᴸ M))
      global := by
  constructor
  change P.map ≫ (forgetDerived X Z).app (K ⊗ᴸ M) =
    globalSectionsMap X (𝟙 ((RΓ(X)).obj K)) ((forgetDerived X Z).app M) ≫
      global
  have hf := NatTrans.congr_app (forgetDerived_eq X Z) (K ⊗ᴸ M)
  change (forgetDerived X Z).app (K ⊗ᴸ M) =
    (ambientComparison X Z).app (K ⊗ᴸ M) ≫
      (ambientForget X Z).app (K ⊗ᴸ M) at hf
  erw [hf, ← Category.assoc, P.realizes]
  exact hglobal.w

end AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport
