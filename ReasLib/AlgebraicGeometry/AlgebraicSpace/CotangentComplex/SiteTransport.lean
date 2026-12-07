module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CotangentComplex.Transitivity
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.CotangentComplex
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Sheafification.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex.UniverseLift
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientEquivalence

/-! # Reindexing algebraic-space cotangent complexes on an enlarged étale site -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open HomologicalComplex ComplexShape
open SheafOfModules.RingedSite
open scoped Simplicial

set_option backward.privateInPublic true

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Cotangent.SiteTransport

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- The topology on the enlarged small étale site induced by the forgetful equivalence. -/
abbrev siteTopology : GrothendieckTopology (AsSmall.{u + 1} (smallEtaleSite X)) :=
  (AsSmall.down.{u, u + 1, u + 1}).inducedTopology (smallEtaleTopology X)

/-- The forgetful functor of the enlarged site is an equivalence. -/
instance down_isEquivalence :
    (AsSmall.down.{u, u + 1, u + 1} (C := smallEtaleSite X)).IsEquivalence :=
  inferInstanceAs ((AsSmall.equiv.{u, u + 1, u + 1}
    (C := smallEtaleSite X)).inverse.IsEquivalence)

/-- The enlarged site is a dense presentation of the native étale site. -/
instance down_isDenseSubsite :
    (AsSmall.equiv.{u, u + 1, u + 1} (C := smallEtaleSite X)).inverse.IsDenseSubsite
      (siteTopology X) (smallEtaleTopology X) := by
  change (AsSmall.down.{u, u + 1, u + 1}).IsDenseSubsite
    ((AsSmall.down.{u, u + 1, u + 1}).inducedTopology (smallEtaleTopology X))
    (smallEtaleTopology X)
  infer_instance

/-- The inverse equivalence is continuous for the induced topology. -/
instance down_isContinuous :
    (AsSmall.equiv.{u, u + 1, u + 1} (C := smallEtaleSite X)).symm.functor.IsContinuous
      (siteTopology X) (smallEtaleTopology X) :=
  inferInstanceAs ((AsSmall.equiv.{u, u + 1, u + 1}
    (C := smallEtaleSite X)).inverse.IsContinuous (siteTopology X) (smallEtaleTopology X))

/-- The forward equivalence is continuous for the induced topology. -/
instance up_isContinuous :
    (AsSmall.equiv.{u, u + 1, u + 1} (C := smallEtaleSite X)).symm.inverse.IsContinuous
      (smallEtaleTopology X) (siteTopology X) :=
  inferInstanceAs ((AsSmall.equiv.{u, u + 1, u + 1}
    (C := smallEtaleSite X)).functor.IsContinuous (smallEtaleTopology X) (siteTopology X))

/-- Reindexing commutative-ring sheaves on the enlarged étale site preserves coefficients. -/
def ringReindex : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1} ⥤
    Sheaf (siteTopology X) CommRingCat.{u + 1} :=
  ((AsSmall.equiv.{u, u + 1, u + 1} :
    smallEtaleSite X ≌ AsSmall.{u + 1} (smallEtaleSite X)).sheafCongr
    (smallEtaleTopology X) (siteTopology X) CommRingCat.{u + 1}).functor

/-- Reindexing module sheaves along the enlarged étale-site equivalence. -/
def moduleEquivalence (B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) :
    SheafOfModules.{u + 1} (ringOf B) ≌
      SheafOfModules.{u + 1}
        (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X) ((ringReindex X).obj B)) :=
  SheafOfModules.CoefficientEquivalence.equivalence
    (AsSmall.equiv.{u, u + 1, u + 1} :
      smallEtaleSite X ≌ AsSmall.{u + 1} (smallEtaleSite X)).symm
    (ObjectProperty.isoMk _ (Iso.refl _))

/-- Reindexing module morphisms is additive. -/
instance moduleEquivalence_additive (B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) :
    (moduleEquivalence X B).functor.Additive where
  map_add := by intros; rfl

/-- Evaluation sends each enlarged-site generator to the native generator of the same section. -/
private def freeCompare (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) :
    CategoryTheory.Sheaf.FreeAlgebra.Presentation.obj ((ringReindex X).obj A)
        ((Under.post (ringReindex X)).obj B) ⟶
      (Under.post (ringReindex X)).obj (CategoryTheory.Sheaf.FreeAlgebra.Presentation.obj A B) :=
  CategoryTheory.Sheaf.FreeAlgebra.evaluation
    ((Under.post (ringReindex X)).obj (CategoryTheory.Sheaf.FreeAlgebra.Presentation.obj A B)) _
    (ObjectProperty.homMk
      ((AsSmall.down.{u, u + 1, u + 1}).op.whiskerLeft
        (CategoryTheory.Sheaf.FreeAlgebra.Presentation.generator A B).hom))

/-- Reindexing identifies the free algebra on the unchanged section generators. -/
private theorem freeCompare_isIso (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) : IsIso (freeCompare X A B) := sorry

/-- The enlarged free-algebra comonad endofunctor. -/
private abbrev enlargedFree (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) :=
  (SheafOfModules.RingedSite.CotangentComplex.freeForgetAdjunction
    ((ringReindex X).obj A)).toComonad.toFunctor

/-- Iterated free-algebra comparison starts at the identity and evaluates unchanged generators. -/
private def resolutionIter (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) : (k : ℕ) →
    ((Endofunctor.iterate (enlargedFree X A) k).obj ((Under.post (ringReindex X)).obj B) ⟶
      (Under.post (ringReindex X)).obj ((Endofunctor.iterate (freeForgetEndo A) k).obj B)) :=
  Nat.rec (𝟙 _) (fun k cmp ↦
    (enlargedFree X A).map cmp ≫
      freeCompare X A ((Endofunctor.iterate (freeForgetEndo A) k).obj B))

/-- Standard-resolution terms compare by the recursively evaluated free generators. -/
private def resolutionCompare (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ) :
    SheafOfModules.RingedSite.CotangentComplex.standardTerm ((ringReindex X).obj A)
        ((Under.post (ringReindex X)).obj B) n ⟶
      (Under.post (ringReindex X)).obj (standardTerm A B n) :=
  eqToHom (Comonad.simplicialResolution.eval.degree
    (SheafOfModules.RingedSite.CotangentComplex.freeForgetAdjunction
      ((ringReindex X).obj A)).toComonad ((Under.post (ringReindex X)).obj B) n.unop.len) ≫
    resolutionIter X A B (n.unop.len + 1)

/-- Resolution comparison preserves augmentations and every simplicial operator. -/
private theorem resolutionCompare_laws
    (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) (B : Under A) :
    (∀ n, (resolutionCompare X A B n).right ≫
      (ringReindex X).map (standardAugmentation A B n) =
        SheafOfModules.RingedSite.CotangentComplex.standardAugmentation
          ((ringReindex X).obj A) ((Under.post (ringReindex X)).obj B) n) ∧
    (∀ {n m} (f : n ⟶ m),
      (SheafOfModules.RingedSite.CotangentComplex.standardMap
        ((ringReindex X).obj A) ((Under.post (ringReindex X)).obj B) f).right ≫
          (resolutionCompare X A B m).right =
        (resolutionCompare X A B n).right ≫ (ringReindex X).map (standardMap A B f).right) := sorry

/-- The homogeneous standard-resolution term on the enlarged site. -/
private abbrev enlargedTerm (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ) :=
  SheafOfModules.RingedSite.CotangentComplex.standardTerm ((ringReindex X).obj A)
    ((Under.post (ringReindex X)).obj B) n

/-- Native differentials reindexed on the enlarged site and restricted along resolution comparison. -/
private abbrev differentialTarget (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ) :=
  (restrictionAlong (resolutionCompare X A B n).right).obj
    ((moduleEquivalence X (standardTerm A B n).right).functor.obj
      (differentialsOn (standardTerm A B n).hom))

/-- The additive differential assignment sends `q` to the native differential of its resolution image. -/
private def differentialValue (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ)
    (V : (AsSmall.{u + 1} (smallEtaleSite X))ᵒᵖ) :
    (enlargedTerm X A B n).right.obj.obj V →+ (differentialTarget X A B n).val.obj V :=
  ((relativeDifferential.{u + 1, u, u + 1} (standardTerm A B n).hom).d
    (X := (AsSmall.down.{u, u + 1, u + 1}).op.obj V)).comp
      ((resolutionCompare X A B n).right.hom.app V).hom.toAddMonoidHom

/-- The reindexed native differential satisfies the Leibniz, restriction, and relative-base laws. -/
private theorem differentialsCompare_laws
    (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) (B : Under A)
    (n : SimplexCategoryᵒᵖ) :
    (∀ V (a b : (enlargedTerm X A B n).right.obj.obj V),
      differentialValue X A B n V (a * b) =
        a • differentialValue X A B n V b + b • differentialValue X A B n V a) ∧
    (∀ {V W} (f : V ⟶ W) (a : (enlargedTerm X A B n).right.obj.obj V),
      differentialValue X A B n W ((enlargedTerm X A B n).right.obj.map f a) =
        (differentialTarget X A B n).val.map f (differentialValue X A B n V a)) ∧
    (∀ V (a : ((ringReindex X).obj A).obj.obj V),
      differentialValue X A B n V ((enlargedTerm X A B n).hom.hom.app V a) = 0) := sorry

/-- Universal descent of the native differential composed with resolution comparison. -/
private def differentialsCompare (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ) :
    relativeDifferentials.{u + 1, u + 1, u + 1} (enlargedTerm X A B n).hom ⟶
      differentialTarget X A B n :=
  relativeDifferentialDesc.{u + 1, u + 1, u + 1} (enlargedTerm X A B n).hom
    { d := fun {V} ↦ differentialValue X A B n V
      d_mul := (differentialsCompare_laws X A B n).1 _
      d_map := (differentialsCompare_laws X A B n).2.1
      d_app := (differentialsCompare_laws X A B n).2.2 _ }

/-- The augmentation of the homogeneous enlarged resolution. -/
private abbrev enlargedAugmentation (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ) :=
  SheafOfModules.RingedSite.CotangentComplex.standardAugmentation
    ((ringReindex X).obj A) ((Under.post (ringReindex X)).obj B) n

/-- The native extension-of-scalars unit for a standard-resolution term. -/
private abbrev nativeTensorUnit (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ) :=
  (extendRestrictAdj (standardAugmentation A B n)).unit.app
    (differentialsOn (standardTerm A B n).hom)

/-- The native scalar-extension unit, reindexed and restricted through resolution comparison. -/
private def tensorUnitCompare (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ) :
    differentialTarget X A B n ⟶
      (restrictionAlong (enlargedAugmentation X A B n)).obj
        ((moduleEquivalence X B.right).functor.obj ((simplicialModule A B).obj n)) where
  val :=
    { app := fun V ↦ ModuleCat.ofHom
        (X := (differentialTarget X A B n).val.obj V)
        (Y := ((restrictionAlong (enlargedAugmentation X A B n)).obj
          ((moduleEquivalence X B.right).functor.obj ((simplicialModule A B).obj n))).val.obj V)
        { toFun := fun x ↦ (nativeTensorUnit X A B n).val.app
            ((AsSmall.down.{u, u + 1, u + 1}).op.obj V) x
          map_add' := fun x y ↦ ((nativeTensorUnit X A B n).val.app _).hom.map_add x y
          map_smul' := by
            intro r x
            have h := congrArg (fun f ↦ (f.hom.app V).hom r)
              ((resolutionCompare_laws X A B).1 n)
            have linear := ((nativeTensorUnit X A B n).val.app
              ((AsSmall.down.{u, u + 1, u + 1}).op.obj V)).hom.map_smul
                (((resolutionCompare X A B n).right.hom.app V).hom r) x
            exact linear.trans (congrArg
              (fun b : (ringOf B.right).obj.obj ((AsSmall.down.{u, u + 1, u + 1}).op.obj V) ↦
                @SMul.smul _ (((simplicialModule A B).obj n).val.obj
                  ((AsSmall.down.{u, u + 1, u + 1}).op.obj V)) inferInstance b
                    ((nativeTensorUnit X A B n).val.app _ x)) h) }
      naturality := by
        intro V W f
        ext x
        exact congrArg (fun g ↦ g.hom x)
          ((nativeTensorUnit X A B n).val.naturality
            ((AsSmall.down.{u, u + 1, u + 1}).op.map f)) }

/-- Scalar extension of the differential comparison by its genuine adjunction. -/
private def tensorCompare (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1})
    (B : Under A) (n : SimplexCategoryᵒᵖ) :
    (SheafOfModules.RingedSite.CotangentComplex.simplicialModule.{u + 1}
      ((ringReindex X).obj A) ((Under.post (ringReindex X)).obj B)).obj n ⟶
      (moduleEquivalence X B.right).functor.obj ((simplicialModule A B).obj n) :=
  ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
    (ringSheafMap.{u + 1, u + 1, u + 1} (enlargedAugmentation X A B n))).homEquiv
      (relativeDifferentials.{u + 1, u + 1, u + 1} (enlargedTerm X A B n).hom)
      ((moduleEquivalence X B.right).functor.obj ((simplicialModule A B).obj n))).symm
      (differentialsCompare X A B n ≫ tensorUnitCompare X A B n)

/-- The scalar-extended differential comparisons commute with all simplicial operators. -/
private theorem tensorCompare_naturality
    (A : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}) (B : Under A)
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) :
    (SheafOfModules.RingedSite.CotangentComplex.simplicialModule.{u + 1}
      ((ringReindex X).obj A) ((Under.post (ringReindex X)).obj B)).map f ≫
        tensorCompare X A B m =
      tensorCompare X A B n ≫ (moduleEquivalence X B.right).functor.map
        ((simplicialModule A B).map f) := sorry

/-- The native cotangent cochain complex reindexed by the module equivalence. -/
private abbrev reindexedCochain {A B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}}
    (φ : A ⟶ B) :=
  ((moduleEquivalence X B).functor.mapHomologicalComplex (up ℤ)).obj (cotangentCochainObj φ)

/-- In nonpositive degrees, cotangent comparison is scalar-extended universal differentiation. -/
private def negativeComponent {A B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}}
    (φ : A ⟶ B) (n : ℕ) :
    (SheafOfModules.RingedSite.CotangentComplex.obj ((ringReindex X).obj A)
      (Under.mk ((ringReindex X).map φ))).X (-n) ⟶ (reindexedCochain X φ).X (-n) :=
  (SheafOfModules.RingedSite.CotangentComplex.objXIso ((ringReindex X).obj A)
    (Under.mk ((ringReindex X).map φ)) n).hom ≫
      tensorCompare X A (Under.mk φ) (op ⦋n⦌) ≫
        (moduleEquivalence X B).functor.map (cotangentXIso φ n).inv

/-- Cotangent comparison uses the resolution comparison in nonpositive degrees and zero otherwise. -/
private def comparisonComponent {A B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}}
    (φ : A ⟶ B) (i : ℤ) :
    (SheafOfModules.RingedSite.CotangentComplex.obj ((ringReindex X).obj A)
      (Under.mk ((ringReindex X).map φ))).X i ⟶ (reindexedCochain X φ).X i :=
  match i with
  | Int.ofNat 0 => negativeComponent X φ 0
  | Int.ofNat (n + 1) => 0
  | Int.negSucc n => negativeComponent X φ (n + 1)

/-- Cotangent comparison commutes with the cochain differentials. -/
private theorem comparison_comm {A B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}}
    (φ : A ⟶ B) (i j : ℤ) (hij : (up ℤ).Rel i j) :
    comparisonComponent X φ i ≫ (reindexedCochain X φ).d i j =
      (SheafOfModules.RingedSite.CotangentComplex.obj ((ringReindex X).obj A)
        (Under.mk ((ringReindex X).map φ))).d i j ≫ comparisonComponent X φ j := sorry

/-- The enlarged homogeneous cotangent complex maps canonically to the reindexed native complex. -/
def comparison {A B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}} (φ : A ⟶ B) :
    SheafOfModules.RingedSite.CotangentComplex.obj ((ringReindex X).obj A)
        (Under.mk ((ringReindex X).map φ)) ⟶
      ((moduleEquivalence X B).functor.mapHomologicalComplex (up ℤ)).obj
        (cotangentCochainObj φ) where
  f := comparisonComponent X φ
  comm' := comparison_comm X φ

/-- The canonical comparison with the reindexed native cotangent complex is invertible. -/
instance comparison_isIso {A B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}}
    (φ : A ⟶ B) : IsIso (comparison X φ) := sorry

/-- Enlarging the étale site without changing coefficients identifies its cotangent complexes. -/
def iso {A B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}} (φ : A ⟶ B) :
    SheafOfModules.RingedSite.CotangentComplex.obj ((ringReindex X).obj A)
        (Under.mk ((ringReindex X).map φ)) ≅
      ((moduleEquivalence X B).functor.mapHomologicalComplex (up ℤ)).obj
        (cotangentCochainObj φ) :=
  asIso (comparison X φ)

/-- The forward map of the site transport is its canonical comparison. -/
theorem iso_hom {A B : Sheaf (smallEtaleTopology X) CommRingCat.{u + 1}} (φ : A ⟶ B) :
    (iso X φ).hom = comparison X φ := rfl

/-! ## Comparison with the small étale ringed-topos definition

Both constructions use the specified internal-ring reconstruction comparisons.  In particular,
the native structure map is identified after forgetting commutativity, before applying either
cotangent-complex transport.  Coefficients are transported by restriction of scalars, even
though the two explicit presentations have the same section carriers.
-/

/-- Native-universe scalar restriction has the pointwise tensor extension followed by
sheafification as a left adjoint.  No site-object universe bound is needed for same-site tensors. -/
instance nativeRestrictionRightAdjoints :
    ∀ {R R' : Sheaf (smallEtaleTopology X) RingCat.{u}} (α : R ⟶ R'),
      (SheafOfModules.restrictScalars.{u} α).IsRightAdjoint := by
  intro R R' α
  letI : (PresheafOfModules.pushforward.{u}
      (SheafOfModules.ChangeOfRings.homOverId α).hom).IsRightAdjoint :=
    (PresheafOfModules.SameSiteTensorExtension.General.WithSectionUniverse.adjunction.{u + 1, u, u, u}
      (SheafOfModules.ChangeOfRings.homOverId α).hom).isRightAdjoint
  exact ((SheafOfModules.PullbackConstruction.adjunction
    (SheafOfModules.ChangeOfRings.homOverId α)).ofNatIsoRight
      (SheafOfModules.ChangeOfRings.pushforwardIso α)).isRightAdjoint

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the native commutative inverse image is the specified internal-ring
comparison. Its identity components act through functors by `map_id`, not by definitional equality. -/
theorem nativeInverseImageForget_hom {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    ((ringedToposHom h).toTopos.commRingInverseImageForgetRingIso).hom.app
        (commStructureSheaf Y) = eqToHom (commInverseImageStructureSheaf_forget h) := by
  change ((morphismOfTopoi h).commRingInverseImageForgetRingIso).hom.app
    (commStructureSheaf Y) = 𝟙 _
  simp [CategoryTheory.MorphismOfTopoiIn.commRingInverseImageForgetRingIso,
    CategoryTheory.Sheaf.InternalCommRing.fromInternalForgetRingIso,
    CategoryTheory.Sheaf.InternalCommRing.toInternalForgetRingIso,
    Functor.mapCommRingOfFiniteProductsForgetRingIso,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id] <;>
    (erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The native commutative structure map agrees with the algebraic-space structure map.
The faithful forgetful functor detects equality; its comparison is the specified internal-ring
comparison, not an assumption identifying coefficient objects. -/
theorem nativeStructureMap {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    ((ringedToposHom h).commRingStructureMap
      (OC := commStructureSheaf X) (OD := commStructureSheaf Y)) = commInverseImageStructureSheafMap h := by
  apply (CategoryTheory.Sheaf.InternalCommRing.CommRingSheaves.fullyFaithfulForgetRing.{u + 1, u, u}
    (J := smallEtaleTopology X)).map_injective
  change CategoryTheory.Sheaf.ringSheafOfCommMap
      ((ringedToposHom h).commRingStructureMap (OC := commStructureSheaf X)
        (OD := commStructureSheaf Y)) =
    CategoryTheory.Sheaf.ringSheafOfCommMap (commInverseImageStructureSheafMap h)
  calc
    _ = ((ringedToposHom h).toTopos.commRingInverseImageForgetRingIso).hom.app
        (commStructureSheaf Y) ≫ (ringedToposHom h).structureMap :=
      RingedSite.ToposHom.commRingStructureMap_forget
        (OC := commStructureSheaf X) (OD := commStructureSheaf Y) (ringedToposHom h)
    _ = eqToHom (commInverseImageStructureSheaf_forget h) ≫
        (ringedToposHom h).structureMap ≫ eqToHom (commStructureSheaf_forget X).symm := by
      rw [nativeInverseImageForget_hom X h]
      simp only [commStructureSheaf_forget, eqToHom_refl, Category.comp_id]
    _ = _ := (commInverseImageStructureSheafMap_forget h).symm

/-- The coefficient comparison from reindexing the lifted structure sheaf to lifting the
native structure sheaf.  On sections both directions are the identity on the lifted ring. -/
def nativeCoefficientIso :
    (ringReindex X).obj (commStructureSheafLift X) ≅
      (CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).obj
        (commStructureSheaf X) :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- The lifted native inverse-image ring is the reindexed lifted inverse-image ring. -/
def nativeInverseImageIso {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    (CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).obj
        ((ringedToposHom h).toTopos.commRingInverseImage.obj (commStructureSheaf Y)) ≅
      (ringReindex X).obj (inverseImageLift h) :=
  ObjectProperty.isoMk _ (Iso.refl _)

/-- The universe-lifted native structure map respects the two specified coefficient comparisons. -/
theorem nativeStructureMap_lift {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    (CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).map
        (((ringedToposHom h).commRingStructureMap
      (OC := commStructureSheaf X) (OD := commStructureSheaf Y))) =
      (nativeInverseImageIso X h).hom ≫ (ringReindex X).map (structureMapLift h) ≫
        (nativeCoefficientIso X).hom := by
  rw [nativeStructureMap X h]
  ext V x
  rfl

/-- Explicit change of coefficients for the universe-lifted native module complex. -/
def nativeCoefficientRestriction :
    SheafOfModules.{u + 1}
      (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X)
        ((CotangentComplex.UniverseLift.ringLift.{u, u + 1}
          (smallEtaleTopology X)).obj (commStructureSheaf X))) ⥤
    SheafOfModules.{u + 1}
      (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X)
        ((ringReindex X).obj (commStructureSheafLift X))) :=
  SheafOfModules.restrictScalars.{u + 1} (ringSheafMap.{u + 1, u + 1, u + 1} (nativeCoefficientIso X).hom)

/-- The coefficient change is additive. -/
instance nativeCoefficientRestriction_additive : (nativeCoefficientRestriction X).Additive :=
  inferInstanceAs (SheafOfModules.restrictScalars _).Additive

/-- The coefficient comparison acts as the identity on the common lifted section ring. -/
theorem nativeCoefficientMap_eq_id : ringSheafMap.{u + 1, u + 1, u + 1} (nativeCoefficientIso X).hom =
    𝟙 (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X) ((ringReindex X).obj (commStructureSheafLift X))) := by
  ext V x
  rfl

/-- The actual restriction-of-scalars comparison, applied degreewise to a complex. -/
def nativeCoefficientCochainIso
    (K : CochainComplex (SheafOfModules.{u + 1}
      (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X) ((CotangentComplex.UniverseLift.ringLift.{u, u + 1}
        (smallEtaleTopology X)).obj (commStructureSheaf X)))) ℤ) :
    ((nativeCoefficientRestriction X).mapHomologicalComplex (up ℤ)).obj K ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (SheafOfModules.Restriction.idComponentIso'
      (ringSheafMap.{u + 1, u + 1, u + 1} (nativeCoefficientIso X).hom) (nativeCoefficientMap_eq_id X) (K.X i)).symm)
    (fun i j _ ↦ SheafOfModules.Restriction.idComponentIso_inv_naturality _ (nativeCoefficientMap_eq_id X) (K.d i j))

/-- The native small étale ringed-topos cotangent complex, with site and coefficient
universes lifted and then restricted along the specified coefficient isomorphism. -/
def nativeTransportedCochain {Y : AlgebraicSpace S} (h : X ⟶ Y) :=
  ((nativeCoefficientRestriction X).mapHomologicalComplex (up ℤ)).obj
    (((CotangentComplex.UniverseLift.moduleLift.{u, u + 1} (smallEtaleTopology X)
      (commStructureSheaf X)).mapHomologicalComplex (up ℤ)).obj
        (((ringedToposHom h).commRingCotangentComplex.{u + 1, u + 1, u, u, u}
          (JC := smallEtaleTopology X) (JD := smallEtaleTopology Y)
          (OC := commStructureSheaf X) (OD := commStructureSheaf Y))))

/-- The homogeneous cotangent model over the fixed reindexed coefficient ring. -/
private def homogeneousNativeCochain {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    CochainComplex (SheafOfModules.{u + 1}
      (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X)
        ((ringReindex X).obj (commStructureSheafLift X)))) ℤ :=
  CotangentComplex.obj.{u + 1, u + 1, u + 1} (J := siteTopology X)
    ((ringReindex X).obj (inverseImageLift h))
      (Under.mk ((ringReindex X).map (structureMapLift h)))

/-- Equality of the lifted structure maps, proved before forming cotangent complexes. -/
theorem nativeLiftedMap_eq {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    (CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).map
      ((ringedToposHom h).commRingStructureMap
        (OC := commStructureSheaf X) (OD := commStructureSheaf Y)) =
      (ringReindex X).map (structureMapLift h) := by
  calc
    _ = (nativeInverseImageIso X h).hom ≫ (ringReindex X).map (structureMapLift h) ≫
        (nativeCoefficientIso X).hom := nativeStructureMap_lift X h
    _ = _ := by ext V x; rfl

/-- Identify the source ring together with its lifted structure map before taking complexes. -/
theorem nativeLiftedArrow_eq {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    (⟨(CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).obj
        ((ringedToposHom h).toTopos.commRingInverseImage.obj (commStructureSheaf Y)),
      (CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).map
        ((ringedToposHom h).commRingStructureMap
          (OC := commStructureSheaf X) (OD := commStructureSheaf Y))⟩ :
      Σ A : Sheaf (siteTopology X) CommRingCat.{u + 1},
        A ⟶ (ringReindex X).obj (commStructureSheafLift X)) =
      ⟨(ringReindex X).obj (inverseImageLift h),
        (ringReindex X).map (structureMapLift h)⟩ := by
  exact congrArg
    (fun φ : (ringReindex X).obj (inverseImageLift h) ⟶
        (ringReindex X).obj (commStructureSheafLift X) ↦
      (⟨(ringReindex X).obj (inverseImageLift h), φ⟩ :
        Σ A : Sheaf (siteTopology X) CommRingCat.{u + 1},
          A ⟶ (ringReindex X).obj (commStructureSheafLift X)))
    (nativeLiftedMap_eq X h)

/-- The homogeneous owner as a function on arrows with fixed target coefficient ring. -/
private def homogeneousArrowCochain
    (p : Σ A : Sheaf (siteTopology X) CommRingCat.{u + 1},
      A ⟶ (ringReindex X).obj (commStructureSheafLift X)) :
    CochainComplex (SheafOfModules.{u + 1}
      (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X)
        ((ringReindex X).obj (commStructureSheafLift X)))) ℤ :=
  CotangentComplex.obj.{u + 1, u + 1, u + 1} p.1 (Under.mk p.2)

/-- The homogeneous native model is identified by applying the fixed-target owner
once to the proved equality of source rings together with their structure maps. -/
theorem nativeLiftedCochain_eq {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    homogeneousArrowCochain X
      ⟨(CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).obj
          ((ringedToposHom h).toTopos.commRingInverseImage.obj (commStructureSheaf Y)),
        (CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).map
          ((ringedToposHom h).commRingStructureMap
            (OC := commStructureSheaf X) (OD := commStructureSheaf Y))⟩ =
      homogeneousArrowCochain X
        ⟨(ringReindex X).obj (inverseImageLift h),
          (ringReindex X).map (structureMapLift h)⟩ :=
  congrArg (homogeneousArrowCochain X) (nativeLiftedArrow_eq X h)

/-- Universe lifting, coefficient restriction, and site reindexing compare the native
ringed-topos cotangent complex with the algebraic-space cochain model. -/
def nativeCochainIso {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    nativeTransportedCochain X h ≅
      ((moduleEquivalence X (commStructureSheafLift X)).functor.mapHomologicalComplex
        (up ℤ)).obj (cotangentCochain h) := by
  let φ : (ringedToposHom h).toTopos.commRingInverseImage.obj (commStructureSheaf Y) ⟶
      commStructureSheaf X :=
    (ringedToposHom h).commRingStructureMap
      (OC := commStructureSheaf X) (OD := commStructureSheaf Y)
  let K : CochainComplex (SheafOfModules.{u + 1}
      (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X)
        ((ringReindex X).obj (commStructureSheafLift X)))) ℤ := CotangentComplex.obj.{u + 1, u + 1, u + 1} (J := siteTopology X)
    ((CotangentComplex.UniverseLift.ringLift.{u, u + 1} (smallEtaleTopology X)).obj
      ((ringedToposHom h).toTopos.commRingInverseImage.obj (commStructureSheaf Y)))
    (Under.mk ((CotangentComplex.UniverseLift.ringLift.{u, u + 1}
      (smallEtaleTopology X)).map φ))
  let step₁ : nativeTransportedCochain X h ≅
      ((nativeCoefficientRestriction X).mapHomologicalComplex (up ℤ)).obj K :=
    ((nativeCoefficientRestriction X).mapHomologicalComplex (up ℤ)).mapIso
      (CotangentComplex.UniverseLift.iso.{u, u + 1} (smallEtaleTopology X) φ).symm
  let step₂ : ((nativeCoefficientRestriction X).mapHomologicalComplex (up ℤ)).obj K ≅ K :=
    nativeCoefficientCochainIso X K
  let step₃ : K ≅ homogeneousNativeCochain X h :=
    eqToIso (nativeLiftedCochain_eq X h)
  let step₄ : homogeneousNativeCochain X h ≅
      ((moduleEquivalence X (commStructureSheafLift X)).functor.mapHomologicalComplex
        (up ℤ)).obj (cotangentCochain h) := iso X (structureMapLift h)
  exact step₁ ≪≫ step₂ ≪≫ step₃ ≪≫ step₄

/-- The canonical cochain comparison is the forward map of the full transport isomorphism. -/
def nativeCochainComparison {Y : AlgebraicSpace S} (h : X ⟶ Y) :=
  (nativeCochainIso X h).hom

/-- The standard localization for the category in which both transported complexes live. -/
instance enlargedModules_hasDerivedCategory : HasDerivedCategory.{u + 2}
    (SheafOfModules.{u + 1} (ringSheaf.{u + 1, u + 1, u + 1} (siteTopology X)
      ((ringReindex X).obj (commStructureSheafLift X)))) :=
  HasDerivedCategory.standard _

/-- The complete native comparison in the derived category of the enlarged-site modules. -/
def nativeDerivedIso {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    DerivedCategory.Q.obj (nativeTransportedCochain X h) ≅
      DerivedCategory.Q.obj
        (((moduleEquivalence X (commStructureSheafLift X)).functor.mapHomologicalComplex
          (up ℤ)).obj (cotangentCochain h)) :=
  DerivedCategory.Q.mapIso (nativeCochainIso X h)

/-- The derived comparison localizes the full cochain comparison. -/
def nativeDerivedComparison {Y : AlgebraicSpace S} (h : X ⟶ Y) :=
  DerivedCategory.Q.map (nativeCochainComparison X h)

/-- The forward derived isomorphism is the localization of the canonical cochain map. -/
theorem nativeDerivedIso_hom {Y : AlgebraicSpace S} (h : X ⟶ Y) :
    (nativeDerivedIso X h).hom = nativeDerivedComparison X h := rfl

end AlgebraicGeometry.AlgebraicSpace.Cotangent.SiteTransport
