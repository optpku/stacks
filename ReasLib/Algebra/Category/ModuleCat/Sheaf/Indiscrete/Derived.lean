module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Indiscrete
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Indiscrete.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Presentation
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CellModel
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Complex.Monoidal
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence

/-!
# Derived module sheaves on indiscrete spaces

The equivalence between modules on the top open and module sheaves on a nonempty indiscrete
space induces an equivalence of unbounded derived categories. Both directions commute with
integer shifts. Exactness follows from the equivalence, without any extra exactness hypothesis.
The abelian structure and the two derived-category models are supplied by their existing owners;
the localization universes are independent.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w d₁ d₂

namespace SheafOfModules.Indiscrete

variable {X : TopCat.{w}} [IndiscreteTopology X] [Nonempty X]
variable (R : TopCat.Sheaf RingCat.{u} X)
variable [Abelian (SheafOfModules.{v} R)]
variable [HasDerivedCategory.{d₁} (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X))))]
variable [HasDerivedCategory.{d₂} (SheafOfModules.{v} R)]

/-- The canonical equivalence of unbounded derived categories induced by generation from the
top open and evaluation on the top open of a nonempty indiscrete space. -/
noncomputable def derivedEquivalence :
    DerivedCategory (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))) ≌
      DerivedCategory (SheafOfModules.{v} R) :=
  (equivalence R).mapDerivedCategory


section Transport

variable [MonoidalCategory (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X))))]
variable [SymmetricCategory (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X))))]
variable [MonoidalPreadditive (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X))))]
variable [MonoidalCategory
  (DerivedCategory (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))))]
variable [∀ A B : GradedObject ℤ (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))),
  GradedObject.HasTensor A B]
variable [∀ A B D : GradedObject ℤ (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))),
  GradedObject.HasGoodTensor₁₂Tensor A B D]
variable [∀ A B D : GradedObject ℤ (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))),
  GradedObject.HasGoodTensorTensor₂₃ A B D]
variable [∀ A B D E : GradedObject ℤ (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))),
  GradedObject.HasTensor₄ObjExt A B D E]
variable [DerivedCategory.DerivedTensor.Bifunctor.Has
  (C := ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X))))]

/-- The actual layer-side two-variable model: pull both derived objects to the top open, apply
the canonical unbounded derived tensor there, and transport the result back. -/
noncomputable abbrev transportedDerivedTensor :
    DerivedCategory (SheafOfModules.{v} R) ×
        DerivedCategory (SheafOfModules.{v} R) ⥤
      DerivedCategory (SheafOfModules.{v} R) :=
  CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedFunctor
    (derivedEquivalence R)

/-- The counit on arbitrary complex representatives, mapped through the actual top-open
equivalence. -/
noncomputable abbrev transportedDerivedTensor_counit
    (K L : CochainComplex (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))) ℤ) :
    (transportedDerivedTensor R).obj
        ((derivedEquivalence R).functor.obj (DerivedCategory.Q.obj K),
          (derivedEquivalence R).functor.obj (DerivedCategory.Q.obj L)) ⟶
      (derivedEquivalence R).functor.obj (DerivedCategory.Q.obj (K ⊗ L)) :=
  CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedCounit
    (derivedEquivalence R) K L

/- This is the representative-independence and two-variable naturality law used by layer-side
   calculations.  The construction above is data; only this compatibility proof is deferred. -/
omit [MonoidalCategory
  (DerivedCategory (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))))] in
theorem transportedDerivedTensor_counit_naturality
    {K K' L L' : CochainComplex (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X)))) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (transportedDerivedTensor R).map
          (Prod.mkHom ((derivedEquivalence R).functor.map (DerivedCategory.Q.map f))
            ((derivedEquivalence R).functor.map (DerivedCategory.Q.map g))) ≫
        transportedDerivedTensor_counit R K' L' =
      transportedDerivedTensor_counit R K L ≫
        (derivedEquivalence R).functor.map (DerivedCategory.Q.map (f ⊗ₘ g)) := by
  exact CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedCounit_naturality
    (derivedEquivalence R) f g

end Transport

section CommCoefficients

variable {Z : TopCat.{u}} [IndiscreteTopology Z] [Nonempty Z]
variable (O : TopCat.Sheaf CommRingCat.{u} Z)
variable [Abelian (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))]
variable [HasDerivedCategory.{d₁}
  (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))))]
variable [HasDerivedCategory.{d₂} (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))]

/-- The cell model on module sheaves with commutative coefficients: use the actual top-open
inverse equivalence in both inputs, the localized cell replacement tensor, and top-open
generation in the output. Both module categories use coefficient universe `u`, while their
localization universes remain independent. -/
noncomputable def transportedCellTensor :
    DerivedCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ×
        DerivedCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ⥤
      DerivedCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) :=
  (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.prod
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse ⋙
    ModuleCat.DerivedTensorCellModel.derived
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))) ⋙
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor

/-- The canonical bifunctor-to-cell comparison, transported through the specified top-open
derived equivalence. No comparison is supplied by the caller. -/
noncomputable def transportedCellTensorIso :
    transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O) ≅ transportedCellTensor O :=
  Functor.isoWhiskerLeft
    ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.prod
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse)
    (Functor.isoWhiskerRight
      (ModuleCat.DerivedTensorCellModel.canonicalIso
        ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))))
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor)

/-- The transported forward comparison is the image of the specified cell comparison. -/
@[simp]
theorem transportedCellTensorIso_hom_app
    (G H : DerivedCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))) :
    (transportedCellTensorIso O).hom.app (G, H) =
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map
        ((ModuleCat.DerivedTensorCellModel.canonicalIso
          ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))).hom.app
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.obj G,
            (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.obj H)) := rfl

/-- The transported reverse comparison is the image of the specified reverse cell comparison. -/
@[simp]
theorem transportedCellTensorIso_inv_app
    (G H : DerivedCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))) :
    (transportedCellTensorIso O).inv.app (G, H) =
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map
        ((ModuleCat.DerivedTensorCellModel.canonicalIso
          ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))).inv.app
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.obj G,
            (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.obj H)) := rfl



end CommCoefficients

section CellCalculations

set_option backward.isDefEq.respectTransparency false

variable {Z : TopCat.{u}} [IndiscreteTopology Z] [Nonempty Z]
variable (O : TopCat.Sheaf CommRingCat.{u} Z)
variable [HasDerivedCategory.{d₁}
  (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))))]
variable [HasDerivedCategory.{d₂} (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))]

local instance topEvaluation_isEquivalence :
    (topEvaluation (TopCat.Sheaf.ringSheafOfComm O) : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O) ⥤ ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))).IsEquivalence :=
  (show ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))) ≌ SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O) from equivalence (TopCat.Sheaf.ringSheafOfComm O)).isEquivalence_inverse

local instance ofTop_additive :
    (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O) : ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))) ⥤ SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)).Additive :=
  inferInstanceAs
    (Equivalence.MapDerivedCategory.forwardExact
      (show ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))) ≌ SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O) from equivalence (TopCat.Sheaf.ringSheafOfComm O))).obj.Additive

local instance topEvaluation_additive :
    (topEvaluation (TopCat.Sheaf.ringSheafOfComm O) : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O) ⥤ ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))).Additive :=
  inferInstanceAs
    (Equivalence.MapDerivedCategory.inverseExact
      (show ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))) ≌ SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O) from equivalence (TopCat.Sheaf.ringSheafOfComm O))).obj.Additive

/-- Unbounded calculation on the specified cell replacements, using the equivalence unit,
the already transported canonical comparison, and the native localization factorization. -/
noncomputable def transportedCellCalculationIso
    (K L : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).obj
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj K), (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj L)) ≅
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj
        (ModuleCat.CellReplacement.replacement K ⊗ ModuleCat.CellReplacement.replacement L)) :=
  (transportedCellTensorIso O).app
      ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj K), (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj L)) ≪≫
    CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedModelInputIso (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O))
      (ModuleCat.DerivedTensorCellModel.derived ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))))
      (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ≪≫
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.mapIso ((ModuleCat.DerivedTensorCellModel.fac ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))).app (K, L))

/-- The actual augmentation counit in the cell calculation, for arbitrary unbounded inputs. -/
noncomputable def transportedCellCalculationCounit
    (K L : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).obj
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj K), (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj L)) ⟶
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj (K ⊗ L)) :=
  (transportedCellCalculationIso O K L).hom ≫
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map
      (ModuleCat.CellReplacement.augmentation K ⊗ₘ ModuleCat.CellReplacement.augmentation L))

/-- The cell computation uses the canonical transported counit, rather than an independently
chosen map to ordinary tensor. -/
theorem transportedCellCalculationCounit_eq
    (K L : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
    transportedCellCalculationCounit O K L =
      transportedDerivedTensor_counit (TopCat.Sheaf.ringSheafOfComm O) K L := by
  let R₀ := (TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))
  let E := derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)
  let a := Prod.mkHom (E.unitIso.inv.app (DerivedCategory.Q.obj K))
    (E.unitIso.inv.app (DerivedCategory.Q.obj L))
  have hn := (ModuleCat.DerivedTensorCellModel.canonicalIso R₀).hom.naturality a
  have h := congrArg
    (fun t ↦ E.functor.map (t ≫
      (ModuleCat.DerivedTensorCellModel.fac R₀).hom.app (K, L) ≫
      DerivedCategory.Q.map
        (ModuleCat.CellReplacement.augmentation K ⊗ₘ ModuleCat.CellReplacement.augmentation L)))
    hn.symm
  change E.functor.map
      (((ModuleCat.DerivedTensorCellModel.toCellModel R₀).app _ ≫
        (ModuleCat.DerivedTensorCellModel.derived R₀).map a) ≫
        (ModuleCat.DerivedTensorCellModel.fac R₀).hom.app (K, L) ≫
        DerivedCategory.Q.map
          (ModuleCat.CellReplacement.augmentation K ⊗ₘ ModuleCat.CellReplacement.augmentation L)) =
    E.functor.map
      ((DerivedCategory.DerivedTensor.Bifunctor.functor.map a ≫
        (ModuleCat.DerivedTensorCellModel.toCellModel R₀).app _) ≫
        (ModuleCat.DerivedTensorCellModel.fac R₀).hom.app (K, L) ≫
        DerivedCategory.Q.map
          (ModuleCat.CellReplacement.augmentation K ⊗ₘ ModuleCat.CellReplacement.augmentation L)) at h
  simp only [Category.assoc] at h
  rw (config := { transparency := .all })
    [← ModuleCat.DerivedTensorCellModel.counitAppOfQ_eq R₀ K L] at h
  simp only [transportedCellCalculationCounit, transportedCellCalculationIso,
    Iso.trans_hom, Iso.app_hom, transportedCellTensorIso_hom_app,
    CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedModelInputIso,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc,
    transportedDerivedTensor_counit,
    CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedCounit,
    ModuleCat.DerivedTensorCellModel.canonicalIso, Iso.prod, Iso.symm_hom, Iso.app_inv,
    R₀, E, a, Functor.comp_obj, Functor.prod_obj, transportedDerivedTensor,
    CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedFunctor] at h ⊢
  with_unfolding_all exact h

/-- Simultaneous naturality is also the change-of-representative formula; quasi-isomorphisms
are inverted by the two localization functors and by the cell replacement tensor model. -/
theorem transportedCellCalculationIso_naturality
    {K K' L L' : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map
        (Prod.mkHom ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map f))
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map g))) ≫
        (transportedCellCalculationIso O K' L').hom =
      (transportedCellCalculationIso O K L).hom ≫
        (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map
          (ModuleCat.CellReplacement.replacementMap f ⊗ₘ
            ModuleCat.CellReplacement.replacementMap g)) := by
  let E := derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)
  let Q := DerivedCategory.Q (C := ModuleCat.{u}
    ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))))
  let U := (Q ⋙ E.functor).prod (Q ⋙ E.functor)
  let a : U ⋙ E.inverse.prod E.inverse ≅ Q.prod Q :=
    NatIso.prod (Functor.isoWhiskerLeft Q E.unitIso.symm)
      (Functor.isoWhiskerLeft Q E.unitIso.symm)
  let τ : U ⋙ transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O) ≅
      ModuleCat.DerivedTensorCellModel.cochain
        ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))) ⋙ E.functor :=
    Functor.isoWhiskerLeft U (transportedCellTensorIso O) ≪≫
      Functor.isoWhiskerRight a
        (ModuleCat.DerivedTensorCellModel.derived
          ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))) ⋙ E.functor) ≪≫
      Functor.isoWhiskerRight
        (ModuleCat.DerivedTensorCellModel.fac
          ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) E.functor
  exact τ.hom.naturality (Prod.mkHom f g)

/-- An explicit change between the displayed cell calculations for quasi-isomorphic
representatives. Only the specified replacement maps are inverted, using the proved cell-model
quasi-isomorphism theorem. -/
noncomputable def transportedCellRepresentativeChangeIso
    {K K' L L' : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ}
    (f : K ⟶ K') (g : L ⟶ L')
    (hf : QuasiIso f) (hg : QuasiIso g) :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj
        (ModuleCat.CellReplacement.replacement K ⊗ ModuleCat.CellReplacement.replacement L)) ≅
      (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj
        (ModuleCat.CellReplacement.replacement K' ⊗ ModuleCat.CellReplacement.replacement L')) :=
  (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.mapIso (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) (ComplexShape.up ℤ))
    (ModuleCat.CellReplacement.replacementMap f ⊗ₘ ModuleCat.CellReplacement.replacementMap g)
    (ModuleCat.DerivedTensorCellModel.map_quasiIso f g hf hg))

/-- Representative changes commute with the calculation isomorphism. -/
theorem transportedCellRepresentativeChangeIso_fac
    {K K' L L' : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ}
    (f : K ⟶ K') (g : L ⟶ L')
    (hf : QuasiIso f) (hg : QuasiIso g) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map
        (Prod.mkHom ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map f))
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map g))) ≫
        (transportedCellCalculationIso O K' L').hom =
      (transportedCellCalculationIso O K L).hom ≫
        (transportedCellRepresentativeChangeIso O f g hf hg).hom :=
  transportedCellCalculationIso_naturality O f g

/-- The same calculation counit satisfies simultaneous naturality. -/
theorem transportedCellCalculationCounit_naturality
    {K K' L L' : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map
        (Prod.mkHom ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map f))
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map g))) ≫
        transportedCellCalculationCounit O K' L' =
      transportedCellCalculationCounit O K L ≫
        (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map (f ⊗ₘ g)) := by
  simpa only [transportedCellCalculationCounit_eq] using
    transportedDerivedTensor_counit_naturality (TopCat.Sheaf.ringSheafOfComm O) f g

/-- On arbitrary derived objects the transported cell comparison is computed on their actual
inverse images; the counit supplies the comparison with the objects themselves. -/
noncomputable def transportedCellCalculationCounitIso
    (G H : DerivedCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).obj
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.obj G), (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.obj H)) ≅
      (transportedCellTensor O).obj (G, H) :=
  CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedModelCounitIso (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O))
      (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)) G H ≪≫
    (transportedCellTensorIso O).app (G, H)


/-- The extension to arbitrary derived objects is natural in both variables. -/
theorem transportedCellCalculationCounitIso_naturality
    {G G' H H' : DerivedCategory (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))}
    (f : G ⟶ G') (g : H ⟶ H') :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map
        (Prod.mkHom
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map
            ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.map f))
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map
            ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).inverse.map g))) ≫
        (transportedCellCalculationCounitIso O G' H').hom =
      (transportedCellCalculationCounitIso O G H).hom ≫
        (transportedCellTensor O).map (Prod.mkHom f g) := by
  simp only [transportedCellCalculationCounitIso, Iso.trans_hom, Iso.app_hom]
  rw [← Category.assoc,
    CategoryTheory.DerivedCategory.DerivedTensor.Presentation.transportedModelCounitIso_naturality,
    Category.assoc, (transportedCellTensorIso O).hom.naturality (Prod.mkHom f g),
    ← Category.assoc]

omit [HasDerivedCategory.{d₁}
  (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))))]
  [HasDerivedCategory.{d₂} (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))] in
/-- The specified top-open tensor comparison is invertible: generation is an equivalence
and therefore preserves all coproducts in each unbounded total degree. -/
theorem topTensorComparison_isIso
    (K L : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
    IsIso (Functor.Cochain.tensorComparison (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)) K L) := by
  exact Functor.Cochain.tensorComparison_isIso_of_preservesColimits (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)) K L

/-- The actual termwise tensor comparison, after localization. Its inverse is the unique
inverse of the specified comparison, certified by `topTensorComparison_isIso`. -/
noncomputable def transportedTopTensorIso
    (K L : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj (K ⊗ L)) ≅
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj
        ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj K) ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj L)) := by
  letI := topTensorComparison_isIso O K L
  exact (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)).mapDerivedCategoryFactors.app (K ⊗ L) ≪≫
    DerivedCategory.Q.mapIso (asIso (Functor.Cochain.tensorComparison (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)) K L)).symm

-- Pin the canonical cochain tensor structure to the commutative sheaf `O`.
-- Typeclass search cannot recover `O` from its underlying ring sheaf.
local instance cellCalculationLayerMonoidalPreadditive :
    MonoidalPreadditive (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) :=
  SheafOfModules.RingedSite.monoidalPreadditive (O := O)

local instance cellCalculationLayerHasTensor
    (A B : GradedObject ℤ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))) :
    GradedObject.HasTensor A B :=
  SheafOfModules.RingedSite.IntGraded.hasTensor (O := O) A B

local instance cellCalculationLayerHasGoodTensorLeft
    (A B C : GradedObject ℤ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))) :
    GradedObject.HasGoodTensor₁₂Tensor A B C :=
  RingedSite.CochainComplex.IntGraded.hasGoodTensor₁₂Tensor O A B C

local instance cellCalculationLayerHasGoodTensorRight
    (A B C : GradedObject ℤ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))) :
    GradedObject.HasGoodTensorTensor₂₃ A B C :=
  RingedSite.CochainComplex.IntGraded.hasGoodTensorTensor₂₃ O A B C

local instance cellCalculationLayerHasTensorFour
    (A B C D : GradedObject ℤ (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))) :
    GradedObject.HasTensor₄ObjExt A B C D :=
  RingedSite.CochainComplex.IntGraded.hasTensor₄ObjExt O A B C D

local instance cellCalculationLayerTensorLeftEmpty
    (A : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) :
    CategoryTheory.Limits.PreservesColimit
      (Functor.empty.{0} (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)))
      ((curriedTensor (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))).obj A) :=
  Functor.preservesInitialObject_of_preservesZeroMorphisms _

local instance cellCalculationLayerTensorRightEmpty
    (A : SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) :
    CategoryTheory.Limits.PreservesColimit
      (Functor.empty.{0} (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)))
      ((curriedTensor (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))).flip.obj A) :=
  Functor.preservesInitialObject_of_preservesZeroMorphisms _

/-- The localized inverse of the actual top-open tensor comparison is natural in both
complexes. This also records the localization factorization in the comparison. -/
theorem transportedTopTensorIso_naturality
    {K K' L L' : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map
        (DerivedCategory.Q.map (HomologicalComplex.tensorHom f g)) ≫
        (transportedTopTensorIso O K' L').hom =
      (transportedTopTensorIso O K L).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom
          ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map f)
          ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map g)) := by
  let F := ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O)
  let M := Functor.Cochain.map F
  letI (A B : CochainComplex (ModuleCat.{u}
      ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
      IsIso (Functor.Cochain.tensorComparison F A B) := topTensorComparison_isIso O A B
  let t : M.prod M ⋙ tensor (CochainComplex (SheafOfModules.{u}
      (TopCat.Sheaf.ringSheafOfComm O)) ℤ) ≅
      tensor (CochainComplex (ModuleCat.{u}
        ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) ⋙ M :=
    NatIso.ofComponents (fun A ↦ asIso (Functor.Cochain.tensorComparison F A.1 A.2))
      (fun a ↦ Functor.Cochain.tensorComparison_natural F a.1 a.2)
  let τ := Functor.isoWhiskerLeft
      (tensor (CochainComplex (ModuleCat.{u}
        ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ))
      F.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight t.symm DerivedCategory.Q
  exact τ.hom.naturality (Prod.mkHom f g)

/-- Compute derived tensor as the localized, actual sheaf tensor of the two generated cell
replacements. Neither input is required to be bounded or K-flat. -/
noncomputable def transportedCellSheafCalculationIso
    (K L : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).obj
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj K), (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj L)) ≅
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj
        ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj (ModuleCat.CellReplacement.replacement K))
        ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj (ModuleCat.CellReplacement.replacement L))) :=
  transportedCellCalculationIso O K L ≪≫
    transportedTopTensorIso O (ModuleCat.CellReplacement.replacement K)
      (ModuleCat.CellReplacement.replacement L)

/-- The counit lands in the ordinary sheaf tensor through the specified top-open comparison.
The source remains the actual derived bifunctor. -/
noncomputable def transportedCellSheafCalculationCounit
    (K L : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).obj
        ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj K), (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj L)) ⟶
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj
        ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj K) ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj L)) :=
  transportedCellCalculationCounit O K L ≫ (transportedTopTensorIso O K L).hom

/-- The sheaf-level calculation counit is exactly tensoring the two mapped augmentations. -/
theorem transportedCellSheafCalculationCounit_fac
    (K L : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ) :
    transportedCellSheafCalculationCounit O K L =
      (transportedCellSheafCalculationIso O K L).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom
          ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map (ModuleCat.CellReplacement.augmentation K))
          ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map (ModuleCat.CellReplacement.augmentation L))) := by
  have h := congrArg (fun t ↦ (transportedCellCalculationIso O K L).hom ≫ t)
    (transportedTopTensorIso_naturality O
      (ModuleCat.CellReplacement.augmentation K) (ModuleCat.CellReplacement.augmentation L))
  simp only [transportedCellSheafCalculationCounit, transportedCellCalculationCounit,
    transportedCellSheafCalculationIso, Iso.trans_hom, Category.assoc]
  refine Eq.trans ?_ h
  rfl

/-- Both-variable naturality of the generated-cell calculation. -/
theorem transportedCellSheafCalculationIso_naturality
    {K K' L L' : CochainComplex (ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z)))) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map
        (Prod.mkHom ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map f))
          ((derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.map (DerivedCategory.Q.map g))) ≫
        (transportedCellSheafCalculationIso O K' L').hom =
      (transportedCellSheafCalculationIso O K L).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom
          ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map (ModuleCat.CellReplacement.replacementMap f))
          ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map (ModuleCat.CellReplacement.replacementMap g))) := by
  have h₁ := congrArg (fun t ↦ t ≫
      (transportedTopTensorIso O (ModuleCat.CellReplacement.replacement K')
        (ModuleCat.CellReplacement.replacement L')).hom)
    (transportedCellCalculationIso_naturality O f g)
  have h₂ := congrArg (fun t ↦ (transportedCellCalculationIso O K L).hom ≫ t)
    (transportedTopTensorIso_naturality O
      (ModuleCat.CellReplacement.replacementMap f) (ModuleCat.CellReplacement.replacementMap g))
  simp only [Category.assoc] at h₁ h₂
  simpa only [transportedCellSheafCalculationIso, Iso.trans_hom, Category.assoc] using h₁.trans h₂

/-- Top-open evaluation of an arbitrary sheaf complex is a representative of its derived
inverse image. The comparison uses localization factors and the specified derived counit. -/
noncomputable def topRepresentativeIso (K : CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ) :
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.obj (DerivedCategory.Q.obj ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).obj K)) ≅ DerivedCategory.Q.obj K :=
  (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).functor.mapIso
      (((topEvaluation (TopCat.Sheaf.ringSheafOfComm O)).mapDerivedCategoryFactors.app K).symm) ≪≫
    (derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)).counitIso.app (DerivedCategory.Q.obj K)

/-- The cochain counit is obtained termwise from the actual top-open equivalence. -/
noncomputable def topCochainCounitIso (K : CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ) :
    (Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).obj K) ≅ K :=
  ((show ModuleCat.{u} ((TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))) ≌ SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O) from equivalence (TopCat.Sheaf.ringSheafOfComm O)).mapHomologicalComplex
    (ComplexShape.up ℤ)).counitIso.app K

/-- The calculation interface on arbitrary unbounded sheaf representatives. -/
noncomputable def transportedCellCalculationIsoOfSheaf
    (K L : CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).obj
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj
        ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj (ModuleCat.CellReplacement.replacement ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).obj K)))
        ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj (ModuleCat.CellReplacement.replacement ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).obj L)))) :=
  (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).mapIso
      ((topRepresentativeIso O K).symm.prod (topRepresentativeIso O L).symm) ≪≫
    transportedCellSheafCalculationIso O ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).obj K) ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).obj L)

/-- The canonical augmentation of the generated top-open cell replacement to an arbitrary
sheaf complex. -/
noncomputable def topCellAugmentation (K : CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ) :
    (Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).obj (ModuleCat.CellReplacement.replacement ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).obj K)) ⟶ K :=
  (Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map (ModuleCat.CellReplacement.augmentation ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).obj K)) ≫
    (topCochainCounitIso O K).hom

/-- The counit computed on arbitrary unbounded sheaf representatives, with its actual
augmentation in each input. -/
noncomputable def transportedCellCalculationCounitOfSheaf
    (K L : CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ) :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).obj
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ⟶
      DerivedCategory.Q.obj (HomologicalComplex.tensorObj K L) :=
  (transportedCellCalculationIsoOfSheaf O K L).hom ≫
    DerivedCategory.Q.map (HomologicalComplex.tensorHom
      (topCellAugmentation O K) (topCellAugmentation O L))

/-- Changing both sheaf representatives commutes with the displayed cell calculation. -/
theorem transportedCellCalculationIsoOfSheaf_naturality
    {K K' L L' : CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ} (f : K ⟶ K') (g : L ⟶ L') :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map
        (Prod.mkHom (DerivedCategory.Q.map f) (DerivedCategory.Q.map g)) ≫
        (transportedCellCalculationIsoOfSheaf O K' L').hom =
      (transportedCellCalculationIsoOfSheaf O K L).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom
          ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map (ModuleCat.CellReplacement.replacementMap ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).map f)))
          ((Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))).map (ModuleCat.CellReplacement.replacementMap ((Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))).map g)))) := by
  let R₀ := (TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))
  let E := derivedEquivalence (TopCat.Sheaf.ringSheafOfComm O)
  let P := Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))
  let M := Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))
  let Q := DerivedCategory.Q (C := ModuleCat.{u} R₀)
  let Qs := DerivedCategory.Q (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))
  let a : P ⋙ Q ⋙ E.functor ≅ Qs :=
    Functor.isoWhiskerRight
        (topEvaluation (TopCat.Sheaf.ringSheafOfComm O)).mapDerivedCategoryFactors.symm
        E.functor ≪≫
      Functor.isoWhiskerLeft Qs E.counitIso
  let U := (Q ⋙ E.functor).prod (Q ⋙ E.functor)
  let V := (ModuleCat.CellReplacement.functor R₀ ⋙ M).prod
    (ModuleCat.CellReplacement.functor R₀ ⋙ M) ⋙
    tensor (CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ) ⋙ Qs
  let b : U ⋙ transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O) ≅ V :=
    NatIso.ofComponents (fun A ↦ transportedCellSheafCalculationIso O A.1 A.2)
      (fun h ↦ transportedCellSheafCalculationIso_naturality O h.1 h.2)
  let τ := Functor.isoWhiskerRight (NatIso.prod a.symm a.symm)
      (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)) ≪≫
    Functor.isoWhiskerLeft (P.prod P) b
  exact τ.hom.naturality (Prod.mkHom f g)

/-- The sheaf representative counit is natural in both unbounded variables. -/
theorem transportedCellCalculationCounitOfSheaf_naturality
    {K K' L L' : CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ} (f : K ⟶ K') (g : L ⟶ L') :
    (transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O)).map
        (Prod.mkHom (DerivedCategory.Q.map f) (DerivedCategory.Q.map g)) ≫
        transportedCellCalculationCounitOfSheaf O K' L' =
      transportedCellCalculationCounitOfSheaf O K L ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom f g) := by
  let R₀ := (TopCat.Sheaf.ringSheafOfComm O).obj.obj (op (⊤ : Opens Z))
  let P := Functor.Cochain.map (topEvaluation (TopCat.Sheaf.ringSheafOfComm O))
  let M := Functor.Cochain.map (ofTopFunctor (TopCat.Sheaf.ringSheafOfComm O))
  let Qs := DerivedCategory.Q (C := SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O))
  let V := P ⋙ ModuleCat.CellReplacement.functor R₀ ⋙ M
  let ε : V ⟶ 𝟭 _ :=
    Functor.whiskerRight
        (Functor.whiskerLeft P (ModuleCat.CellReplacement.augmentationNatTrans R₀)) M ≫
      ((show ModuleCat.{u} R₀ ≌ SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)
        from equivalence (TopCat.Sheaf.ringSheafOfComm O)).mapHomologicalComplex
          (ComplexShape.up ℤ)).counitIso.hom
  let T := tensor (CochainComplex (SheafOfModules.{u} (TopCat.Sheaf.ringSheafOfComm O)) ℤ) ⋙ Qs
  let α : (Qs.prod Qs) ⋙ transportedDerivedTensor (TopCat.Sheaf.ringSheafOfComm O) ⟶
      V.prod V ⋙ T :=
    { app := fun A ↦ (transportedCellCalculationIsoOfSheaf O A.1 A.2).hom
      naturality := fun _ _ h ↦ transportedCellCalculationIsoOfSheaf_naturality O h.1 h.2 }
  let η := α ≫ Functor.whiskerRight (NatTrans.prod ε ε) T
  exact η.naturality (Prod.mkHom f g)

end CellCalculations

/-- The derived unit of the canonical top-open equivalence, at an arbitrary derived object. -/
noncomputable abbrev derivedEquivalence_unitIso (K :
    DerivedCategory (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X))))) :
    K ≅ (derivedEquivalence R).inverse.obj ((derivedEquivalence R).functor.obj K) :=
  (derivedEquivalence R).unitIso.app K

/-- The derived counit of the canonical top-open equivalence, at an arbitrary derived object. -/
noncomputable abbrev derivedEquivalence_counitIso (G : DerivedCategory (SheafOfModules.{v} R)) :
    (derivedEquivalence R).functor.obj ((derivedEquivalence R).inverse.obj G) ≅ G :=
  (derivedEquivalence R).counitIso.app G

@[simp]
theorem derivedEquivalence_unitIso_hom_naturality
    {K L : DerivedCategory (ModuleCat.{v} (R.obj.obj (op (⊤ : Opens X))))}
    (f : K ⟶ L) :
    f ≫ (derivedEquivalence_unitIso R L).hom =
      (derivedEquivalence_unitIso R K).hom ≫
        (derivedEquivalence R).inverse.map ((derivedEquivalence R).functor.map f) := by
  exact (derivedEquivalence R).unitIso.hom.naturality f

@[simp]
theorem derivedEquivalence_counitIso_hom_naturality
    {G H : DerivedCategory (SheafOfModules.{v} R)}
    (f : G ⟶ H) :
    (derivedEquivalence R).functor.map ((derivedEquivalence R).inverse.map f) ≫
        (derivedEquivalence_counitIso R H).hom =
      (derivedEquivalence_counitIso R G).hom ≫ f := by
  exact (derivedEquivalence R).counitIso.hom.naturality f

/-- Generation from the top open on derived categories commutes with integer shifts. -/
noncomputable instance derivedEquivalence_functor_commShift :
    (derivedEquivalence R).functor.CommShift ℤ :=
  inferInstanceAs
    ((Equivalence.MapDerivedCategory.forwardExact (equivalence R)).mapDerivedCategory.CommShift ℤ)

/-- Top-open evaluation on derived categories commutes with integer shifts. -/
noncomputable instance derivedEquivalence_inverse_commShift :
    (derivedEquivalence R).inverse.CommShift ℤ :=
  inferInstanceAs
    ((Equivalence.MapDerivedCategory.inverseExact (equivalence R)).mapDerivedCategory.CommShift ℤ)

end SheafOfModules.Indiscrete
