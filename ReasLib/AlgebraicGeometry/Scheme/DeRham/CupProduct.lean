module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.CohomologyProduct
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor.Bifunctor
public import ReasLib.Algebra.Homology.Embedding.UpNatMonoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Wedge
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.HodgeFiltration
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Cup products on relative de Rham cohomology

The wedge product on the relative de Rham complex induces a degreewise product on derived global
sections. The derived-category presentation is fixed explicitly to the canonical module model.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open DerivedCategory.DerivedTensor.Right.Monoidal Functor.RightDerived.Homotopy
open scoped DerivedTensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

variable {X S : Scheme.{u}}

/-- The ring of global sections of the coefficient ringed site of a scheme morphism. -/
abbrev coefficientRing (p : X ⟶ S) :=
  RingedSite.Hom.globalSectionsRing
    (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom)

/-- The category of modules over the global coefficient ring of a scheme morphism. -/
abbrev coefficientModules (p : X ⟶ S) := ModuleCat.{u} (coefficientRing p)

/-- The canonical derived category of modules over the global coefficient ring. -/
abbrev coefficientDerived (p : X ⟶ S) := DerivedCategory (coefficientModules p)

/-- The coefficient ring is commutative because it is the ring of global sections of a sheaf of
commutative rings. -/
noncomputable instance coefficientGlobalSectionsCommRing (p : X ⟶ S) :
    CommRing (coefficientRing p) :=
  RingedSite.Hom.ModuleSections.Pairing.scalarsCommRing
    (RingedSpace.DeRham.coefficients p.toLRSHom.toShHom)

/-- Coefficient modules carry their canonical tensor-product monoidal structure. -/
noncomputable instance coefficientModuleMonoidalCategory (p : X ⟶ S) :
    MonoidalCategory (coefficientModules p) :=
  ModuleCat.monoidalCategory

/-- The canonical tensor product of coefficient modules is additive in both variables. -/
noncomputable instance coefficientModuleMonoidalPreadditive (p : X ⟶ S) :
    MonoidalPreadditive (coefficientModules p) :=
  ModuleCat.instMonoidalPreadditive

/-- Coefficient modules carry the canonical tensor symmetry. -/
noncomputable instance coefficientModuleBraidedCategory (p : X ⟶ S) :
    BraidedCategory (coefficientModules p) :=
  ModuleCat.MonoidalCategory.instBraidedCategory

/-- The canonical totalized tensor structure on coefficient cochain complexes. -/
noncomputable instance coefficientCochainMonoidalCategory (f : X ⟶ S) :
    MonoidalCategory (CochainComplex (coefficientModules f) ℤ) :=
  ModuleCat.cochainMonoidalCategory (R := coefficientRing f)

/-- The canonical Koszul tensor structure on coefficient homotopy complexes. -/
noncomputable instance coefficientHomotopyMonoidalCategory (f : X ⟶ S) :
    MonoidalCategory (HomotopyCategory (coefficientModules f) (up ℤ)) :=
  ModuleCat.homotopyMonoidalCategory (R := coefficientRing f)

/-- An explicit comparison model for the right-derived tensor product over the global coefficient
ring. -/
abbrev CoefficientTensorModel (p : X ⟶ S)
    [MonoidalCategory (coefficientDerived p)] :=
  Model (C := coefficientModules p)

/-- The tensor comparison model for a supplied strong monoidal localization.
The canonical Hodge cup product instead uses the native K-flat producer. -/
noncomputable def coefficientTensorModel (p : X ⟶ S)
    [MonoidalCategory (coefficientDerived p)]
    [(DerivedCategory.Qh : HomotopyCategory (coefficientModules p) (up ℤ) ⥤
      coefficientDerived p).Monoidal] :
    CoefficientTensorModel p :=
  ModuleCat.strongLocalizationTensorModel
    (R := coefficientRing p) (hD := ModuleCat.hasDerivedCategory (coefficientRing p))

/-- The relative de Rham complex before extension from nonnegative to integer degrees. -/
noncomputable abbrev deRhamComplex (p : X ⟶ S) :=
  RingedSpace.DeRham.complex p.toLRSHom.toShHom

/-- The relative de Rham complex extended by zero to integer degrees. -/
noncomputable abbrev extendedDeRhamComplex (p : X ⟶ S) :=
  (deRhamComplex p).extend embeddingUpNat

/-- The wedge multiplication on the relative de Rham complex after extension to integer degrees. -/
noncomputable def extendedWedge (p : X ⟶ S) :
    HomologicalComplex.tensorObj (extendedDeRhamComplex p) (extendedDeRhamComplex p) ⟶
      extendedDeRhamComplex p :=
  embeddingUpNat.extendTensorHom (deRhamComplex p) (deRhamComplex p) ≫
    (embeddingUpNat.extendFunctor _).map
      (RingedSpace.DeRham.wedge p.toLRSHom.toShHom)

/-- The cycle-and-boundary product on the relative de Rham complex itself.
This source product uses neither global sections nor a spectral-sequence witness. -/
noncomputable def sourceHomologyWedge (p : X ⟶ S) (i j : ℤ) :
    (extendedDeRhamComplex p).homology i ⊗ (extendedDeRhamComplex p).homology j ⟶
      (extendedDeRhamComplex p).homology (i + j) :=
  DerivedCategory.DerivedTensor.Bifunctor.cochainProduct
      (extendedDeRhamComplex p) (extendedDeRhamComplex p) i j ≫
    HomologicalComplex.homologyMap (extendedWedge p) (i + j)

/-- The source product is precisely the ordinary homology tensor product followed by wedge. -/
theorem sourceHomologyWedge_formula (p : X ⟶ S) (i j : ℤ) :
    sourceHomologyWedge p i j =
      DerivedCategory.DerivedTensor.Bifunctor.cochainProduct
          (extendedDeRhamComplex p) (extendedDeRhamComplex p) i j ≫
        HomologicalComplex.homologyMap (extendedWedge p) (i + j) := rfl

/-- On cycle representatives the source product is the tensor cycle pairing followed
by wedge. Thus the homology product retains the prescribed wedge on representatives. -/
theorem sourceHomologyWedge_cycles (p : X ⟶ S) (i j : ℤ) :
    ((extendedDeRhamComplex p).homologyπ i ⊗ₘ
        (extendedDeRhamComplex p).homologyπ j) ≫ sourceHomologyWedge p i j =
      DerivedCategory.DerivedTensor.Bifunctor.tensorCycles
          (extendedDeRhamComplex p) (extendedDeRhamComplex p) i j ≫
        HomologicalComplex.homologyMap (extendedWedge p) (i + j) := by
  rw [sourceHomologyWedge, ← Category.assoc,
    DerivedCategory.DerivedTensor.Bifunctor.cochainProduct_π]

/-- The ordinary right wedge action on forms with coefficients in an arbitrary
`𝒪_Y`-module. On tensors it sends `(ω ⊗ h) ⊗ η` to `(ω ∧ η) ⊗ h`.
In particular its construction requires no flatness of either module. -/
noncomputable def ordinaryFormAction {Y S : Scheme.{u}} (b : Y ⟶ S)
    (H : Y.toRingedSpace.Modules) (p m : ℕ) :
    (RingedSpace.DeRham.form b.toLRSHom.toShHom p ⊗ H) ⊗
        RingedSpace.DeRham.form b.toLRSHom.toShHom m ⟶
      RingedSpace.DeRham.form b.toLRSHom.toShHom (p + m) ⊗ H :=
  (α_ _ _ _).hom ≫
    (_ ◁ (β_ H (RingedSpace.DeRham.form b.toLRSHom.toShHom m)).hom) ≫
    (α_ _ _ _).inv ≫
    (SheafOfModules.RingedSite.DeRham.formWedge
      (RingedSpace.DeRham.structureMap b.toLRSHom.toShHom) p m ▷ H)

section OrdinaryActionSections

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

private theorem ordinaryAction_tensorSection
    (O : Sheaf J CommRingCat.{u})
    {A B H T : SheafOfModules.RingedSite.ringedSiteModuleCategory J O}
    (w : A ⊗ B ⟶ T) (U : Cᵒᵖ)
    (ω : A.val.obj U) (h : H.val.obj U) (η : B.val.obj U) :
    ((α_ A H B).hom ≫ (A ◁ (β_ H B).hom) ≫
      (α_ A B H).inv ≫ (w ▷ H)).val.app U
        (SheafOfModules.RingedSite.tensorSection O U
          (SheafOfModules.RingedSite.tensorSection O U ω h) η) =
      SheafOfModules.RingedSite.tensorSection O U
        (w.val.app U (SheafOfModules.RingedSite.tensorSection O U ω η)) h := by
  have hi : (α_ A B H).inv.val.app U
      (SheafOfModules.RingedSite.tensorSection O U ω
        (SheafOfModules.RingedSite.tensorSection O U η h)) =
      SheafOfModules.RingedSite.tensorSection O U
        (SheafOfModules.RingedSite.tensorSection O U ω η) h := by
    rw [← SheafOfModules.RingedSite.tensorSection_assoc]
    exact congrArg (fun f ↦ f.val.app U
      (SheafOfModules.RingedSite.tensorSection O U
        (SheafOfModules.RingedSite.tensorSection O U ω η) h))
      (α_ A B H).hom_inv_id
  change ((w ▷ H).val.app U)
    ((α_ A B H).inv.val.app U
      ((A ◁ (β_ H B).hom).val.app U
        ((α_ A H B).hom.val.app U
          (SheafOfModules.RingedSite.tensorSection O U
            (SheafOfModules.RingedSite.tensorSection O U ω h) η)))) = _
  rw [SheafOfModules.RingedSite.tensorSection_assoc]
  rw [← id_tensorHom A (β_ H B).hom]
  rw [SheafOfModules.RingedSite.tensorSection_naturality,
    SheafOfModules.RingedSite.tensorSection_braiding]
  change ((w ▷ H).val.app U)
    ((α_ A B H).inv.val.app U
      (SheafOfModules.RingedSite.tensorSection O U ω
        (SheafOfModules.RingedSite.tensorSection O U η h))) = _
  rw [hi]
  simpa only [tensorHom_id, SheafOfModules.id_val, PresheafOfModules.id_app,
    ModuleCat.hom_id, LinearMap.id_apply] using
    SheafOfModules.RingedSite.tensorSection_naturality O w (𝟙 H) U
        (SheafOfModules.RingedSite.tensorSection O U ω η) h

end OrdinaryActionSections

set_option backward.isDefEq.respectTransparency false in
/-- On local pure tensors the ordinary action wedges the two forms and leaves the
coefficient section in the second factor. This formula has no flatness hypothesis. -/
theorem ordinaryFormAction_tensorSection {Y S : Scheme.{u}} (b : Y ⟶ S)
    (H : Y.toRingedSpace.Modules) (p m : ℕ) (U : (Opens Y)ᵒᵖ)
    (ω : (RingedSpace.DeRham.form b.toLRSHom.toShHom p).val.obj U)
    (h : H.val.obj U)
    (η : (RingedSpace.DeRham.form b.toLRSHom.toShHom m).val.obj U) :
    (ordinaryFormAction b H p m).val.app U
        (SheafOfModules.RingedSite.tensorSection Y.sheaf U
          (SheafOfModules.RingedSite.tensorSection Y.sheaf U ω h) η) =
      SheafOfModules.RingedSite.tensorSection Y.sheaf U
        ((SheafOfModules.RingedSite.DeRham.formWedge
          (RingedSpace.DeRham.structureMap b.toLRSHom.toShHom) p m).val.app U
            (SheafOfModules.RingedSite.tensorSection Y.sheaf U ω η)) h := by
  exact ordinaryAction_tensorSection Y.sheaf
    (SheafOfModules.RingedSite.DeRham.formWedge
      (RingedSpace.DeRham.structureMap b.toLRSHom.toShHom) p m) U ω h η

/-- The total right-derived global-sections functor on coefficient-module cochain complexes, with
its source and target derived-category presentations fixed explicitly. -/
noncomputable abbrev globalDerivedFunctor (p : X ⟶ S) :=
  @cochainFunctor
    (RingedSite.ModuleCat.{u} (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
      inferInstance inferInstance
      (RingedSite.Hom.moduleCat_hasDerivedCategory.{u, u, u, u}
        (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
    (coefficientModules p) inferInstance inferInstance
      (ModuleCat.hasDerivedCategory (coefficientRing p))
    (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
    (RingedSite.Hom.moduleGlobalSectionsFunctor_additive.{u, u, u, u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))
    (RingedSite.Hom.moduleGlobalSectionsToModuleDerived_hasRightDerivedFunctor.{u, u, u, u}
      (RingedSpace.DeRham.coefficientSite p.toLRSHom.toShHom))

/-- The existing inverse-image coefficient sheaf, regarded as a ringed space on `X`. -/
noncomputable def coefficientRingedSpace (f : X ⟶ S) : RingedSpace.{u} where
  carrier := X.carrier
  presheaf := (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom).obj
  IsSheaf := (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom).property

/-- Evaluation of compatible coefficient sections on the terminal open. -/
noncomputable abbrev coefficientTopRingMap (f : X ⟶ S) :
    coefficientRing f →+* RingedSpace.globalSectionsRing (coefficientRingedSpace f) :=
  (Limits.limit.π
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).structureSheaf.obj
    (Opposite.op (⊤ : TopologicalSpace.Opens X))).hom

set_option backward.isDefEq.respectTransparency false in
/-- The terminal-open ring comparison, with inverse given by restriction to every open. -/
noncomputable def coefficientTopRingIso (f : X ⟶ S) :
    Limits.limit (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).structureSheaf.obj ≅
      RingCat.of (RingedSpace.globalSectionsRing (coefficientRingedSpace f)) where
  hom := Limits.limit.π
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).structureSheaf.obj
    (Opposite.op (⊤ : TopologicalSpace.Opens X))
  inv := Limits.limit.lift
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).structureSheaf.obj
    { pt := (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).structureSheaf.obj.obj
        (Opposite.op (⊤ : TopologicalSpace.Opens X))
      π :=
        { app := fun U ↦
            (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).structureSheaf.obj.map
              (CategoryTheory.homOfLE (show U.unop ≤ ⊤ from le_top)).op
          naturality := by
            intro U V g
            change _ = _ ≫ _
            rw [← Functor.map_comp]
            congr 1 } }
  hom_inv_id := by
    apply Limits.limit.hom_ext
    intro U
    simp only [Category.assoc, Category.id_comp]
    erw [Limits.limit.lift_π]
    exact Limits.limit.w _
      (CategoryTheory.homOfLE (show U.unop ≤ ⊤ from le_top)).op
  inv_hom_id := by
    simp only [Limits.limit.lift_π]
    change (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).structureSheaf.obj.map
      (𝟙 _) = 𝟙 _
    exact (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom).structureSheaf.obj.map_id _

@[simp]
theorem coefficientTopRingIso_hom (f : X ⟶ S) :
    (coefficientTopRingIso f).hom.hom = coefficientTopRingMap f := rfl

/-- The associated-module functor over the actual global coefficient ring. -/
noncomputable abbrev coefficientAssociated (f : X ⟶ S) :=
  RingedSpace.Module.Associated.functor (coefficientTopRingMap f)

set_option backward.isDefEq.respectTransparency false in
/-- Compatible sections are determined by their value on the terminal open; the inverse
restricts that value to every open. Both maps are displayed, rather than selected. -/
noncomputable def coefficientSectionsTopIsoApp (f : X ⟶ S)
    (M : RingedSpace.DeRham.Modules f.toLRSHom.toShHom) :
    (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).obj M ≅
    (RingedSpace.moduleGlobalSectionsRestrictionFunctor
      (coefficientRingedSpace f) (coefficientTopRingMap f)).obj M where
  hom := Limits.limit.π (RingedSite.Hom.moduleGlobalSectionsDiagram
    (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M)
      (Opposite.op (⊤ : TopologicalSpace.Opens X))
  inv := Limits.limit.lift
    (RingedSite.Hom.moduleGlobalSectionsDiagram
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M)
    { pt := (RingedSite.Hom.moduleGlobalSectionsDiagram
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M).obj
          (Opposite.op (⊤ : TopologicalSpace.Opens X))
      π :=
        { app := fun U ↦ (RingedSite.Hom.moduleGlobalSectionsDiagram
            (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M).map
              (CategoryTheory.homOfLE (show U.unop ≤ ⊤ from le_top)).op
          naturality := by
            intro U V g
            change (RingedSite.Hom.moduleGlobalSectionsDiagram
                (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M).map _ =
              (RingedSite.Hom.moduleGlobalSectionsDiagram
                (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M).map _ ≫
              (RingedSite.Hom.moduleGlobalSectionsDiagram
                (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M).map g
            rw [← Functor.map_comp]
            congr 1 } }
  hom_inv_id := by
    apply Limits.limit.hom_ext
    intro U
    simp only [Category.assoc, Category.id_comp]
    erw [Limits.limit.lift_π]
    exact Limits.limit.w
      (RingedSite.Hom.moduleGlobalSectionsDiagram
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M)
      (CategoryTheory.homOfLE (show U.unop ≤ ⊤ from le_top)).op
  inv_hom_id := by
    simp only [Limits.limit.lift_π]
    change (RingedSite.Hom.moduleGlobalSectionsDiagram
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M).map (𝟙 _) = 𝟙 _
    exact (RingedSite.Hom.moduleGlobalSectionsDiagram
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M).map_id _

/-- The terminal-open comparison commutes with sheaf morphisms. -/
theorem coefficientSectionsTopIsoApp_naturality (f : X ⟶ S)
    {M N : RingedSpace.DeRham.Modules f.toLRSHom.toShHom} (g : M ⟶ N) :
    (RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom)).map g ≫
        (coefficientSectionsTopIsoApp f N).hom =
      (coefficientSectionsTopIsoApp f M).hom ≫
        (RingedSpace.moduleGlobalSectionsRestrictionFunctor
          (coefficientRingedSpace f) (coefficientTopRingMap f)).map g := by
  exact Limits.limMap_π
    (RingedSite.Hom.moduleGlobalSectionsDiagramMap
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) g)
    (Opposite.op (⊤ : TopologicalSpace.Opens X))

/-- The ordinary sections comparison as a natural isomorphism. Its forward map
is evaluation of a compatible family on the terminal open. -/
noncomputable def coefficientSectionsTopIso (f : X ⟶ S) :
    RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) ≅
      RingedSpace.moduleGlobalSectionsRestrictionFunctor
        (coefficientRingedSpace f) (coefficientTopRingMap f) :=
  NatIso.ofComponents (coefficientSectionsTopIsoApp f)
    (fun g ↦ coefficientSectionsTopIsoApp_naturality f g)

/-- Evaluation at the terminal open is the prescribed limit projection. -/
@[simp]
theorem coefficientSectionsTopIso_hom_app (f : X ⟶ S)
    (M : RingedSpace.DeRham.Modules f.toLRSHom.toShHom) :
    (coefficientSectionsTopIso f).hom.app M =
      Limits.limit.π (RingedSite.Hom.moduleGlobalSectionsDiagram
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M)
        (Opposite.op (⊤ : TopologicalSpace.Opens X)) := rfl

/-- The inverse comparison restricts a terminal section to each open. -/
@[reassoc (attr := simp)]
theorem coefficientSectionsTopIso_inv_π (f : X ⟶ S)
    (M : RingedSpace.DeRham.Modules f.toLRSHom.toShHom)
    (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    (coefficientSectionsTopIso f).inv.app M ≫
        Limits.limit.π (RingedSite.Hom.moduleGlobalSectionsDiagram
          (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M) U =
      (RingedSite.Hom.moduleGlobalSectionsDiagram
        (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) M).map
          (CategoryTheory.homOfLE (show U.unop ≤ ⊤ from le_top)).op := by
  exact Limits.limit.lift_π _ U

/-- The ordinary associated-module/global-sections adjunction, with the existing compatible
sections model as its right adjoint. -/
noncomputable def coefficientSectionsAdjunction (f : X ⟶ S) :
    coefficientAssociated f ⊣ RingedSite.Hom.moduleGlobalSectionsFunctor.{u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom) :=
  (RingedSpace.Module.Associated.adjunction (coefficientTopRingMap f)).ofNatIsoRight
    (NatIso.ofComponents (coefficientSectionsTopIsoApp f)
      (fun g ↦ coefficientSectionsTopIsoApp_naturality f g)).symm

/-- Associated modules form an additive functor, by the ordinary adjunction. -/
instance coefficientAssociated_additive (f : X ⟶ S) :
    (coefficientAssociated f).Additive := by
  exact @CategoryTheory.Adjunction.left_adjoint_additive _ _ _ _ _ _ _ _
    (coefficientSectionsAdjunction f)
    (RingedSite.Hom.moduleGlobalSectionsFunctor_additive.{u, u, u, u}
      (RingedSpace.DeRham.coefficientSite f.toLRSHom.toShHom))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical pairing on derived coefficient sections. It uses the ordinary
associated-module adjunction and the native K-flat tensor producer, without an ambient
monoidal structure on the derived category or a strong ordinary localization. -/
noncomputable def canonicalCoefficientPairing (f : X ⟶ S)
    (K L : CochainComplex (RingedSpace.DeRham.Modules f.toLRSHom.toShHom) ℤ) :
    (globalDerivedFunctor f).obj K ⊗[coefficientRing f]^L
      (globalDerivedFunctor f).obj L ⟶ (globalDerivedFunctor f).obj (K ⊗ L) :=
  RingedSite.Hom.ModuleSections.Pairing.derivedPairing
    (associatedAdditive := coefficientAssociated_additive f)
    (associatedMonoidal := RingedSpace.Module.Associated.functorMonoidal
      (coefficientTopRingMap f))
    (associatedColimits := (coefficientSectionsAdjunction f).leftAdjoint_preservesColimits)
    (associatedSmallColimits := (coefficientSectionsAdjunction f).leftAdjoint_preservesColimits)
    (RingedSpace.DeRham.coefficients f.toLRSHom.toShHom)
    (coefficientAssociated f) (coefficientSectionsAdjunction f) K L

/-- The derived global-sections object of the integer-extended relative de Rham complex. -/
noncomputable abbrev globalDerivedObject (p : X ⟶ S) :=
  (globalDerivedFunctor p).obj (extendedDeRhamComplex p)

/-- The degreewise relative de Rham cup product induced by derived global sections and wedge
multiplication. -/
noncomputable def cohomologyCupProduct (p : X ⟶ S) (i j : ℤ) :
    cohomology p i ⊗ cohomology p j ⟶ cohomology p (i + j) :=
  CategoryTheory.kFlatDerivedCohomologyProductWith
      (hD := ModuleCat.hasDerivedCategory (coefficientRing p)) i j
      (globalDerivedObject p) (globalDerivedObject p) ≫
    (DerivedCategory.homologyFunctor (coefficientModules p) (i + j)).map
      (canonicalCoefficientPairing p (extendedDeRhamComplex p) (extendedDeRhamComplex p) ≫
        (globalDerivedFunctor p).map (extendedWedge p))

/-- The actual brutal truncation of the integer de Rham complex. -/
abbrev truncatedDeRhamComplex (f : X ⟶ S) (p : ℤ) :=
  CochainComplex.Brutal.Stage.obj (extendedDeRhamComplex f) p

/-- Wedge on each active tensor summand, with zero on the other summands.
The target cutoff is the sum of the two source cutoffs. -/
def truncatedWedgeComponent (f : X ⟶ S) (p q n : ℤ) :
    (HomologicalComplex.tensorObj (truncatedDeRhamComplex f p)
      (truncatedDeRhamComplex f q)).X n ⟶ (truncatedDeRhamComplex f (p + q)).X n :=
  HomologicalComplex.mapBifunctorDesc fun i j h ↦
    if hi : p ≤ i then
      if hj : q ≤ j then
        ((CochainComplex.Brutal.Stage.xIso (extendedDeRhamComplex f) p i hi).hom ⊗ₘ
          (CochainComplex.Brutal.Stage.xIso (extendedDeRhamComplex f) q j hj).hom) ≫
        HomologicalComplex.ιTensorObj (extendedDeRhamComplex f)
          (extendedDeRhamComplex f) i j n h ≫ (extendedWedge f).f n ≫
        (CochainComplex.Brutal.Stage.xIso (extendedDeRhamComplex f) (p + q) n
          (by
            have hn : i + j = n := h
            omega)).inv
      else 0
    else 0

/-- The Leibniz rule restricts to brutal truncations. -/
theorem truncatedWedgeComponent_comm (f : X ⟶ S) (p q i j : ℤ)
    (h : (up ℤ).Rel i j) :
    truncatedWedgeComponent f p q i ≫ (truncatedDeRhamComplex f (p + q)).d i j =
      (HomologicalComplex.tensorObj (truncatedDeRhamComplex f p)
        (truncatedDeRhamComplex f q)).d i j ≫ truncatedWedgeComponent f p q j := sorry

/-- Multiplication of truncated complexes, constructed before taking hypercohomology. -/
def truncatedWedge (f : X ⟶ S) (p q : ℤ) :
    HomologicalComplex.tensorObj (truncatedDeRhamComplex f p)
      (truncatedDeRhamComplex f q) ⟶ truncatedDeRhamComplex f (p + q) :=
  HomologicalComplex.Hom.mk (truncatedWedgeComponent f p q)
    (truncatedWedgeComponent_comm f p q)

/-- Module-valued hypercohomology of the actual truncated complex. -/
abbrev truncatedCohomologyObject (f : X ⟶ S) (p n : ℤ) :=
  (DerivedCategory.homologyFunctor (coefficientModules f) n).obj
    ((globalDerivedFunctor f).obj (truncatedDeRhamComplex f p))

/-- The truncated cup morphism uses derived coefficient pairing followed by truncated wedge. -/
def truncatedCupMorphism (f : X ⟶ S) (p q i j : ℤ) :
    truncatedCohomologyObject f p i ⊗ truncatedCohomologyObject f q j ⟶
      truncatedCohomologyObject f (p + q) (i + j) :=
  CategoryTheory.kFlatDerivedCohomologyProductWith
      (hD := ModuleCat.hasDerivedCategory (coefficientRing f)) i j
      ((globalDerivedFunctor f).obj (truncatedDeRhamComplex f p))
      ((globalDerivedFunctor f).obj (truncatedDeRhamComplex f q)) ≫
    (DerivedCategory.homologyFunctor (coefficientModules f) (i + j)).map
      (canonicalCoefficientPairing f (truncatedDeRhamComplex f p)
        (truncatedDeRhamComplex f q) ≫
        (globalDerivedFunctor f).map (truncatedWedge f p q))

/-- The relative de Rham cup product is associative, with the canonical reassociation of degrees. -/
theorem cohomologyCupProduct_assoc (p : X ⟶ S)
    (i j k : ℤ) :
    (cohomologyCupProduct p i j ▷ cohomology p k) ≫
        cohomologyCupProduct p (i + j) k =
      (α_ (cohomology p i) (cohomology p j) (cohomology p k)).hom ≫
        (cohomology p i ◁ cohomologyCupProduct p j k) ≫
        cohomologyCupProduct p i (j + k) ≫
        eqToHom (congrArg (cohomology p) (add_assoc i j k).symm) := sorry

/-- The relative de Rham cup product is graded commutative with its Koszul sign. -/
theorem cohomologyCupProduct_gradedComm (p : X ⟶ S)
    (i j : ℤ) :
    cohomologyCupProduct p i j =
      (i * j).negOnePow •
        ((β_ (cohomology p i) (cohomology p j)).hom ≫
          cohomologyCupProduct p j i ≫
          eqToHom (congrArg (cohomology p) (add_comm j i))) := sorry

end AlgebraicGeometry.Scheme.DeRham
