module

public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.Presheaf
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.Algebra.Homology.Embedding.UpNat
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat.Homology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.Injective
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Properties
public import ReasLib.Topology.Opens.Cover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module-valued Cech and derived sections functors

This file owns the coefficient-functor layer shared by Cech delta functors and Cech-to-derived
comparisons. It contains no comparison choices: the Cech complex, its ordinary cohomology, its
bounded-derived realization, and bounded-derived sections are all canonical functor expressions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech

variable {X : RingedSpace.{u}} (U : Opens X.carrier)
variable {ι : Type u} (cover : ι → Over U)

/-- The module-valued Cech complex of a family over an open subset, functorial in the module
sheaf. -/
@[stacks 01EQ "module Cech comparison source complex"]
abbrev complex :
    X.Modules ⥤ CochainComplex (ModuleCat (sectionsRingOnOpen X U)) ℕ :=
  SheafOfModules.forget X.ringCatSheaf ⋙
    Presheaf.complex U cover

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a section to every degree-zero intersection of the Čech nerve. This is defined
for any family; the covering condition is needed only for the cohomology assertion. -/
noncomputable def sectionsToCechZero (F : X.Modules) :
    (moduleSectionsEvaluationFunctor X U).obj F ⟶ ((complex U cover).obj F).X 0 := by
  change (moduleSectionsEvaluationFunctor X U).obj F ⟶
    ∏ᶜ fun i : SheafOfModules.RingedSite.Cech.Index U cover 0 ↦
      SheafOfModules.RingedSite.Cech.moduleSummand X.ringCatSheaf U cover F.val 0 i
  exact Limits.Pi.lift fun i ↦
    ConcreteCategory.ofHom (C := ModuleCat (sectionsRingOnOpen X U))
      (X := (moduleSectionsEvaluationFunctor X U).obj F)
      (Y := SheafOfModules.RingedSite.Cech.moduleSummand X.ringCatSheaf U cover F.val 0 i)
      { toFun := fun s ↦ F.val.map
          (((Limits.FormalCoproduct.mk _ cover).cech.obj
            (op (SimplexCategory.mk 0))).obj i).hom.op s
        map_add' := fun _ _ ↦ map_add _ _ _
        map_smul' := fun r s ↦ by
          rw [F.val.map_smul]
          let V : Over U := ((Limits.FormalCoproduct.mk _ cover).cech.obj
            (op (SimplexCategory.mk 0))).obj i
          change (X.ringCatSheaf.obj.map V.hom.op) r • (F.val.map V.hom.op s) =
            (X.ringCatSheaf.obj.map
              ((Over.forget U).map
                ((SheafOfModules.RingedSite.overInitial U).to (op V)).unop).op) r •
              (F.val.map V.hom.op s)
          rw [show V.hom.op = ((Over.forget U).map
            ((SheafOfModules.RingedSite.overInitial U).to (op V)).unop).op from
              Subsingleton.elim _ _]
          rfl }

set_option backward.isDefEq.respectTransparency false in
/-- The restriction family is a Čech cocycle. -/
theorem sectionsToCechZero_comp_d (F : X.Modules) :
    sectionsToCechZero U cover F ≫ ((complex U cover).obj F).d 0 1 = 0 := by
  let E := (FormalCoproduct.mk _ cover).cech
  let P := (Presheaf.sections U).obj F.val
  change sectionsToCechZero U cover F ≫
    AlgebraicTopology.AlternatingCofaceMapComplex.objD
      ((FormalCoproduct.cosimplicialObjectFunctor E).obj P) 0 = 0
  unfold AlgebraicTopology.AlternatingCofaceMapComplex.objD
  change sectionsToCechZero U cover F ≫
    (∑ i : Fin 2, (-1 : ℤ) ^ i.val •
      ((FormalCoproduct.cosimplicialObjectFunctor E).obj P).δ i) = 0
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    one_smul, neg_smul, Preadditive.comp_add, Preadditive.comp_neg]
  rw [← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc]
  change _ ≫ (Pi.lift _ ≫ Pi.π _ i) = _ ≫ (Pi.lift _ ≫ Pi.π _ i)
  simp only [Pi.lift_π, ← Category.assoc, sectionsToCechZero, id_eq, Pi.lift_π]
  erw [Pi.lift_π, Pi.lift_π]
  ext s
  let f0 := ((Functor.rightOp E).map (SimplexCategory.δ (0 : Fin 2))).unop
  let f1 := ((Functor.rightOp E).map (SimplexCategory.δ (1 : Fin 2))).unop
  change F.val.map ((Over.forget U).map (f0.φ i)).op
      (F.val.map ((E.obj (op (SimplexCategory.mk 0))).obj (f0.f i)).hom.op s) =
    F.val.map ((Over.forget U).map (f1.φ i)).op
      (F.val.map ((E.obj (op (SimplexCategory.mk 0))).obj (f1.f i)).hom.op s)
  erw [← F.val.map_comp_apply, ← F.val.map_comp_apply]
  have hmap :
      ((E.obj (op (SimplexCategory.mk 0))).obj (f0.f i)).hom.op ≫
          ((Over.forget U).map (f0.φ i)).op =
        ((E.obj (op (SimplexCategory.mk 0))).obj (f1.f i)).hom.op ≫
          ((Over.forget U).map (f1.φ i)).op := Subsingleton.elim _ _
  exact congrArg
    (fun f : op U ⟶ op (((E.obj (op (SimplexCategory.mk 1))).obj i).left) ↦
      F.val.map f s) hmap

set_option backward.isDefEq.respectTransparency false in
/-- The Čech augmentation commutes with a morphism of coefficient sheaves. -/
theorem sectionsToCechZero_naturality {F G : X.Modules} (f : F ⟶ G) :
    (moduleSectionsEvaluationFunctor X U).map f ≫ sectionsToCechZero U cover G =
      sectionsToCechZero U cover F ≫ ((complex U cover).map f).f 0 := by
  apply Pi.hom_ext
  intro i
  simp only [Category.assoc]
  change _ ≫ (Pi.lift _ ≫ Pi.π _ i) = _ ≫ (CategoryTheory.Limits.Pi.map _ ≫ Pi.π _ i)
  simp only [Pi.lift_π, Pi.map_π, ← Category.assoc, sectionsToCechZero, id_eq, Pi.lift_π]
  erw [Pi.lift_π]
  ext s
  let V : Over U := ((FormalCoproduct.mk _ cover).cech.obj
    (op (SimplexCategory.mk 0))).obj i
  change G.val.map V.hom.op (f.val.app (op U) s) =
    f.val.app (op V.left) (F.val.map V.hom.op s)
  exact (PresheafOfModules.naturality_apply f.val V.hom.op s).symm

/-- The canonical augmentation from sections in degree zero to the Čech complex. -/
noncomputable def sectionsToCech (F : X.Modules) :
    (CochainComplex.single₀ (ModuleCat (sectionsRingOnOpen X U))).obj
        ((moduleSectionsEvaluationFunctor X U).obj F) ⟶ (complex U cover).obj F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨sectionsToCechZero U cover F, sectionsToCechZero_comp_d U cover F⟩

set_option backward.isDefEq.respectTransparency false in
/-- The module-valued Cech complex is zero-morphism preserving after forgetting scalars. -/
instance complex_preservesZeroMorphisms :
    (complex U cover).PreservesZeroMorphisms := by
  constructor
  intro F G
  ext n : 1
  change Limits.Pi.map (fun i : SheafOfModules.RingedSite.Cech.Index U cover n ↦
    (0 : SheafOfModules.RingedSite.Cech.moduleSummand X.ringCatSheaf U cover F.val n i ⟶
      SheafOfModules.RingedSite.Cech.moduleSummand X.ringCatSheaf U cover G.val n i)) = 0
  apply Limits.Pi.hom_ext
  intro i
  simp only [Limits.Pi.map_π, zero_comp, comp_zero]

/-- The extended integer-indexed Cech row functor on module sheaves over a ringed space. -/
abbrev extended (X : RingedSpace.{u}) (𝒰 : ι → Opens X.carrier) :
    X.Modules ⥤ CochainComplex (ModuleCat (RingedSpace.globalSectionsRing X)) ℤ :=
  complex (⊤ : Opens X.carrier)
      (fun i ↦ Over.mk (Opens.leTop (𝒰 i))) ⋙
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat (RingedSpace.globalSectionsRing X))

set_option backward.isDefEq.respectTransparency false in
/-- The extended Cech row functor preserves zero morphisms. -/
instance extended_preservesZeroMorphisms
    (X : RingedSpace.{u}) (𝒰 : ι → Opens X.carrier) :
    (extended X 𝒰).PreservesZeroMorphisms := by
  dsimp only [extended]
  infer_instance

/-- Degree-`p` module-valued Cech cohomology, functorial in the module sheaf. -/
@[stacks 01EQ "module Cech cohomology functor"]
abbrev cohomologyFunctor (p : ℕ) :
    X.Modules ⥤ ModuleCat (sectionsRingOnOpen X U) :=
  complex U cover ⋙
    HomologicalComplex.homologyFunctor
      (ModuleCat (sectionsRingOnOpen X U)) (ComplexShape.up ℕ) p

/-- The degree-`p` module-valued Cech cohomology of a presheaf module. -/
@[stacks 01EQ "presheaf module Cech cohomology"]
abbrev presheafCohomology (F : X.PresheafModules) (p : ℕ) :
    ModuleCat (sectionsRingOnOpen X U) :=
  Presheaf.cohomology U cover F p

/-- The degree-`p` module-valued Cech cohomology of a module sheaf. -/
@[stacks 01EQ "module Cech cohomology object"]
abbrev cohomology (F : X.Modules) (p : ℕ) :
    ModuleCat (sectionsRingOnOpen X U) :=
  (cohomologyFunctor U cover p).obj F

/-- The Cech complex, extended by zero and localized in the bounded-below derived category. -/
@[stacks 01EQ "derived module Cech source"]
abbrev derivedSource :
    X.Modules ⥤ DerivedCategory.Plus (ModuleCat (sectionsRingOnOpen X U)) :=
  complex U cover ⋙
    CochainComplex.Plus.extendNat (ModuleCat (sectionsRingOnOpen X U)) ⋙
    DerivedCategory.Plus.Q

-- Use the proved injective derivability structure when choosing derived-section data.
local instance : EnoughInjectives X.Modules :=
  SheafOfModules.LargeSite.enoughInjectives _ X.ringCatSheaf

local instance sections_hasRightDerivedFunctor :
    (moduleSectionsEvaluationFunctor X U).toBoundedBelowDerived.HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso X.Modules) := by
  exact @Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _ _ _
    (moduleSectionsEvaluationFunctor X U).toBoundedBelowDerived _
    ((HomotopyCategory.Plus.localizerMorphism_derives
      (moduleSectionsEvaluationFunctor X U).toBoundedBelowDerived).hasPointwiseRightDerivedFunctor)

/-- Bounded-below derived sections on `U`, restricted to module sheaves placed in degree zero. -/
@[stacks 01EQ "derived module cohomology target"]
abbrev derivedTarget :
    X.Modules ⥤ DerivedCategory.Plus (ModuleCat (sectionsRingOnOpen X U)) :=
  DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙
    Functor.RightDerived.Bounded.functor (moduleSectionsEvaluationFunctor X U)

/-- The degree-`p` cohomology functor of canonical bounded-below derived sections on `U`. The
integer grading is shared directly with the derived category; Cech delta functors specialize it
to `(p : ℤ)` for `p : ℕ`. -/
@[stacks 01EQ "bounded-derived module cohomology"]
abbrev derivedCohomologyFunctor (p : ℤ) :
    X.Modules ⥤ ModuleCat (sectionsRingOnOpen X U) :=
  Functor.RightDerived.Bounded.degree (moduleSectionsEvaluationFunctor X U) p



end AlgebraicGeometry.RingedSpace.ModuleCech
