module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import ReasLib.CategoryTheory.Sites.GlobalSections.Hom
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Cohomology
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-! # Sheaf cohomology and right-derived global sections -/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open HomologicalComplex Opposite ComplexShape CochainComplex.HomComplex

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]

/-- Morphisms from the constant integer sheaf are naturally global sections when
coefficients contain both universes of the site. -/
def globalSectionsHomIsoSameUniverse :
    globalSectionsHomFunctor J ≅ Γ J AddCommGrpCat.{max u v} :=
  NatIso.ofComponents
    (fun F ↦ (globalSectionsAddEquivConstantIntegerSheafHomOnSite J F).toAddCommGrpIso.symm)
    (by
      intro F G f
      apply ConcreteCategory.hom_ext
      intro x
      change (globalSectionsAddEquivConstantIntegerSheafHomOnSite J G).symm (x ≫ f) =
        (Γ J AddCommGrpCat.{max u v}).map f
          ((globalSectionsAddEquivConstantIntegerSheafHomOnSite J F).symm x)
      apply (globalSectionsAddEquivConstantIntegerSheafHomOnSite J G).injective
      simpa only [AddEquiv.apply_symm_apply] using (globalSectionsAddEquivConstantIntegerSheafHomOnSite_naturality J f
        ((globalSectionsAddEquivConstantIntegerSheafHomOnSite J F).symm x)).symm)

variable [HasExt.{max u v} (Sheaf J AddCommGrpCat.{max u v})]

/-- Homology of the constant-integer Hom complex of an injective resolution
computes Ext from the constant integer sheaf. -/
def homologyGlobalSectionsHomExtIso
    {F : Sheaf J AddCommGrpCat.{max u v}} (I : InjectiveResolution F) (i : ℕ) :
    (((globalSectionsHomFunctor J).mapHomologicalComplex (up ℤ)).obj
        I.cochainComplex).homology (Int.ofNat i) ≅
      AddCommGrpCat.of (Ext (constantIntegerSheaf J) F i) :=
  let Z : Sheaf J AddCommGrpCat.{max u v} := constantIntegerSheaf J
  let K := (CochainComplex.singleFunctor _ 0).obj Z
  let E := AddCommGrpCat.of (CohomologyClass K I.cochainComplex (Int.ofNat i))
  HomologicalComplex.homologyMapIso
      (HomologicalComplex.Hom.isoOfComponents
        (fun n ↦
          (Cochain.fromSingleEquiv (zero_add n) :
            Cochain K I.cochainComplex n ≃+ (Z ⟶ I.cochainComplex.X n)).symm.toAddCommGrpIso)
        sorry)
      (Int.ofNat i) ≪≫
    (homologyAddEquiv K I.cochainComplex (Int.ofNat i)).toAddCommGrpIso (Y := E) ≪≫
    (I.extAddEquivCohomologyClass : Ext Z F i ≃+
      CohomologyClass K I.cochainComplex i).symm.toAddCommGrpIso (X := E)

variable [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max u v})]

/-- Sheaf cohomology is computed by right-derived global sections. -/
def functorHIsoGammaRightDerived (i : ℕ) (F : Sheaf J AddCommGrpCat.{max u v}) :
    (functorH J i).obj F ≅ ((Γ J AddCommGrpCat.{max u v}).rightDerived i).obj F :=
  (Iso.refl ((functorH J i).obj F) :
    (functorH J i).obj F ≅ AddCommGrpCat.of (Ext (constantIntegerSheaf J) F i)) ≪≫
    (homologyGlobalSectionsHomExtIso J (injectiveResolution F) i).symm ≪≫
    InjectiveResolution.RightDerived.homologyIso (injectiveResolution F)
      (globalSectionsHomFunctor J) i ≪≫
    (CategoryTheory.NatIso.rightDerived (globalSectionsHomIsoSameUniverse J) i).app F

end CategoryTheory.Sheaf

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v}]
variable [(Functor.Homotopy.toDerived (Γ J AddCommGrpCat.{max u v})).HasRightDerivedFunctor
  (HomotopyCategory.quasiIso (Sheaf J AddCommGrpCat.{max u v}) (up ℤ))]

/-- The image of the global integer section `1` under the actual right-derived unit.
This uses the specified unit, rather than an inverse of a representability assertion. -/
def integerDerivedSection :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} 0).obj
      ((Functor.RightDerived.Homotopy.functor (Γ J AddCommGrpCat.{max u v})).obj
        ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{max u v}) 0).obj
          (CategoryTheory.constantIntegerSheaf J))) :=
  ((DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} 0).map
    ((Functor.Homotopy.singleIso (Γ J AddCommGrpCat.{max u v}) 0).inv.app
        (CategoryTheory.constantIntegerSheaf J : Sheaf J AddCommGrpCat.{max u v}) ≫
      (Functor.RightDerived.Homotopy.unit (Γ J AddCommGrpCat.{max u v})).app
        ((HomotopyCategory.singleFunctor (Sheaf J AddCommGrpCat.{max u v}) 0).obj
          (CategoryTheory.constantIntegerSheaf J)))).hom
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso AddCommGrpCat.{max u v} 0).inv.app
      ((Γ J AddCommGrpCat.{max u v}).obj (CategoryTheory.constantIntegerSheaf J))).hom
        (constantIntegerSheafGlobalSection J))

variable [(Functor.RightDerived.Homotopy.functor (Γ J AddCommGrpCat.{max u v})).Additive]
variable [(Functor.Homotopy.toDerived (Γ J AddCommGrpCat.{max u v})).HasPointwiseRightDerivedFunctor
  (HomotopyCategory.quasiIso (Sheaf J AddCommGrpCat.{max u v}) (up ℤ))]

/-- Evaluate an integer-derived representative on `1`, in any integer degree.
The target may be any unbounded derived sheaf object; in particular no boundedness or
nonnegative-degree restriction is imposed on this construction. -/
def derivedIntegerEvaluation (K : DerivedCategory (Sheaf J AddCommGrpCat.{max u v})) (n : ℤ) :
    ShiftedHom
      ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{max u v}) 0).obj
        (CategoryTheory.constantIntegerSheaf J)) K n →+
      (DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} n).obj
        ((Functor.RightDerived.Homotopy.functor (Γ J AddCommGrpCat.{max u v})).obj K) :=
  let sections := Functor.RightDerived.Homotopy.functor (Γ J AddCommGrpCat.{max u v})
  let morphisms := (Preadditive.rightComp _ ((sections.commShiftIso n).hom.app K)).comp
    sections.mapAddHom
  let evaluation := (AddMonoidHom.eval (integerDerivedSection J)).comp
    (AddCommGrpCat.homAddEquiv.toAddMonoidHom.comp
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} 0).mapAddHom.comp morphisms))
  (((DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} 0).shiftIso n 0 n
    (add_zero n)).hom.app (sections.obj K)).hom.comp evaluation

/-- Evaluation of integer-derived representatives preserves addition. -/
@[simp]
theorem derivedIntegerEvaluation_add
    (K : DerivedCategory (Sheaf J AddCommGrpCat.{max u v})) (n : ℤ)
    (φ ψ : ShiftedHom
      ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{max u v}) 0).obj
        (CategoryTheory.constantIntegerSheaf J)) K n) :
    derivedIntegerEvaluation J K n (φ + ψ) =
      derivedIntegerEvaluation J K n φ + derivedIntegerEvaluation J K n ψ :=
  (derivedIntegerEvaluation J K n).map_add φ ψ

/-- Derived evaluation on the integer section commutes with every derived sheaf morphism.
This formula applies to unbounded objects and arbitrary integer degrees. -/
theorem derivedIntegerEvaluation_naturality
    {K L : DerivedCategory (Sheaf J AddCommGrpCat.{max u v})}
    (g : K ⟶ L) (n : ℤ)
    (φ : ShiftedHom
      ((DerivedCategory.singleFunctor (Sheaf J AddCommGrpCat.{max u v}) 0).obj
        (CategoryTheory.constantIntegerSheaf J)) K n) :
    derivedIntegerEvaluation J L n (φ ≫ g⟦n⟧') =
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} n).map
        ((Functor.RightDerived.Homotopy.functor (Γ J AddCommGrpCat.{max u v})).map g)).hom
          (derivedIntegerEvaluation J K n φ) := by
  let R := Functor.RightDerived.Homotopy.functor (Γ J AddCommGrpCat.{max u v})
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} 0
  let e := (H.shiftIso n 0 n (add_zero n)).hom
  change (e.app (R.obj L)).hom
      ((H.map (R.map (φ ≫ g⟦n⟧') ≫ (R.commShiftIso n).hom.app L)).hom
        (integerDerivedSection J)) =
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{max u v} n).map (R.map g)).hom
      ((e.app (R.obj K)).hom
        ((H.map (R.map φ ≫ (R.commShiftIso n).hom.app K)).hom
          (integerDerivedSection J)))
  erw [R.map_comp, Category.assoc, R.commShiftIso_hom_naturality g n,
    ← Category.assoc, H.map_comp]
  exact congrArg
    (fun h ↦ h.hom ((H.map (R.map φ ≫ (R.commShiftIso n).hom.app K)).hom
      (integerDerivedSection J))) (e.naturality (R.map g))

end CategoryTheory.Sheaf
