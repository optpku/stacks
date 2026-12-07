module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Whiskering
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Comparison

/-!
# Specified integer coefficients for abelian sheaves

The scalar action is the canonical integer action on the original additive group.
In particular, preservation of injectives below uses an equivalence, not restriction
of scalars from an arbitrary coefficient ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

noncomputable section

universe u v

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.Etale.AbelianCoefficientComparison

/-- Equip the same additive group with its canonical integer action. -/
def integerCoefficients : AddCommGrpCat.{v} ⥤ ModuleCat.{v} ℤ where
  obj A := ModuleCat.of ℤ A
  map f := ModuleCat.ofHom f.hom.toIntLinearMap

/-- Identity on the carrier, compatible with the unique integer action. -/
def integerCounitIso (M : ModuleCat.{v} ℤ) :
    integerCoefficients.obj ((forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).obj M) ≅ M :=
  ModuleCat.isoMk (Iso.refl _) (fun n => by
    ext x
    change M.isModule.smul n x = _
    exact int_smul_eq_zsmul M.isModule n x)

/-- The specified coefficient equivalence retains the carrier in both directions. -/
def coefficientEquivalence : AddCommGrpCat.{v} ≌ ModuleCat.{v} ℤ where
  functor := integerCoefficients
  inverse := forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}
  unitIso := NatIso.ofComponents (fun A => Iso.refl A) (fun _ => rfl)
  counitIso := NatIso.ofComponents integerCounitIso (fun _ => by ext x; rfl)
  functor_unitIso_comp A := by ext x; rfl

instance integerCoefficients_isEquivalence : integerCoefficients.IsEquivalence :=
  by
  change coefficientEquivalence.functor.IsEquivalence
  exact coefficientEquivalence.isEquivalence_functor

/-- Lift the integer ring to the coefficient universe through its specified ring equivalence. -/
def liftedCoefficientEquivalence : AddCommGrpCat.{v} ≌ ModuleCat.{v} (ULift.{v} ℤ) :=
  coefficientEquivalence.trans
    (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ULift.ringEquiv : ULift.{v} ℤ ≃+* ℤ))

instance liftedCoefficientFunctor_isEquivalence :
    liftedCoefficientEquivalence.functor.IsEquivalence :=
  liftedCoefficientEquivalence.isEquivalence_functor

instance liftedCoefficientInverse_isEquivalence :
    liftedCoefficientEquivalence.inverse.IsEquivalence :=
  liftedCoefficientEquivalence.isEquivalence_inverse

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

instance (priority := 3000) liftedFunctor_hasSheafCompose :
    J.HasSheafCompose liftedCoefficientEquivalence.{v}.functor :=
  hasSheafCompose_of_preservesLimitsOfSize (J := J)
    (F := liftedCoefficientEquivalence.{v}.functor)

instance (priority := 3000) liftedInverse_hasSheafCompose :
    J.HasSheafCompose liftedCoefficientEquivalence.{v}.inverse :=
  hasSheafCompose_of_preservesLimitsOfSize (J := J)
    (F := liftedCoefficientEquivalence.{v}.inverse)

/-- Canonical integer-module coefficients on a sheaf, without sheafification. -/
abbrev toIntegerSheaf : Sheaf J AddCommGrpCat.{v} ⥤ Sheaf J (ModuleCat.{v} (ULift.{v} ℤ)) :=
  @sheafCompose C _ AddCommGrpCat.{v} _ (ModuleCat.{v} (ULift.{v} ℤ)) _ J
    liftedCoefficientEquivalence.{v}.functor (liftedFunctor_hasSheafCompose J)

/-- Forget only the specified integer action. -/
abbrev toAbelianSheaf : Sheaf J (ModuleCat.{v} (ULift.{v} ℤ)) ⥤ Sheaf J AddCommGrpCat.{v} :=
  @sheafCompose C _ (ModuleCat.{v} (ULift.{v} ℤ)) _ AddCommGrpCat.{v} _ J
    liftedCoefficientEquivalence.{v}.inverse (liftedInverse_hasSheafCompose J)

/-- Integer-module sheaves and abelian sheaves, with specified underlying carriers. -/
def sheafEquivalence : Sheaf J AddCommGrpCat.{v} ≌ Sheaf J (ModuleCat.{v} (ULift.{v} ℤ)) where
  functor := toIntegerSheaf J
  inverse := toAbelianSheaf J
  unitIso := NatIso.ofComponents (fun F =>
    { hom := ⟨((Functor.rightUnitor F.obj).symm ≪≫
          Functor.isoWhiskerLeft F.obj liftedCoefficientEquivalence.{v}.unitIso ≪≫
          (Functor.associator F.obj _ _).symm).hom⟩
      inv := ⟨((Functor.rightUnitor F.obj).symm ≪≫
          Functor.isoWhiskerLeft F.obj liftedCoefficientEquivalence.{v}.unitIso ≪≫
          (Functor.associator F.obj _ _).symm).inv⟩
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl })
    (fun _ => by ext U x; rfl)
  counitIso := NatIso.ofComponents (fun F =>
    { hom := ⟨(Functor.associator F.obj _ _ ≪≫
          Functor.isoWhiskerLeft F.obj liftedCoefficientEquivalence.{v}.counitIso ≪≫
          Functor.rightUnitor F.obj).hom⟩
      inv := ⟨(Functor.associator F.obj _ _ ≪≫
          Functor.isoWhiskerLeft F.obj liftedCoefficientEquivalence.{v}.counitIso ≪≫
          Functor.rightUnitor F.obj).inv⟩
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl })
    (fun _ => by ext U x; rfl)
  functor_unitIso_comp F := by ext U x; rfl

instance toIntegerSheaf_isEquivalence : (toIntegerSheaf J).IsEquivalence :=
  by
    change (sheafEquivalence J).functor.IsEquivalence
    exact (sheafEquivalence J).isEquivalence_functor

instance toAbelianSheaf_isEquivalence : (toAbelianSheaf J).IsEquivalence :=
  by
    change (sheafEquivalence J).inverse.IsEquivalence
    exact (sheafEquivalence J).isEquivalence_inverse

/-- Injectivity is preserved because the integer-coefficient bridge is an equivalence. -/
theorem injective_toIntegerSheaf (F : Sheaf J AddCommGrpCat.{v}) [Injective F] :
    Injective ((toIntegerSheaf J).obj F) := inferInstance

/-- The bridge evaluates to the original global sections, with the integer action forgotten. -/
def evaluationIso (U : C) :
    toIntegerSheaf J ⋙ sheafToPresheaf J (ModuleCat.{v} (ULift.{v} ℤ)) ⋙
        (evaluation Cᵒᵖ (ModuleCat.{v} (ULift.{v} ℤ))).obj (op U) ⋙
        forget₂ (ModuleCat.{v} (ULift.{v} ℤ)) AddCommGrpCat.{v} ≅
      sheafToPresheaf J AddCommGrpCat.{v} ⋙
        (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

section Derived

variable [HasSheafify J AddCommGrpCat.{v}]
variable [HasSheafify J (ModuleCat.{v} (ULift.{v} ℤ))]
variable [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{v})]
variable [HasInjectiveResolutions (Sheaf J (ModuleCat.{v} (ULift.{v} ℤ)))]

instance toIntegerSheaf_additive : (toIntegerSheaf J).Additive :=
  by
  constructor
  intro F G f g
  ext U x
  rfl

/-- Ordinary evaluation with integer-module coefficients. -/
abbrev integerEvaluation (U : C) : Sheaf J (ModuleCat.{v} (ULift.{v} ℤ)) ⥤ ModuleCat.{v} (ULift.{v} ℤ) :=
  sheafToPresheaf J (ModuleCat.{v} (ULift.{v} ℤ)) ⋙
    (evaluation Cᵒᵖ (ModuleCat.{v} (ULift.{v} ℤ))).obj (op U)

instance integerEvaluation_additive (U : C) : (integerEvaluation J U).Additive where
  map_add := rfl

/-- Evaluation of abelian sheaves. -/
abbrev abelianEvaluation (U : C) : Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} :=
  sheafToPresheaf J AddCommGrpCat.{v} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)

instance abelianEvaluation_additive (U : C) : (abelianEvaluation J U).Additive where
  map_add := rfl

/- The ordinary comparison is built from a specified injective resolution and
the actual homology map, rather than from a generic composition certificate. -/
def integerResolution {F : Sheaf J AddCommGrpCat.{v}}
    (I : InjectiveResolution F) :
    InjectiveResolution ((toIntegerSheaf J).obj F) where
  cocomplex := ((toIntegerSheaf J).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj I.cocomplex
  injective n := (toIntegerSheaf J).injective_obj_of_injective (I.injective n)
  ι := (HomologicalComplex.singleMapHomologicalComplex
      (toIntegerSheaf J) (ComplexShape.up ℕ) 0).inv.app F ≫
    ((toIntegerSheaf J).mapHomologicalComplex
      (ComplexShape.up ℕ)).map I.ι
  quasiIso := by
    let G := toIntegerSheaf J
    letI := HomologicalComplex.quasiIso_map_of_preservesHomology I.ι G
    exact _root_.quasiIso_comp _ _

def integerEvaluationObjIso (U : C) (p : ℕ)
    (F : Sheaf J AddCommGrpCat.{v}) :
    (forget₂ (ModuleCat.{v} (ULift.{v} ℤ)) AddCommGrpCat.{v}).obj
        (((integerEvaluation J U).rightDerived p).obj ((toIntegerSheaf J).obj F)) ≅
      ((abelianEvaluation J U).rightDerived p).obj F :=
  let I := injectiveResolution F
  let T := forget₂ (ModuleCat.{v} (ULift.{v} ℤ)) AddCommGrpCat.{v}
  T.mapIso ((integerResolution J I).isoRightDerivedObj (integerEvaluation J U) p) ≪≫
    ((((integerEvaluation J U).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (integerResolution J I).cocomplex).mapHomologyIso T p).symm ≪≫
    (I.isoRightDerivedObj (abelianEvaluation J U) p).symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem integerEvaluationObjIso_naturality (U : C) (p : ℕ)
    {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) :
    (forget₂ (ModuleCat.{v} (ULift.{v} ℤ)) AddCommGrpCat.{v}).map
        (((integerEvaluation J U).rightDerived p).map ((toIntegerSheaf J).map f)) ≫
        (integerEvaluationObjIso J U p G).hom =
      (integerEvaluationObjIso J U p F).hom ≫
        ((abelianEvaluation J U).rightDerived p).map f := by
  let G' := toIntegerSheaf J
  let T := forget₂ (ModuleCat.{v} (ULift.{v} ℤ)) AddCommGrpCat.{v}
  let E := integerEvaluation J U
  let A := abelianEvaluation J U
  let I := injectiveResolution F
  let K := injectiveResolution G
  let φ := InjectiveResolution.desc f K I
  let ψ := (G'.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  let O := integerResolution J I
  let Q := integerResolution J K
  have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ K.ι.f 0 := by
    simpa only [φ, HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
      congrArg (fun t => t.f 0) (InjectiveResolution.desc_commutes f K I)
  have hψ : O.ι.f 0 ≫ ψ.f 0 = G'.map f ≫ Q.ι.f 0 := by
    change (𝟙 _ ≫ G'.map (I.ι.f 0)) ≫ G'.map (φ.f 0) =
      G'.map f ≫ (𝟙 _ ≫ G'.map (K.ι.f 0))
    simpa only [Category.id_comp, ← G'.map_comp] using congrArg G'.map hφ
  have hM := congrArg T.map
    (InjectiveResolution.isoRightDerivedObj_hom_naturality (G'.map f) O Q ψ hψ E p)
  simp only [T.map_comp, Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hM
  have hA := InjectiveResolution.isoRightDerivedObj_inv_naturality f I K φ hφ A p
  simp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hA
  have hH := ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ p).map
      ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ)) T
  change T.map (HomologicalComplex.homologyMap
        ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p) ≫
      (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex).mapHomologyIso T p).inv =
    (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj O.cocomplex).mapHomologyIso T p).inv ≫
      HomologicalComplex.homologyMap
        ((A.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) p at hH
  simp only [integerEvaluationObjIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, Category.assoc]
  change T.map ((E.rightDerived p).map (G'.map f)) ≫
      T.map (Q.isoRightDerivedObj E p).hom ≫
      (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex).mapHomologyIso T p).inv ≫
      (K.isoRightDerivedObj A p).inv =
    T.map (O.isoRightDerivedObj E p).hom ≫
      (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj O.cocomplex).mapHomologyIso T p).inv ≫
      (I.isoRightDerivedObj A p).inv ≫ (A.rightDerived p).map f
  calc
    _ = T.map (O.isoRightDerivedObj E p).hom ≫
        T.map (HomologicalComplex.homologyMap
          ((E.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p) ≫
        (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex).mapHomologyIso T p).inv ≫
        (K.isoRightDerivedObj A p).inv := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫
          (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj Q.cocomplex).mapHomologyIso T p).inv ≫
          (K.isoRightDerivedObj A p).inv) hM
    _ = T.map (O.isoRightDerivedObj E p).hom ≫
        (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj O.cocomplex).mapHomologyIso T p).inv ≫
        HomologicalComplex.homologyMap
          ((A.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) p ≫
        (K.isoRightDerivedObj A p).inv := by
      simpa only [Category.assoc] using congrArg
        (fun t => T.map (O.isoRightDerivedObj E p).hom ≫ t ≫
          (K.isoRightDerivedObj A p).inv) hH
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun t => T.map (O.isoRightDerivedObj E p).hom ≫
          (((E.mapHomologicalComplex (ComplexShape.up ℕ)).obj O.cocomplex).mapHomologyIso T p).inv ≫ t)
        hA.symm

/-- The ordinary right-derived coefficient comparison comes from the specified
underived evaluation square and the integer coefficient equivalence. -/
def ordinaryEvaluationIso (U : C) (p : ℕ) :
    (toIntegerSheaf J ⋙ (integerEvaluation J U).rightDerived p) ⋙
        forget₂ (ModuleCat.{v} (ULift.{v} ℤ)) AddCommGrpCat.{v} ≅
      (abelianEvaluation J U).rightDerived p :=
  NatIso.ofComponents (integerEvaluationObjIso J U p)
    (fun f => integerEvaluationObjIso_naturality J U p f)

variable [HasExt.{v} (Sheaf J AddCommGrpCat.{v})]

/-- The `Ext`-defined objectwise cohomology functor, in the original universe. -/
abbrev abelianCohomology (U : C) (p : ℕ) :
    Sheaf J AddCommGrpCat.{v} ⥤ AddCommGrpCat.{v} :=
  Sheaf.cohomologyPresheafFunctor J p ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{v}).obj (op U)

/-- Ordinary derived evaluation computes the original `H'`, naturally in the sheaf. -/
def abelianEvaluationIsoCohomology (U : C) (p : ℕ) :
    (abelianEvaluation J U).rightDerived p ≅ abelianCohomology J U p :=
  NatIso.rightDerived
      (sheafSectionsNatIsoEvaluation (J := J) (A := AddCommGrpCat.{v}) (X := U)).symm p ≪≫
    NatIso.ofComponents
      (fun F => Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime J U F p)
      (fun f => Sheaf.CohomologyPresheaf.Heterogeneous.derivedSectionsIsoHPrime_naturality
        J U f p)

/-- Integer-module ordinary cohomology recovers the original abelian cohomology. -/
def cohomologyIso (U : C) (p : ℕ) :
    (toIntegerSheaf J ⋙ (integerEvaluation J U).rightDerived p) ⋙
        forget₂ (ModuleCat.{v} (ULift.{v} ℤ)) AddCommGrpCat.{v} ≅ abelianCohomology J U p :=
  ordinaryEvaluationIso J U p ≪≫ abelianEvaluationIsoCohomology J U p

/-- Naturality applies in particular to every actual sheaf-colimit injection. -/
@[reassoc]
theorem cohomologyIso_naturality (U : C) (p : ℕ)
    {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) :
    (((toIntegerSheaf J ⋙ (integerEvaluation J U).rightDerived p) ⋙
        forget₂ (ModuleCat.{v} (ULift.{v} ℤ)) AddCommGrpCat.{v}).map f) ≫
        (cohomologyIso J U p).hom.app G =
      (cohomologyIso J U p).hom.app F ≫ (abelianCohomology J U p).map f :=
  (cohomologyIso J U p).hom.naturality f

end Derived

variable {I : Type v} [SmallCategory I]
variable (F : I ⥤ Sheaf J AddCommGrpCat.{v}) [HasColimit F]
variable [HasColimit (F ⋙ toIntegerSheaf J)]

/-- The coefficient comparison uses the actual colimit injections. -/
def colimitComparison :
    colimit (F ⋙ toIntegerSheaf J) ⟶ (toIntegerSheaf J).obj (colimit F) :=
  colimit.post F (toIntegerSheaf J)

@[reassoc]
theorem colimitComparison_ι (i : I) :
    colimit.ι (F ⋙ toIntegerSheaf J) i ≫ colimitComparison J F =
      (toIntegerSheaf J).map (colimit.ι F i) :=
  colimit.ι_post F (toIntegerSheaf J) i

/-- Equivalences preserve this colimit; no filteredness or geometry is required. -/
instance colimitComparison_isIso : IsIso (colimitComparison J F) := by
  unfold colimitComparison
  infer_instance

end AlgebraicGeometry.Scheme.Etale.AbelianCoefficientComparison
