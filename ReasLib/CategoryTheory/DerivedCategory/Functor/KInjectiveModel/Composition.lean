module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Composition of right-derived functors on specified acyclic models

The first additive functor need not be exact. The hypothesis identifies the actual
augmentation whose image under the second functor is a quasi-isomorphism. Its formal
localization inverse supplies the reverse comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe κA κB uA vA uB vB uC vC wA wB wC

namespace CategoryTheory.Functor.KInjectiveModel

variable {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{κA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [IsGrothendieckAbelian.{κB} B]
variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
variable [HasDerivedCategory.{wC} C]
variable (F : A ⥤ B) [F.Additive] (G : B ⥤ C) [G.Additive]

/-- The particular target replacement augmentation used to compare the two models.
This is a cochain map before localization; its definition needs no acyclicity law. -/
def compositionAugmentation (K : CochainComplex A ℤ) :=
  (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
    ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κB} B).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K)))

/-- The forward comparison uses the specified target augmentation, without any
acyclicity assumption. In particular it does not assert that `F` preserves K-injectives. -/
def compositionComparisonOnCochains :
    DerivedCategory.Q ⋙ derived.{κA} (F ⋙ G) ⟶
      DerivedCategory.Q ⋙ derived.{κA} F ⋙ derived.{κB} G :=
  (fac.{κA} (F ⋙ G)).hom ≫
    Functor.whiskerLeft
      (CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A)
      (Functor.whiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.up ℤ)).inv (DerivedCategory.Q (C := C))) ≫
    Functor.whiskerLeft
      ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A) ⋙
        F.mapHomologicalComplex (ComplexShape.up ℤ)) (unit.{κB} G) ≫
    Functor.whiskerRight (fac.{κA} F).inv (derived.{κB} G)

/-- The forward comparison applies `G` to precisely the target augmentation at `F(R K)`.
The other factors are the native model-computation isomorphisms. -/
theorem compositionComparisonOnCochains_app (K : CochainComplex A ℤ) :
    (compositionComparisonOnCochains F G).app K =
      (fac.{κA} (F ⋙ G)).hom.app K ≫
        DerivedCategory.Q.map
          ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
            (ComplexShape.up ℤ)).inv.app
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K)) ≫
        DerivedCategory.Q.map (compositionAugmentation F G K) ≫
        (fac.{κB} G).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K)) ≫
        (derived.{κB} G).map ((fac.{κA} F).inv.app K) := by
  simp [compositionComparisonOnCochains, compositionAugmentation, unit, ordinaryCochain,
    Category.assoc]
  erw [Category.id_comp]
  rfl

/-- Descending the actual forward model maps does not require their invertibility. -/
def compositionComparison :
    derived.{κA} (F ⋙ G) ⟶ derived.{κA} F ⋙ derived.{κB} G :=
  Localization.liftNatTrans (DerivedCategory.Q (C := A))
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ derived.{κA} (F ⋙ G))
    (DerivedCategory.Q ⋙ derived.{κA} F ⋙ derived.{κB} G)
    (derived.{κA} (F ⋙ G)) (derived.{κA} F ⋙ derived.{κB} G)
    (compositionComparisonOnCochains F G)

/-- On an original complex the descended map retains the specified model component. -/
@[simp]
theorem compositionComparison_app (K : CochainComplex A ℤ) :
    (compositionComparison F G).app (DerivedCategory.Q.obj K) =
      (compositionComparisonOnCochains F G).app K := by
  simp [compositionComparison, Localization.liftNatTrans_app]

variable (hAcyclic : ∀ K : CochainComplex A ℤ,
  QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
    ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κB} B).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K)))))

/-- On an original cochain complex, the comparison resolves its `F`-image after resolving
the input. Both directions use the specified augmentation and native factorization maps. -/
def compositionOnInput (K : CochainComplex A ℤ) :
    (derived.{κA} (F ⋙ G)).obj (DerivedCategory.Q.obj K) ≅
      (derived.{κA} F ⋙ derived.{κB} G).obj (DerivedCategory.Q.obj K) :=
  (fac.{κA} (F ⋙ G)).app K ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
        (ComplexShape.up ℤ)).app
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K)).symm ≪≫
    Localization.isoOfHom (DerivedCategory.Q (C := C))
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κB} B).app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K))))
      (hAcyclic K) ≪≫
    ((fac.{κB} G).app
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K))).symm ≪≫
    (derived.{κB} G).mapIso ((fac.{κA} F).app K).symm

/-- The isomorphism's forward map is the augmentation comparison already constructed
without the acyclicity hypothesis. -/
@[simp]
theorem compositionOnInput_hom (K : CochainComplex A ℤ) :
    (compositionOnInput F G hAcyclic K).hom =
      (compositionComparisonOnCochains F G).app K := by
  rw [compositionComparisonOnCochains_app]
  simp [compositionOnInput, compositionAugmentation]

/-- The model comparison respects every original cochain map. -/
theorem compositionOnInput_naturality {K L : CochainComplex A ℤ} (a : K ⟶ L) :
    (DerivedCategory.Q ⋙ derived.{κA} (F ⋙ G)).map a ≫
        (compositionOnInput F G hAcyclic L).hom =
      (compositionOnInput F G hAcyclic K).hom ≫
        (DerivedCategory.Q ⋙ derived.{κA} F ⋙ derived.{κB} G).map a := by
  simpa only [compositionOnInput_hom, Functor.comp_obj] using
    (compositionComparisonOnCochains F G).naturality a

/-- The actual model comparison before localization descent. -/
def compositionOnCochains :
    DerivedCategory.Q ⋙ derived.{κA} (F ⋙ G) ≅
      DerivedCategory.Q ⋙ derived.{κA} F ⋙ derived.{κB} G :=
  NatIso.ofComponents (compositionOnInput F G hAcyclic)
    (fun a ↦ compositionOnInput_naturality F G hAcyclic a)

/-- Deriving the composite agrees with composing the derived functors when the specified
images of source models satisfy the augmentation acyclicity law. -/
def compositionIso : derived.{κA} (F ⋙ G) ≅ derived.{κA} F ⋙ derived.{κB} G :=
  Localization.liftNatIso (DerivedCategory.Q (C := A))
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ derived.{κA} (F ⋙ G))
    (DerivedCategory.Q ⋙ derived.{κA} F ⋙ derived.{κB} G)
    (derived.{κA} (F ⋙ G)) (derived.{κA} F ⋙ derived.{κB} G)
    (compositionOnCochains F G hAcyclic)

/-- The descended isomorphism computes on an original complex by the displayed model maps. -/
@[simp]
theorem compositionIso_app (K : CochainComplex A ℤ) :
    (compositionIso F G hAcyclic).app (DerivedCategory.Q.obj K) =
      compositionOnInput F G hAcyclic K := by
  apply Iso.ext
  simp [compositionIso, Localization.liftNatIso, Localization.liftNatTrans_app,
    compositionOnCochains]

/-- The acyclicity proof is used only to invert the already specified comparison. -/
@[simp]
theorem compositionIso_hom :
    (compositionIso F G hAcyclic).hom = compositionComparison F G := by
  apply Localization.natTrans_ext (DerivedCategory.Q (C := A))
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  intro K
  change ((compositionIso F G hAcyclic).app (DerivedCategory.Q.obj K)).hom = _
  rw [compositionIso_app, compositionOnInput_hom, compositionComparison_app]

include hAcyclic in
/-- Acyclicity of the specified augmentation proves invertibility of the
already defined comparison, without choosing a new comparison map. -/
theorem compositionComparison_isIso_of_acyclic :
    IsIso (compositionComparison F G) := by
  rw [← compositionIso_hom F G hAcyclic]
  infer_instance

/-- The comparison carries the unit of the composite to the two-stage derived unit. -/
theorem compositionIso_unit :
    unit (F ⋙ G) ≫ Functor.whiskerLeft DerivedCategory.Q (compositionIso F G hAcyclic).hom =
      (isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G))
          (ComplexShape.up ℤ)).symm (DerivedCategory.Q (C := C))).hom ≫
      (Functor.associator (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (G.mapHomologicalComplex (ComplexShape.up ℤ)) (DerivedCategory.Q (C := C))).hom ≫
      RightDerived.Composition.iteratedUnit (unit F) (unit G) := by
  rw [compositionIso_hom]
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, compositionComparison_app]
  simp [compositionComparisonOnCochains, unit, ordinaryCochain,
    RightDerived.Composition.iteratedUnit, Category.assoc]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
  let a := (CochainComplex.KInjectiveResolution.Construction.augmentation.{κA} A).app K
  let c := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)
  erw [← Functor.map_comp_assoc, c.inv.naturality a, Functor.map_comp_assoc]
  have h := (unit G).naturality ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a)
  simp [unit, ordinaryCochain, Category.assoc] at h
  erw [reassoc_of% h]
  rfl


/-- Native uniqueness transports the displayed comparison to the caller's supplied
total right-derived functors of `F`, `G`, and their composite. -/
def compositionTotalRightDerivedIso
    [Functor.HasRightDerivedFunctor (Functor.RightDerived.Cochain.toDerived F)
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
    [Functor.HasRightDerivedFunctor (Functor.RightDerived.Cochain.toDerived G)
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))]
    [Functor.HasRightDerivedFunctor (Functor.RightDerived.Cochain.toDerived (F ⋙ G))
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))] :
    Functor.RightDerived.Cochain.functor (F ⋙ G) ≅
      Functor.RightDerived.Cochain.functor F ⋙ Functor.RightDerived.Cochain.functor G :=
  (totalRightDerivedIso.{κA} (F ⋙ G)).symm ≪≫
    compositionIso F G hAcyclic ≪≫
    isoWhiskerRight (totalRightDerivedIso.{κA} F) (derived.{κB} G) ≪≫
    isoWhiskerLeft (Functor.RightDerived.Cochain.functor F) (totalRightDerivedIso.{κB} G)

end CategoryTheory.Functor.KInjectiveModel
