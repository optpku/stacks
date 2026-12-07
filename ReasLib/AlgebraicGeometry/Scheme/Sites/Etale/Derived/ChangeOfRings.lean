module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Adjunction.HomotopyCategory
public import Mathlib.GroupTheory.Torsion
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Equivalence
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Conservative
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain.ExactFirst
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Naturality
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.InverseImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pushforward.Additive
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.DerivedSections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ZMod
public import ReasLib.CategoryTheory.Sites.Cech.InjectiveCoefficients
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import ReasLib.CategoryTheory.Preadditive.HomCongr

/-!
# Change of coefficients on étale derived categories

Restriction of scalars along a ring map `φ : Λ1 →+* Λ2` is exact `sheafCompose` of
`ModuleCat.restrictScalars`. Extension of scalars is sheafification of pointwise
`ModuleCat.extendScalars`, then the total left derived functor.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open CategoryTheory.Sheaf
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open ComplexShape

noncomputable section

universe u

section ModelAugmentation

universe uA vA wA uB vB wB uC vC wC κA κB
namespace CategoryTheory.Functor.RightDerived.Cochain.ExactFirst
variable {A : Type uA} [Category.{vA} A] [Abelian A] [IsGrothendieckAbelian.{κA} A]
variable {B : Type uB} [Category.{vB} B] [Abelian B] [IsGrothendieckAbelian.{κB} B]
variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B] [HasDerivedCategory.{wC} C]

set_option backward.isDefEq.respectTransparency false in
/-- The exact-first comparison is invertible when pushforward preserves the specified
replacement augmentation of each exact image of the actual source model. This
criterion does not require exact coefficient restriction to preserve K-injectives. -/
theorem comparison_isIso_of_modelAugmentation_quasiIso
    (F : A ⥤ₑ B) (G : B ⥤ C) [G.Additive]
    [(RightDerived.Cochain.toDerived G).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso B (up ℤ))]
    [(RightDerived.Cochain.toDerived (F.obj ⋙ G)).HasRightDerivedFunctor
      (HomologicalComplex.quasiIso A (up ℤ))]
    (hacyclic : ∀ K : CochainComplex A ℤ,
      QuasiIso ((G.mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κB} B).app
          ((F.obj.mapHomologicalComplex (up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A).obj K))))) :
    IsIso (comparison F G) := by
  let R := CochainComplex.KInjectiveResolution.Construction.replacement.{κA} A
  have hmodel := isRightDerived F G (fun I ↦ ∃ K, I = R.obj K)
    (fun K ↦ ⟨R.obj K,
      (CochainComplex.KInjectiveResolution.Construction.augmentation.{κA} A).app K,
      CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A K, K, rfl⟩)
    (by
      rintro I ⟨K, rfl⟩
      letI : (R.obj K).IsKInjective :=
        CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A K
      exact cochainUnit_isIso_of_isKInjective (F.obj ⋙ G) (R.obj K))
    (by
      rintro I ⟨K, rfl⟩
      let J := (F.obj.mapHomologicalComplex (up ℤ)).obj (R.obj K)
      let T := Functor.KInjectiveModel.derived.{κB} G
      let α := Functor.KInjectiveModel.unit.{κB} G
      let e := Functor.rightDerivedUnique (RF := T) (RF' := RightDerived.Cochain.functor G)
        (α := α) (α'₂ := RightDerived.Cochain.unit G)
        (W := HomologicalComplex.quasiIso B (up ℤ))
      letI : QuasiIso ((G.mapHomologicalComplex (up ℤ)).map
          ((CochainComplex.KInjectiveResolution.Construction.augmentation.{κB} B).app J)) :=
        hacyclic K
      letI : IsIso (α.app J) := by
        simp only [α, Functor.KInjectiveModel.unit, NatTrans.comp_app,
          Functor.leftUnitor_inv_app, Category.id_comp, Functor.whiskerRight_app,
          Functor.KInjectiveModel.ordinaryCochain, Functor.comp_map]
        infer_instance
      have h := NatTrans.congr_app
        (Functor.rightDerivedNatTrans_fac T (RightDerived.Cochain.functor G) α
          (RightDerived.Cochain.unit G) (HomologicalComplex.quasiIso B (up ℤ)) (𝟙 _)) J
      have he : α.app J ≫ e.hom.app (DerivedCategory.Q.obj J) =
          (RightDerived.Cochain.unit G).app J := by
        simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
          Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
          Category.id_comp] using h
      letI hG : IsIso ((RightDerived.Cochain.unit G).app J) := by
        rw [← he]
        infer_instance
      let eJ : (RightDerived.Cochain.toDerived (F.obj ⋙ G)).obj (R.obj K) ≅
          (F.mapDerivedCategory ⋙ RightDerived.Cochain.functor G).obj
            (DerivedCategory.Q.obj (R.obj K)) :=
        (toIteratedIso F G).app (R.obj K) ≪≫
        @asIso _ _ _ _ ((RightDerived.Cochain.unit G).app J) hG ≪≫
        (RightDerived.Cochain.functor G).mapIso
          (F.obj.mapDerivedCategoryFactors.symm.app (R.obj K))
      simp only [unit, NatTrans.comp_app, RightDerived.Composition.iteratedUnit_app]
      change IsIso eJ.hom
      infer_instance)
  exact (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (RightDerived.Cochain.functor (F.obj ⋙ G))
    (RightDerived.Cochain.unit (F.obj ⋙ G)) _ _ _).1 hmodel
end CategoryTheory.Functor.RightDerived.Cochain.ExactFirst

end ModelAugmentation

/-! A carrier-universe version of the existing free-sheaf interface.  Unlike
`ModuleCat.free`, this keeps the ring in its native universe. -/
namespace CategoryTheory.Cech.ModuleCoefficients.Carrier

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe c h r
variable {C : Type c} [Category.{h} C] {J : GrothendieckTopology C}
variable (R : Type r) [Ring R]

/-- Free modules with the ring and generator universes independent. -/
def free : Type (max h r) ⥤ ModuleCat.{max h r} R where
  obj S := ModuleCat.of R (S →₀ R)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain R R f)

/-- The explicit free-module adjunction, in the carrier universe. -/
def freeHomEquiv (S : Type (max h r)) (M : ModuleCat.{max h r} R) :
    ((free.{h} R).obj S ⟶ M) ≃ (S ⟶ M) where
  toFun φ := ↾fun s ↦ φ (Finsupp.single s 1)
  invFun f := ModuleCat.ofHom (Finsupp.lift M R S f)
  left_inv φ := by
    apply ModuleCat.hom_ext
    change (Finsupp.lift M R S) ((Finsupp.lift M R S).symm φ.hom) = φ.hom
    exact (Finsupp.lift M R S).apply_symm_apply φ.hom
  right_inv f := by
    ext s
    change ((Finsupp.lift M R S).symm ((Finsupp.lift M R S) f)) s = f s
    rw [AddEquiv.symm_apply_apply]

/-- No choice is used in the free-forgetful adjunction. -/
def adj : free.{h} R ⊣ forget (ModuleCat.{max h r} R) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv R
      homEquiv_naturality_left_symm := by
        intro S T M f g
        apply ModuleCat.hom_ext
        apply Finsupp.lhom_ext'
        intro s
        apply LinearMap.ext_ring
        dsimp [freeHomEquiv, free]
        simp }

/-- The same raised representable and sheafification as `freeSheaf`, with
no constraint from the object universe on the coefficient ring. -/
abbrev freeRepresentable : C ⥤ Cᵒᵖ ⥤ ModuleCat.{max h r} R :=
  uliftYoneda.{r} ⋙
    (Functor.whiskeringRight Cᵒᵖ (Type (max h r)) (ModuleCat.{max h r} R)).obj (free.{h} R)

variable [HasSheafify J (ModuleCat.{max h r} R)]

abbrev freeSheaf : C ⥤ Sheaf J (ModuleCat.{max h r} R) :=
  freeRepresentable R ⋙ presheafToSheaf J (ModuleCat.{max h r} R)

/-- Explicit Yoneda/sheafification equivalence, with the native ring. -/
def freeSheafHomEquiv (U : C) (F : Sheaf J (ModuleCat.{max h r} R)) :
    ((freeSheaf (J := J) R).obj U ⟶ F) ≃ F.obj.obj (Opposite.op U) :=
  ((sheafificationAdjunction J (ModuleCat.{max h r} R)).homEquiv _ F).trans
    ((((adj.{h} R).whiskerRight Cᵒᵖ).homEquiv _ _).trans uliftYonedaEquiv)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Additivity uses evaluation at the identity generator. -/
def freeSheafHomAddEquiv (U : C) (F : Sheaf J (ModuleCat.{max h r} R)) :
    ((freeSheaf (J := J) R).obj U ⟶ F) ≃+ F.obj.obj (Opposite.op U) where
  toEquiv := freeSheafHomEquiv R U F
  map_add' := by
    intro φ ψ
    change freeSheafHomEquiv R U F (φ + ψ) =
      freeSheafHomEquiv R U F φ + freeSheafHomEquiv R U F ψ
    simp only [freeSheafHomEquiv, Equiv.trans_apply, uliftYonedaEquiv]
    rfl

@[simp] theorem freeSheafHomAddEquiv_apply (U : C)
    (F : Sheaf J (ModuleCat.{max h r} R))
    (φ : (freeSheaf (J := J) R).obj U ⟶ F) :
    freeSheafHomAddEquiv R U F φ = freeSheafHomEquiv R U F φ := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality in the represented site object. -/
theorem freeSheafHomEquiv_naturality {U W : C} (a : U ⟶ W)
    (F : Sheaf J (ModuleCat.{max h r} R))
    (φ : (freeSheaf (J := J) R).obj W ⟶ F) :
    freeSheafHomEquiv R U F ((freeSheaf (J := J) R).map a ≫ φ) =
      F.obj.map a.op (freeSheafHomEquiv R W F φ) := by
  have h₁ := (sheafificationAdjunction J (ModuleCat.{max h r} R)).homEquiv_naturality_left
    ((freeRepresentable R).map a) φ
  have h₂ (ψ : (freeRepresentable R).obj W ⟶ F.obj) :=
    ((adj.{h} R).whiskerRight Cᵒᵖ).homEquiv_naturality_left
      (uliftYoneda.map a) ψ
  exact (congrArg
    (fun ψ : (freeRepresentable R).obj U ⟶ F.obj ↦
      uliftYonedaEquiv (((adj.{h} R).whiskerRight Cᵒᵖ).homEquiv _ _ ψ)) h₁).trans
    ((congrArg (fun ψ ↦ uliftYonedaEquiv ψ) (h₂ _)).trans
      (uliftYonedaEquiv_naturality _ a.op).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality in coefficients is postcomposition, including differentials. -/
theorem freeSheafHomEquiv_postcomp (U : C)
    {F G : Sheaf J (ModuleCat.{max h r} R)} (a : F ⟶ G)
    (φ : (freeSheaf (J := J) R).obj U ⟶ F) :
    freeSheafHomEquiv R U G (φ ≫ a) =
      a.hom.app (Opposite.op U) (freeSheafHomEquiv R U F φ) := by
  have h₁ := (sheafificationAdjunction J (ModuleCat.{max h r} R)).homEquiv_naturality_right φ a
  have h₂ (ψ : (freeRepresentable R).obj U ⟶ F.obj) :=
    ((adj.{h} R).whiskerRight Cᵒᵖ).homEquiv_naturality_right ψ a.hom
  exact (congrArg
    (fun ψ : (freeRepresentable R).obj U ⟶ G.obj ↦
      uliftYonedaEquiv (((adj.{h} R).whiskerRight Cᵒᵖ).homEquiv _ _ ψ)) h₁).trans
    ((congrArg (fun ψ ↦ uliftYonedaEquiv ψ) (h₂ _)).trans rfl)

@[simp] theorem freeSheafHomEquiv_symm_apply (U : C)
    (F : Sheaf J (ModuleCat.{max h r} R)) (s : F.obj.obj (Opposite.op U)) :
    freeSheafHomEquiv R U F ((freeSheafHomAddEquiv R U F).symm s) = s :=
  (freeSheafHomAddEquiv R U F).apply_symm_apply s

section ExistingInterface

variable (A : Type (max c h)) [Ring A]
variable [HasSheafify J (ModuleCat.{max c h} A)]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition for the original free-sheaf interface. -/
theorem existingHomEquiv_postcomp (U : C)
    {F G : Sheaf J (ModuleCat.{max c h} A)} (a : F ⟶ G)
    (φ : (CategoryTheory.Cech.ModuleCoefficients.freeSheaf (J := J) A).obj U ⟶ F) :
    CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv A U G (φ ≫ a) =
      a.hom.app (Opposite.op U)
        (CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv A U F φ) := by
  rw [CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv_apply,
    CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv_apply]
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rfl

@[simp] theorem existingHomAddEquiv_apply (U : C)
    (F : Sheaf J (ModuleCat.{max c h} A))
    (φ : (CategoryTheory.Cech.ModuleCoefficients.freeSheaf (J := J) A).obj U ⟶ F) :
    CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U F φ =
      CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv A U F φ := rfl

@[simp] theorem existingHomEquiv_symm_apply (U : C)
    (F : Sheaf J (ModuleCat.{max c h} A)) (s : F.obj.obj (Opposite.op U)) :
    CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv A U F
        ((CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U F).symm s) = s :=
  (CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U F).apply_symm_apply s

/-- Canonical identification with the existing owner. Each arrow is the
Yoneda map of the other object's identity section, using the existing
`freeSheafHomAddEquiv`, rather than an arbitrarily selected isomorphism. -/
def freeSheafIsoExisting (U : C) :
    (freeSheaf (J := J) A).obj U ≅
      (CategoryTheory.Cech.ModuleCoefficients.freeSheaf (J := J) A).obj U where
  hom := (freeSheafHomAddEquiv A U _).symm
    (CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U _ (𝟙 _))
  inv := (CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U _).symm
    (freeSheafHomAddEquiv A U _ (𝟙 _))
  hom_inv_id := by
    apply (freeSheafHomAddEquiv A U _).injective
    change freeSheafHomEquiv A U _ (_ ≫ _) = freeSheafHomEquiv A U _ (𝟙 _)
    rw [freeSheafHomEquiv_postcomp, freeSheafHomEquiv_symm_apply]
    refine (existingHomEquiv_postcomp A U
      ((CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U _).symm
        (freeSheafHomAddEquiv A U _ (𝟙 _))) (𝟙 _)).symm.trans ?_
    simp only [Category.id_comp]
    exact (existingHomEquiv_symm_apply A U _
      (freeSheafHomAddEquiv A U _ (𝟙 _))).trans
        (freeSheafHomAddEquiv_apply A U _ (𝟙 _))
  inv_hom_id := by
    apply (CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U _).injective
    change CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv A U _ (_ ≫ _) =
      CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv A U _ (𝟙 _)
    rw [existingHomEquiv_postcomp, existingHomEquiv_symm_apply]
    refine (freeSheafHomEquiv_postcomp A U
      ((freeSheafHomAddEquiv A U _).symm
        (CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U _ (𝟙 _)))
      (𝟙 _)).symm.trans ?_
    simp only [Category.id_comp]
    exact (freeSheafHomEquiv_symm_apply A U _
      (CategoryTheory.Cech.ModuleCoefficients.freeSheafHomAddEquiv A U _ (𝟙 _))).trans
        (existingHomAddEquiv_apply A U _ (𝟙 _))

/-- The bridge identifies the two representing additive equivalences. -/
theorem freeSheafIsoExisting_hom_sections (U : C)
    (F : Sheaf J (ModuleCat.{max c h} A))
    (φ : (CategoryTheory.Cech.ModuleCoefficients.freeSheaf (J := J) A).obj U ⟶ F) :
    freeSheafHomEquiv A U F ((freeSheafIsoExisting (J := J) A U).hom ≫ φ) =
      CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv A U F φ := by
  rw [freeSheafHomEquiv_postcomp]
  dsimp only [freeSheafIsoExisting]
  rw [freeSheafHomEquiv_symm_apply]
  simpa only [Category.id_comp, existingHomAddEquiv_apply] using
    (existingHomEquiv_postcomp A U φ (𝟙 _)).symm

/-- The universe adapter reuses the existing free-sheaf naturality law. -/
theorem freeSheafIsoExisting_naturality {U W : C} (a : U ⟶ W) :
    (freeSheaf (J := J) A).map a ≫ (freeSheafIsoExisting (J := J) A W).hom =
      (freeSheafIsoExisting (J := J) A U).hom ≫
        (CategoryTheory.Cech.ModuleCoefficients.freeSheaf (J := J) A).map a := by
  apply (freeSheafHomAddEquiv A U _).injective
  change freeSheafHomEquiv A U _ (_ ≫ _) = freeSheafHomEquiv A U _ (_ ≫ _)
  rw [freeSheafHomEquiv_naturality, freeSheafIsoExisting_hom_sections]
  dsimp only [freeSheafIsoExisting]
  rw [freeSheafHomEquiv_symm_apply]
  simpa only [Category.comp_id, existingHomAddEquiv_apply] using
    (CategoryTheory.Cech.ModuleCoefficients.freeSheafHomEquiv_naturality A a _ (𝟙 _)).symm

end ExistingInterface

end CategoryTheory.Cech.ModuleCoefficients.Carrier

namespace AlgebraicGeometry.Scheme.Etale

variable {Λ1 Λ2 : Type u} [CommRing Λ1] [CommRing Λ2] (φ : Λ1 →+* Λ2)

/-- Restriction of scalars on small-étale sheaves of modules along `φ`. -/
abbrev etaleModuleRestrictScalars (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1) :=
  sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars φ)

/-- Restriction of scalars on étale sheaves is `sheafCompose` of
`ModuleCat.restrictScalars`. -/
theorem etaleModuleRestrictScalars_def (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    etaleModuleRestrictScalars φ X =
      sheafCompose X.smallEtaleTopology (ModuleCat.restrictScalars φ) :=
  rfl

/-- Coextension is the sectionwise Hom-module construction, a right adjoint
which preserves the sheaf condition at the size of the small étale site. -/
instance etaleModuleCoextendScalars_hasSheafCompose (X : Scheme.{u}) :
    X.smallEtaleTopology.HasSheafCompose (ModuleCat.coextendScalars.{u, u, u} φ) := by
  letI := (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ).isRightAdjoint
  infer_instance

/-- Restriction and coextension on sheaves are the restrictions of the actual
pointwise restriction/Hom adjunction; no sheafification or chosen adjoints enter. -/
def etaleModuleRestrictCoextendAdjunction (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    etaleModuleRestrictScalars φ X ⊣
      sheafCompose X.smallEtaleTopology (ModuleCat.coextendScalars.{u, u, u} φ) :=
  ((ModuleCat.restrictCoextendScalarsAdj.{u, u, u} φ).whiskerRight X.Etaleᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))
    (Iso.refl _) (Iso.refl _)

/-- Restriction of coefficients preserves colimits of every available size,
since its explicit right adjoint is sectionwise coextension. -/
instance etaleModuleRestrictScalars_isLeftAdjoint (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    (etaleModuleRestrictScalars φ X).IsLeftAdjoint :=
  (etaleModuleRestrictCoextendAdjunction φ X).isLeftAdjoint

/-- Restriction of scalars of étale sheaves of modules is additive. -/
instance etaleModuleRestrictScalars_additive (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    (etaleModuleRestrictScalars φ X).Additive where
  map_add {F G f g} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact (ModuleCat.restrictScalars φ).map_add

/-- Restriction of scalars of étale sheaves of modules preserves finite limits. -/
instance etaleModuleRestrictScalars_preservesFiniteLimits (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    PreservesFiniteLimits (etaleModuleRestrictScalars φ X) := by
  let W := (Functor.whiskeringRight X.Etaleᵒᵖ (ModuleCat.{u} Λ2)
    (ModuleCat.{u} Λ1)).obj (ModuleCat.restrictScalars φ)
  -- Only small limits are needed; requesting site-sized limits would enlarge modules.
  letI : PreservesLimitsOfSize.{0, 0} W := by
    dsimp only [W]
    infer_instance
  letI : PreservesFiniteLimits W := ⟨fun J _ _ ↦ inferInstance⟩
  letI : PreservesFiniteLimits (etaleModuleRestrictScalars φ X ⋙
      sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) :=
    comp_preservesFiniteLimits
      (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) W
  letI : ReflectsLimitsOfSize.{0, 0}
      (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) :=
    fullyFaithful_reflectsLimits _
  letI : ReflectsFiniteLimits
      (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) :=
    ReflectsLimitsOfSize.reflectsFiniteLimits _
  exact preservesFiniteLimits_of_reflects_of_preserves
    (etaleModuleRestrictScalars φ X)
    (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))

/-- Restriction of scalars of étale sheaves of modules preserves finite colimits. -/
instance etaleModuleRestrictScalars_preservesFiniteColimits (X : Scheme.{u})
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    PreservesFiniteColimits (etaleModuleRestrictScalars φ X) :=
  inferInstance

/-- Restriction of scalars on `D(X_étale, -)` along `φ`. -/
def etaleDerivedRestrictScalars (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))
      ⥤ DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) :=
  (etaleModuleRestrictScalars φ X).mapDerivedCategory

/-- Derived restriction of scalars is `mapDerivedCategory` of the sheaf-level functor. -/
theorem etaleDerivedRestrictScalars_def (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    etaleDerivedRestrictScalars φ X =
      (etaleModuleRestrictScalars φ X).mapDerivedCategory :=
  rfl

/-- Restriction of coefficients detects isomorphisms on the unbounded derived
category, by the natural comparison with every homology sheaf. -/
instance etaleDerivedRestrictScalars_reflectsIsomorphisms (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    (etaleDerivedRestrictScalars φ X).ReflectsIsomorphisms :=
  inferInstanceAs ((etaleModuleRestrictScalars φ X).mapDerivedCategory.ReflectsIsomorphisms)

/-- Restriction of coefficients preserves unbounded derived coproducts.
The only homological hypothesis is exactness of the corresponding ambient
coproducts, as in the generic localization theorem. -/
theorem etaleDerivedRestrictScalars_preservesCoproductsOfShape (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (etaleDerivedRestrictScalars φ X) := by
  letI : IsGrothendieckAbelian.{u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) :=
    Hom.instIsGrothendieckAbelian_etaleModuleSheaf Λ2 X
  letI : IsGrothendieckAbelian.{u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) :=
    Hom.instIsGrothendieckAbelian_etaleModuleSheaf Λ1 X
  let hcol2 : HasColimitsOfSize.{u, u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) :=
    IsGrothendieckAbelian.hasColimits _
  let hcol1 : HasColimitsOfSize.{u, u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) :=
    IsGrothendieckAbelian.hasColimits _
  letI : HasColimitsOfShape (Discrete I)
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) :=
    @HasColimitsOfSize.has_colimits_of_shape _ _ hcol2 (Discrete I) _
  letI : HasColimitsOfShape (Discrete I)
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) :=
    @HasColimitsOfSize.has_colimits_of_shape _ _ hcol1 (Discrete I) _
  letI : HasExactColimitsOfShape (Discrete I)
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) :=
    Sheaf.hasExactColimitsOfShape X.smallEtaleTopology
  letI : HasExactColimitsOfShape (Discrete I)
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) :=
    Sheaf.hasExactColimitsOfShape X.smallEtaleTopology
  letI : PreservesColimitsOfSize.{u, u} (etaleModuleRestrictScalars φ X) :=
    (etaleModuleRestrictCoextendAdjunction φ X).leftAdjoint_preservesColimits
  exact Functor.mapDerivedCategory_preservesCoproductsOfShape
    (etaleModuleRestrictScalars φ X) I

/-- Extension of scalars on small-étale sheaves of modules along `φ`, obtained by
pointwise `ModuleCat.extendScalars` followed by sheafification. -/
def etaleModuleExtendScalars (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2) :=
  Sheaf.composeAndSheafify X.smallEtaleTopology
    (ModuleCat.extendScalars.{u, u, u} φ)

/-- Underived étale extension of scalars sheafifies whiskered `ModuleCat.extendScalars`. -/
theorem etaleModuleExtendScalars_def (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)] :
    etaleModuleExtendScalars φ X =
      sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ1) ⋙
        (Functor.whiskeringRight X.Etaleᵒᵖ (ModuleCat.{u} Λ1)
          (ModuleCat.{u} Λ2)).obj (ModuleCat.extendScalars.{u, u, u} φ) ⋙
        presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ2) :=
  rfl

/-- Extension of scalars of étale sheaves of modules is additive. -/
instance etaleModuleExtendScalars_additive (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)] :
    (etaleModuleExtendScalars φ X).Additive :=
  sorry

/-- Derived extension of scalars `- ⊗_Λ1^L Λ2 : D(X_étale, Λ1) ⥤ D(X_étale, Λ2)`. -/
def etaleDerivedExtendScalars (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))
      ⥤ DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) :=
  Functor.LeftDerived.Homotopy.functor (etaleModuleExtendScalars φ X)

/-- Derived étale extension of scalars is the total left derived functor of the
sheaf-level extension functor. -/
theorem etaleDerivedExtendScalars_def (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    etaleDerivedExtendScalars φ X =
      Functor.LeftDerived.Homotopy.functor (etaleModuleExtendScalars φ X) :=
  rfl

/-- Sheaf-level extension of scalars is `composeAndSheafify` of `ModuleCat.extendScalars`. -/
theorem etaleModuleExtendScalars_composeAndSheafify (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)] :
    etaleModuleExtendScalars φ X =
      Sheaf.composeAndSheafify X.smallEtaleTopology
        (ModuleCat.extendScalars.{u, u, u} φ) :=
  rfl

/-- Extension of scalars is left adjoint to restriction of scalars on étale sheaves. -/
def etaleModuleExtendRestrictAdjunction (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    etaleModuleExtendScalars φ X ⊣ etaleModuleRestrictScalars φ X :=
  Sheaf.adjunction X.smallEtaleTopology
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ)

/-- The sheaf-level change-of-rings adjunction is `Sheaf.adjunction` of
`ModuleCat.extendRestrictScalarsAdj`. -/
theorem etaleModuleExtendRestrictAdjunction_eq (X : Scheme.{u})
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    etaleModuleExtendRestrictAdjunction φ X =
      Sheaf.adjunction X.smallEtaleTopology
        (ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ) :=
  rfl

/-- Derived extension of scalars is left derived at cochain quasi-isomorphisms. -/
instance etaleDerivedExtendScalars_isLeftDerived (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    (etaleDerivedExtendScalars φ X).IsLeftDerivedFunctor
      (Functor.LeftDerived.Homotopy.cochainCounit (etaleModuleExtendScalars φ X))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ)) :=
  Functor.LeftDerived.Homotopy.cochainIsLeftDerived (etaleModuleExtendScalars φ X)

/-- Derived restriction of scalars is right derived at cochain quasi-isomorphisms. -/
instance etaleDerivedRestrictScalars_isRightDerived (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    (etaleDerivedRestrictScalars φ X).IsRightDerivedFunctor
      (etaleModuleRestrictScalars φ X).mapDerivedCategoryFactors.inv
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ)) :=
  sorry

/-- Postcomposition of derived extension by derived restriction remains left derived. -/
instance etaleDerivedExtendRestrict_isLeftDerived (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    (etaleDerivedExtendScalars φ X ⋙ etaleDerivedRestrictScalars φ X).IsLeftDerivedFunctor
      ((Functor.associator
          (DerivedCategory.Q :
            CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) ℤ ⥤
              DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)))
          (etaleDerivedExtendScalars φ X)
          (etaleDerivedRestrictScalars φ X)).inv ≫
        Functor.whiskerRight
          (Functor.LeftDerived.Homotopy.cochainCounit (etaleModuleExtendScalars φ X))
          (etaleDerivedRestrictScalars φ X))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ)) :=
  sorry

/-- Postcomposition of derived restriction by derived extension remains right derived. -/
instance etaleDerivedRestrictExtend_isRightDerived (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    (etaleDerivedRestrictScalars φ X ⋙ etaleDerivedExtendScalars φ X).IsRightDerivedFunctor
      (Functor.whiskerRight
          (etaleModuleRestrictScalars φ X).mapDerivedCategoryFactors.inv
          (etaleDerivedExtendScalars φ X) ≫
        (Functor.associator
          (DerivedCategory.Q :
            CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) ℤ ⥤
              DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)))
          (etaleDerivedRestrictScalars φ X)
          (etaleDerivedExtendScalars φ X)).hom)
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ)) :=
  sorry

/-- Derived extension of scalars is left adjoint to derived restriction of scalars. -/
def etaleDerivedExtendRestrictAdjunction (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    etaleDerivedExtendScalars φ X ⊣ etaleDerivedRestrictScalars φ X :=
  @Adjunction.derived _ _ _ _ _ _ _ _ _ _
    (Adjunction.mapHomologicalComplexAdjunction
      (etaleModuleExtendRestrictAdjunction φ X) (up ℤ))
    (DerivedCategory.Q :
      CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) ℤ ⥤
        DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)))
    (DerivedCategory.Q :
      CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) ℤ ⥤
        DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))
    (HomologicalComplex.quasiIso
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))
    inferInstance inferInstance
    (etaleDerivedExtendScalars φ X) (etaleDerivedRestrictScalars φ X)
    (Functor.LeftDerived.Homotopy.cochainCounit (etaleModuleExtendScalars φ X))
    (etaleModuleRestrictScalars φ X).mapDerivedCategoryFactors.inv
    (etaleDerivedExtendScalars_isLeftDerived φ X)
    (etaleDerivedRestrictScalars_isRightDerived φ X)
    (etaleDerivedExtendRestrict_isLeftDerived φ X)
    (etaleDerivedRestrictExtend_isRightDerived φ X)

/-- Continuous small-étale pushforward commutes with restriction of scalars. -/
def etaleModuleRestrictScalars_pushforwardIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)] :
    (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ2)
        Y.smallEtaleTopology X.smallEtaleTopology ⋙
      etaleModuleRestrictScalars φ Y ≅
      etaleModuleRestrictScalars φ X ⋙
        (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ1)
          Y.smallEtaleTopology X.smallEtaleTopology :=
  eqToIso (Functor.sheafPushforwardContinuous.compSheafCompose
    (smallEtalePullback f) (ModuleCat.restrictScalars φ)
    Y.smallEtaleTopology X.smallEtaleTopology)

/-- Evaluating the underived pushforward comparison on a sheaf is the sheaf-level
preimage of the whiskering associator. -/
theorem etaleModuleRestrictScalars_pushforwardIso_hom_app {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) :
    (etaleModuleRestrictScalars_pushforwardIso φ f).hom.app G =
      ObjectProperty.homMk
        (Functor.associator (smallEtalePullback f).op G.obj
          (ModuleCat.restrictScalars φ)).hom :=
  rfl

/-- Étale extension by zero commutes with restriction of scalars. -/
def etaleModuleRestrictScalars_extensionByZeroIso {U X : Scheme.{u}} (j : U ⟶ X)
    [Etale j]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ1, (etaleRestriction j).op.HasLeftKanExtension F]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ2, (etaleRestriction j).op.HasLeftKanExtension F]
    [(ModuleCat.restrictScalars φ).PreservesLeftKanExtensions (etaleRestriction j).op]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [U.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.PreservesSheafification (ModuleCat.restrictScalars φ)] :
    etaleExtensionByZero j (ModuleCat.{u} Λ2) ⋙ etaleModuleRestrictScalars φ X ≅
      etaleModuleRestrictScalars φ U ⋙ etaleExtensionByZero j (ModuleCat.{u} Λ1) :=
  Functor.sheafPullback.compSheafComposeIso (etaleRestriction j)
    (ModuleCat.restrictScalars φ) U.smallEtaleTopology X.smallEtaleTopology

/-- The extension-by-zero comparison is `sheafPullback.compSheafComposeIso` of
`ModuleCat.restrictScalars`. -/
theorem etaleModuleRestrictScalars_extensionByZeroIso_eq {U X : Scheme.{u}}
    (j : U ⟶ X) [Etale j]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ1, (etaleRestriction j).op.HasLeftKanExtension F]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ2, (etaleRestriction j).op.HasLeftKanExtension F]
    [(ModuleCat.restrictScalars φ).PreservesLeftKanExtensions (etaleRestriction j).op]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [U.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.PreservesSheafification (ModuleCat.restrictScalars φ)] :
    etaleModuleRestrictScalars_extensionByZeroIso φ j =
      Functor.sheafPullback.compSheafComposeIso (etaleRestriction j)
        (ModuleCat.restrictScalars φ) U.smallEtaleTopology X.smallEtaleTopology :=
  rfl

/-- Derived extension by zero commutes with derived restriction of scalars. -/
def etaleDerivedRestrictScalars_extensionByZeroIso {U X : Scheme.{u}} (j : U ⟶ X)
    [Etale j]
    [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ V : U.Etale, HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{u} Λ1)]
    [∀ V : U.Etale, HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{u} Λ2)]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{u} Λ1)]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ1, (etaleRestriction j).op.HasLeftKanExtension F]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ2, (etaleRestriction j).op.HasLeftKanExtension F]
    [(ModuleCat.restrictScalars φ).PreservesLeftKanExtensions (etaleRestriction j).op]
    [U.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.PreservesSheafification (ModuleCat.restrictScalars φ)]
    [(etaleExtensionByZero j (ModuleCat.{u} Λ1)).Additive]
    [(etaleExtensionByZero j (ModuleCat.{u} Λ2)).Additive]
    [PreservesFiniteLimits (etaleExtensionByZero j (ModuleCat.{u} Λ1))]
    [PreservesFiniteColimits (etaleExtensionByZero j (ModuleCat.{u} Λ1))]
    [PreservesFiniteLimits (etaleExtensionByZero j (ModuleCat.{u} Λ2))]
    [PreservesFiniteColimits (etaleExtensionByZero j (ModuleCat.{u} Λ2))] :
    (etaleExtensionByZero j (ModuleCat.{u} Λ2)).mapDerivedCategory ⋙
        etaleDerivedRestrictScalars φ X ≅
      etaleDerivedRestrictScalars φ U ⋙
        (etaleExtensionByZero j (ModuleCat.{u} Λ1)).mapDerivedCategory :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
      (ExactFunctor.of (etaleExtensionByZero j (ModuleCat.{u} Λ2)))
      (ExactFunctor.of (etaleModuleRestrictScalars φ X))).symm ≪≫
    Functor.MapDerivedCategory.functorIso (etaleModuleRestrictScalars_extensionByZeroIso φ j) ≪≫
    ExactFunctor.MapDerivedCategory.compFunctorIso
      (ExactFunctor.of (etaleModuleRestrictScalars φ U))
      (ExactFunctor.of (etaleExtensionByZero j (ModuleCat.{u} Λ1)))

/-- Cochain identification of `toDerived (push ⋙ res)` with iterated application of
pushforward on complexes and derived restriction of scalars. -/
def etaleDerivedRestrictScalars_pushforwardToIteratedIso {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive] :
    RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology ⋙ etaleModuleRestrictScalars φ Y) ≅
      ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).mapHomologicalComplex (up ℤ) ⋙
        DerivedCategory.Q ⋙ etaleDerivedRestrictScalars φ Y :=
  Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso
        (Iso.refl ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology ⋙ etaleModuleRestrictScalars φ Y))
        (up ℤ)).symm
      (DerivedCategory.Q :
        CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1)) ℤ ⥤
          DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).mapHomologicalComplex (up ℤ))
      (etaleModuleRestrictScalars φ Y).mapDerivedCategoryFactors.symm ≪≫
    (Functor.associator _ _ _).symm

/-- The cochain-level unit presenting `R f_* ⋙ res` as a right-derived model of
`f_* ⋙ res`. -/
def etaleDerivedRestrictScalars_pushforwardUnit {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))] :
    RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology ⋙ etaleModuleRestrictScalars φ Y) ⟶
      DerivedCategory.Q ⋙
        (etaleDerivedPushforward f ⋙ etaleDerivedRestrictScalars φ Y) :=
  (etaleDerivedRestrictScalars_pushforwardToIteratedIso φ f).hom ≫
    Functor.whiskerRight (RightDerived.Cochain.unit ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (etaleDerivedRestrictScalars φ Y) ≫
    (Functor.associator _ _ _).hom

/-- `R f_* ⋙ res` is a right-derived functor of `f_* ⋙ res`. -/
instance etaleDerivedRestrictScalars_pushforward_isRightDerived {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))] :
    (etaleDerivedPushforward f ⋙ etaleDerivedRestrictScalars φ Y).IsRightDerivedFunctor
      (etaleDerivedRestrictScalars_pushforwardUnit φ f)
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ)) :=
  sorry

/-- `res ⋙ R f_*` is a right-derived functor of `res ⋙ f_*`. -/
instance etaleDerivedRestrictScalars_pushforward_exactFirst_isRightDerived
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    (etaleDerivedRestrictScalars φ X ⋙ etaleDerivedPushforward f).IsRightDerivedFunctor
      (RightDerived.Cochain.ExactFirst.unit
        (ExactFunctor.of (etaleModuleRestrictScalars φ X))
        ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ)) :=
  sorry

/-- The specified forward comparison uses the actual K-injective source model,
its exact postcomposition comparison, and the canonical exact-first comparison.
Existence of the derived composite comes from the constructed K-injective model,
rather than either of the legacy iterated-model instances above. -/
def etaleDerivedRestrictScalars_pushforwardComparison {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))] :
    etaleDerivedPushforward f ⋙ etaleDerivedRestrictScalars φ Y ⟶
      etaleDerivedRestrictScalars φ X ⋙ etaleDerivedPushforward f := by
  -- Pin the composite's existence to the constructed model, not a legacy instance.
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        (etaleModuleRestrictScalars φ X ⋙ etaleModulePushforward f Λ1))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ)) :=
    Functor.KInjectiveModel.hasRightDerived.{u}
      (etaleModuleRestrictScalars φ X ⋙ etaleModulePushforward f Λ1)
  exact
    (Functor.isoWhiskerRight
        (Functor.KInjectiveModel.totalRightDerivedIso.{u}
          (etaleModulePushforward f Λ2)).symm
        (etaleDerivedRestrictScalars φ Y) ≪≫
      Functor.KInjectiveModel.postcomposeIso.{u}
        (etaleModulePushforward f Λ2) (etaleModuleRestrictScalars φ Y) ≪≫
      Functor.KInjectiveModel.mapIso.{u}
        (etaleModulePushforward f Λ2 ⋙ etaleModuleRestrictScalars φ Y)
        (etaleModuleRestrictScalars_pushforwardIso φ f) ≪≫
      Functor.KInjectiveModel.totalRightDerivedIso.{u}
        (etaleModuleRestrictScalars φ X ⋙ etaleModulePushforward f Λ1)).hom ≫
      RightDerived.Cochain.ExactFirst.comparison
        (ExactFunctor.of (etaleModuleRestrictScalars φ X)) (etaleModulePushforward f Λ1)

/-- Invertibility of the specified forward coefficient comparison.
This is a separate proof obligation: restriction need not preserve K-injectives,
so the generic exact-first preservation-of-K-injectives criterion does not apply. -/
theorem etaleDerivedRestrictScalars_pushforwardComparison_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))] :
    IsIso (etaleDerivedRestrictScalars_pushforwardComparison φ f) := by
  sorry

/-- Derived small-étale pushforward commutes with restriction of scalars. -/
def etaleDerivedRestrictScalars_pushforwardIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))] :
    etaleDerivedPushforward f ⋙ etaleDerivedRestrictScalars φ Y ≅
      etaleDerivedRestrictScalars φ X ⋙ etaleDerivedPushforward f := by
  letI := etaleDerivedRestrictScalars_pushforwardComparison_isIso φ f
  exact asIso (etaleDerivedRestrictScalars_pushforwardComparison φ f)

/-- The component of the derived pushforward comparison at an object of
`D(X_étale, Λ2)`. -/
def etaleDerivedRestrictScalars_pushforwardIso_hom_app {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))]
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))) :
    (etaleDerivedRestrictScalars φ Y).obj ((etaleDerivedPushforward f).obj K) ≅
      (etaleDerivedPushforward f).obj ((etaleDerivedRestrictScalars φ X).obj K) :=
  (etaleDerivedRestrictScalars_pushforwardIso φ f).app K

/-- The mate comparison from derived pushforward followed by extension of scalars
to extension of scalars followed by derived pushforward, for torsion coefficients. -/
def etaleDerivedExtendScalars_pushforwardComparison {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ Y)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    (_hΛ1 : AddMonoid.IsTorsion Λ1) (_hΛ2 : AddMonoid.IsTorsion Λ2) :
    etaleDerivedPushforward f ⋙ etaleDerivedExtendScalars φ Y ⟶
      etaleDerivedExtendScalars φ X ⋙ etaleDerivedPushforward f :=
  ((mateEquiv
        (etaleDerivedExtendRestrictAdjunction φ X)
        (etaleDerivedExtendRestrictAdjunction φ Y)).symm
      (etaleDerivedRestrictScalars_pushforwardIso φ f).inv)

/-- For a proper morphism between quasi-compact quasi-separated schemes and
torsion coefficient rings, the derived extension-of-scalars pushforward comparison
is invertible. -/
instance etaleDerivedExtendScalars_pushforward_isIso {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsProper f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ Y)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    (hΛ1 : AddMonoid.IsTorsion Λ1) (hΛ2 : AddMonoid.IsTorsion Λ2) :
    IsIso (etaleDerivedExtendScalars_pushforwardComparison φ f hΛ1 hΛ2) :=
  sorry

/-- The component of the derived pushforward/extension-of-scalars comparison. -/
def etaleDerivedExtendScalars_pushforwardComparison_app {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ1)]
    [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [Y.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [((smallEtalePullback f).sheafPushforwardContinuous
        (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology).Additive]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ1) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived
        ((smallEtalePullback f).sheafPushforwardContinuous
          (ModuleCat.{u} Λ2) Y.smallEtaleTopology X.smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2)) (up ℤ))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ Y)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    (hΛ1 : AddMonoid.IsTorsion Λ1) (hΛ2 : AddMonoid.IsTorsion Λ2)
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))) :
    (etaleDerivedExtendScalars φ Y).obj ((etaleDerivedPushforward f).obj K) ⟶
      (etaleDerivedPushforward f).obj ((etaleDerivedExtendScalars φ X).obj K) :=
  (etaleDerivedExtendScalars_pushforwardComparison φ f hΛ1 hΛ2).app K

/-- The mate comparison from derived extension by zero followed by extension of
scalars to extension of scalars followed by derived extension by zero. -/
def etaleDerivedExtendScalars_extensionByZeroComparison {U X : Scheme.{u}} (j : U ⟶ X)
    [Etale j]
    [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ V : U.Etale, HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{u} Λ1)]
    [∀ V : U.Etale, HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{u} Λ2)]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{u} Λ1)]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ1, (etaleRestriction j).op.HasLeftKanExtension F]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ2, (etaleRestriction j).op.HasLeftKanExtension F]
    [(ModuleCat.restrictScalars φ).PreservesLeftKanExtensions (etaleRestriction j).op]
    [U.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.PreservesSheafification (ModuleCat.restrictScalars φ)]
    [(etaleExtensionByZero j (ModuleCat.{u} Λ1)).Additive]
    [(etaleExtensionByZero j (ModuleCat.{u} Λ2)).Additive]
    [PreservesFiniteLimits (etaleExtensionByZero j (ModuleCat.{u} Λ1))]
    [PreservesFiniteColimits (etaleExtensionByZero j (ModuleCat.{u} Λ1))]
    [PreservesFiniteLimits (etaleExtensionByZero j (ModuleCat.{u} Λ2))]
    [PreservesFiniteColimits (etaleExtensionByZero j (ModuleCat.{u} Λ2))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ U)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    (etaleExtensionByZero j (ModuleCat.{u} Λ1)).mapDerivedCategory ⋙
        etaleDerivedExtendScalars φ X ⟶
      etaleDerivedExtendScalars φ U ⋙
        (etaleExtensionByZero j (ModuleCat.{u} Λ2)).mapDerivedCategory :=
  ((mateEquiv
        (etaleDerivedExtendRestrictAdjunction φ U)
        (etaleDerivedExtendRestrictAdjunction φ X)).symm
      (etaleDerivedRestrictScalars_extensionByZeroIso φ j).inv)

/-- The mate of the restriction-of-scalars extension-by-zero comparison along
derived extension ⊣ derived restriction is an isomorphism. -/
instance etaleDerivedExtendScalars_extensionByZero_isIso {U X : Scheme.{u}}
    (j : U ⟶ X) [Etale j]
    [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ1)]
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ2)]
    [∀ V : U.Etale, HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{u} Λ1)]
    [∀ V : U.Etale, HasWeakSheafify (U.smallEtaleTopology.over V) (ModuleCat.{u} Λ2)]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{u} Λ1)]
    [∀ V : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over V) (ModuleCat.{u} Λ2)]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ2))]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ1, (etaleRestriction j).op.HasLeftKanExtension F]
    [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ2, (etaleRestriction j).op.HasLeftKanExtension F]
    [(ModuleCat.restrictScalars φ).PreservesLeftKanExtensions (etaleRestriction j).op]
    [U.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars φ)]
    [X.smallEtaleTopology.PreservesSheafification (ModuleCat.restrictScalars φ)]
    [(etaleExtensionByZero j (ModuleCat.{u} Λ1)).Additive]
    [(etaleExtensionByZero j (ModuleCat.{u} Λ2)).Additive]
    [PreservesFiniteLimits (etaleExtensionByZero j (ModuleCat.{u} Λ1))]
    [PreservesFiniteColimits (etaleExtensionByZero j (ModuleCat.{u} Λ1))]
    [PreservesFiniteLimits (etaleExtensionByZero j (ModuleCat.{u} Λ2))]
    [PreservesFiniteColimits (etaleExtensionByZero j (ModuleCat.{u} Λ2))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ U)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))]
    [(Functor.Homotopy.toDerived (etaleModuleExtendScalars φ X)).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ1)) (up ℤ))] :
    IsIso (etaleDerivedExtendScalars_extensionByZeroComparison φ j) :=
  sorry


/-! The modulus ring lives in `Type 0`, independently of the scheme and module
carrier universe. This facade therefore uses the native coefficient functor,
rather than instantiating the legacy equal-ring-universe interface above. -/
namespace ModulusRestriction

variable (Λ : Type u) [Ring Λ] (X : Scheme.{u})

/-- Restrict the actual module sections along the canonical modulus map. -/
abbrev sheafFunctor
    [X.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))] :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))) :=
  sheafCompose X.smallEtaleTopology
    (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))

/-- Native modulus restriction commutes with restriction to the actual étale
neighbourhood, by the equality of the underlying precomposition functors. -/
def sheafRestrictionIso {U : Scheme.{u}} (j : U ⟶ X) [Etale j]
    [X.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]
    [U.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))] :
    etaleRestrictionSheaf j (ModuleCat.{u} Λ) ⋙ sheafFunctor Λ U ≅
      sheafFunctor Λ X ⋙ etaleRestrictionSheaf j
        (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))) :=
  eqToIso (Functor.sheafPushforwardContinuous.compSheafCompose
    (etaleRestriction j) (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))
    U.smallEtaleTopology X.smallEtaleTopology)

instance coextend_hasSheafCompose :
    X.smallEtaleTopology.HasSheafCompose
      (ModuleCat.coextendScalars.{0, u, u} (etaleCoefficientModulusMap Λ)) := by
  letI := (ModuleCat.restrictCoextendScalarsAdj.{u, 0, u}
    (etaleCoefficientModulusMap Λ)).isRightAdjoint
  infer_instance

/-- The pointwise restriction/Hom adjunction, with the original module universe. -/
def adjunction
    [X.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))] :
    sheafFunctor Λ X ⊣ sheafCompose X.smallEtaleTopology
      (ModuleCat.coextendScalars.{0, u, u} (etaleCoefficientModulusMap Λ)) :=
  ((ModuleCat.restrictCoextendScalarsAdj.{u, 0, u}
    (etaleCoefficientModulusMap Λ)).whiskerRight X.Etaleᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) (Iso.refl _) (Iso.refl _)

variable [X.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]

instance isLeftAdjoint : (sheafFunctor Λ X).IsLeftAdjoint :=
  (adjunction Λ X).isLeftAdjoint

instance additive : (sheafFunctor Λ X).Additive where
  map_add {F G f g} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ)).map_add

instance preservesFiniteLimits : PreservesFiniteLimits (sheafFunctor Λ X) := by
  let W := (Functor.whiskeringRight X.Etaleᵒᵖ (ModuleCat.{u} Λ)
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))).obj
      (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))
  letI : PreservesFiniteLimits W := preservesFiniteLimits_of_evaluation W (fun U ↦ by
    change PreservesFiniteLimits
      ((CategoryTheory.evaluation X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj U ⋙
        ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))
    letI : PreservesFiniteLimits ((CategoryTheory.evaluation X.Etaleᵒᵖ (ModuleCat.{u} Λ)).obj U) :=
      ⟨fun J _ _ ↦ inferInstance⟩
    exact comp_preservesFiniteLimits _ _)
  letI : PreservesFiniteLimits (sheafFunctor Λ X ⋙
      sheafToPresheaf X.smallEtaleTopology
        (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    comp_preservesFiniteLimits (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) W
  letI : ReflectsLimitsOfSize.{0, 0}
      (sheafToPresheaf X.smallEtaleTopology
        (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    fullyFaithful_reflectsLimits _
  letI : ReflectsFiniteLimits
      (sheafToPresheaf X.smallEtaleTopology
        (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    ReflectsLimitsOfSize.reflectsFiniteLimits _
  exact preservesFiniteLimits_of_reflects_of_preserves (sheafFunctor Λ X)
    (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))

instance preservesFiniteColimits : PreservesFiniteColimits (sheafFunctor Λ X) :=
  inferInstance

universe w₁ w₂

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
variable [HasDerivedCategory.{w₁} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory.{w₂}
  (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]

/-- The native unbounded restriction to `ZMod n`-modules. The ring is not lifted
and the carriers of the modules stay in the universe of the scheme. -/
def derived : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤
    DerivedCategory (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
  (sheafFunctor Λ X).mapDerivedCategory

instance derived_reflectsIsomorphisms : (derived Λ X).ReflectsIsomorphisms :=
  Functor.mapDerivedCategory_reflectsIsomorphisms (sheafFunctor Λ X)

/-- Modulus restriction preserves the coproducts used in the proper torsion
coefficient argument, without changing coefficient or carrier universes. -/
theorem derived_preservesCoproductsOfShape (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (derived Λ X) := by
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    Limits.comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})
  letI : IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    Hom.instIsGrothendieckAbelian_etaleModuleSheaf Λ X
  letI : IsGrothendieckAbelian.{u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))
  let hcolΛ : HasColimitsOfSize.{u, u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    IsGrothendieckAbelian.hasColimits _
  let hcolZ : HasColimitsOfSize.{u, u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    IsGrothendieckAbelian.hasColimits _
  letI : HasColimitsOfShape (Discrete I)
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    @HasColimitsOfSize.has_colimits_of_shape _ _ hcolΛ (Discrete I) _
  letI : HasColimitsOfShape (Discrete I)
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    @HasColimitsOfSize.has_colimits_of_shape _ _ hcolZ (Discrete I) _
  letI : HasExactColimitsOfShape (Discrete I)
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    Sheaf.hasExactColimitsOfShape X.smallEtaleTopology
  letI : HasExactColimitsOfShape (Discrete I)
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    Sheaf.hasExactColimitsOfShape X.smallEtaleTopology
  letI : PreservesColimitsOfSize.{u, u} (sheafFunctor Λ X) :=
    (adjunction Λ X).leftAdjoint_preservesColimits
  exact Functor.mapDerivedCategory_preservesCoproductsOfShape (sheafFunctor Λ X) I

section CoproductDetection

variable {C : Type*} [Category* C]
variable (G : C ⥤ DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))
variable {I : Type u} (K : I → C)
variable [HasCoproduct K] [HasCoproduct (fun i ↦ G.obj (K i))]
variable [HasCoproduct (fun i ↦ (G ⋙ derived Λ X).obj (K i))]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Composition with native modulus restriction respects the specified
coproduct comparison, as can be checked on each coproduct inclusion. -/
theorem derived_sigmaComparison_comp :
    letI : HasCoproduct (fun i ↦ (derived Λ X).obj (G.obj (K i))) :=
      inferInstanceAs (HasCoproduct (fun i ↦ (G ⋙ derived Λ X).obj (K i)))
    sigmaComparison (G ⋙ derived Λ X) K =
      sigmaComparison (derived Λ X) (fun i ↦ G.obj (K i)) ≫
        (derived Λ X).map (sigmaComparison G K) := by
  letI : HasCoproduct (fun i ↦ (derived Λ X).obj (G.obj (K i))) :=
    inferInstanceAs (HasCoproduct (fun i ↦ (G ⋙ derived Λ X).obj (K i)))
  dsimp only [sigmaComparison, Functor.comp_obj, Functor.comp_map]
  apply Sigma.hom_ext
  intro i
  simp [← Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Coefficient restriction detects the coproduct comparison. This is
coefficient detection and does not assume a bound on the target scheme. -/
theorem derived_sigmaComparison_isIso_iff :
    IsIso (sigmaComparison G K) ↔ IsIso (sigmaComparison (G ⋙ derived Λ X) K) := by
  letI := derived_preservesCoproductsOfShape Λ X I
  rw [derived_sigmaComparison_comp Λ X G K, isIso_comp_left_iff]
  exact (isIso_iff_of_reflects_iso (sigmaComparison G K) (derived Λ X)).symm

end CoproductDetection

end ModulusRestriction

namespace ModulusRestriction

/-! Compatibility of native coefficient restriction with actual derived
restriction to an étale neighbourhood. -/
section Neighbourhood

variable (Λ : Type u) [Ring Λ] {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]
variable [X.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]
variable [U.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify U.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
variable [HasSheafify U.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory
  (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]
variable [HasDerivedCategory
  (Sheaf U.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]

/-- This comparison lifts the equality on actual module sections. The modulus
ring remains in `Type 0` and the module carriers remain in `Type u`. -/
def derivedRestrictionIso :
    NeighbourhoodRestriction.derived j Λ ⋙ derived Λ U ≅
      derived Λ X ⋙ NeighbourhoodRestriction.derived j
        (ZMod (etaleCoefficientModulus Λ)) :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
    (ExactFunctor.of (etaleRestrictionSheaf j (ModuleCat.{u} Λ)))
    (ExactFunctor.of (sheafFunctor Λ U))).symm ≪≫
  Functor.MapDerivedCategory.functorIso (sheafRestrictionIso Λ X j) ≪≫
  ExactFunctor.MapDerivedCategory.compFunctorIso
    (ExactFunctor.of (sheafFunctor Λ X))
    (ExactFunctor.of (etaleRestrictionSheaf j
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))))

/-- The restriction/modulus square transports isomorphisms.  This is the
specified comparison, rather than an abstract choice of an inverse: the
natural isomorphism is the one induced by the equality of the two actual
section functors. -/
theorem derivedRestrictionIso_map_isIso
    {K L : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))}
    (α : K ⟶ L)
    (hα : IsIso ((NeighbourhoodRestriction.derived j Λ).map α)) :
    IsIso ((derived Λ X ⋙
      NeighbourhoodRestriction.derived j
        (ZMod (etaleCoefficientModulus Λ))).map α) := by
  letI := hα
  haveI : IsIso ((derived Λ U).map
      ((NeighbourhoodRestriction.derived j Λ).map α)) := by
    exact Functor.map_isIso (derived Λ U)
      ((NeighbourhoodRestriction.derived j Λ).map α)
  apply (NatIso.isIso_map_iff (derivedRestrictionIso Λ j) α).mp
  change IsIso ((NeighbourhoodRestriction.derived j Λ ⋙ derived Λ U).map α)
  dsimp only [Functor.comp_map]
  exact ‹IsIso ((derived Λ U).map
    ((NeighbourhoodRestriction.derived j Λ).map α))›

end Neighbourhood

section LocalDetection

variable (Λ : Type u) [Ring Λ] {Y : Scheme.{u}} {ι : Type*} (V : ι → Y.Etale)

local instance member_etale (i : ι) : Etale ((V i).hom : (V i).left ⟶ Y) :=
  (V i).prop

variable [Y.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]
variable [∀ i, (V i).left.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ i, HasSheafify (V i).left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology
  (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
variable [∀ i, HasSheafify (V i).left.smallEtaleTopology
  (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
variable [HasDerivedCategory
  (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [∀ i, HasDerivedCategory
  (Sheaf (V i).left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory
  (Sheaf Y.smallEtaleTopology
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]
variable [∀ i, HasDerivedCategory
  (Sheaf (V i).left.smallEtaleTopology
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]

/-- A coefficient-restricted morphism is detected on an actual étale cover.
The local hypotheses are stated before coefficient restriction; the conclusion
uses the specified restriction/modulus square and native modulus reflection. -/
theorem derived_isIso_of_coversTop_of_modulus
    (hV : Y.smallEtaleTopology.CoversTop V)
    {K L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))}
    (α : K ⟶ L)
    (h : ∀ i, IsIso ((NeighbourhoodRestriction.derived
      (U := (V i).left) (X := Y) (V i).hom Λ).map α)) :
    IsIso ((derived Λ Y).map α) := by
  apply NeighbourhoodRestriction.derived_isIso_of_coversTop
    (Λ := ZMod (etaleCoefficientModulus Λ)) V hV ((derived Λ Y).map α)
  intro i
  exact derivedRestrictionIso_map_isIso (Λ := Λ) (U := (V i).left) (X := Y)
    (V i).hom α (h i)

/-- The coproduct comparison after native modulus restriction is detected by
the same actual étale cover.  The input is the restriction of each coproduct
inclusion comparison; `derived_sigmaComparison_comp` and
`derived_sigmaComparison_isIso_iff` then transport it through the specified
restriction/modulus square. -/
theorem derived_sigmaComparison_isIso_of_coversTop_of_modulus
    {C : Type*} [Category* C]
    (G : C ⥤ DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)))
    {I : Type u} (K : I → C)
    [HasCoproduct K] [HasCoproduct (fun i ↦ G.obj (K i))]
    [HasCoproduct (fun i ↦ (G ⋙ derived Λ Y).obj (K i))]
    (hV : Y.smallEtaleTopology.CoversTop V)
    (hlocal : ∀ i, IsIso ((NeighbourhoodRestriction.derived
      (U := (V i).left) (X := Y) (V i).hom Λ).map
        (sigmaComparison G K))) :
    IsIso (sigmaComparison (G ⋙ derived Λ Y) K) := by
  have hσnative : IsIso ((derived Λ Y).map (sigmaComparison G K)) :=
    derived_isIso_of_coversTop_of_modulus Λ V hV (sigmaComparison G K) hlocal
  have hσ : IsIso (sigmaComparison G K) :=
    (isIso_iff_of_reflects_iso (sigmaComparison G K) (derived Λ Y)).mp hσnative
  exact (derived_sigmaComparison_isIso_iff Λ Y G K).mp hσ

end LocalDetection

/-- Native modulus-module sheaves are Grothendieck at the carrier universe.
The certificate uses the usual forgetful functor to groups, without lifting the ring. -/
theorem sheaves_isGrothendieckAbelian (Λ : Type u) [Ring Λ] (X : Scheme.{u})
    [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))] :
    IsGrothendieckAbelian.{u}
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) := by
  letI : PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) :=
    Limits.comp_preservesFilteredColimits
      (forget₂ (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))) AddCommGrpCat.{u})
      (CategoryTheory.forget AddCommGrpCat.{u})
  exact Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))

attribute [local instance] sheaves_isGrothendieckAbelian

section Pushforward

variable (Λ : Type u) [Ring Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Continuous pushforward with the native modulus ring, whose universe is independent
of the universe of the scheme and of the module carriers. -/
abbrev sheafPushforward :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))) :=
  (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))
    Y.smallEtaleTopology X.smallEtaleTopology

/-- The modulus pushforward acts by precomposition on the actual section maps. -/
instance sheafPushforward_additive : (sheafPushforward Λ f).Additive where
  map_add {F G α β} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    rfl

variable [X.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]
variable [Y.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]

/-- The underived comparison is the actual equality of precomposition functors. -/
def sheafPushforwardIso :
    etaleModulePushforward f Λ ⋙ sheafFunctor Λ Y ≅
      sheafFunctor Λ X ⋙ sheafPushforward Λ f :=
  eqToIso (Functor.sheafPushforwardContinuous.compSheafCompose
    (smallEtalePullback f) (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))
    Y.smallEtaleTopology X.smallEtaleTopology)

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
set_option backward.isDefEq.respectTransparency false in
omit [X.smallEtaleTopology.HasSheafCompose
    (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]
  [Y.smallEtaleTopology.HasSheafCompose
    (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]
  [HasSheafify X.smallEtaleTopology
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))] in
/-- A map of native modulus-module complexes whose sections over every actual
pullback of a target étale object are quasi-isomorphisms is a pushforward
quasi-isomorphism. We first compute presheaf cohomology objectwise, then use
exact sheafification and its counit to recover the cohomology sheaves.
This implication does not require the sections functors to be exact. -/
theorem sheafPushforward_quasiIso_of_sections
    {K L : CochainComplex
      (Sheaf X.smallEtaleTopology
        (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ}
    (a : K ⟶ L)
    (hsections : ∀ V : Y.Etaleᵒᵖ,
      QuasiIso ((((sheafSections X.smallEtaleTopology
        (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))).obj
          ((smallEtalePullback f).op.obj V)).mapHomologicalComplex (up ℤ)).map a)) :
    QuasiIso (((sheafPushforward Λ f).mapHomologicalComplex (up ℤ)).map a) := by
  let S := sheafToPresheaf Y.smallEtaleTopology
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))
  let P := presheafToSheaf Y.smallEtaleTopology
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))
  let G := (sheafPushforward Λ f).mapHomologicalComplex (up ℤ)
  let b := G.map a
  haveI : QuasiIso ((S.mapHomologicalComplex (up ℤ)).map b) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro V
    exact hsections V
  haveI : QuasiIso ((S.mapHomologicalComplex (up ℤ) ⋙
      P.mapHomologicalComplex (up ℤ)).map b) :=
    inferInstanceAs (QuasiIso ((P.mapHomologicalComplex (up ℤ)).map
      ((S.mapHomologicalComplex (up ℤ)).map b)))
  let e : S.mapHomologicalComplex (up ℤ) ⋙ P.mapHomologicalComplex (up ℤ) ≅
      𝟭 (CochainComplex
        (Sheaf Y.smallEtaleTopology
          (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ) :=
    Functor.mapHomologicalComplexCompIso (Iso.refl (S ⋙ P)) (up ℤ) ≪≫
      NatIso.mapHomologicalComplex
        (asIso (sheafificationAdjunction Y.smallEtaleTopology
          (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))).counit) (up ℤ) ≪≫
      Functor.mapHomologicalComplexIdIso _ (up ℤ)
  have comm := e.hom.naturality b
  simp only [Functor.id_map] at comm
  haveI : QuasiIso (e.hom.app (G.obj K) ≫ b) := by
    rw [← comm]
    infer_instance
  exact quasiIso_of_comp_left (e.hom.app (G.obj K)) b

variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory
  (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]
variable [HasDerivedCategory
  (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology))
  (HomologicalComplex.quasiIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ))]
variable [HasRightDerivedFunctor (RightDerived.Cochain.toDerived (sheafPushforward Λ f))
  (HomologicalComplex.quasiIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) (up ℤ))]

/-- Modulus pushforward in the same total-derived convention as `etaleDerivedPushforward`.
In particular, the ring `ZMod n` is not placed in `Type u`. -/
abbrev derivedPushforward := RightDerived.Cochain.functor (sheafPushforward Λ f)

/-- The invertible part of the native comparison uses the actual source K-injective
model. Its last functor is that model of the composite, so no assumed existence of
a derived composite or preservation of K-injectives by restriction is used. -/
def pushforwardToModelIso :
    etaleDerivedPushforward (Λ := Λ) f ⋙ derived Λ Y ≅
      Functor.KInjectiveModel.derived.{u} (sheafFunctor Λ X ⋙ sheafPushforward Λ f) :=
  Functor.isoWhiskerRight
      (Functor.KInjectiveModel.totalRightDerivedIso.{u} (etaleModulePushforward f Λ)).symm
      (derived Λ Y) ≪≫
    Functor.KInjectiveModel.postcomposeIso.{u}
      (etaleModulePushforward f Λ) (sheafFunctor Λ Y) ≪≫
    Functor.KInjectiveModel.mapIso.{u}
      (etaleModulePushforward f Λ ⋙ sheafFunctor Λ Y) (sheafPushforwardIso Λ f)

/-- The native forward comparison to modulus coefficients. The composite's derived
existence is pinned to its constructed K-injective model, independently of the legacy
iterated-model instances. Invertibility requires the local cohomology argument. -/
def pushforwardComparison :
    etaleDerivedPushforward (Λ := Λ) f ⋙ derived Λ Y ⟶
      derived Λ X ⋙ derivedPushforward Λ f := by
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (sheafFunctor Λ X ⋙ sheafPushforward Λ f))
      (HomologicalComplex.quasiIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)) :=
    Functor.KInjectiveModel.hasRightDerived.{u} (sheafFunctor Λ X ⋙ sheafPushforward Λ f)
  exact ((pushforwardToModelIso Λ f) ≪≫
      Functor.KInjectiveModel.totalRightDerivedIso.{u}
        (sheafFunctor Λ X ⋙ sheafPushforward Λ f)).hom ≫
    RightDerived.Cochain.ExactFirst.comparison
      (ExactFunctor.of (sheafFunctor Λ X)) (sheafPushforward Λ f)

/-- Naturality of the actual forward coefficient comparison with respect to
the specified coproduct comparison, without using its invertibility. -/
theorem pushforwardComparison_sigmaComparison {I : Type u}
    (K : I → DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))
    [HasCoproduct K]
    [HasCoproduct (fun i ↦ (etaleDerivedPushforward (Λ := Λ) f ⋙ derived Λ Y).obj (K i))]
    [HasCoproduct (fun i ↦ (derived Λ X ⋙ derivedPushforward Λ f).obj (K i))] :
    sigmaComparison (etaleDerivedPushforward (Λ := Λ) f ⋙ derived Λ Y) K ≫
        (pushforwardComparison Λ f).app (∐ K) =
      Limits.Sigma.map (fun i ↦ (pushforwardComparison Λ f).app (K i)) ≫
        sigmaComparison (derived Λ X ⋙ derivedPushforward Λ f) K := by
  apply Limits.Sigma.hom_ext
  intro i
  simp only [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map_assoc, Category.assoc,
    ι_comp_sigmaComparison]
  exact (pushforwardComparison Λ f).naturality (Limits.Sigma.ι K i)

/-- A sufficient computation criterion for the specified native forward map.
It only concerns the replacement augmentation of the restriction of the actual
source model; it makes no assertion that restriction preserves K-injectives.
The local section/cohomology argument of Stacks 0D6J must supply `hacyclic`. -/
theorem pushforwardComparison_isIso_of_modelAugmentation_quasiIso
    (hacyclic : ∀ K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ,
      QuasiIso (((sheafPushforward Λ f).mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u}
          (Sheaf X.smallEtaleTopology
            (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))).app
          (((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
              (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).obj K))))) :
    IsIso (pushforwardComparison Λ f) := by
  letI : HasRightDerivedFunctor
      (RightDerived.Cochain.toDerived (sheafFunctor Λ X ⋙ sheafPushforward Λ f))
      (HomologicalComplex.quasiIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)) :=
    Functor.KInjectiveModel.hasRightDerived.{u} (sheafFunctor Λ X ⋙ sheafPushforward Λ f)
  have hcompare := RightDerived.Cochain.ExactFirst.comparison_isIso_of_modelAugmentation_quasiIso
    (ExactFunctor.of (sheafFunctor Λ X)) (sheafPushforward Λ f) hacyclic
  dsimp only [pushforwardComparison]
  exact IsIso.comp_isIso'
    ((pushforwardToModelIso Λ f ≪≫
      Functor.KInjectiveModel.totalRightDerivedIso.{u}
        (sheafFunctor Λ X ⋙ sheafPushforward Λ f)).isIso_hom)
    hcompare

/-- The local computation required for the native forward comparison can be
stated on the specified augmentation itself, at the actual pullbacks of target
étale objects. Sectionwise quasi-isomorphisms give cohomology-sheaf
isomorphisms by `sheafPushforward_quasiIso_of_sections`, then feed the existing
model-augmentation criterion. This theorem does not supply the local computation. -/
theorem pushforwardComparison_isIso_of_modelAugmentation_sections_quasiIso
    (hsections : ∀ (K : CochainComplex
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) (V : Y.Etaleᵒᵖ),
      QuasiIso ((((sheafSections X.smallEtaleTopology
        (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))).obj
          ((smallEtalePullback f).op.obj V)).mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u}
          (Sheaf X.smallEtaleTopology
            (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))).app
          (((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
              (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).obj K))))) :
    IsIso (pushforwardComparison Λ f) := by
  apply pushforwardComparison_isIso_of_modelAugmentation_quasiIso Λ f
  intro K
  exact sheafPushforward_quasiIso_of_sections Λ f _ (hsections K)

/- The remaining 0D6J calculation is isolated at the actual local sections
   of the specified augmentation.  This is a named proposition so that the
   unresolved homological argument is visible to downstream users and can be
   discharged without changing the comparison construction. -/
theorem pushforwardComparison_modelAugmentation_sections_quasiIso :
    ∀ (K : CochainComplex
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) (V : Y.Etaleᵒᵖ),
      QuasiIso ((((sheafSections X.smallEtaleTopology
        (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))).obj
          ((smallEtalePullback f).op.obj V)).mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u}
          (Sheaf X.smallEtaleTopology
            (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))).app
          (((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
              (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).obj K)))) := by
  sorry

/-- The augmentation of the restricted source K-injective model is a
pushforward quasi-isomorphism. This is the local sections/cohomology obligation
of Stacks 0D6J; it does not assert that restriction preserves K-injectives. -/
theorem pushforwardComparison_modelAugmentation_quasiIso :
    ∀ K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ,
      QuasiIso (((sheafPushforward Λ f).mapHomologicalComplex (up ℤ)).map
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u}
          (Sheaf X.smallEtaleTopology
            (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))).app
          (((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj
            ((CochainComplex.KInjectiveResolution.Construction.replacement.{u}
              (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).obj K)))) := by
  intro K
  exact sheafPushforward_quasiIso_of_sections Λ f _
    (pushforwardComparison_modelAugmentation_sections_quasiIso Λ f K)

/-- The specified native coefficient comparison is invertible, by the
pushforward acyclicity of the restricted source model's augmentation. -/
theorem pushforwardComparison_isIso : IsIso (pushforwardComparison Λ f) :=
  pushforwardComparison_isIso_of_modelAugmentation_quasiIso Λ f
    (pushforwardComparison_modelAugmentation_quasiIso Λ f)

/-- Derived pushforward commutes with native modulus restriction. The inverse
is the unique inverse of `pushforwardComparison`, certified by the named
invertibility theorem above. -/
def pushforwardIso :
    etaleDerivedPushforward (Λ := Λ) f ⋙ derived Λ Y ≅
      derived Λ X ⋙ derivedPushforward Λ f := by
  letI := pushforwardComparison_isIso Λ f
  exact asIso (pushforwardComparison Λ f)

@[simp] theorem pushforwardIso_hom :
    (pushforwardIso Λ f).hom = pushforwardComparison Λ f :=
  rfl

end Pushforward

end ModulusRestriction


/-! Canonical universe transport for finite cyclic coefficients. Only the
coefficient ring is lifted: sections and coproduct indices remain in `Type u`.
The equivalence is restriction along `ULift.ringEquiv`, not a choice of modules. -/
namespace ZModUniverseTransport

set_option backward.isDefEq.respectTransparency false

variable (n : ℕ)

/-- The specified coefficient equivalence, with unchanged module carriers. -/
abbrev moduleEquivalence : ModuleCat.{u} (ZMod n) ≌ ModuleCat.{u} (ULift.{u} (ZMod n)) :=
  ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv

/-- The scalar action is transported by the specified map `ULift.down`. -/
@[simp] theorem moduleEquivalence_smul (M : ModuleCat.{u} (ZMod n))
    (r : ULift.{u} (ZMod n)) :
    ((moduleEquivalence.{u} n).functor.obj M).smul r = M.smul r.down := rfl

/-- The inverse scalar action is transported by the specified map `ULift.up`. -/
@[simp] theorem moduleEquivalence_inverse_smul (M : ModuleCat.{u} (ULift.{u} (ZMod n)))
    (r : ZMod n) :
    ((moduleEquivalence.{u} n).inverse.obj M).smul r = M.smul (ULift.up r) := rfl

/-- Coefficient equivalence preserves the sheaf condition at the size of the site. -/
instance (priority := 2000) moduleFunctor_hasSheafCompose (X : Scheme.{u}) :
    X.smallEtaleTopology.HasSheafCompose (moduleEquivalence.{u} n).functor := by
  letI := (moduleEquivalence.{u} n).symm.toAdjunction.isRightAdjoint
  exact hasSheafCompose_of_preservesLimitsOfSize
    (F := (moduleEquivalence.{u} n).functor) X.smallEtaleTopology

/-- The explicit inverse coefficient functor also preserves the sheaf condition. -/
instance (priority := 2000) moduleInverse_hasSheafCompose (X : Scheme.{u}) :
    X.smallEtaleTopology.HasSheafCompose (moduleEquivalence.{u} n).inverse := by
  letI := (moduleEquivalence.{u} n).toAdjunction.isRightAdjoint
  exact hasSheafCompose_of_preservesLimitsOfSize
    (F := (moduleEquivalence.{u} n).inverse) X.smallEtaleTopology

/-- Lift the coefficient ring by restricting along `ULift.down`. -/
abbrev sheafFunctor (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))) :=
  letI := moduleFunctor_hasSheafCompose n X
  sheafCompose X.smallEtaleTopology (moduleEquivalence.{u} n).functor

/-- The inverse restricts along the canonical ring homomorphism `ULift.up`. -/
abbrev sheafInverse (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))) ⥤
      Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)) :=
  letI := moduleInverse_hasSheafCompose n X
  sheafCompose X.smallEtaleTopology (moduleEquivalence.{u} n).inverse

/-- Sectionwise coefficient equivalence, with the unit and counit of the
specified module equivalence. -/
def sheafEquivalence (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)) ≌
      Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))) where
  functor := sheafFunctor n X
  inverse := sheafInverse n X
  unitIso := NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _
    ((Functor.rightUnitor F.obj).symm ≪≫
      Functor.isoWhiskerLeft F.obj (moduleEquivalence.{u} n).unitIso ≪≫
      (Functor.associator F.obj (moduleEquivalence.{u} n).functor
        (moduleEquivalence.{u} n).inverse).symm)) (by
    intro F G α
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact (moduleEquivalence.{u} n).unitIso.hom.naturality (α.hom.app U))
  counitIso := NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _
    (Functor.associator F.obj (moduleEquivalence.{u} n).inverse
        (moduleEquivalence.{u} n).functor ≪≫
      Functor.isoWhiskerLeft F.obj (moduleEquivalence.{u} n).counitIso ≪≫
      Functor.rightUnitor F.obj)) (by
    intro F G α
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact (moduleEquivalence.{u} n).counitIso.hom.naturality (α.hom.app U))
  functor_unitIso_comp F := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    change (moduleEquivalence.{u} n).functor.map
        (𝟙 _ ≫ (moduleEquivalence.{u} n).unitIso.hom.app (F.obj.obj U) ≫ 𝟙 _) ≫
      (𝟙 _ ≫ (moduleEquivalence.{u} n).counitIso.hom.app
        ((moduleEquivalence.{u} n).functor.obj (F.obj.obj U)) ≫ 𝟙 _) = 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    exact (moduleEquivalence.{u} n).functor_unitIso_comp (F.obj.obj U)

instance sheafFunctor_isEquivalence (X : Scheme.{u}) :
    (sheafFunctor n X).IsEquivalence := (sheafEquivalence n X).isEquivalence_functor

instance sheafInverse_isEquivalence (X : Scheme.{u}) :
    (sheafInverse n X).IsEquivalence := (sheafEquivalence n X).isEquivalence_inverse

instance sheafFunctor_additive (X : Scheme.{u}) : (sheafFunctor n X).Additive where
  map_add {F G α β} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact (moduleEquivalence.{u} n).functor.map_add

instance sheafInverse_additive (X : Scheme.{u}) : (sheafInverse n X).Additive where
  map_add {F G α β} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    exact (moduleEquivalence.{u} n).inverse.map_add

section Derived

variable (X : Scheme.{u})
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))))]

/-- Canonical unbounded derived equivalence induced by the coefficient ring equivalence. -/
def derivedEquivalence :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ≌
      DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))) :=
  (sheafEquivalence n X).mapDerivedCategory

/-- Forward coefficient transport on the derived category. -/
abbrev derived := (sheafFunctor n X).mapDerivedCategory

instance derived_isEquivalence : (derived n X).IsEquivalence :=
  (derivedEquivalence n X).isEquivalence_functor

/-- Homology commutes with the specified coefficient transport. -/
def homologyIso (q : ℤ) :
    derived n X ⋙ DerivedCategory.homologyFunctor _ q ≅
      DerivedCategory.homologyFunctor _ q ⋙ sheafFunctor n X :=
  Functor.MapDerivedCategory.homologyFunctorIso (sheafFunctor n X) q

/-- Sectionwise coefficient transport detects zero sheaves. -/
theorem sheafFunctor_isZero_iff (M : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) :
    IsZero ((sheafFunctor n X).obj M) ↔ IsZero M := by
  simp only [IsZero.iff_id_eq_zero]
  rw [← (sheafFunctor n X).map_id M, Functor.map_eq_zero_iff]

/-- Lower cohomological bounds are unchanged by canonical coefficient transport. -/
theorem derived_isGE_iff
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) (a : ℤ) :
    ((derived n X).obj K).IsGE a ↔ K.IsGE a := by
  simp only [DerivedCategory.isGE_iff]
  constructor <;> intro h q hq
  · exact (sheafFunctor_isZero_iff n X _).mp
      (((homologyIso n X q).app K).isZero_iff.mp (h q hq))
  · exact ((homologyIso n X q).app K).isZero_iff.mpr
      ((sheafFunctor_isZero_iff n X _).mpr (h q hq))

/-- Upper cohomological bounds are unchanged by canonical coefficient transport. -/
theorem derived_isLE_iff
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))) (a : ℤ) :
    ((derived n X).obj K).IsLE a ↔ K.IsLE a := by
  simp only [DerivedCategory.isLE_iff]
  constructor <;> intro h q hq
  · exact (sheafFunctor_isZero_iff n X _).mp
      (((homologyIso n X q).app K).isZero_iff.mp (h q hq))
  · exact ((homologyIso n X q).app K).isZero_iff.mpr
      ((sheafFunctor_isZero_iff n X _).mpr (h q hq))


section Coproduct

variable {C : Type*} [Category* C]
variable (G : C ⥤ DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))
variable {I : Type u} (K : I → C)
variable [HasCoproduct K] [HasCoproduct (fun i ↦ G.obj (K i))]
variable [HasCoproduct (fun i ↦ (G ⋙ derived n X).obj (K i))]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Coefficient transport of the actual coproduct comparison, for `Type u` indices. -/
theorem derived_sigmaComparison_comp :
    letI : HasCoproduct (fun i ↦ (derived n X).obj (G.obj (K i))) :=
      inferInstanceAs (HasCoproduct (fun i ↦ (G ⋙ derived n X).obj (K i)))
    sigmaComparison (G ⋙ derived n X) K =
      sigmaComparison (derived n X) (fun i ↦ G.obj (K i)) ≫
        (derived n X).map (sigmaComparison G K) := by
  letI : HasCoproduct (fun i ↦ (derived n X).obj (G.obj (K i))) :=
    inferInstanceAs (HasCoproduct (fun i ↦ (G ⋙ derived n X).obj (K i)))
  dsimp only [sigmaComparison, Functor.comp_obj, Functor.comp_map]
  apply Sigma.hom_ext
  intro i
  simp [← Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Canonical coefficient transport detects the coproduct comparison. -/
theorem derived_sigmaComparison_isIso_iff :
    IsIso (sigmaComparison G K) ↔ IsIso (sigmaComparison (G ⋙ derived n X) K) := by
  letI : HasCoproduct (fun i ↦ (derived n X).obj (G.obj (K i))) :=
    inferInstanceAs (HasCoproduct (fun i ↦ (G ⋙ derived n X).obj (K i)))
  letI : PreservesColimitsOfSize.{u, u} (derived n X) :=
    (derivedEquivalence n X).toAdjunction.leftAdjoint_preservesColimits
  letI : PreservesColimitsOfShape (Discrete I) (derived n X) :=
    PreservesColimitsOfSize.preservesColimitsOfShape
  letI : PreservesColimit (Discrete.functor (fun i ↦ G.obj (K i))) (derived n X) :=
    PreservesColimitsOfShape.preservesColimit
  letI : IsIso (sigmaComparison (derived n X) (fun i ↦ G.obj (K i))) := by
    rw [← PreservesCoproduct.inv_hom]
    infer_instance
  rw [derived_sigmaComparison_comp n X G K, isIso_comp_left_iff]
  exact (isIso_iff_of_reflects_iso (sigmaComparison G K) (derived n X)).symm

end Coproduct

end Derived


section Neighbourhood

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- The neighbourhood square is the equality of actual precomposition on sections. -/
def sheafRestrictionIso :
    etaleRestrictionSheaf j (ModuleCat.{u} (ZMod n)) ⋙ sheafFunctor n U ≅
      sheafFunctor n X ⋙ etaleRestrictionSheaf j (ModuleCat.{u} (ULift.{u} (ZMod n))) :=
  by
    letI := moduleFunctor_hasSheafCompose n X
    letI := moduleFunctor_hasSheafCompose n U
    exact eqToIso (Functor.sheafPushforwardContinuous.compSheafCompose
      (etaleRestriction j) (moduleEquivalence.{u} n).functor
      U.smallEtaleTopology X.smallEtaleTopology)

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
variable [HasSheafify U.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))]
variable [HasSheafify U.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))))]
variable [HasDerivedCategory (Sheaf U.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))))]

/-- Derived restriction square induced by the specified sectionwise square. -/
def derivedRestrictionIso :
    NeighbourhoodRestriction.derived j (ZMod n) ⋙ derived n U ≅
      derived n X ⋙ NeighbourhoodRestriction.derived j (ULift.{u} (ZMod n)) :=
  (ExactFunctor.MapDerivedCategory.compFunctorIso
    (ExactFunctor.of (etaleRestrictionSheaf j (ModuleCat.{u} (ZMod n))))
    (ExactFunctor.of (sheafFunctor n U))).symm ≪≫
  Functor.MapDerivedCategory.functorIso (sheafRestrictionIso n j) ≪≫
  ExactFunctor.MapDerivedCategory.compFunctorIso
    (ExactFunctor.of (sheafFunctor n X))
    (ExactFunctor.of (etaleRestrictionSheaf j (ModuleCat.{u} (ULift.{u} (ZMod n)))))

end Neighbourhood


section Pushforward

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Native continuous pushforward, with coefficient and carrier universes independent. -/
abbrev sheafPushforward :
    Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)) ⥤
      Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n)) :=
  (smallEtalePullback f).sheafPushforwardContinuous
    (ModuleCat.{u} (ZMod n)) Y.smallEtaleTopology X.smallEtaleTopology

/-- Native pushforward is additive on its actual section maps. -/
instance (priority := 1100) sheafPushforward_additive : (sheafPushforward n f).Additive where
  map_add {F G α β} := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext U
    rfl

/-- The coefficient square for the actual continuous pushforward on sections. -/
def sheafPushforwardIso :
    sheafPushforward n f ⋙ sheafFunctor n Y ≅
      sheafFunctor n X ⋙ etaleModulePushforward f (ULift.{u} (ZMod n)) :=
  by
    letI := moduleFunctor_hasSheafCompose n X
    letI := moduleFunctor_hasSheafCompose n Y
    exact eqToIso (Functor.sheafPushforwardContinuous.compSheafCompose
      (smallEtalePullback f) (moduleEquivalence.{u} n).functor
      Y.smallEtaleTopology X.smallEtaleTopology)

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ZMod n))]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ZMod n)))]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n))))]
variable [HasRightDerivedFunctor (RightDerived.Cochain.toDerived (sheafPushforward n f))
  (HomologicalComplex.quasiIso (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (up ℤ))]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived (etaleModulePushforward f (ULift.{u} (ZMod n))))
  (HomologicalComplex.quasiIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} (ZMod n)))) (up ℤ))]

/-- This is precisely the total right-derived convention of the native proper facade. -/
abbrev derivedPushforward := RightDerived.Cochain.functor (sheafPushforward n f)

/-- The explicit coefficient equivalence preserves K-injective complexes because
its inverse is an exact left adjoint. -/
theorem sheafFunctor_preservesKInjectives
    (I : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) ℤ)
    (hI : I.IsKInjective) :
    CochainComplex.IsKInjective (((sheafFunctor n X).mapHomologicalComplex (up ℤ)).obj I) := by
  letI := hI
  let adj : sheafInverse n X ⊣ sheafFunctor n X :=
    (sheafEquivalence n X).symm.toAdjunction
  exact CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint I
    adj (ExactFunctor.of (sheafInverse n X)).property

/-- Compare actual source models using the actual coefficient/pushforward square. -/
def pushforwardToModelIso :
    derivedPushforward n f ⋙ derived n Y ≅
      KInjectiveModel.derived.{u}
        (sheafFunctor n X ⋙ etaleModulePushforward f (ULift.{u} (ZMod n))) :=
  Functor.isoWhiskerRight
      (KInjectiveModel.totalRightDerivedIso.{u} (sheafPushforward n f)).symm
      (derived n Y) ≪≫
    KInjectiveModel.postcomposeIso.{u} (sheafPushforward n f) (sheafFunctor n Y) ≪≫
    KInjectiveModel.mapIso.{u} _ (sheafPushforwardIso n f)

/-- Canonical derived pushforward transport. Exact coefficient equivalence preserves
K-injectives; thus this comparison needs no new cohomological or properness hypothesis. -/
def pushforwardIso :
    derivedPushforward n f ⋙ derived n Y ≅
      derived n X ⋙ RightDerived.Cochain.functor
        (etaleModulePushforward f (ULift.{u} (ZMod n))) := by
  let H := sheafFunctor n X ⋙ etaleModulePushforward f (ULift.{u} (ZMod n))
  letI : HasRightDerivedFunctor (RightDerived.Cochain.toDerived H)
      (HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))) (up ℤ)) :=
    KInjectiveModel.hasRightDerived.{u} H
  exact pushforwardToModelIso n f ≪≫ KInjectiveModel.totalRightDerivedIso.{u} H ≪≫
    (RightDerived.Cochain.ExactFirst.isoOfPreservesKInjectives
      (ExactFunctor.of (sheafFunctor n X))
      (etaleModulePushforward f (ULift.{u} (ZMod n)))
      (fun I hI ↦ sheafFunctor_preservesKInjectives n I hI)).symm

/-- The forward transport map is fixed by the sectionwise square and the specified
right-derived comparison, rather than supplied as an arbitrary isomorphism. -/
abbrev pushforwardComparison := (pushforwardIso n f).hom

/-- Invertibility of the specified coefficient/pushforward comparison. -/
theorem pushforwardComparison_isIso : IsIso (pushforwardComparison n f) := by
  infer_instance

/-- The actual pushforward transport square with the specified coproduct comparison. -/
theorem pushforwardComparison_sigmaComparison {I : Type u}
    (K : I → DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod n))))
    [HasCoproduct K]
    [HasCoproduct (fun i ↦ (derivedPushforward n f ⋙ derived n Y).obj (K i))]
    [HasCoproduct (fun i ↦ (derived n X ⋙ RightDerived.Cochain.functor
      (etaleModulePushforward f (ULift.{u} (ZMod n)))).obj (K i))] :
    sigmaComparison (derivedPushforward n f ⋙ derived n Y) K ≫
        (pushforwardComparison n f).app (∐ K) =
      Limits.Sigma.map (fun i ↦ (pushforwardComparison n f).app (K i)) ≫
        sigmaComparison (derived n X ⋙ RightDerived.Cochain.functor
          (etaleModulePushforward f (ULift.{u} (ZMod n)))) K := by
  apply Limits.Sigma.hom_ext
  intro i
  simp only [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map_assoc, Category.assoc,
    ι_comp_sigmaComparison]
  exact (pushforwardComparison n f).naturality (Limits.Sigma.ι K i)

end Pushforward

end ZModUniverseTransport

namespace LocalFreeSections

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe r
variable (R : Type r) [Ring R] {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{max u r} R)]

/-- The canonical free sheaf at the actual pullback of `V`. -/
abbrev freeSheaf (V : Y.Etaleᵒᵖ) :
    Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R) :=
  (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheaf R).obj
    (((smallEtalePullback f).op.obj V).unop)

/-- The representing object placed in degree zero. -/
abbrev freeComplex (V : Y.Etaleᵒᵖ) :=
  (CochainComplex.singleFunctor
    (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) 0).obj (freeSheaf R f V)

/-- The larger universe of sheaf morphisms requires lifting section carriers,
not lifting the coefficient ring. These are the actual sections at `u(V)`. -/
abbrev sectionsFunctor (V : Y.Etaleᵒᵖ) :=
  (sheafSections X.smallEtaleTopology (ModuleCat.{max u r} R)).obj
      ((smallEtalePullback f).op.obj V) ⋙
    forget₂ (ModuleCat.{max u r} R) AddCommGrpCat ⋙
    AddCommGrpCat.uliftFunctor.{u + 1}

abbrev sectionsComplex (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ) :=
  ((sectionsFunctor R f V).mapHomologicalComplex (up ℤ)).obj K

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{max u r} R)] in
/-- The comparison uses the evaluated coefficient sheaf, with only its
additive carrier raised to the universe of sheaf morphisms. -/
theorem sectionsComplex_X (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) :
    (sectionsComplex R f V K).X n =
      AddCommGrpCat.of (ULift.{u + 1}
        ((K.X n).obj.obj ((smallEtalePullback f).op.obj V))) := rfl

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{max u r} R)] in
@[simp] theorem sectionsComplex_d_apply (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (i j : ℤ) (s : (sectionsComplex R f V K).X i) :
    (sectionsComplex R f V K).d i j s =
      ULift.up ((K.d i j).hom.app ((smallEtalePullback f).op.obj V) s.down) := rfl

/-- The additive comparison is evaluation at the identity generator after
restriction of a Hom cochain to its only nonzero source degree. Its inverse
uses the explicit Yoneda map and `Cochain.fromSingleMk`. -/
def homSectionsEquiv (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) :
    CochainComplex.HomComplex.Cochain (freeComplex R f V) K n ≃+
      (sectionsComplex R f V K).X n :=
  (CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n)).trans
    ((CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomAddEquiv R
      (((smallEtalePullback f).op.obj V).unop) (K.X n)).trans AddEquiv.ulift.symm)

/-- The inverse is the Yoneda map of the section, extended from degree zero. -/
theorem homSectionsEquiv_symm_apply (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) (s : (sectionsComplex R f V K).X n) :
    (homSectionsEquiv R f V K n).symm s =
      CochainComplex.HomComplex.Cochain.fromSingleMk
        ((CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomAddEquiv R
          (((smallEtalePullback f).op.obj V).unop) (K.X n)).symm s.down)
        (zero_add n) := rfl

/-- Differential compatibility holds in every pair of degrees. -/
theorem homSectionsEquiv_d (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (i j : ℤ) (α : CochainComplex.HomComplex.Cochain (freeComplex R f V) K i) :
    homSectionsEquiv R f V K j (CochainComplex.HomComplex.δ i j α) =
      (sectionsComplex R f V K).d i j (homSectionsEquiv R f V K i α) := by
  obtain ⟨a, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective
    α i (zero_add i)
  rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk a (zero_add i) j j (zero_add j)]
  change ULift.up
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv R _ _
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add j))
          (CochainComplex.HomComplex.Cochain.fromSingleMk (a ≫ K.d i j) (zero_add j)))) =
    ULift.up ((K.d i j).hom.app _
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv R _ _
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add i))
          (CochainComplex.HomComplex.Cochain.fromSingleMk a (zero_add i)))))
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  exact congrArg ULift.up
    (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv_postcomp R _ _ a)

/-- An isomorphism of the actual Hom complex from the canonical degree-zero
free sheaf to the actual section complex (with carriers raised). Both maps
are supplied by additive equivalences, without an `IsIso` assumption. -/
def homSectionsIso (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ) :
    CochainComplex.HomComplex (freeComplex R f V) K ≅ sectionsComplex R f V K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (homSectionsEquiv R f V K n).toAddCommGrpIso)
    (by
      intro i j hij
      apply AddCommGrpCat.hom_ext
      ext α : 1
      exact (homSectionsEquiv_d R f V K i j α).symm)

@[simp] theorem homSectionsIso_hom_apply (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) (α : CochainComplex.HomComplex.Cochain (freeComplex R f V) K n) :
    (homSectionsIso R f V K).hom.f n α = homSectionsEquiv R f V K n α := rfl

@[simp] theorem homSectionsIso_inv_apply (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) (s : (sectionsComplex R f V K).X n) :
    (homSectionsIso R f V K).inv.f n s = (homSectionsEquiv R f V K n).symm s := rfl

/-- Explicit inverse law on Hom cochains. -/
theorem homSections_left_inv (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) (α : CochainComplex.HomComplex.Cochain (freeComplex R f V) K n) :
    (homSectionsIso R f V K).inv.f n ((homSectionsIso R f V K).hom.f n α) = α :=
  (homSectionsEquiv R f V K n).symm_apply_apply α

/-- Explicit inverse law on actual sections. -/
theorem homSections_right_inv (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) (s : (sectionsComplex R f V K).X n) :
    (homSectionsIso R f V K).hom.f n ((homSectionsIso R f V K).inv.f n s) = s :=
  (homSectionsEquiv R f V K n).apply_symm_apply s

/-- Naturality for every morphism of coefficient complexes, in the actual
Hom cochains and actual section maps. -/
theorem homSectionsEquiv_postcomp (V : Y.Etaleᵒᵖ)
    {K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    (a : K ⟶ L) (n : ℤ)
    (α : CochainComplex.HomComplex.Cochain (freeComplex R f V) K n) :
    homSectionsEquiv R f V L n
        (α.comp (CochainComplex.HomComplex.Cochain.ofHom a) (add_zero n)) =
      (((sectionsFunctor R f V).mapHomologicalComplex (up ℤ)).map a).f n
        (homSectionsEquiv R f V K n α) := by
  obtain ⟨b, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective
    α n (zero_add n)
  rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_postcomp b (zero_add n) a]
  change ULift.up
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv R _ _
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n))
          (CochainComplex.HomComplex.Cochain.fromSingleMk (b ≫ a.f n) (zero_add n)))) =
    ULift.up ((a.f n).hom.app _
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv R _ _
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n))
          (CochainComplex.HomComplex.Cochain.fromSingleMk b (zero_add n)))))
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  exact congrArg ULift.up
    (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv_postcomp R _ _ b)

/-- The representing map reverses a map of opposite étale objects. -/
def freeComplexMap {V W : Y.Etaleᵒᵖ} (a : V ⟶ W) :
    freeComplex R f W ⟶ freeComplex R f V :=
  (CochainComplex.singleFunctor _ 0).map
    ((CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheaf R).map
      (((smallEtalePullback f).op.map a).unop))

/-- Naturality in `V` is precomposition by the canonical free-sheaf map,
compared with restriction of sections along the actual pullback map. -/
theorem homSectionsEquiv_naturality {V W : Y.Etaleᵒᵖ} (a : V ⟶ W)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) (α : CochainComplex.HomComplex.Cochain (freeComplex R f V) K n) :
    homSectionsEquiv R f W K n
        ((CochainComplex.HomComplex.Cochain.ofHom (freeComplexMap R f a)).comp α
          (zero_add n)) =
      ULift.up ((K.X n).obj.map ((smallEtalePullback f).op.map a)
        (homSectionsEquiv R f V K n α).down) := by
  obtain ⟨b, rfl⟩ := CochainComplex.HomComplex.Cochain.fromSingleMk_surjective
    α n (zero_add n)
  dsimp only [freeComplexMap]
  rw [← CochainComplex.HomComplex.Cochain.fromSingleMk_precomp _ b (zero_add n)]
  change ULift.up
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv R _ _
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n))
          (CochainComplex.HomComplex.Cochain.fromSingleMk (_ ≫ b) (zero_add n)))) =
    ULift.up ((K.X n).obj.map _
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv R _ _
        ((CochainComplex.HomComplex.Cochain.fromSingleEquiv (zero_add n))
          (CochainComplex.HomComplex.Cochain.fromSingleMk b (zero_add n)))))
  simp only [CochainComplex.HomComplex.Cochain.fromSingleEquiv_fromSingleMk]
  exact congrArg ULift.up
    (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv_naturality R
      (((smallEtalePullback f).op.map a).unop) (K.X n) b)

/-- The explicit inverse also commutes with coefficient-complex maps. -/
theorem homSectionsEquiv_symm_postcomp (V : Y.Etaleᵒᵖ)
    {K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    (a : K ⟶ L) (n : ℤ) (s : (sectionsComplex R f V K).X n) :
    (homSectionsEquiv R f V L n).symm
        ((((sectionsFunctor R f V).mapHomologicalComplex (up ℤ)).map a).f n s) =
      ((homSectionsEquiv R f V K n).symm s).comp
        (CochainComplex.HomComplex.Cochain.ofHom a) (add_zero n) := by
  apply (homSectionsEquiv R f V L n).injective
  rw [AddEquiv.apply_symm_apply, homSectionsEquiv_postcomp, AddEquiv.apply_symm_apply]

/-- The explicit inverse commutes with restriction in the étale object. -/
theorem homSectionsEquiv_symm_naturality {V W : Y.Etaleᵒᵖ} (a : V ⟶ W)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    (n : ℤ) (s : (sectionsComplex R f V K).X n) :
    (homSectionsEquiv R f W K n).symm
        (ULift.up ((K.X n).obj.map ((smallEtalePullback f).op.map a) s.down)) =
      (CochainComplex.HomComplex.Cochain.ofHom (freeComplexMap R f a)).comp
        ((homSectionsEquiv R f V K n).symm s) (zero_add n) := by
  apply (homSectionsEquiv R f W K n).injective
  rw [AddEquiv.apply_symm_apply, homSectionsEquiv_naturality, AddEquiv.apply_symm_apply]

/-- The degree-zero free object is zero in every other degree. -/
theorem freeComplex_isZero_X (V : Y.Etaleᵒᵖ) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((freeComplex R f V).X n) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hn

/-- Its degree-zero fibre is the specified free sheaf, not an arbitrary representative. -/
def freeComplex_X_zero (V : Y.Etaleᵒᵖ) :
    (freeComplex R f V).X 0 ≅ freeSheaf R f V :=
  HomologicalComplex.singleObjXSelf _ _ _

@[simp] theorem freeComplex_d (V : Y.Etaleᵒᵖ) (i j : ℤ) :
    (freeComplex R f V).d i j = 0 := rfl

section DerivedHom

set_option synthInstance.maxHeartbeats 200000

variable [HasDerivedCategory
  (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R))]

/-- The localization map into a K-injective target, as an additive equivalence.
The bijectivity is mathlib's proved K-injective localization theorem. -/
def homotopyDerivedHom (A K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ) [K.IsKInjective] :
    ((HomotopyCategory.quotient _ (up ℤ)).obj A ⟶
      (HomotopyCategory.quotient _ (up ℤ)).obj K) ≃+
      (DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj K) :=
  (AddEquiv.ofBijective DerivedCategory.Qh.mapAddHom
    (CochainComplex.IsKInjective.Qh_map_bijective _ K)).trans
    (Iso.homCongrAddEquiv
      ((DerivedCategory.quotientCompQhIso _).app A)
      ((DerivedCategory.quotientCompQhIso _).app K))

/-- The forward localization equivalence is the specified localization map,
transported by the canonical quotient comparison. -/
theorem homotopyDerivedHom_apply (A K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ) [K.IsKInjective]
    (g : (HomotopyCategory.quotient _ (up ℤ)).obj A ⟶
      (HomotopyCategory.quotient _ (up ℤ)).obj K) :
    homotopyDerivedHom R (X := X) A K g =
      (DerivedCategory.quotientCompQhIso _).inv.app A ≫ DerivedCategory.Qh.map g ≫
        (DerivedCategory.quotientCompQhIso _).hom.app K := by
  change ((DerivedCategory.quotientCompQhIso _).inv.app A ≫ DerivedCategory.Qh.map g) ≫
    (DerivedCategory.quotientCompQhIso _).hom.app K = _
  exact Category.assoc _ _ _

/-- The additive localization equivalence commutes with actual precomposition. -/
theorem homotopyDerivedHom_precomp
    {A B K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    [K.IsKInjective] (b : B ⟶ A)
    (g : (HomotopyCategory.quotient _ (up ℤ)).obj A ⟶
      (HomotopyCategory.quotient _ (up ℤ)).obj K) :
    homotopyDerivedHom R (X := X) B K
        ((HomotopyCategory.quotient _ (up ℤ)).map b ≫ g) =
      DerivedCategory.Q.map b ≫ homotopyDerivedHom R (X := X) A K g := by
  rw [homotopyDerivedHom_apply, homotopyDerivedHom_apply, Functor.map_comp]
  simpa only [Category.assoc] using
    congrArg (fun t ↦ t ≫ DerivedCategory.Qh.map g ≫
      (DerivedCategory.quotientCompQhIso _).hom.app K)
      (DerivedCategory.quotientCompQhIso_inv_naturality b).symm

/-- Actual degree-zero Hom-complex cohomology computes derived Hom into a
K-injective complex. The zero shift is removed by the canonical shift isomorphism. -/
def homComplexH0Hom (A K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ) [K.IsKInjective] :
    (CochainComplex.HomComplex A K).homology 0 ≃+
      (DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj K) :=
  (CochainComplex.HomComplex.homologyAddEquiv A K 0).trans
    ((CochainComplex.HomComplex.CohomologyClass.homAddEquiv).trans
      ((Iso.homCongrAddEquiv (Iso.refl _)
        ((HomotopyCategory.quotient _ (up ℤ)).mapIso
          ((shiftFunctorZero _ ℤ).app K))).trans (homotopyDerivedHom R (X := X) A K)))

/-- H⁰ of the actual lifted sections complex, identified additively with
morphisms from the canonical local free object in the derived category. -/
def H0Hom (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    [K.IsKInjective] :
    (sectionsComplex R f V K).homology 0 ≃+
      ((DerivedCategory.Q (C := Sheaf X.smallEtaleTopology
        (ModuleCat.{max u r} R))).obj (freeComplex R f V) ⟶ DerivedCategory.Q.obj K) :=
  let e : CochainComplex.HomComplex (freeComplex R f V) K ≅ sectionsComplex R f V K :=
    homSectionsIso R f V K
  ((HomologicalComplex.homologyMapIso e.symm 0).addCommGroupIsoToAddEquiv).trans
    (homComplexH0Hom R (X := X) (freeComplex R f V) K)

open CochainComplex.HomComplex

theorem homology_precomp
    {A B K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    (b : B ⟶ A) (φ : CochainComplex.HomComplex A K ⟶ CochainComplex.HomComplex B K)
    (hφ : ∀ z : Cocycle A K 0, φ.f 0 z.val = (z.precomp b).val)
    (x : (CochainComplex.HomComplex A K).homology 0) :
    CohomologyClass.homAddEquiv (homologyAddEquiv B K 0
        (HomologicalComplex.homologyMap φ 0 x)) =
      (HomotopyCategory.quotient _ (up ℤ)).map b ≫
        CohomologyClass.homAddEquiv (homologyAddEquiv A K 0 x) := by
  let q := HomotopyCategory.quotient
    (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) (up ℤ)
  let t : CohomologyClass A K 0 →+ CohomologyClass B K 0 :=
    { toFun := fun z ↦ CohomologyClass.homAddEquiv.symm
        (q.map b ≫ CohomologyClass.homAddEquiv z)
      map_zero' := by simp
      map_add' := by simp [Preadditive.comp_add] }
  let k : AddCommGrpCat.of (Cocycle A K 0) ⟶ AddCommGrpCat.of (Cocycle B K 0) :=
    AddCommGrpCat.ofHom
      { toFun := fun z ↦ z.precomp b
        map_zero' := by ext; simp [Cocycle.precomp]
        map_add' := by intros; ext; simp [Cocycle.precomp, Cochain.comp_add] }
  let h₁ := leftHomologyData A K 0
  let h₂ := leftHomologyData B K 0
  let ψ := (HomologicalComplex.shortComplexFunctor _ (up ℤ) 0).map φ
  have hi : k ≫ h₂.i = h₁.i ≫ ψ.τ₂ := by
    apply AddCommGrpCat.hom_ext
    ext z : 1
    exact (hφ z).symm
  let γ : ShortComplex.LeftHomologyMapData ψ h₁ h₂ :=
    { φK := k
      φH := AddCommGrpCat.ofHom t
      commi := hi
      commf' := by
        rw [← cancel_mono h₂.i, Category.assoc, Category.assoc, hi,
          ShortComplex.LeftHomologyData.f'_i_assoc,
          ShortComplex.LeftHomologyData.f'_i, ψ.comm₁₂]
      commπ := by
        apply AddCommGrpCat.hom_ext
        ext z : 1
        apply CohomologyClass.homAddEquiv.injective
        change CohomologyClass.homAddEquiv
            (CohomologyClass.homAddEquiv.symm
              (q.map b ≫ CohomologyClass.homAddEquiv (CohomologyClass.mk z))) =
          CohomologyClass.homAddEquiv (CohomologyClass.mk (z.precomp b))
        rw [AddEquiv.apply_symm_apply]
        change q.map b ≫ CohomologyClass.toHom (CohomologyClass.mk z) =
          CohomologyClass.toHom (CohomologyClass.mk (z.precomp b))
        simp only [CohomologyClass.toHom_mk, Cocycle.equivHomShift_symm_precomp,
          Functor.map_comp]
        rfl }
  have h := ConcreteCategory.congr_hom γ.homologyMap_comm x
  change homologyAddEquiv B K 0 (HomologicalComplex.homologyMap φ 0 x) =
    t (homologyAddEquiv A K 0 x) at h
  rw [h]
  exact CohomologyClass.homAddEquiv.apply_symm_apply _

/-- Restriction of actual sections, including the lifted additive carrier. -/
def sectionsMap {V W : Y.Etaleᵒᵖ} (a : V ⟶ W)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ) :
    sectionsComplex R f V K ⟶ sectionsComplex R f W K where
  f n := AddCommGrpCat.ofHom
    { toFun := fun s ↦ ULift.up ((K.X n).obj.map ((smallEtalePullback f).op.map a) s.down)
      map_zero' := by
        apply ULift.ext
        exact map_zero ((K.X n).obj.map ((smallEtalePullback f).op.map a)).hom
      map_add' := by
        intro s t
        apply ULift.ext
        exact map_add ((K.X n).obj.map ((smallEtalePullback f).op.map a)).hom s.down t.down }
  comm' i j _ := by
    apply AddCommGrpCat.hom_ext
    ext s : 1
    exact congrArg ULift.up (ConcreteCategory.congr_hom
      ((K.d i j).hom.naturality ((smallEtalePullback f).op.map a)) s.down)

theorem homComplexH0Hom_precomp
    {A B K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    [K.IsKInjective] (b : B ⟶ A)
    (φ : CochainComplex.HomComplex A K ⟶ CochainComplex.HomComplex B K)
    (hφ : ∀ z : Cocycle A K 0, φ.f 0 z.val = (z.precomp b).val)
    (x : (CochainComplex.HomComplex A K).homology 0) :
    homComplexH0Hom R (X := X) B K (HomologicalComplex.homologyMap φ 0 x) =
      DerivedCategory.Q.map b ≫ homComplexH0Hom R (X := X) A K x := by
  have h := homology_precomp R (X := X) b φ hφ x
  dsimp only [homComplexH0Hom, AddEquiv.trans_apply]
  rw [h]
  simp only [Iso.homCongrAddEquiv_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [Category.assoc]
  exact homotopyDerivedHom_precomp R (X := X) b _

theorem H0Hom_naturality {V W : Y.Etaleᵒᵖ} (a : V ⟶ W)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ)
    [K.IsKInjective] (x : (sectionsComplex R f V K).homology 0) :
    H0Hom R f W K (HomologicalComplex.homologyMap (sectionsMap R f a K) 0 x) =
      DerivedCategory.Q.map (freeComplexMap R f a) ≫ H0Hom R f V K x := by
  let φ := (homSectionsIso R f V K).hom ≫ sectionsMap R f a K ≫
    (homSectionsIso R f W K).inv
  have hφ : ∀ z : Cocycle (freeComplex R f V) K 0,
      φ.f 0 z.val = (z.precomp (freeComplexMap R f a)).val := by
    intro z
    change (homSectionsEquiv R f W K 0).symm
      (ULift.up ((K.X 0).obj.map ((smallEtalePullback f).op.map a)
        (homSectionsEquiv R f V K 0 z.val).down)) = _
    rw [homSectionsEquiv_symm_naturality, AddEquiv.symm_apply_apply]
    rfl
  have h := homComplexH0Hom_precomp R (freeComplexMap R f a) φ hφ
    (HomologicalComplex.homologyMap (homSectionsIso R f V K).inv 0 x)
  dsimp only [H0Hom, AddEquiv.trans_apply]
  change homComplexH0Hom R (X := X) _ K
      (HomologicalComplex.homologyMap (homSectionsIso R f W K).inv 0
        (HomologicalComplex.homologyMap (sectionsMap R f a K) 0 x)) =
    DerivedCategory.Q.map (freeComplexMap R f a) ≫
      homComplexH0Hom R (X := X) (freeComplex R f V) K
        (HomologicalComplex.homologyMap (homSectionsIso R f V K).inv 0 x)
  rw [← h]
  congr 1
  have e : (homSectionsIso R f V K).inv ≫ φ =
      sectionsMap R f a K ≫ (homSectionsIso R f W K).inv := by
    simp [φ, ← Category.assoc]
  simpa only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom
      (congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ 0) e.symm) x

end DerivedHom

end LocalFreeSections

namespace ModulusRestriction

variable (Λ : Type u) [Ring Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology
  (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]

/-- Native modulus-coefficient instance of the canonical local free object. -/
abbrev localFreeSheaf (V : Y.Etaleᵒᵖ) :=
  LocalFreeSections.freeSheaf (ZMod (etaleCoefficientModulus Λ)) f V

/-- Native modulus-coefficient Hom/sections comparison. The ring stays in `Type`. -/
abbrev localHomSectionsIso (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ) :=
  LocalFreeSections.homSectionsIso (ZMod (etaleCoefficientModulus Λ)) f V K

variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory
  (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]
variable [X.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]

/-- The fixed source model: the source construction's functorial replacement. -/
abbrev sourceModel (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :=
  (CochainComplex.KInjectiveResolution.Construction.replacement.{u}
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).obj K

/-- The intermediate complex is the actual restriction of the source model. -/
abbrev targetInput (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :=
  ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj (sourceModel Λ K)

/-- The target construction's replacement of the actual intermediate complex. -/
abbrev targetModel (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :=
  (CochainComplex.KInjectiveResolution.Construction.replacement.{u}
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))).obj
      (targetInput Λ K)

/-- Source H⁰/derived Hom, using only K-injectivity of the fixed source model. -/
def source_H0Hom (V : Y.Etaleᵒᵖ) (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    (LocalFreeSections.sectionsComplex Λ f V (sourceModel Λ K)).homology 0 ≃+
      (DerivedCategory.Q.obj (LocalFreeSections.freeComplex Λ f V) ⟶
        DerivedCategory.Q.obj (sourceModel Λ K)) := by
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) K
  exact LocalFreeSections.H0Hom Λ f V (sourceModel Λ K)

/-- Target H⁰/derived Hom. Only the target replacement is K-injective;
no K-injectivity assertion for `targetInput` is used. -/
def target_H0Hom (V : Y.Etaleᵒᵖ) (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    (LocalFreeSections.sectionsComplex (ZMod (etaleCoefficientModulus Λ)) f V
      (targetModel Λ K)).homology 0 ≃+
      (DerivedCategory.Q.obj
          (LocalFreeSections.freeComplex (ZMod (etaleCoefficientModulus Λ)) (X := X) (Y := Y) f V) ⟶
        DerivedCategory.Q.obj (targetModel Λ K)) := by
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))
    (targetInput Λ K)
  exact LocalFreeSections.H0Hom (ZMod (etaleCoefficientModulus Λ)) f V (targetModel Λ K)

omit [HasSheafify X.smallEtaleTopology
    (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
    [HasDerivedCategory
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]
    [X.smallEtaleTopology.HasSheafCompose
      (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))] in
theorem source_H0Hom_naturality {V W : Y.Etaleᵒᵖ} (a : V ⟶ W)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (x : (LocalFreeSections.sectionsComplex Λ f V (sourceModel Λ K)).homology 0) :
    source_H0Hom Λ f W K (HomologicalComplex.homologyMap
      (LocalFreeSections.sectionsMap Λ f a (sourceModel Λ K)) 0 x) =
      DerivedCategory.Q.map (LocalFreeSections.freeComplexMap Λ f a) ≫
        source_H0Hom Λ f V K x := by
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) K
  exact LocalFreeSections.H0Hom_naturality Λ f a (sourceModel Λ K) x

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))] in
theorem target_H0Hom_naturality {V W : Y.Etaleᵒᵖ} (a : V ⟶ W)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (x : (LocalFreeSections.sectionsComplex (ZMod (etaleCoefficientModulus Λ)) f V
      (targetModel Λ K)).homology 0) :
    target_H0Hom Λ f W K (HomologicalComplex.homologyMap
      (LocalFreeSections.sectionsMap (ZMod (etaleCoefficientModulus Λ)) f a
        (targetModel Λ K)) 0 x) =
      DerivedCategory.Q.map
        (LocalFreeSections.freeComplexMap (ZMod (etaleCoefficientModulus Λ)) f a) ≫
        target_H0Hom Λ f V K x := by
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))
    (targetInput Λ K)
  exact LocalFreeSections.H0Hom_naturality (ZMod (etaleCoefficientModulus Λ)) f a
    (targetModel Λ K) x

end ModulusRestriction


end AlgebraicGeometry.Scheme.Etale

end

/-! The specified augmentation on local H⁰ and derived Hom. -/

@[expose] public section

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.Etale.LocalFreeSections

open CochainComplex.HomComplex

universe u r v₁ v₂ c₁ c₂

/-- The class of a cocycle is respected by a complex map with the stated
value on that cocycle, including when the two Hom complexes have different
coefficient categories. -/
theorem homologyMap_class
    {C : Type c₁} [Category.{v₁} C] [Preadditive C]
    {D : Type c₂} [Category.{v₁} D] [Preadditive D]
    {A K : CochainComplex C ℤ} {B L : CochainComplex D ℤ}
    (φ : CochainComplex.HomComplex A K ⟶ CochainComplex.HomComplex B L)
    (z : Cocycle A K 0) (w : Cocycle B L 0) (h : φ.f 0 z.val = w.val) :
    HomologicalComplex.homologyMap φ 0 ((homologyAddEquiv A K 0).symm
      (CohomologyClass.mk z)) =
        (homologyAddEquiv B L 0).symm (CohomologyClass.mk w) := by
  let h₁ := leftHomologyData A K 0
  let h₂ := leftHomologyData B L 0
  let ψ := (HomologicalComplex.shortComplexFunctor _ (up ℤ) 0).map φ
  have hz : ShortComplex.cyclesMap' ψ h₁ h₂ z = w := by
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (ShortComplex.cyclesMap'_i ψ h₁ h₂) z).trans h
  have e : h₁.π ≫ h₁.homologyIso.inv ≫ ShortComplex.homologyMap ψ =
      ShortComplex.cyclesMap' ψ h₁ h₂ ≫ h₂.π ≫ h₂.homologyIso.inv := by
    rw [ShortComplex.LeftHomologyData.leftHomologyIso_inv_naturality,
      ← Category.assoc, ShortComplex.leftHomologyπ_naturality', Category.assoc]
  have he := ConcreteCategory.congr_hom e z
  simp only [ConcreteCategory.comp_apply, hz] at he
  change HomologicalComplex.homologyMap φ 0
    ((homologyAddEquiv A K 0).symm (CohomologyClass.mk z)) =
      (homologyAddEquiv B L 0).symm (CohomologyClass.mk w) at he
  exact he

variable (R : Type r) [Ring R] {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{max u r} R)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R))]

/-- The actual section class represented by a map from the canonical free complex. -/
def sectionClass (V : Y.Etaleᵒᵖ)
    {K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    (g : freeComplex R f V ⟶ K) : (sectionsComplex R f V K).homology 0 :=
  HomologicalComplex.homologyMap (homSectionsIso R f V K).hom 0
    ((homologyAddEquiv (freeComplex R f V) K 0).symm
      (CohomologyClass.mk (Cocycle.ofHom g)))

theorem homotopyDerivedHom_quotient_map
    {A K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    [K.IsKInjective] (g : A ⟶ K) :
    homotopyDerivedHom R (X := X) A K
      ((HomotopyCategory.quotient _ (up ℤ)).map g) = DerivedCategory.Q.map g := by
  rw [homotopyDerivedHom_apply]
  rw [DerivedCategory.quotientCompQhIso_hom_naturality]
  simp

theorem homComplexH0Hom_class
    {A K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    [K.IsKInjective] (g : A ⟶ K) :
    homComplexH0Hom R (X := X) A K
      ((homologyAddEquiv A K 0).symm (CohomologyClass.mk (Cocycle.ofHom g))) =
        DerivedCategory.Q.map g := by
  have hzero : Cocycle.equivHomShift.symm (Cocycle.ofHom g) ≫
      (shiftFunctorZero (CochainComplex _ ℤ) ℤ).hom.app K = g := by
    ext n
    simp [Cocycle.equivHomShift_symm_apply, Cocycle.homOf_f,
      Cocycle.rightShift_coe, Cochain.rightShift_v,
      CochainComplex.shiftFunctorZero_hom_app_f]
  dsimp only [homComplexH0Hom, AddEquiv.trans_apply]
  rw [AddEquiv.apply_symm_apply]
  simp only [Iso.homCongrAddEquiv_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, CohomologyClass.homAddEquiv_apply, CohomologyClass.toHom_mk]
  change homotopyDerivedHom R (X := X) A K
    ((HomotopyCategory.quotient _ (up ℤ)).map
        (Cocycle.equivHomShift.symm (Cocycle.ofHom g)) ≫
      (HomotopyCategory.quotient _ (up ℤ)).map
        ((shiftFunctorZero (CochainComplex _ ℤ) ℤ).hom.app K)) = _
  rw [← Functor.map_comp, hzero, homotopyDerivedHom_quotient_map]

theorem H0Hom_sectionClass (V : Y.Etaleᵒᵖ)
    {K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ}
    [K.IsKInjective] (g : freeComplex R f V ⟶ K) :
    H0Hom R f V K (sectionClass R f V g) = DerivedCategory.Q.map g := by
  dsimp only [H0Hom, sectionClass, AddEquiv.trans_apply]
  change homComplexH0Hom R (X := X) _ K
    (HomologicalComplex.homologyMap (homSectionsIso R f V K).inv 0
      (HomologicalComplex.homologyMap (homSectionsIso R f V K).hom 0 _)) = _
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    Iso.hom_inv_id, HomologicalComplex.homologyMap_id, ConcreteCategory.id_apply]
  exact homComplexH0Hom_class R g

omit [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R))] in
theorem sectionClass_surjective (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{max u r} R)) ℤ) :
    Function.Surjective (sectionClass R f V (K := K)) := by
  intro x
  let y := HomologicalComplex.homologyMap (homSectionsIso R f V K).inv 0 x
  obtain ⟨z, hz⟩ := CohomologyClass.mk_surjective (homologyAddEquiv _ _ 0 y)
  refine ⟨Cocycle.homOf z, ?_⟩
  dsimp only [sectionClass]
  rw [Cocycle.ofHom_homOf_eq_self, hz, AddEquiv.symm_apply_apply]
  change HomologicalComplex.homologyMap (homSectionsIso R f V K).hom 0
    (HomologicalComplex.homologyMap (homSectionsIso R f V K).inv 0 x) = x
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp,
    Iso.inv_hom_id, HomologicalComplex.homologyMap_id, ConcreteCategory.id_apply]

end AlgebraicGeometry.Scheme.Etale.LocalFreeSections

namespace AlgebraicGeometry.Scheme.Etale.ModulusRestriction

open LocalFreeSections CochainComplex.HomComplex

universe u
variable (Λ : Type u) [Ring Λ] {X Y : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ Y)
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify X.smallEtaleTopology
  (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
variable [X.smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars.{u} (etaleCoefficientModulusMap Λ))]

/-- The coefficient map on local free sheaves sends the identity generator
to the identity generator, with scalars restricted along the modulus map. -/
def localFreeSheafCoefficientMap (V : Y.Etaleᵒᵖ) :
    freeSheaf (ZMod (etaleCoefficientModulus Λ)) f V ⟶
      (sheafFunctor Λ X).obj (freeSheaf Λ f V) :=
  (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomAddEquiv
    (ZMod (etaleCoefficientModulus Λ))
    (((AlgebraicGeometry.Scheme.smallEtalePullback f).op.obj V).unop) _).symm
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv Λ
        (((AlgebraicGeometry.Scheme.smallEtalePullback f).op.obj V).unop) _ (𝟙 _))

theorem localFreeSheafCoefficientMap_postcomp (V : Y.Etaleᵒᵖ)
    {M : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)}
    (g : freeSheaf Λ f V ⟶ M) :
    CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv
      (ZMod (etaleCoefficientModulus Λ))
      (((AlgebraicGeometry.Scheme.smallEtalePullback f).op.obj V).unop) _
      (localFreeSheafCoefficientMap Λ f V ≫ (sheafFunctor Λ X).map g) =
    CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv Λ
      (((AlgebraicGeometry.Scheme.smallEtalePullback f).op.obj V).unop) _ g := by
  rw [CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv_postcomp]
  dsimp only [localFreeSheafCoefficientMap]
  rw [CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv_symm_apply]
  change (g.hom.app _)
    (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv Λ _ _ (𝟙 _)) = _
  simpa only [Category.id_comp] using
    (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv_postcomp Λ
      (((AlgebraicGeometry.Scheme.smallEtalePullback f).op.obj V).unop) g (𝟙 _)).symm

/-- The canonical coefficient map on the degree-zero local free complexes.
The target differential is zero because it is the restriction of a single complex. -/
def localFreeComplexCoefficientMap (V : Y.Etaleᵒᵖ) :
    freeComplex (ZMod (etaleCoefficientModulus Λ)) f V ⟶
      ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj (freeComplex Λ f V) :=
  HomologicalComplex.mkHomFromSingle
    (localFreeSheafCoefficientMap Λ f V ≫
      (sheafFunctor Λ X).map (freeComplex_X_zero Λ f V).inv)
    (by intro n hn; simp)

/-- Restriction changes only the scalar action, so the actual lifted additive
section complexes are identified by the identity maps. -/
def sectionsCoefficientIso (V : Y.Etaleᵒᵖ)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    sectionsComplex Λ f V K ≅
      sectionsComplex (ZMod (etaleCoefficientModulus Λ)) f V
        (((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj K) :=
  Iso.refl _

/-- The actual section map of a morphism after coefficient restriction. -/
def sectionsCoefficientMap (V : Y.Etaleᵒᵖ)
    {K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    {L : CochainComplex (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ}
    (a : ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj K ⟶ L) :
    sectionsComplex Λ f V K ⟶
      sectionsComplex (ZMod (etaleCoefficientModulus Λ)) f V L :=
  (sectionsCoefficientIso Λ f V K).hom ≫
    (((sectionsFunctor (ZMod (etaleCoefficientModulus Λ)) f V).mapHomologicalComplex
      (up ℤ)).map a)

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))] in
@[simp] theorem sectionsCoefficientMap_apply (V : Y.Etaleᵒᵖ)
    {K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    {L : CochainComplex (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ}
    (a : ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj K ⟶ L)
    (n : ℤ) (s : (sectionsComplex Λ f V K).X n) :
    (sectionsCoefficientMap Λ f V a).f n s =
      ULift.up ((a.f n).hom.app
        ((AlgebraicGeometry.Scheme.smallEtalePullback f).op.obj V) s.down) := rfl

/-- The identity-generator formula commutes with the coefficient map and
postcomposition, already on degree-zero Hom cochains. -/
theorem homSectionsEquiv_coefficients (V : Y.Etaleᵒᵖ)
    {K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    {L : CochainComplex (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ}
    (a : ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj K ⟶ L)
    (g : freeComplex Λ f V ⟶ K) :
    homSectionsEquiv (ZMod (etaleCoefficientModulus Λ)) f V L 0
      (Cochain.ofHom (localFreeComplexCoefficientMap Λ f V ≫
        ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).map g ≫ a)) =
    (sectionsCoefficientMap Λ f V a).f 0
      (homSectionsEquiv Λ f V K 0 (Cochain.ofHom g)) := by
  change ULift.up
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv
        (ZMod (etaleCoefficientModulus Λ)) _ _
        ((freeComplex_X_zero (ZMod (etaleCoefficientModulus Λ)) f V).inv ≫
          (localFreeComplexCoefficientMap Λ f V).f 0 ≫
          (sheafFunctor Λ X).map (g.f 0) ≫ a.f 0)) =
    ULift.up ((a.f 0).hom.app _
      (CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv Λ _ _
        ((freeComplex_X_zero Λ f V).inv ≫ g.f 0)))
  apply congrArg ULift.up
  simp only [localFreeComplexCoefficientMap, freeComplex_X_zero,
    HomologicalComplex.mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, ← Category.assoc,
    CategoryTheory.Cech.ModuleCoefficients.Carrier.freeSheafHomEquiv_postcomp,
    localFreeSheafCoefficientMap_postcomp]
  rfl

variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory
  (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))]

/-- Restrict a derived morphism, transported by the canonical localization
comparison to the actual restricted complexes. -/
def restrictDerivedHom
    {A K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    (g : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj K) :
    DerivedCategory.Q.obj (((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj A) ⟶
      DerivedCategory.Q.obj (((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj K) :=
  (sheafFunctor Λ X).mapDerivedCategoryFactors.inv.app A ≫
    (derived Λ X).map g ≫ (sheafFunctor Λ X).mapDerivedCategoryFactors.hom.app K

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)] in
@[simp] theorem restrictDerivedHom_Q_map
    {A K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    (g : A ⟶ K) :
    restrictDerivedHom Λ (DerivedCategory.Q.map g) =
      DerivedCategory.Q.map (((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).map g) := by
  dsimp only [restrictDerivedHom, derived]
  rw [Functor.mapDerivedCategoryFactors_hom_naturality]
  simp

omit [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))] in
theorem sectionClass_coefficients (V : Y.Etaleᵒᵖ)
    {K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    {L : CochainComplex (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ}
    (a : ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj K ⟶ L)
    (g : freeComplex Λ f V ⟶ K) :
    HomologicalComplex.homologyMap (sectionsCoefficientMap Λ f V a) 0
        (sectionClass Λ f V g) =
      sectionClass (ZMod (etaleCoefficientModulus Λ)) f V
        (localFreeComplexCoefficientMap Λ f V ≫
          ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).map g ≫ a) := by
  let φ := (homSectionsIso Λ f V K).hom ≫ sectionsCoefficientMap Λ f V a ≫
    (homSectionsIso (ZMod (etaleCoefficientModulus Λ)) f V L).inv
  have hφ : φ.f 0 (Cocycle.ofHom g).val =
      (Cocycle.ofHom (localFreeComplexCoefficientMap Λ f V ≫
        ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).map g ≫ a)).val := by
    change (homSectionsEquiv (ZMod (etaleCoefficientModulus Λ)) f V L 0).symm
      ((sectionsCoefficientMap Λ f V a).f 0
        (homSectionsEquiv Λ f V K 0 (Cochain.ofHom g))) = _
    rw [← homSectionsEquiv_coefficients, AddEquiv.symm_apply_apply]
    rfl
  have h := homologyMap_class φ (Cocycle.ofHom g) _ hφ
  have e : (homSectionsIso Λ f V K).hom ≫ sectionsCoefficientMap Λ f V a =
      φ ≫ (homSectionsIso (ZMod (etaleCoefficientModulus Λ)) f V L).hom := by
    simp [φ, Category.assoc]
  dsimp only [sectionClass]
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyMap_comp, e,
    HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply, h]

/-- The coefficient square on actual H⁰ and derived Hom. No K-injectivity
of the restricted intermediate complex or invertibility of the comparison is used. -/
theorem H0Hom_coefficients (V : Y.Etaleᵒᵖ)
    {K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    {L : CochainComplex (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ}
    [K.IsKInjective] [L.IsKInjective]
    (a : ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj K ⟶ L)
    (x : (sectionsComplex Λ f V K).homology 0) :
    H0Hom (ZMod (etaleCoefficientModulus Λ)) f V L
        (HomologicalComplex.homologyMap (sectionsCoefficientMap Λ f V a) 0 x) =
      DerivedCategory.Q.map (localFreeComplexCoefficientMap Λ f V) ≫
        restrictDerivedHom Λ (H0Hom Λ f V K x) ≫ DerivedCategory.Q.map a := by
  obtain ⟨g, rfl⟩ := sectionClass_surjective Λ f V K x
  rw [sectionClass_coefficients, H0Hom_sectionClass, H0Hom_sectionClass,
    restrictDerivedHom_Q_map, Functor.map_comp, Functor.map_comp]

/-- The specified target augmentation, at precisely the restriction of the
actual source replacement. -/
abbrev modelAugmentation (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    targetInput Λ K ⟶ targetModel Λ K :=
  (CochainComplex.KInjectiveResolution.Construction.augmentation.{u}
    (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))).app (targetInput Λ K)

/-- Actual local sections of the specified augmentation, after the identity
identification of underlying additive source sections. -/
abbrev modelAugmentationSections (V : Y.Etaleᵒᵖ) (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :=
  sectionsCoefficientMap Λ f V (modelAugmentation Λ K)

/-- Restrict a source derived morphism, precompose by the coefficient-induced
free-object map, and postcompose by the specified augmentation in the derived category. -/
def modelAugmentationDerivedHom (V : Y.Etaleᵒᵖ) (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (g : DerivedCategory.Q.obj (freeComplex Λ f V) ⟶
      DerivedCategory.Q.obj (sourceModel Λ K)) :
    DerivedCategory.Q.obj (freeComplex (ZMod (etaleCoefficientModulus Λ))
      (X := X) (Y := Y) f V) ⟶
      DerivedCategory.Q.obj (targetModel Λ K) :=
  DerivedCategory.Q.map (localFreeComplexCoefficientMap Λ f V) ≫
    restrictDerivedHom Λ g ≫ DerivedCategory.Q.map (modelAugmentation Λ K)

/-- The required H⁰/derived-Hom square for the specified augmentation `a`.
The right side uses restriction of coefficients, the canonical local free
coefficient map, and `Q(a)` in that order. -/
theorem modelAugmentation_H0Hom (V : Y.Etaleᵒᵖ) (K : CochainComplex
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (x : (sectionsComplex Λ f V (sourceModel Λ K)).homology 0) :
    target_H0Hom Λ f V K
        (HomologicalComplex.homologyMap (modelAugmentationSections Λ f V K) 0 x) =
      modelAugmentationDerivedHom Λ f V K (source_H0Hom Λ f V K x) := by
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) K
  letI := CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))
    (targetInput Λ K)
  exact H0Hom_coefficients Λ f V (modelAugmentation Λ K) x

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
    [HasSheafify X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
    [HasDerivedCategory (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ))))] in
theorem sectionsCoefficientMap_naturality {V W : Y.Etaleᵒᵖ} (b : V ⟶ W)
    {K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ}
    {L : CochainComplex (Sheaf X.smallEtaleTopology
      (ModuleCat.{u} (ZMod (etaleCoefficientModulus Λ)))) ℤ}
    (a : ((sheafFunctor Λ X).mapHomologicalComplex (up ℤ)).obj K ⟶ L) :
    sectionsMap Λ f b K ≫ sectionsCoefficientMap Λ f W a =
      sectionsCoefficientMap Λ f V a ≫
        sectionsMap (ZMod (etaleCoefficientModulus Λ)) f b L := by
  apply HomologicalComplex.hom_ext
  intro n
  apply AddCommGrpCat.hom_ext
  ext s : 1
  exact congrArg ULift.up (ConcreteCategory.congr_hom
    ((a.f n).hom.naturality ((AlgebraicGeometry.Scheme.smallEtalePullback f).op.map b)) s.down)

/-- Naturality of the coefficient comparison on derived Hom itself, with
precomposition by the canonical local free maps on both sides. -/
theorem modelAugmentationDerivedHom_naturality {V W : Y.Etaleᵒᵖ} (b : V ⟶ W)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (g : DerivedCategory.Q.obj (freeComplex Λ f V) ⟶
      DerivedCategory.Q.obj (sourceModel Λ K)) :
    modelAugmentationDerivedHom Λ f W K
        (DerivedCategory.Q.map (freeComplexMap Λ f b) ≫ g) =
      DerivedCategory.Q.map (freeComplexMap (ZMod (etaleCoefficientModulus Λ)) f b) ≫
        modelAugmentationDerivedHom Λ f V K g := by
  obtain ⟨x, rfl⟩ := (source_H0Hom Λ f V K).surjective g
  rw [← source_H0Hom_naturality, ← modelAugmentation_H0Hom,
    ← modelAugmentation_H0Hom, ← target_H0Hom_naturality]
  congr 1
  simpa only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom
      (congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ 0)
        (sectionsCoefficientMap_naturality Λ f b (modelAugmentation Λ K))) x

/-- The augmentation H⁰/Hom square is natural in the actual target étale
object, after both proved H⁰/Hom identifications. -/
theorem modelAugmentation_H0Hom_naturality {V W : Y.Etaleᵒᵖ} (b : V ⟶ W)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (x : (sectionsComplex Λ f V (sourceModel Λ K)).homology 0) :
    target_H0Hom Λ f W K (HomologicalComplex.homologyMap
        (modelAugmentationSections Λ f W K) 0
        (HomologicalComplex.homologyMap (sectionsMap Λ f b (sourceModel Λ K)) 0 x)) =
      DerivedCategory.Q.map (freeComplexMap (ZMod (etaleCoefficientModulus Λ)) f b) ≫
        modelAugmentationDerivedHom Λ f V K (source_H0Hom Λ f V K x) := by
  rw [modelAugmentation_H0Hom, source_H0Hom_naturality,
    modelAugmentationDerivedHom_naturality]

end AlgebraicGeometry.Scheme.Etale.ModulusRestriction

end
