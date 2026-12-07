module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.Tensor.Bifunctor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor

/-!
# Canonical cup product on an open subset

The scalar cell of global sections is evaluated in a sheaf complex, then paired
with the specified K-injective model of the second argument on the open.
All inverses below invert specified comparison arrows; no tensor model is supplied.
The legacy model-dependent interface is deliberately separate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite ComplexShape

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

noncomputable section
universe u

namespace AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal

variable (X : RingedSpace.{u})

abbrev openSectionsComplex (W : Opens X.carrier) :=
  (functor X W).mapHomologicalComplex (up ℤ)

/-- Pure tensoring of local sections, retaining the global scalar action. -/
def openSectionsTensor (W : Opens X.carrier) (F G : X.Modules) :
    (functor X W).obj F ⊗ (functor X W).obj G ⟶ (functor X W).obj (F ⊗ G) :=
  ConcreteCategory.ofHom (C := ModuleCat (globalSectionsRing X)) (TensorProduct.lift
    (show (functor X W).obj F →ₗ[globalSectionsRing X]
      (functor X W).obj G →ₗ[globalSectionsRing X] (functor X W).obj (F ⊗ G) from
    { toFun := fun x ↦
        { toFun := fun y ↦ SheafOfModules.RingedSite.tensorSection X.sheaf (op W) x y
          map_add' := fun y z ↦ SheafOfModules.RingedSite.tensorSection_add_right X.sheaf (op W) x y z
          map_smul' := fun r y ↦ SheafOfModules.RingedSite.tensorSection_smul_right X.sheaf (op W) x
            (globalSectionsToOpen (RingHom.id (globalSectionsRing X)) W r) y }
      map_add' := fun x z ↦ by
        ext y
        exact congrArg (fun f ↦ f y)
          (SheafOfModules.RingedSite.tensorSectionRight_add X.sheaf (op W) x z)
      map_smul' := fun r x ↦ by
        ext y
        exact congrArg (fun f ↦ f y)
          (SheafOfModules.RingedSite.tensorSectionRight_smul X.sheaf (op W)
            (globalSectionsToOpen (RingHom.id (globalSectionsRing X)) W r) x) }))

/-- The ordinary open-section tensor map is natural in both module arguments. -/
theorem openSectionsTensor_naturality (W : Opens X.carrier)
    {F F' G G' : X.Modules} (f : F ⟶ F') (g : G ⟶ G') :
    ((functor X W).map f ⊗ₘ (functor X W).map g) ≫ openSectionsTensor X W F' G' =
      openSectionsTensor X W F G ≫ (functor X W).map (f ⊗ₘ g) := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  change SheafOfModules.RingedSite.tensorSection X.sheaf (op W)
    ((f.val.app (op W)) x) ((g.val.app (op W)) y) =
      ((f ⊗ₘ g).val.app (op W))
        (SheafOfModules.RingedSite.tensorSection X.sheaf (op W) x y)
  exact (SheafOfModules.RingedSite.tensorSection_naturality X.sheaf f g (op W) x y).symm

/-- The degreewise coproduct map of the ordinary sections cup product. -/
def openSectionsTensorComponent (W : Opens X.carrier)
    (P Q : CochainComplex X.Modules ℤ) (n : ℤ) :
    (HomologicalComplex.tensorObj ((openSectionsComplex X W).obj P) ((openSectionsComplex X W).obj Q)).X n ⟶
      ((openSectionsComplex X W).obj (P ⊗ Q)).X n :=
  (Functor.Cochain.tensorBicomplex
    ((openSectionsComplex X W).obj P) ((openSectionsComplex X W).obj Q)).totalDesc (c₁₂ := up ℤ)
      (fun p q h ↦ openSectionsTensor X W (P.X p) (Q.X q) ≫
        (functor X W).map (HomologicalComplex.ιTensorObj P Q p q n h))

/-- The local section tensor map respects the total differential, including its Koszul sign. -/
theorem openSectionsTensorComponent_comm (W : Opens X.carrier)
    (P Q : CochainComplex X.Modules ℤ) (i j : ℤ) :
    openSectionsTensorComponent X W P Q i ≫
        ((openSectionsComplex X W).obj (P ⊗ Q)).d i j =
      (HomologicalComplex.tensorObj ((openSectionsComplex X W).obj P) ((openSectionsComplex X W).obj Q)).d i j ≫
        openSectionsTensorComponent X W P Q j := by
  by_cases hij : (up ℤ).Rel i j
  · change i + 1 = j at hij
    apply HomologicalComplex₂.total.hom_ext
    intro p q hpq
    have hp : (up ℤ).Rel p (p + 1) := by simp
    have hq : (up ℤ).Rel q (q + 1) := by simp
    have hp' : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p + 1, q) = j := by
      change p + q = i at hpq
      change (p + 1) + q = j
      omega
    have hq' : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, q + 1) = j := by
      change p + q = i at hpq
      change p + (q + 1) = j
      omega
    dsimp only [openSectionsTensorComponent]
    rw [← Category.assoc, HomologicalComplex₂.ι_totalDesc]
    change (openSectionsTensor X W (P.X p) (Q.X q) ≫
      (functor X W).map (HomologicalComplex.ιTensorObj P Q p q i hpq)) ≫
      (functor X W).map ((P ⊗ Q).d i j) = _
    rw [Category.assoc, ← Functor.map_comp]
    erw [HomologicalComplex.mapBifunctor.d_eq P Q (curriedTensor X.Modules) (up ℤ) i j]
    simp only [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add, Preadditive.add_comp,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
      HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
    rw [HomologicalComplex.mapBifunctor.d₁_eq P Q (curriedTensor X.Modules) (up ℤ) hp q j hp',
      HomologicalComplex.mapBifunctor.d₂_eq P Q (curriedTensor X.Modules) (up ℤ) p hq j hq',
      HomologicalComplex.mapBifunctor.d₁_eq ((openSectionsComplex X W).obj P)
        ((openSectionsComplex X W).obj Q) (curriedTensor _) (up ℤ) hp q j hp',
      HomologicalComplex.mapBifunctor.d₂_eq ((openSectionsComplex X W).obj P)
        ((openSectionsComplex X W).obj Q) (curriedTensor _) (up ℤ) p hq j hq']
    simp only [Functor.map_add, Preadditive.comp_add, Units.smul_def,
      Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
      Category.assoc, HomologicalComplex₂.ι_totalDesc]
    have h₁ : ((functor X W).map (P.d p (p + 1)) ▷ (functor X W).obj (Q.X q)) ≫
        openSectionsTensor X W (P.X (p + 1)) (Q.X q) =
      openSectionsTensor X W (P.X p) (Q.X q) ≫
        (functor X W).map (P.d p (p + 1) ▷ Q.X q) := by
      have h := openSectionsTensor_naturality X W (P.d p (p + 1)) (𝟙 (Q.X q))
      rw (config := { transparency := .all }) [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
      exact h
    have h₂ : ((functor X W).obj (P.X p) ◁ (functor X W).map (Q.d q (q + 1))) ≫
        openSectionsTensor X W (P.X p) (Q.X (q + 1)) =
      openSectionsTensor X W (P.X p) (Q.X q) ≫
        (functor X W).map (P.X p ◁ Q.d q (q + 1)) := by
      have h := openSectionsTensor_naturality X W (𝟙 (P.X p)) (Q.d q (q + 1))
      rw (config := { transparency := .all }) [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
      exact h
    simp only [Functor.map_comp, ← Category.assoc]
    erw [← h₁, ← h₂]
    rfl
  · rw [HomologicalComplex.shape _ _ _ hij, HomologicalComplex.shape _ _ _ hij]
    simp

/-- Ordinary totalized cup product on an open, before deriving. -/
def openSectionsTensorComplex (W : Opens X.carrier) (P Q : CochainComplex X.Modules ℤ) :
    HomologicalComplex.tensorObj ((openSectionsComplex X W).obj P) ((openSectionsComplex X W).obj Q) ⟶
      (openSectionsComplex X W).obj (P ⊗ Q) where
  f := openSectionsTensorComponent X W P Q
  comm' := fun i j _ ↦ openSectionsTensorComponent_comm X W P Q i j

/-- The fixed derived unit computes sections on the specified K-injective model. -/
theorem openSectionsUnitOnInjective_isIso (W : Opens X.carrier)
    (P : CochainComplex X.Modules ℤ) :
    IsIso ((unit X W).app
      ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj P)) := by
  let F := functor X W
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj P
  let T := Functor.KInjectiveModel.derived F
  let α := Functor.KInjectiveModel.unit F
  let e := Functor.rightDerivedUnique (RF := T) (RF' := derived X W)
    (α := α) (α'₂ := unit X W)
    (W := HomologicalComplex.quasiIso X.Modules (up ℤ))
  letI : I.IsKInjective :=
    CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective X.Modules P
  letI : IsIso (α.app I) := Functor.RightDerived.Homotopy.modelUnit_isIso F I
  have h := NatTrans.congr_app
    (Functor.rightDerivedNatTrans_fac T (derived X W) α (unit X W)
      (HomologicalComplex.quasiIso X.Modules (up ℤ)) (𝟙 _)) I
  have he : α.app I ≫ e.hom.app (DerivedCategory.Q.obj I) = (unit X W).app I := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.id_comp] using h
  change IsIso ((unit X W).app I)
  rw [← he]
  infer_instance

/-- Comparison with the existing `derived X W`, specified by its unit and the
actual K-injective augmentation. -/
def openSectionsResolutionIso (W : Opens X.carrier) (P : CochainComplex X.Modules ℤ) :
    (derived X W).obj (DerivedCategory.Q.obj P) ≅
      DerivedCategory.Q.obj ((openSectionsComplex X W).obj
        ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj P)) := by
  letI := openSectionsUnitOnInjective_isIso X W P
  exact (derived X W).mapIso (ModuleDerived.Tensor.globalSectionsInjectiveIso X P) ≪≫
    (asIso ((unit X W).app
      ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj P))).symm

variable [ModuleDerived.KFlat.HomotopyTensorDescends X]
  [ModuleDerived.KFlat.TensorDescends X] [ModuleDerived.KFlat.IsLocalization X]
  [ModuleDerived.Tensor.Has X]

/-- Scalar cells pulled back to `X` are K-flat, so their specified tensor counit
is invertible even when the other complex is only K-injective. -/
theorem openSectionsCellTensorCounit_isIso
    (P : CochainComplex (ModuleCat (globalSectionsRing X)) ℤ)
    (I : CochainComplex X.Modules ℤ) :
    IsIso (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ
      (((ModuleDerived.Tensor.globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj
        (ModuleCat.CellReplacement.replacement P)) I) := sorry

/-- Canonical open cup product. The first scalar cell is evaluated by the global
adjunction counit, and the second cell by its actual augmentation on the open. -/
def canonicalOpenCupProduct (W : Opens X.carrier) (K M : ModuleDerived X) :
    ModuleDerived.Tensor.globalSectionsObj X ((globalDerived X).obj K) ((derived X W).obj M) ⟶
      (derived X W).obj ((ModuleDerived.Tensor.functor X).obj (K, M)) := by
  let P := ModuleDerived.Tensor.flatModel X K
  let Q := ModuleDerived.Tensor.flatModel X M
  let I := (CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj Q
  let A := (ModuleDerived.Tensor.globalSectionsSectionsComplex X).obj
    ((CochainComplex.KInjectiveResolution.Construction.replacement X.Modules).obj P)
  let B := (openSectionsComplex X W).obj I
  let T := ModuleCat.CellReplacement.replacement A
  let S := ((ModuleDerived.Tensor.globalSectionsAssociated X).mapHomologicalComplex (up ℤ)).obj T
  let e : DerivedCategory.Q.obj S ⟶ K :=
    ModuleDerived.Tensor.globalSectionsEvaluation X P ≫ (ModuleDerived.Tensor.flatModelIso X K).hom
  let m : DerivedCategory.Q.obj I ⟶ M :=
    (ModuleDerived.Tensor.globalSectionsInjectiveIso X Q).inv ≫
      (ModuleDerived.Tensor.flatModelIso X M).hom
  let t : T ⟶ (openSectionsComplex X W).obj S :=
    (Adjunction.mapHomologicalComplexAdjunction
      (Module.Associated.idAdjunction X) (up ℤ)).unit.app T ≫
      (restrictionOnComplexes X W).app S
  letI := openSectionsCellTensorCounit_isIso X A I
  exact (ModuleCat.DerivedTensorConstruction.canonicalIso (globalSectionsRing X)).hom.app
      ((globalDerived X).obj K, (derived X W).obj M) ≫
    (ModuleCat.DerivedTensorConstruction.derived (globalSectionsRing X)).map
      (Prod.mkHom
        ((globalDerived X).map (ModuleDerived.Tensor.flatModelIso X K).inv ≫
          (ModuleDerived.Tensor.globalSectionsResolutionIso X P).hom)
        ((derived X W).map (ModuleDerived.Tensor.flatModelIso X M).inv ≫
          (openSectionsResolutionIso X W Q).hom)) ≫
    (ModuleCat.DerivedTensorConstruction.fac (globalSectionsRing X)).hom.app (A, B) ≫
    DerivedCategory.Q.map
      ((HomologicalComplex.tensorHom t (ModuleCat.CellReplacement.augmentation B)) ≫ openSectionsTensorComplex X W S I) ≫
    (unit X W).app (S ⊗ I) ≫
    (derived X W).map
      (inv (DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ S I) ≫
        (ModuleDerived.Tensor.functor X).map (Prod.mkHom e m))

/-- Naturality in both derived sheaf arguments. -/
theorem canonicalOpenCupProduct_naturality (W : Opens X.carrier)
    {K K' M M' : ModuleDerived X} (f : K ⟶ K') (g : M ⟶ M') :
    ModuleDerived.Tensor.globalSectionsMap X ((globalDerived X).map f) ((derived X W).map g) ≫
        canonicalOpenCupProduct X W K' M' =
      canonicalOpenCupProduct X W K M ≫
        (derived X W).map ((ModuleDerived.Tensor.functor X).map (Prod.mkHom f g)) := sorry

/-- Nested-open compatibility uses exactly the pre-existing derived restriction. -/
theorem canonicalOpenCupProduct_restriction {U V : Opens X.carrier} (h : U ≤ V)
    (K M : ModuleDerived X) :
    ModuleDerived.Tensor.globalSectionsMap X (𝟙 ((globalDerived X).obj K))
        ((derivedRestrictionOfLE X h).app M) ≫ canonicalOpenCupProduct X U K M =
      canonicalOpenCupProduct X V K M ≫
        (derivedRestrictionOfLE X h).app ((ModuleDerived.Tensor.functor X).obj (K, M)) := sorry

omit [ModuleDerived.KFlat.HomotopyTensorDescends X]
  [ModuleDerived.KFlat.TensorDescends X] [ModuleDerived.KFlat.IsLocalization X]
  [ModuleDerived.Tensor.Has X] in
/-- The terminal-open identification is the specified derived restriction itself. -/
theorem canonicalOpenTopRestriction_isIso : IsIso (derivedRestriction X ⊤) := by
  haveI (M : X.Modules) : IsIso ((restriction X ⊤).app M) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (M.val.presheaf.map (𝟙 (op (⊤ : Opens X.carrier))))
    rw [M.val.presheaf.map_id]
    exact Function.bijective_id
  letI : IsIso (restriction X ⊤) := NatIso.isIso_of_isIso_app _
  let e := Functor.isoWhiskerRight
    (NatIso.mapHomologicalComplex (asIso (restriction X ⊤)) (up ℤ)) DerivedCategory.Q
  exact inferInstanceAs (IsIso (Functor.rightDerivedNatIso
    (globalDerived X) (derived X ⊤) (globalUnit X) (unit X ⊤)
    (HomologicalComplex.quasiIso X.Modules (up ℤ)) e).hom)

/-- Global sections and terminal-open sections, identified by their actual restriction map. -/
def canonicalOpenTopIso : globalDerived X ≅ derived X ⊤ := by
  letI := canonicalOpenTopRestriction_isIso X
  exact asIso (derivedRestriction X ⊤)

/-- At the terminal open the product is the canonical global owner, under the
specified global-to-open restriction on both the input and output. -/
theorem canonicalOpenCupProduct_top (K M : ModuleDerived X) :
    ModuleDerived.Tensor.globalSectionsMap X (𝟙 ((globalDerived X).obj K))
        ((derivedRestriction X ⊤).app M) ≫ canonicalOpenCupProduct X ⊤ K M =
      ModuleDerived.Tensor.globalSectionsCupProductApp X K M ≫
        (derivedRestriction X ⊤).app ((ModuleDerived.Tensor.functor X).obj (K, M)) := sorry

end AlgebraicGeometry.RingedSpace.Module.Derived.Sections.OverGlobal
