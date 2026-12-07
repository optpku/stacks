module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Pushout.Comparison
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction.Composition
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-! # Tensor-ring actions on derived base-change cohomology -/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra
open scoped TensorProduct

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedBaseChange

section ScalarCompatibility

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Linearity of homology descends from the short-complex homology functor. -/
private theorem homology_linear_aux {S : Type u} [CommRing S] (i : ℤ) :
    Functor.Linear S (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i) := by
  letI : Functor.Linear S
      (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} S) (.up ℤ) i) :=
    ⟨fun f r => by ext <;> rfl⟩
  letI : Functor.Linear S
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (.up ℤ) i) :=
    Functor.linear_of_iso _ (HomologicalComplex.homologyFunctorIso _ _ i).symm
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (.up ℤ))
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (.up ℤ) i)
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i) :=
    ⟨DerivedCategory.homologyFunctorFactors _ i⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (.up ℤ)) S
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} S) (.up ℤ) i)
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i)).mp inferInstance

/-- Restriction transports multiplication by the image of a base scalar. -/
private theorem restriction_scalar_aux {S T : Type u} [CommRing S] [CommRing T]
    (σ : S →+* T) (K : DerivedCategory (ModuleCat.{u} T)) (s : S) :
    (derivedRestrictionOfScalars σ).map (σ s • 𝟙 K) =
      s • 𝟙 ((derivedRestrictionOfScalars σ).obj K) := by
  let G := derivedRestrictionOfScalars σ
  let γ₁ : G ⟶ G := Functor.whiskerRight (Linear.toCatCenter T _ (σ s)) G
  let γ₂ : G ⟶ G := Functor.whiskerLeft G (Linear.toCatCenter S _ s)
  have h : γ₁ = γ₂ := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} T) (.up ℤ))
    intro P
    change G.map (σ s • 𝟙 (DerivedCategory.Q.obj P)) = s • 𝟙 _
    apply (cancel_mono ((ModuleCat.restrictScalars σ).mapDerivedCategoryFactors.hom.app P)).1
    rw [← DerivedCategory.Q.map_id, ← DerivedCategory.Q.map_smul]
    erw [(ModuleCat.restrictScalars σ).mapDerivedCategoryFactors.hom.naturality]
    have hc : ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map
        (σ s • 𝟙 P) = s • 𝟙 _ := by
      ext n m
      rfl
    dsimp only [Functor.comp_map]
    erw [hc, DerivedCategory.Q.map_smul, DerivedCategory.Q.map_id]
    simp [G]
  exact congrArg (fun γ : G ⟶ G => γ.app K) h

/-- Compute the scalar map on a K-projective replacement, using its proved counit isomorphism. -/
private theorem extension_scalar_aux {S T : Type u} [CommRing S] [CommRing T]
    (σ : S →+* T) (K : DerivedCategory (ModuleCat.{u} S)) (s : S) :
    (derivedExtensionOfScalars σ).map (s • 𝟙 K) =
      σ s • 𝟙 ((derivedExtensionOfScalars σ).obj K) := by
  let F := ModuleCat.extendScalars.{u,u,u} σ
  let E := derivedExtensionOfScalars σ
  let P₀ := DerivedCategory.Q.objPreimage K
  let P := ModuleCat.CellReplacement.replacement P₀
  letI : P.IsKProjective := ModuleCat.CellReplacement.replacement_isKProjective P₀
  let e : DerivedCategory.Q.obj P ≅ K :=
    Localization.isoOfHom DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} S) (.up ℤ))
      (ModuleCat.CellReplacement.augmentation P₀)
      (ModuleCat.CellReplacement.augmentation_quasiIso P₀) ≪≫
      DerivedCategory.Q.objObjPreimageIso K
  let ε := Functor.LeftDerived.Homotopy.cochainCounit F
  haveI hCounit : IsIso ((Functor.LeftDerived.Homotopy.counit F).app
      ((HomotopyCategory.quotient (ModuleCat.{u} S) (.up ℤ)).obj P)) :=
    Functor.ModuleCatCellModel.publicCounit_isIso_at_kProjective F P
  haveI : IsIso (ε.app P) :=
    ((Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso (ModuleCat.{u} S))
        (Functor.LeftDerived.Homotopy.functor F)).symm.app P ≪≫
      (Functor.associator (HomotopyCategory.quotient (ModuleCat.{u} S) (.up ℤ))
        DerivedCategory.Qh (Functor.LeftDerived.Homotopy.functor F)).symm.app P ≪≫
      @asIso _ _ _ _ ((Functor.LeftDerived.Homotopy.counit F).app
        ((HomotopyCategory.quotient (ModuleCat.{u} S) (.up ℤ)).obj P)) hCounit ≪≫
      (Functor.Homotopy.cochainIso F).app P).isIso_hom
  have hP : E.map (s • 𝟙 (DerivedCategory.Q.obj P)) = σ s • 𝟙 _ := by
    apply (cancel_mono (ε.app P)).1
    rw [← DerivedCategory.Q.map_id, ← DerivedCategory.Q.map_smul]
    erw [ε.naturality]
    have hc : (F.mapHomologicalComplex (.up ℤ)).map (s • 𝟙 P) = σ s • 𝟙 _ := by
      letI := σ.toAlgebra
      ext n x
      induction x using TensorProduct.induction_on with
      | zero =>
          simp
          exact (F.map (s • 𝟙 (P.X n))).hom.map_zero
      | tmul t m =>
          change TensorProduct.tmul S (M := T) t (s • m) =
            TensorProduct.tmul S (M := T) (@HMul.hMul T T T inferInstance (σ s) t) m
          rw [TensorProduct.tmul_smul]
          rfl
      | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
    change ε.app P ≫ DerivedCategory.Q.map
      ((F.mapHomologicalComplex (.up ℤ)).map (s • 𝟙 P)) = _
    rw [hc, DerivedCategory.Q.map_smul, DerivedCategory.Q.map_id]
    simp
  have he : s • 𝟙 K = e.inv ≫ (s • 𝟙 (DerivedCategory.Q.obj P)) ≫ e.hom := by simp
  rw [he, E.map_comp, E.map_comp, hP]
  simp [← E.map_comp, E]

/-- The existing restriction/homology comparison respects source scalar maps. -/
private theorem restriction_homology_scalar_aux {S T : Type u} [CommRing S] [CommRing T]
    (σ : S →+* T) (L : DerivedCategory (ModuleCat.{u} T)) (i : ℤ) (a : T) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} S) i).map
        ((derivedRestrictionOfScalars σ).map (a • 𝟙 L)) ≫
        (derivedRestrictionHomologyIso σ L i).hom =
      (derivedRestrictionHomologyIso σ L i).hom ≫
        (ModuleCat.restrictScalars σ).map
          ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) i).map (a • 𝟙 L)) := by
  let P := DerivedCategory.Q.objPreimage L
  let q := DerivedCategory.Q.objObjPreimageIso L
  let F := ModuleCat.restrictScalars σ
  let U := F.mapHomologicalComplex (.up ℤ)
  let G := derivedRestrictionOfScalars σ
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} S) i
  let J := DerivedCategory.homologyFunctor (ModuleCat.{u} T) i
  let f := a • 𝟙 P
  let eD : G.obj L ≅ DerivedCategory.Q.obj (U.obj P) :=
    (G.mapIso q).symm ≪≫ F.mapDerivedCategoryFactors.app P
  let eS : J.obj L ≅ P.homology i :=
    (J.mapIso q).symm ≪≫ (DerivedCategory.homologyFunctorFactors _ i).app P
  let hR := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).hom.app (U.obj P)
  let hM := ((P.sc i).mapHomologyIso F).hom
  have hq : (a • 𝟙 L) ≫ q.inv = q.inv ≫ DerivedCategory.Q.map f := by
    simp [f, P]
  have hD : G.map (a • 𝟙 L) ≫ eD.hom =
      eD.hom ≫ DerivedCategory.Q.map (U.map f) := by
    dsimp only [eD, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
    rw [← G.map_comp_assoc, hq, G.map_comp]
    rw [Category.assoc]
    erw [F.mapDerivedCategoryFactors.hom.naturality]
    simp only [Category.assoc, Functor.comp_map]
    rfl
  have hS : J.map (a • 𝟙 L) ≫ eS.hom =
      eS.hom ≫ HomologicalComplex.homologyMap f i := by
    dsimp only [eS, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv]
    rw [← J.map_comp_assoc, hq, J.map_comp]
    rw [Category.assoc]
    erw [(DerivedCategory.homologyFunctorFactors (ModuleCat.{u} T) i).hom.naturality]
    rfl
  have hS' : HomologicalComplex.homologyMap f i ≫ eS.inv =
      eS.inv ≫ J.map (a • 𝟙 L) := by
    apply (cancel_epi eS.hom).1
    rw [← Category.assoc, ← hS]
    simp
  have h₁ : H.map (G.map (a • 𝟙 L)) ≫ H.map eD.hom =
      H.map eD.hom ≫ H.map (DerivedCategory.Q.map (U.map f)) := by
    simpa only [Functor.map_comp] using congrArg H.map hD
  have h₂ : H.map (DerivedCategory.Q.map (U.map f)) ≫ hR =
      hR ≫ HomologicalComplex.homologyMap (U.map f) i :=
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} S) i).hom.naturality (U.map f)
  have h₃ : HomologicalComplex.homologyMap (U.map f) i ≫ hM =
      hM ≫ F.map (HomologicalComplex.homologyMap f i) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} T) (.up ℤ) i).map f) F
  have h₄ : F.map (HomologicalComplex.homologyMap f i) ≫ F.map eS.inv =
      F.map eS.inv ≫ F.map (J.map (a • 𝟙 L)) := by
    simpa only [Functor.map_comp] using congrArg F.map hS'
  change H.map (G.map (a • 𝟙 L)) ≫
      (H.map eD.hom ≫ hR ≫ hM ≫ F.map eS.inv) =
    (H.map eD.hom ≫ hR ≫ hM ≫ F.map eS.inv) ≫ F.map (J.map (a • 𝟙 L))
  calc
    _ = H.map eD.hom ≫ H.map (DerivedCategory.Q.map (U.map f)) ≫
        hR ≫ hM ≫ F.map eS.inv := by
          simpa only [Category.assoc] using
            congrArg (fun t => t ≫ hR ≫ hM ≫ F.map eS.inv) h₁
    _ = H.map eD.hom ≫ hR ≫ HomologicalComplex.homologyMap (U.map f) i ≫
        hM ≫ F.map eS.inv := by
          simpa only [Category.assoc] using
            congrArg (fun t => H.map eD.hom ≫ t ≫ hM ≫ F.map eS.inv) h₂
    _ = H.map eD.hom ≫ hR ≫ hM ≫ F.map (HomologicalComplex.homologyMap f i) ≫
        F.map eS.inv := by
          simpa only [Category.assoc] using
            congrArg (fun t => H.map eD.hom ≫ hR ≫ t ≫ F.map eS.inv) h₃
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun t => H.map eD.hom ≫ hR ≫ hM ≫ t) h₄

end ScalarCompatibility

variable {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']

/-- Cohomology of restriction to the base ring followed by derived scalar extension. -/
def homology (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) : ModuleCat.{u} R' :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R') i).obj
    ((Pushout.DerivedExtension.baseDerived (R := R) (R' := R')).obj K)

/-- The endomorphism on base-change cohomology induced by a source scalar. -/
def scalar (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) (a : A) :
    Module.End R' (homology (R := R) (R' := R') K i) :=
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} R') i).map
    ((Pushout.DerivedExtension.baseDerived (R := R) (R' := R')).map (a • 𝟙 K))).hom

/-- The unit of the source ring acts as the identity on base-change cohomology. -/
theorem scalar_one (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    scalar (R := R) (R' := R') K i 1 = 1 := by
  simp only [scalar, one_smul, Functor.map_id]
  rfl

/-- Multiplication of source scalars acts by composition on base-change cohomology. -/
theorem scalar_mul (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) (a b : A) :
    scalar (R := R) (R' := R') K i (a * b) =
      scalar (R := R) (R' := R') K i a * scalar (R := R) (R' := R') K i b := by
  have h : (a * b) • 𝟙 K = (b • 𝟙 K) ≫ (a • 𝟙 K) := by
    simp [smul_smul]
  dsimp only [scalar]
  rw [h, Functor.map_comp, Functor.map_comp]
  rfl

/-- The zero source scalar acts by zero on base-change cohomology. -/
theorem scalar_zero (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    scalar (R := R) (R' := R') K i 0 = 0 := by
  dsimp only [scalar]
  rw [zero_smul, Functor.map_zero, Functor.map_zero]
  rfl

/-- Addition of source scalars acts additively on base-change cohomology. -/
theorem scalar_add (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) (a b : A) :
    scalar (R := R) (R' := R') K i (a + b) =
      scalar (R := R) (R' := R') K i a + scalar (R := R) (R' := R') K i b := by
  dsimp only [scalar]
  rw [add_smul, Functor.map_add, Functor.map_add]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A base scalar acts through its image in the changed-base ring. -/
theorem scalar_base (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) (r : R) :
    scalar (R := R) (R' := R') K i (algebraMap R A r) =
      algebraMap R' (Module.End R' (homology (R := R) (R' := R') K i))
        (algebraMap R R' r) := by
  letI := homology_linear_aux (S := R') i
  dsimp only [scalar, Pushout.DerivedExtension.baseDerived, Functor.comp_map]
  erw [restriction_scalar_aux, extension_scalar_aux, Functor.map_smul, Functor.map_id]
  rfl

/-- The source-ring representation on base-change cohomology. -/
def scalarAction (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    A →+* Module.End R' (homology (R := R) (R' := R') K i) where
  toFun := scalar K i
  map_one' := scalar_one K i
  map_mul' := scalar_mul K i
  map_zero' := scalar_zero K i
  map_add' := scalar_add K i

/-- The commuting source and changed-base actions induce a tensor-ring representation. -/
def tensorAction (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    (A ⊗[R] R') →+* Module.End R' (homology (R := R) (R' := R') K i) :=
  -- Local instance justification (noncanonical choice): restrict the canonical central
  -- endomorphism algebra along the fixed base-change algebra map.
  let _ := Algebra.compHom (Module.End R' (homology (R := R) (R' := R') K i))
    (algebraMap R R')
  let left : A →ₐ[R] Module.End R' (homology (R := R) (R' := R') K i) :=
    { scalarAction K i with commutes' := scalar_base K i }
  let right : R' →ₐ[R] Module.End R' (homology (R := R) (R' := R') K i) :=
    { toRingHom := algebraMap R' _
      commutes' := fun _ ↦ rfl }
  -- Local instance justification (instance diamond): use the self-scalar tower belonging
  -- to the displayed restricted endomorphism algebra.
  let _ : IsScalarTower R R (Module.End R' (homology (R := R) (R' := R') K i)) :=
    IsScalarTower.left R
  (Algebra.TensorProduct.lift left right
    (fun a b ↦ Algebra.commute_algebraMap_right b (left a))).toRingHom

/-- Base-change cohomology with its canonical tensor-product coefficient-ring action. -/
def homologyModule (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    ModuleCat.{u} (A ⊗[R] R') :=
  @ModuleCat.of (A ⊗[R] R') _ (homology (R := R) (R' := R') K i) _
    (Module.compHom _ (tensorAction K i))

/-- A pure tensor acts by its source scalar and its changed-base scalar. -/
theorem homologyModule_tmul (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ)
    (a : A) (b : R') (m : homologyModule (R := R) (R' := R') K i) :
    (a ⊗ₜ[R] b) • m = b • scalar (R := R) (R' := R') K i a m := by
  exact (scalar (R := R) (R' := R') K i a).map_smul b m

variable {A' : Type u} [CommRing A']

/-- The ring-square identity induced by the specified tensor-product map. -/
theorem comparison_ring_square (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ) :
    ρ.comp (algebraMap R A) =
      (σ.comp Algebra.TensorProduct.includeRight.toRingHom).comp (algebraMap R R') :=
  (congrArg (fun t : A →+* A' ↦ t.comp (algebraMap R A)) hleft).symm.trans
    ((RingHom.comp_assoc _ _ _).trans
      ((congrArg (fun t ↦ σ.comp t)
        Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap).trans
          (RingHom.comp_assoc _ _ _).symm))

/-- The ordinary comparison is the mate of the ordinary extension unit. All adjunction data
here are the proved module extension/restriction adjunction, before passing to complexes. -/
def ordinaryComparison (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ) :
    ModuleCat.restrictScalars (algebraMap R A) ⋙
        ModuleCat.extendScalars (algebraMap R R') ⟶
      ModuleCat.extendScalars ρ ⋙
        ModuleCat.restrictScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom) :=
  let τ := σ.comp Algebra.TensorProduct.includeRight.toRingHom
  let η := (Functor.leftUnitor (ModuleCat.restrictScalars (algebraMap R A))).inv ≫
    Functor.whiskerRight (ModuleCat.extendRestrictScalarsAdj ρ).unit
      (ModuleCat.restrictScalars (algebraMap R A)) ≫
    Functor.whiskerLeft (ModuleCat.extendScalars ρ)
      (ModuleCat.restrictScalarsComp' (algebraMap R A) ρ
        (ρ.comp (algebraMap R A)) rfl).inv ≫
    Functor.whiskerLeft (ModuleCat.extendScalars ρ)
      (ModuleCat.restrictScalarsComp' (algebraMap R R') τ
        (ρ.comp (algebraMap R A)) (comparison_ring_square σ ρ hleft)).hom ≫
    (Functor.associator (ModuleCat.extendScalars ρ)
      (ModuleCat.restrictScalars τ) (ModuleCat.restrictScalars (algebraMap R R'))).inv
  ((Adjunction.whiskerRight (ModuleCat.{u} A)
    (ModuleCat.extendRestrictScalarsAdj (algebraMap R R'))).homEquiv _ _).symm η

/-- Apply the ordinary comparison degreewise, keeping the actual composition identifications. -/
def ordinaryCochainComparison (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ) :
    (ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (ModuleCat.extendScalars (algebraMap R R')).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (ModuleCat.restrictScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom)).mapHomologicalComplex
          (ComplexShape.up ℤ) :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl
    (ModuleCat.restrictScalars (algebraMap R A) ⋙
      ModuleCat.extendScalars (algebraMap R R'))) (ComplexShape.up ℤ)).hom ≫
    NatTrans.mapHomologicalComplex (ordinaryComparison σ ρ hleft) (ComplexShape.up ℤ) ≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl
      (ModuleCat.extendScalars ρ ⋙
        ModuleCat.restrictScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom)))
      (ComplexShape.up ℤ)).inv

/-- The comparison before descent: exact restriction, the specified cochain counit of base
extension, the ordinary comparison on complexes, and exact target restriction. -/
def cochainComparison (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ) :
    DerivedCategory.Q ⋙ Pushout.DerivedExtension.baseDerived (R := R) (A := A) (R' := R') ⟶
      Functor.ModuleCatCellModel.ordinaryCochain (ModuleCat.extendScalars ρ) ⋙
        derivedRestrictionOfScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom) :=
  let U := (ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex (ComplexShape.up ℤ)
  let V := (ModuleCat.extendScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)
  Functor.whiskerRight (ModuleCat.restrictScalars (algebraMap R A)).mapDerivedCategoryFactors.hom
      (derivedExtensionOfScalars (algebraMap R R')) ≫
    Functor.whiskerLeft U
      (Functor.LeftDerived.Homotopy.cochainCounit (ModuleCat.extendScalars (algebraMap R R'))) ≫
    Functor.whiskerRight (ordinaryCochainComparison σ ρ hleft) DerivedCategory.Q ≫
    Functor.whiskerLeft V
      (ModuleCat.restrictScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom)).mapDerivedCategoryFactors.inv

/-- The general derived comparison, descended by the explicit cell augmentation formula.
In particular it uses no composite-derived adjunction or admitted Kan lift. -/
def comparisonNatTrans (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ) :
    Pushout.DerivedExtension.baseDerived (R := R) (A := A) (R' := R') ⟶
      derivedExtensionOfScalars ρ ⋙
        derivedRestrictionOfScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom) :=
  Functor.ModuleCatCellModel.liftPostcomposeOnCochains (ModuleCat.extendScalars ρ)
    (derivedRestrictionOfScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom))
    (Pushout.DerivedExtension.baseDerived (R := R) (A := A) (R' := R'))
    (cochainComparison σ ρ hleft)

/-- The canonical comparison is the component of the explicit general natural transformation. -/
def comparison (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ)
    (K : DerivedCategory (ModuleCat.{u} A)) :
    (Pushout.DerivedExtension.baseDerived (R := R) (R' := R')).obj K ⟶
      (derivedRestrictionOfScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom)).obj
        ((derivedExtensionOfScalars ρ).obj K) :=
  (comparisonNatTrans σ ρ hleft).app K

/-- The changed-base-linear map on cohomology induced by the canonical comparison and a
map out of source derived extension. -/
def homologyMap (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ)
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (α : (derivedExtensionOfScalars ρ).obj K ⟶ K') (i : ℤ) :
    homology (R := R) (R' := R') K i ⟶
      (ModuleCat.restrictScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') i).obj K') :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} R') i).map
      (comparison σ ρ hleft K ≫
        (derivedRestrictionOfScalars (σ.comp Algebra.TensorProduct.includeRight.toRingHom)).map α) ≫
    (derivedRestrictionHomologyIso (σ.comp Algebra.TensorProduct.includeRight.toRingHom) K' i).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cohomology comparison intertwines the source-ring action with the target action. -/
theorem homologyMap_smul (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ)
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (α : (derivedExtensionOfScalars ρ).obj K ⟶ K') (i : ℤ) (a : A)
    (m : homology (R := R) (R' := R') K i) :
    homologyMap σ ρ hleft K K' α i (scalar (R := R) (R' := R') K i a m) =
      ρ a • homologyMap σ ρ hleft K K' α i m := by
  let τ := σ.comp Algebra.TensorProduct.includeRight.toRingHom
  let B := Pushout.DerivedExtension.baseDerived (R := R) (A := A) (R' := R')
  let G := derivedRestrictionOfScalars τ
  let E := derivedExtensionOfScalars ρ
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R') i
  let J := DerivedCategory.homologyFunctor (ModuleCat.{u} A') i
  let c := comparison σ ρ hleft K
  have hn : B.map (a • 𝟙 K) ≫ c = c ≫ G.map (E.map (a • 𝟙 K)) :=
    (comparisonNatTrans σ ρ hleft).naturality (a • 𝟙 K)
  have ha : E.map (a • 𝟙 K) ≫ α = α ≫ (ρ a • 𝟙 K') := by
    rw [extension_scalar_aux]
    simp [E]
  have hh : B.map (a • 𝟙 K) ≫ (c ≫ G.map α) =
      (c ≫ G.map α) ≫ G.map (ρ a • 𝟙 K') := by
    rw [← Category.assoc, hn]
    simp only [Category.assoc, ← G.map_comp, ha]
  have h : H.map (B.map (a • 𝟙 K)) ≫ homologyMap σ ρ hleft K K' α i =
      homologyMap σ ρ hleft K K' α i ≫
        (ModuleCat.restrictScalars τ).map (J.map (ρ a • 𝟙 K')) := by
    dsimp only [homologyMap]
    change H.map (B.map (a • 𝟙 K)) ≫
        (H.map (c ≫ G.map α) ≫ (derivedRestrictionHomologyIso τ K' i).hom) = _
    rw [← H.map_comp_assoc, hh, H.map_comp, Category.assoc,
      restriction_homology_scalar_aux]
    simp only [Category.assoc]
    rfl
  letI := homology_linear_aux (S := A') i
  have hJ : J.map (ρ a • 𝟙 K') = ρ a • 𝟙 (J.obj K') := by
    simp only [J, Functor.map_smul, Functor.map_id]
  rw [hJ] at h
  exact congrArg (fun f => f m) h

/-- The cohomology comparison is linear over the tensor-product coefficient ring. -/
theorem homologyMap_tensor_smul (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ)
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (α : (derivedExtensionOfScalars ρ).obj K ⟶ K') (i : ℤ) (t : A ⊗[R] R')
    (m : homologyModule (R := R) (R' := R') K i) :
    homologyMap σ ρ hleft K K' α i (t • m) =
      σ t • homologyMap σ ρ hleft K K' α i m := by
  change (homologyMap σ ρ hleft K K' α i).hom (t • m) =
    σ t • (homologyMap σ ρ hleft K K' α i).hom m
  induction t using TensorProduct.induction_on with
  | zero =>
      erw [zero_smul, (homologyMap σ ρ hleft K K' α i).hom.map_zero, map_zero, zero_smul]
  | tmul a b =>
      rw [homologyModule_tmul, map_smul]
      change σ (1 ⊗ₜ[R] b) •
        homologyMap σ ρ hleft K K' α i (scalar (R := R) (R' := R') K i a m) = _
      rw [homologyMap_smul, smul_smul, mul_comm]
      congr 1
      have ha : σ (a ⊗ₜ[R] 1) = ρ a :=
        congrArg (fun f : A →+* A' ↦ f a) hleft
      rw [← ha, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add t₁ t₂ h₁ h₂ =>
      erw [add_smul, (homologyMap σ ρ hleft K K' α i).hom.map_add, h₁, h₂, map_add,
        add_smul]

/-- The canonical cohomology comparison bundled as a tensor-ring-linear map. -/
def tensorHomologyMap (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ)
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (α : (derivedExtensionOfScalars ρ).obj K ⟶ K') (i : ℤ) :
    homologyModule (R := R) (R' := R') K i ⟶
      (ModuleCat.restrictScalars σ).obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') i).obj K') :=
  (ModuleCat.homEquiv.symm
    { toFun := fun m : homologyModule (R := R) (R' := R') K i ↦
        homologyMap σ ρ hleft K K' α i m
      map_add' := (homologyMap σ ρ hleft K K' α i).hom.map_add
      map_smul' := homologyMap_tensor_smul σ ρ hleft K K' α i } :
    homologyModule (R := R) (R' := R') K i ⟶
      (ModuleCat.restrictScalars σ).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A') i).obj K'))

/-- Extending base-change cohomology to the target ring gives its canonical cohomology map. -/
def cohomologyMap (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ)
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (α : (derivedExtensionOfScalars ρ).obj K ⟶ K') (i : ℤ) :
    (ModuleCat.extendScalars σ).obj (homologyModule (R := R) (R' := R') K i) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A') i).obj K' :=
  ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _).symm
    (tensorHomologyMap σ ρ hleft K K' α i)

/-- On a pure tensor, the cohomology map multiplies the cohomology comparison by the
specified target scalar. -/
theorem cohomologyMap_tmul (σ : (A ⊗[R] R') →+* A') (ρ : A →+* A')
    (hleft : σ.comp Algebra.TensorProduct.includeLeftRingHom = ρ)
    (K : DerivedCategory (ModuleCat.{u} A)) (K' : DerivedCategory (ModuleCat.{u} A'))
    (α : (derivedExtensionOfScalars ρ).obj K ⟶ K') (i : ℤ) (a' : A')
    (m : homologyModule (R := R) (R' := R') K i) :
    cohomologyMap σ ρ hleft K K' α i
        (-- Local instance justification (noncanonical choice): the specified target ring map
         -- determines the scalar action in this pure tensor.
         let _ := σ.toAlgebra
         a' ⊗ₜ[A ⊗[R] R'] m) =
      a' • homologyMap σ ρ hleft K K' α i m := by
  letI := σ.toAlgebra
  rfl

end CategoryTheory.ModuleCat.DerivedBaseChange

end
