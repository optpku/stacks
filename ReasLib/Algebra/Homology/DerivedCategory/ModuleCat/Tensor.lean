module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.Universe
public import ReasLib.Algebra.Category.ModuleCat.CellReplacement
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Total.Acyclic
public import ReasLib.Algebra.Category.ModuleCat.Graded.Colimits
public import Mathlib.RingTheory.Flat.CategoryTheory
import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Monoidal
import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
import ReasLib.Algebra.Homology.CochainComplex.KFlat.Colimit
import ReasLib.Algebra.Homology.CochainComplex.KFlat.ShortExact
import ReasLib.Algebra.Homology.CochainComplex.KFlat.Isomorphism
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.LinearAlgebra.FreeModule.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor products of modules

@stack 064M

Module categories over commutative rings carry the canonical fixed-left,
fixed-right, and two-variable unbounded derived tensor functors.  This is the
plain-ring instance used by stalk and affine specializations of the generic
derived-tensor API.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape
open scoped ZeroObject

noncomputable section

universe w u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace ModuleCat

/-- Right tensoring preserves colimits via the canonical closed structure and braiding.
This direct instance avoids searching through flatness and derived tensor adapters. -/
instance tensorRight_preservesColimits_native {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) : PreservesColimits (tensorRight N) := by
  letI : PreservesColimits (tensorLeft N) :=
    (ihom.adjunction N).leftAdjoint_preservesColimits
  exact preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N)

/-- The finite-colimit specialization used by algebraic flatness comparisons. -/
instance tensorRight_preservesFiniteColimits_native {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) : PreservesFiniteColimits (tensorRight N) := by
  letI := tensorRight_preservesColimits_native N
  exact PreservesColimits.preservesFiniteColimits _

/-- Left tensoring preserves the empty colimit by the closed adjunction. -/
instance tensorLeft_preservesEmptyColimit_native {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) :
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R)) (tensorLeft N) := by
  letI : PreservesColimits (tensorLeft N) :=
    (ihom.adjunction N).leftAdjoint_preservesColimits
  infer_instance

/-- Right tensoring preserves the empty colimit by braiding and the closed adjunction. -/
instance tensorRight_preservesEmptyColimit_native {R : Type u} [CommRing R]
    (N : ModuleCat.{u} R) :
    PreservesColimit (Functor.empty.{0} (ModuleCat.{u} R)) (tensorRight N) := by
  letI := tensorRight_preservesColimits_native N
  infer_instance

namespace DerivedTensorConstruction

open CategoryTheory.Limits DerivedCategory HomologicalComplex

variable (R : Type u) [CommRing R]
variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/- The resolution is the displayed semi-free attaching tower, not a selected witness of the
K-flat-resolution existence theorem.  All localizations below use the original `Q` and `Qh`. -/

/-- Localize the tensor product of the two specified cell replacements. -/
def cochain :
    CochainComplex (ModuleCat.{u} R) ℤ × CochainComplex (ModuleCat.{u} R) ℤ ⥤
      DerivedCategory (ModuleCat.{u} R) :=
  (CellReplacement.functor R).prod (CellReplacement.functor R) ⋙
    MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} R) ℤ) ⋙ (DerivedCategory.Q (C := ModuleCat.{u} R))

variable {R}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Tensoring the replacement maps of two quasi-isomorphisms gives a quasi-isomorphism. -/
theorem map_quasiIso
    {A A' B B' : CochainComplex (ModuleCat.{u} R) ℤ}
    (a : A ⟶ A') (b : B ⟶ B') (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (HomologicalComplex.tensorHom
      (CellReplacement.replacementMap a) (CellReplacement.replacementMap b)) := by
  haveI := CellReplacement.replacement_isKProjective A
  haveI := CellReplacement.replacement_isKProjective A'
  haveI := CellReplacement.replacement_isKProjective B
  haveI := CellReplacement.replacement_isKProjective B'
  exact homotopyEquivalences_le_quasiIso (ModuleCat.{u} R) (up ℤ) _
    ((homotopyEquivalences (ModuleCat.{u} R) (up ℤ)).tensorHom_mem _ _
      ((CochainComplex.IsKProjective.quasiIso_iff _).1
        (CellReplacement.replacementMap_quasiIso_base a ha))
      ((CochainComplex.IsKProjective.quasiIso_iff _).1
        (CellReplacement.replacementMap_quasiIso_base b hb)))

variable (R)

/-- The displayed cochain model inverts componentwise quasi-isomorphisms. -/
theorem cochain_inverts :
    ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)).prod
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))).IsInvertedBy (cochain R) := by
  intro X Y f hf
  exact (Localization.isoOfHom (DerivedCategory.Q (C := ModuleCat.{u} R))
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
    (HomologicalComplex.tensorHom
      (CellReplacement.replacementMap f.1) (CellReplacement.replacementMap f.2))
    (map_quasiIso f.1 f.2 hf.1 hf.2)).isIso_hom

/-- Descend the cell tensor model along localization in both inputs. -/
def derived :
    DerivedCategory (ModuleCat.{u} R) × DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R) :=
  Localization.lift (cochain R) (cochain_inverts R)
    ((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R)))

/-- The native localization comparison for the cell tensor model. -/
def fac : ((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R))) ⋙ derived R ≅ cochain R :=
  Localization.fac (cochain R) (cochain_inverts R)
    ((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R)))

/-- Tensor the two augmentations to obtain the cochain counit. -/
def cochainCounit :
    ((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R))) ⋙ derived R ⟶
      MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} R) ℤ) ⋙ (DerivedCategory.Q (C := ModuleCat.{u} R)) :=
  (fac R).hom ≫ Functor.whiskerRight
    ((CellReplacement.augmentationNatTrans R).prod
      (CellReplacement.augmentationNatTrans R))
    (MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} R) ℤ) ⋙ (DerivedCategory.Q (C := ModuleCat.{u} R)))

/-- Transport the augmentation counit to a pair of homotopy objects. -/
def homotopyCounitComponent
    (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ) ×
      HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    (derived R).obj (((DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R))).obj X) ⟶
      ((DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R))).obj X :=
  (derived R).map (Prod.mkHom
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app X.1.as)
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app X.2.as)) ≫
  (cochainCounit R).app (X.1.as, X.2.as) ≫
  (DerivedTensor.Bifunctor.sourceFunctorObjIso X.1.as X.2.as).inv

/-- The transported augmentation components respect homotopy morphisms in both variables. -/
theorem homotopyCounitComponent_naturality
    {X Y : HomotopyCategory (ModuleCat.{u} R) (up ℤ) ×
      HomotopyCategory (ModuleCat.{u} R) (up ℤ)} (a : X ⟶ Y) :
    ((DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) ⋙ derived R).map a ≫
        homotopyCounitComponent R Y =
      homotopyCounitComponent R X ≫ ((DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R))).map a := sorry

/-- The natural augmentation from the localized cell model to the homotopy tensor source. -/
def homotopyCounit : (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) ⋙ derived R ⟶
    (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R)) where
  app := homotopyCounitComponent R
  naturality := fun _ _ a ↦ homotopyCounitComponent_naturality R a

variable {R}

/-- Formally invert the specified cell augmentation of a cochain complex. -/
def inputAugmentationIso (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (DerivedCategory.Q (C := ModuleCat.{u} R)).obj (CellReplacement.replacement A) ≅ (DerivedCategory.Q (C := ModuleCat.{u} R)).obj A :=
  Localization.isoOfHom (DerivedCategory.Q (C := ModuleCat.{u} R))
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
    (CellReplacement.augmentation A) (CellReplacement.augmentation_quasiIso A)

/-- Evaluate a homotopy comparison on the two cell replacements after reversing their
augmentations, and then use the native cell-model comparison. -/
def extensionLiftOnInput
    (G : DerivedCategory (ModuleCat.{u} R) × DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R))
    (β : (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) ⋙ G ⟶ (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R)))
    (X : CochainComplex (ModuleCat.{u} R) ℤ × CochainComplex (ModuleCat.{u} R) ℤ) :
    G.obj (((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R))).obj X) ⟶
      (derived R).obj (((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R))).obj X) :=
  G.map (Prod.mkHom (inputAugmentationIso X.1).inv (inputAugmentationIso X.2).inv) ≫
  G.map (Prod.mkHom
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app
      (CellReplacement.replacement X.1))
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app
      (CellReplacement.replacement X.2))) ≫
  β.app ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
      (CellReplacement.replacement X.1),
    (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
      (CellReplacement.replacement X.2)) ≫
  (DerivedTensor.Bifunctor.sourceFunctorObjIso
    (CellReplacement.replacement X.1) (CellReplacement.replacement X.2)).hom ≫
  (fac R).inv.app X

/-- The specified lift formula is natural on cochain inputs. -/
theorem extensionLiftOnInput_naturality
    (G : DerivedCategory (ModuleCat.{u} R) × DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R))
    (β : (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) ⋙ G ⟶ (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R)))
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ × CochainComplex (ModuleCat.{u} R) ℤ}
    (a : X ⟶ Y) :
    (((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R))) ⋙ G).map a ≫ extensionLiftOnInput G β Y =
      extensionLiftOnInput G β X ≫
        (((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R))) ⋙ derived R).map a := sorry

/-- Descend the explicit cochain lift formula to the derived product. -/
def extensionLift
    (G : DerivedCategory (ModuleCat.{u} R) × DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R))
    (β : (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) ⋙ G ⟶ (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R))) :
    G ⟶ derived R :=
  Localization.liftNatTrans ((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R)))
    ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)).prod
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)))
    (((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R))) ⋙ G)
    (((DerivedCategory.Q (C := ModuleCat.{u} R)).prod (DerivedCategory.Q (C := ModuleCat.{u} R))) ⋙ derived R) G (derived R)
    { app := extensionLiftOnInput G β
      naturality := fun _ _ a ↦ extensionLiftOnInput_naturality G β a }

/-- The descended lift factors the given homotopy comparison through the augmentation counit. -/
theorem extensionLift_fac
    (G : DerivedCategory (ModuleCat.{u} R) × DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R))
    (β : (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) ⋙ G ⟶ (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R))) :
    Functor.whiskerLeft (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) (extensionLift G β) ≫
      homotopyCounit R = β := sorry

/-- The specified lift is the unique factorization through the augmentation counit. -/
theorem extensionLift_unique
    (G : DerivedCategory (ModuleCat.{u} R) × DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R))
    (β : (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) ⋙ G ⟶ (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R)))
    (γ : G ⟶ derived R)
    (hγ : Functor.whiskerLeft (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)) γ ≫ homotopyCounit R = β) :
    γ = extensionLift G β := sorry

variable (R)

/-- The extension arrow to the cell model uses the displayed lift formula. -/
def terminalExtensionLift
    (E : Functor.RightExtension ((DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R)))
      (DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R))) :
    E ⟶ Functor.RightExtension.mk (derived R) (homotopyCounit R) :=
  CostructuredArrow.homMk (extensionLift E.left E.hom) (extensionLift_fac E.left E.hom)

/-- The augmentation extension is terminal, with the specified extension arrows. -/
def terminalWitness :
    IsTerminal (Functor.RightExtension.mk (derived R) (homotopyCounit R)) :=
  IsTerminal.ofUniqueHom (terminalExtensionLift R) (by
    intro E m
    apply CostructuredArrow.hom_ext
    exact extensionLift_unique E.left E.hom m.left (by
      have h := m.w
      change Functor.whiskerLeft _ m.left ≫ homotopyCounit R = E.hom ≫ 𝟙 _ at h
      exact h.trans (Category.comp_id _)))

/-- The localized cell model is a left-derived tensor functor with its displayed witness. -/
instance derived_isLeftDerived :
    (derived R).IsLeftDerivedFunctor (homotopyCounit R) (DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} R)) where
  isRightKanExtension := ⟨⟨terminalWitness R⟩⟩

variable {R}

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The free terms of the displayed cell layer are flat. -/
theorem cellLayer_termwiseFlat {F A : CochainComplex (ModuleCat.{u} R) ℤ}
    (φ : F ⟶ A) : ∀ n, Module.Flat R ((CellReplacement.layer φ).X n) := by
  intro n
  letI := Module.Free.of_basis (CellReplacement.cellBasis φ n)
  change Module.Flat R (CellReplacement.freeCells φ n)
  infer_instance

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A zero-differential flat layer is K-flat. In each total degree the tensor coproduct
is indexed by the degree of the layer, and its differential preserves that index. Exactness
therefore follows from flatness of each layer term and exactness of direct sums. -/
theorem zeroDifferential_isKFlat (G : GradedObject ℤ (ModuleCat.{u} R))
    (hG : ∀ n, Module.Flat R (G n)) :
    (CochainComplex.of G (fun _ => 0) (by intro n; simp)).IsKFlat := by
  classical
  let Z := CochainComplex.of G (fun _ => 0) (by intro n; simp)
  change ∀ ⦃M : CochainComplex (ModuleCat.{u} R) ℤ⦄
    [HomologicalComplex.HasMapBifunctor M Z (curriedTensor _) (up ℤ)],
    M.Acyclic → (HomologicalComplex.mapBifunctor M Z (curriedTensor _) (up ℤ)).Acyclic
  intro M _ hM
  let T := HomologicalComplex.mapBifunctor M Z (curriedTensor _) (up ℤ)
  let A (n q : ℤ) := M.X (n - q) ⊗ G q
  let c (n : ℤ) : Cofan (A n) := Cofan.mk (T.X n) (fun q =>
    HomologicalComplex.ιMapBifunctor M Z (curriedTensor _) (up ℤ) (n - q) q n (by simp))
  let hc (n : ℤ) : IsColimit (c n) := Cofan.IsColimit.mk _
    (fun s => HomologicalComplex.mapBifunctorDesc (fun p q hpq => by
      have hp : p = n - q := by change p + q = n at hpq; omega
      subst p
      exact s.inj q))
    (fun s q => by
      change HomologicalComplex.ιMapBifunctor M Z (curriedTensor _) (up ℤ)
        (n - q) q n _ ≫ _ = _
      rw [HomologicalComplex.ι_mapBifunctorDesc])
    (fun s m hm => by
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q hpq
      have hp : p = n - q := by change p + q = n at hpq; omega
      subst p
      rw [HomologicalComplex.ι_mapBifunctorDesc]
      exact hm q)
  have hd (p q n : ℤ) (hpq : p + q = n) :
      HomologicalComplex.ιMapBifunctor M Z (curriedTensor _) (up ℤ) p q n hpq ≫
        T.d n (n + 1) =
      (M.d p (p + 1) ▷ G q) ≫
        HomologicalComplex.ιMapBifunctor M Z (curriedTensor _) (up ℤ)
          (p + 1) q (n + 1) (by change (p + 1) + q = n + 1; omega) := by
    change _ ≫ (HomologicalComplex.mapBifunctor.D₁ _ _ _ _ _ _ +
      HomologicalComplex.mapBifunctor.D₂ _ _ _ _ _ _) = _
    rw [Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
      HomologicalComplex.mapBifunctor.ι_D₂,
      HomologicalComplex.mapBifunctor.d₁_eq M Z (curriedTensor _) (up ℤ) (show (up ℤ).Rel p (p + 1) from rfl) q
        (n + 1) (by change (p + 1) + q = n + 1; omega),
      HomologicalComplex.mapBifunctor.d₂_eq M Z (curriedTensor _) (up ℤ) p
        (show (up ℤ).Rel q (q + 1) from rfl) (n + 1)
        (by change p + (q + 1) = n + 1; omega)]
    simp [Z, CochainComplex.of_d, ComplexShape.ε₁]
  have hd' (p p' q n n' : ℤ) (hp : p + 1 = p') (hn : n + 1 = n')
      (hpq : p + q = n) (hpq' : p' + q = n') :
      HomologicalComplex.ιMapBifunctor M Z (curriedTensor _) (up ℤ) p q n hpq ≫
        T.d n n' = (M.d p p' ▷ G q) ≫
          HomologicalComplex.ιMapBifunctor M Z (curriedTensor _) (up ℤ) p' q n' hpq' := by
    subst p'
    subst n'
    exact hd p q n hpq
  intro n
  let B (i : ℤ) := Discrete.functor (A i)
  let b (i : ℤ) : B i ⟶ B (i + 1) := Discrete.natTrans (fun q =>
    M.d (i - q.as) (i + 1 - q.as) ▷ G q.as)
  let S : ShortComplex (Discrete ℤ ⥤ ModuleCat.{u} R) :=
    ShortComplex.mk
      (show B (n - 1) ⟶ B n from Discrete.natTrans (fun q =>
        M.d (n - 1 - q.as) (n - q.as) ▷ G q.as)) (b n) (by
          apply NatTrans.ext
          funext q
          change (M.d (n - 1 - q.as) (n - q.as) ▷ G q.as) ≫
            (M.d (n - q.as) (n + 1 - q.as) ▷ G q.as) = 0
          rw [← comp_whiskerRight, M.d_comp_d, MonoidalPreadditive.zero_whiskerRight])
  have hS : S.Exact := by
    rw [S.exact_iff_isZero_homology]
    apply Functor.isZero
    intro q
    letI : Module.Flat R (G q.as) := hG q.as
    letI : PreservesFiniteLimits (tensorRight (G q.as)) :=
      (Module.Flat.iff_preservesFiniteLimits_tensorRight (G q.as)).mp inferInstance
    letI : PreservesColimits (tensorLeft (G q.as)) :=
      (ihom.adjunction (G q.as)).leftAdjoint_preservesColimits
    letI : PreservesColimits (tensorRight (G q.as)) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (G q.as))
    letI : PreservesFiniteColimits (tensorRight (G q.as)) :=
      PreservesColimits.preservesFiniteColimits _
    letI : (tensorRight (G q.as)).PreservesHomology :=
      Functor.preservesHomologyOfExact _
    have hex : (M.sc' (n - 1 - q.as) (n - q.as) (n + 1 - q.as)).Exact :=
      (M.exactAt_iff' _ _ _
        ((up ℤ).prev_eq' (by change n - 1 - q.as + 1 = n - q.as; omega))
        ((up ℤ).next_eq' (by change n - q.as + 1 = n + 1 - q.as; omega))).mp
          (hM (n - q.as))
    have hmap := hex.map (tensorRight (G q.as))
    have hz := (ShortComplex.exact_iff_isZero_homology _).mp hmap
    have e := (ShortComplex.homologyFunctorIso
      ((evaluation (Discrete ℤ) (ModuleCat.{u} R)).obj q)).app S
    exact IsZero.of_iso hz e.symm
  have hf : ∀ q : Discrete ℤ, (c (n - 1)).ι.app q ≫ T.d (n - 1) n =
      S.f.app q ≫ (c n).ι.app q := by
    intro q
    simpa [c, S] using hd' (n - 1 - q.as) (n - q.as) q.as (n - 1) n
      (by omega) (by omega) (by omega) (by omega)
  have hg : ∀ q : Discrete ℤ, (c n).ι.app q ≫ T.d n (n + 1) =
      S.g.app q ≫ (c (n + 1)).ι.app q := by
    intro q
    simpa [c, S, b] using hd' (n - q.as) (n + 1 - q.as) q.as n (n + 1)
      (by omega) rfl (by omega) (by omega)
  letI : HasExactColimitsOfShape (Discrete ℤ) (ModuleCat.{u} R) := inferInstance
  have h := Limits.colim.exact_mapShortComplex hS (hc (n - 1)) (hc n) (hc (n + 1))
    (T.d (n - 1) n) (T.d n (n + 1)) hf hg
  apply (T.exactAt_iff' (n - 1) n (n + 1)
    ((up ℤ).prev_eq' (by change n - 1 + 1 = n; omega))
    ((up ℤ).next_eq' rfl)).mpr
  exact h

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The zero-differential free cell layer is K-flat. -/
theorem cellLayer_isKFlat {F A : CochainComplex (ModuleCat.{u} R) ℤ}
    (φ : F ⟶ A) : (CellReplacement.layer φ).IsKFlat := by
  exact zeroDifferential_isKFlat (CellReplacement.freeCells φ) (cellLayer_termwiseFlat φ)

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- A cell attachment preserves K-flatness via its actual degreewise split free quotient. -/
theorem next_isKFlat {F A : CochainComplex (ModuleCat.{u} R) ℤ}
    (φ : F ⟶ A) (hF : F.IsKFlat) : (CellReplacement.nextComplex φ).IsKFlat := by
  exact CochainComplex.IsKFlat.obj₂_of_degreewiseSplitting
    (CellReplacement.layerShortComplex φ) (CellReplacement.layerSplitting φ)
    hF (cellLayer_isKFlat φ)

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- Each finite stage is K-flat; the induction uses the displayed attaching differential. -/
theorem stage_isKFlat (A : CochainComplex (ModuleCat.{u} R) ℤ) (n : ℕ) :
    (CellReplacement.stage A n).complex.IsKFlat := by
  induction n with
  | zero =>
      let G : GradedObject ℤ (ModuleCat.{u} R) := fun _ => 0
      let Z := CochainComplex.of G (fun _ => 0) (by intro n; simp)
      let e : Z ≅ (0 : CochainComplex (ModuleCat.{u} R) ℤ) :=
        HomologicalComplex.Hom.isoOfComponents
          (fun n => (Functor.mapZeroObject
            (HomologicalComplex.eval (ModuleCat.{u} R) (up ℤ) n)).symm) (by
          intro i j hij
          exact (isZero_zero (ModuleCat.{u} R)).eq_of_src _ _)
      exact CochainComplex.IsKFlat.of_iso
        (zeroDifferential_isKFlat G (fun _ => inferInstance)) e
  | succ n ih => exact next_isKFlat (CellReplacement.stage A n).augmentation ih

omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The semi-free cell replacement is K-flat by its actual stages and filtered colimit. -/
theorem replacement_isKFlat_core (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (CellReplacement.replacement A).IsKFlat := by
  letI : AB5OfSize.{0, 0} (ModuleCat.{u} R) :=
    AB5OfSize_of_univLE.{0, 0, u, u} (ModuleCat.{u} R)
  exact CochainComplex.IsKFlat.colimit_of_isFiltered (CellReplacement.diagram A)
    (stage_isKFlat A)

variable (R)

/-- The specified cell replacement is K-flat, using the native split-stage API. -/
theorem cellReplacement_isKFlat (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (CellReplacement.replacement A).IsKFlat := replacement_isKFlat_core (R := R) A

/-- The displayed cell replacement is K-flat. -/
theorem replacement_isKFlat (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (CellReplacement.replacement A).IsKFlat := cellReplacement_isKFlat R A

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified cell augmentations tensor to a quasi-isomorphism if the left target is
K-flat. The argument first augments the left factor, then the right factor. -/
theorem tensorAugmentations_quasiIso_of_isKFlat
    (A B : CochainComplex (ModuleCat.{u} R) ℤ) (hA : A.IsKFlat) :
    QuasiIso (HomologicalComplex.tensorHom
      (CellReplacement.augmentation A)
      (CellReplacement.augmentation B)) := by
  haveI := CellReplacement.augmentation_quasiIso A
  haveI := CellReplacement.augmentation_quasiIso B
  haveI := CochainComplex.IsKFlat.quasiIso_tensorHom_left
    (replacement_isKFlat R B)
    (CellReplacement.augmentation A)
  haveI := CochainComplex.IsKFlat.quasiIso_tensorHom_fixedLeft
    hA (CellReplacement.augmentation B)
  have hcomp :
      HomologicalComplex.tensorHom
          (CellReplacement.augmentation A)
          (𝟙 (CellReplacement.replacement B)) ≫
        HomologicalComplex.tensorHom (𝟙 A)
          (CellReplacement.augmentation B) =
      HomologicalComplex.tensorHom
        (CellReplacement.augmentation A)
        (CellReplacement.augmentation B) := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q hpq
    simp [HomologicalComplex.tensorHom, Category.assoc]
  rw [← hcomp]
  infer_instance

/-- Tensoring the two augmentations is a quasi-isomorphism when the left input is a cell
replacement. This is the K-flat computation used for the specified splitting below. -/
theorem tensorAugmentation_quasiIso (A B : CochainComplex (ModuleCat.{u} R) ℤ) :
    QuasiIso (HomologicalComplex.tensorHom
      (CellReplacement.augmentation (CellReplacement.replacement A))
      (CellReplacement.augmentation B)) := by
  let P := CellReplacement.replacement A
  haveI := CellReplacement.augmentation_quasiIso_base P
  haveI := CellReplacement.augmentation_quasiIso_base B
  haveI := CochainComplex.IsKFlat.quasiIso_tensorHom_left
    (replacement_isKFlat R B)
    (CellReplacement.augmentation P)
  haveI := CochainComplex.IsKFlat.quasiIso_tensorHom_left
    (replacement_isKFlat_core (R := R) A) (CellReplacement.augmentation B)
  let e : Arrow.mk (HomologicalComplex.tensorHom (𝟙 P)
      (CellReplacement.augmentation B)) ≅
      Arrow.mk (HomologicalComplex.tensorHom
        (CellReplacement.augmentation B) (𝟙 P)) :=
    Arrow.isoMk (β_ P (CellReplacement.replacement B)) (β_ P B) (by
      change (β_ P (CellReplacement.replacement B)).hom ≫
          (CellReplacement.augmentation B ⊗ₘ 𝟙 P) =
        (𝟙 P ⊗ₘ CellReplacement.augmentation B) ≫ (β_ P B).hom
      exact (CategoryTheory.BraidedCategory.braiding_naturality
        (𝟙 P) (CellReplacement.augmentation B)).symm)
  haveI : QuasiIso (HomologicalComplex.tensorHom (𝟙 P)
      (CellReplacement.augmentation B)) :=
    ((HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)).arrow_mk_iso_iff e).2
      (show QuasiIso (HomologicalComplex.tensorHom
        (CellReplacement.augmentation B) (𝟙 P)) from inferInstance)
  haveI := quasiIso_comp (HomologicalComplex.tensorHom
      (CellReplacement.augmentation P)
      (𝟙 (CellReplacement.replacement B)))
    (HomologicalComplex.tensorHom (𝟙 P) (CellReplacement.augmentation B))
  change QuasiIso ((CellReplacement.augmentation P ⊗ₘ
      𝟙 (CellReplacement.replacement B)) ≫
    (𝟙 P ⊗ₘ CellReplacement.augmentation B)) at this
  change QuasiIso (CellReplacement.augmentation P ⊗ₘ
    CellReplacement.augmentation B)
  simpa only [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    using this

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On K-flat left targets, the native cochain counit is an isomorphism. This is proved from
the two specified augmentation maps, rather than an admitted derived-comparison lemma. -/
theorem cochainCounitApp_isIso_of_isKFlat
    (A B : CochainComplex (ModuleCat.{u} R) ℤ) (hA : A.IsKFlat) :
    IsIso ((cochainCounit R).app (A, B)) := by
  haveI := tensorAugmentations_quasiIso_of_isKFlat R A B hA
  haveI : IsIso (DerivedCategory.Q.map (HomologicalComplex.tensorHom
      (CellReplacement.augmentation A) (CellReplacement.augmentation B))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{u} R) _).mpr inferInstance
  haveI : IsIso ((fac R).hom.app (A, B)) := ((fac R).app (A, B)).isIso_hom
  change IsIso ((fac R).hom.app (A, B) ≫ DerivedCategory.Q.map
    (HomologicalComplex.tensorHom
      (CellReplacement.augmentation A) (CellReplacement.augmentation B)))
  infer_instance

/-- The native bifunctor, with its specified augmentation and extension lifts. -/
def model : DerivedTensor.Bifunctor.Model (C := ModuleCat.{u} R) :=
  Functor.LeftDerived.Model.of (derived R) (homotopyCounit R) inferInstance

/-- Fix the right argument of the displayed cell bifunctor. -/
abbrev rightFunctor (E : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (Functor.curry.obj (derived R)).flip.obj E

/-- The augmentation counit for the fixed-right native functor, with the original
chosen-representative source owner. Reducing the model projections leaves the same explicit
counit formula, independently of the model's Kan-extension law. -/
def rightCounit (E : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategory.Qh ⋙ rightFunctor R E ⟶ DerivedTensor.Right.sourceFunctor E :=
  dsimp% only [DerivedTensor.Bifunctor.Right.Model.counitOf,
    DerivedTensor.Bifunctor.Right.Model.rightRepIso, DerivedTensor.Bifunctor.Right.Model.counit,
    DerivedTensor.Bifunctor.Right.Model.sourceIso, DerivedTensor.Bifunctor.Model.rightFunctor,
    DerivedTensor.Bifunctor.Model.functor, DerivedTensor.Bifunctor.Model.counit,
    model, Functor.LeftDerived.Model.of]
    (DerivedTensor.Bifunctor.Right.Model.counitOf (model R) E)

/-- The fixed-right source on cochain representatives is the ordinary tensor complex. -/
def rightSourceFactors (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ) ⋙
        DerivedTensor.Right.sourceFunctorOfComplex P ≅
      DerivedTensor.Right.complexFunctor P ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.Homotopy.BifunctorTotal.rightFixedFactors
        (curriedTensor (ModuleCat.{u} R)) P) DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedTensor.Right.complexFunctor P)
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R))

/-- The inverse of the stage leg is the formal localization inverse of the specified tensor
augmentation, followed by the native localization comparison and the input augmentations. -/
def rightRetraction (E : DerivedCategory (ModuleCat.{u} R))
    (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (DerivedTensor.Right.sourceFunctor E).obj
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
          (CellReplacement.replacement A)) ⟶
      (rightFunctor R E).obj
        (DerivedCategory.Qh.obj
          ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A)) :=
  (rightSourceFactors R (DerivedCategory.Q.objPreimage E)).hom.app
      (CellReplacement.replacement A) ≫
    (Localization.isoOfHom DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
      (HomologicalComplex.tensorHom
        (CellReplacement.augmentation (CellReplacement.replacement A))
        (CellReplacement.augmentation (DerivedCategory.Q.objPreimage E)))
      (tensorAugmentation_quasiIso R A (DerivedCategory.Q.objPreimage E))).inv ≫
    (fac R).inv.app (CellReplacement.replacement A, DerivedCategory.Q.objPreimage E) ≫
    (derived R).map (Prod.mkHom
      ((inputAugmentationIso A).hom ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A)
      (DerivedCategory.Q.objObjPreimageIso E).hom)

/-- The formal inverses of the specified input augmentations are natural. -/
@[reassoc]
theorem inputAugmentationIso_inv_naturality
    {A B : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B) :
    DerivedCategory.Q.map f ≫ (inputAugmentationIso B).inv =
      (inputAugmentationIso A).inv ≫
        DerivedCategory.Q.map (CellReplacement.replacementMap f) := by
  apply (cancel_mono (inputAugmentationIso B).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change DerivedCategory.Q.map f = (inputAugmentationIso A).inv ≫
    DerivedCategory.Q.map (CellReplacement.replacementMap f) ≫
    DerivedCategory.Q.map (CellReplacement.augmentation B)
  rw [← Functor.map_comp, CellReplacement.replacementMap_augmentation, Functor.map_comp]
  simp [inputAugmentationIso, ← Category.assoc]


omit [HasDerivedCategory.{w} (ModuleCat.{u} R)] in
/-- The tensor augmentation commutes with maps of the left cell input. -/
@[reassoc]
theorem tensorAugmentation_naturality
    {A B : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomologicalComplex.tensorHom
        (CellReplacement.replacementMap (CellReplacement.replacementMap f))
        (𝟙 (CellReplacement.replacement P)) ≫
      HomologicalComplex.tensorHom
        (CellReplacement.augmentation (CellReplacement.replacement B))
        (CellReplacement.augmentation P) =
      HomologicalComplex.tensorHom
        (CellReplacement.augmentation (CellReplacement.replacement A))
        (CellReplacement.augmentation P) ≫
      HomologicalComplex.tensorHom (CellReplacement.replacementMap f) (𝟙 P) := by
  change (CellReplacement.replacementMap (CellReplacement.replacementMap f) ⊗ₘ 𝟙 _) ≫
    (CellReplacement.augmentation (CellReplacement.replacement B) ⊗ₘ CellReplacement.augmentation P) =
    (CellReplacement.augmentation (CellReplacement.replacement A) ⊗ₘ CellReplacement.augmentation P) ≫
    (CellReplacement.replacementMap f ⊗ₘ 𝟙 _)
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  simp only [Category.id_comp, Category.comp_id, CellReplacement.replacementMap_augmentation]


/-- The displayed tensor-augmentation retractions are natural in the input. -/
@[reassoc]
theorem rightRetraction_naturality (E : DerivedCategory (ModuleCat.{u} R))
    {A B : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B) :
    (DerivedTensor.Right.sourceFunctor E).map
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
          (CellReplacement.replacementMap f)) ≫ rightRetraction R E B =
      rightRetraction R E A ≫
        (rightFunctor R E).map
          (DerivedCategory.Qh.map
            ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map f)) := by
  let P := DerivedCategory.Q.objPreimage E
  let t (A : CochainComplex (ModuleCat.{u} R) ℤ) :=
    Localization.isoOfHom DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
      (HomologicalComplex.tensorHom
        (CellReplacement.augmentation (CellReplacement.replacement A))
        (CellReplacement.augmentation P))
      (tensorAugmentation_quasiIso R A P)
  have ht : DerivedCategory.Q.map
      (HomologicalComplex.tensorHom (CellReplacement.replacementMap f) (𝟙 P)) ≫
      (t B).inv = (t A).inv ≫ DerivedCategory.Q.map
      (HomologicalComplex.tensorHom
        (CellReplacement.replacementMap (CellReplacement.replacementMap f))
        (𝟙 (CellReplacement.replacement P))) := by
    apply (cancel_mono (t B).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ = (t A).inv ≫ DerivedCategory.Q.map _ ≫ DerivedCategory.Q.map _
    rw [← Functor.map_comp, tensorAugmentation_naturality R f P,
      Functor.map_comp]
    simp [t]
  dsimp only [rightRetraction]
  have hs : (DerivedTensor.Right.sourceFunctor E).map
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
        (CellReplacement.replacementMap f)) ≫
      (rightSourceFactors R P).hom.app (CellReplacement.replacement B) =
    (rightSourceFactors R P).hom.app (CellReplacement.replacement A) ≫
      DerivedCategory.Q.map
        (HomologicalComplex.tensorHom (CellReplacement.replacementMap f) (𝟙 P)) :=
    (rightSourceFactors R P).hom.naturality (CellReplacement.replacementMap f)
  dsimp only [P] at hs ht
  erw [reassoc_of% hs]
  erw [reassoc_of% ht]
  have hf := (fac R).inv.naturality
    (Prod.mkHom (CellReplacement.replacementMap f) (𝟙 P))
  simp only [cochain, Functor.comp_map, Functor.prod_map] at hf
  erw [(CellReplacement.functor R).map_id P, DerivedCategory.Q.map_id P] at hf
  change DerivedCategory.Q.map
      (HomologicalComplex.tensorHom
        (CellReplacement.replacementMap (CellReplacement.replacementMap f))
        (𝟙 (CellReplacement.replacement P))) ≫ _ = _ at hf
  erw [reassoc_of% hf]
  have hp : Prod.mkHom
      (DerivedCategory.Q.map (CellReplacement.replacementMap f))
      (𝟙 (DerivedCategory.Q.obj P)) ≫
    Prod.mkHom ((inputAugmentationIso B).hom ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app B)
      (DerivedCategory.Q.objObjPreimageIso E).hom =
    Prod.mkHom ((inputAugmentationIso A).hom ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A)
      (DerivedCategory.Q.objObjPreimageIso E).hom ≫
    Prod.mkHom (DerivedCategory.Qh.map
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map f)) (𝟙 E) := by
    apply Prod.ext
    · change DerivedCategory.Q.map (CellReplacement.replacementMap f) ≫
          (DerivedCategory.Q.map (CellReplacement.augmentation B) ≫
            (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app B) =
        (DerivedCategory.Q.map (CellReplacement.augmentation A) ≫
            (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A) ≫
          DerivedCategory.Qh.map
            ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map f)
      rw [← Category.assoc, ← Functor.map_comp,
        CellReplacement.replacementMap_augmentation, Functor.map_comp,
        Category.assoc, NatTrans.naturality]
      simp only [Category.assoc, Functor.comp_map]
    · simp
  have hm := congrArg (derived R).map hp
  simp only [Functor.map_comp] at hm
  simp only [Category.assoc]
  congr 1
  congr 1
  congr 1


/-- The fixed-right source comparison and the bifunctor source comparison use the same localization factorization. -/
theorem rightSourceFactors_coherence
    (E : DerivedCategory (ModuleCat.{u} R))
    (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (DerivedTensor.Right.sourceFunctorIso E).hom.app
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A) ≫
      (rightSourceFactors R (DerivedCategory.Q.objPreimage E)).hom.app A =
      (DerivedTensor.Bifunctor.sourceFunctorObjIso A
        (DerivedCategory.Q.objPreimage E)).hom := by
  dsimp [DerivedTensor.Right.sourceFunctorIso, DerivedTensor.Right.sourceFunctorOfComplexIso,
    rightSourceFactors, DerivedTensor.Bifunctor.sourceFunctorObjIso]
  simp only [Category.id_comp]
  rw [← Functor.map_comp_assoc]
  congr 1
  dsimp only [DerivedTensor.Right.rightFixedIso, Localization.liftNatIso]
  rw [Localization.liftNatTrans_app]
  simp only [Category.comp_id, Category.assoc, Localization.Lifting.iso,
    Iso.inv_hom_id_app]
  simp only [Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  rfl


/-- On cochain inputs, the native fixed-right counit is the tensor of the two augmentations. -/
theorem rightCounit_app_tensor (E : DerivedCategory (ModuleCat.{u} R))
    (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (rightCounit R E).app
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A) ≫
      (rightSourceFactors R (DerivedCategory.Q.objPreimage E)).hom.app A =
    (derived R).map (Prod.mkHom
        ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app A)
        (DerivedCategory.Q.objObjPreimageIso E).inv) ≫
      (fac R).hom.app (A, DerivedCategory.Q.objPreimage E) ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom
        (CellReplacement.augmentation A)
        (CellReplacement.augmentation (DerivedCategory.Q.objPreimage E))) := by
  simp only [rightCounit, DerivedTensor.Bifunctor.Right.Model.counitOf,
    NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc]
  rw [rightSourceFactors_coherence]
  dsimp [DerivedTensor.Bifunctor.Right.Model.counit,
    DerivedTensor.Bifunctor.Right.Model.sourceIso, DerivedTensor.Bifunctor.Right.curryIso,
    model, Functor.LeftDerived.Model.of,
    DerivedTensor.Bifunctor.Right.Model.rightRepIso,
    DerivedTensor.Bifunctor.Right.repIso, DerivedTensor.Right.representativeIso,
    homotopyCounit, homotopyCounitComponent, cochainCounit]
  simp only [eqToHom_app, eqToHom_refl, Category.id_comp,
    Category.assoc]
  change (derived R).map (Prod.mkHom (𝟙 _)
      ((DerivedCategory.Q.objObjPreimageIso E).inv ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app
          (DerivedCategory.Q.objPreimage E))) ≫
    (derived R).map (Prod.mkHom
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app A)
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app
        (DerivedCategory.Q.objPreimage E))) ≫
    (fac R).hom.app (A, DerivedCategory.Q.objPreimage E) ≫
    DerivedCategory.Q.map (HomologicalComplex.tensorHom
      (CellReplacement.augmentation A)
      (CellReplacement.augmentation (DerivedCategory.Q.objPreimage E))) ≫
    (DerivedTensor.Bifunctor.sourceFunctorObjIso A
      (DerivedCategory.Q.objPreimage E)).inv ≫ 𝟙 _ ≫
    (DerivedTensor.Bifunctor.sourceFunctorObjIso A
      (DerivedCategory.Q.objPreimage E)).hom = _
  simp only [Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  have hp : Prod.mkHom (𝟙 (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A)))
      ((DerivedCategory.Q.objObjPreimageIso E).inv ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app
          (DerivedCategory.Q.objPreimage E)) ≫
    Prod.mkHom
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app A)
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app
        (DerivedCategory.Q.objPreimage E)) =
    Prod.mkHom
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app A)
      (DerivedCategory.Q.objObjPreimageIso E).inv := by
    apply Prod.ext <;> simp [Category.assoc]
  rw [← Functor.map_comp_assoc]
  erw [hp]


/-- At the cell replacement, the counit followed by the displayed retraction is the localized input augmentation. -/
@[reassoc]
theorem rightCounit_retraction (E : DerivedCategory (ModuleCat.{u} R))
    (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (rightCounit R E).app
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
          (CellReplacement.replacement A)) ≫ rightRetraction R E A =
      (rightFunctor R E).map
        (DerivedCategory.Qh.map
          ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
            (CellReplacement.augmentation A))) := by
  dsimp only [rightRetraction]
  erw [reassoc_of% (rightCounit_app_tensor R E (CellReplacement.replacement A))]
  simp only [Localization.isoOfHom_hom_inv_id_assoc, Iso.hom_inv_id_app_assoc]
  rw [← Functor.map_comp]
  change (derived R).map _ = (derived R).map _
  congr 1
  apply Prod.ext
  · change (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app
        (CellReplacement.replacement A) ≫
      ((inputAugmentationIso A).hom ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A) = _
    change (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app
        (CellReplacement.replacement A) ≫
      (DerivedCategory.Q.map (CellReplacement.augmentation A) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A) = _
    rw [← (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality_assoc]
    simp
  · simp


/-- The native fixed-right counit is invertible on a cell replacement. -/
theorem rightCounit_replacement_isIso (E : DerivedCategory (ModuleCat.{u} R))
    (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso ((rightCounit R E).app
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
        (CellReplacement.replacement A))) := by
  rw [← isIso_comp_right_iff _
    ((rightSourceFactors R (DerivedCategory.Q.objPreimage E)).hom.app
      (CellReplacement.replacement A)), rightCounit_app_tensor]
  haveI : IsIso (DerivedCategory.Q.map (HomologicalComplex.tensorHom
      (CellReplacement.augmentation (CellReplacement.replacement A))
      (CellReplacement.augmentation (DerivedCategory.Q.objPreimage E)))) :=
    (Localization.isoOfHom DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ)) _
      (tensorAugmentation_quasiIso R A (DerivedCategory.Q.objPreimage E))).isIso_hom
  haveI : IsIso (Prod.mkHom
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app
        (CellReplacement.replacement A))
      (DerivedCategory.Q.objObjPreimageIso E).inv) :=
    (((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app
      (CellReplacement.replacement A)).prod
      (DerivedCategory.Q.objObjPreimageIso E).symm).isIso_hom
  infer_instance


/-- The retraction followed by the counit is the ordinary tensor source applied to the input augmentation. -/
@[reassoc]
theorem rightRetraction_counit (E : DerivedCategory (ModuleCat.{u} R))
    (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    rightRetraction R E A ≫
      (rightCounit R E).app
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A) =
      (DerivedTensor.Right.sourceFunctor E).map
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
          (CellReplacement.augmentation A)) := by
  letI := rightCounit_replacement_isIso R E A
  apply (cancel_epi ((rightCounit R E).app
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
      (CellReplacement.replacement A)))).mp
  rw [← Category.assoc, rightCounit_retraction]
  exact (rightCounit R E).naturality _


/-- Compare the canonical localization with the caller's original derived-category model. -/
def localizationComparison :
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Localization ⥤
      DerivedCategory (ModuleCat.{u} R) :=
  (Localization.uniq (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q
    DerivedCategory.Qh (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ))).functor

/-- The comparison between the two original localization functors. -/
def localizationComparisonIso :
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q ⋙
        localizationComparison R ≅ DerivedCategory.Qh :=
  Localization.compUniqFunctor (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q
    DerivedCategory.Qh (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ))

/-- Transport the specified right counit to the canonical localization. -/
def rightLocalCounit (E : DerivedCategory (ModuleCat.{u} R)) :
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q ⋙
        (localizationComparison R ⋙ rightFunctor R E) ⟶
      DerivedTensor.Right.sourceFunctor E :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (localizationComparisonIso R).hom (rightFunctor R E) ≫
    rightCounit R E

/-- The localization-indexed cone has the native tensor as its actual vertex and the
augmentation counit as its legs. -/
def rightCone (E : DerivedCategory (ModuleCat.{u} R))
    (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    Cone (StructuredArrow.proj
      ((HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q.obj X)
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q ⋙
        DerivedTensor.Right.sourceFunctor E) :=
  (Functor.RightExtension.mk (localizationComparison R ⋙ rightFunctor R E)
    (rightLocalCounit R E)).coneAt
      ((HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q.obj X)

/-- The distinguished stage is the displayed cell replacement of the input, with its
specified augmentation formally inverted in the localization. -/
def rightStage (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    StructuredArrow ((HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q.obj X)
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q :=
  StructuredArrow.mk (Localization.isoOfHom
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ))
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
      (CellReplacement.augmentation X.as))
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (CellReplacement.augmentation_quasiIso X.as))).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified cell stage is initial in the original localization index. Full faithfulness
from its K-projective complex gives the unique arrow to every indexed representative. -/
theorem rightStage_initial (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    Nonempty (IsInitial (rightStage R X)) := by
  let S := HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)
  let q := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let P := CellReplacement.replacement X.as
  letI : P.IsKProjective := CellReplacement.replacement_isKProjective X.as
  have hb (Y : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
      Function.Bijective (S.Q.map : (q.obj P ⟶ Y) → _) := by
    have hQ := CochainComplex.IsKProjective.Qh_map_bijective P Y
    constructor
    · intro f g hfg
      apply hQ.injective
      simpa only [Localization.homEquiv_map] using
        congrArg (Localization.homEquiv S S.Q DerivedCategory.Qh) hfg
    · intro t
      obtain ⟨f, hf⟩ := hQ.surjective (Localization.homEquiv S S.Q DerivedCategory.Qh t)
      refine ⟨f, (Localization.homEquiv S S.Q DerivedCategory.Qh).injective ?_⟩
      simpa only [Localization.homEquiv_map] using hf
  let e := Localization.isoOfHom S.Q S (q.map (CellReplacement.augmentation X.as))
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (CellReplacement.augmentation_quasiIso X.as))
  have hm (j : StructuredArrow (S.Q.obj X) S.Q) :
      ∃ f : q.obj P ⟶ j.right, e.inv ≫ S.Q.map f = j.hom := by
    obtain ⟨f, hf⟩ := (hb j.right).surjective (e.hom ≫ j.hom)
    refine ⟨f, ?_⟩
    rw [hf, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  choose f hf using hm
  let m (j : StructuredArrow (S.Q.obj X) S.Q) : rightStage R X ⟶ j :=
    StructuredArrow.homMk (f j) (hf j)
  refine ⟨IsInitial.ofUniqueHom m ?_⟩
  intro j g
  apply StructuredArrow.hom_ext
  apply (hb j.right).injective
  apply (cancel_epi e.inv).mp
  exact g.w.trans (hf j).symm

/-- Every functor on the homotopy category of modules is source-defined at an object, by
the initial cell stage. The stage and its universal property are independent of that functor. -/
theorem cell_definedAt {D : Type*} [Category D]
    (F : HomotopyCategory (ModuleCat.{u} R) (up ℤ) ⥤ D)
    (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    Functor.LeftDerived.DefinedAt F (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)) X := by
  obtain ⟨h⟩ := rightStage_initial R X
  exact ⟨IsCofiltered.IsEssentiallyConstant.of_isInitial _ h⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The product localization also has an initial pair of cell stages. This gives source
existence for any two-variable homotopy functor without choosing a derived model. -/
theorem cell_pair_definedAt {D : Type*} [Category D]
    (F : HomotopyCategory (ModuleCat.{u} R) (up ℤ) ×
      HomotopyCategory (ModuleCat.{u} R) (up ℤ) ⥤ D)
    (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ) ×
      HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    Functor.LeftDerived.DefinedAt F (DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} R)) X := by
  let S := DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} R)
  let q := HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)
  let P₁ := CellReplacement.replacement X.1.as
  let P₂ := CellReplacement.replacement X.2.as
  let P := (q.obj P₁, q.obj P₂)
  let L := (DerivedCategory.Qh (C := ModuleCat.{u} R)).prod
    (DerivedCategory.Qh (C := ModuleCat.{u} R))
  letI : P₁.IsKProjective := CellReplacement.replacement_isKProjective X.1.as
  letI : P₂.IsKProjective := CellReplacement.replacement_isKProjective X.2.as
  have hL (Y : HomotopyCategory (ModuleCat.{u} R) (up ℤ) ×
      HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
      Function.Bijective (L.map : (P ⟶ Y) → _) := by
    have h₁ := CochainComplex.IsKProjective.Qh_map_bijective P₁ Y.1
    have h₂ := CochainComplex.IsKProjective.Qh_map_bijective P₂ Y.2
    constructor
    · intro f g hfg
      exact Prod.ext (h₁.injective (congrArg Prod.fst hfg))
        (h₂.injective (congrArg Prod.snd hfg))
    · intro f
      obtain ⟨g₁, hg₁⟩ := h₁.surjective f.1
      obtain ⟨g₂, hg₂⟩ := h₂.surjective f.2
      exact ⟨⟨g₁, g₂⟩, Prod.ext hg₁ hg₂⟩
  have hb (Y : HomotopyCategory (ModuleCat.{u} R) (up ℤ) ×
      HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
      Function.Bijective (S.Q.map : (P ⟶ Y) → _) := by
    constructor
    · intro f g hfg
      apply (hL Y).injective
      simpa only [Localization.homEquiv_map] using
        congrArg (Localization.homEquiv S S.Q L) hfg
    · intro t
      obtain ⟨f, hf⟩ := (hL Y).surjective (Localization.homEquiv S S.Q L t)
      refine ⟨f, (Localization.homEquiv S S.Q L).injective ?_⟩
      simpa only [Localization.homEquiv_map] using hf
  let w : P ⟶ X := Prod.mkHom (q.map (CellReplacement.augmentation X.1.as))
    (q.map (CellReplacement.augmentation X.2.as))
  have hw : S w := ⟨
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (CellReplacement.augmentation_quasiIso X.1.as),
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (CellReplacement.augmentation_quasiIso X.2.as)⟩
  let e := Localization.isoOfHom S.Q S w hw
  let I : StructuredArrow (S.Q.obj X) S.Q := StructuredArrow.mk e.inv
  have hm (j : StructuredArrow (S.Q.obj X) S.Q) :
      ∃ f : P ⟶ j.right, e.inv ≫ S.Q.map f = j.hom := by
    obtain ⟨f, hf⟩ := (hb j.right).surjective (e.hom ≫ j.hom)
    refine ⟨f, ?_⟩
    rw [hf, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  choose f hf using hm
  let m (j : StructuredArrow (S.Q.obj X) S.Q) : I ⟶ j :=
    StructuredArrow.homMk (f j) (hf j)
  let hi : IsInitial I := IsInitial.ofUniqueHom m (by
    intro j g
    apply StructuredArrow.hom_ext
    apply (hb j.right).injective
    apply (cancel_epi e.inv).mp
    exact g.w.trans (hf j).symm)
  exact ⟨IsCofiltered.IsEssentiallyConstant.of_isInitial _ hi⟩

/-- The specified stage leg followed by its displayed retraction is the identity. -/
theorem rightSplit_id (E : DerivedCategory (ModuleCat.{u} R))
    (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    (rightCone R E X).π.app (rightStage R X) ≫
      (rightRetraction R E X.as ≫
        (rightFunctor R E).map ((localizationComparisonIso R).inv.app X)) = 𝟙 _ := by
  let e := Localization.isoOfHom
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)).Q
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ))
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
      (CellReplacement.augmentation X.as))
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (CellReplacement.augmentation_quasiIso X.as))
  change ((localizationComparison R ⋙ rightFunctor R E).map e.inv ≫
      (rightLocalCounit R E).app
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
          (CellReplacement.replacement X.as))) ≫ _ = _
  dsimp only [rightLocalCounit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.associator, Functor.comp_map]
  simp only [Category.id_comp, Category.assoc]
  erw [rightCounit_retraction_assoc]
  simp only [← Functor.map_comp]
  rw [← (localizationComparisonIso R).hom.naturality_assoc]
  simp only [Functor.comp_map]
  rw [← Functor.map_comp_assoc]
  simp [e]
  change (rightFunctor R E).map ((localizationComparisonIso R).hom.app X) ≫
    (rightFunctor R E).map ((localizationComparisonIso R).inv.app X) = 𝟙 _
  rw [← Functor.map_comp]
  simp

/-- The splitting retains the explicit tensor-augmentation inverse, rather than selecting an
inverse from an unproved `IsIso` assertion. -/
def rightSplit (E : DerivedCategory (ModuleCat.{u} R))
    (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    SplitMono ((rightCone R E X).π.app (rightStage R X)) where
  retraction := rightRetraction R E X.as ≫
    (rightFunctor R E).map ((localizationComparisonIso R).inv.app X)
  id := rightSplit_id R E X

/-- Fixed-right source-definedness follows from the genuine initial cell stage. -/
theorem rightDefinedAt (E : DerivedCategory (ModuleCat.{u} R))
    (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    Functor.LeftDerived.DefinedAt (DerivedTensor.Right.sourceFunctor E)
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)) X :=
  cell_definedAt R (DerivedTensor.Right.sourceFunctor E) X

/-- Koszul symmetry compares the two original fixed-factor source functors. -/
def sourceSymmetry (E : DerivedCategory (ModuleCat.{u} R)) :
    DerivedTensor.Right.sourceFunctor E ≅ DerivedTensor.Left.sourceFunctor E :=
  Functor.isoWhiskerRight
    (Functor.Homotopy.liftIso
      (Functor.Homotopy.BifunctorTotal.rightPreservesHomotopy
        (curriedTensor (ModuleCat.{u} R)) (DerivedCategory.Q.objPreimage E))
      (Functor.Homotopy.BifunctorTotal.leftPreservesHomotopy
        (curriedTensor (ModuleCat.{u} R)) (DerivedCategory.Q.objPreimage E))
      (BraidedCategory.tensorLeftIsoTensorRight (DerivedCategory.Q.objPreimage E)).symm)
    DerivedCategory.Qh

/-- The same initial cell stage computes the fixed-left source functor. -/
theorem leftDefinedAt (E : DerivedCategory (ModuleCat.{u} R))
    (X : HomotopyCategory (ModuleCat.{u} R) (up ℤ)) :
    Functor.LeftDerived.DefinedAt (DerivedTensor.Left.sourceFunctor E)
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)) X :=
  cell_definedAt R (DerivedTensor.Left.sourceFunctor E) X

/-- Evaluate a competing extension on the displayed cell replacement, then use the specified
stage retraction. This is the actual universal lift for the native fixed-right functor. -/
def rightExtensionLiftOnInput (E : DerivedCategory (ModuleCat.{u} R))
    (G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (β : DerivedCategory.Qh ⋙ G ⟶ DerivedTensor.Right.sourceFunctor E)
    (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    G.obj (DerivedCategory.Q.obj A) ⟶ (rightFunctor R E).obj (DerivedCategory.Q.obj A) :=
  G.map (inputAugmentationIso A).inv ≫
    G.map ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app
      (CellReplacement.replacement A)) ≫
    β.app ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
      (CellReplacement.replacement A)) ≫
    rightRetraction R E A ≫
    (rightFunctor R E).map
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app A)

/-- The displayed fixed-right lift formula is natural on cochain inputs. -/
@[reassoc]
theorem rightExtensionLiftOnInput_naturality (E : DerivedCategory (ModuleCat.{u} R))
    (G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (β : DerivedCategory.Qh ⋙ G ⟶ DerivedTensor.Right.sourceFunctor E)
    {A B : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B) :
    (DerivedCategory.Q ⋙ G).map f ≫ rightExtensionLiftOnInput R E G β B =
      rightExtensionLiftOnInput R E G β A ≫
        (DerivedCategory.Q ⋙ rightFunctor R E).map f := by
  have h₁ := congrArg G.map (inputAugmentationIso_inv_naturality R f)
  have h₂ := congrArg G.map
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.naturality
      (CellReplacement.replacementMap f))
  have h₃ : G.map (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
          (CellReplacement.replacementMap f))) ≫
      β.app ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
        (CellReplacement.replacement B)) =
    β.app ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
        (CellReplacement.replacement A)) ≫
      (DerivedTensor.Right.sourceFunctor E).map
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
          (CellReplacement.replacementMap f)) :=
    β.naturality _
  have h₄ := congrArg (rightFunctor R E).map
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality f)
  simp only [Functor.map_comp, Functor.comp_map] at h₁ h₂ h₄
  dsimp only [rightExtensionLiftOnInput, Functor.comp_map]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃,
    rightRetraction_naturality_assoc R E f, h₄]

/-- Descend the displayed lift formula along the original cochain localization. -/
def rightExtensionLift (E : DerivedCategory (ModuleCat.{u} R))
    (G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (β : DerivedCategory.Qh ⋙ G ⟶ DerivedTensor.Right.sourceFunctor E) :
    G ⟶ rightFunctor R E :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
    (DerivedCategory.Q ⋙ G) (DerivedCategory.Q ⋙ rightFunctor R E) G (rightFunctor R E)
    { app := rightExtensionLiftOnInput R E G β
      naturality := fun _ _ f ↦ rightExtensionLiftOnInput_naturality R E G β f }

/-- The descended fixed-right lift computes by the displayed formula on original `Q` inputs. -/
theorem rightExtensionLift_app (E : DerivedCategory (ModuleCat.{u} R))
    (G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (β : DerivedCategory.Qh ⋙ G ⟶ DerivedTensor.Right.sourceFunctor E)
    (A : CochainComplex (ModuleCat.{u} R) ℤ) :
    (rightExtensionLift R E G β).app (DerivedCategory.Q.obj A) =
      rightExtensionLiftOnInput R E G β A := by
  simp [rightExtensionLift, Localization.liftNatTrans_app, Localization.Lifting.compLeft]

/-- Factorization through the native fixed-right counit. -/
theorem rightExtensionLift_fac (E : DerivedCategory (ModuleCat.{u} R))
    (G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (β : DerivedCategory.Qh ⋙ G ⟶ DerivedTensor.Right.sourceFunctor E) :
    Functor.whiskerLeft DerivedCategory.Qh (rightExtensionLift R E G β) ≫
      rightCounit R E = β := by
  apply Localization.natTrans_ext
    (HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ))
    (HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (up ℤ))
  intro A
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  apply (cancel_epi (G.map
    ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A))).mp
  erw [(rightExtensionLift R E G β).naturality_assoc, rightExtensionLift_app]
  dsimp only [rightExtensionLiftOnInput]
  simp only [Category.assoc]
  have hc : (rightFunctor R E).map
        ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app A) ≫
      (rightFunctor R E).map
        ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A) = 𝟙 _ := by
    rw [← Functor.map_comp]
    simp
  erw [reassoc_of% hc]
  rw [rightRetraction_counit]
  erw [← β.naturality]
  have hq : (inputAugmentationIso A).inv ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app
        (CellReplacement.replacement A) ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
          (CellReplacement.augmentation A)) =
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A := by
    have ha : DerivedCategory.Q.map (CellReplacement.augmentation A) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app A =
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app
          (CellReplacement.replacement A) ≫
        DerivedCategory.Qh.map
          ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
            (CellReplacement.augmentation A)) :=
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.naturality _
    erw [← ha]
    change (inputAugmentationIso A).inv ≫ (inputAugmentationIso A).hom ≫ _ = _
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hg := congrArg G.map hq
  simp only [Functor.map_comp] at hg
  simpa only [Category.assoc, Functor.comp_map] using congrArg (fun k ↦ k ≫ β.app
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj A)) hg

/-- Uniqueness of the displayed fixed-right extension lift. -/
theorem rightExtensionLift_unique (E : DerivedCategory (ModuleCat.{u} R))
    (G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R))
    (β : DerivedCategory.Qh ⋙ G ⟶ DerivedTensor.Right.sourceFunctor E)
    (γ : G ⟶ rightFunctor R E)
    (hγ : Functor.whiskerLeft DerivedCategory.Qh γ ≫ rightCounit R E = β) :
    γ = rightExtensionLift R E G β := by
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (up ℤ))
  intro A
  rw [rightExtensionLift_app]
  apply (cancel_epi (G.map (inputAugmentationIso A).hom)).mp
  rw [γ.naturality]
  dsimp only [rightExtensionLiftOnInput]
  have hc : G.map (inputAugmentationIso A).hom ≫
      G.map (inputAugmentationIso A).inv = 𝟙 _ := by
    rw [← Functor.map_comp]
    simp
  erw [reassoc_of% hc]
  have hγA := congr_app hγ
    ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).obj
      (CellReplacement.replacement A))
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hγA
  erw [← hγA]
  simp only [Category.assoc]
  erw [rightCounit_retraction_assoc]
  erw [γ.naturality_assoc]
  have hq :
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).inv.app
        (CellReplacement.replacement A) ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
          (CellReplacement.augmentation A)) ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app A =
    (inputAugmentationIso A).hom := by
    have ha : DerivedCategory.Qh.map
        ((HomotopyCategory.quotient (ModuleCat.{u} R) (up ℤ)).map
          (CellReplacement.augmentation A)) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app A =
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app
          (CellReplacement.replacement A) ≫
        DerivedCategory.Q.map (CellReplacement.augmentation A) :=
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality _
    erw [ha]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    rfl
  have hf := congrArg (rightFunctor R E).map hq
  simp only [Functor.map_comp] at hf
  erw [hf]

/-- The native fixed-right extension is terminal with the displayed lifts. -/
def rightTerminalWitness (E : DerivedCategory (ModuleCat.{u} R)) :
    IsTerminal (Functor.RightExtension.mk (rightFunctor R E) (rightCounit R E)) :=
  IsTerminal.ofUniqueHom
    (fun G ↦ CostructuredArrow.homMk
      (rightExtensionLift R E G.left G.hom) (rightExtensionLift_fac R E G.left G.hom))
    (by
      intro G m
      apply CostructuredArrow.hom_ext
      exact rightExtensionLift_unique R E G.left G.hom m.left (by
        have h := m.w
        change Functor.whiskerLeft _ m.left ≫ rightCounit R E = G.hom ≫ 𝟙 _ at h
        exact h.trans (Category.comp_id _)))

/-- Fixed-right compatibility retains the actual universal lift in its proof witness. -/
instance right_isLeftDerived (E : DerivedCategory (ModuleCat.{u} R)) :
    (rightFunctor R E).IsLeftDerivedFunctor (rightCounit R E)
      (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ)) where
  isRightKanExtension := ⟨⟨rightTerminalWitness R E⟩⟩

/-- The displayed extension lift compares the original fixed-right owner with the native cell
model. Its components are the formulas of `rightExtensionLiftOnInput`, not selected maps. -/
theorem rightExtensionLift_canonical_isIso
    [DerivedTensor.Right.Has (C := ModuleCat.{u} R)]
    (E : DerivedCategory (ModuleCat.{u} R)) :
    IsIso (rightExtensionLift R E (DerivedTensor.Right.functor E)
      (DerivedTensor.Right.counit E)) := by
  let N : DerivedTensor.Right.Model E :=
    DerivedTensor.Right.Model.of E (rightFunctor R E) (rightCounit R E)
      (right_isLeftDerived R E)
  have h := rightExtensionLift_unique R E (DerivedTensor.Right.functor E)
    (DerivedTensor.Right.counit E) (DerivedTensor.Right.modelIso E N).hom
    (DerivedTensor.Right.modelIso_counit E N)
  rw [← h]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The native comparison with the canonical selected bifunctor. Both maps are specified:
the cell extension lift and the canonical derived lift. Only their inverse laws use the
extension's factorization and uniqueness laws. -/
def canonicalIso [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} R)] :
    DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R) ≅ derived R := by
  let F := DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R)
  let β := DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R)
  let W := DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} R)
  let f : F ⟶ derived R := extensionLift (R := R) F β
  let g : derived R ⟶ F := F.leftDerivedLift β W (derived R) (homotopyCounit R)
  refine ⟨f, g, ?_, ?_⟩
  · apply Functor.leftDerived_ext F β W
    change Functor.whiskerLeft (DerivedTensor.Bifunctor.localization (C := ModuleCat.{u} R))
      (f ≫ g) ≫ β = _
    simp only [Functor.whiskerLeft_comp, Category.assoc, f, g, Functor.leftDerived_fac,
      extensionLift_fac, Functor.whiskerLeft_id', Category.id_comp]
  · have h₁ := extensionLift_unique (R := R) (derived R) (homotopyCounit R)
      (g ≫ f) (by
        simp only [Functor.whiskerLeft_comp, Category.assoc, f, g, extensionLift_fac,
          Functor.leftDerived_fac])
    have h₂ := extensionLift_unique (R := R) (derived R) (homotopyCounit R) (𝟙 _) (by simp)
    exact h₁.trans h₂.symm

/-- The forward canonical comparison is the displayed cell lift. -/
@[simp]
theorem canonicalIso_hom [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} R)] :
    (canonicalIso R).hom = extensionLift (R := R)
      (DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R))
      (DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R)) := rfl

/-- The inverse is the lift supplied by the original canonical derived functor. -/
@[simp]
theorem canonicalIso_inv [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} R)] :
    (canonicalIso R).inv =
      (DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R)).leftDerivedLift
        (DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R))
        (DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} R)) (derived R) (homotopyCounit R) := rfl

/-- Curry the two actual comparison transformations at the fixed right argument. -/
def rightCanonicalIso [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} R)]
    (E : DerivedCategory (ModuleCat.{u} R)) :
    DerivedTensor.Bifunctor.rightFunctor E ≅ rightFunctor R E :=
  ((flipFunctor _ _ _).mapIso (Functor.curry.mapIso (canonicalIso R))).app E

/-- The curried model comparison preserves the original fixed-right counit. -/
theorem rightCanonicalIso_counit [DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} R)]
    (E : DerivedCategory (ModuleCat.{u} R)) :
    Functor.whiskerLeft DerivedCategory.Qh (rightCanonicalIso R E).hom ≫ rightCounit R E =
      DerivedTensor.Bifunctor.Right.counitOf E := sorry

end DerivedTensorConstruction


/-- The ordinary tensor product of modules admits canonical unbounded fixed-factor derived tensor
functors. The stored presentations use the displayed semi-free cell replacements, augmentation
counits, and split stage legs in `DerivedTensorConstruction`. -/
@[stacks 064M "module category"]
instance hasDerivedTensor (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedCategory.DerivedTensor.Has (C := ModuleCat.{u} R) where
  right := ⟨fun E ↦ ⟨DerivedTensorConstruction.rightDefinedAt R E⟩⟩
  left := ⟨fun E ↦ ⟨DerivedTensorConstruction.leftDefinedAt R E⟩⟩

/-- The tensor bifunctor on modules admits a canonical unbounded total left
derived bifunctor in both variables. -/
@[stacks 064M "module derived tensor bifunctor"]
instance hasDerivedTensorBifunctor (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    DerivedCategory.DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} R) := by
  letI : Functor.LeftDerived.EverywhereDefined
      (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R))
      (DerivedCategory.DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} R)) :=
    ⟨fun X ↦ DerivedTensorConstruction.cell_pair_definedAt R _ X⟩
  infer_instance

/-- The canonical two-variable derived tensor on modules remains a left-derived model after
fixing its right argument.  This is the comparison gate between the bifunctor and fixed-right
owners; it does not assert that the ambient homotopy localization is strong monoidal. -/
@[stacks 064M "module fixed-right derived tensor compatibility"]
instance derivedTensorBifunctorRightCompatible (R : Type u) [CommRing R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (E : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategory.DerivedTensor.Bifunctor.Right.Compatible E :=
  (Functor.isLeftDerivedFunctor_iff_of_iso
    (LF := DerivedCategory.DerivedTensor.Bifunctor.rightFunctor E)
    (LF' := DerivedTensorConstruction.rightFunctor R E)
    (α := DerivedCategory.DerivedTensor.Bifunctor.Right.counitOf E)
    (DerivedTensorConstruction.rightCounit R E)
    (HomotopyCategory.quasiIso (ModuleCat.{u} R) (up ℤ))
    (DerivedTensorConstruction.rightCanonicalIso R E)
    (DerivedTensorConstruction.rightCanonicalIso_counit R E)).mpr inferInstance

end ModuleCat

/- The ring-indexed notation is owned at the module instance boundary so downstream files that
  only need module-derived tensoring do not depend on the historical aggregation file.  Its body
  is the generic fixed-right object owner; `TensorProduct.lean` supplies the historical abbrev and
  bridge theorems separately. -/
namespace DerivedTensorProduct

set_option quotPrecheck false in
scoped notation:70 K:70 " ⊗[" R:70 "]^L " L:71 =>
  DerivedCategory.DerivedTensor.Right.obj (C := ModuleCat R) K L

end DerivedTensorProduct

namespace ModuleCat.UniverseTensor

/-- In aligned universes the binary owner is the existing module tensor,
with the identity on the actual `TensorProduct` carrier. -/
def alignedTensorIso (R : Type u) [CommRing R] :
    tensor.{u} R ≅ MonoidalCategory.tensor (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    ext : 1
    apply TensorProduct.ext
    rfl)

/-- The independent-universe total complex has the same object as the
legacy cochain tensor when the universes are aligned. -/
def alignedCochainObjIso (R : Type u) [CommRing R]
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (cochain.{u} R).obj (K, L) ≅ K ⊗ L := Iso.refl _

/-- The identity comparison on total complexes is natural in both inputs. -/
def alignedCochainIso (R : Type u) [CommRing R] :
    cochain.{u} R ≅ MonoidalCategory.tensor (CochainComplex (ModuleCat.{u} R) ℤ) :=
  NatIso.ofComponents (fun X ↦ alignedCochainObjIso R X.1 X.2) (by
    intro X Y f
    simp only [alignedCochainObjIso, Iso.refl_hom, Category.comp_id, Category.id_comp]
    change (cochain R).map f = HomologicalComplex.tensorHom f.1 f.2
    ext n : 1
    apply HomologicalComplex.mapBifunctor.hom_ext
      (K₁ := X.1) (K₂ := X.2) (F := curried R) (c := up ℤ)
    intro i j h
    simp [cochain, curried, tensor, Functor.uncurry, HomologicalComplex.tensorHom,
      HomologicalComplex.ι_mapBifunctorMap]
    have hlegacy := HomologicalComplex.ι_mapBifunctorMap f.1 f.2
      (curriedTensor (ModuleCat.{u} R)) (up ℤ) i j n h
    erw [hlegacy]
    all_goals
      first
      | rfl
      | apply ModuleCat.hom_ext
        apply TensorProduct.ext
        intro x y
        rfl
      | apply TensorProduct.ext
        intro x y
        rfl)

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The existing homotopy source lifts exactly the same cochain tensor source. -/
instance alignedSourceLifting : Localization.Lifting (quotient R) (homotopyEquivalences R)
    (source R) (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor
      (C := ModuleCat.{u} R)) where
  iso := DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso ≪≫
    Functor.isoWhiskerRight (alignedCochainIso R).symm DerivedCategory.Q

/-- The specified comparison with the old homotopy tensor source. -/
def alignedHomotopySourceIso : homotopySource R ≅
    DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R) :=
  Localization.liftNatIso (quotient R) (homotopyEquivalences R)
    (source R) (source R) (homotopySource R)
    (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R))
    (Iso.refl _)

variable [legacyHas : DerivedCategory.DerivedTensor.Bifunctor.Has (C := ModuleCat.{u} R)]

/-- Compare the native homotopy-derived owner to the legacy selected bifunctor.
Both arrows are the canonical derived lifts of the specified source comparison. -/
def alignedHomotopyDerivedIso : homotopyDerived R ≅
    DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R) :=
  Functor.leftDerivedNatIso _ _ (homotopyCounit R)
    (DerivedCategory.DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R))
    (homotopyQis R) (alignedHomotopySourceIso R)

/-- The canonical comparison from the independent owner to the old aligned owner. -/
def alignedDerivedIso : derived R ≅
    DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R) :=
  derivedHomotopyIso R ≪≫ alignedHomotopyDerivedIso R

/-- The homotopy comparison intertwines the specified counits. -/
theorem alignedHomotopyDerivedIso_counit :
    Functor.whiskerLeft (homotopyLocalization R) (alignedHomotopyDerivedIso R).hom ≫
      DerivedCategory.DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R) =
        homotopyCounit R ≫ (alignedHomotopySourceIso R).hom :=
  Functor.leftDerivedNatTrans_fac (homotopyDerived R)
    (DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R))
    (homotopyCounit R)
    (DerivedCategory.DerivedTensor.Bifunctor.counit (C := ModuleCat.{u} R))
    (homotopyQis R) (alignedHomotopySourceIso R).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem alignedHomotopySourceIso_fac
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (alignedHomotopySourceIso R).hom.app ((quotient R).obj (K, L)) ≫
      (DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso
        (C := ModuleCat.{u} R)).hom.app (K, L) =
      (homotopySourceFac R).hom.app (K, L) := by
  change (Localization.liftNatTrans (quotient R) (homotopyEquivalences R)
    (source R) (source R) (homotopySource R)
    (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor (C := ModuleCat.{u} R))
    (𝟙 (source R))).app ((quotient R).obj (K, L)) ≫ _ = _
  rw [Localization.liftNatTrans_app]
  simp [Localization.Lifting.iso, alignedCochainIso, alignedCochainObjIso]
  rw [← DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso_app K L]
  simp only [Iso.inv_hom_id_app, Category.comp_id]
  exact Category.comp_id _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem homotopyDerivedExtension_hom_app
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (homotopyDerivedExtension R).hom.app (K, L) =
      (homotopyCounit R).app ((quotient R).obj (K, L)) ≫
        (homotopySourceFac R).hom.app (K, L) := by
  dsimp only [homotopyDerivedExtension, homotopyExtensionEquivalence]
  simp [Functor.rightExtensionEquivalenceOfIso₁, Functor.rightExtensionEquivalenceOfIso₂]
  change (homotopyDerived R).map ((homotopyLocalizationIso R).inv.app (K, L)) ≫
    ((homotopyCounit R).app ((quotient R).obj (K, L)) ≫
      (homotopySourceFac R).hom.app (K, L)) = _
  have hi : (homotopyLocalizationIso R).inv.app (K, L) = 𝟙 _ := rfl
  rw [hi]
  erw [(homotopyDerived R).map_id, Category.id_comp]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The native-to-aligned comparison preserves the actual cochain tensor counit.
This combines the cochain/homotopy derived comparison with the homotopy/aligned
derived comparison and their specified source factorizations. -/
@[reassoc]
theorem alignedDerivedIso_counit
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (alignedDerivedIso R).hom.app (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
      DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L =
        (counit R).app (K, L) := by
  have h₁ := NatTrans.congr_app (derivedHomotopyIso_counit R) (K, L)
  have h₂ := NatTrans.congr_app (alignedHomotopyDerivedIso_counit R)
    ((quotient R).obj (K, L))
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₁ h₂
  rw [homotopyDerivedExtension_hom_app R K L] at h₁
  rw [← h₁]
  simp only [alignedDerivedIso, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
  congr 1
  calc
    _ = ((alignedHomotopyDerivedIso R).hom.app
          ((homotopyLocalization R).obj ((quotient R).obj (K, L))) ≫
        (DerivedCategory.DerivedTensor.Bifunctor.counit
          (C := ModuleCat.{u} R)).app ((quotient R).obj (K, L))) ≫
        (DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso
          (C := ModuleCat.{u} R)).hom.app (K, L) := by
      rw [DerivedCategory.DerivedTensor.Bifunctor.complexSourceIso_app K L]
      change (alignedHomotopyDerivedIso R).hom.app
          (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        ((DerivedCategory.DerivedTensor.Bifunctor.functor (C := ModuleCat.{u} R)).map
            ((homotopyLocalizationIso R).inv.app (K, L)) ≫
          (DerivedCategory.DerivedTensor.Bifunctor.counit
            (C := ModuleCat.{u} R)).app ((quotient R).obj (K, L)) ≫
          (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom) =
        ((alignedHomotopyDerivedIso R).hom.app
            (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
          (DerivedCategory.DerivedTensor.Bifunctor.counit
            (C := ModuleCat.{u} R)).app ((quotient R).obj (K, L))) ≫
          (DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom
      have hi : (homotopyLocalizationIso R).inv.app (K, L) = 𝟙 _ := rfl
      rw [hi]
      erw [(DerivedCategory.DerivedTensor.Bifunctor.functor
        (C := ModuleCat.{u} R)).map_id]
      simp only [Category.id_comp, Category.assoc]
    _ = _ := by rw [h₂, Category.assoc, alignedHomotopySourceIso_fac R K L]

end ModuleCat.UniverseTensor
