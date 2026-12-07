module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Cohomology
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.CategoryTheory.Localization.Prod
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.CategoryTheory.MorphismProperty.Product
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-variable derived tensor products

The tensor product on the homotopy category is a genuine bifunctor.  Its total left derived
functor is therefore taken with respect to the product of the two quasi-isomorphism classes.
This supplies functoriality in both variables and the canonical counit to ordinary totalized
tensor, independently of any chosen monoidal model on the derived category.
@stack 064M
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The product property is the canonical denominator owner for the two-variable construction. -/
@[stacks 064M "two-variable derived-tensor denominators"]
abbrev qis : MorphismProperty
    (HomotopyCategory C (up ℤ) × HomotopyCategory C (up ℤ)) :=
  (HomotopyCategory.quasiIso C (up ℤ)).prod
    (HomotopyCategory.quasiIso C (up ℤ))

/-- Membership in the product denominator property is componentwise quasi-isomorphism. -/
@[simp, stacks 064M "componentwise two-variable derived-tensor denominator"]
theorem qis_iff {X Y : HomotopyCategory C (up ℤ) × HomotopyCategory C (up ℤ)}
    (f : X ⟶ Y) :
    qis f ↔
      HomotopyCategory.quasiIso C (up ℤ) f.1 ∧
        HomotopyCategory.quasiIso C (up ℤ) f.2 := Iff.rfl

variable [HasDerivedCategory.{w} C]

/-- The product localization is kept separate from the derived bifunctor so model comparisons can
  mention its source and target without unfolding the choice-based construction. -/
@[stacks 064M "two-variable derived-tensor localization"]
abbrev localization :
    HomotopyCategory C (up ℤ) × HomotopyCategory C (up ℤ) ⥤
      DerivedCategory C × DerivedCategory C :=
  (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C).prod
    (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C)

variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]

/-- The curried source owner is the totalized homotopy tensor followed pointwise by localization. -/
@[stacks 064M "curried two-variable derived-tensor source"]
abbrev curriedSourceFunctor :
    HomotopyCategory C (up ℤ) ⥤
      HomotopyCategory C (up ℤ) ⥤ DerivedCategory C :=
  (Functor.postcompose₂.obj
    (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C)).obj
      (curriedTensor (HomotopyCategory C (up ℤ)))

/-- The uncurried source owner used by `totalLeftDerived`. -/
@[stacks 064M "two-variable derived-tensor source"]
abbrev sourceFunctor :
    HomotopyCategory C (up ℤ) × HomotopyCategory C (up ℤ) ⥤ DerivedCategory C :=
  Functor.uncurry.obj (curriedSourceFunctor (C := C))

/- The two presentations of the localized tensor source have definitionally equal objects.  The
  map-level compatibility is kept as a named proposition so downstream derived comparisons do not
  rebuild this transport at every specialization. -/
/-- `064M:` The tensor source written as tensoring in the homotopy category and then applying `Qh`. -/
@[stacks 064M "localized tensor source presentation"]
abbrev tensorSource :
    HomotopyCategory C (up ℤ) × HomotopyCategory C (up ℤ) ⥤ DerivedCategory C :=
  MonoidalCategory.tensor (HomotopyCategory C (up ℤ)) ⋙
    (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C)

/-- `064M:` The objectwise identity comparison between the two localized tensor source presentations. -/
@[stacks 064M "localized tensor source object comparison"]
noncomputable def sourceFunctorIsoApp
    (X : HomotopyCategory C (up ℤ) × HomotopyCategory C (up ℤ)) :
    tensorSource.obj X ≅ (sourceFunctor (C := C)).obj X :=
  eqToIso (by rfl)

/-- `064M:` Naturality of the identity comparison between the two localized tensor source presentations. -/
@[stacks 064M "localized tensor source comparison naturality"]
theorem sourceFunctorIso_naturality
    {X Y : HomotopyCategory C (up ℤ) × HomotopyCategory C (up ℤ)}
    (f : X ⟶ Y) :
    tensorSource.map f ≫ (sourceFunctorIsoApp Y).hom =
      (sourceFunctorIsoApp X).hom ≫ (sourceFunctor (C := C)).map f := sorry

/-- `064M:` The canonical natural isomorphism from the localized tensor source presentation to the
uncurried source owner used by the two-variable derived tensor. -/
@[stacks 064M "localized tensor source comparison"]
noncomputable def sourceFunctorIso :
    tensorSource ≅ sourceFunctor (C := C) :=
  NatIso.ofComponents sourceFunctorIsoApp sourceFunctorIso_naturality

/-- The existence gate is the canonical Mathlib left-derived-functor class for the product
localization.  The short name keeps tensor statements readable without introducing a parallel
one-field wrapper. -/
@[stacks 064M "two-variable derived-tensor existence"]
abbrev Has : Prop :=
  sourceFunctor (C := C) |>.HasLeftDerivedFunctor (qis (C := C))

/-- The total left derived tensor bifunctor. -/
@[stacks 064M "two-variable derived-tensor bifunctor"]
noncomputable abbrev functor [Has (C := C)] :
    DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C :=
  (sourceFunctor (C := C)).totalLeftDerived
    (localization (C := C)) (qis (C := C))

/-- The fixed-left view of the two-variable derived tensor functor. -/
@[stacks 064M "two-variable fixed-left derived-tensor view"]
noncomputable abbrev leftFunctor (K : DerivedCategory C) [Has (C := C)] :
    DerivedCategory C ⥤ DerivedCategory C :=
  (Functor.curry.obj (functor (C := C))).obj K

/-- The fixed-right view of the two-variable derived tensor functor. -/
@[stacks 064M "two-variable fixed-right view"]
noncomputable abbrev rightFunctor (L : DerivedCategory C) [Has (C := C)] :
    DerivedCategory C ⥤ DerivedCategory C :=
  (Functor.curry.obj (functor (C := C))).flip.obj L

/-- The two-variable derived tensor product of two derived objects. -/
@[stacks 064M "two-variable derived-tensor object"]
noncomputable abbrev obj (K L : DerivedCategory C) [Has (C := C)] :
    DerivedCategory C :=
  (functor (C := C)).obj (K, L)

/-- The canonical counit from derived tensor to ordinary totalized tensor on homotopy objects. -/
@[stacks 064M "two-variable derived-tensor counit"]
noncomputable abbrev counit [Has (C := C)] :
    localization (C := C) ⋙ functor (C := C) ⟶ sourceFunctor (C := C) :=
  (sourceFunctor (C := C)).totalLeftDerivedCounit
    (localization (C := C)) (qis (C := C))

/-- The component of the canonical two-variable derived-tensor counit at a pair of homotopy
objects. -/
@[stacks 064M "two-variable derived tensor counit component"]
noncomputable abbrev counitApp (K L : HomotopyCategory C (up ℤ)) [Has (C := C)] :
    obj
        ((DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C).obj K)
        ((DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C).obj L) ⟶
      (sourceFunctor (C := C)).obj (K, L) :=
  (counit (C := C)).app (K, L)

/-- On cochain complexes, the source tensor bifunctor is the ordinary totalized tensor,
viewed in the derived category. -/
@[stacks 064M "ordinary tensor model of the two-variable source functor"]
noncomputable def sourceFunctorObjIso (K L : CochainComplex C ℤ) :
    (sourceFunctor (C := C)).obj
        ((HomotopyCategory.quotient C (up ℤ)).obj K,
          (HomotopyCategory.quotient C (up ℤ)).obj L) ≅
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).obj (K ⊗ L) :=
  (DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C).mapIso
      (Functor.Monoidal.μIso (HomotopyCategory.quotient C (up ℤ)) K L) ≪≫
    (DerivedCategory.quotientCompQhIso C).app (K ⊗ L)

/-- The two-variable derived-tensor counit on cochain complexes, with the ordinary tensor
complex as its explicit target. -/
@[stacks 064M "two-variable derived tensor counit on complexes"]
noncomputable def counitAppOfComplex (K L : CochainComplex C ℤ) [Has (C := C)] :
    obj
        ((DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C).obj
          ((HomotopyCategory.quotient C (up ℤ)).obj K))
        ((DerivedCategory.Qh : HomotopyCategory C (up ℤ) ⥤ DerivedCategory C).obj
          ((HomotopyCategory.quotient C (up ℤ)).obj L)) ⟶
      (DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C).obj (K ⊗ L) :=
  counitApp
      ((HomotopyCategory.quotient C (up ℤ)).obj K)
      ((HomotopyCategory.quotient C (up ℤ)).obj L) ≫
    (sourceFunctorObjIso K L).hom

/-- The two-variable derived-tensor counit with the inputs presented directly by the derived
localization functor `DerivedCategory.Q`. -/
@[stacks 064M "two-variable derived tensor counit on localized complexes"]
noncomputable def counitAppOfQ (K L : CochainComplex C ℤ) [Has (C := C)] :
    obj (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) ⟶
      DerivedCategory.Q.obj (K ⊗ L) :=
  (functor (C := C)).map
      (Prod.mkHom
        ((DerivedCategory.quotientCompQhIso C).inv.app K)
        ((DerivedCategory.quotientCompQhIso C).inv.app L)) ≫
    counitAppOfComplex K L

/-- The `Q`-presented counit is the homotopy-presented counit transported along the canonical
comparison `Qh (quotient K) ≅ Q K` in each input. -/
@[simp, reassoc (attr := simp), stacks 064M "localized complex counit factorization"]
theorem counitAppOfQ_fac (K L : CochainComplex C ℤ) [Has (C := C)] :
    counitAppOfQ K L =
      (functor (C := C)).map
          (Prod.mkHom
            ((DerivedCategory.quotientCompQhIso C).inv.app K)
            ((DerivedCategory.quotientCompQhIso C).inv.app L)) ≫
        counitAppOfComplex K L := rfl

/-- Transporting the inputs from `Q` to `Qh ∘ quotient` does not change whether the
complex-level derived-tensor counit is invertible. -/
@[simp, stacks 064M "localized complex counit invertibility transport"]
theorem counitAppOfQ_isIso_iff (K L : CochainComplex C ℤ) [Has (C := C)] :
    IsIso (counitAppOfQ K L) ↔ IsIso (counitAppOfComplex K L) := by
  let e := ((DerivedCategory.quotientCompQhIso C).app K).symm.prod
    ((DerivedCategory.quotientCompQhIso C).app L).symm
  letI product_isIso : IsIso (Prod.mkHom
      ((DerivedCategory.quotientCompQhIso C).inv.app K)
      ((DerivedCategory.quotientCompQhIso C).inv.app L)) :=
    show IsIso e.hom from inferInstance
  letI map_isIso : IsIso ((functor (C := C)).map (Prod.mkHom
      ((DerivedCategory.quotientCompQhIso C).inv.app K)
      ((DerivedCategory.quotientCompQhIso C).inv.app L))) :=
    Functor.map_isIso _ _
  let f := counitAppOfComplex K L
  change IsIso ((functor (C := C)).map (Prod.mkHom
    ((DerivedCategory.quotientCompQhIso C).inv.app K)
    ((DerivedCategory.quotientCompQhIso C).inv.app L)) ≫ f) ↔ IsIso f
  constructor
  · intro h
    letI := h
    exact IsIso.of_isIso_comp_left
      ((functor (C := C)).map (Prod.mkHom
        ((DerivedCategory.quotientCompQhIso C).inv.app K)
        ((DerivedCategory.quotientCompQhIso C).inv.app L))) f
  · intro h
    letI := h
    set_option backward.isDefEq.respectTransparency false in
      infer_instance

/-- The complex-level counit is the homotopy-level counit followed by the canonical
identification of its source-functor value with the ordinary tensor complex. -/
@[simp, reassoc (attr := simp), stacks 064M "complex-level counit factorization"]
theorem counitAppOfComplex_fac (K L : CochainComplex C ℤ) [Has (C := C)] :
    counitAppOfComplex K L =
      counitApp
          ((HomotopyCategory.quotient C (up ℤ)).obj K)
          ((HomotopyCategory.quotient C (up ℤ)).obj L) ≫
        (sourceFunctorObjIso K L).hom := rfl

/-- Invertibility of the complex-level counit is equivalent to invertibility of the
underlying homotopy-level counit component. -/
@[simp, stacks 064M "complex-level counit invertibility transport"]
theorem counitAppOfComplex_isIso_iff (K L : CochainComplex C ℤ) [Has (C := C)] :
    IsIso (counitAppOfComplex K L) ↔
      IsIso
        (counitApp
          ((HomotopyCategory.quotient C (up ℤ)).obj K)
          ((HomotopyCategory.quotient C (up ℤ)).obj L)) := by
  unfold counitAppOfComplex
  constructor
  · intro h
    letI := h
    exact IsIso.of_isIso_comp_right _ (sourceFunctorObjIso K L).hom
  · intro h
    letI := h
    infer_instance

section ComplexModels

set_option backward.isDefEq.respectTransparency false

/-- Quotient in both inputs, before deriving the tensor product. -/
abbrev complexQuotient :=
  (HomotopyCategory.quotient C (up ℤ)).prod (HomotopyCategory.quotient C (up ℤ))

universe uH vH

set_option backward.isDefEq.respectTransparency false in
/-- A right Kan extension for the pullback of the displayed counit to complexes
descends through the homotopy quotient. The original localization, derived
functor and counit are retained verbatim. This is only the descent step; callers
must establish the complex-level universal property for their actual counit. -/
theorem isLeftDerivedFunctor_of_complexCounit
    {H : Type uH} [Category.{vH} H]
    (F : HomotopyCategory C (up ℤ) × HomotopyCategory C (up ℤ) ⥤ H)
    (T : DerivedCategory C × DerivedCategory C ⥤ H)
    (ε : localization (C := C) ⋙ T ⟶ F)
    (h : T.IsRightKanExtension
      ((Functor.associator (complexQuotient (C := C)) (localization (C := C)) T).hom ≫
        Functor.whiskerLeft (complexQuotient (C := C)) ε)) :
    T.IsLeftDerivedFunctor ε (qis (C := C)) := by
  letI := h
  obtain ⟨w⟩ := Functor.IsRightKanExtension.nonempty_isUniversal (F' := T)
    (α := (Functor.associator (complexQuotient (C := C)) (localization (C := C)) T).hom ≫
      Functor.whiskerLeft (complexQuotient (C := C)) ε)
  exact ⟨⟨⟨Functor.LeftDerived.Deformation.terminalWitnessOfPrecomp
    (complexQuotient (C := C))
    ((HomologicalComplex.homotopyEquivalences C (up ℤ)).prod
      (HomologicalComplex.homotopyEquivalences C (up ℤ)))
    (localization (C := C)) F T ε w⟩⟩⟩

/-- The two presentations of localization on pairs of complexes. -/
def complexLocalizationIso :
    complexQuotient (C := C) ⋙ localization (C := C) ≅
      (DerivedCategory.Q (C := C)).prod DerivedCategory.Q :=
  NatIso.prod (DerivedCategory.quotientCompQhIso C) (DerivedCategory.quotientCompQhIso C)

/-- The ordinary tensor source on complexes, compared with the homotopy source. -/
def complexSourceIso :
    complexQuotient (C := C) ⋙ sourceFunctor (C := C) ≅
      tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft (complexQuotient (C := C)) (sourceFunctorIso (C := C)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.Monoidal.μNatIso (HomotopyCategory.quotient C (up ℤ))) DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (tensor (CochainComplex C ℤ)) (DerivedCategory.quotientCompQhIso C)

/-- Its component is the already specified comparison to the ordinary tensor complex. -/
@[simp]
theorem complexSourceIso_app (K L : CochainComplex C ℤ) :
    (complexSourceIso (C := C)).hom.app (K, L) = (sourceFunctorObjIso K L).hom := by
  change (𝟙 _ ≫ 𝟙 _ ≫
      DerivedCategory.Qh.map (Functor.LaxMonoidal.μ (HomotopyCategory.quotient C (up ℤ)) K L) ≫
      𝟙 _ ≫ (DerivedCategory.quotientCompQhIso C).hom.app (K ⊗ L)) =
    DerivedCategory.Qh.map (Functor.LaxMonoidal.μ (HomotopyCategory.quotient C (up ℤ)) K L) ≫
      (DerivedCategory.quotientCompQhIso C).hom.app (K ⊗ L)
  simp

/-- Descend a specified augmented complex model to the homotopy tensor source.
The computation and augmentation determine its counit and all extension maps. -/
def replacementModel
    (R : CochainComplex C ℤ × CochainComplex C ℤ ⥤
      CochainComplex C ℤ × CochainComplex C ℤ)
    (η : R ⟶ 𝟭 _)
    (hη : ∀ A, (HomologicalComplex.quasiIso C (up ℤ)).prod
      (HomologicalComplex.quasiIso C (up ℤ)) (η.app A))
    (T : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C)
    (e : ((DerivedCategory.Q (C := C)).prod DerivedCategory.Q) ⋙ T ≅
      R ⋙ tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q)
    (hAug : ∀ A, IsIso ((tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q).map
      (η.app (R.obj A)))) :
    Functor.LeftDerived.Model (sourceFunctor (C := C))
      (localization (C := C)) (qis (C := C)) := by
  let q := complexQuotient (C := C)
  let V := (HomologicalComplex.homotopyEquivalences C (up ℤ)).prod
    (HomologicalComplex.homotopyEquivalences C (up ℤ))
  let U := (HomologicalComplex.quasiIso C (up ℤ)).prod
    (HomologicalComplex.quasiIso C (up ℤ))
  let e' := Functor.isoWhiskerRight (complexLocalizationIso (C := C)) T ≪≫ e ≪≫
    Functor.isoWhiskerLeft R (complexSourceIso (C := C)).symm
  letI : (q ⋙ localization (C := C)).IsLocalization U :=
    Functor.IsLocalization.of_iso U (complexLocalizationIso (C := C)).symm
  exact Functor.LeftDerived.Deformation.modelOnLocalizedSource q V
    (localization (C := C)) (qis (C := C)) U R η hη
    (sourceFunctor (C := C)) T e'
    (fun A ↦ (NatIso.isIso_map_iff (complexSourceIso (C := C)) _).mpr (hAug A))

/-- On complexes, the descended model's counit recovers exactly the supplied augmentation. -/
@[reassoc]
theorem replacementModel_counit_app
    (R : CochainComplex C ℤ × CochainComplex C ℤ ⥤
      CochainComplex C ℤ × CochainComplex C ℤ)
    (η : R ⟶ 𝟭 _)
    (hη : ∀ A, (HomologicalComplex.quasiIso C (up ℤ)).prod
      (HomologicalComplex.quasiIso C (up ℤ)) (η.app A))
    (T : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C)
    (e : ((DerivedCategory.Q (C := C)).prod DerivedCategory.Q) ⋙ T ≅
      R ⋙ tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q)
    (hAug : ∀ A, IsIso ((tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q).map
      (η.app (R.obj A)))) (K L : CochainComplex C ℤ) :
    T.map ((complexLocalizationIso (C := C)).inv.app (K, L)) ≫
        (replacementModel R η hη T e hAug).counit.app
          ((complexQuotient (C := C)).obj (K, L)) ≫
        (sourceFunctorObjIso K L).hom =
      e.hom.app (K, L) ≫ (tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q).map
        (η.app (K, L)) := by
  simp [replacementModel, Functor.LeftDerived.Deformation.modelOnLocalizedSource,
    Functor.LeftDerived.Deformation.counit, Localization.liftNatTrans_app,
    Category.assoc, ← Functor.map_comp, ← complexSourceIso_app]
  rw [DerivedCategory.Qh.map_comp]
  change T.map ((complexLocalizationIso (C := C)).inv.app (K, L)) ≫
      T.map ((complexLocalizationIso (C := C)).hom.app (K, L)) ≫
      e.hom.app (K, L) ≫ (complexSourceIso (C := C)).inv.app (R.obj (K, L)) ≫
      (complexQuotient (C := C) ⋙ sourceFunctor (C := C)).map (η.app (K, L)) ≫
      𝟙 _ ≫ (complexSourceIso (C := C)).hom.app (K, L) =
    e.hom.app (K, L) ≫ (tensor (CochainComplex C ℤ) ⋙ DerivedCategory.Q).map (η.app (K, L))
  simp only [Category.id_comp]
  rw [← Category.assoc, ← T.map_comp]
  simp only [Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  exact congrArg (fun f ↦ e.hom.app (K, L) ≫ f)
    (NatIso.naturality_1 (complexSourceIso (C := C)) (η.app (K, L)))


end ComplexModels

section Cohomology

variable [SymmetricCategory C] [MonoidalClosed C]

/-- The value on cycles of the ordinary tensor pairing. -/
noncomputable def tensorCycles (K L : CochainComplex C ℤ) (i j : ℤ) :
    K.cycles i ⊗ L.cycles j ⟶ (K ⊗ L).homology (i + j) :=
  HomologicalComplex.CohomologyCup.cycles (𝟙 (K ⊗ L)) i j

omit [HasDerivedCategory C] [HomotopyCategory.Koszul.TensorDescends (C := C)] in
/-- The tensor pairing kills boundaries in the second variable after currying. -/
theorem tensorCycles_boundary_right (K L : CochainComplex C ℤ) (i j : ℤ) :
    (L.sc j).toCycles ≫ MonoidalClosed.curry (tensorCycles K L i j) = 0 := by
  sorry

/-- Descend the tensor pairing in its second variable by the homology cokernel. -/
noncomputable def tensorHomologyRight (K L : CochainComplex C ℤ) (i j : ℤ) :
    K.cycles i ⊗ L.homology j ⟶ (K ⊗ L).homology (i + j) :=
  MonoidalClosed.uncurry
    ((L.sc j).descHomology (MonoidalClosed.curry (tensorCycles K L i j))
      (tensorCycles_boundary_right K L i j))

omit [HasDerivedCategory C] [HomotopyCategory.Koszul.TensorDescends (C := C)] in
/-- After the first descent, the tensor pairing also kills boundaries in the first variable. -/
theorem tensorCycles_boundary_left (K L : CochainComplex C ℤ) (i j : ℤ) :
    (K.sc i).toCycles ≫ MonoidalClosed.curry
      ((β_ (L.homology j) (K.cycles i)).hom ≫ tensorHomologyRight K L i j) = 0 := by
  sorry

/-- The ordinary cohomology product, defined by the two homology cokernels.
This construction applies to module sheaves as well as modules over a ring. -/
noncomputable def cochainProduct (K L : CochainComplex C ℤ) (i j : ℤ) :
    K.homology i ⊗ L.homology j ⟶ (K ⊗ L).homology (i + j) :=
  (β_ (K.homology i) (L.homology j)).hom ≫
    MonoidalClosed.uncurry
      ((K.sc i).descHomology
        (MonoidalClosed.curry
          ((β_ (L.homology j) (K.cycles i)).hom ≫ tensorHomologyRight K L i j))
        (tensorCycles_boundary_left K L i j))

section OrdinaryNaturality

set_option backward.isDefEq.respectTransparency false

open HomologicalComplex

omit [HasDerivedCategory C] [HomotopyCategory.Koszul.TensorDescends (C := C)] in
/-- The first homology quotient retains the prescribed value on cycles. -/
@[reassoc]
theorem tensorHomologyRight_π (K L : CochainComplex C ℤ) (i j : ℤ) :
    K.cycles i ◁ L.homologyπ j ≫ tensorHomologyRight K L i j =
      tensorCycles K L i j := by
  rw [tensorHomologyRight, ← MonoidalClosed.uncurry_natural_left]
  change MonoidalClosed.uncurry ((L.sc j).homologyπ ≫ _) = _
  rw [ShortComplex.π_descHomology, MonoidalClosed.uncurry_curry]

omit [HasDerivedCategory C] [HomotopyCategory.Koszul.TensorDescends (C := C)] in
/-- The ordinary product is characterized by its value on cycle representatives. -/
@[reassoc]
theorem cochainProduct_π (K L : CochainComplex C ℤ) (i j : ℤ) :
    (K.homologyπ i ⊗ₘ L.homologyπ j) ≫ cochainProduct K L i j =
      tensorCycles K L i j := by
  simp only [cochainProduct, ← Category.assoc]
  rw [BraidedCategory.braiding_naturality]
  rw [Category.assoc, MonoidalCategory.tensorHom_def, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left]
  change (β_ (K.cycles i) (L.cycles j)).hom ≫
    (L.homologyπ j ▷ K.cycles i) ≫
      MonoidalClosed.uncurry ((K.sc i).homologyπ ≫ _) = _
  rw [ShortComplex.π_descHomology, MonoidalClosed.uncurry_curry,
    BraidedCategory.braiding_naturality_left_assoc,
    tensorHomologyRight_π]
  simp

omit [HasDerivedCategory C] [HomotopyCategory.Koszul.TensorDescends (C := C)]
  [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄] in
/-- The tensor pairing on cycles is natural in both complex inputs. -/
theorem tensorCycles_naturality
    {K L K' L' : CochainComplex C ℤ} (f : K ⟶ K') (g : L ⟶ L') (i j : ℤ) :
    (cyclesMap f i ⊗ₘ cyclesMap g j) ≫ tensorCycles K' L' i j =
      tensorCycles K L i j ≫ homologyMap (f ⊗ₘ g) (i + j) := by
  rw [← cancel_mono ((K' ⊗ L').homologyι (i + j))]
  simp only [Category.assoc, homologyι_naturality, tensorCycles,
    HomologicalComplex.CohomologyCup.cycles, homology_π_ι, homology_π_ι_assoc, liftCycles_i_assoc,
    HomologicalComplex.id_f, p_opcyclesMap]
  erw [Category.id_comp, Category.id_comp]
  change (cyclesMap f i ⊗ₘ cyclesMap g j) ≫
      (K'.iCycles i ⊗ₘ L'.iCycles j) ≫
      ιTensorObj K' L' i j (i + j) rfl ≫ (K' ⊗ L').pOpcycles (i + j) =
    (K.iCycles i ⊗ₘ L.iCycles j) ≫
      ιTensorObj K L i j (i + j) rfl ≫
      (HomologicalComplex.tensorHom f g).f (i + j) ≫ (K' ⊗ L').pOpcycles (i + j)
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
    cyclesMap_i, cyclesMap_i, ← tensorHom_comp_tensorHom]
  simp [HomologicalComplex.tensorHom, HomologicalComplex.ιTensorObj,
    Category.assoc, MonoidalCategory.tensorHom_def]

omit [HasDerivedCategory C] [HomotopyCategory.Koszul.TensorDescends (C := C)] in
/-- The ordinary cohomology product is natural in both complex inputs. -/
theorem cochainProduct_naturality
    {K L K' L' : CochainComplex C ℤ} (f : K ⟶ K') (g : L ⟶ L') (i j : ℤ) :
    (homologyMap f i ⊗ₘ homologyMap g j) ≫ cochainProduct K' L' i j =
      cochainProduct K L i j ≫ homologyMap (f ⊗ₘ g) (i + j) := by
  letI := NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels
    (tensorRight (L.cycles j))
  letI := NormalMonoCategory.preservesEpimorphisms_of_preservesCokernels
    (tensorLeft (K.homology i))
  haveI : Epi (K.homologyπ i ▷ L.cycles j) :=
    inferInstanceAs (Epi ((tensorRight (L.cycles j)).map (K.homologyπ i)))
  haveI : Epi (K.homology i ◁ L.homologyπ j) :=
    inferInstanceAs (Epi ((tensorLeft (K.homology i)).map (L.homologyπ j)))
  haveI : Epi (K.homologyπ i ⊗ₘ L.homologyπ j) := by
    rw [tensorHom_def]
    infer_instance
  rw [← cancel_epi (K.homologyπ i ⊗ₘ L.homologyπ j)]
  rw [← Category.assoc, tensorHom_comp_tensorHom,
    homologyπ_naturality, homologyπ_naturality,
    ← tensorHom_comp_tensorHom, Category.assoc, cochainProduct_π,
    cochainProduct_π_assoc]
  exact tensorCycles_naturality f g i j

end OrdinaryNaturality

end Cohomology

/-- Transport the canonical derived-tensor counit to an isomorphic two-variable model. -/
noncomputable def counitOfIso [Has (C := C)]
    (T : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C)
    (e : functor (C := C) ≅ T) :
    localization (C := C) ⋙ T ⟶ sourceFunctor (C := C) :=
  Functor.whiskerLeft (localization (C := C)) e.inv ≫ counit (C := C)

/-- Any supplied two-variable left-derived model is canonically isomorphic to the total
left-derived tensor bifunctor. -/
noncomputable abbrev modelIso [Has (C := C)]
    (T : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C)
    (ε : localization (C := C) ⋙ T ⟶ sourceFunctor (C := C))
    [T.IsLeftDerivedFunctor ε (qis (C := C))] :
    functor (C := C) ≅ T :=
  T.leftDerivedUnique (functor (C := C))
    (counit (C := C)) ε (qis (C := C))

/-- The counit transported along the canonical model isomorphism is the supplied model
counit. -/
theorem counitOfIso_modelIso [Has (C := C)]
    (T : DerivedCategory C × DerivedCategory C ⥤ DerivedCategory C)
    (ε : localization (C := C) ⋙ T ⟶ sourceFunctor (C := C))
    [T.IsLeftDerivedFunctor ε (qis (C := C))] :
    counitOfIso T (modelIso T ε) = ε := by
  exact (Functor.leftDerivedNatTrans_fac T (functor (C := C)) ε
    (counit (C := C)) (qis (C := C)) (𝟙 (sourceFunctor (C := C)))).trans
      (Category.comp_id ε)

attribute [local instance] Functor.LeftDerived.Model.isLeftDerivedFunctor

set_option backward.isDefEq.respectTransparency false in
/-- The fixed canonical comparison identifies the actual counit on complexes. -/
@[reassoc]
theorem modelIso_counitAppOfQ [Has (C := C)]
    (M : Functor.LeftDerived.Model (sourceFunctor (C := C))
      (localization (C := C)) (qis (C := C))) (K L : CochainComplex C ℤ) :
    (modelIso M.functor M.counit).hom.app
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
      M.functor.map ((complexLocalizationIso (C := C)).inv.app (K, L)) ≫
      M.counit.app ((HomotopyCategory.quotient C (up ℤ)).obj K,
        (HomotopyCategory.quotient C (up ℤ)).obj L) ≫
      (sourceFunctorObjIso K L).hom = counitAppOfQ K L := by
  letI := M.isLeftDerived
  let A := (complexQuotient (C := C)).obj (K, L)
  have h : (modelIso M.functor M.counit).hom.app
      ((localization (C := C)).obj A) ≫ M.counit.app A = (counit (C := C)).app A := by
    simpa using NatTrans.congr_app
      (Functor.leftDerivedNatTrans_fac (functor (C := C)) M.functor
        (counit (C := C)) M.counit (qis (C := C)) (𝟙 (sourceFunctor (C := C)))) A
  have hn := (modelIso M.functor M.counit).hom.naturality
    ((complexLocalizationIso (C := C)).inv.app (K, L))
  change (functor (C := C)).map ((complexLocalizationIso (C := C)).inv.app (K, L)) ≫
      (modelIso M.functor M.counit).hom.app ((localization (C := C)).obj A) =
    (modelIso M.functor M.counit).hom.app
      (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
        M.functor.map ((complexLocalizationIso (C := C)).inv.app (K, L)) at hn
  calc
    _ = (functor (C := C)).map ((complexLocalizationIso (C := C)).inv.app (K, L)) ≫
        ((modelIso M.functor M.counit).hom.app ((localization (C := C)).obj A) ≫
          M.counit.app A) ≫ (sourceFunctorObjIso K L).hom := by
      rw [← Category.assoc, ← Category.assoc, ← hn]
      simp only [Category.assoc]
      rfl
    _ = _ := by rw [h]; rfl
end CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor
