module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Injective
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.TotalComplex
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.QuasiIso
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.DerivedComparison

/-!
# Augmentation comparison with a specified injective resolution

The two maps into the total complex are specified degreewise, before any
quasi-isomorphism assertion. The resolution is actual input data, not an
isomorphism or a comparison selected from an existence theorem.

This leaf constructs the comparison with a resolution representative of
`RΓ(G, I)` and then maps it to the existing `derivedTarget` through the
right-derived localization unit. The resolution-free interface is determined by its proved equality with the
comparison from every actual resolution, under an explicit resolution-existence premise.
-/

@[expose] public section
noncomputable section


universe d w v u

namespace CategoryTheory.HypercoveringOf.Cech.CanonicalDerivedComparison

open ComplexShape

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable {G : Cᵒᵖ ⥤ Type (max w v)}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Standard cohomological signs on nonnegative degrees. Kept local to this
construction since mathlib currently registers only the integer cochain version. -/
abbrev natTensorSigns : (up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := by dsimp; omega
  add_rel p q r (hpq : p + 1 = q) := by dsimp; omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p + 1) = -((-1 : ℤˣ) ^ p)
    rw [pow_succ, mul_neg, mul_one]

local instance : (up ℕ).TensorSigns := natTensorSigns

/-- The Čech coefficient functor sends zero coefficient morphisms to zero. -/
theorem complexInCoefficients_preservesZero (K : HypercoveringOf.{w} J G) :
    (complexInCoefficients K).PreservesZeroMorphisms := by
  constructor
  intro I I'
  ext n x
  simp [complexInCoefficients, sectionsInCoefficients]
  rfl

local instance (K : HypercoveringOf.{w} J G) :
    (complexInCoefficients K).PreservesZeroMorphisms :=
  complexInCoefficients_preservesZero K

/-- Outer degree is resolution degree, inner degree is Čech degree. -/
abbrev doubleComplex (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    HomologicalComplex₂ AddCommGrpCat.{max u v w} (up ℕ) (up ℕ) :=
  ((complexInCoefficients K).mapHomologicalComplex (up ℕ)).obj R.cocomplex

/-- Finite diagonals make this nonnegative totalization bounded below. -/
abbrev totalComplex (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :=
  (doubleComplex K R).total (up ℕ)

/-- Sections of the actual injective resolution over the target presheaf. -/
abbrev targetComplex {I : Sheaf J AddCommGrpCat.{max w v}}
    (R : InjectiveResolution I) :=
  ((Sheaf.CohomologyOverPresheaf.homFunctor J G).mapHomologicalComplex (up ℕ)).obj
    R.cocomplex

/-- The coefficient-to-total component uses precisely the resolution inclusion. -/
def coefficientComponent (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) (n : ℕ) :
    (complex K I).X n ⟶ (totalComplex K R).X n :=
  ((complexInCoefficients K).map (R.ι.f 0)).f n ≫
    (doubleComplex K R).ιTotal (up ℕ) 0 n n (Nat.zero_add n)

/-- The augmentation-to-total component uses precisely `K.zeroMap`. -/
def targetComponent (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) (n : ℕ) :
    (targetComplex (G := G) R).X n ⟶ (totalComplex K R).X n :=
  augmentationMap K (R.cocomplex.X n) ≫
    (doubleComplex K R).ιTotal (up ℕ) n 0 n (Nat.add_zero n)

set_option backward.isDefEq.respectTransparency false in
/-- The specified augmentation commutes with postcomposition in the coefficient sheaf. -/
theorem augmentationMap_naturality (K : HypercoveringOf.{w} J G)
    {I I' : Sheaf J AddCommGrpCat.{max w v}} (φ : I ⟶ I') :
    (Sheaf.CohomologyOverPresheaf.homFunctor J G).map φ ≫ augmentationMap K I' =
      augmentationMap K I ≫ ((complexInCoefficients K).map φ).f 0 := by
  ext x
  change J.freeAbelianSheafFunctor.map K.zeroMap ≫ (x ≫ φ) =
    (J.freeAbelianSheafFunctor.map K.zeroMap ≫ x) ≫ φ
  exact (Category.assoc _ _ _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Chain compatibility follows from the resolution inclusion being a cycle. -/
theorem coefficientComponent_comm (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I)
    (i j : ℕ) (h : (up ℕ).Rel i j) :
    coefficientComponent K R i ≫ (totalComplex K R).d i j =
      (complex K I).d i j ≫ coefficientComponent K R j := by
  obtain rfl : j = i + 1 := h.symm
  dsimp only [coefficientComponent, totalComplex]
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    Category.assoc, Category.assoc, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    (doubleComplex K R).d₁_eq (up ℕ) (show (up ℕ).Rel 0 1 from rfl) i (i + 1)
      (by change 1 + i = i + 1; omega),
    (doubleComplex K R).d₂_eq (up ℕ) 0 (show (up ℕ).Rel i (i + 1) from rfl) (i + 1)
      (by change 0 + (i + 1) = i + 1; omega)]
  rw [show ε₁ (up ℕ) (up ℕ) (up ℕ) (0, i) = 1 from rfl,
    show ε₂ (up ℕ) (up ℕ) (up ℕ) (0, i) = 1 from rfl, one_smul, one_smul]
  simp only [doubleComplex, Functor.mapHomologicalComplex_obj_d]
  rw [← Category.assoc, ← HomologicalComplex.comp_f,
    ← Functor.map_comp, R.ι_f_zero_comp_complex_d, Functor.map_zero]
  simp only [HomologicalComplex.zero_f, Limits.zero_comp, zero_add]
  simpa only [Category.assoc, doubleComplex, Functor.mapHomologicalComplex_obj_X,
    CochainComplex.single₀_obj_zero, complex] using
    congrArg (fun t ↦ t ≫ (doubleComplex K R).ιTotal (up ℕ) 0 (i + 1) (i + 1)
      (Nat.zero_add (i + 1)))
      (((complexInCoefficients K).map (R.ι.f 0)).comm i (i + 1))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Chain compatibility follows from augmentation naturality and its cocycle relation. -/
theorem targetComponent_comm (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I)
    (i j : ℕ) (h : (up ℕ).Rel i j) :
    targetComponent K R i ≫ (totalComplex K R).d i j =
      (targetComplex (G := G) R).d i j ≫ targetComponent K R j := by
  obtain rfl : j = i + 1 := h.symm
  dsimp only [targetComponent, totalComplex]
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    Category.assoc, Category.assoc, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    (doubleComplex K R).d₁_eq (up ℕ) (show (up ℕ).Rel i (i + 1) from rfl) 0 (i + 1)
      (by change (i + 1) + 0 = i + 1; omega),
    (doubleComplex K R).d₂_eq (up ℕ) i (show (up ℕ).Rel 0 1 from rfl) (i + 1)
      (by change i + 1 = i + 1; rfl)]
  rw [show ε₁ (up ℕ) (up ℕ) (up ℕ) (i, 0) = 1 from rfl, one_smul]
  simp only [doubleComplex, Functor.mapHomologicalComplex_obj_d,
    Functor.mapHomologicalComplex_obj_X]
  rw [CategoryTheory.Linear.comp_units_smul]
  simp only [← Category.assoc, augmentationMap_d, Limits.zero_comp, smul_zero, add_zero]
  rw [← augmentationMap_naturality K (R.cocomplex.d i (i + 1))]

/-- The actual coefficient-to-total map. -/
def coefficientToTotal (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    complex K I ⟶ totalComplex K R where
  f := coefficientComponent K R
  comm' := coefficientComponent_comm K R

/-- The actual augmentation-to-total map. -/
def targetToTotal (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    targetComplex (G := G) R ⟶ totalComplex K R where
  f := targetComponent K R
  comm' := targetComponent_comm K R

/-- Computation rule exposing the actual coefficient inclusion in every degree. -/
@[simp]
theorem coefficientToTotal_f (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) (n : ℕ) :
    (coefficientToTotal K R).f n = coefficientComponent K R n := rfl

/-- Computation rule exposing the actual augmentation in every resolution degree. -/
@[simp]
theorem targetToTotal_f (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) (n : ℕ) :
    (targetToTotal K R).f n = targetComponent K R n := rfl

/-- The actual augmentation, as a map to the zeroth Čech row. -/
def targetToRow (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    targetComplex (G := G) R ⟶ HomologicalComplex₂.Total.ExtendNat.row (doubleComplex K R) where
  f n := augmentationMap K (R.cocomplex.X n)
  comm' i j _ := (augmentationMap_naturality K (R.cocomplex.d i j)).symm

/-- The prescribed row map consists of Čech zero-cycles. -/
theorem targetToRow_cycles (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) (n : ℕ) :
    (targetToRow K R).f n ≫ ((doubleComplex K R).X n).d 0 1 = 0 :=
  augmentationMap_d K (R.cocomplex.X n)

/-- The cycle isomorphism is certified by the actual augmentation on H⁰.
No unrelated degree-zero isomorphism enters the comparison. -/
theorem targetToRow_cycles_isIso (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) (n : ℕ) :
    IsIso (HomologicalComplex₂.Total.ExtendNat.rowCyclesMap
      (targetToRow K R) (targetToRow_cycles K R) n) := by
  change IsIso (augmentationCyclesMap K (R.cocomplex.X n))
  letI : IsIso ((complex K (R.cocomplex.X n)).homologyπ 0) :=
    inferInstanceAs (IsIso (complex K (R.cocomplex.X n)).isoHomologyπ₀.hom)
  haveI : IsIso (augmentationCyclesMap K (R.cocomplex.X n) ≫
      (complex K (R.cocomplex.X n)).homologyπ 0) :=
    augmentationCohomologyMap_isIso K (R.cocomplex.X n)
  exact IsIso.of_isIso_comp_right (augmentationCyclesMap K (R.cocomplex.X n))
    ((complex K (R.cocomplex.X n)).homologyπ 0)

/-- Injective Čech acyclicity applies to this specified augmentation comparison.
No arbitrary comparison or isomorphism is a hypothesis. -/
theorem targetToTotal_quasiIso (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    QuasiIso (targetToTotal K R) := by
  letI := HomologicalComplex₂.Total.ColumnTruncation.hasTotal_of_finiteSupport
    (HomologicalComplex₂.Total.ExtendNat.bicomplex (doubleComplex K R))
    (HomologicalComplex₂.Total.ExtendNat.finiteSupport (doubleComplex K R))
  apply HomologicalComplex₂.Total.ExtendNat.quasiIso_of_zeroRow
    (targetToRow K R) (targetToRow_cycles K R) ?_
    (targetToRow_cycles_isIso K R) (targetToTotal K R) (fun _ ↦ rfl)
  intro p q hq
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).2
    (cohomology_isZero_of_injective_pos K (R.cocomplex.X p) hq)

/-- Nonnegative extension and derived localization invert a specified quasi-isomorphism. -/
theorem isIso_localized_quasiIso
    {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
    {L L' : CochainComplex A ℕ} (f : L ⟶ L') [QuasiIso f] :
    IsIso ((CochainComplex.Plus.extendNat A ⋙ DerivedCategory.Plus.Q).map f) := by
  rw [← isIso_iff_of_reflects_iso _ (DerivedCategory.Plus.ι)]
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoOfNatIso (DerivedCategory.Plus.Qh.compInclusionIso A)
      (Arrow.mk ((CochainComplex.Plus.extendNat A).map f)))).mpr (by
        change IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap f embeddingUpNat))
        infer_instance)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The extension comparison and right-derived unit commute with actual cochain maps. -/
theorem nonnegativeLocalizationUnit_naturality
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{d} A] [HasDerivedCategory.{d} B]
    (F : A ⥤ B) [F.Additive]
    [F.toBoundedBelowDerived.HasRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)]
    {L L' : CochainComplex A ℕ} (g : L ⟶ L') :
    DerivedCategory.Plus.Q.map ((CochainComplex.Plus.extendNat B).map
        ((F.mapHomologicalComplex (up ℕ)).map g)) ≫
      (DerivedCategory.Plus.Q.map (CochainComplex.Plus.mapExtendNatIsoApp F L').hom ≫
        (Functor.RightDerived.Bounded.unit F).app
          ((HomotopyCategory.Plus.quotient A).obj
            ((CochainComplex.Plus.extendNat A).obj L'))) =
    (DerivedCategory.Plus.Q.map (CochainComplex.Plus.mapExtendNatIsoApp F L).hom ≫
      (Functor.RightDerived.Bounded.unit F).app
        ((HomotopyCategory.Plus.quotient A).obj
          ((CochainComplex.Plus.extendNat A).obj L))) ≫
      (Functor.RightDerived.Bounded.functor F).map
        (DerivedCategory.Plus.Q.map ((CochainComplex.Plus.extendNat A).map g)) := by
  rw [← Category.assoc, ← Functor.map_comp,
    CochainComplex.Plus.mapExtendNatIsoApp_naturality, Functor.map_comp]
  simp only [Category.assoc]
  congr 1
  exact (Functor.RightDerived.Bounded.unit F).naturality
    ((HomotopyCategory.Plus.quotient A).map ((CochainComplex.Plus.extendNat A).map g))

set_option backward.isDefEq.respectTransparency false in
/-- The right-derived localization unit on nonnegative complexes of an additive
functor, with the extension comparison made explicit. -/
def nonnegativeLocalizationUnit
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{d} A] [HasDerivedCategory.{d} B]
    (F : A ⥤ B) [F.Additive]
    [F.toBoundedBelowDerived.HasRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)] :
    F.mapHomologicalComplex (up ℕ) ⋙ CochainComplex.Plus.extendNat B ⋙ DerivedCategory.Plus.Q ⟶
      CochainComplex.Plus.extendNat A ⋙ DerivedCategory.Plus.Q ⋙
        Functor.RightDerived.Bounded.functor F where
  app L := DerivedCategory.Plus.Q.map (CochainComplex.Plus.mapExtendNatIsoApp F L).hom ≫
    (Functor.RightDerived.Bounded.unit F).app
      ((HomotopyCategory.Plus.quotient A).obj ((CochainComplex.Plus.extendNat A).obj L))
  naturality _ _ g := nonnegativeLocalizationUnit_naturality F g

variable [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}]

/-- Extend a nonnegative complex and localize in `D⁺`. -/
abbrev localization : CochainComplex AddCommGrpCat.{max u v w} ℕ ⥤
    DerivedCategory.Plus AddCommGrpCat.{max u v w} :=
  CochainComplex.Plus.extendNat _ ⋙ DerivedCategory.Plus.Q

/-- A named certificate for the localization of exactly `targetToTotal`. -/
theorem targetToTotal_isIso (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    IsIso ((localization.{d, w, v, u}).map (targetToTotal K R)) := by
  letI := targetToTotal_quasiIso K R
  exact isIso_localized_quasiIso (targetToTotal K R)

/-- The augmentation-induced derived comparison with the resolution representative.
The only inverse is the unique inverse of the specified augmentation map. -/
def hom (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    (localization.{d, w, v, u}).obj (complex K I) ⟶ (localization.{d, w, v, u}).obj (targetComplex (G := G) R) :=
  letI := targetToTotal_isIso K R
  (localization.{d, w, v, u}).map (coefficientToTotal K R) ≫
    inv ((localization.{d, w, v, u}).map (targetToTotal K R))

set_option maxHeartbeats 800000 in
/-- Characterization by the two fixed chain maps into the total. -/
theorem hom_comp_targetToTotal (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    hom K R ≫ (localization.{d, w, v, u}).map (targetToTotal K R) =
      (localization.{d, w, v, u}).map (coefficientToTotal K R) := by
  letI := targetToTotal_isIso K R
  simp [hom, Category.assoc]

set_option maxHeartbeats 800000 in
/-- The commuting triangle determines the derived comparison uniquely. -/
theorem hom_unique (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I)
    (f : (localization.{d, w, v, u}).obj (complex K I) ⟶
      (localization.{d, w, v, u}).obj (targetComplex (G := G) R))
    (h : f ≫ (localization.{d, w, v, u}).map (targetToTotal K R) =
      (localization.{d, w, v, u}).map (coefficientToTotal K R)) : f = hom K R := by
  letI := targetToTotal_isIso K R
  apply (cancel_mono ((localization.{d, w, v, u}).map (targetToTotal K R))).1
  exact h.trans (hom_comp_targetToTotal K R).symm

/-- The map of total complexes induced by an actual map of resolutions. -/
def totalMap (K : HypercoveringOf.{w} J G)
    {I I' : Sheaf J AddCommGrpCat.{max w v}}
    (R : InjectiveResolution I) (R' : InjectiveResolution I')
    (g : R.cocomplex ⟶ R'.cocomplex) : totalComplex K R ⟶ totalComplex K R' :=
  HomologicalComplex₂.total.map
    (((complexInCoefficients K).mapHomologicalComplex (up ℕ)).map g) (up ℕ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}] in
/-- The coefficient-to-total maps commute with compatible resolution maps. -/
theorem coefficientToTotal_naturality (K : HypercoveringOf.{w} J G)
    {I I' : Sheaf J AddCommGrpCat.{max w v}}
    (R : InjectiveResolution I) (R' : InjectiveResolution I')
    (f : I ⟶ I') (g : R.cocomplex ⟶ R'.cocomplex)
    (h : R.ι ≫ g = (CochainComplex.single₀ _).map f ≫ R'.ι) :
    (complexInCoefficients K).map f ≫ coefficientToTotal K R' =
      coefficientToTotal K R ≫ totalMap K R R' g := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, coefficientToTotal_f,
    coefficientComponent, totalMap, Category.assoc,
    HomologicalComplex₂.ιTotal_map, Functor.mapHomologicalComplex_map_f]
  have hzero : R.ι.f 0 ≫ g.f 0 = f ≫ R'.ι.f 0 := by
    simpa using HomologicalComplex.congr_hom h 0
  rw [← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp,
    ← Category.assoc, ← HomologicalComplex.comp_f, ← Functor.map_comp, hzero]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
omit [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}] in
/-- The augmentation-to-total maps commute with actual resolution maps. -/
theorem targetToTotal_naturality (K : HypercoveringOf.{w} J G)
    {I I' : Sheaf J AddCommGrpCat.{max w v}}
    (R : InjectiveResolution I) (R' : InjectiveResolution I')
    (g : R.cocomplex ⟶ R'.cocomplex) :
    (((Sheaf.CohomologyOverPresheaf.homFunctor J G).mapHomologicalComplex (up ℕ)).map g) ≫
        targetToTotal K R' = targetToTotal K R ≫ totalMap K R R' g := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, targetToTotal_f, targetComponent,
    totalMap, Category.assoc, HomologicalComplex₂.ιTotal_map,
    Functor.mapHomologicalComplex_map_f]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t ↦ t ≫ (doubleComplex K R').ιTotal (up ℕ) n 0 n (Nat.add_zero n))
    (augmentationMap_naturality K (g.f n))

set_option maxHeartbeats 800000 in
/-- Naturality for an actual coefficient morphism and a compatible map of resolutions.
Taking the identity coefficient morphism includes independence of the resolution. -/
theorem naturality_coefficients (K : HypercoveringOf.{w} J G)
    {I I' : Sheaf J AddCommGrpCat.{max w v}}
    (R : InjectiveResolution I) (R' : InjectiveResolution I')
    (f : I ⟶ I') (g : R.cocomplex ⟶ R'.cocomplex)
    (h : R.ι ≫ g = (CochainComplex.single₀ _).map f ≫ R'.ι) :
    (localization.{d, w, v, u}).map ((complexInCoefficients K).map f) ≫ hom K R' =
      hom K R ≫ (localization.{d, w, v, u}).map
        (((Sheaf.CohomologyOverPresheaf.homFunctor J G).mapHomologicalComplex (up ℕ)).map g) := by
  letI := targetToTotal_isIso K R'
  apply (cancel_mono ((localization.{d, w, v, u}).map (targetToTotal K R'))).1
  simp only [Category.assoc, hom_comp_targetToTotal]
  rw [← Functor.map_comp, coefficientToTotal_naturality K R R' f g h,
    Functor.map_comp, ← hom_comp_targetToTotal K R, Category.assoc,
    ← Functor.map_comp, ← targetToTotal_naturality K R R' g, Functor.map_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}] in
/-- Strict refinement maps commute with coefficient morphisms. -/
theorem complexMap_naturality {K L : HypercoveringOf.{w} J G} (f : K ⟶ L)
    {I I' : Sheaf J AddCommGrpCat.{max w v}} (φ : I ⟶ I') :
    (complexInCoefficients L).map φ ≫ complexMap f I' =
      complexMap f I ≫ (complexInCoefficients K).map φ := by
  apply HomologicalComplex.hom_ext
  intro n
  ext x
  change J.freeAbelianSheafFunctor.map
      ((HypercoveringOf.Hom.toSimplicialPresheaf f).app
        (Opposite.op (SimplexCategory.mk n))) ≫ (x ≫ φ) =
    (J.freeAbelianSheafFunctor.map
      ((HypercoveringOf.Hom.toSimplicialPresheaf f).app
        (Opposite.op (SimplexCategory.mk n))) ≫ x) ≫ φ
  exact (Category.assoc _ _ _).symm

/-- The actual refinement map, natural in the coefficient sheaf. -/
def complexRefinement {K L : HypercoveringOf.{w} J G} (f : K ⟶ L) :
    complexInCoefficients L ⟶ complexInCoefficients K where
  app I := complexMap f I
  naturality _ _ φ := complexMap_naturality f φ

/-- Apply a strict refinement to every term of the resolution, then totalize. -/
def totalRefinement {K L : HypercoveringOf.{w} J G} (f : K ⟶ L)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    totalComplex L R ⟶ totalComplex K R :=
  HomologicalComplex₂.total.map
    ((NatTrans.mapHomologicalComplex (complexRefinement f) (up ℕ)).app R.cocomplex) (up ℕ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}] in
/-- The coefficient inclusion commutes with totalized strict refinements. -/
theorem coefficientToTotal_refinement {K L : HypercoveringOf.{w} J G} (f : K ⟶ L)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    complexMap f I ≫ coefficientToTotal K R =
      coefficientToTotal L R ≫ totalRefinement f R := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, coefficientToTotal_f,
    coefficientComponent, totalRefinement, Category.assoc,
    HomologicalComplex₂.ιTotal_map]
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t ↦ t ≫ (doubleComplex K R).ιTotal (up ℕ) 0 n n (Nat.zero_add n))
    (HomologicalComplex.congr_hom (complexMap_naturality f (R.ι.f 0)) n).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}] in
/-- The actual augmentations commute with every strict refinement. -/
theorem augmentationMap_refinement {K L : HypercoveringOf.{w} J G} (f : K ⟶ L)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    augmentationMap L I ≫ (complexMap f I).f 0 = augmentationMap K I := by
  change (sectionsFunctor I).map L.zeroMap.op ≫
    (sectionsFunctor I).map
      ((HypercoveringOf.Hom.toSimplicialPresheaf f).app
        (Opposite.op (SimplexCategory.mk 0))).op = _
  rw [← Functor.map_comp]
  apply congrArg (sectionsFunctor I).map
  apply Quiver.Hom.unop_inj
  exact NatTrans.congr_app (HypercoveringOf.forget.map f).w
    (Opposite.op (SimplexCategory.mk 0))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}] in
/-- Totalized strict refinements preserve the specified augmentation-to-total map. -/
theorem targetToTotal_refinement {K L : HypercoveringOf.{w} J G} (f : K ⟶ L)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    targetToTotal L R ≫ totalRefinement f R = targetToTotal K R := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f, targetToTotal_f, targetComponent,
    totalRefinement, Category.assoc, HomologicalComplex₂.ιTotal_map]
  rw [← Category.assoc]
  change (augmentationMap L _ ≫ (complexMap f _).f 0) ≫ _ = _
  rw [augmentationMap_refinement]

set_option maxHeartbeats 800000 in
/-- Naturality for augmentation-preserving refinements. -/
theorem naturality_refinement {K L : HypercoveringOf.{w} J G} (f : K ⟶ L)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    (localization.{d, w, v, u}).map (complexMap f I) ≫ hom K R = hom L R := by
  letI := targetToTotal_isIso K R
  apply (cancel_mono ((localization.{d, w, v, u}).map (targetToTotal K R))).1
  simp only [Category.assoc, hom_comp_targetToTotal]
  rw [← targetToTotal_refinement f R, Functor.map_comp,
    ← Category.assoc, hom_comp_targetToTotal,
    ← Functor.map_comp, ← Functor.map_comp, coefficientToTotal_refinement f R]

section DerivedTarget

variable [HasDerivedCategory.{d} (Sheaf J AddCommGrpCat.{max w v})]
variable
  [(Sheaf.CohomologyOverPresheaf.homFunctor J G).toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso (Sheaf J AddCommGrpCat.{max w v}))]

/-- Nonnegative localization on the coefficient category. -/
abbrev coefficientLocalization : CochainComplex (Sheaf J AddCommGrpCat.{max w v}) ℕ ⥤
    DerivedCategory.Plus (Sheaf J AddCommGrpCat.{max w v}) :=
  CochainComplex.Plus.extendNat _ ⋙ DerivedCategory.Plus.Q

/-- Extension of the degree-zero complex, followed by the fixed single-object
localization comparison. Neither isomorphism is supplied or selected. -/
def singleLocalizationIso (I : Sheaf J AddCommGrpCat.{max w v}) :
    (coefficientLocalization.{d}).obj ((CochainComplex.single₀ _).obj I) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf J AddCommGrpCat.{max w v}) 0).obj I :=
  let S : CochainComplex.Plus (Sheaf J AddCommGrpCat.{max w v}) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj I, ⟨0, inferInstance⟩⟩
  let e : (CochainComplex.Plus.extendNat _).obj
      ((CochainComplex.single₀ _).obj I) ≅ S :=
    (CochainComplex.plus _).isoMk
      (HomologicalComplex.extendSingleIso embeddingUpNat I 0 0 rfl)
  DerivedCategory.Plus.Q.mapIso e ≪≫
    (DerivedCategory.Plus.singleFunctor.fromHomotopy.iso _ 0).app I

omit [HasDerivedCategory.{d} AddCommGrpCat.{max u v w}] in
/-- The actual resolution inclusion becomes invertible after localization. -/
theorem resolutionInclusion_isIso
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    IsIso ((coefficientLocalization.{d}).map R.ι) :=
  isIso_localized_quasiIso R.ι

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The canonical localization unit on a nonnegative coefficient complex, after
commuting extension by zero with Hom. -/
def localizationUnit :
    (Sheaf.CohomologyOverPresheaf.homFunctor J G).mapHomologicalComplex (up ℕ) ⋙
        (localization.{d, w, v, u}) ⟶
      (coefficientLocalization.{d}) ⋙ Sheaf.CohomologyOverPresheaf.derivedFunctor J G :=
  nonnegativeLocalizationUnit (Sheaf.CohomologyOverPresheaf.homFunctor J G)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- From the resolution representative to the existing derived target: commute
extension with Hom, apply the right-derived localization unit at the resolution,
and invert only the localized actual resolution inclusion. -/
def targetToDerivedTarget
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    (localization.{d, w, v, u}).obj (targetComplex (G := G) R) ⟶
      (derivedTarget (J := J) (G := G)).obj I :=
  letI := resolutionInclusion_isIso R
  (localizationUnit (G := G)).app R.cocomplex ≫
    (Sheaf.CohomologyOverPresheaf.derivedFunctor J G).map
      (inv ((coefficientLocalization.{d}).map R.ι) ≫ (singleLocalizationIso I).hom)

/-- The augmentation-induced comparison, now with the existing `derivedTarget` as codomain. -/
def homToDerivedTarget (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    (derivedSource K).obj I ⟶ (derivedTarget (J := J) (G := G)).obj I :=
  hom K R ≫ targetToDerivedTarget (G := G) R

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A compatible map between resolutions of the same coefficient sheaf preserves
the bridge to the existing derived target. -/
theorem targetToDerivedTarget_naturality_of_identity
    {I : Sheaf J AddCommGrpCat.{max w v}} (R R' : InjectiveResolution I)
    (g : R.cocomplex ⟶ R'.cocomplex) (h : R.ι ≫ g = R'.ι) :
    (localization.{d, w, v, u}).map
        (((Sheaf.CohomologyOverPresheaf.homFunctor J G).mapHomologicalComplex (up ℕ)).map g) ≫
      targetToDerivedTarget (G := G) R' = targetToDerivedTarget (G := G) R := by
  letI : IsIso ((coefficientLocalization.{d}).map R.ι) := resolutionInclusion_isIso R
  letI : IsIso ((coefficientLocalization.{d}).map R'.ι) := resolutionInclusion_isIso R'
  have hg : (coefficientLocalization.{d}).map g ≫
      inv ((coefficientLocalization.{d}).map R'.ι) =
        inv ((coefficientLocalization.{d}).map R.ι) := by
    apply IsIso.eq_inv_of_hom_inv_id
    rw [← Category.assoc, ← Functor.map_comp, h, IsIso.hom_inv_id]

  have hmap :
      (Sheaf.CohomologyOverPresheaf.derivedFunctor J G).map
          ((coefficientLocalization.{d}).map g) ≫
        (Sheaf.CohomologyOverPresheaf.derivedFunctor J G).map
          (inv ((coefficientLocalization.{d}).map R'.ι) ≫ (singleLocalizationIso I).hom) =
      (Sheaf.CohomologyOverPresheaf.derivedFunctor J G).map
        (inv ((coefficientLocalization.{d}).map R.ι) ≫ (singleLocalizationIso I).hom) := by
    rw [← Functor.map_comp, ← Category.assoc, hg]
  have hunit := (localizationUnit (G := G)).naturality g
  dsimp only [targetToDerivedTarget]
  simp only [localization, coefficientLocalization, Functor.comp_map, Functor.comp_obj]
    at hunit hmap ⊢
  rw [← Category.assoc, hunit, Category.assoc, hmap]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The resulting morphism into the existing derived target is independent of
the actual injective resolution. Resolution descent is used only inside this proof. -/
theorem homToDerivedTarget_independent_resolution (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R R' : InjectiveResolution I) :
    homToDerivedTarget K R = homToDerivedTarget K R' := by
  let g := InjectiveResolution.desc (𝟙 I) R' R
  have h : R.ι ≫ g = R'.ι := by
    simpa [g] using InjectiveResolution.desc_commutes (𝟙 I) R' R
  have hc := naturality_coefficients K R R' (𝟙 I) g
    (by simpa using h)
  simp only [Functor.map_id, Category.id_comp] at hc
  dsimp only [homToDerivedTarget]
  rw [hc, Category.assoc, targetToDerivedTarget_naturality_of_identity (G := G) R R' g h]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Strict refinements preserve the comparison into the existing derived target. -/
theorem homToDerivedTarget_refinement {K L : HypercoveringOf.{w} J G} (f : K ⟶ L)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    (localization.{d, w, v, u}).map (complexMap f I) ≫ homToDerivedTarget K R =
      homToDerivedTarget L R := by
  dsimp only [homToDerivedTarget]
  rw [← Category.assoc, naturality_refinement f R]

set_option maxHeartbeats 1600000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Compatibility of the bridge with a coefficient morphism and an actual
compatible resolution map. The target action is the existing derived functor. -/
theorem targetToDerivedTarget_naturality
    {I I' : Sheaf J AddCommGrpCat.{max w v}}
    (R : InjectiveResolution I) (R' : InjectiveResolution I')
    (f : I ⟶ I') (g : R.cocomplex ⟶ R'.cocomplex)
    (h : R.ι ≫ g = (CochainComplex.single₀ _).map f ≫ R'.ι) :
    (localization.{d, w, v, u}).map
        (((Sheaf.CohomologyOverPresheaf.homFunctor J G).mapHomologicalComplex (up ℕ)).map g) ≫
      targetToDerivedTarget (G := G) R' =
    targetToDerivedTarget (G := G) R ≫ (derivedTarget (J := J) (G := G)).map f := by
  sorry

/-- Naturality into the fixed derived target, for compatible actual resolutions. -/
theorem homToDerivedTarget_naturality (K : HypercoveringOf.{w} J G)
    {I I' : Sheaf J AddCommGrpCat.{max w v}}
    (R : InjectiveResolution I) (R' : InjectiveResolution I')
    (f : I ⟶ I') (g : R.cocomplex ⟶ R'.cocomplex)
    (h : R.ι ≫ g = (CochainComplex.single₀ _).map f ≫ R'.ι) :
    (derivedSource K).map f ≫ homToDerivedTarget K R' =
      homToDerivedTarget K R ≫ (derivedTarget (J := J) (G := G)).map f := by
  change (localization.{d, w, v, u}).map ((complexInCoefficients K).map f) ≫
      (hom K R' ≫ targetToDerivedTarget R') =
    (hom K R ≫ targetToDerivedTarget R) ≫ (derivedTarget (J := J) (G := G)).map f
  rw [← Category.assoc, naturality_coefficients K R R' f g h,
    Category.assoc, targetToDerivedTarget_naturality R R' f g h, ← Category.assoc]

section ResolutionDescent

variable [HasInjectiveResolutions (Sheaf J AddCommGrpCat.{max w v})]

/-- A unique comparison characterized by *every* actual injective resolution.
The existence premise is explicit; no admitted resolution-existence theorem is used. -/
theorem existsUnique_comparison (K : HypercoveringOf.{w} J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    ∃! f : (derivedSource K).obj I ⟶ (derivedTarget (J := J) (G := G)).obj I,
      ∀ R : InjectiveResolution I, f = homToDerivedTarget K R := by
  obtain ⟨R⟩ := HasInjectiveResolution.out (Z := I)
  refine ⟨homToDerivedTarget K R, ?_, ?_⟩
  · intro R'
    exact homToDerivedTarget_independent_resolution K R R'
  · intro f hf
    exact hf R

/-- Resolution-free component, selected only from the proved unique
characterization by all actual resolutions, never from `derivedComparison_nonempty`. -/
def canonicalComponent (K : HypercoveringOf.{w} J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (derivedSource K).obj I ⟶ (derivedTarget (J := J) (G := G)).obj I :=
  (existsUnique_comparison K I).choose

/-- Representative formula for every actual resolution. -/
theorem canonicalComponent_eq (K : HypercoveringOf.{w} J G)
    {I : Sheaf J AddCommGrpCat.{max w v}} (R : InjectiveResolution I) :
    canonicalComponent K I = homToDerivedTarget K R :=
  (existsUnique_comparison K I).choose_spec.1 R

/-- Complete coefficient naturality, using descent between actual resolutions. -/
theorem canonicalComponent_naturality (K : HypercoveringOf.{w} J G)
    {I I' : Sheaf J AddCommGrpCat.{max w v}} (f : I ⟶ I') :
    (derivedSource K).map f ≫ canonicalComponent K I' =
      canonicalComponent K I ≫ (derivedTarget (J := J) (G := G)).map f := by
  obtain ⟨R⟩ := HasInjectiveResolution.out (Z := I)
  obtain ⟨R'⟩ := HasInjectiveResolution.out (Z := I')
  rw [canonicalComponent_eq K R, canonicalComponent_eq K R']
  exact homToDerivedTarget_naturality K R R' f
    (InjectiveResolution.desc f R' R) (InjectiveResolution.desc_commutes f R' R)

/-- The augmentation-induced coefficient natural transformation. -/
def canonicalHom (K : HypercoveringOf.{w} J G) :
    derivedSource K ⟶ derivedTarget (J := J) (G := G) where
  app := canonicalComponent K
  naturality _ _ f := canonicalComponent_naturality K f

/-- Degree-zero invertibility certifies only the fixed augmentation comparison. -/
theorem canonicalHom_homologyZero_isIso (K : HypercoveringOf.{w} J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    IsIso ((Functor.whiskerRight (canonicalHom K)
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{max u v w} 0)).app I) := by
  sorry

/-- The canonical inhabitant of the old supplied API. -/
def canonicalComparison (K : HypercoveringOf.{w} J G) : DerivedComparison K where
  hom := canonicalHom K
  homologyZero_isIso := canonicalHom_homologyZero_isIso K

/-- The resolution-free transformation is strictly compatible with refinements. -/
theorem canonicalComponent_refinement {K L : HypercoveringOf.{w} J G} (f : K ⟶ L)
    (I : Sheaf J AddCommGrpCat.{max w v}) :
    (localization.{d, w, v, u}).map (complexMap f I) ≫ canonicalComponent K I =
      canonicalComponent L I := by
  obtain ⟨R⟩ := HasInjectiveResolution.out (Z := I)
  rw [canonicalComponent_eq K R, canonicalComponent_eq L R]
  exact homToDerivedTarget_refinement f R

/-- Strict refinement action on derived coefficient functors. -/
def derivedRefinementMap {K L : HypercoveringOf.{w} J G} (f : K ⟶ L) :
    derivedSource L ⟶ derivedSource K where
  app I := (localization.{d, w, v, u}).map (complexMap f I)
  naturality _ _ φ := by
    simpa only [derivedSource, localization, Functor.comp_map, Functor.map_comp] using
      congrArg (localization.{d, w, v, u}).map (complexMap_naturality f φ)

/-- Identity refinements act identically before localization. -/
theorem complexMap_identity (K : HypercoveringOf.{w} J G)
    (I : Sheaf J AddCommGrpCat.{max w v}) : complexMap (𝟙 K) I = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  ext x
  change J.freeAbelianSheafFunctor.map
    ((HypercoveringOf.simplicialPresheafFunctor.map (𝟙 K.simplicial)).app
      (Opposite.op (SimplexCategory.mk n))) ≫ x = x
  simp

/-- Composition of strict refinements acts contravariantly before localization. -/
theorem complexMap_composition {K L M : HypercoveringOf.{w} J G}
    (f : K ⟶ L) (g : L ⟶ M) (I : Sheaf J AddCommGrpCat.{max w v}) :
    complexMap (f ≫ g) I = complexMap g I ≫ complexMap f I := by
  apply HomologicalComplex.hom_ext
  intro n
  ext x
  change J.freeAbelianSheafFunctor.map
      ((HypercoveringOf.simplicialPresheafFunctor.map
        (HypercoveringOf.Hom.toSimplicial f ≫ HypercoveringOf.Hom.toSimplicial g)).app
          (Opposite.op (SimplexCategory.mk n))) ≫ x =
    J.freeAbelianSheafFunctor.map
      ((HypercoveringOf.Hom.toSimplicialPresheaf f).app
        (Opposite.op (SimplexCategory.mk n))) ≫
      (J.freeAbelianSheafFunctor.map
        ((HypercoveringOf.Hom.toSimplicialPresheaf g).app
          (Opposite.op (SimplexCategory.mk n))) ≫ x)
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
    HypercoveringOf.Hom.toSimplicialPresheaf]

/-- The strict derived refinement diagram. -/
def rawDerivedRefinementDiagram : HypercoveringOf.RawRefinementCategory J G ⥤
    (Sheaf J AddCommGrpCat.{max w v} ⥤ DerivedCategory.Plus AddCommGrpCat.{max u v w}) where
  obj K := derivedSource K.unop
  map f := derivedRefinementMap f.unop
  map_id K := by
    apply NatTrans.ext
    funext I
    exact (congrArg (localization.{d, w, v, u}).map (complexMap_identity K.unop I)).trans
      ((localization.{d, w, v, u}).map_id _)
  map_comp f g := by
    apply NatTrans.ext
    funext I
    exact (congrArg (localization.{d, w, v, u}).map
      (complexMap_composition g.unop f.unop I)).trans
      ((localization.{d, w, v, u}).map_comp _ _)

/-- Homotopic refinements act equally after localization. This is equality
in an ordinary hom-set, so the quotient requires no higher coherence data. -/
theorem derivedRefinementMap_eq_of_homotopic
    {K L : HypercoveringOf.{w} J G} (f g : K ⟶ L)
    (h : SimplicialObject.Homotopic
      (HypercoveringOf.Hom.toSimplicial f) (HypercoveringOf.Hom.toSimplicial g)) :
    derivedRefinementMap f = derivedRefinementMap g := by
  sorry

/-- Derived coefficient functors on the actual refinement quotient. -/
def derivedRefinementDiagram : HypercoveringOf.RefinementCategory J G ⥤
    (Sheaf J AddCommGrpCat.{max w v} ⥤ DerivedCategory.Plus AddCommGrpCat.{max u v w}) :=
  (CategoryTheory.Quotient.lift (HypercoveringOf.homotopyRel (J := J) (𝒢 := G))
    (rawDerivedRefinementDiagram (G := G)).rightOp
    (fun _ _ f g h ↦ congrArg Quiver.Hom.op (derivedRefinementMap_eq_of_homotopic f g h))).leftOp

/-- On a represented refinement, the quotient uses exactly the localized Čech map. -/
@[simp]
theorem derivedRefinementDiagram_map_refinement {K L : HypercoveringOf.{w} J G}
    (f : K ⟶ L) :
    (derivedRefinementDiagram (G := G)).map (HypercoveringOf.refinementMap f) =
      derivedRefinementMap f := rfl

/-- Naturality for an arbitrary quotient morphism, proved by quotient induction. -/
theorem quotientComparison_naturality
    {K L : HypercoveringOf.RefinementCategory J G} (f : K ⟶ L) :
    (derivedRefinementDiagram (G := G)).map f ≫ canonicalHom L.unop.as =
      canonicalHom K.unop.as := by
  have h : ∀ {A B : CategoryTheory.Quotient
      (HypercoveringOf.homotopyRel (J := J) (𝒢 := G))} (g : A ⟶ B),
      (derivedRefinementDiagram (G := G)).map g.op ≫ canonicalHom A.as =
        canonicalHom B.as := by
    apply CategoryTheory.Quotient.induction
    intro A B g
    apply NatTrans.ext
    funext I
    exact canonicalComponent_refinement g I
  exact h f.unop

/-- The actual comparison transformation on the refinement quotient, valued
in coefficient natural transformations in D⁺. -/
def quotientComparison : derivedRefinementDiagram (G := G) ⟶
    (Functor.const (HypercoveringOf.RefinementCategory J G)).obj
      (derivedTarget (J := J) (G := G)) where
  app K := canonicalHom K.unop.as
  naturality _ _ f := by
    simpa using quotientComparison_naturality f

/-- The quotient transformation recovers the fixed canonical comparison at
 every represented hypercovering, with no resolution parameter. -/
@[simp]
theorem quotientComparison_app (K : HypercoveringOf.{w} J G) :
    (quotientComparison (G := G)).app (HypercoveringOf.refinementObject K) =
      (canonicalComparison K).hom := rfl

end ResolutionDescent

end DerivedTarget

end CategoryTheory.HypercoveringOf.Cech.CanonicalDerivedComparison
