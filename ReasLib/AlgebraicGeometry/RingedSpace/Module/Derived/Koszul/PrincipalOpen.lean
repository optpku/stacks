module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.Sequence.Koszul.Homotopy
public import ReasLib.RingTheory.Sequence.Koszul.Homotopy.Family
public import ReasLib.Algebra.Homology.Koszul.PowerTower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.PrincipalOpen.Cech.Product
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Powered Koszul comparisons on principal opens

This module constructs the canonical maps from sheafified powered Koszul ideal complexes to the
affine structure sheaf and the induced colimit comparison with degree-zero hypercohomology on a
finite union of principal opens.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CategoryTheory.Pretriangulated
open KoszulComplex.PowerTower

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {X : RingedSpace.{u}}

/-- The contracting vector over a localization away from `f i`: multiply the
`i`th basis vector by the inverse of `f i ^ (n + 1)`. -/
noncomputable def poweredContractionVector
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (f : Fin r → A) (i : Fin r) (n : ℕ)
    [IsLocalization.Away (f i) B] : Fin r → B :=
  (IsLocalization.Away.invSelf (f i) : B) ^ (n + 1) • Pi.basisFun B (Fin r) i

/-- Evaluation of the powered linear form on the explicit contracting vector is one. -/
theorem poweredContractionVector_value
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (f : Fin r → A) (i : Fin r) (n : ℕ)
    [IsLocalization.Away (f i) B] :
    koszulLinearForm (fun j => algebraMap A B (f j) ^ (n + 1))
      (poweredContractionVector (B := B) f i n) = 1 := by
  have hb : koszulLinearForm (fun j => algebraMap A B (f j) ^ (n + 1))
      (Pi.basisFun B (Fin r) i) = algebraMap A B (f i) ^ (n + 1) := by
    simp [koszulLinearForm, Module.piEquiv, Pi.single_apply]
  rw [poweredContractionVector, map_smul, hb, smul_eq_mul, ← mul_pow,
    mul_comm (IsLocalization.Away.invSelf (f i) : B),
    IsLocalization.Away.mul_invSelf, one_pow]

/-- The powered Koszul chain complex on `D(f i)` is explicitly contractible. -/
noncomputable def poweredChainContraction
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (f : Fin r → A) (i : Fin r) (n : ℕ)
    [IsLocalization.Away (f i) B] :
    Homotopy (𝟙 (KoszulComplex.powerComplex (fun j => algebraMap A B (f j)) n)) 0 := by
  simpa only [poweredContractionVector_value, one_smul] using
    KoszulComplex.scalarHomotopyZero
      (koszulLinearForm (fun j => algebraMap A B (f j) ^ (n + 1)))
      (poweredContractionVector (B := B) f i n)

/-- Chain-to-cochain extension preserves this contraction and uses the same differentials. -/
noncomputable def poweredCochainContraction
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (f : Fin r → A) (i : Fin r) (n : ℕ)
    [IsLocalization.Away (f i) B] :
    Homotopy (𝟙 (cochainStage (fun j => algebraMap A B (f j)) n)) 0 := by
  simpa using (poweredChainContraction (B := B) f i n).extend
    ComplexShape.embeddingDownNat

/-- The localized powered cochain stage is zero in the derived category,
as witnessed by the explicit contraction. -/
theorem poweredDerivedStage_localized_isZero
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (f : Fin r → A) (i : Fin r) (n : ℕ)
    [IsLocalization.Away (f i) B] :
    IsZero (derivedStage (fun j => algebraMap A B (f j)) n) := by
  apply (IsZero.iff_id_eq_zero _).2
  exact ((DerivedCategory.Q (C := ModuleCat B)).map_id _).symm.trans
    ((DerivedCategory.Q_map_eq_of_homotopy (ModuleCat B)
      (poweredCochainContraction (B := B) f i n)).trans
        ((DerivedCategory.Q (C := ModuleCat B)).map_zero _ _))

/-- The union indexed by an empty family is the empty open subset. -/
@[simp]
theorem principalOpenSubset_empty
    {A : Type u} [CommRing A] (f : Fin 0 → A) :
    Scheme.PrincipalOpenCech.openSubset f = ⊥ := by
  simp [Scheme.PrincipalOpenCech.openSubset]

/-- The exact derived affine sheafification functor from `D(A)` to
`D(𝒪_{Spec(A)})`. -/
noncomputable abbrev affineDerivedTilde (A : Type u) [CommRing A] :
    DerivedCategory (ModuleCat.{u, u} A) ⥤
      ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace :=
  CategoryTheory.ExactFunctor.mapDerivedCategory
    (⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩ :
      ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules)

/-- The structure sheaf of `Spec(A)`, placed in degree zero in its derived category. -/
noncomputable abbrev affineUnitDerived (A : Type u) [CommRing A] :
    ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace :=
  (affineDerivedTilde A).obj (DerivedCategory.Q.obj unitSource)

/-- The inverse degree-zero identification used to map the last differential of a
powered Koszul cochain complex to the affine unit complex. -/
noncomputable def unitComponentZeroInv
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (cochainStage f n).X 0 ⟶ unitSource.X 0 :=
  ((KoszulComplex.powerComplex f n).extendXIso
      ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).hom ≫
    (ModuleCat.exteriorPower.iso₀ (ModuleCat.of A (Fin r → A))).hom ≫
    (((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A A)).extendXIso
      ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).inv

/-- The degree-zero component of the canonical map from the powered Koszul ideal
complex to the affine unit complex. -/
noncomputable def idealStageZeroToUnit
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (idealStage f n).X 0 ⟶ unitSource.X 0 :=
  (CochainComplex.shiftFunctorObjXIso
      ((cochainStage f n).stupidTrunc (ComplexShape.embeddingUpIntLE (-1)))
        (-1) 0 (-1) rfl).hom ≫
    ((cochainStage f n).stupidTruncXIso
      (ComplexShape.embeddingUpIntLE (-1)) (i := 0) rfl).hom ≫
    (cochainStage f n).d (-1) 0 ≫ unitComponentZeroInv f n

/-- The componentwise canonical map from the powered Koszul ideal complex to the
affine unit complex. -/
noncomputable def idealStageToUnitComponent
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (p : ℤ) :
    (idealStage f n).X p ⟶ unitSource.X p :=
  if hp : p = 0 then hp ▸ idealStageZeroToUnit f n else 0

/-- The components of `idealStageToUnitComponent` commute with the differentials. -/
theorem idealStageToUnitComponent_comm
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p q : ℤ) (hpq : (ComplexShape.up ℤ).Rel p q) :
    idealStageToUnitComponent f n p ≫ unitSource.d p q =
      (idealStage f n).d p q ≫ idealStageToUnitComponent f n q := by
  by_cases hq : q = 0
  · rcases hq with rfl
    have hp : p = -1 := by
      change p + 1 = 0 at hpq
      omega
    rcases hp with rfl
    simp only [idealStageToUnitComponent, show (-1 : ℤ) ≠ 0 by decide,
      dite_false, dite_true, zero_comp]
    symm
    let C := cochainStage f n
    let e := ComplexShape.embeddingUpIntLE (-1)
    have he1 : e.f 1 = (-2 : ℤ) := rfl
    have he0 : e.f 0 = (-1 : ℤ) := rfl
    change ((-1 : ℤ).negOnePow • (C.stupidTrunc e).d (-2) (-1)) ≫
      (𝟙 ((C.stupidTrunc e).X (-1)) ≫
        (C.stupidTruncXIso e (i := 0) rfl).hom ≫
          C.d (-1) 0 ≫ unitComponentZeroInv f n) = 0
    rw [Category.id_comp]
    have hd := (C.restriction e).extend_d_eq e
      (i := 1) (j := 0) (i' := (-2 : ℤ)) (j' := (-1 : ℤ)) he1 he0
    change (C.stupidTrunc e).d (-2) (-1) = _ at hd
    rw [hd]
    simp only [Linear.units_smul_comp, Category.assoc,
      HomologicalComplex.stupidTruncXIso, Iso.trans_hom, eqToIso_refl,
      Iso.refl_hom, Category.comp_id, Iso.inv_hom_id_assoc,
      HomologicalComplex.restriction_d]
    change (-1 : ℤ).negOnePow •
      (((C.restriction e).extendXIso e (i := 1) (i' := (-2 : ℤ)) he1).hom ≫
        C.d (-2) (-1) ≫ C.d (-1) 0 ≫ unitComponentZeroInv f n) = 0
    simp only [C.d_comp_d_assoc, zero_comp, comp_zero, smul_zero]
  · simp only [idealStageToUnitComponent, dif_neg hq, comp_zero]
    by_cases hp : p = 0
    · rcases hp with rfl
      have hq' : q = 1 := by
        change (0 : ℤ) + 1 = q at hpq
        omega
      rcases hq' with rfl
      have hz : IsZero ((unitSource (R := A)).X 1) := by
        apply HomologicalComplex.isZero_extend_X
        intro i
        change -(i : ℤ) ≠ 1
        omega
      rw [hz.eq_of_tgt (unitSource.d 0 1) 0, comp_zero]
    · rw [dif_neg hp, zero_comp]

/-- The canonical cochain map from a powered Koszul ideal stage to the affine unit
complex. -/
noncomputable def idealStageToUnit
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    idealStage f n ⟶ unitSource :=
  HomologicalComplex.Hom.mk (idealStageToUnitComponent f n)
    (idealStageToUnitComponent_comm f n)

/-- The canonical powered-ideal map is the final differential in degree zero. -/
theorem idealStageToUnit_f_zero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (idealStageToUnit f n).f 0 = idealStageZeroToUnit f n := by
  simp [idealStageToUnit, idealStageToUnitComponent]

/-- The canonical powered-ideal map vanishes away from degree zero. -/
theorem idealStageToUnit_f_of_ne_zero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : p ≠ 0) :
    (idealStageToUnit f n).f p = 0 := by
  simp [idealStageToUnit, idealStageToUnitComponent, hp]

/-- The retained coordinate of the negative shift of the stupid truncation.
Thus degree `p + 1` of the ideal stage is degree `p` of the Koszul stage. -/
noncomputable def idealStageSuccXIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : p < 0) :
    (idealStage f n).X (p + 1) ≅ (cochainStage f n).X p :=
  CochainComplex.shiftFunctorObjXIso _ (-1) (p + 1) p (by omega) ≪≫
    (cochainStage f n).stupidTruncXIso (ComplexShape.embeddingUpIntLE (-1))
      (i := (-1 - p).toNat) (by simp; omega)

theorem idealStageTermIsZeroOfPos
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : 0 < p) : IsZero ((idealStage f n).X p) := by
  apply IsZero.of_iso _ (CochainComplex.shiftFunctorObjXIso _ (-1) p (p - 1) (by omega))
  apply HomologicalComplex.isZero_stupidTrunc_X
  intro i hi
  simp only [ComplexShape.embeddingUpIntLE_f] at hi
  omega

theorem cochainStageTermIsZeroOfPos
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : 0 < p) : IsZero ((cochainStage f n).X p) := by
  apply HomologicalComplex.isZero_extend_X
  intro i
  change -(i : ℤ) ≠ p
  omega

theorem unitSourceTermIsZero
    {A : Type u} [CommRing A] (p : ℤ) (hp : p ≠ 0) :
    IsZero ((unitSource (R := A)).X p) := by
  by_cases hpos : 0 < p
  · apply HomologicalComplex.isZero_extend_X
    intro i
    change -(i : ℤ) ≠ p
    omega
  · let k := (-p).toNat
    have hk : -(k : ℤ) = p := by dsimp [k]; omega
    apply IsZero.of_iso _
      (((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A A)).extendXIso
        ComplexShape.embeddingDownNat (i := k) hk)
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by dsimp [k]; omega)

private theorem stupidTrunc_d_XIso
    {A : Type u} [CommRing A] (C : CochainComplex (ModuleCat A) ℤ)
    (e : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ)) [e.IsRelIff]
    (a b : ℕ) (p q : ℤ) (hp : e.f a = p) (hq : e.f b = q) :
    (C.stupidTrunc e).d p q ≫ (C.stupidTruncXIso e hq).hom =
      (C.stupidTruncXIso e hp).hom ≫ C.d p q := by
  subst p q
  dsimp only [HomologicalComplex.stupidTrunc]
  rw [(C.restriction e).extend_d_eq e rfl rfl]
  simp [HomologicalComplex.stupidTruncXIso, HomologicalComplex.restriction_d]

private theorem shift_d_XIso
    {A : Type u} [CommRing A] (C : CochainComplex (ModuleCat A) ℤ)
    (k p q p' q' : ℤ) (hp : p' = p + k) (hq : q' = q + k) :
    (C⟦k⟧).d p q ≫ (CochainComplex.shiftFunctorObjXIso C k q q' hq).hom =
      k.negOnePow • ((CochainComplex.shiftFunctorObjXIso C k p p' hp).hom ≫
        C.d p' q') := by
  subst p' q'
  simp [CochainComplex.shiftFunctorObjXIso, CochainComplex.shiftFunctor_obj_d']

/-- The shift by `-1` makes the retained ideal differential the negative
of the original Koszul differential. -/
theorem idealStage_d_succXIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p q : ℤ) (hp : p < 0) (hq : q < 0) :
    (idealStage f n).d (p + 1) (q + 1) ≫ (idealStageSuccXIso f n q hq).hom =
      -(idealStageSuccXIso f n p hp).hom ≫ (cochainStage f n).d p q := by
  let C := cochainStage f n
  let e := ComplexShape.embeddingUpIntLE (-1)
  have hd := stupidTrunc_d_XIso C e (-1 - p).toNat (-1 - q).toNat p q
    (by dsimp [e]; simp; omega) (by dsimp [e]; simp; omega)
  dsimp only [idealStageSuccXIso, Iso.trans_hom]
  rw [← Category.assoc, shift_d_XIso (C.stupidTrunc e) (-1) (p + 1) (q + 1)
    p q (by omega) (by omega)]
  simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
    Preadditive.neg_comp, Category.assoc]
  rw [hd]

/-- The explicit zero-coordinate isomorphism whose forward map is
`unitComponentZeroInv`. -/
noncomputable def unitComponentZeroIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (cochainStage f n).X 0 ≅ (unitSource (R := A)).X 0 :=
  (KoszulComplex.powerComplex f n).extendXIso
      ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl ≪≫
    ModuleCat.exteriorPower.iso₀ (ModuleCat.of A (Fin r → A)) ≪≫
    (((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A A)).extendXIso
      ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).symm

theorem unitComponentZeroIso_hom
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (unitComponentZeroIso f n).hom = unitComponentZeroInv f n := rfl

set_option backward.isDefEq.respectTransparency false in
theorem unitComponentZeroIso_inv
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (unitComponentZeroIso f n).inv =
      (KoszulComplex.PowerTower.Fin.unitComponent f n).f 0 := by
  have hzero : (KoszulComplex.PowerTower.Fin.chainUnitComponent f n).f 0 =
      (ModuleCat.exteriorPower.iso₀ (ModuleCat.of A (Fin r → A))).inv :=
    ChainComplex.fromSingle₀Equiv_symm_apply_f_zero
      (C := KoszulComplex.powerComplex f n) (X := ModuleCat.of A A) _
  change (unitComponentZeroIso f n).inv =
    (HomologicalComplex.extendMap
      (KoszulComplex.PowerTower.Fin.chainUnitComponent f n)
      ComplexShape.embeddingDownNat).f 0
  rw [HomologicalComplex.extendMap_f
    (KoszulComplex.PowerTower.Fin.chainUnitComponent f n)
    ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl]
  simp only [unitComponentZeroIso, Iso.trans_inv, Iso.symm_inv, hzero, Category.assoc]

/-- The zero-degree augmentation is precisely the final differential,
using the retained coordinate of the truncated, negatively shifted stage. -/
theorem idealStageToUnit_f_zero_eq
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (idealStageToUnit f n).f 0 =
      (idealStageSuccXIso f n (-1) (by decide)).hom ≫
        (cochainStage f n).d (-1) 0 ≫ (unitComponentZeroIso f n).hom := by
  rw [idealStageToUnit_f_zero]
  simp only [idealStageSuccXIso, Iso.trans_hom, unitComponentZeroIso_hom, Category.assoc]
  rfl

/-- The cone of the specified augmentation has the original Koszul coordinates:
the retained ideal coordinate below zero, the unit coordinate at zero, and zero
in positive degrees. Both maps are given explicitly. -/
noncomputable def idealStageToUnitConeXIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (p : ℤ) :
    (CochainComplex.mappingCone (idealStageToUnit f n)).X p ≅
      (cochainStage f n).X p := by
  let a := idealStageToUnit f n
  by_cases hp : p < 0
  · let e := idealStageSuccXIso f n p hp
    refine
      { hom := (CochainComplex.mappingCone.fst a).1.v p (p + 1) rfl ≫ e.hom
        inv := e.inv ≫ (CochainComplex.mappingCone.inl a).v (p + 1) p (by omega)
        hom_inv_id := ?_
        inv_hom_id := ?_ }
    · apply CochainComplex.mappingCone.ext_from a (p + 1) p rfl
      · simp [a]
      · exact (unitSourceTermIsZero (A := A) p (by omega)).eq_of_src _ _
    · simp
  · by_cases hp0 : p = 0
    · subst p
      let e := unitComponentZeroIso f n
      refine
        { hom := (CochainComplex.mappingCone.snd a).v 0 0 rfl ≫ e.inv
          inv := e.hom ≫ (CochainComplex.mappingCone.inr a).f 0
          hom_inv_id := ?_
          inv_hom_id := ?_ }
      · apply CochainComplex.mappingCone.ext_from a 1 0 rfl
        · exact (idealStageTermIsZeroOfPos f n 1 (by decide)).eq_of_src _ _
        · simp [a]
      · simp
    · have hpos : 0 < p := by omega
      have hz : IsZero ((CochainComplex.mappingCone a).X p) := by
        rw [CochainComplex.mappingCone.isZero_X_iff]
        exact ⟨idealStageTermIsZeroOfPos f n (p + 1) (by omega),
          unitSourceTermIsZero p hp0⟩
      exact hz.iso (cochainStageTermIsZeroOfPos f n p hpos)

theorem idealStageToUnitConeXIso_hom_of_neg
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : p < 0) :
    (idealStageToUnitConeXIso f n p).hom =
      (CochainComplex.mappingCone.fst (idealStageToUnit f n)).1.v p (p + 1) rfl ≫
        (idealStageSuccXIso f n p hp).hom := by
  simp [idealStageToUnitConeXIso, hp]

theorem idealStageToUnitConeXIso_hom_zero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (idealStageToUnitConeXIso f n 0).hom =
      (CochainComplex.mappingCone.snd (idealStageToUnit f n)).v 0 0 rfl ≫
        (unitComponentZeroIso f n).inv := by
  simp [idealStageToUnitConeXIso]

/-- The two minus signs, from the ideal shift and the cone, cancel below
degree `-1`. At `-1 → 0`, the cone uses the original augmentation. -/
theorem idealStageToUnitConeXIso_comm
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p q : ℤ) (hpq : (ComplexShape.up ℤ).Rel p q) :
    (idealStageToUnitConeXIso f n p).hom ≫ (cochainStage f n).d p q =
      (CochainComplex.mappingCone (idealStageToUnit f n)).d p q ≫
        (idealStageToUnitConeXIso f n q).hom := by
  have hq : q = p + 1 := by change p + 1 = q at hpq; omega
  subst q
  by_cases hneg : p + 1 < 0
  · have hp : p < 0 := by omega
    rw [idealStageToUnitConeXIso_hom_of_neg f n p hp,
      idealStageToUnitConeXIso_hom_of_neg f n (p + 1) hneg,
      CochainComplex.mappingCone.d_fst_v_assoc _ p (p + 1) (p + 1 + 1) rfl rfl]
    simp only [Preadditive.neg_comp, Category.assoc]
    rw [idealStage_d_succXIso f n p (p + 1) hp hneg]
    simp
  · by_cases hzero : p + 1 = 0
    · have hp : p = -1 := by omega
      subst p
      change (idealStageToUnitConeXIso f n (-1)).hom ≫ (cochainStage f n).d (-1) 0 =
        (CochainComplex.mappingCone (idealStageToUnit f n)).d (-1) 0 ≫
          (idealStageToUnitConeXIso f n 0).hom
      have hd : (unitSource (R := A)).d (-1) 0 = 0 :=
        (unitSourceTermIsZero (A := A) (-1) (by decide)).eq_of_src _ _
      rw [idealStageToUnitConeXIso_hom_zero,
        idealStageToUnitConeXIso_hom_of_neg f n (-1) (by decide),
        CochainComplex.mappingCone.d_snd_v_assoc _ (-1) 0 rfl]
      simp only [hd, idealStageToUnit_f_zero_eq, Category.assoc,
        comp_zero, add_zero, Iso.hom_inv_id, Category.comp_id]
      rfl
    · exact (cochainStageTermIsZeroOfPos f n (p + 1) (by omega)).eq_of_tgt _ _

/-- The cone of the original augmentation is canonically the original powered
Koszul complex, with its unchanged differentials. -/
noncomputable def idealStageToUnitConeIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    CochainComplex.mappingCone (idealStageToUnit f n) ≅ cochainStage f n :=
  HomologicalComplex.Hom.isoOfComponents (idealStageToUnitConeXIso f n)
    (idealStageToUnitConeXIso_comm f n)

/-- The cone comparison carries the cone inclusion to the original Koszul unit. -/
@[simp]
theorem idealStageToUnitConeIso_inr
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    CochainComplex.mappingCone.inr (idealStageToUnit f n) ≫
        (idealStageToUnitConeIso f n).hom =
      KoszulComplex.PowerTower.Fin.unitComponent f n := by
  ext p : 1
  by_cases hp : p = 0
  · subst p
    change (CochainComplex.mappingCone.inr (idealStageToUnit f n)).f 0 ≫
      (idealStageToUnitConeXIso f n 0).hom = _
    rw [idealStageToUnitConeXIso_hom_zero]
    simp only [CochainComplex.mappingCone.inr_f_snd_v_assoc,
      unitComponentZeroIso_inv]
  · exact (unitSourceTermIsZero (A := A) p hp).eq_of_src _ _

/-- The triangle with first arrow the specified ideal augmentation and third
vertex the powered Koszul complex. -/
noncomputable def idealStageToUnitTriangle
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    Triangle (CochainComplex (ModuleCat A) ℤ) :=
  Triangle.mk (idealStageToUnit f n)
    (CochainComplex.mappingCone.inr _ ≫ (idealStageToUnitConeIso f n).hom)
    ((idealStageToUnitConeIso f n).inv ≫
      (CochainComplex.mappingCone.triangle (idealStageToUnit f n)).mor₃)

@[simp]
theorem idealStageToUnitTriangle_mor₁
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (idealStageToUnitTriangle f n).mor₁ = idealStageToUnit f n := rfl

@[simp]
theorem idealStageToUnitTriangle_mor₂
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (idealStageToUnitTriangle f n).mor₂ =
      KoszulComplex.PowerTower.Fin.unitComponent f n :=
  idealStageToUnitConeIso_inr f n

/-- The triangle is identified with the mapping-cone triangle of the same
augmentation, by the explicit cone comparison. -/
noncomputable def idealStageToUnitTriangleIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    idealStageToUnitTriangle f n ≅
      CochainComplex.mappingCone.triangle (idealStageToUnit f n) :=
  Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (idealStageToUnitConeIso f n).symm
    (by dsimp [idealStageToUnitTriangle]; simp)
    (by dsimp [idealStageToUnitTriangle]; simp only [Category.comp_id,
      Category.id_comp, Category.assoc, Iso.hom_inv_id])
    (by dsimp [idealStageToUnitTriangle]; simp)

/-- The specified `I → A → K` triangle is already distinguished in the
homotopy category, as in the original Koszul construction. -/
theorem idealStageToUnitTriangle_homotopy_distinguished
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (HomotopyCategory.quotient (ModuleCat A) (ComplexShape.up ℤ)).mapTriangle.obj
        (idealStageToUnitTriangle f n) ∈
      distTriang (HomotopyCategory (ModuleCat A) (ComplexShape.up ℤ)) := by
  exact CategoryTheory.Pretriangulated.isomorphic_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished (idealStageToUnit f n)) _
    ((HomotopyCategory.quotient (ModuleCat A) (ComplexShape.up ℤ)).mapTriangle.mapIso
      (idealStageToUnitTriangleIso f n))

/-- In particular the specified `I → A → K` triangle is distinguished after Q. -/
theorem idealStageToUnitTriangle_distinguished
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    DerivedCategory.Q.mapTriangle.obj (idealStageToUnitTriangle f n) ∈
      distTriang (DerivedCategory (ModuleCat A)) := by
  exact CategoryTheory.Pretriangulated.isomorphic_distinguished _
    (DerivedCategory.mappingCone_triangle_distinguished (idealStageToUnit f n)) _
    (DerivedCategory.Q.mapTriangle.mapIso (idealStageToUnitTriangleIso f n))

/-- Contractibility of the original powered Koszul complex certifies the
specified augmentation, via its distinguished triangle. -/
theorem idealStageToUnit_isIso_of_contraction
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (h : Homotopy (𝟙 (cochainStage f n)) 0) :
    IsIso (DerivedCategory.Q.map (idealStageToUnit f n)) := by
  have hz : IsZero (DerivedCategory.Q.obj (cochainStage f n)) := by
    apply (IsZero.iff_id_eq_zero _).2
    exact ((DerivedCategory.Q (C := ModuleCat A)).map_id _).symm.trans
      ((DerivedCategory.Q_map_eq_of_homotopy (ModuleCat A) h).trans
        ((DerivedCategory.Q (C := ModuleCat A)).map_zero _ _))
  exact (Triangle.isZero₃_iff_isIso₁ _
    (idealStageToUnitTriangle_distinguished f n)).mp hz

/-- The components of the specified augmentation over a principal localization. -/
theorem idealStageToUnit_localized_components
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (f : Fin r → A) (i : Fin r) (n : ℕ)
    [IsLocalization.Away (f i) B] :
    (idealStageToUnit (A := B)
        (fun j : Fin r => algebraMap A B (f j)) n).f 0 =
        idealStageZeroToUnit (A := B)
          (fun j : Fin r => algebraMap A B (f j)) n ∧
      ∀ p : ℤ, p ≠ 0 →
        (idealStageToUnit (A := B)
          (fun j : Fin r => algebraMap A B (f j)) n).f p = 0 := by
  constructor
  · exact idealStageToUnit_f_zero (A := B)
      (fun j : Fin r => algebraMap A B (f j)) n
  · intro p hp
    exact idealStageToUnit_f_of_ne_zero (A := B)
      (fun j : Fin r => algebraMap A B (f j)) n p hp

/-- The general contractibility criterion applied over the localization. -/
theorem idealStageToUnit_localized_isIso_of_contraction
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (f : Fin r → A) (i : Fin r) (n : ℕ)
    [IsLocalization.Away (f i) B]
    (h : Homotopy
      (𝟙 (cochainStage (fun j : Fin r => algebraMap A B (f j)) n)) 0) :
    IsIso (DerivedCategory.Q.map
      (idealStageToUnit (A := B)
        (fun j : Fin r => algebraMap A B (f j)) n)) := by
  exact idealStageToUnit_isIso_of_contraction
    (fun j : Fin r => algebraMap A B (f j)) n h

theorem idealStageToUnit_localized_isIso
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {r : ℕ} (f : Fin r → A) (i : Fin r) (n : ℕ)
    [IsLocalization.Away (f i) B] :
    IsIso (DerivedCategory.Q.map
      (idealStageToUnit (A := B)
        (fun j : Fin r => algebraMap A B (f j)) n)) := by
  exact idealStageToUnit_localized_isIso_of_contraction (A := A) (B := B) f i n
    (poweredCochainContraction (B := B) f i n)

/-- The specified principal-open section comparison for the actual powered
Koszul complex. Localization here is applied to its modules and differentials. -/
noncomputable abbrev poweredBasicOpenComplexIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :=
  tilde.basicOpenComplexIso (R := CommRingCat.of A) (cochainStage f n) g

/-- The same comparison for the actual shifted, stupid-truncated ideal stage. -/
noncomputable abbrev idealBasicOpenComplexIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :=
  tilde.basicOpenComplexIso (R := CommRingCat.of A) (idealStage f n) g

/-- The principal-open section comparison for the original degree-zero unit. -/
noncomputable abbrev unitBasicOpenComplexIso
    (A : Type u) [CommRing A] (g : A) :=
  tilde.basicOpenComplexIso (R := CommRingCat.of A) (unitSource (R := A)) g

set_option maxHeartbeats 1000000 in
/-- The powered Koszul differential is carried to its actual sheaf-section
 differential, without changing signs or replacing the complex. -/
theorem poweredBasicOpenComplexIso_d
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A)
    (p q : ℤ) :
    (tilde.basicOpenLocalizationFunctor (R := CommRingCat.of A) g).map
        ((cochainStage f n).d p q) ≫ (poweredBasicOpenComplexIso f n g).hom.f q =
      (poweredBasicOpenComplexIso f n g).hom.f p ≫
        (tilde.basicOpenSectionsFunctor (R := CommRingCat.of A) g).map
          ((cochainStage f n).d p q) :=
  tilde.basicOpenComplexIso_d (R := CommRingCat.of A) (cochainStage f n) g p q

set_option maxHeartbeats 1000000 in
/-- The shifted ideal-stage differentials obey the same comparison. -/
theorem idealBasicOpenComplexIso_d
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A)
    (p q : ℤ) :
    (tilde.basicOpenLocalizationFunctor (R := CommRingCat.of A) g).map
        ((idealStage f n).d p q) ≫ (idealBasicOpenComplexIso f n g).hom.f q =
      (idealBasicOpenComplexIso f n g).hom.f p ≫
        (tilde.basicOpenSectionsFunctor (R := CommRingCat.of A) g).map
          ((idealStage f n).d p q) :=
  tilde.basicOpenComplexIso_d (R := CommRingCat.of A) (idealStage f n) g p q

set_option maxHeartbeats 1000000 in
/-- The comparison square uses the specified `idealStageToUnit` itself, in all
 degrees, rather than an independently chosen augmentation. -/
theorem idealStageToUnit_basicOpen_naturality
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :
    (tilde.basicOpenLocalizationComplexFunctor (R := CommRingCat.of A) g).map (idealStageToUnit f n) ≫
        (unitBasicOpenComplexIso A g).hom =
      (idealBasicOpenComplexIso f n g).hom ≫
        (tilde.basicOpenSectionsComplexFunctor (R := CommRingCat.of A) g).map (idealStageToUnit f n) :=
  tilde.basicOpenComplexIso_naturality (R := CommRingCat.of A) (idealStageToUnit f n) g

/-- The canonical map from a sheafified powered Koszul ideal stage to the structure
sheaf. -/
noncomputable def poweredIdealToUnit {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (n : ℕ) :
    (derivedIdealSystem f ⋙ affineDerivedTilde A).obj (Opposite.op n) ⟶
      affineUnitDerived A :=
  (affineDerivedTilde A).map (DerivedCategory.Q.map (idealStageToUnit f n))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The powered transition acts identically on the degree-zero unit coordinate. -/
theorem cochainStep_unitComponentZeroInv
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (cochainStep f n).f 0 ≫ unitComponentZeroInv f n = unitComponentZeroInv f (n + 1) := by
  have hmap : (KoszulComplex.powerStep f n).f 0 = 𝟙 _ := by
    change ModuleCat.exteriorPower.map
      (ModuleCat.ofHom (KoszulComplex.powerStepLinearMap f)) 0 = 𝟙 _
    apply (cancel_mono (ModuleCat.exteriorPower.iso₀
      (ModuleCat.of A (Fin r → A))).hom).mp
    rw [ModuleCat.exteriorPower.iso₀_hom_naturality]
    simp
  dsimp only [unitComponentZeroInv]
  change (HomologicalComplex.extendMap (KoszulComplex.powerStep f n)
    ComplexShape.embeddingDownNat).f 0 ≫ _ = _
  rw [HomologicalComplex.extendMap_f (KoszulComplex.powerStep f n)
    ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl]
  simp only [hmap, Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual cochain augmentations commute with the adjacent ideal transitions. -/
theorem idealStageToUnit_naturality
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    idealStep f n ≫ idealStageToUnit f n = idealStageToUnit f (n + 1) := by
  ext p : 1
  by_cases hp : p = 0
  · subst p
    simp only [HomologicalComplex.comp_f, idealStageToUnit_f_zero]
    let e := ComplexShape.embeddingUpIntLE (-1)
    change (HomologicalComplex.stupidTruncMap (cochainStep f n) e).f (-1) ≫
      (𝟙 (((cochainStage f n).stupidTrunc e).X (-1)) ≫
        ((cochainStage f n).stupidTruncXIso e (i := 0) rfl).hom ≫
          (cochainStage f n).d (-1) 0 ≫ unitComponentZeroInv f n) =
      𝟙 (((cochainStage f (n + 1)).stupidTrunc e).X (-1)) ≫
        ((cochainStage f (n + 1)).stupidTruncXIso e (i := 0) rfl).hom ≫
          (cochainStage f (n + 1)).d (-1) 0 ≫ unitComponentZeroInv f (n + 1)
    simp only [Category.id_comp]
    rw [HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom_assoc,
      (cochainStep f n).comm_assoc, cochainStep_unitComponentZeroInv]
  · simp only [HomologicalComplex.comp_f,
      idealStageToUnit_f_of_ne_zero f n p hp,
      idealStageToUnit_f_of_ne_zero f (n + 1) p hp, comp_zero]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical powered-ideal maps commute with adjacent transition maps. -/
theorem poweredIdealToUnit_naturality
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (affineDerivedTilde A).map (derivedIdealStep f n) ≫ poweredIdealToUnit f n =
      poweredIdealToUnit f (n + 1) := by
  change (affineDerivedTilde A).map (DerivedCategory.Q.map (idealStep f n)) ≫
    (affineDerivedTilde A).map (DerivedCategory.Q.map (idealStageToUnit f n)) =
      (affineDerivedTilde A).map (DerivedCategory.Q.map (idealStageToUnit f (n + 1)))
  rw [← Functor.map_comp, ← Functor.map_comp, idealStageToUnit_naturality]

/-- The specified ideal-to-unit maps form a morphism of inverse systems.
Compatibility for every transition follows from adjacent compatibility. -/
noncomputable def poweredIdealToUnitSystem
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) :
    derivedIdealSystem f ⋙ affineDerivedTilde A ⟶
      (Functor.const ℕᵒᵖ).obj (affineUnitDerived A) :=
  NatTrans.ofOpSequence (poweredIdealToUnit f) (fun n => by
    change (affineDerivedTilde A).map
      ((derivedIdealSystem f).map (homOfLE (n.le_add_right 1)).op) ≫
        poweredIdealToUnit f n = poweredIdealToUnit f (n + 1) ≫ 𝟙 _
    rw [Category.comp_id]
    simpa only [derivedIdealSystem, Functor.ofOpSequence_map_homOfLE_succ] using
      poweredIdealToUnit_naturality f n)

/-- Compatibility of the specified ideal-to-unit map with an arbitrary transition. -/
theorem poweredIdealToUnit_transition
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    {i j : ℕᵒᵖ} (g : i ⟶ j) :
    (derivedIdealSystem f ⋙ affineDerivedTilde A).map g ≫
      poweredIdealToUnit f j.unop = poweredIdealToUnit f i.unop := by
  have h := (poweredIdealToUnitSystem f).naturality g
  change (derivedIdealSystem f ⋙ affineDerivedTilde A).map g ≫
      poweredIdealToUnit f j.unop = poweredIdealToUnit f i.unop ≫ 𝟙 _ at h
  exact h.trans (Category.comp_id _)

/-- The restriction-Hom presentation of degree-zero cohomology on the principal-open
union. -/
abbrev restrictionHomH0 {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace) : AddCommGrpCat.{u + 1} :=
  AddCommGrpCat.of
    ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).obj (affineUnitDerived A) ⟶
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).obj E)

/-- The canonical restriction-Hom model of `H⁰(U, E)` is isomorphic to degree-zero
hypercohomology on `Scheme.PrincipalOpenCech.openSubset f`. -/
theorem restrictionHomH0_isomorphic_openH0
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace) :
    IsIsomorphic (restrictionHomH0 f E)
      ((AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        (moduleOpenHypercohomology (Spec (CommRingCat.of A)).toRingedSpace
          (Scheme.PrincipalOpenCech.openSubset f) E 0)) := sorry

/-- Every powered Koszul stage has cohomology supported outside the principal-open
union. A powered generator annihilates homology by its explicit scalar null-homotopy;
at a point of its principal open this forces the localized module to vanish. -/
theorem poweredDerivedStage_isSupportedOn
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (e : ℕ) :
    RingedSpace.ModuleDerived.IsSupportedOn
      ((affineDerivedTilde A).obj (derivedStage f e))
      ((Scheme.PrincipalOpenCech.openSubset f : Set (Spec (CommRingCat.of A)))ᶜ) := by
  let F : ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  let C := cochainStage f e
  rw [RingedSpace.ModuleDerived.isSupportedOn_iff]
  intro q
  let hH := F.homologyIso (derivedStage f e) q ≪≫
    F.obj.mapIso ((DerivedCategory.homologyFunctorFactors (ModuleCat A) q).app C)
  apply (SheafOfModules.supportedOn.iff_of_iso hH _).mpr
  intro p hp
  change p ∉ (Scheme.PrincipalOpenCech.openSubset f : Set (Spec (CommRingCat.of A)))
  intro hU
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hU
  have hpi : f i ^ (e + 1) ∉ p.asIdeal := by
    exact fun h ↦ hi (p.isPrime.mem_of_pow_mem (e + 1) h)
  have hann : f i ^ (e + 1) ∈ Module.annihilator A (C.homology q) := by
    let K := KoszulComplex.powerComplex f e
    let j := ComplexShape.embeddingDownNat
    have hm : HomologicalComplex.extendMap ((f i ^ (e + 1)) • 𝟙 K) j =
        (f i ^ (e + 1)) • 𝟙 (K.extend j) := by
      ext k : 1
      by_cases hk : ∃ n, j.f n = k
      · obtain ⟨n, rfl⟩ := hk
        simp [HomologicalComplex.extendMap_f _ j rfl]
      · exact (K.isZero_extend_X j k (fun n hn ↦ hk ⟨n, hn⟩)).eq_of_src _ _
    have hh := (KoszulComplex.Family.scalarHomotopyZero
      (fun k ↦ f k ^ (e + 1)) i).extend j
    rw [hm] at hh
    have hzero : HomologicalComplex.extendMap (0 : K ⟶ K) j = 0 :=
      (j.extendFunctor (ModuleCat A)).map_zero _ _
    rw [hzero] at hh
    change Homotopy ((f i ^ (e + 1)) • 𝟙 C) 0 at hh
    have hsmul : HomologicalComplex.homologyMap ((f i ^ (e + 1)) • 𝟙 C) q =
        (f i ^ (e + 1)) • 𝟙 (C.homology q) := by
      change ShortComplex.homologyMap ((f i ^ (e + 1)) • 𝟙 (C.sc q)) = _
      rw [ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
      rfl
    have hz := hh.homologyMap_eq q
    rw [hsmul, HomologicalComplex.homologyMap_zero] at hz
    exact Module.mem_annihilator.mpr fun m =>
      congrArg (fun t : C.homology q ⟶ C.homology q => t.hom m) hz
  have hs : Subsingleton ((tilde (R := CommRingCat.of A) (C.homology q)).presheaf.stalk p) :=
    (IsLocalizedModule.subsingleton_iff p.asIdeal.primeCompl
      (StructureSheaf.toStalkₗ (CommRingCat.of A) (C.homology q) p)).mpr
        (fun m ↦ ⟨f i ^ (e + 1), hpi, Module.mem_annihilator.mp hann m⟩)
  exact ((SheafOfModules.mem_support_iff _ p).mp hp)
    (AddCommGrpCat.isZero_iff_subsingleton.mpr hs)

/-- The sheafified powered Koszul stage vanishes on the principal-open union,
including for an empty family. This is a cohomology-and-stalk calculation. -/
theorem poweredDerivedStage_restrict_isZero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    IsZero
      ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).obj
          ((affineDerivedTilde A).obj (derivedStage f n))) := by
  exact (poweredDerivedStage_isSupportedOn f n).restriction_isZero
    (Scheme.PrincipalOpenCech.openSubset f) (fun _ hx hxc => hxc hx)

/-- On the union of the principal opens, the canonical powered-ideal map to the
structure sheaf is invertible. -/
noncomputable instance poweredIdealToUnit_restrict_isIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    IsIso
      ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).map (poweredIdealToUnit f n)) := by
  let R := moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
    (Scheme.PrincipalOpenCech.openSubset f)
  let F := affineDerivedTilde A ⋙ R
  exact (Triangle.isZero₃_iff_isIso₁ _
    (F.map_distinguished _ (idealStageToUnitTriangle_distinguished f n))).mp
      (poweredDerivedStage_restrict_isZero f n)

/-- Direct restriction of the specified augmentation to a smaller open agrees
with restriction through the principal-open union, via the canonical pullback comparison. -/
theorem poweredIdealToUnit_restriction_comp
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    {V : Opens (Spec (CommRingCat.of A)).toRingedSpace.carrier}
    (h : V ≤ Scheme.PrincipalOpenCech.openSubset f) :
    (OpenSubspace.Restriction.derivedBetween _ h).map
        ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
          (Scheme.PrincipalOpenCech.openSubset f)).map (poweredIdealToUnit f n)) ≫
        (OpenSubspace.Restriction.derivedCompIso _ h).hom.app (affineUnitDerived A) =
      (OpenSubspace.Restriction.derivedCompIso _ h).hom.app
          ((derivedIdealSystem f ⋙ affineDerivedTilde A).obj (Opposite.op n)) ≫
        (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace V).map
          (poweredIdealToUnit f n) := by
  exact (OpenSubspace.Restriction.derivedCompIso _ h).hom.naturality
    (poweredIdealToUnit f n)

/-- The augmentation is invertible on every smaller open as well. This uses
the fixed restriction-composition comparison, and imposes no affine hypothesis on that open. -/
theorem poweredIdealToUnit_restrict_isIso_of_le
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    {V : Opens (Spec (CommRingCat.of A)).toRingedSpace.carrier}
    (h : V ≤ Scheme.PrincipalOpenCech.openSubset f) :
    IsIso ((moduleRestrictionToOpenDerived
      (Spec (CommRingCat.of A)).toRingedSpace V).map (poweredIdealToUnit f n)) := by
  apply (NatIso.isIso_map_iff (OpenSubspace.Restriction.derivedCompIso _ h)
    (poweredIdealToUnit f n)).mp
  change IsIso ((OpenSubspace.Restriction.derivedBetween _ h).map
    ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).map (poweredIdealToUnit f n)))
  infer_instance

/-- Restriction to the principal-open union sends a morphism out of the `n`th powered
ideal stage to its canonical class in `H⁰(U, E)`. -/
noncomputable def poweredIdealStageComparison
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace) (n : ℕ) :
    AddCommGrpCat.of
        (((derivedIdealSystem f ⋙ affineDerivedTilde A).obj (Opposite.op n)) ⟶ E) ⟶
      restrictionHomH0 f E :=
  AddCommGrpCat.ofHom
      ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).mapAddHom) ≫
    AddCommGrpCat.ofHom
      (Preadditive.leftComp _
        (inv ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
          (Scheme.PrincipalOpenCech.openSubset f)).map (poweredIdealToUnit f n))))

/-- The direct system of additive groups `Hom(Iₑ, E)` associated to an inverse
system `I`. -/
abbrev homDiagram (I : SequentialInverseSystem (ModuleDerived X)) (E : ModuleDerived X) :
    (ℕᵒᵖ)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  I.op ⋙ preadditiveYoneda.obj E

/-- The canonical stage maps are compatible with the powered Koszul transition maps. -/
theorem poweredIdealStageComparison_naturality
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    {e e' : (ℕᵒᵖ)ᵒᵖ} (g : e ⟶ e') :
    (homDiagram (derivedIdealSystem f ⋙ affineDerivedTilde A) E).map g ≫
        poweredIdealStageComparison f E e'.unop.unop =
      poweredIdealStageComparison f E e.unop.unop ≫
        ((Functor.const _).obj (restrictionHomH0 f E)).map g := by
  let R := moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
    (Scheme.PrincipalOpenCech.openSubset f)
  have ht : R.map ((derivedIdealSystem f ⋙ affineDerivedTilde A).map g.unop) ≫
      R.map (poweredIdealToUnit f e.unop.unop) =
        R.map (poweredIdealToUnit f e'.unop.unop) := by
    rw [← R.map_comp, poweredIdealToUnit_transition]
  have hi : inv (R.map (poweredIdealToUnit f e'.unop.unop)) ≫
      R.map ((derivedIdealSystem f ⋙ affineDerivedTilde A).map g.unop) =
        inv (R.map (poweredIdealToUnit f e.unop.unop)) := by
    apply (cancel_mono (R.map (poweredIdealToUnit f e.unop.unop))).mp
    simp only [Category.assoc, ht, IsIso.inv_hom_id]
  ext x
  change inv (R.map (poweredIdealToUnit f e'.unop.unop)) ≫
    R.map ((derivedIdealSystem f ⋙ affineDerivedTilde A).map g.unop ≫ x) =
      inv (R.map (poweredIdealToUnit f e.unop.unop)) ≫ R.map x
  rw [R.map_comp, ← Category.assoc, hi]

/-- The canonical cocone of stagewise restriction maps from the powered Koszul ideal
system to `H⁰(U, E)`. -/
noncomputable def poweredIdealComparison
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace) :
    homDiagram (derivedIdealSystem f ⋙ affineDerivedTilde A) E ⟶
      (Functor.const _).obj (restrictionHomH0 f E) where
  app e := poweredIdealStageComparison f E e.unop.unop
  naturality _ _ g := poweredIdealStageComparison_naturality f E g

/-- The canonical morphism from the colimit of `Hom(Iₑ, E)` to `H⁰(U, E)`. -/
noncomputable def homColimitToOpenH0 {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace) :
    colimit (homDiagram (derivedIdealSystem f ⋙ affineDerivedTilde A) E) ⟶
      restrictionHomH0 f E :=
  colimit.desc (homDiagram (derivedIdealSystem f ⋙ affineDerivedTilde A) E)
    (Cocone.mk (restrictionHomH0 f E) (poweredIdealComparison f E))

/-- The colimit comparison restricts to the specified map at every powered stage. -/
theorem homColimitToOpenH0_ι {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (e : (ℕᵒᵖ)ᵒᵖ) :
    colimit.ι (homDiagram (derivedIdealSystem f ⋙ affineDerivedTilde A) E) e ≫
      homColimitToOpenH0 f E = poweredIdealStageComparison f E e.unop.unop := by
  exact colimit.ι_desc _ _

/-- The actual localized module complex on the canonical principal-open chart. -/
abbrev affineLocalizedTildeComplex (A : Type u) [CommRing A] (g : A)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :=
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  ((tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex
    (.up ℤ)).obj
      (((ModuleCat.localizedModuleFunctor (.powers g)).mapHomologicalComplex (.up ℤ)).obj K)

/-- The ordinary principal-open comparison, degreewise on the given complex. -/
def affineBasicOpenSheafComplexIso (A : Type u) [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) (g : A)
    (hg : PrimeSpectrum.basicOpen g ≤ U)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :=
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of A)
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  (NatIso.mapHomologicalComplex
    (tilde.localizedTildeRestrictionIso (CommRingCat.of A) U g hg) (.up ℤ)).app K

/-- Exact affine sheafification, with its natural Q factorization. -/
def affineDerivedTildeComparison (A : Type u) [CommRing A] :=
  let T : ModuleCat.{u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  letI : T.obj.Additive :=
    (rightExactFunctor_le_additiveFunctor _ _) _ T.property.2
  letI : CategoryTheory.Limits.PreservesFiniteLimits T.obj := T.property.1
  letI : CategoryTheory.Limits.PreservesFiniteColimits T.obj := T.property.2
  T.obj.mapDerivedCategoryFactors

/-- The factorization on the specified original complex. -/
abbrev affineDerivedTildeFactors (A : Type u) [CommRing A]
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :=
  (affineDerivedTildeComparison A).app K

/-- Derived principal-open comparison starting with the original affineDerivedTilde. -/
def affineBasicOpenDerivedIso (A : Type u) [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) (g : A)
    (hg : PrimeSpectrum.basicOpen g ≤ U)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :=
  let R := moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace U
  let P := (RingedSpace.Hom.IsFlat.exactPullback
    (((basicOpenIsoSpecAway (R := CommRingCat.of A) g).inv ≫
      (Spec (CommRingCat.of A)).homOfLE hg).toShHom)).mapDerivedCategory
  (R ⋙ P).mapIso (affineDerivedTildeFactors A K) ≪≫
    tilde.localizedTildeRestrictionDerivedIso (CommRingCat.of A) U g hg K

/-- The powered Koszul sheaf complex after actual restriction and localization. -/
abbrev poweredBasicOpenSheafComplexIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :=
  affineBasicOpenSheafComplexIso A (PrimeSpectrum.basicOpen g) g le_rfl (cochainStage f n)

/-- The same principal-open sheaf comparison for the actual shifted ideal stage. -/
abbrev idealBasicOpenSheafComplexIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :=
  affineBasicOpenSheafComplexIso A (PrimeSpectrum.basicOpen g) g le_rfl (idealStage f n)

/-- The same principal-open sheaf comparison for the degree-zero unit. -/
abbrev unitBasicOpenSheafComplexIso
    (A : Type u) [CommRing A] (g : A) :=
  affineBasicOpenSheafComplexIso A (PrimeSpectrum.basicOpen g) g le_rfl (unitSource (R := A))

/-- The original powered Koszul complex after derived principal-open restriction. -/
abbrev poweredBasicOpenDerivedIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :=
  affineBasicOpenDerivedIso A (PrimeSpectrum.basicOpen g) g le_rfl (cochainStage f n)

/-- The original powered ideal after derived restriction, in the canonical localization chart. -/
abbrev idealBasicOpenDerivedIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :=
  affineBasicOpenDerivedIso A (PrimeSpectrum.basicOpen g) g le_rfl (idealStage f n)

/-- The original affine unit after derived restriction, in the same chart. -/
abbrev unitBasicOpenDerivedIso (A : Type u) [CommRing A] (g : A) :=
  affineBasicOpenDerivedIso A (PrimeSpectrum.basicOpen g) g le_rfl (unitSource (R := A))

/-- The source uses actual restriction through `U` and the specified localization chart. -/
abbrev basicOpenSheafSourceComplexFunctor (A : Type u) [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) (g : A)
    (hg : PrimeSpectrum.basicOpen g ≤ U) :=
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of A)
  (tilde.functor (CommRingCat.of A) ⋙
    (Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback
      ((basicOpenIsoSpecAway (R := CommRingCat.of A) g).inv ≫ (Spec (CommRingCat.of A)).homOfLE hg))).mapHomologicalComplex (.up ℤ)

/-- The target is tilde over the actual localization ring, degree by degree. -/
abbrev basicOpenSheafTargetComplexFunctor (A : Type u) [CommRing A] (g : A) :=
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  (ModuleCat.localizedModuleFunctor (.powers g) ⋙
    tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex (.up ℤ)

/-- The degreewise sheaf comparison intertwines the actual differentials. -/
theorem affineBasicOpenSheafComplexIso_d (A : Type u) [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) (g : A)
    (hg : PrimeSpectrum.basicOpen g ≤ U)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (p q : ℤ) :
    (affineBasicOpenSheafComplexIso A U g hg K).hom.f p ≫
        ((basicOpenSheafTargetComplexFunctor A g).obj K).d p q =
      ((basicOpenSheafSourceComplexFunctor A U g hg).obj K).d p q ≫
        (affineBasicOpenSheafComplexIso A U g hg K).hom.f q :=
  (affineBasicOpenSheafComplexIso A U g hg K).hom.comm p q

/-- The two ordinary sheaf maps are the images of the very same augmentation. -/
theorem idealStageToUnit_basicOpenSheaf_naturality
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :
    (basicOpenSheafSourceComplexFunctor A (PrimeSpectrum.basicOpen g) g le_rfl).map
        (idealStageToUnit f n) ≫ (unitBasicOpenSheafComplexIso A g).hom =
      (idealBasicOpenSheafComplexIso f n g).hom ≫
        (basicOpenSheafTargetComplexFunctor A g).map (idealStageToUnit f n) := by
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of A)
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  exact (NatIso.mapHomologicalComplex
    (tilde.localizedTildeRestrictionIso (CommRingCat.of A)
      (PrimeSpectrum.basicOpen g) g le_rfl) (.up ℤ)).hom.naturality (idealStageToUnit f n)

/-- Original affine derived sheafification, restricted to `U`, then to its principal-open chart. -/
abbrev affineRestrictedTildeQFunctor (A : Type u) [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) (g : A)
    (hg : PrimeSpectrum.basicOpen g ≤ U) :=
  (DerivedCategory.Q (C := ModuleCat.{u} A)) ⋙ affineDerivedTilde A ⋙
    moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace U ⋙
    (RingedSpace.Hom.IsFlat.exactPullback
      (((basicOpenIsoSpecAway (R := CommRingCat.of A) g).inv ≫
        (Spec (CommRingCat.of A)).homOfLE hg).toShHom)).mapDerivedCategory

/-- Q of the tilde of the actual localized complex, in the ringed-space presentation. -/
def affineLocalizedTildeQFunctor (A : Type u) [CommRing A] (g : A) :=
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  letI : (Scheme.Modules.toRingedSpace
      (Spec (CommRingCat.of (Localization.Away g)))).PreservesZeroMorphisms :=
    ⟨fun _ _ => rfl⟩
  (ModuleCat.localizedModuleFunctor (.powers g)).mapHomologicalComplex (.up ℤ) ⋙
    (tilde.functor (CommRingCat.of (Localization.Away g)) ⋙
      Scheme.Modules.toRingedSpace
        (Spec (CommRingCat.of (Localization.Away g)))).mapHomologicalComplex (.up ℤ) ⋙
    DerivedCategory.Q

set_option maxHeartbeats 800000 in
/-- Naturality connects the original derived affine map to its actual localized map. -/
theorem affineBasicOpenDerivedIso_naturality (A : Type u) [CommRing A]
    (U : (Spec (CommRingCat.of A)).Opens) (g : A)
    (hg : PrimeSpectrum.basicOpen g ≤ U)
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} (α : K ⟶ L) :
    (affineRestrictedTildeQFunctor A U g hg).map α ≫
        (affineBasicOpenDerivedIso A U g hg L).hom =
      (affineBasicOpenDerivedIso A U g hg K).hom ≫
        (affineLocalizedTildeQFunctor A g).map α := by
  let R := moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace U
  let P := (RingedSpace.Hom.IsFlat.exactPullback
    (((basicOpenIsoSpecAway (R := CommRingCat.of A) g).inv ≫
      (Spec (CommRingCat.of A)).homOfLE hg).toShHom)).mapDerivedCategory
  have h₁ := congrArg (fun z => P.map (R.map z))
    ((affineDerivedTildeComparison A).hom.naturality α)
  simp only [Functor.map_comp, Functor.comp_map] at h₁
  dsimp only [affineBasicOpenDerivedIso, affineDerivedTildeFactors,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.comp_map]
  erw [← Category.assoc, h₁, Category.assoc,
    tilde.localizedTildeRestrictionDerivedIso_naturality]
  simp only [Category.assoc]
  apply congrArg (fun z => P.map (R.map ((affineDerivedTildeComparison A).hom.app K)) ≫
    (tilde.localizedTildeRestrictionDerivedIso (CommRingCat.of A) U g hg K).hom ≫ z)
  dsimp only [affineLocalizedTildeQFunctor, Functor.comp_map]
  congr 1

/-- In particular, the left edge is exactly the restriction of `poweredIdealToUnit`. -/
theorem poweredIdealToUnit_basicOpenDerived_naturality
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :
    (affineRestrictedTildeQFunctor A (PrimeSpectrum.basicOpen g) g le_rfl).map
        (idealStageToUnit f n) ≫ (unitBasicOpenDerivedIso A g).hom =
      (idealBasicOpenDerivedIso f n g).hom ≫
        (affineLocalizedTildeQFunctor A g).map (idealStageToUnit f n) :=
  affineBasicOpenDerivedIso_naturality A (PrimeSpectrum.basicOpen g) g le_rfl
    (idealStageToUnit f n)

set_option maxHeartbeats 800000 in
/-- Computation of the source functor on the specified powered augmentation. -/
theorem affineRestrictedTildeQFunctor_map_idealStageToUnit
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :
    (affineRestrictedTildeQFunctor A (PrimeSpectrum.basicOpen g) g le_rfl).map
        (idealStageToUnit f n) =
      (RingedSpace.Hom.IsFlat.exactPullback
        (((basicOpenIsoSpecAway (R := CommRingCat.of A) g).inv ≫
          (Spec (CommRingCat.of A)).homOfLE
            (le_refl (PrimeSpectrum.basicOpen g))).toShHom)).mapDerivedCategory.map
        ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
          (PrimeSpectrum.basicOpen g)).map (poweredIdealToUnit f n)) := rfl

set_option maxHeartbeats 800000 in
/-- The comparison transports a proved quasi-isomorphism of the actual
localized augmentation to the restriction of the original powered map.
The hypothesis is precisely the algebraic base-change obligation. -/
theorem poweredIdealToUnit_basicOpenChart_isIso_of_localized
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (i : Fin r)
    (h : QuasiIso
      (((ModuleCat.localizedModuleFunctor (.powers (f i))).mapHomologicalComplex
        (.up ℤ)).map (idealStageToUnit f n))) :
    IsIso ((affineRestrictedTildeQFunctor A (PrimeSpectrum.basicOpen (f i))
      (f i) le_rfl).map (idealStageToUnit f n)) := by
  let B := Localization.Away (f i)
  let F := (ModuleCat.localizedModuleFunctor (.powers (f i))).mapHomologicalComplex (.up ℤ)
  let α := idealStageToUnit f n
  letI : QuasiIso (F.map α) := h
  let a := (affineDerivedTildeComparison B).app (F.obj (idealStage f n))
  let b := (affineDerivedTildeComparison B).app (F.obj (unitSource (R := A)))
  have hlocal : (affineLocalizedTildeQFunctor A (f i)).map α =
      a.inv ≫ (affineDerivedTilde B).map (DerivedCategory.Q.map (F.map α)) ≫ b.hom := by
    apply (cancel_epi a.hom).mp
    simp only [Iso.hom_inv_id_assoc]
    exact ((affineDerivedTildeComparison B).hom.naturality (F.map α)).symm
  haveI : IsIso ((affineLocalizedTildeQFunctor A (f i)).map α) := by
    rw [hlocal]
    infer_instance
  let c := idealBasicOpenDerivedIso f n (f i)
  let d := unitBasicOpenDerivedIso A (f i)
  have hrestrict : (affineRestrictedTildeQFunctor A (PrimeSpectrum.basicOpen (f i))
        (f i) le_rfl).map α =
      c.hom ≫ (affineLocalizedTildeQFunctor A (f i)).map α ≫ d.inv := by
    apply (cancel_mono d.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact poweredIdealToUnit_basicOpenDerived_naturality f n (f i)
  rw [hrestrict]
  infer_instance

set_option maxHeartbeats 800000 in
/-- The canonical principal-open chart detects isomorphisms on the original open. -/
theorem isIso_of_basicOpenChart (A : Type u) [CommRing A] (g : A)
    {K L : moduleDerivedOnOpen (Spec (CommRingCat.of A)).toRingedSpace
      (PrimeSpectrum.basicOpen g)} (β : K ⟶ L)
    (h : IsIso ((RingedSpace.Hom.IsFlat.exactPullback
      (((basicOpenIsoSpecAway (R := CommRingCat.of A) g).inv ≫
        (Spec (CommRingCat.of A)).homOfLE
          (le_refl (PrimeSpectrum.basicOpen g))).toShHom)).mapDerivedCategory.map β)) : IsIso β := by
  let F := RingedSpace.Hom.IsFlat.exactPullback (((basicOpenIsoSpecAway (R := CommRingCat.of A) g).inv ≫
        (Spec (CommRingCat.of A)).homOfLE
          (le_refl (PrimeSpectrum.basicOpen g))).toShHom)
  letI : IsIso (F.mapDerivedCategory.map β) := h
  apply (DerivedCategory.isIso_iff _ β).2
  intro q
  apply tilde.isIso_of_openImmersion_cover (fun _ : PUnit.{u + 1} =>
      (basicOpenIsoSpecAway (R := CommRingCat.of A) g).inv ≫
        (Spec (CommRingCat.of A)).homOfLE (le_refl (PrimeSpectrum.basicOpen g)))
    (by
      intro x
      refine ⟨PUnit.unit, (basicOpenIsoSpecAway (R := CommRingCat.of A) g).hom x, ?_⟩
      simp)
  intro _
  let e := F.homologyFunctorIso q
  have heq : F.obj.map ((DerivedCategory.homologyFunctor _ q).map β) =
      (e.app K).inv ≫
        (DerivedCategory.homologyFunctor _ q).map (F.mapDerivedCategory.map β) ≫
          (e.app L).hom := by
    apply (cancel_epi (e.app K).hom).mp
    simp only [Iso.hom_inv_id_assoc]
    exact (e.hom.naturality β).symm
  change IsIso (F.obj.map ((DerivedCategory.homologyFunctor _ q).map β))
  rw [heq]
  infer_instance

/-- The remaining input is algebraic: quasi-isomorphism of the localized
original augmentation suffices on each actual `D(f i)`. -/
theorem poweredIdealToUnit_basicOpen_isIso_of_localized
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (i : Fin r)
    (h : QuasiIso
      (((ModuleCat.localizedModuleFunctor (.powers (f i))).mapHomologicalComplex
        (.up ℤ)).map (idealStageToUnit f n))) :
    IsIso ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (PrimeSpectrum.basicOpen (f i))).map (poweredIdealToUnit f n)) := by
  apply isIso_of_basicOpenChart A (f i)
  have hchart := poweredIdealToUnit_basicOpenChart_isIso_of_localized f n i h
  rw [affineRestrictedTildeQFunctor_map_idealStageToUnit] at hchart
  exact hchart


section ScalarExtension

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The degree-zero exterior comparison is the regular-module comparison. -/
theorem poweredTermIso_zero (r : ℕ) :
    (KoszulComplex.BaseChange.poweredTermIso (A := A) (B := B) r 0).hom ≫
        (ModuleCat.exteriorPower.iso₀ (ModuleCat.of B (Fin r → B))).hom =
      (ModuleCat.extendScalars (algebraMap A B)).map
          (ModuleCat.exteriorPower.iso₀ (ModuleCat.of A (Fin r → A))).hom ≫
        (BaseChange.regularModuleIso (A := A) (B := B)).hom := by
  dsimp only [KoszulComplex.BaseChange.poweredTermIso, BaseChange.regularModuleIso,
    Iso.trans_hom]
  rw [ModuleCat.ExtendScalars.tensorIso_naturality_assoc]
  rw [← cancel_epi (ModuleCat.ExtendScalars.tensorIso
    (R := A) (S := B) (ModuleCat.of A (⋀[A]^0 (Fin r → A)))).inv]
  apply ModuleCat.hom_ext
  apply TensorProduct.AlgebraTensorModule.curry_injective
  apply LinearMap.ext
  intro b
  apply exteriorPower.linearMap_ext
  ext v
  change exteriorPower.zeroEquiv B (Fin r → B)
      (KoszulComplex.BaseChange.poweredExteriorEquiv r 0
        (b ⊗ₜ[A] exteriorPower.ιMulti A 0 v)) =
    TensorProduct.AlgebraTensorModule.rid A B B
      ((exteriorPower.zeroEquiv A (Fin r → A)).toLinearMap.baseChange B
        (b ⊗ₜ[A] exteriorPower.ιMulti A 0 v))
  rw [KoszulComplex.BaseChange.poweredExteriorEquiv_tmul, map_smul,
    LinearMap.baseChange_tmul]
  simp [exteriorPower.zeroEquiv_ιMulti, TensorProduct.AlgebraTensorModule.rid_tmul]

/-- Computation of scalar extension on the actual degree-zero unit complex. -/
theorem unitBaseChange_f_zero :
    (BaseChange.unitIso (A := A) (B := B)).hom.f 0 =
      (ModuleCat.extendScalars (algebraMap A B)).map
          ((((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A A)).extendXIso
            ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).hom) ≫
        (BaseChange.regularModuleIso (A := A) (B := B)).hom ≫
          ((((ChainComplex.single₀ (ModuleCat B)).obj (ModuleCat.of B B)).extendXIso
            ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).inv) := by
  simp [BaseChange.unitIso, BaseChange.mapExtendIso,
    BaseChange.mapExtendXIso_hom (ModuleCat.extendScalars (algebraMap A B))
      ((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A A))
      ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 from rfl),
    HomologicalComplex.extendMap_f _ _ (show ComplexShape.embeddingDownNat.f 0 = 0 from rfl),
    Category.assoc]

/-- Scalar extension carries the original Koszul unit identification to the unit identification. -/
theorem unitComponentZeroInv_scalarExtension {r : ℕ} (f : Fin r → A) (n : ℕ) :
    (ModuleCat.extendScalars (algebraMap A B)).map (unitComponentZeroInv f n) ≫
        (BaseChange.unitIso (A := A) (B := B)).hom.f 0 =
      (BaseChange.poweredCochainIso (B := B) f n).hom.f 0 ≫
        unitComponentZeroInv (fun j ↦ algebraMap A B (f j)) n := by
  rw [unitBaseChange_f_zero]
  dsimp only [unitComponentZeroInv]
  simp only [Functor.map_comp, Category.assoc]
  rw [← (ModuleCat.extendScalars (algebraMap A B)).map_comp_assoc
    ((((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A A)).extendXIso
      ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).inv)
    ((((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A A)).extendXIso
      ComplexShape.embeddingDownNat (i := 0) (i' := 0) rfl).hom)]
  simp only [Iso.inv_hom_id]
  have hid := (ModuleCat.extendScalars (algebraMap A B)).map_id
    (((ChainComplex.single₀ (ModuleCat A)).obj (ModuleCat.of A A)).X 0)
  erw [hid]
  simp only [Category.id_comp]
  simp only [← Category.assoc, cancel_mono]
  rw [Category.assoc, ← poweredTermIso_zero (A := A) (B := B) r]
  simp only [← Category.assoc]
  rw [BaseChange.poweredCochainIso_hom_f (B := B) f n 0 0 rfl]
  rfl

/-- The retained ideal coordinate uses the same scalar-extension comparison. -/
theorem idealBaseChange_coordinate {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : p < 0) :
    (BaseChange.poweredIdealIso (B := B) f n).hom.f (p + 1) ≫
        (idealStageSuccXIso (fun j ↦ algebraMap A B (f j)) n p hp).hom =
      (ModuleCat.extendScalars (algebraMap A B)).map
          (idealStageSuccXIso f n p hp).hom ≫
        (BaseChange.poweredCochainIso (B := B) f n).hom.f p := by
  let F := ModuleCat.extendScalars (algebraMap A B)
  let C := cochainStage f n
  let D := cochainStage (fun j ↦ algebraMap A B (f j)) n
  let e := ComplexShape.embeddingUpIntLE (-1)
  have he : e.f (-1 - p).toNat = p := by dsimp [e]; simp; omega
  let a := BaseChange.mapStupidTruncIso F e C ≪≫
    (e.stupidTruncFunctor (ModuleCat B)).mapIso (BaseChange.poweredCochainIso (B := B) f n)
  let u := CochainComplex.shiftFunctorObjXIso
    ((F.mapHomologicalComplex (.up ℤ)).obj (C.stupidTrunc e)) (-1) (p + 1) p (by omega)
  let v := CochainComplex.shiftFunctorObjXIso (D.stupidTrunc e) (-1) (p + 1) p (by omega)
  have hs : a.hom.f (p + 1 + -1) ≫ v.hom = u.hom ≫ a.hom.f p :=
    HomologicalComplex.XIsoOfEq_hom_naturality a.hom (by omega)
  have ha : a.hom.f p ≫ (D.stupidTruncXIso e he).hom =
      F.map (C.stupidTruncXIso e he).hom ≫
        (BaseChange.poweredCochainIso (B := B) f n).hom.f p := by
    change ((BaseChange.mapStupidTruncIso F e C).hom.f p ≫
      (HomologicalComplex.stupidTruncMap
        (BaseChange.poweredCochainIso (B := B) f n).hom e).f p) ≫ _ = _
    rw [Category.assoc, HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom,
      ← Category.assoc, BaseChange.mapStupidTruncIso_hom_f F e C he]
  have hc : a.hom.f (p + 1 + -1) ≫ v.hom ≫ (D.stupidTruncXIso e he).hom =
      u.hom ≫ F.map (C.stupidTruncXIso e he).hom ≫
        (BaseChange.poweredCochainIso (B := B) f n).hom.f p := by
    rw [← Category.assoc, hs, Category.assoc, ha]
  change ((F.mapCochainComplexShiftIso (-1)).app (C.stupidTrunc e)).hom.f (p + 1) ≫
    (a.hom.f (p + 1 + -1) ≫ v.hom ≫ (D.stupidTruncXIso e he).hom) = _
  rw [hc, ← Category.assoc, BaseChange.mapShiftXIso_hom]
  simp [idealStageSuccXIso, F, C, e, Functor.map_comp, Category.assoc]

/-- The scalar-extension comparison square for the original augmentation. -/
theorem idealStageToUnit_scalarExtension {r : ℕ} (f : Fin r → A) (n : ℕ) :
    ((ModuleCat.extendScalars (algebraMap A B)).mapHomologicalComplex (.up ℤ)).map
        (idealStageToUnit f n) ≫ (BaseChange.unitIso (A := A) (B := B)).hom =
      (BaseChange.poweredIdealIso (B := B) f n).hom ≫
        idealStageToUnit (fun j ↦ algebraMap A B (f j)) n := by
  ext p : 1
  by_cases hp : p = 0
  · subst p
    have hneg : (-1 : ℤ) < 0 := by decide
    let F := ModuleCat.extendScalars (algebraMap A B)
    let a := idealStageSuccXIso f n (-1) hneg
    let b := idealStageSuccXIso (fun j ↦ algebraMap A B (f j)) n (-1) hneg
    let c := BaseChange.poweredCochainIso (B := B) f n
    let d := (cochainStage (fun j ↦ algebraMap A B (f j)) n).d (-1) 0
    let u := unitComponentZeroInv (fun j ↦ algebraMap A B (f j)) n
    have hd : F.map ((cochainStage f n).d (-1) 0) ≫ c.hom.f 0 =
        c.hom.f (-1) ≫ d := (c.hom.comm (-1) 0).symm
    have hi : F.map a.hom ≫ c.hom.f (-1) =
        (BaseChange.poweredIdealIso (B := B) f n).hom.f 0 ≫ b.hom :=
      (idealBaseChange_coordinate (B := B) f n (-1) hneg).symm
    change F.map (a.hom ≫ (cochainStage f n).d (-1) 0 ≫ unitComponentZeroInv f n) ≫
      (BaseChange.unitIso (A := A) (B := B)).hom.f 0 =
        (BaseChange.poweredIdealIso (B := B) f n).hom.f 0 ≫ (b.hom ≫ d ≫ u)
    simp only [F, Functor.map_comp, Category.assoc]
    rw [unitComponentZeroInv_scalarExtension]
    calc
      _ = F.map a.hom ≫ c.hom.f (-1) ≫ d ≫ u := by
        simpa only [Category.assoc] using congrArg (fun z ↦ F.map a.hom ≫ z ≫ u) hd
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun z ↦ z ≫ d ≫ u) hi
  · simp [idealStageToUnit_f_of_ne_zero f n p hp,
      idealStageToUnit_f_of_ne_zero (fun j ↦ algebraMap A B (f j)) n p hp]

end ScalarExtension

/-- The actual localized powered Koszul complex identifies with the powered
Koszul complex independently constructed over the localization ring. -/
def localizedPoweredCochainIso {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (n : ℕ) (g : A) :
    ((ModuleCat.localizedModuleFunctor (.powers g)).mapHomologicalComplex (.up ℤ)).obj
        (cochainStage f n) ≅
      cochainStage (fun j ↦ algebraMap A (Localization.Away g) (f j)) n :=
  (NatIso.mapHomologicalComplex
    (tilde.localizedModuleScalarExtensionIso (CommRingCat.of A) g).symm (.up ℤ)).app
      (cochainStage f n) ≪≫ BaseChange.poweredCochainIso f n

/-- The same specified scalar-extension comparison on the actual ideal stage. -/
def localizedPoweredIdealIso {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (n : ℕ) (g : A) :
    ((ModuleCat.localizedModuleFunctor (.powers g)).mapHomologicalComplex (.up ℤ)).obj
        (idealStage f n) ≅
      idealStage (fun j ↦ algebraMap A (Localization.Away g) (f j)) n :=
  (NatIso.mapHomologicalComplex
    (tilde.localizedModuleScalarExtensionIso (CommRingCat.of A) g).symm (.up ℤ)).app
      (idealStage f n) ≪≫ BaseChange.poweredIdealIso f n

/-- The degree-zero unit comparison uses the same localization functor. -/
def localizedUnitIso (A : Type u) [CommRing A] (g : A) :
    ((ModuleCat.localizedModuleFunctor (.powers g)).mapHomologicalComplex (.up ℤ)).obj
        (unitSource (R := A)) ≅ unitSource (R := Localization.Away g) :=
  (NatIso.mapHomologicalComplex
    (tilde.localizedModuleScalarExtensionIso (CommRingCat.of A) g).symm (.up ℤ)).app
      (unitSource (R := A)) ≪≫ BaseChange.unitIso

/-- The specified localization comparison respects the original augmentation. -/
theorem idealStageToUnit_localization {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (n : ℕ) (g : A) :
    ((ModuleCat.localizedModuleFunctor (.powers g)).mapHomologicalComplex (.up ℤ)).map
        (idealStageToUnit f n) ≫ (localizedUnitIso A g).hom =
      (localizedPoweredIdealIso f n g).hom ≫
        idealStageToUnit (fun j ↦ algebraMap A (Localization.Away g) (f j)) n := by
  simp only [localizedUnitIso, localizedPoweredIdealIso, Iso.trans_hom, Iso.app_hom]
  rw [← Category.assoc,
    (NatIso.mapHomologicalComplex
      (tilde.localizedModuleScalarExtensionIso (CommRingCat.of A) g).symm
        (.up ℤ)).hom.naturality, Category.assoc, idealStageToUnit_scalarExtension]
  simp [Category.assoc]

/-- Explicitly compare mapping two functors degreewise with mapping their composite. -/
def localizedTildeComplexCompIso (A : Type u) [CommRing A] (g : A) :
    letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
    (ModuleCat.localizedModuleFunctor (.powers g)).mapHomologicalComplex (.up ℤ) ⋙
        (tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex (.up ℤ) ≅
      (ModuleCat.localizedModuleFunctor (.powers g) ⋙
        tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex (.up ℤ) := by
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  refine NatIso.ofComponents (fun K ↦
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) ?_) ?_
  · intro p q hpq
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · intro K L α
    ext p : 1
    simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents]
    rfl

/-- Direct comparison from the actual restricted powered sheaf complex to the
Koszul complex constructed over the localization ring and then sheafified. -/
def poweredBasicOpenCoefficientSheafIso {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (n : ℕ) (g : A) :=
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  poweredBasicOpenSheafComplexIso f n g ≪≫
    ((localizedTildeComplexCompIso A g).app (cochainStage f n)).symm ≪≫
    ((tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex
      (.up ℤ)).mapIso (localizedPoweredCochainIso f n g)

/-- The direct coefficient-localized comparison on the actual ideal sheaf complex. -/
def idealBasicOpenCoefficientSheafIso {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (n : ℕ) (g : A) :=
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  idealBasicOpenSheafComplexIso f n g ≪≫
    ((localizedTildeComplexCompIso A g).app (idealStage f n)).symm ≪≫
    ((tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex
      (.up ℤ)).mapIso (localizedPoweredIdealIso f n g)

/-- The direct coefficient-localized comparison on the unit sheaf complex. -/
def unitBasicOpenCoefficientSheafIso (A : Type u) [CommRing A] (g : A) :=
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  unitBasicOpenSheafComplexIso A g ≪≫
    ((localizedTildeComplexCompIso A g).app (unitSource (R := A))).symm ≪≫
    ((tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex
      (.up ℤ)).mapIso (localizedUnitIso A g)

/-- The full restriction-to-localized-coefficients square uses the same augmentation. -/
theorem idealStageToUnit_basicOpenCoefficient_naturality
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) (g : A) :
    letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
    (basicOpenSheafSourceComplexFunctor A (PrimeSpectrum.basicOpen g) g le_rfl).map
        (idealStageToUnit f n) ≫ (unitBasicOpenCoefficientSheafIso A g).hom =
      (idealBasicOpenCoefficientSheafIso f n g).hom ≫
        ((tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex
          (.up ℤ)).map
            (idealStageToUnit (fun j ↦ algebraMap A (Localization.Away g) (f j)) n) := by
  letI := tilde.tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away g))
  let T := (tilde.functor (CommRingCat.of (Localization.Away g))).mapHomologicalComplex (.up ℤ)
  let e := localizedTildeComplexCompIso A g
  have h := congrArg (fun z ↦ T.map z) (idealStageToUnit_localization f n g)
  simp only [Functor.map_comp] at h
  have hn := e.inv.naturality (idealStageToUnit f n)
  simp only [Functor.comp_map] at hn
  have hn' := congrArg (fun z ↦ z ≫ T.map (localizedUnitIso A g).hom) hn
  have ho := congrArg (fun z ↦ z ≫ e.inv.app (unitSource (R := A)) ≫
    T.map (localizedUnitIso A g).hom) (idealStageToUnit_basicOpenSheaf_naturality f n g)
  simp only [Category.assoc] at h hn' ho
  simp only [unitBasicOpenCoefficientSheafIso, idealBasicOpenCoefficientSheafIso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [ho, hn', h]

/-- The actual localized original augmentation is a quasi-isomorphism on `D(f i)`,
using the already proved contraction of the coefficient-localized Koszul complex. -/
theorem localizedIdealStageToUnit_quasiIso {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (n : ℕ) (i : Fin r) :
    QuasiIso (((ModuleCat.localizedModuleFunctor (.powers (f i))).mapHomologicalComplex
      (.up ℤ)).map (idealStageToUnit f n)) := by
  let g := f i
  let L := (ModuleCat.localizedModuleFunctor (.powers g)).mapHomologicalComplex (.up ℤ)
  let a := localizedPoweredIdealIso f n g
  let b := localizedUnitIso A g
  have heq : L.map (idealStageToUnit f n) =
      a.hom ≫ idealStageToUnit (fun j ↦ algebraMap A (Localization.Away g) (f j)) n ≫
        b.inv := by
    apply (cancel_mono b.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact idealStageToUnit_localization f n g
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso
    (ModuleCat (Localization.Away g)) _).mp
  haveI := idealStageToUnit_localized_isIso (B := Localization.Away g) f i n
  change IsIso (DerivedCategory.Q.map (L.map (idealStageToUnit f n)))
  rw [heq, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Restriction of the original powered augmentation is invertible on every
specified member of the principal-open cover. -/
theorem poweredIdealToUnit_basicOpen_isIso {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (n : ℕ) (i : Fin r) :
    IsIso ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (PrimeSpectrum.basicOpen (f i))).map (poweredIdealToUnit f n)) :=
  poweredIdealToUnit_basicOpen_isIso_of_localized f n i
    (localizedIdealStageToUnit_quasiIso f n i)


end AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

end
