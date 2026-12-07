module

public import ReasLib.Algebra.Homology.ChainComplex.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.RingTheory.Sequence.Koszul.Multiplication
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes as commutative monoid objects

@stack 062K

The exterior unit and wedge product assemble into chain maps for the Koszul differential. This
packages the ordinary module-valued Koszul complex as a commutative monoid in nonnegative chain
complexes, with commutativity measured by the Koszul braiding.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.MonObj

noncomputable section

universe u

namespace KoszulComplex

variable {R E : Type u} [CommRing R] [AddCommGroup E] [Module R E]

/-- The exterior unit assembled into a chain map from the tensor-unit complex. -/
@[stacks 062K "unit chain map of a module-valued Koszul complex"]
noncomputable def oneHom (phi : E →ₗ[R] R) :
    𝟙_ (ChainComplex (ModuleCat R) ℕ) ⟶ koszulComplex phi where
  f n :=
    (HomologicalComplex.tensorUnitIso (ModuleCat R) (down ℕ)).inv n ≫
      GradedObject.Monoidal.oneHom (koszulComplex phi).X
        (ModuleCat.exteriorPower.one (ModuleCat.of R E)) n
  comm' := by
    intro i j hij
    have hi : i ≠ 0 := by
      change j + 1 = i at hij
      omega
    exact (HomologicalComplex.isZero_single_obj_X (down ℕ) 0
      (𝟙_ (ModuleCat R)) i hi).eq_of_src _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exterior multiplication assembled into a multiplication chain map on a Koszul complex. -/
@[stacks 062K "multiplication chain map of a module-valued Koszul complex"]
noncomputable def mulHom (phi : E →ₗ[R] R) :
    HomologicalComplex.tensorObj (koszulComplex phi) (koszulComplex phi) ⟶
      koszulComplex phi where
  f n := HomologicalComplex.mapBifunctorDesc
    (K₁ := koszulComplex phi) (K₂ := koszulComplex phi)
    (F := curriedTensor (ModuleCat R)) (c := down ℕ)
    fun p q h ↦ ModuleCat.exteriorPower.mul (ModuleCat.of R E) p q ≫
      eqToHom (congrArg (koszulComplex phi).X h)
  comm' := by
    intro i j hij
    change j + 1 = i at hij
    subst i
    have e1 (a b : ℕ) : ε₁ (down ℕ) (down ℕ) (down ℕ) (a, b) = 1 := rfl
    have e2 (a b : ℕ) : ε₂ (down ℕ) (down ℕ) (down ℕ) (a, b) = (-1 : ℤˣ) ^ a := rfl
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change p + q = j + 1 at h
    rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc,
      HomologicalComplex.ι_mapBifunctorDesc_assoc]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q =>
        have hj : j = q := by omega
        subst j
        rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp),
          HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ 0
            (show (down ℕ).Rel (q + 1) q from rfl) q (by simp)]
        simpa only [Category.assoc, Linear.units_smul_comp,
          HomologicalComplex.ι_mapBifunctorDesc, ChainComplex.of_d,
          curriedTensor_obj_map, CategoryTheory.Limits.zero_comp, zero_add,
          e2, pow_zero, one_smul] using
          koszulDifferential_zero_mul phi q
    | succ p =>
      cases q with
      | zero =>
        have hj : j = p := by omega
        subst j
        rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
            (show (down ℕ).Rel (p + 1) p from rfl) 0 p (by simp),
          HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)]
        simpa only [Category.assoc, Linear.units_smul_comp,
          HomologicalComplex.ι_mapBifunctorDesc, ChainComplex.of_d,
          curriedTensor_map_app, CategoryTheory.Limits.zero_comp, add_zero, e1, one_smul] using
          koszulDifferential_mul_zero_right phi p
      | succ q =>
        have hj : j = p + (q + 1) := by omega
        subst j
        rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _
            (show (down ℕ).Rel (p + 1) p from rfl) (q + 1) (p + (q + 1)) rfl,
          HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ (p + 1)
            (show (down ℕ).Rel (q + 1) q from rfl) (p + (q + 1)) (by
              change (p + 1) + q = p + (q + 1)
              omega)]
        simpa only [Category.assoc, Linear.units_smul_comp,
          HomologicalComplex.ι_mapBifunctorDesc, ChainComplex.of_d,
          curriedTensor_map_app, curriedTensor_obj_map, e1, e2, one_smul,
          Units.smul_def, Units.val_pow_eq_pow_val, Units.coe_neg_one, Linear.smul_comp,
          eqToHom_refl, Category.comp_id] using
          koszulDifferential_mul phi p q

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem oneHom_component_eq (phi : E →ₗ[R] R) :
    HomologicalComplex.Monoidal.unitHomComponent (oneHom phi) =
      ModuleCat.exteriorPower.one (ModuleCat.of R E) := by
  unfold HomologicalComplex.Monoidal.unitHomComponent
  change (HomologicalComplex.singleObjXSelf (down ℕ) 0 (𝟙_ (ModuleCat R))).inv ≫
    ((HomologicalComplex.tensorUnitIso (ModuleCat R) (down ℕ)).inv 0 ≫
      GradedObject.Monoidal.oneHom (koszulComplex phi).X
        (ModuleCat.exteriorPower.one (ModuleCat.of R E)) 0) = _
  rw [GradedObject.Monoidal.oneHom_zero]
  simp [HomologicalComplex.tensorUnitIso, GradedObject.isoMk,
    GradedObject.Monoidal.tensorUnit₀, HomologicalComplex.singleObjXIsoOfEq,
    HomologicalComplex.singleObjXSelf]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The assembled Koszul unit is a left identity. -/
theorem oneHom_mulHom (phi : E →ₗ[R] R) :
    oneHom phi ▷ koszulComplex phi ≫ mulHom phi =
      (λ_ (koszulComplex phi)).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_epi ((HomologicalComplex.leftUnitor (koszulComplex phi)).inv.f n)).mp
  change (HomologicalComplex.leftUnitor' (koszulComplex phi)).inv n ≫
      ((HomologicalComplex.tensorHom (oneHom phi) (𝟙 (koszulComplex phi))).f n ≫
        (mulHom phi).f n) =
    (HomologicalComplex.leftUnitor' (koszulComplex phi)).inv n ≫ (HomologicalComplex.leftUnitor' (koszulComplex phi)).hom n
  have hright : (HomologicalComplex.leftUnitor' (koszulComplex phi)).inv n ≫
      (HomologicalComplex.leftUnitor' (koszulComplex phi)).hom n = 𝟙 _ :=
    congrFun (Iso.inv_hom_id (HomologicalComplex.leftUnitor' (koszulComplex phi))) n
  rw [hright, HomologicalComplex.leftUnitor'_inv]
  simp only [Category.assoc, HomologicalComplex.ι_mapBifunctorMap_assoc]
  change (λ_ ((koszulComplex phi).X n)).inv ≫
    ((HomologicalComplex.singleObjXSelf (down ℕ) 0 (𝟙_ (ModuleCat R))).inv ▷ (koszulComplex phi).X n) ≫
    ((oneHom phi).f 0 ▷ (koszulComplex phi).X n) ≫
    ((koszulComplex phi).X 0 ◁ (𝟙 ((koszulComplex phi).X n))) ≫
    HomologicalComplex.ιTensorObj (koszulComplex phi) (koszulComplex phi) 0 n n (zero_add n) ≫
    (mulHom phi).f n = _
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← comp_whiskerRight_assoc]
  change (λ_ ((koszulComplex phi).X n)).inv ≫
    (HomologicalComplex.Monoidal.unitHomComponent (oneHom phi) ▷
      (koszulComplex phi).X n) ≫ _ = _
  rw [oneHom_component_eq]
  dsimp [mulHom]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  rw [← ModuleCat.exteriorPower.one_mul]
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The assembled Koszul unit is a right identity. -/
theorem mulHom_oneHom (phi : E →ₗ[R] R) :
    koszulComplex phi ◁ oneHom phi ≫ mulHom phi =
      (ρ_ (koszulComplex phi)).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply (cancel_epi ((HomologicalComplex.rightUnitor (koszulComplex phi)).inv.f n)).mp
  change (HomologicalComplex.rightUnitor' (koszulComplex phi)).inv n ≫
      ((HomologicalComplex.tensorHom (𝟙 (koszulComplex phi)) (oneHom phi)).f n ≫
        (mulHom phi).f n) =
    (HomologicalComplex.rightUnitor' (koszulComplex phi)).inv n ≫ (HomologicalComplex.rightUnitor' (koszulComplex phi)).hom n
  have hright : (HomologicalComplex.rightUnitor' (koszulComplex phi)).inv n ≫
      (HomologicalComplex.rightUnitor' (koszulComplex phi)).hom n = 𝟙 _ :=
    congrFun (Iso.inv_hom_id (HomologicalComplex.rightUnitor' (koszulComplex phi))) n
  rw [hright, HomologicalComplex.rightUnitor'_inv]
  simp only [Category.assoc, HomologicalComplex.ι_mapBifunctorMap_assoc]
  change (ρ_ ((koszulComplex phi).X n)).inv ≫
    ((koszulComplex phi).X n ◁ (HomologicalComplex.singleObjXSelf (down ℕ) 0 (𝟙_ (ModuleCat R))).inv) ≫
    ((𝟙 ((koszulComplex phi).X n)) ▷ (HomologicalComplex.tensorUnit (ModuleCat R) (down ℕ)).X 0) ≫
    ((koszulComplex phi).X n ◁ (oneHom phi).f 0) ≫
    HomologicalComplex.ιTensorObj (koszulComplex phi) (koszulComplex phi) n 0 n (add_zero n) ≫
    (mulHom phi).f n = _
  simp only [MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [← whiskerLeft_comp_assoc]
  change (ρ_ ((koszulComplex phi).X n)).inv ≫
    ((koszulComplex phi).X n ◁
      HomologicalComplex.Monoidal.unitHomComponent (oneHom phi)) ≫ _ = _
  rw [oneHom_component_eq]
  dsimp [mulHom]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  rw [← ModuleCat.exteriorPower.mul_one]
  simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The assembled exterior multiplication on a Koszul complex is associative. -/
theorem mulHom_assoc (phi : E →ₗ[R] R) :
    (mulHom phi ▷ koszulComplex phi) ≫ mulHom phi =
      (α_ (koszulComplex phi) (koszulComplex phi) (koszulComplex phi)).hom ≫
        (koszulComplex phi ◁ mulHom phi) ≫ mulHom phi := by
  change (HomologicalComplex.tensorHom (mulHom phi) (𝟙 (koszulComplex phi))) ≫
      mulHom phi =
    (HomologicalComplex.associator (koszulComplex phi) (koszulComplex phi) (koszulComplex phi)).hom ≫
      (HomologicalComplex.tensorHom (𝟙 (koszulComplex phi)) (mulHom phi)) ≫
        mulHom phi
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r h
  change _ = HomologicalComplex.mapBifunctor₁₂.ι _ _ _ _ _ _ _ p q r n h ≫
    ((HomologicalComplex.mapBifunctorAssociatorX (curriedAssociatorNatIso (ModuleCat R))
      _ _ _ _ _ _ n).hom ≫ _)
  rw [HomologicalComplex.ι_mapBifunctorAssociatorX_hom_assoc]
  rw [HomologicalComplex.mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ p q r (p + q) n rfl h]
  rw [HomologicalComplex.mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ p q r (q + r) n rfl (by
    change p + (q + r) = n
    change (p + q) + r = n at h
    omega)]
  simp only [HomologicalComplex.comp_f]
  simp only [HomologicalComplex.tensorHom, Category.assoc,
    HomologicalComplex.ι_mapBifunctorMap_assoc, curriedTensor_map_app,
    curriedTensor_obj_map, HomologicalComplex.id_f, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight]
  erw [Category.id_comp, Category.id_comp]
  rw [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]
  dsimp only [mulHom]
  rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc]
  rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc]
  change (p + q) + r = n at h
  subst n
  simp only [eqToHom_refl, Category.comp_id]
  have hm := congrArg
    (fun f ↦ f ≫ eqToHom (congrArg
      (fun d ↦ (ModuleCat.of R E).exteriorPower d) (Nat.add_assoc p q r).symm))
    (ModuleCat.exteriorPower.mul_assoc (ModuleCat.of R E) p q r)
  simpa [Category.assoc] using hm.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exterior multiplication is commutative for the Koszul braiding on chain complexes. -/
theorem mulHom_comm (phi : E →ₗ[R] R) :
    (β_ (koszulComplex phi) (koszulComplex phi)).hom ≫ mulHom phi =
      mulHom phi := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change HomologicalComplex.ιTensorObj _ _ p q n h ≫
    ((HomologicalComplex.Koszul.braiding (down ℕ) _ _).hom.f n ≫ _) = _
  rw [HomologicalComplex.Koszul.ι_braiding_hom_assoc]
  dsimp [mulHom]
  rw [HomologicalComplex.ι_mapBifunctorDesc, HomologicalComplex.ι_mapBifunctorDesc]
  rw [Linear.units_smul_comp, ← Category.assoc, ModuleCat.exteriorPower.mul_braiding]
  change p + q = n at h
  subst n
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (-1 : ℤ) ^ (p * q) •
    ((-1 : R) ^ (p * q) • (ModuleCat.exteriorPower.mul (ModuleCat.of R E) p q x)) = _
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one,
    smul_smul, ← mul_pow]
  simp
  rfl

/-- The canonical monoid-object structure on a module-valued Koszul chain complex. -/
@[stacks 062K "monoid-object structure on a module-valued Koszul complex",
  stacks 0GZJ "monoid-object structure on powered Koszul complexes", implicit_reducible]
noncomputable instance monObj (phi : E →ₗ[R] R) : MonObj (koszulComplex phi) where
  one := oneHom phi
  mul := mulHom phi
  one_mul := oneHom_mulHom phi
  mul_one := mulHom_oneHom phi
  mul_assoc := mulHom_assoc phi

/-- A module-valued Koszul chain complex is commutative for the Koszul braiding. -/
@[stacks 062K "commutativity of a module-valued Koszul complex"]
noncomputable instance isCommMonObj (phi : E →ₗ[R] R) :
    IsCommMonObj (koszulComplex phi) where
  mul_comm := mulHom_comm phi

/-- Definition 15.28.1 (1) and Definition 17.24.1 (062K): the module-valued Koszul complex,
bundled as a commutative differential graded algebra in nonnegative chain complexes. -/
@[stacks 0622 "(1), exterior Koszul differential graded algebra",
  stacks 062K "module-valued Koszul commutative differential graded algebra",
  stacks 0GZJ "powered Koszul commutative differential graded algebra", implicit_reducible]
noncomputable def commMon (phi : E →ₗ[R] R) :
    CommMon (ChainComplex (ModuleCat R) ℕ) where
  X := koszulComplex phi
  mon := monObj phi
  comm := isCommMonObj phi

/-- The underlying chain complex of the bundled Koszul algebra is its Koszul complex. -/
@[simp]
theorem commMon_X (phi : E →ₗ[R] R) :
    (commMon phi).X = koszulComplex phi := rfl

/-- The unit of the bundled Koszul algebra is the assembled exterior unit. -/
@[simp]
theorem commMon_one (phi : E →ₗ[R] R) :
    η[(commMon phi).X] = oneHom phi := rfl

/-- The multiplication of the bundled Koszul algebra is the assembled exterior product. -/
@[simp]
theorem commMon_mul (phi : E →ₗ[R] R) :
    μ[(commMon phi).X] = mulHom phi := rfl

/-- The degree-zero component of the Koszul unit is the exterior unit. -/
@[simp]
theorem oneHom_component (phi : E →ₗ[R] R) :
    HomologicalComplex.Monoidal.unitHomComponent (oneHom phi) =
      ModuleCat.exteriorPower.one (ModuleCat.of R E) :=
  oneHom_component_eq phi

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The `(n, m)` component of Koszul multiplication is exterior multiplication. -/
@[simp]
theorem mulHom_component (phi : E →ₗ[R] R) (n m : ℕ) :
    HomologicalComplex.Monoidal.tensorHomComponent (mulHom phi) n m =
      ModuleCat.exteriorPower.mul (ModuleCat.of R E) n m := by
  unfold HomologicalComplex.Monoidal.tensorHomComponent
  change HomologicalComplex.ιTensorObj (koszulComplex phi) (koszulComplex phi)
    n m (n + m) rfl ≫ HomologicalComplex.mapBifunctorDesc _ = _
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  simp

end KoszulComplex
