module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Derivation
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Monoid
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Koszul.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Zero
public import ReasLib.Algebra.Homology.ChainComplex.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes as commutative monoid objects

The exterior unit and wedge product assemble into chain maps for the Koszul differential.  The
resulting object is the canonical commutative monoid in nonnegative chain complexes, where
commutativity uses the Koszul braiding.  This is the structural owner of the Koszul algebra; the
underlying chain complex and the componentwise exterior algebra remain available through
projection lemmas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.MonObj

noncomputable section

-- Universe-bounded tensor-colimit preservation makes the induced structures larger.
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u v

namespace SheafOfModules.RingedSite.Koszul

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable (O : Sheaf J CommRingCat.{max u v})

/-- The exterior unit assembled into a morphism from the tensor-unit chain complex. -/
@[stacks 062K "unit chain map of the Koszul complex"]
noncomputable def oneHom {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    𝟙_ (ChainComplex (ringedSiteModuleCategory J O) ℕ) ⟶ complex O phi where
  f n :=
    (HomologicalComplex.tensorUnitIso
        (ringedSiteModuleCategory J O) (down ℕ)).inv n ≫
      ExteriorPower.oneHom O F n
  comm' i j h := by
    apply (HomologicalComplex.isZero_single_obj_X (down ℕ) 0 _ i ?_).eq_of_src
    change j + 1 = i at h
    exact fun hi => Nat.succ_ne_zero j (h.trans hi)

-- A componentwise Leibniz rule assembles to a chain map for the total tensor differential.
private theorem tensorMul_comm_d {V : Type*} [Category V] [MonoidalCategory V]
    [Preadditive V]
    [(curriedTensor V).Additive] [∀ X : V, ((curriedTensor V).obj X).Additive]
    (K : ChainComplex V ℕ) [HomologicalComplex.HasTensor K K]
    (mul : ∀ p q : ℕ, K.X p ⊗ K.X q ⟶ K.X (p + q))
    (d : GradedObject.Predifferential K.X)
    (f : ∀ n : ℕ, (HomologicalComplex.tensorObj K K).X n ⟶ K.X n)
    (hD : ∀ n : ℕ, K.d (n + 1) n = d n)
    (hf : ∀ p q n : ℕ, ∀ h : p + q = n,
      HomologicalComplex.ιTensorObj K K p q n h ≫ f n =
        mul p q ≫ eqToHom (congrArg K.X h))
    (hpos : ∀ n m : ℕ,
      mul (n + 1) (m + 1) ≫ eqToHom (congrArg K.X (Nat.succ_add n (m + 1))) ≫
          d (n + (m + 1)) =
        (d n ▷ K.X (m + 1)) ≫ mul n (m + 1) +
          ((-1 : ℤ) ^ (n + 1)) • ((K.X (n + 1) ◁ d m) ≫ mul (n + 1) m ≫
            eqToHom (congrArg K.X ((Nat.succ_add n m).trans (Nat.add_succ n m).symm))))
    (hR : ∀ n : ℕ,
      mul (n + 1) 0 ≫ eqToHom (congrArg K.X (Nat.add_zero (n + 1))) ≫ d n =
        (d n ▷ K.X 0) ≫ mul n 0 ≫ eqToHom (congrArg K.X (Nat.add_zero n)))
    (hL : ∀ m : ℕ,
      mul 0 (m + 1) ≫ eqToHom (congrArg K.X (Nat.zero_add (m + 1))) ≫ d m =
        (K.X 0 ◁ d m) ≫ mul 0 m ≫ eqToHom (congrArg K.X (Nat.zero_add m)))
    (i j : ℕ) (h : (down ℕ).Rel i j) :
    f i ≫ K.d i j = (HomologicalComplex.tensorObj K K).d i j ≫ f j := by
  let T := curriedTensor V
  have hd (a b : ℕ) (hab : a = b + 1) :
      K.d a b = eqToHom (congrArg K.X hab) ≫ d b := by
    subst a
    rw [eqToHom_refl, Category.id_comp, hD]
  have hz : ¬ (down ℕ).Rel 0 ((down ℕ).next 0) := Nat.succ_ne_zero _
  have he1 (a b : ℕ) : ε₁ (down ℕ) (down ℕ) (down ℕ) (a, b) = 1 := rfl
  have he2 (a b : ℕ) : ε₂ (down ℕ) (down ℕ) (down ℕ) (a, b) = (-1 : ℤˣ) ^ a := rfl
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  change p + q = i at hpq
  change j + 1 = i at h
  rw (config := { transparency := .all })
    [← Category.assoc, hf p q i hpq, Category.assoc]
  simp only [HomologicalComplex.mapBifunctor.d_eq,
    Preadditive.add_comp, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁_assoc,
    HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      have hj : j = q := by omega
      subst j
      subst i
      rw (config := { transparency := .all })
        [HomologicalComplex.mapBifunctor.d₁_eq_zero K K T (down ℕ) 0 (q + 1) q hz,
          HomologicalComplex.mapBifunctor.d₂_eq K K T (down ℕ) 0
            (show (down ℕ).Rel (q + 1) q from rfl) q (by change 0 + q = q; omega)]
      simp only [Category.assoc, he2, pow_zero,
        one_smul, CategoryTheory.Limits.zero_comp, zero_add]
      rw (config := { transparency := .all })
        [hf 0 q q (Nat.zero_add q), hd (0 + (q + 1)) q (Nat.zero_add (q + 1))]
      simpa only [T, curriedTensor_obj_map, curriedTensor_map_app, hD,
        eqToHom_refl, Category.comp_id, Category.id_comp] using hL q
  | succ p =>
    cases q with
    | zero =>
      have hj : j = p := by omega
      subst j
      subst i
      rw (config := { transparency := .all })
        [HomologicalComplex.mapBifunctor.d₁_eq K K T (down ℕ)
          (show (down ℕ).Rel (p + 1) p from rfl) 0 p (by change p + 0 = p; omega),
          HomologicalComplex.mapBifunctor.d₂_eq_zero K K T (down ℕ) (p + 1) 0 p hz]
      simp only [Category.assoc, he1,
        one_smul, CategoryTheory.Limits.zero_comp, add_zero]
      rw (config := { transparency := .all })
        [hf p 0 p (Nat.add_zero p), hd (p + 1 + 0) p (Nat.add_zero (p + 1))]
      simpa only [T, curriedTensor_obj_map, curriedTensor_map_app, hD,
        eqToHom_refl, Category.comp_id, Category.id_comp] using hR p
    | succ q =>
      have hj : j = p + (q + 1) := by omega
      subst j
      subst i
      rw (config := { transparency := .all })
        [HomologicalComplex.mapBifunctor.d₁_eq K K T (down ℕ)
          (show (down ℕ).Rel (p + 1) p from rfl) (q + 1) (p + (q + 1)) rfl,
          HomologicalComplex.mapBifunctor.d₂_eq K K T (down ℕ) (p + 1)
            (show (down ℕ).Rel (q + 1) q from rfl) (p + (q + 1))
            (by change (p + 1) + q = p + (q + 1); omega)]
      simp only [Linear.units_smul_comp, Category.assoc, he1, he2, one_smul]
      rw (config := { transparency := .all })
        [hf p (q + 1) (p + (q + 1)) rfl,
          hf (p + 1) q (p + (q + 1))
            ((Nat.succ_add p q).trans (Nat.add_succ p q).symm),
          hd (p + 1 + (q + 1)) (p + (q + 1)) (Nat.succ_add p (q + 1))]
      simpa only [T, curriedTensor_obj_map, curriedTensor_map_app, hD,
        Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        eqToHom_refl, Category.comp_id, Category.id_comp] using hpos p q

set_option maxHeartbeats 2000000 in
/-- Exterior multiplication assembled into a multiplication chain map on the Koszul complex. -/
@[stacks 062K "multiplication chain map of the Koszul complex"]
noncomputable def mulHom {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    HomologicalComplex.tensorObj (complex O phi) (complex O phi) ⟶ complex O phi where
  f n := HomologicalComplex.mapBifunctorDesc
    (K₁ := complex O phi) (K₂ := complex O phi)
    (F := curriedTensor (ringedSiteModuleCategory J O)) (c := down ℕ)
    fun p q h ↦ ExteriorPower.mul O F p q ≫
      eqToHom (congrArg (complex O phi).X h)
  comm' i j h := by
    exact tensorMul_comm_d (complex O phi) (ExteriorPower.mul O F)
      (differential O phi)
      (fun n => HomologicalComplex.mapBifunctorDesc
        (K₁ := complex O phi) (K₂ := complex O phi)
        (F := curriedTensor (ringedSiteModuleCategory J O)) (c := down ℕ)
        (fun p q h => ExteriorPower.mul O F p q ≫
          eqToHom (congrArg (complex O phi).X h)))
      (fun n => by
        change ChainComplex.of.d (ExteriorPower.sheaf O F) (differential O phi)
          (n + 1) n = differential O phi n
        exact ChainComplex.of_d _ _ n)
      (fun p q n hn => HomologicalComplex.ι_mapBifunctorDesc
        (K₁ := complex O phi) (K₂ := complex O phi)
        (F := curriedTensor (ringedSiteModuleCategory J O)) (c := down ℕ)
        (fun p q h => ExteriorPower.mul O F p q ≫
          eqToHom (congrArg (complex O phi).X h)) p q hn)
      (differential_mul O phi) (differential_mul_zero_right O phi)
      (differential_zero_mul O phi) i j h

/-- The assembled Koszul unit is a left identity. -/
theorem oneHom_mulHom {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    oneHom O phi ▷ complex O phi ≫ mulHom O phi =
      (λ_ (complex O phi)).hom := by
  apply (HomologicalComplex.forget (ringedSiteModuleCategory J O) (down ℕ)).map_injective
  change GradedObject.Monoidal.tensorHom
      ((HomologicalComplex.tensorUnitIso (ringedSiteModuleCategory J O) (down ℕ)).inv ≫
        ExteriorPower.oneHom O F) (𝟙 _) ≫ ExteriorPower.mulHom O F =
    GradedObject.Monoidal.tensorHom
      (HomologicalComplex.tensorUnitIso (ringedSiteModuleCategory J O) (down ℕ)).inv
      (𝟙 _) ≫ (λ_ (ExteriorPower.gradedObject O F)).hom
  rw [← ExteriorPower.oneHom_mulHom O F]
  change GradedObject.Monoidal.tensorHom
      ((HomologicalComplex.tensorUnitIso (ringedSiteModuleCategory J O) (down ℕ)).inv ≫
        ExteriorPower.oneHom O F) (𝟙 _) ≫ ExteriorPower.mulHom O F =
    GradedObject.Monoidal.tensorHom
      (HomologicalComplex.tensorUnitIso (ringedSiteModuleCategory J O) (down ℕ)).inv (𝟙 _) ≫
      GradedObject.Monoidal.tensorHom (ExteriorPower.oneHom O F) (𝟙 _) ≫
        ExteriorPower.mulHom O F
  rw [← Category.assoc, GradedObject.Monoidal.tensorHom_comp_tensorHom, Category.id_comp]

/-- The assembled Koszul unit is a right identity. -/
theorem mulHom_oneHom {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    complex O phi ◁ oneHom O phi ≫ mulHom O phi =
      (ρ_ (complex O phi)).hom := by
  apply (HomologicalComplex.forget (ringedSiteModuleCategory J O) (down ℕ)).map_injective
  change GradedObject.Monoidal.tensorHom (𝟙 _)
      ((HomologicalComplex.tensorUnitIso (ringedSiteModuleCategory J O) (down ℕ)).inv ≫
        ExteriorPower.oneHom O F) ≫ ExteriorPower.mulHom O F =
    GradedObject.Monoidal.tensorHom (𝟙 _)
      (HomologicalComplex.tensorUnitIso (ringedSiteModuleCategory J O) (down ℕ)).inv ≫
        (ρ_ (ExteriorPower.gradedObject O F)).hom
  rw [← ExteriorPower.mulHom_oneHom O F]
  change GradedObject.Monoidal.tensorHom (𝟙 _)
      ((HomologicalComplex.tensorUnitIso (ringedSiteModuleCategory J O) (down ℕ)).inv ≫
        ExteriorPower.oneHom O F) ≫ ExteriorPower.mulHom O F =
    GradedObject.Monoidal.tensorHom (𝟙 _)
      (HomologicalComplex.tensorUnitIso (ringedSiteModuleCategory J O) (down ℕ)).inv ≫
      GradedObject.Monoidal.tensorHom (𝟙 _) (ExteriorPower.oneHom O F) ≫
        ExteriorPower.mulHom O F
  rw [← Category.assoc, GradedObject.Monoidal.tensorHom_comp_tensorHom, Category.id_comp]

/-- The assembled Koszul multiplication is associative. -/
theorem mulHom_assoc {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    (mulHom O phi ▷ complex O phi) ≫ mulHom O phi =
      (α_ (complex O phi) (complex O phi) (complex O phi)).hom ≫
        (complex O phi ◁ mulHom O phi) ≫ mulHom O phi := by
  apply HomologicalComplex.Hom.ext
  exact ExteriorPower.mulHom_assoc O F

set_option maxHeartbeats 2000000 in
private theorem exterior_mul_swap {F : ringedSiteModuleCategory J O} (n m : ℕ) :
    (β_ (ExteriorPower.sheaf O F n) (ExteriorPower.sheaf O F m)).hom ≫
        ExteriorPower.mul O F m n ≫
        eqToHom (congrArg (ExteriorPower.sheaf O F) (Nat.add_comm m n)) =
      ((-1 : ℤ) ^ (n * m)) • ExteriorPower.mul O F n m := by
  have hp :
      (β_ (ExteriorPower.presheaf O F n) (ExteriorPower.presheaf O F m)).hom ≫
          PresheafOfModules.ExteriorPower.mulHom O.obj F.val m n ≫
          eqToHom (congrArg (ExteriorPower.presheaf O F) (Nat.add_comm m n)) =
        ((-1 : ℤ) ^ (n * m)) • PresheafOfModules.ExteriorPower.mulHom O.obj F.val n m := by
    apply PresheafOfModules.hom_ext
    intro U
    simp only [PresheafOfModules.comp_app, PresheafOfModules.zsmul_app]
    change (β_ ((ExteriorPower.presheaf O F n).obj U)
        ((ExteriorPower.presheaf O F m).obj U)).hom ≫
        ModuleCat.exteriorPower.mul (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U) m n ≫
        (PresheafOfModules.evaluation _ U).map
          (eqToHom (congrArg (ExteriorPower.presheaf O F) (Nat.add_comm m n))) =
      ((-1 : ℤ) ^ (n * m)) •
        ModuleCat.exteriorPower.mul (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U) n m
    rw [eqToHom_map]
    change (β_ ((PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U).exteriorPower n)
        ((PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U).exteriorPower m)).hom ≫
        ModuleCat.exteriorPower.mul (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U) m n ≫
        eqToHom (congrArg
          (fun d => (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U).exteriorPower d)
          (Nat.add_comm m n)) =
      ((-1 : ℤ) ^ (n * m)) •
        ModuleCat.exteriorPower.mul (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U) n m
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change eqToHom
        (congrArg (fun d => (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U).exteriorPower d)
          (Nat.add_comm m n))
        (ModuleCat.exteriorPower.gradedMulFun (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U) y x) =
      ((-1 : ℤ) ^ (n * m)) •
        ModuleCat.exteriorPower.gradedMulFun (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U) x y
    have hc {a b : ℕ} (h : a = b)
        (t : (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U).exteriorPower a) :
        (eqToHom (congrArg
          (fun d => (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U).exteriorPower d) h) t).1 = t.1 := by
      subst b
      rfl
    apply Subtype.ext
    rw [hc (Nat.add_comm m n)]
    have hg := (Subtype.heq_iff_coe_eq (by intro t; simp only [Nat.add_comm])).mp
      (ModuleCat.exteriorPower.gradedMulFun_comm
        (PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U) x y)
    simpa only [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul (O.obj.obj U),
      Int.cast_pow, Int.cast_neg, Int.cast_one] using hg
  letI : (moduleSheafification O).Additive := by
    letI := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
      (moduleSheafification O)
    exact Functor.additive_of_preservesBinaryBiproducts (moduleSheafification O)
  letI : (moduleSheafification O).Braided :=
    inferInstanceAs (Localization.Monoidal.toMonoidalCategory
      (PresheafOfModules.sheafification (𝟙 (ringSheaf J O).obj))
      (Tensor.weakEquivalences O) (Iso.refl _)).Braided
  change (β_ ((moduleSheafification O).obj (ExteriorPower.presheaf O F n))
      ((moduleSheafification O).obj (ExteriorPower.presheaf O F m))).hom ≫
      Functor.LaxMonoidal.μ (moduleSheafification O)
        (ExteriorPower.presheaf O F m) (ExteriorPower.presheaf O F n) ≫
      (moduleSheafification O).map
        (PresheafOfModules.ExteriorPower.mulHom O.obj F.val m n) ≫ _ =
    ((-1 : ℤ) ^ (n * m)) •
      (Functor.LaxMonoidal.μ (moduleSheafification O)
        (ExteriorPower.presheaf O F n) (ExteriorPower.presheaf O F m) ≫
      (moduleSheafification O).map
        (PresheafOfModules.ExteriorPower.mulHom O.obj F.val n m))
  rw (config := { transparency := .all }) [← Functor.LaxBraided.braided_assoc,
    ← eqToHom_map (moduleSheafification O)
      (congrArg (ExteriorPower.presheaf O F) (Nat.add_comm m n)),
    ← Functor.map_comp_assoc, ← Functor.map_comp, Category.assoc, hp,
    Functor.map_zsmul, Preadditive.comp_zsmul]
  rw (config := { transparency := .all }) [Preadditive.comp_zsmul]
  rfl

/-- Exterior multiplication is commutative for the Koszul braiding on chain complexes. -/
theorem mulHom_comm {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    (β_ (complex O phi) (complex O phi)).hom ≫ mulHom O phi =
      mulHom O phi := by
  have hm (a b n : ℕ) (h : a + b = n) :
      HomologicalComplex.ιTensorObj (complex O phi) (complex O phi) a b n h ≫
        (mulHom O phi).f n = ExteriorPower.mul O F a b ≫
          eqToHom (congrArg (complex O phi).X h) := by
    exact HomologicalComplex.ι_mapBifunctorDesc
      (K₁ := complex O phi) (K₂ := complex O phi)
      (F := curriedTensor (ringedSiteModuleCategory J O)) (c := down ℕ)
      (fun p q h ↦ ExteriorPower.mul O F p q ≫
        eqToHom (congrArg (complex O phi).X h)) a b h
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n at h
  subst n
  change HomologicalComplex.ιTensorObj (complex O phi) (complex O phi)
      p q (p + q) rfl ≫
      (HomologicalComplex.Koszul.braiding (down ℕ) (complex O phi)
        (complex O phi)).hom.f (p + q) ≫
      (mulHom O phi).f (p + q) = _
  rw (config := { transparency := .all })
    [HomologicalComplex.Koszul.ι_braiding_hom_assoc,
      hm q p (p + q) (Nat.add_comm q p), hm p q (p + q) rfl]
  change (((-1 : ℤˣ) ^ (p * q)) •
      (β_ (ExteriorPower.sheaf O F p) (ExteriorPower.sheaf O F q)).hom) ≫
      ExteriorPower.mul O F q p ≫
      eqToHom (congrArg (ExteriorPower.sheaf O F) (Nat.add_comm q p)) =
    ExteriorPower.mul O F p q ≫ 𝟙 _
  rw [Linear.units_smul_comp, Category.comp_id]
  simp only [Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [exterior_mul_swap O p q, smul_smul, ← mul_pow]
  simp

/-- The canonical monoid-object structure on the Koszul chain complex. -/
@[stacks 062K "monoid-object structure on the Koszul complex", implicit_reducible]
noncomputable instance monObj {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) : MonObj (complex O phi) where
  one := oneHom O phi
  mul := mulHom O phi
  one_mul := oneHom_mulHom O phi
  mul_one := mulHom_oneHom O phi
  mul_assoc := mulHom_assoc O phi

/-- The Koszul chain complex is commutative for the Koszul braiding. -/
@[stacks 062K "commutativity of the Koszul complex"]
noncomputable instance isCommMonObj {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) : IsCommMonObj (complex O phi) where
  mul_comm := mulHom_comm O phi

/-- The Koszul complex bundled as a commutative monoid object in nonnegative chain complexes
with the Koszul symmetry. -/
@[stacks 062K "Koszul complex as a commutative differential graded algebra", implicit_reducible]
noncomputable def commMon {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    CommMon (ChainComplex (ringedSiteModuleCategory J O) ℕ) where
  X := complex O phi
  mon := monObj O phi
  comm := isCommMonObj O phi

/-- The underlying chain complex of the bundled Koszul algebra is the Koszul complex. -/
@[simp]
theorem commMon_X {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    (commMon O phi).X = complex O phi := by
  rfl

/-- The unit of the bundled Koszul algebra is the assembled exterior unit. -/
@[simp]
theorem commMon_one {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    η[(commMon O phi).X] = oneHom O phi := by
  rfl

/-- The multiplication of the bundled Koszul algebra is the assembled exterior product. -/
@[simp]
theorem commMon_mul {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    μ[(commMon O phi).X] = mulHom O phi := by
  rfl

/-- The degree-zero component of the bundled Koszul unit is the exterior unit. -/
@[simp, stacks 062K "degree-zero component of the bundled Koszul unit"]
theorem commMon_one_component {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    HomologicalComplex.Monoidal.unitHomComponent (commMon O phi).mon.one =
      ExteriorPower.gradedOne O F := by
  simp [HomologicalComplex.Monoidal.unitHomComponent, oneHom,
    HomologicalComplex.tensorUnitIso, ExteriorPower.oneHom,
    GradedObject.Monoidal.oneHom, HomologicalComplex.singleObjXIsoOfEq]

set_option maxHeartbeats 2000000 in
/-- The `(n,m)`-component of bundled Koszul multiplication is exterior multiplication. -/
@[simp, stacks 062K "components of bundled Koszul multiplication"]
theorem commMon_mul_component {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) (n m : ℕ) :
    HomologicalComplex.Monoidal.tensorHomComponent (commMon O phi).mon.mul n m =
      ExteriorPower.mul O F n m := by
  exact (HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := complex O phi) (K₂ := complex O phi)
    (F := curriedTensor (ringedSiteModuleCategory J O)) (c := down ℕ)
    (fun p q h ↦ ExteriorPower.mul O F p q ≫
      eqToHom (congrArg (complex O phi).X h)) n m rfl).trans (Category.comp_id _)

/-- The degree-zero component of the Koszul unit is the exterior unit. -/
@[simp]
theorem oneHom_component {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    HomologicalComplex.Monoidal.unitHomComponent (oneHom O phi) =
      ExteriorPower.gradedOne O F := by
  simp [HomologicalComplex.Monoidal.unitHomComponent, oneHom,
    HomologicalComplex.tensorUnitIso, ExteriorPower.oneHom,
    GradedObject.Monoidal.oneHom, HomologicalComplex.singleObjXIsoOfEq]

set_option maxHeartbeats 2000000 in
/-- The `(n,m)`-component of Koszul multiplication is exterior multiplication. -/
@[simp]
theorem mulHom_component {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) (n m : ℕ) :
    HomologicalComplex.Monoidal.tensorHomComponent (mulHom O phi) n m =
      ExteriorPower.mul O F n m := by
  exact (HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := complex O phi) (K₂ := complex O phi)
    (F := curriedTensor (ringedSiteModuleCategory J O)) (c := down ℕ)
    (fun p q h ↦ ExteriorPower.mul O F p q ≫
      eqToHom (congrArg (complex O phi).X h)) n m rfl).trans (Category.comp_id _)

/-- On degree one, the Koszul differential is the original map to the structure module. -/
@[stacks 062K "degree-one Koszul differential"]
theorem differential_degreeOne {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    ExteriorPower.degreeOne O F ≫ differential O phi 0 ≫
      ExteriorPower.degreeZero O F = phi := by
  have hp : PresheafOfModules.ExteriorPower.degreeOne O.obj F.val ≫
      presheafDifferential O phi 0 ≫
        (PresheafOfModules.ExteriorPower.degreeZeroIso O.obj F.val).hom = phi.val := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact KoszulDifferential.zero_oneEquiv
      (R := O.obj.obj U) (E := PresheafOfModules.ExteriorPower.sectionObj O.obj F.val U)
      (phi.val.app U).hom x
  have hn : (moduleSheafification O).map phi.val ≫
        (moduleSheafificationValIso O (unitModule J O)).hom =
      (moduleSheafificationValIso O F).hom ≫ phi := by
    have h := ((Functor.isoWhiskerRight (ValRestriction.natIso O)
      (moduleSheafification O) ≪≫ moduleSheafificationCounitIso O).hom.naturality phi)
    change (moduleSheafification O).map phi.val ≫
        ((moduleSheafification O).map ((ValRestriction.natIso O).app (unitModule J O)).hom ≫
          (moduleSheafificationCounit O).app (unitModule J O)) =
      ((moduleSheafification O).map ((ValRestriction.natIso O).app F).hom ≫
        (moduleSheafificationCounit O).app F) ≫ phi at h
    change (moduleSheafification O).map phi.val ≫
        ((moduleSheafification O).map (valRestrictionIso O (unitModule J O)).hom ≫
          (moduleSheafificationCounit O).app (unitModule J O)) =
      ((moduleSheafification O).map (valRestrictionIso O F).hom ≫
        (moduleSheafificationCounit O).app F) ≫ phi
    simpa only [ValRestriction.natIso_app] using h
  change ((moduleSheafificationValIso O F).inv ≫
      (moduleSheafification O).map
        (PresheafOfModules.ExteriorPower.degreeOne O.obj F.val)) ≫
      (moduleSheafification O).map (presheafDifferential O phi 0) ≫
      (moduleSheafification O).map
        (PresheafOfModules.ExteriorPower.degreeZeroIso O.obj F.val).hom ≫
      (moduleSheafificationValIso O (unitModule J O)).hom = phi
  calc
    _ = (moduleSheafificationValIso O F).inv ≫
        (moduleSheafification O).map
          (PresheafOfModules.ExteriorPower.degreeOne O.obj F.val ≫
            presheafDifferential O phi 0 ≫
              (PresheafOfModules.ExteriorPower.degreeZeroIso O.obj F.val).hom) ≫
        (moduleSheafificationValIso O (unitModule J O)).hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = phi := by rw [hp, hn, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 2000000 in
/-- The Koszul predifferential is a categorical graded derivation of the exterior algebra. -/
@[stacks 062K "Koszul differential is a graded derivation"]
theorem differential_isDerivation {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O) :
    GradedObject.Monoidal.IsDerivation (ExteriorPower.sheaf O F)
      (ExteriorPower.mul O F) (differential O phi) := by
  have ht {a b : ℕ} (h : a = b) :
      differential O phi a ≫ eqToHom (congrArg (ExteriorPower.sheaf O F) h) =
        eqToHom (congrArg (ExteriorPower.sheaf O F) (congrArg (fun t => t + 1) h)) ≫
          differential O phi b := by
    cases h
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine ⟨?_, differential_mul_zero_right O phi,
    differential_zero_mul O phi⟩
  intro n m
  have hnm : n + (m + 1) = n + m + 1 := Nat.add_succ n m
  have h := congrArg
    (fun f => f ≫ eqToHom (congrArg (ExteriorPower.sheaf O F) hnm))
    (differential_mul O phi n m)
  simpa only [Category.assoc, Preadditive.add_comp, Preadditive.zsmul_comp,
    ht hnm, eqToHom_trans, eqToHom_trans_assoc, GradedObject.reindex] using h

/-- The Koszul differential is the unique exterior derivation with degree-one restriction `phi`. -/
@[stacks 062K "characterization of the Koszul differential"]
theorem differential_unique {F : ringedSiteModuleCategory J O}
    (phi : F ⟶ unitModule J O)
    {d : GradedObject.Predifferential (ExteriorPower.sheaf O F)}
    (hd : GradedObject.Monoidal.IsDerivation (ExteriorPower.sheaf O F)
      (ExteriorPower.mul O F) d)
    (h₁ : ExteriorPower.degreeOne O F ≫ d 0 ≫ ExteriorPower.degreeZero O F = phi) :
    d = differential O phi := by
  exact ExteriorPower.derivation_ext_unit O F hd (differential_isDerivation O phi)
    (h₁.trans (differential_degreeOne O phi).symm)

end SheafOfModules.RingedSite.Koszul
