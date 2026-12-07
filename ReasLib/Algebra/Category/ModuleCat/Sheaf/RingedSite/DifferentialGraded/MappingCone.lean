module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact

/-!
# Mapping cones of differential graded module sheaves

This leaf owns the source-faithful mapping cone of a morphism of right differential graded module
sheaves on an arbitrary ringed site.  Its underlying cochain complex is compared explicitly with
Mathlib's canonical cochain-complex mapping cone.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable [HasBinaryBiproducts (ringedSiteModuleCategory J 𝒪)]

namespace DifferentialGradedModule

/-- The degree-`n` term in the textbook ordering for a mapping cone. -/
def mappingConeTerm
    {𝒜 : DGA(𝒪)} {K L : Mod(𝒜, d)}
    (n : ℤ) : ringedSiteModuleCategory J 𝒪 :=
  L.toComplex.X n ⊞ K.toComplex.X (n + 1)

section

variable {𝒜 : DGA(𝒪)} {K L : Mod(𝒜, d)}

set_option backward.isDefEq.respectTransparency false

/-- The canonical mapping-cone degree identifies with the textbook order
`L^n ⊞ K^(n + 1)` after swapping the canonical biproduct factors. -/
noncomputable def cochainMappingConeXIso
    (f : K ⟶ L) (n : ℤ) :
    (CochainComplex.mappingCone f.toCochainMap).X n ≅
      mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n :=
  homotopyCofiber.XIsoBiprod f.toCochainMap n (n + 1) rfl ≪≫
    biprod.braiding (K.toComplex.X (n + 1)) (L.toComplex.X n)

/-- The textbook-ordered differential on a mapping cone. -/
noncomputable def mappingConeDiff
    (f : K ⟶ L) (n : ℤ) :
    mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n ⟶
      mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) (n + 1) :=
  (cochainMappingConeXIso f n).inv ≫
    (CochainComplex.mappingCone f.toCochainMap).d n (n + 1) ≫
    (cochainMappingConeXIso f (n + 1)).hom

/-- The textbook-ordered mapping-cone differential squares to zero. -/
theorem mappingConeDiff_sq
    (f : K ⟶ L) :
    ∀ n : ℤ,
      mappingConeDiff (𝒜 := 𝒜) (K := K) (L := L) f n ≫
        mappingConeDiff (𝒜 := 𝒜) (K := K) (L := L) f (n + 1) = 0 := by
  intro n
  simp [mappingConeDiff, Category.assoc]

/-- The underlying cochain complex of a textbook-ordered mapping cone. -/
noncomputable def mappingConeComplex
    (f : K ⟶ L) : CochainComplex (ringedSiteModuleCategory J 𝒪) ℤ :=
  CochainComplex.of
    (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
    (mappingConeDiff (𝒜 := 𝒜) (K := K) (L := L) f)
    (mappingConeDiff_sq (𝒜 := 𝒜) (K := K) (L := L) f)

/-- The matrix of the transported differential, before bundling the DG-module laws. -/
private theorem mappingConeDiff_desc_lift
    (f : K ⟶ L) (n : ℤ) :
    mappingConeDiff f n =
      biprod.desc
        (L.toComplex.d n (n + 1) ≫ biprod.inl)
        (biprod.lift
          (f.toCochainMap.f (n + 1))
          (-K.toComplex.d (n + 1) ((n + 1) + 1))) := by
  dsimp only [mappingConeDiff, cochainMappingConeXIso, CochainComplex.mappingCone,
    homotopyCofiber]
  apply biprod.hom_ext'
  · simp only [Iso.trans_inv, Iso.trans_hom, ← biprod.braiding'_eq_braiding,
      biprod.braiding'_hom, biprod.braiding'_inv, Category.assoc,
      biprod.inl_desc_assoc, biprod.inl_desc, biprod.inr_desc,
      homotopyCofiber.inr_XIsoBiprod_inv_assoc,
      homotopyCofiber.inrX_d_assoc, homotopyCofiber.inrX_XIsoBiprod_hom_assoc]
  · simp only [Iso.trans_inv, Iso.trans_hom, ← biprod.braiding'_eq_braiding,
      biprod.braiding'_hom, biprod.braiding'_inv, Category.assoc,
      biprod.inr_desc_assoc, biprod.inl_desc, biprod.inr_desc,
      homotopyCofiber.inl_XIsoBiprod_inv_assoc,
      homotopyCofiber.inlX_d_assoc f.toCochainMap n (n + 1) ((n + 1) + 1) rfl rfl,
      Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
      homotopyCofiber.inlX_XIsoBiprod_hom_assoc,
      homotopyCofiber.inrX_XIsoBiprod_hom_assoc]
    simp only [biprod.lift_eq, Preadditive.neg_comp]
    exact add_comm _ _


@[reassoc] private theorem mappingConeDiff_fst (f : K ⟶ L) (n : ℤ) :
    mappingConeDiff f n ≫ biprod.fst =
      biprod.fst ≫ L.toComplex.d n (n + 1) + biprod.snd ≫ f.toCochainMap.f (n + 1) := by
  rw [mappingConeDiff_desc_lift]
  apply biprod.hom_ext' <;>
    simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      Preadditive.comp_add, biprod.inl_fst_assoc, biprod.inr_fst_assoc,
      biprod.inl_snd_assoc, biprod.inr_snd_assoc, biprod.lift_fst,
      Category.id_comp, Category.comp_id, zero_comp, add_zero, zero_add, biprod.inl_fst]
@[reassoc] private theorem mappingConeDiff_snd (f : K ⟶ L) (n : ℤ) :
    mappingConeDiff f n ≫ biprod.snd =
      -(biprod.snd ≫ K.toComplex.d (n + 1) ((n + 1) + 1)) := by
  rw [mappingConeDiff_desc_lift]
  apply biprod.hom_ext' <;>
    simp only [Category.assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      Preadditive.comp_neg, biprod.inl_snd_assoc, biprod.inr_snd_assoc,
      biprod.lift_snd, biprod.inl_snd, Category.id_comp, comp_zero, zero_comp, neg_zero]

/-- The direct-sum `𝒜`-action on a textbook-ordered mapping-cone term. -/
noncomputable def mappingConeSmul
    (n m : ℤ) :
    tensorObj (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n) (𝒜.toComplex.X m) ⟶
      mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) (n + m) :=
  ((tensorRight (𝒜.toComplex.X m)).mapBiprod (L.toComplex.X n) (K.toComplex.X (n + 1))).hom ≫
    biprod.map
      (L.smul n m)
      (K.smul (n + 1) m ≫
        eqToHom
          (congrArg (fun t : ℤ ↦ K.toComplex.X t)
            (differentialGradedAlgebra_leftLeibniz_index n m)))

/-- The target coordinate of the direct-sum action. -/
@[reassoc] private theorem mappingConeSmul_fst (n m : ℤ) :
    mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n m ≫ biprod.fst =
      (biprod.fst ▷ 𝒜.toComplex.X m) ≫ L.smul n m := by
  simp only [mappingConeSmul, Category.assoc, biprod.map_fst,
    Functor.mapBiprod_hom, biprod.lift_fst_assoc]
  rfl

/-- The source coordinate of the direct-sum action. -/
@[reassoc] private theorem mappingConeSmul_snd (n m : ℤ) :
    mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n m ≫ biprod.snd =
      (biprod.snd ▷ 𝒜.toComplex.X m) ≫ K.smul (n + 1) m ≫
        eqToHom (congrArg K.toComplex.X
          (differentialGradedAlgebra_leftLeibniz_index n m)) := by
  simp only [mappingConeSmul, Category.assoc, biprod.map_snd,
    Functor.mapBiprod_hom, biprod.lift_snd_assoc]
  rfl

/-- The direct-sum action on a summand inclusion. -/
@[reassoc] private theorem mappingConeSmul_inl (n m : ℤ) :
    ((biprod.inl : _ ⟶ mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n) ▷
        𝒜.toComplex.X m) ≫ mappingConeSmul n m =
      L.smul n m ≫ biprod.inl := by
  apply biprod.hom_ext <;>
    simp only [Category.assoc, mappingConeSmul_fst, mappingConeSmul_fst_assoc,
      mappingConeSmul_snd, mappingConeSmul_snd_assoc, ← comp_whiskerRight_assoc,
      biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd,
      biprod.inl_fst_assoc, biprod.inr_fst_assoc, biprod.inl_snd_assoc,
      biprod.inr_snd_assoc, id_whiskerRight, MonoidalPreadditive.zero_whiskerRight,
      Category.comp_id, Category.id_comp, comp_zero, zero_comp]

/-- The direct-sum action on a summand inclusion. -/
@[reassoc] private theorem mappingConeSmul_inr (n m : ℤ) :
    ((biprod.inr : _ ⟶ mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n) ▷
        𝒜.toComplex.X m) ≫ mappingConeSmul n m =
      K.smul (n + 1) m ≫
        eqToHom (congrArg K.toComplex.X
          (differentialGradedAlgebra_leftLeibniz_index n m)) ≫ biprod.inr := by
  apply biprod.hom_ext <;>
    simp only [Category.assoc, mappingConeSmul_fst, mappingConeSmul_fst_assoc,
      mappingConeSmul_snd, mappingConeSmul_snd_assoc, ← comp_whiskerRight_assoc,
      biprod.inl_fst, biprod.inr_fst, biprod.inl_snd, biprod.inr_snd,
      biprod.inl_fst_assoc, biprod.inr_fst_assoc, biprod.inl_snd_assoc,
      biprod.inr_snd_assoc, id_whiskerRight, MonoidalPreadditive.zero_whiskerRight,
      Category.comp_id, Category.id_comp, comp_zero, zero_comp]

/-- The direct-sum mapping-cone action is associative. -/
theorem mappingCone_smul_assoc
    (n m k : ℤ) :
    (α_ (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n)
        (𝒜.toComplex.X m) (𝒜.toComplex.X k)).hom ≫
        (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n ◁ 𝒜.mul m k) ≫
        mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n (m + k) =
      (mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n m ▷ 𝒜.toComplex.X k) ≫
        mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) (n + m) k ≫
        eqToHom
          (congrArg (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
            (Int.add_assoc n m k)) := by
  apply biprod.hom_ext
  · simp only [Category.assoc]
    rw [← eqToHom_naturality
      (fun t ↦ (biprod.fst : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
        L.toComplex.X t)) (Int.add_assoc n m k)]
    simp only [Category.assoc, mappingConeSmul_fst, mappingConeSmul_fst_assoc]
    rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, L.smul_assoc]
    simp only [← comp_whiskerRight_assoc, mappingConeSmul_fst]
  · simp only [Category.assoc]
    rw [← eqToHom_naturality
      (fun t ↦ (biprod.snd : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
        K.toComplex.X (t + 1))) (Int.add_assoc n m k)]
    simp only [Category.assoc, mappingConeSmul_snd, mappingConeSmul_snd_assoc]
    rw [whisker_exchange_assoc, ← associator_naturality_left_assoc]
    have h := congrArg
      (fun g ↦ g ≫ eqToHom (congrArg K.toComplex.X
        (differentialGradedAlgebra_leftLeibniz_index n (m + k))))
      (K.smul_assoc (n + 1) m k)
    simp only [Category.assoc] at h
    rw [h]
    simp only [Category.assoc, eqToHom_trans, ← comp_whiskerRight_assoc, mappingConeSmul_snd]
    simp only [comp_whiskerRight, eqToHom_whiskerRight, Category.assoc]
    rw [← eqToHom_naturality_assoc (fun p ↦ K.smul p k)
      (differentialGradedAlgebra_leftLeibniz_index n m)]
    simp only [Category.assoc, eqToHom_trans]

/-- The unit section of `𝒜^0` acts as the identity on each mapping-cone degree. -/
theorem mappingCone_one_smul
    (n : ℤ) :
    (ρ_ (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n)).hom =
      (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n ◁ 𝒜.one) ≫
        mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n 0 ≫
        eqToHom
          (congrArg (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
            (add_zero n)) := by
  apply biprod.hom_ext
  · simp only [Category.assoc]
    rw [← eqToHom_naturality
      (fun t ↦ (biprod.fst : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
        L.toComplex.X t)) (add_zero n)]
    simp only [Category.assoc, mappingConeSmul_fst, mappingConeSmul_fst_assoc]
    rw [whisker_exchange_assoc, ← L.one_smul, rightUnitor_naturality]
  · simp only [Category.assoc]
    rw [← eqToHom_naturality
      (fun t ↦ (biprod.snd : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
        K.toComplex.X (t + 1))) (add_zero n)]
    simp only [Category.assoc, mappingConeSmul_snd_assoc, eqToHom_trans]
    rw [whisker_exchange_assoc, ← K.one_smul, rightUnitor_naturality]

/-- The mapping-cone differential satisfies the Leibniz rule for the direct-sum action. -/
theorem mappingCone_d_smul
    (f : K ⟶ L) (n m : ℤ) :
    mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n m ≫
        mappingConeDiff (𝒜 := 𝒜) (K := K) (L := L) f (n + m) =
      (mappingConeDiff (𝒜 := 𝒜) (K := K) (L := L) f n ▷ 𝒜.toComplex.X m) ≫
        mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) (n + 1) m ≫
        eqToHom
          (congrArg (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
            (differentialGradedAlgebra_leftLeibniz_index n m)) +
      n.negOnePow •
        ((mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n ◁
            𝒜.toComplex.d m (m + 1)) ≫
          mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n (m + 1) ≫
          eqToHom
            (congrArg (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
              (differentialGradedAlgebra_rightLeibniz_index n m))) := by
  have hneg : ∀ {X Y : ringedSiteModuleCategory J 𝒪} (g : X ⟶ Y),
      (-g) ▷ 𝒜.toComplex.X m = -(g ▷ 𝒜.toComplex.X m) :=
    fun _ ↦ (tensorRight (𝒜.toComplex.X m)).map_neg
  apply biprod.hom_ext
  · simp only [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp,
      Category.assoc]
    rw [← eqToHom_naturality
      (fun t ↦ (biprod.fst : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
        L.toComplex.X t)) (differentialGradedAlgebra_leftLeibniz_index n m),
      ← eqToHom_naturality
      (fun t ↦ (biprod.fst : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
        L.toComplex.X t)) (differentialGradedAlgebra_rightLeibniz_index n m)]
    simp only [Category.assoc, mappingConeDiff_fst, Preadditive.comp_add,
      mappingConeSmul_fst_assoc, mappingConeSmul_snd_assoc]
    simp only [← comp_whiskerRight_assoc, mappingConeDiff_fst, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Category.assoc]
    rw [← eqToHom_naturality (fun t ↦ f.toCochainMap.f t)
      (differentialGradedAlgebra_leftLeibniz_index n m)]
    rw [L.d_smul n m]
    rw [← Category.assoc (K.smul (n + 1) m), f.comm]
    rw [whisker_exchange_assoc]
    simp only [Units.smul_def, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Preadditive.comp_neg, Preadditive.neg_comp,
      comp_whiskerRight, Category.assoc]
    abel
  · simp only [Preadditive.add_comp, Units.smul_def, Preadditive.zsmul_comp,
      Category.assoc]
    rw [← eqToHom_naturality
      (fun t ↦ (biprod.snd : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
        K.toComplex.X (t + 1))) (differentialGradedAlgebra_leftLeibniz_index n m),
      ← eqToHom_naturality
      (fun t ↦ (biprod.snd : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
        K.toComplex.X (t + 1))) (differentialGradedAlgebra_rightLeibniz_index n m)]
    simp only [Category.assoc, mappingConeDiff_snd, Preadditive.comp_neg,
      mappingConeSmul_snd_assoc]
    simp only [← comp_whiskerRight_assoc, mappingConeDiff_snd,
      Category.assoc]
    rw [← eqToHom_naturality (fun t ↦ K.toComplex.d t (t + 1))
      (differentialGradedAlgebra_leftLeibniz_index n m)]
    rw [← Category.assoc (K.smul (n + 1) m), K.d_smul]
    rw [whisker_exchange_assoc]
    simp only [Units.smul_def, Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, Preadditive.comp_neg, Preadditive.neg_comp,
      comp_whiskerRight, Category.assoc, eqToHom_trans, Int.negOnePow_add,
      Units.val_mul, Int.negOnePow_one, Units.val_neg, Units.val_one,
      mul_neg, mul_one, neg_smul, hneg,
      Preadditive.neg_comp]
    abel


/-- The mapping-cone Leibniz law in the exact form required by the bundled module structure. -/
theorem mappingCone_d_smul_struct
    (f : K ⟶ L) (n m : ℤ) :
    mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n m ≫
        (mappingConeComplex (𝒜 := 𝒜) (K := K) (L := L) f).d (n + m) (n + m + 1) =
      ((mappingConeComplex (𝒜 := 𝒜) (K := K) (L := L) f).d n (n + 1) ▷
          𝒜.toComplex.X m) ≫
        mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) (n + 1) m ≫
        eqToHom
          (congrArg (mappingConeComplex (𝒜 := 𝒜) (K := K) (L := L) f).X
            (differentialGradedAlgebra_leftLeibniz_index n m)) +
      n.negOnePow •
        (((mappingConeComplex (𝒜 := 𝒜) (K := K) (L := L) f).X n ◁
            𝒜.toComplex.d m (m + 1)) ≫
          mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) n (m + 1) ≫
          eqToHom
            (congrArg (mappingConeComplex (𝒜 := 𝒜) (K := K) (L := L) f).X
              (differentialGradedAlgebra_rightLeibniz_index n m))) := by
  dsimp only [mappingConeComplex]
  simp only [CochainComplex.of_d]
  convert mappingCone_d_smul f n m using 1 <;> congr 2

/-- Definition 24.22.2: the mapping cone of a differential graded `𝒜`-module morphism, with
degree-`n` term `L^n ⊞ K^(n + 1)` and the direct-sum `𝒜`-action. -/
@[stacks 0FS5]
noncomputable def mappingCone
    (f : K ⟶ L) : Mod(𝒜, d) where
  toComplex := mappingConeComplex (𝒜 := 𝒜) (K := K) (L := L) f
  smul := mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L)
  smul_assoc := mappingCone_smul_assoc (𝒜 := 𝒜) (K := K) (L := L)
  one_smul := mappingCone_one_smul (𝒜 := 𝒜) (K := K) (L := L)
  d_smul := mappingCone_d_smul_struct (𝒜 := 𝒜) (K := K) (L := L) f

/-- The degree-`n` term of `mappingCone f` is `L^n ⊞ K^(n + 1)`. -/
@[simp]
theorem mappingCone_X (f : K ⟶ L) (n : ℤ) :
    (mappingCone f).toComplex.X n = (L.toComplex.X n ⊞ K.toComplex.X (n + 1)) := by
  rfl

/-- The degree-`n` evaluation of `mappingCone f`. -/
@[simp]
theorem mappingCone_apply (f : K ⟶ L) (n : ℤ) :
    mappingCone f n = (L n ⊞ K (n + 1)) := by
  rfl

/-- The mapping-cone differential in the textbook biproduct ordering. -/
theorem mappingCone_d_desc_lift
    (f : K ⟶ L) (n : ℤ) :
    (mappingCone f).toComplex.d n (n + 1) =
      biprod.desc
        (L.toComplex.d n (n + 1) ≫ biprod.inl)
        (biprod.lift
          (f.toCochainMap.f (n + 1))
          (-K.toComplex.d (n + 1) ((n + 1) + 1))) := by
  change CochainComplex.of.d _ _ n (n + 1) = _
  rw [CochainComplex.of_d]
  dsimp only [mappingConeDiff, cochainMappingConeXIso, CochainComplex.mappingCone,
    homotopyCofiber]
  apply biprod.hom_ext'
  · simp only [Iso.trans_inv, Iso.trans_hom, ← biprod.braiding'_eq_braiding,
      biprod.braiding'_hom, biprod.braiding'_inv, Category.assoc,
      biprod.inl_desc_assoc, biprod.inl_desc, biprod.inr_desc,
      homotopyCofiber.inr_XIsoBiprod_inv_assoc,
      homotopyCofiber.inrX_d_assoc, homotopyCofiber.inrX_XIsoBiprod_hom_assoc]
  · simp only [Iso.trans_inv, Iso.trans_hom, ← biprod.braiding'_eq_braiding,
      biprod.braiding'_hom, biprod.braiding'_inv, Category.assoc,
      biprod.inr_desc_assoc, biprod.inl_desc, biprod.inr_desc,
      homotopyCofiber.inl_XIsoBiprod_inv_assoc,
      homotopyCofiber.inlX_d_assoc f.toCochainMap n (n + 1) ((n + 1) + 1) rfl rfl,
      Preadditive.add_comp, Preadditive.neg_comp, Category.assoc,
      homotopyCofiber.inlX_XIsoBiprod_hom_assoc,
      homotopyCofiber.inrX_XIsoBiprod_hom_assoc]
    simp only [biprod.lift_eq, Preadditive.neg_comp]
    exact add_comm _ _

/-- The differential on `mappingCone f` is the textbook matrix in the ordered biproduct
`L^n ⊞ K^(n + 1)`. -/
theorem mappingCone_d
    (f : K ⟶ L) (n : ℤ) :
    (mappingCone f).toComplex.d n (n + 1) =
      Biprod.ofComponents
        (L.toComplex.d n (n + 1))
        0
        (f.toCochainMap.f (n + 1))
        (-K.toComplex.d (n + 1) ((n + 1) + 1)) := by
  rw [mappingCone_d_desc_lift]
  apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
    simp only [Biprod.ofComponents, Category.assoc, biprod.inl_desc,
      biprod.inr_desc, biprod.lift_fst, biprod.lift_snd, biprod.inl_fst,
      biprod.inl_snd, Category.comp_id, comp_zero,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
      biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
      biprod.inr_snd_assoc, biprod.inr_snd, biprod.inr_fst, zero_add, add_zero, zero_comp, neg_zero]

/-- The degree-`n` term of a differential graded mapping cone is canonically isomorphic to the
corresponding term of `CochainComplex.mappingCone`. -/
noncomputable def mappingConeXIsoCochainMappingCone
    (f : K ⟶ L) (n : ℤ) :
    (mappingCone f).toComplex.X n ≅ (CochainComplex.mappingCone f.toCochainMap).X n :=
  (cochainMappingConeXIso (𝒜 := 𝒜) (K := K) (L := L) f n).symm

/-- The degreewise comparison from `mappingCone f` to `CochainComplex.mappingCone` commutes with
differentials. -/
theorem mappingConeXIsoCochainMappingCone_comm
    (f : K ⟶ L) (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    (mappingConeXIsoCochainMappingCone f i).hom ≫
        (CochainComplex.mappingCone f.toCochainMap).d i j =
      (mappingCone f).toComplex.d i j ≫
        (mappingConeXIsoCochainMappingCone f j).hom := by
  have hj : i + 1 = j := hij
  subst j
  simp [mappingConeXIsoCochainMappingCone, mappingCone, mappingConeComplex,
    mappingConeDiff, Category.assoc]

/-- The underlying complex of a differential graded mapping cone is canonically isomorphic to
`CochainComplex.mappingCone` of the underlying cochain map. -/
noncomputable def mappingConeToCochainMappingCone
    (f : K ⟶ L) :
    (mappingCone f).toComplex ≅ CochainComplex.mappingCone f.toCochainMap :=
  HomologicalComplex.Hom.isoOfComponents
    (mappingConeXIsoCochainMappingCone f)
    (mappingConeXIsoCochainMappingCone_comm f)

namespace MappingCone

/-- The source summand inclusion as a homogeneous map of degree `-1`.

Because `mappingCone f` is ordered as `L^n ⊞ K^(n + 1)`, this is the second
biproduct inclusion in every degree. -/
noncomputable def inl (f : K ⟶ L) :
    GradedHom 𝒜 K (mappingCone f) (-1) where
  hom := fun n ↦
    eqToHom
        (congrArg K.toComplex.X
          (neg_add_cancel_right n 1).symm) ≫
      (biprod.inr : K.toComplex.X ((n + (-1)) + 1) ⟶
        mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) (n + (-1)))
  comm := by
    intro n m
    change K.smul n m ≫
        eqToHom (congrArg K.toComplex.X (neg_add_cancel_right (n + m) 1).symm) ≫
          (biprod.inr : _ ⟶ mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) ((n + m) + (-1))) =
      ((eqToHom (congrArg K.toComplex.X (neg_add_cancel_right n 1).symm) ≫
        (biprod.inr : _ ⟶ mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) (n + (-1)))) ▷
          𝒜.toComplex.X m) ≫ mappingConeSmul (n + (-1)) m ≫
        eqToHom (congrArg (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
          (gradedHom_action_index n m (-1)))
    rw [comp_whiskerRight, eqToHom_whiskerRight]
    simp only [Category.assoc, mappingConeSmul_inr_assoc]
    rw [← eqToHom_naturality_assoc (fun t ↦ K.smul t m)
      (neg_add_cancel_right n 1).symm]
    rw [eqToHom_naturality
      (fun t ↦ (biprod.inr : K.toComplex.X (t + 1) ⟶
        mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t))
      (gradedHom_action_index n m (-1))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The target summand inclusion as a homogeneous map of degree `0`.

The name distinguishes this homogeneous coordinate from the closed ordinary morphism
`MappingCone.inr` owned by the triangle layer. -/
noncomputable def inrGraded (f : K ⟶ L) :
    GradedHom 𝒜 L (mappingCone f) 0 where
  hom := fun n ↦
    (biprod.inl : L.toComplex.X n ⟶
      mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n) ≫
      eqToHom
        (congrArg (mappingCone f).toComplex.X (add_zero n).symm)
  comm := by
    intro n m
    change L.smul n m ≫
        (biprod.inl : _ ⟶ mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) (n + m)) ≫
          eqToHom (congrArg (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
            (add_zero (n + m)).symm) =
      (((biprod.inl : _ ⟶ mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n) ≫
        eqToHom (congrArg (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
          (add_zero n).symm)) ▷ 𝒜.toComplex.X m) ≫ mappingConeSmul (n + 0) m ≫
        eqToHom (congrArg (mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L))
          (gradedHom_action_index n m 0))
    rw [comp_whiskerRight, eqToHom_whiskerRight]
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc
      (fun t ↦ mappingConeSmul (𝒜 := 𝒜) (K := K) (L := L) t m) (add_zero n).symm]
    simp only [Category.assoc, eqToHom_trans]
    exact (mappingConeSmul_inl_assoc n m _).symm

/-- The source-summand projection as a homogeneous map of degree `1`.

For the ordering `L^n ⊞ K^(n + 1)`, this is the second biproduct projection. -/
noncomputable def fst (f : K ⟶ L) :
    GradedHom 𝒜 (mappingCone f) K 1 where
  hom := fun _ ↦ biprod.snd
  comm := by
    intro n m
    exact mappingConeSmul_snd n m

/-- The target-summand projection as a homogeneous map of degree `0`.

For the ordering `L^n ⊞ K^(n + 1)`, this is the first biproduct projection. -/
noncomputable def snd (f : K ⟶ L) :
    GradedHom 𝒜 (mappingCone f) L 0 where
  hom := fun n ↦
    biprod.fst ≫
      eqToHom (congrArg L.toComplex.X (add_zero n).symm)
  comm := by
    intro n m
    rw [comp_whiskerRight, eqToHom_whiskerRight]
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc (fun p ↦ L.smul p m) (add_zero n).symm]
    simp only [Category.assoc, eqToHom_trans]
    exact mappingConeSmul_fst_assoc n m _

/-- The degreewise component of the degree-`-1` source inclusion. -/
@[simp]
theorem inl_hom (f : K ⟶ L) (n : ℤ) :
    (inl f).hom n =
      eqToHom
          (congrArg K.toComplex.X
            (neg_add_cancel_right n 1).symm) ≫
        (biprod.inr : K.toComplex.X ((n + (-1)) + 1) ⟶
          mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) (n + (-1))) := by
  rfl

/-- The degreewise component of the degree-zero target inclusion. -/
@[simp]
theorem inrGraded_hom (f : K ⟶ L) (n : ℤ) :
    (inrGraded f).hom n =
      (biprod.inl : L.toComplex.X n ⟶
        mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n) ≫
        eqToHom
          (congrArg (mappingCone f).toComplex.X (add_zero n).symm) := by
  rfl

/-- The degreewise component of the degree-one source projection. -/
@[simp]
theorem fst_hom (f : K ⟶ L) (n : ℤ) :
    (fst f).hom n =
      (biprod.snd :
        mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n ⟶
          K.toComplex.X (n + 1)) := by
  rfl

/-- The degreewise component of the degree-zero target projection. -/
@[simp]
theorem snd_hom (f : K ⟶ L) (n : ℤ) :
    (snd f).hom n =
      (biprod.fst :
        mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) n ⟶
          L.toComplex.X n) ≫
        eqToHom (congrArg L.toComplex.X (add_zero n).symm) := by
  rfl

/-- The Hom differential of the degree-`-1` source inclusion is the original map followed
by the degree-zero target inclusion. -/
@[simp]
theorem d_inl (f : K ⟶ L) :
    gradedHomDifferential (-1) (inl f) =
      gradedHomComp (inrGraded f) (homToCompHom f).val := by
  apply GradedHom.ext
  funext n
  dsimp only [gradedHomDifferential, gradedHomComp, homToCompHom, inl, inrGraded]
  rw [mappingCone_d_desc_lift]
  simp only [Category.assoc, biprod.inr_desc_assoc, Int.negOnePow_neg,
    Int.negOnePow_one, neg_one_smul, sub_neg_eq_add]
  rw [← eqToHom_naturality_assoc
    (fun t ↦ biprod.lift (f.toCochainMap.f t)
      (-K.toComplex.d t (t + 1))) (neg_add_cancel_right n 1).symm]
  rw [← eqToHom_naturality_assoc
    (fun t ↦ (biprod.inr : K.toComplex.X (t + 1) ⟶
      mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t))
    (add_neg_cancel_right n 1).symm]
  rw [← eqToHom_naturality_assoc
    (fun t ↦ (biprod.inl : L.toComplex.X t ⟶
      mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t)) (add_zero n).symm]
  simp only [Category.assoc, eqToHom_trans, biprod.lift_eq,
    Preadditive.add_comp, Preadditive.neg_comp]
  simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul,
    Preadditive.neg_comp, neg_neg]
  abel

/-- The degree-zero target inclusion is closed for the Hom differential. -/
@[simp]
theorem d_inrGraded (f : K ⟶ L) :
    gradedHomDifferential 0 (inrGraded f) = 0 := by
  apply GradedHom.ext
  funext n
  dsimp only [gradedHomDifferential, inrGraded]
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc
    (fun p ↦ (mappingCone f).toComplex.d p (p + 1)) (add_zero n).symm]
  simp only [Category.assoc, eqToHom_trans]
  rw [mappingCone_d_desc_lift]
  simp only [biprod.inl_desc_assoc, Int.negOnePow_zero, Units.smul_def, Units.val_one,
    _root_.one_smul, Category.assoc, sub_self, gradedHom_zero_apply]

/-- The degree-one source projection is closed for the Hom differential. -/
@[simp]
theorem d_fst (f : K ⟶ L) :
    gradedHomDifferential 1 (fst f) = 0 := by
  apply GradedHom.ext
  funext n
  dsimp only [gradedHomDifferential, fst]
  rw [mappingCone_d_desc_lift]
  apply biprod.hom_ext' <;>
    simp only [Category.assoc, Int.negOnePow_one, neg_one_smul, sub_neg_eq_add,
      Preadditive.comp_add, Preadditive.comp_neg, biprod.inl_snd_assoc,
      zero_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.lift_snd_assoc, Preadditive.neg_comp, neg_add_cancel,
      Preadditive.comp_sub, Units.smul_def, Units.val_neg, Units.val_one,
      Preadditive.comp_zsmul, neg_one_smul, gradedHom_zero_apply, comp_zero, add_zero,
      sub_zero, sub_self, biprod.inr_snd_assoc, Category.id_comp,
      add_neg_cancel]

/-- The Hom differential of the degree-zero target projection is minus the source
projection followed by the original map. -/
@[simp]
theorem d_snd (f : K ⟶ L) :
    gradedHomDifferential 0 (snd f) =
      -gradedHomComp (homToCompHom f).val (fst f) := by
  apply GradedHom.ext
  funext n
  change (gradedHomDifferential 0 (snd f)).hom n =
    -((gradedHomComp (homToCompHom f).val (fst f)).hom n)
  dsimp only [gradedHomDifferential, gradedHomComp, homToCompHom, snd, fst]
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc
    (fun p ↦ L.toComplex.d p (p + 1)) (add_zero n).symm]
  simp only [Category.assoc, eqToHom_trans]
  rw [mappingCone_d_desc_lift]
  apply biprod.hom_ext' <;>
    simp only [Category.assoc, Int.negOnePow_zero, _root_.one_smul,
      Preadditive.comp_sub, Preadditive.comp_neg, Preadditive.neg_comp, biprod.inl_fst_assoc,
      biprod.inr_fst_assoc, biprod.inl_snd_assoc, biprod.inr_snd_assoc,
      zero_comp, Category.id_comp, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
      biprod.lift_fst_assoc, sub_self, zero_sub, eqToHom_trans,
      eqToHom_refl, Category.comp_id, biprod.inl_fst, biprod.inr_fst,
      biprod.inl_snd, biprod.inr_snd, biprod.lift_fst, neg_zero]

  all_goals
    first
    | exact congrArg Neg.neg (biprod.lift_fst _ _)
    | exact (Preadditive.neg_comp _ _).trans (congrArg Neg.neg (biprod.lift_fst _ _))

/-- The degree-`-1` source inclusion followed by the degree-one source projection is the
homogeneous identity. -/
@[simp]
theorem inl_fst (f : K ⟶ L) :
    gradedHomComp (fst f) (inl f) = gradedHomId K := by
  apply GradedHom.ext
  funext n
  dsimp only [gradedHomComp, gradedHomId, inl, fst, mappingConeTerm]
  simp only [Category.assoc, biprod.inr_snd_assoc, Category.id_comp,
    eqToHom_trans]

/-- The degree-`-1` source inclusion followed by the target projection is zero. -/
@[simp]
theorem inl_snd (f : K ⟶ L) :
    gradedHomComp (snd f) (inl f) = 0 := by
  apply GradedHom.ext
  funext n
  dsimp only [gradedHomComp, inl, snd, mappingConeTerm]
  simp only [Category.assoc, biprod.inr_fst_assoc, zero_comp, comp_zero,
    gradedHom_zero_apply]

/-- The degree-zero target inclusion followed by the source projection is zero. -/
@[simp]
theorem inrGraded_fst (f : K ⟶ L) :
    gradedHomComp (fst f) (inrGraded f) = 0 := by
  apply GradedHom.ext
  funext n
  dsimp only [gradedHomComp, inrGraded, fst]
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc
    (fun t ↦ (biprod.snd : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
      K.toComplex.X (t + 1))) (add_zero n).symm]
  simp only [biprod.inl_snd_assoc, zero_comp, comp_zero, gradedHom_zero_apply]

/-- The degree-zero target inclusion followed by the target projection is the homogeneous
identity. -/
@[simp]
theorem inrGraded_snd (f : K ⟶ L) :
    gradedHomComp (snd f) (inrGraded f) = gradedHomId L := by
  apply GradedHom.ext
  funext n
  dsimp only [gradedHomComp, gradedHomId, inrGraded, snd]
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc
    (fun t ↦ (biprod.fst : mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t ⟶
      L.toComplex.X t)) (add_zero n).symm]
  simp only [biprod.inl_fst_assoc, Category.id_comp, eqToHom_trans]

/-- The two homogeneous summand coordinates decompose the identity of the mapping cone. -/
theorem id_decomp (f : K ⟶ L) :
    castHom (add_neg_cancel 1)
          (gradedHomComp (inl f) (fst f)) +
        castHom (zero_add 0)
          (gradedHomComp (inrGraded f) (snd f)) =
      gradedHomId (mappingCone f)  := by
  apply GradedHom.ext
  funext n
  change (castHom (add_neg_cancel (1 : ℤ))
      (gradedHomComp (inl f) (fst f)) :
        GradedHom 𝒜 (mappingCone f) (mappingCone f) 0).hom n +
    (castHom (zero_add (0 : ℤ)) (gradedHomComp (inrGraded f) (snd f)) :
        GradedHom 𝒜 (mappingCone f) (mappingCone f) 0).hom n =
      (gradedHomId (mappingCone f)).hom n
  dsimp only [castHom, gradedHomComp, gradedHomId, inl, fst, inrGraded, snd]
  simp only [Category.assoc]
  rw [← eqToHom_naturality_assoc
    (fun t ↦ (biprod.inr : K.toComplex.X (t + 1) ⟶
      mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t))
    (add_neg_cancel_right n 1).symm]
  rw [← eqToHom_naturality_assoc
    (fun t ↦ (biprod.inl : L.toComplex.X t ⟶
      mappingConeTerm (𝒜 := 𝒜) (K := K) (L := L) t)) (add_zero n).symm]
  simp only [eqToHom_trans, ← Category.assoc, ← Preadditive.add_comp]
  rw [add_comm (biprod.snd ≫ biprod.inr), biprod.total]
  exact Category.id_comp _

end MappingCone

end

end DifferentialGradedModule

end

end SheafOfModules.RingedSite
