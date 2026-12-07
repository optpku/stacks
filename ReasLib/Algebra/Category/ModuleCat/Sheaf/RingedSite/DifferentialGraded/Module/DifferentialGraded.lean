module

public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.Preadditive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.GradedHom
public import ReasLib.CategoryTheory.Functor.Equivalence

/-!
# DG-category of differential graded module sheaves

This leaf installs the canonical `ℤ`-linear DG-category structure on differential graded module
sheaves. It also compares the existing category of module homomorphisms with the closed
degree-zero category of the enrichment.
-/

@[expose] public section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.DifferentialGradedModule

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

/-- Evaluation of transport in the homogeneous degree is transport in the target component. -/
theorem gradedHom_cast_hom {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} {i j : ℤ}
    (h : i = j) (f : GradedHom 𝒜 L M i) (n : ℤ) :
    (castHom h f).hom n = f.hom n ≫
      eqToHom (congrArg M.toComplex.X (congrArg (fun k : ℤ ↦ n + k) h)) := by
  cases h
  simp only [castHom, eqToHom_refl, Category.comp_id]

/-- Integer multiples of homogeneous maps are evaluated degreewise. -/
@[simp]
theorem gradedHom_zsmul_hom {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} {k : ℤ}
    (r : ℤ) (f : GradedHom 𝒜 L M k) (n : ℤ) :
    (r • f).hom n = r • f.hom n := rfl

/-- Differential graded module sheaves over a fixed algebra form a `ℤ`-linear DG-category. -/
@[reducible]
instance differentialGradedCategory (𝒜 : DGA(𝒪)) :
    DifferentialGradedCategory ℤ (Mod(𝒜, d)) where
  Hom L M k := GradedHom 𝒜 L M k
  homAddCommGroup := fun _ _ _ ↦ inferInstance
  homModule := fun _ _ _ ↦ inferInstance
  «d» := fun k f ↦ gradedHomDifferential k f
  id := gradedHomId
  comp := fun {K L M} {i j} g f ↦ gradedHomComp g f
  d_sq := by
    intro X Y k f
    apply GradedHom.ext
    funext n
    simp only [gradedHomDifferential_apply, gradedHom_zero_apply, Units.smul_def,
      Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, smul_sub, Category.assoc]
    rw [← eqToHom_naturality_assoc (fun p ↦ Y.toComplex.d p (p + 1))
      (gradedHom_differential_left_index n k)]
    rw [← eqToHom_naturality_assoc (fun p ↦ Y.toComplex.d p (p + 1))
      (gradedHom_differential_right_index n k)]
    simp only [Category.assoc, eqToHom_trans, HomologicalComplex.d_comp_d_assoc,
      HomologicalComplex.d_comp_d, Limits.comp_zero, Limits.zero_comp,
      smul_zero, sub_zero, zero_sub, Int.negOnePow_succ, Units.val_neg, neg_smul]
    abel
  d_id := by
    intro X
    apply GradedHom.ext
    funext n
    simp only [gradedHomDifferential_apply, gradedHomId_apply, Units.smul_def,
      Int.negOnePow_zero, Units.val_one, one_zsmul]
    rw [← eqToHom_naturality_assoc (fun p ↦ X.toComplex.d p (p + 1))
      (add_zero n).symm]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      gradedHom_zero_apply, sub_self]
  id_comp_hom := by
    intro X Y i f
    apply GradedHom.ext
    funext n
    simp only [gradedHom_cast_hom, gradedHomComp_apply, gradedHomId_apply,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  comp_id_hom := by
    intro X Y i f
    apply GradedHom.ext
    funext n
    rw [gradedHom_cast_hom, gradedHomComp_apply, gradedHomId_apply]
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc f.hom (add_zero n).symm]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      Category.id_comp]
  comp_assoc := by
    intro W X Y Z i j k h g f
    apply GradedHom.ext
    funext n
    simp only [gradedHom_cast_hom, gradedHomComp_apply, Category.assoc]
    rw [← eqToHom_naturality_assoc h.hom (gradedHom_comp_index n i j)]
    simp only [Category.assoc, eqToHom_trans]
  comp_add_left := by
    intro X Y Z i j g₁ g₂ f
    apply GradedHom.ext
    funext n
    simp only [gradedHomComp_apply, gradedHom_add_apply,
      Preadditive.comp_add, Preadditive.add_comp]
  comp_add_right := by
    intro X Y Z i j g f₁ f₂
    apply GradedHom.ext
    funext n
    simp only [gradedHomComp_apply, gradedHom_add_apply,
      Preadditive.comp_add, Preadditive.add_comp]
  comp_smul_left := by
    intro X Y Z i j r g f
    apply GradedHom.ext
    funext n
    change f.hom n ≫ (r • g.hom (n + i)) ≫ _ =
      r • (f.hom n ≫ g.hom (n + i) ≫ _)
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  comp_smul_right := by
    intro X Y Z i j r g f
    apply GradedHom.ext
    funext n
    change (r • f.hom n) ≫ g.hom (n + i) ≫ _ =
      r • (f.hom n ≫ g.hom (n + i) ≫ _)
    simp only [Preadditive.zsmul_comp]
  d_add := by
    intro X Y k f g
    apply GradedHom.ext
    funext n
    simp only [gradedHomDifferential_apply, gradedHom_add_apply,
      Preadditive.add_comp, Preadditive.comp_add, smul_add]
    abel
  d_smul := by
    intro X Y k r f
    apply GradedHom.ext
    funext n
    change (r • f.hom n) ≫ _ ≫ _ -
      k.negOnePow • (X.toComplex.d n (n + 1) ≫ (r • f.hom (n + 1)) ≫ _) =
      r • (f.hom n ≫ _ ≫ _ - k.negOnePow • (X.toComplex.d n (n + 1) ≫ f.hom (n + 1) ≫ _))
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_sub]
    rw [smul_comm]
  d_comp := by
    intro X Y Z i j g f
    apply GradedHom.ext
    funext n
    simp only [gradedHom_add_apply, gradedHom_zsmul_hom, gradedHom_cast_hom,
      gradedHomDifferential_apply, gradedHomComp_apply, Units.smul_def,
      Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, smul_sub, Category.assoc]
    rw [← eqToHom_naturality_assoc (fun p ↦ Z.toComplex.d p (p + 1))
      (gradedHom_comp_index n i j)]
    rw [← eqToHom_naturality_assoc g.hom (gradedHom_differential_left_index n i),
      ← eqToHom_naturality_assoc g.hom (gradedHom_differential_right_index n i)]
    simp only [Category.assoc, eqToHom_trans, Int.negOnePow_add,
      Units.val_mul, Int.cast_id, smul_smul]
    rw [mul_comm (j.negOnePow : ℤ) (i.negOnePow : ℤ)]
    abel

/-- The homogeneous morphisms in the DG-category are the right-linear graded maps. -/
@[simp]
theorem differentialGradedCategory_hom
    (𝒜 : DGA(𝒪)) (L M : Mod(𝒜, d)) (k : ℤ) :
    (L ⟶[k] M) = GradedHom 𝒜 L M k := rfl

/-- The enrichment differential is the standard graded-Hom differential. -/
@[simp]
theorem differentialGradedCategory_d
    {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} (k : ℤ)
    (f : GradedHom 𝒜 L M k) :
    (differentialGradedCategory 𝒜).d k f =
      gradedHomDifferential k f := rfl

/-- The enrichment identity is the degree-zero identity homogeneous map. -/
@[simp]
theorem differentialGradedCategory_id
    {𝒜 : DGA(𝒪)} (L : Mod(𝒜, d)) :
    (differentialGradedCategory 𝒜).id L = gradedHomId L := rfl

/-- Enriched composition is homogeneous composition. -/
@[simp]
theorem differentialGradedCategory_comp
    {𝒜 : DGA(𝒪)} {K L M : Mod(𝒜, d)} {i j : ℤ}
    (g : GradedHom 𝒜 L M j) (f : GradedHom 𝒜 K L i) :
    (differentialGradedCategory 𝒜).comp g f =
      gradedHomComp g f := rfl

/-- A closed degree-zero homogeneous map gives an ordinary differential graded module map. -/
def compHomToHom {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)}
    (f : CompHom L M) : Hom L M where
  toCochainMap :=
    { f := fun n ↦
        f.val.hom n ≫
          eqToHom (congrArg M.toComplex.X (add_zero n))
      comm' := by
        intro n m hnm
        have hm : n + 1 = m := hnm
        subst m
        have h := congrArg (fun g : GradedHom 𝒜 L M (0 + 1) ↦
          g.hom n ≫ eqToHom (congrArg M.toComplex.X
            (congrArg (fun k : ℤ ↦ n + k) (zero_add (1 : ℤ))))) f.property
        change (gradedHomDifferential 0 f.val).hom n ≫ _ = 0 ≫ _ at h
        simp only [gradedHomDifferential_apply, Int.negOnePow_zero, Units.smul_def,
          Units.val_one, one_zsmul, Preadditive.sub_comp, Limits.zero_comp,
          Category.assoc, eqToHom_trans, sub_eq_zero] at h
        rw [Category.assoc, ← eqToHom_naturality (fun p ↦ M.toComplex.d p (p + 1))
          (add_zero n)]
        simpa only [Category.assoc] using h }
  comm := by
    intro n m
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.eqToHom_whiskerRight]
    rw [← Category.assoc, f.val.comm]
    simp only [Category.assoc]
    rw [← eqToHom_naturality (fun p ↦ M.smul p m) (add_zero n)]
    simp only [Category.assoc, eqToHom_trans]

/-- The cochain map underlying `compHomToHom` is computed from its homogeneous representative. -/
@[simp]
theorem compHomToHom_f
    {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)}
    (f : CompHom L M) (n : ℤ) :
    (compHomToHom f).toCochainMap.f n =
      f.val.hom n ≫
        eqToHom (congrArg M.toComplex.X (add_zero n)) := rfl

/-- An ordinary differential graded module map gives a closed degree-zero homogeneous map. -/
def homToCompHom {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)}
    (f : Hom L M) : CompHom L M :=
  ⟨
    { hom := fun n ↦
        f.toCochainMap.f n ≫
          eqToHom (congrArg M.toComplex.X (add_zero n).symm)
      comm := by
        intro n m
        simp only [MonoidalCategory.comp_whiskerRight,
          MonoidalCategory.eqToHom_whiskerRight, Category.assoc]
        rw [← eqToHom_naturality_assoc (fun p ↦ M.smul p m) (add_zero n).symm]
        rw [← Category.assoc, f.comm]
        simp only [Category.assoc, eqToHom_trans] },
    by
      apply GradedHom.ext
      funext n
      change (gradedHomDifferential 0 _).hom n = 0
      simp only [gradedHomDifferential_apply, Int.negOnePow_zero, Units.smul_def,
        Units.val_one, one_zsmul]
      simp only [Category.assoc]
      rw [← eqToHom_naturality_assoc (fun p ↦ M.toComplex.d p (p + 1))
        (add_zero n).symm]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact sub_eq_zero.mpr (f.toCochainMap.comm n (n + 1))⟩

/-- The homogeneous representative of `homToCompHom` is computed degreewise. -/
@[simp]
theorem homToCompHom_val_hom
    {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)}
    (f : Hom L M) (n : ℤ) :
    (homToCompHom f).val.hom n =
      f.toCochainMap.f n ≫
        eqToHom (congrArg M.toComplex.X (add_zero n).symm) := rfl

namespace Hom

/-- Ordinary module maps and closed degree-zero homogeneous maps are additively equivalent. -/
def compEquiv {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) :
    Hom L M ≃+ CompHom L M where
  toFun := homToCompHom
  invFun := compHomToHom
  left_inv := by
    intro f
    apply Hom.ext
    apply HomologicalComplex.Hom.ext
    funext n
    dsimp only [compHomToHom, homToCompHom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  right_inv := by
    intro f
    apply Subtype.ext
    apply GradedHom.ext
    funext n
    dsimp only [compHomToHom, homToCompHom]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  map_add' := by
    intro f g
    apply Subtype.ext
    apply GradedHom.ext
    funext n
    change (f.toCochainMap.f n + g.toCochainMap.f n) ≫ _ =
      f.toCochainMap.f n ≫ _ + g.toCochainMap.f n ≫ _
    simp only [Preadditive.add_comp]

/-- The forward map of `Hom.compEquiv` is the closed homogeneous presentation. -/
@[simp]
theorem compEquiv_apply {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (f : Hom L M) :
    compEquiv L M f = homToCompHom f := rfl

/-- The inverse map of `Hom.compEquiv` forgets a closed homogeneous presentation. -/
@[simp]
theorem compEquiv_symm_apply
    {𝒜 : DGA(𝒪)} (L M : Mod(𝒜, d)) (f : CompHom L M) :
    (compEquiv L M).symm f = compHomToHom f := rfl

end Hom

/-- Embed the ordinary differential graded module category into the closed degree-zero category. -/
def toComp (𝒜 : DGA(𝒪)) :
    Mod(𝒜, d) ⥤ Comp ℤ (Mod(𝒜, d)) where
  obj M := ⟨M⟩
  map f := homToCompHom f
  map_id := by
    intro M
    apply Subtype.ext
    apply GradedHom.ext
    funext n
    change (𝟙 _) ≫ _ = _
    exact Category.id_comp _
  map_comp := by
    intro K L M f g
    apply Subtype.ext
    apply GradedHom.ext
    funext n
    change (f.toCochainMap.f n ≫ g.toCochainMap.f n) ≫
        eqToHom (congrArg M.toComplex.X (add_zero n).symm) =
      (f.toCochainMap.f n ≫ eqToHom (congrArg L.toComplex.X (add_zero n).symm)) ≫
        (g.toCochainMap.f (n + 0) ≫
          eqToHom (congrArg M.toComplex.X (add_zero (n + 0)).symm)) ≫
        eqToHom (congrArg M.toComplex.X (add_zero (n + 0)))
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc g.toCochainMap.f (add_zero n).symm]
    simp only [Category.assoc, eqToHom_trans]

/-- `toComp` does not change the underlying module object. -/
@[simp]
theorem toComp_obj (𝒜 : DGA(𝒪)) (M : Mod(𝒜, d)) :
    (toComp 𝒜).obj M = ⟨M⟩ := rfl

/-- `toComp` presents an ordinary map as its closed degree-zero homogeneous map. -/
@[simp]
theorem toComp_map
    (𝒜 : DGA(𝒪)) {L M : Mod(𝒜, d)} (f : L ⟶ M) :
    (toComp 𝒜).map f = homToCompHom f := rfl

/-- The functor from ordinary module maps to closed degree-zero maps is additive. -/
instance toComp_additive (𝒜 : DGA(𝒪)) :
    (toComp 𝒜).Additive where
  map_add := by
    intro L M f g
    exact (Hom.compEquiv L M).map_add f g

/-- Forget a closed degree-zero presentation to an ordinary differential graded module map. -/
def fromComp (𝒜 : DGA(𝒪)) :
    Comp ℤ (Mod(𝒜, d)) ⥤ Mod(𝒜, d) where
  obj M := M.obj
  map f := compHomToHom f
  map_id := by
    intro M
    apply Hom.ext
    apply HomologicalComplex.Hom.ext
    funext n
    change eqToHom (congrArg M.obj.toComplex.X (add_zero n).symm) ≫
      eqToHom (congrArg M.obj.toComplex.X (add_zero n)) = 𝟙 _
    simp only [eqToHom_trans, eqToHom_refl]
  map_comp := by
    intro K L M f g
    apply Hom.ext
    apply HomologicalComplex.Hom.ext
    funext n
    change (f.val.hom n ≫ g.val.hom (n + 0) ≫
        eqToHom (congrArg M.obj.toComplex.X (add_zero (n + 0)))) ≫
        eqToHom (congrArg M.obj.toComplex.X (add_zero n)) =
      (f.val.hom n ≫ eqToHom (congrArg L.obj.toComplex.X (add_zero n))) ≫
        (g.val.hom n ≫ eqToHom (congrArg M.obj.toComplex.X (add_zero n)))
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc g.val.hom (add_zero n)]

/-- `fromComp` recovers the underlying module object. -/
@[simp]
theorem fromComp_obj (𝒜 : DGA(𝒪)) (M : Comp ℤ (Mod(𝒜, d))) :
    (fromComp 𝒜).obj M = M.obj := rfl

/-- `fromComp` sends a closed homogeneous map to its ordinary module-map presentation. -/
@[simp]
theorem fromComp_map
    (𝒜 : DGA(𝒪)) {L M : Comp ℤ (Mod(𝒜, d))} (f : L ⟶ M) :
    (fromComp 𝒜).map f = compHomToHom f := rfl

/-- Forgetting the closed degree-zero presentation is additive. -/
instance fromComp_additive (𝒜 : DGA(𝒪)) :
    (fromComp 𝒜).Additive where
  map_add := by
    intro L M f g
    exact (Hom.compEquiv L.obj M.obj).symm.map_add f g

/-- Explicit quasi-inverse data comparing ordinary module maps with closed degree-zero maps. -/
noncomputable def compQuasiInverse (𝒜 : DGA(𝒪)) :
    Functor.QuasiInverse (toComp 𝒜) where
  inverse := fromComp 𝒜
  unitIso := NatIso.ofComponents (fun M ↦ Iso.refl M) (by
    intro L M f
    change f ≫ 𝟙 M = 𝟙 L ≫ compHomToHom (homToCompHom f)
    rw [Category.comp_id, Category.id_comp]
    exact ((Hom.compEquiv L M).left_inv f).symm)
  counitIso := NatIso.ofComponents (fun M ↦ Iso.refl M) (by
    intro L M f
    change homToCompHom (compHomToHom f) ≫ 𝟙 M = 𝟙 L ≫ f
    rw [Category.comp_id, Category.id_comp]
    exact (Hom.compEquiv L.obj M.obj).right_inv f)

/-- The inverse stored in `compQuasiInverse` is the explicit forgetful functor `fromComp`. -/
@[simp]
theorem compQuasiInverse_inverse (𝒜 : DGA(𝒪)) :
    (compQuasiInverse 𝒜).inverse = fromComp 𝒜 := rfl

/-- The ordinary module category is explicitly equivalent to the closed degree-zero category. -/
noncomputable def compEquivalence (𝒜 : DGA(𝒪)) :
    Mod(𝒜, d) ≌ Comp ℤ (Mod(𝒜, d)) :=
  (compQuasiInverse 𝒜).adjointifyUnit

/-- The forward functor of `compEquivalence` is `toComp`. -/
@[simp]
theorem compEquivalence_functor (𝒜 : DGA(𝒪)) :
    (compEquivalence 𝒜).functor = toComp 𝒜 := rfl

/-- The inverse functor of `compEquivalence` is `fromComp`. -/
@[simp]
theorem compEquivalence_inverse (𝒜 : DGA(𝒪)) :
    (compEquivalence 𝒜).inverse = fromComp 𝒜 := rfl

/-- The ordinary module category and the closed degree-zero category are equivalent. -/
instance toComp_isEquivalence (𝒜 : DGA(𝒪)) :
    (toComp 𝒜).IsEquivalence :=
  (compEquivalence 𝒜).isEquivalence_functor

/-- Send an ordinary differential graded module and its morphisms directly to the DG homotopy
category. -/
def toK (𝒜 : DGA(𝒪)) :
    Mod(𝒜, d) ⥤ K ℤ Mod(𝒜, d) :=
  toComp 𝒜 ⋙ Comp.inKFunctor

/-- The direct functor to the DG homotopy category retains the underlying module object. -/
@[simp]
theorem toK_obj (𝒜 : DGA(𝒪)) (M : Mod(𝒜, d)) :
    (toK 𝒜).obj M = ⟨M⟩ := rfl

/-- The image in the DG homotopy category of a module morphism is its represented closed
degree-zero homotopy class. -/
@[simp]
theorem toK_map (𝒜 : DGA(𝒪)) {L M : Mod(𝒜, d)} (f : L ⟶ M) :
    (toK 𝒜).map f = (homToCompHom f).toHomotopyClass := rfl

/-- The direct functor from differential graded modules to their homotopy category is additive. -/
instance toK_additive (𝒜 : DGA(𝒪)) :
    (toK 𝒜).Additive := by
  letI := Comp.inKFunctor_additive (R := ℤ) (C := Mod(𝒜, d))
  change (toComp 𝒜 ⋙ Comp.inKFunctor).Additive
  infer_instance

/-- Every DG homotopy class has a representative by an ordinary differential graded module
morphism. -/
instance toK_full (𝒜 : DGA(𝒪)) :
    (toK 𝒜).Full where
  map_surjective := by
    intro L M f
    obtain ⟨g, hg⟩ := K.exists_rep f
    refine ⟨compHomToHom g, ?_⟩
    change (homToCompHom (compHomToHom g)).toHomotopyClass = f
    have h : homToCompHom (compHomToHom g) = g :=
      (Hom.compEquiv L M).right_inv g
    exact (congrArg (fun q : CompHom L M ↦ q.toHomotopyClass) h).trans hg.symm

/-- Every object of the DG homotopy category is represented by an ordinary differential graded
module. -/
instance toK_essSurj (𝒜 : DGA(𝒪)) :
    (toK 𝒜).EssSurj where
  mem_essImage M := ⟨M.obj, ⟨Iso.refl M⟩⟩

end

end SheafOfModules.RingedSite.DifferentialGradedModule
