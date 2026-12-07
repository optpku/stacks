module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Bilinear

/-!
# Multiplication morphisms of graded algebra sheaves

Sectionwise multiplication in a graded algebra sheaf descends canonically to a morphism from
the tensor product of two homogeneous pieces.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.GradedAlgebraSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι : Type} [AddMonoid ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pointwise tensor lift of multiplication, with its restriction equation
proved directly from the stored graded multiplication. -/
noncomputable def mulPresheafHom (𝒜 : GradedAlgebraSheaf 𝒪 ι) (a b : ι) :
    PresheafOfModules.Monoidal.tensorObj (𝒜 a).val (𝒜 b).val ⟶ (𝒜 (a + b)).val where
  app U := ModuleCat.ofHom (TensorProduct.lift (𝒜.mul U a b))
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change TensorProduct.lift (𝒜.mul V a b)
        ((PresheafOfModules.Monoidal.tensorObj (𝒜 a).val (𝒜 b).val).map f t) =
      (𝒜 (a + b)).val.map f (TensorProduct.lift (𝒜.mul U a b) t)
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      have h := PresheafOfModules.Monoidal.tensorObj_map_tmul
        (R := 𝒪.obj) (M₁ := (𝒜 a).val) (M₂ := (𝒜 b).val) f x y
      exact (congrArg (TensorProduct.lift (𝒜.mul V a b)) h).trans
        (𝒜.map_mul f a b x y).symm

/-- The canonical tensor-product morphism induced by multiplication of two homogeneous pieces
of a graded algebra sheaf. -/
noncomputable def mulHom (𝒜 : GradedAlgebraSheaf 𝒪 ι) (a b : ι) :
    tensorObj (𝒜 a) (𝒜 b) ⟶ 𝒜 (a + b) :=
  (ModuleSheafification.tensorObjIso 𝒪 (𝒜 a) (𝒜 b)).hom ≫
    (moduleSheafificationHomEquiv 𝒪 _ (𝒜 (a + b))).symm (mulPresheafHom 𝒜 a b)

/-- The canonical multiplication morphism evaluates on a pure tensor section as the stored
graded multiplication. -/
@[simp]
theorem mulHom_tensorSection (𝒜 : GradedAlgebraSheaf 𝒪 ι) (a b : ι)
    (U : Cᵒᵖ) (x : (𝒜 a).val.obj U) (y : (𝒜 b).val.obj U) :
    ((mulHom 𝒜 a b).val.app U).hom (tensorSection 𝒪 U x y) =
      𝒜.mul U a b x y := by
  let P := PresheafOfModules.Monoidal.tensorObj (𝒜 a).val (𝒜 b).val
  let k := (moduleSheafificationHomEquiv 𝒪 P (𝒜 (a + b))).symm (mulPresheafHom 𝒜 a b)
  have hk : moduleSheafificationUnitToVal 𝒪 P ≫ k.val = mulPresheafHom 𝒜 a b :=
    (moduleSheafificationHomEquiv_apply 𝒪 P (𝒜 (a + b)) k).symm.trans
      ((moduleSheafificationHomEquiv 𝒪 P (𝒜 (a + b))).apply_symm_apply _)
  let e := ModuleSheafification.tensorObjIso 𝒪 (𝒜 a) (𝒜 b)
  let t := (moduleSheafificationUnitToVal 𝒪 P).app U (x ⊗ₜ[𝒪.obj.obj U] y)
  have he : e.hom.val.app U (e.inv.val.app U t) = t :=
    congrArg (fun f ↦ f.val.app U t) e.inv_hom_id
  change k.val.app U (e.hom.val.app U (e.inv.val.app U t)) = _
  rw [he]
  exact congrArg (fun f ↦ f.app U (x ⊗ₜ[𝒪.obj.obj U] y)) hk

/-- The degree-zero unit, viewed as a morphism from the monoidal tensor unit. -/
noncomputable def unitHom (𝒜 : GradedAlgebraSheaf 𝒪 ι) : 𝟙_ _ ⟶ 𝒜 0 :=
  (unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).inv ≫
    (𝒜 0).unitHomEquiv.symm
      ((𝒜 0).val.sectionsMk 𝒜.one (fun _ _ g ↦ 𝒜.map_one g))

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
/-- The unit morphism sends the normalized structure section to its scalar multiple of one. -/
theorem unitHom_app (𝒜 : GradedAlgebraSheaf 𝒪 ι) (U : Cᵒᵖ) (r : 𝒪.obj.obj U) :
    (unitHom 𝒜).val.app U
      ((unitIsoTensorUnit (J := J) (𝒪 := 𝒪)).hom.val.app U r) = r • 𝒜.one U := by
  let e := unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  let η := (𝒜 0).unitHomEquiv.symm
    ((𝒜 0).val.sectionsMk 𝒜.one (fun _ _ g ↦ 𝒜.map_one g))
  have hη : η.val.app U (1 : 𝒪.obj.obj U) = 𝒜.one U :=
    congrArg (fun s ↦ s.val U) ((𝒜 0).unitHomEquiv.apply_symm_apply _)
  change η.val.app U (e.inv.val.app U (e.hom.val.app U r)) = _
  have he : e.inv.val.app U (e.hom.val.app U r) = r :=
    congrArg (fun φ ↦ φ.val.app U r) e.hom_inv_id
  rw [he, ← hη, ← map_smul]
  congr 1
  exact (_root_.mul_one r).symm

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)]
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}] in
/-- Reindexing a homogeneous piece transports a section without changing its value. -/
theorem degreeCast_heq (𝒜 : GradedAlgebraSheaf 𝒪 ι) {i j : ι} (h : i = j)
    (U : Cᵒᵖ) (x : (𝒜 i).val.obj U) :
    HEq ((eqToHom (congrArg 𝒜.obj h)).val.app U x) x := by
  cases h
  rfl

/-- Associativity of homogeneous multiplication as an equality of sheaf morphisms. -/
theorem mulHom_assoc (𝒜 : GradedAlgebraSheaf 𝒪 ι) (i j k : ι) :
    (mulHom 𝒜 i j ⊗ₘ 𝟙 (𝒜 k)) ≫ mulHom 𝒜 (i + j) k ≫
        eqToHom (congrArg 𝒜.obj (add_assoc i j k)) =
      (α_ (𝒜 i) (𝒜 j) (𝒜 k)).hom ≫
        (𝟙 (𝒜 i) ⊗ₘ mulHom 𝒜 j k) ≫ mulHom 𝒜 i (j + k) := by
  apply tensorSection_triple_hom_ext 𝒪
  intro U x y z
  change (eqToHom (congrArg 𝒜.obj (add_assoc i j k))).val.app U
      ((mulHom 𝒜 (i + j) k).val.app U
        ((mulHom 𝒜 i j ⊗ₘ 𝟙 (𝒜 k)).val.app U
          (tensorSection 𝒪 U (tensorSection 𝒪 U x y) z))) =
    (mulHom 𝒜 i (j + k)).val.app U
      ((𝟙 (𝒜 i) ⊗ₘ mulHom 𝒜 j k).val.app U
        ((α_ (𝒜 i) (𝒜 j) (𝒜 k)).hom.val.app U
          (tensorSection 𝒪 U (tensorSection 𝒪 U x y) z)))
  rw [tensorSection_naturality, tensorSection_assoc, tensorSection_naturality]
  simp only [mulHom_tensorSection]
  exact eq_of_heq ((degreeCast_heq 𝒜 (add_assoc i j k) U _).trans
    (𝒜.mul_assoc U i j k x y z))

section Map

universe w z

variable {D : Type w} [Category.{z} D] [MonoidalCategory D]

omit [J.HasSheafCompose (forget₂ RingCat AddCommGrpCat)] in
/-- A lax monoidal functor transports the homogeneous associativity square. -/
theorem map_mulHom_assoc (F : ringedSiteModuleCategory J 𝒪 ⥤ D) [hF : F.LaxMonoidal]
    (𝒜 : GradedAlgebraSheaf 𝒪 ι) (i j k : ι) :
    ((Functor.LaxMonoidal.μ F (𝒜 i) (𝒜 j) ≫ F.map (mulHom 𝒜 i j)) ▷ F.obj (𝒜 k)) ≫
        (Functor.LaxMonoidal.μ F (𝒜 (i + j)) (𝒜 k) ≫ F.map (mulHom 𝒜 (i + j) k)) ≫
        F.map (eqToHom (congrArg 𝒜.obj (add_assoc i j k))) =
      (α_ (F.obj (𝒜 i)) (F.obj (𝒜 j)) (F.obj (𝒜 k))).hom ≫
        F.obj (𝒜 i) ◁ (Functor.LaxMonoidal.μ F (𝒜 j) (𝒜 k) ≫ F.map (mulHom 𝒜 j k)) ≫
        (Functor.LaxMonoidal.μ F (𝒜 i) (𝒜 (j + k)) ≫ F.map (mulHom 𝒜 i (j + k))) := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp, ← F.map_comp,
    show (mulHom 𝒜 i j ▷ 𝒜 k) ≫ mulHom 𝒜 (i + j) k ≫
        eqToHom (congrArg 𝒜.obj (add_assoc i j k)) =
      (α_ (𝒜 i) (𝒜 j) (𝒜 k)).hom ≫ 𝒜 i ◁ mulHom 𝒜 j k ≫ mulHom 𝒜 i (j + k) from
      by simpa only [tensorHom_id, id_tensorHom] using mulHom_assoc.{u, v, max u v} 𝒜 i j k,
    F.map_comp, F.map_comp, Functor.LaxMonoidal.associativity_assoc,
    Functor.LaxMonoidal.μ_natural_right_assoc]

end Map

set_option backward.isDefEq.respectTransparency false in
/-- The left unit law as an equality of homogeneous multiplication morphisms. -/
theorem unitHom_mulHom (𝒜 : GradedAlgebraSheaf 𝒪 ι) (n : ι) :
    (unitHom 𝒜 ⊗ₘ 𝟙 (𝒜 n)) ≫ mulHom 𝒜 0 n ≫
        eqToHom (congrArg 𝒜.obj (zero_add n)) = (λ_ (𝒜 n)).hom := by
  apply tensorSection_hom_ext 𝒪
  intro U t x
  let e := unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  have ht : e.hom.val.app U (e.inv.val.app U t) = t :=
    congrArg (fun φ ↦ φ.val.app U t) e.inv_hom_id
  rw [← ht]
  change (eqToHom (congrArg 𝒜.obj (zero_add n))).val.app U
      ((mulHom 𝒜 0 n).val.app U
        ((unitHom 𝒜 ⊗ₘ 𝟙 (𝒜 n)).val.app U (tensorSection 𝒪 U _ x))) = _
  rw [tensorSection_naturality, unitHom_app, mulHom_tensorSection,
    tensorSection_leftUnitor]
  have h : (eqToHom (congrArg 𝒜.obj (zero_add n))).val.app U
      (𝒜.mul U 0 n (𝒜.one U) x) = x :=
    eq_of_heq ((degreeCast_heq 𝒜 (zero_add n) U _).trans (𝒜.one_mul U n x))
  simp only [map_smul, LinearMap.smul_apply, SheafOfModules.id_val,
    PresheafOfModules.id_app, ModuleCat.hom_id, LinearMap.id_apply]
  rw (config := { transparency := .all }) [h]

set_option backward.isDefEq.respectTransparency false in
/-- The right unit law as an equality of homogeneous multiplication morphisms. -/
theorem mulHom_unitHom (𝒜 : GradedAlgebraSheaf 𝒪 ι) (n : ι) :
    (𝟙 (𝒜 n) ⊗ₘ unitHom 𝒜) ≫ mulHom 𝒜 n 0 ≫
        eqToHom (congrArg 𝒜.obj (add_zero n)) = (ρ_ (𝒜 n)).hom := by
  apply tensorSection_hom_ext 𝒪
  intro U x t
  let e := unitIsoTensorUnit (J := J) (𝒪 := 𝒪)
  have ht : e.hom.val.app U (e.inv.val.app U t) = t :=
    congrArg (fun φ ↦ φ.val.app U t) e.inv_hom_id
  rw [← ht]
  change (eqToHom (congrArg 𝒜.obj (add_zero n))).val.app U
      ((mulHom 𝒜 n 0).val.app U
        ((𝟙 (𝒜 n) ⊗ₘ unitHom 𝒜).val.app U (tensorSection 𝒪 U x _))) = _
  rw [tensorSection_naturality, unitHom_app, mulHom_tensorSection,
    tensorSection_rightUnitor]
  have h : (eqToHom (congrArg 𝒜.obj (add_zero n))).val.app U
      (𝒜.mul U n 0 x (𝒜.one U)) = x :=
    eq_of_heq ((degreeCast_heq 𝒜 (add_zero n) U _).trans (𝒜.mul_one U n x))
  simp only [map_smul, SheafOfModules.id_val, PresheafOfModules.id_app,
    ModuleCat.hom_id, LinearMap.id_apply]
  rw (config := { transparency := .all }) [h]

end SheafOfModules.RingedSite.GradedAlgebraSheaf
