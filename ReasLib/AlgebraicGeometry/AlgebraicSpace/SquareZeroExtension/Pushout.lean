module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SquareZeroExtension
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

/-!
# Pushout of identity-base square-zero f⁻¹𝒪_B-algebra extensions along a coefficient map

Coefficient pushout sends 0 ⟶ ℱ ⟶ 𝒪' ⟶ 𝒪_X ⟶ 0 to the extension of 𝒪_X by 𝒢
obtained as the quotient of the fibre product (𝒪_X ⊕ 𝒢) ×_{𝒪_X} 𝒪' by the
antidiagonal of ℱ along φ : ℱ ⟶ 𝒢.
-/

@[expose] public section

-- Transparent constructions refer to private section functions and their proof laws.
-- This export-elaboration option preserves those implementation details as private.
set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TrivSqZeroExt (trivSqZeroExt fst inl snd inr)
open AlgebraicGeometry.AlgebraicSpace.Hom.SquareZeroAlgebraExtension

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.SquareZeroAlgebraExtension

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} {f : X ⟶ B}
variable {ℱ 𝒢 : X.Modules}

/-- Objectwise identification of a sheaf-level pullback with the pullback of sections. -/
private def pullbackAppIso {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ) :
    (Limits.pullback p q).obj.obj U ≅ Limits.pullback (p.hom.app U) (q.hom.app U) :=
  ((CategoryTheory.evaluation ((smallEtaleSite X)ᵒᵖ) CommRingCat.{u}).obj U).mapIso
      (preservesLimitIso
          (sheafToPresheaf (smallEtaleTopology X) CommRingCat.{u}) (cospan p q) ≪≫
        HasLimit.isoOfNatIso
          (cospanCompIso (sheafToPresheaf (smallEtaleTopology X) CommRingCat.{u}) p q)) ≪≫
    pullbackObjIso p.hom q.hom U

private theorem pullbackAppIso_inv_fst
    {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ) :
    (pullbackAppIso p q U).inv ≫ (Limits.pullback.fst p q).hom.app U =
      Limits.pullback.fst (p.hom.app U) (q.hom.app U) := by
  let F := sheafToPresheaf (smallEtaleTopology X) CommRingCat.{u}
  have h :
      (preservesLimitIso F (cospan p q) ≪≫
          HasLimit.isoOfNatIso (cospanCompIso F p q)).inv ≫
        (Limits.pullback.fst p q).hom = Limits.pullback.fst p.hom q.hom := by
    change _ ≫ F.map (limit.π (cospan p q) WalkingCospan.left) = _
    simp only [Iso.trans_inv, Category.assoc, preservesLimitIso_inv_π]
    simpa only [cospanCompIso_inv_app_left, Category.comp_id, F, sheafToPresheaf, ObjectProperty.ι_map] using
      (HasLimit.isoOfNatIso_inv_π (cospanCompIso F p q) WalkingCospan.left)
  exact (congrArg (fun k ↦ (pullbackObjIso p.hom q.hom U).inv ≫ k.app U) h).trans
    (pullbackObjIso_inv_comp_fst p.hom q.hom U)

private theorem pullbackAppIso_inv_snd
    {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ) :
    (pullbackAppIso p q U).inv ≫ (Limits.pullback.snd p q).hom.app U =
      Limits.pullback.snd (p.hom.app U) (q.hom.app U) := by
  let F := sheafToPresheaf (smallEtaleTopology X) CommRingCat.{u}
  have h :
      (preservesLimitIso F (cospan p q) ≪≫
          HasLimit.isoOfNatIso (cospanCompIso F p q)).inv ≫
        (Limits.pullback.snd p q).hom = Limits.pullback.snd p.hom q.hom := by
    change _ ≫ F.map (limit.π (cospan p q) WalkingCospan.right) = _
    simp only [Iso.trans_inv, Category.assoc, preservesLimitIso_inv_π]
    simpa only [cospanCompIso_inv_app_right, Category.comp_id, F, sheafToPresheaf, ObjectProperty.ι_map] using
      (HasLimit.isoOfNatIso_inv_π (cospanCompIso F p q) WalkingCospan.right)
  exact (congrArg (fun k ↦ (pullbackObjIso p.hom q.hom U).inv ≫ k.app U) h).trans
    (pullbackObjIso_inv_comp_snd p.hom q.hom U)

/-- Pairing of compatible sections into a sheaf-level pullback. -/
private def pullbackSectionMk {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ)
    (a : R.obj.obj U) (b : T.obj.obj U) (h : p.hom.app U a = q.hom.app U b) :
    (Limits.pullback p q).obj.obj U :=
  (pullbackAppIso p q U).inv.hom
    ((IsLimit.conePointUniqueUpToIso
        (limit.isLimit (cospan (p.hom.app U) (q.hom.app U)))
        (CommRingCat.pullbackConeIsLimit (p.hom.app U) (q.hom.app U))).inv.hom
      ⟨(a, b), h⟩)

@[simp] private theorem pullbackSectionMk_fst
    {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ)
    (a : R.obj.obj U) (b : T.obj.obj U) (h : p.hom.app U a = q.hom.app U b) :
    (Limits.pullback.fst p q).hom.app U (pullbackSectionMk p q U a b h) = a := by
  change ((pullbackAppIso p q U).inv ≫ (Limits.pullback.fst p q).hom.app U) _ = a
  rw [pullbackAppIso_inv_fst]
  change ((IsLimit.conePointUniqueUpToIso
    (limit.isLimit (cospan (p.hom.app U) (q.hom.app U)))
    (CommRingCat.pullbackConeIsLimit (p.hom.app U) (q.hom.app U))).inv ≫
      limit.π _ WalkingCospan.left) ⟨(a, b), h⟩ = a
  rw [limit.conePointUniqueUpToIso_inv_comp]
  rfl

@[simp] private theorem pullbackSectionMk_snd
    {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ)
    (a : R.obj.obj U) (b : T.obj.obj U) (h : p.hom.app U a = q.hom.app U b) :
    (Limits.pullback.snd p q).hom.app U (pullbackSectionMk p q U a b h) = b := by
  change ((pullbackAppIso p q U).inv ≫ (Limits.pullback.snd p q).hom.app U) _ = b
  rw [pullbackAppIso_inv_snd]
  change ((IsLimit.conePointUniqueUpToIso
    (limit.isLimit (cospan (p.hom.app U) (q.hom.app U)))
    (CommRingCat.pullbackConeIsLimit (p.hom.app U) (q.hom.app U))).inv ≫
      limit.π _ WalkingCospan.right) ⟨(a, b), h⟩ = b
  rw [limit.conePointUniqueUpToIso_inv_comp]
  rfl

private theorem pullbackSection_ext
    {R T Q : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
    (p : R ⟶ Q) (q : T ⟶ Q) (U : (smallEtaleSite X)ᵒᵖ)
    {x y : (Limits.pullback p q).obj.obj U}
    (hf : (Limits.pullback.fst p q).hom.app U x = (Limits.pullback.fst p q).hom.app U y)
    (hs : (Limits.pullback.snd p q).hom.app U x = (Limits.pullback.snd p q).hom.app U y) :
    x = y := by
  let F := sheafToPresheaf (smallEtaleTopology X) CommRingCat.{u} ⋙
    (CategoryTheory.evaluation ((smallEtaleSite X)ᵒᵖ) CommRingCat.{u}).obj U
  apply Concrete.isLimit_ext ((cospan p q) ⋙ F)
    (isLimitOfPreserves F (limit.isLimit (cospan p q))) x y
  rintro (_ | (_ | _))
  · change (limit.π (cospan p q) WalkingCospan.one).hom.app U x =
      (limit.π (cospan p q) WalkingCospan.one).hom.app U y
    rw [← limit.w (cospan p q) WalkingCospan.Hom.inl]
    exact congrArg (p.hom.app U) hf
  · exact hf
  · exact hs

/-- The fibre product `(𝒪_X ⊕ 𝒢) ×_{𝒪_X} 𝒪'` of the trivial square-zero extension by 𝒢
with the original middle ring sheaf. -/
def pushoutProduct (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    Sheaf (smallEtaleTopology X) CommRingCat.{u} :=
  Limits.pullback (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)) E.proj

/-- Projection of the fibre product onto `𝒪_X ⊕ 𝒢`. -/
def pushoutProduct_fst (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    pushoutProduct φ E ⟶ trivSqZeroExt.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) :=
  Limits.pullback.fst (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)) E.proj

/-- Projection of the fibre product onto 𝒪'. -/
def pushoutProduct_snd (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    pushoutProduct φ E ⟶ E.middle :=
  Limits.pullback.snd (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)) E.proj

/-- The structure map of the fibre product onto 𝒪_X. -/
def pushoutProduct_toOX (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    pushoutProduct φ E ⟶ commStructureSheaf X :=
  pushoutProduct_fst φ E ≫ fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)

private theorem pushoutAntidiagonalSection_compatible (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (m : ((toCommModules X).obj ℱ).val.obj U) :
    (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)).hom.app U
      (inr.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)
        (((toCommModules X).map φ).val.app U m)) =
    E.proj.hom.app U
      (- KernelIdeal.ιApp E.proj U
        ((E.proj_squareZero.targetModuleForgetIso E.proj_quotient_isIso).hom.hom.app U
          (E.kernelIso.inv.val.app U m))) := by
  change 0 = E.proj.hom.app U (- _)
  rw [map_neg, show E.proj.hom.app U
      (KernelIdeal.ιApp E.proj U
        ((E.proj_squareZero.targetModuleForgetIso E.proj_quotient_isIso).hom.hom.app U
          (E.kernelIso.inv.val.app U m))) = 0 from
    KernelIdeal.ιApp_mem_sectionIdeal E.proj U _, neg_zero]

/-- Inclusion of a coefficient section of ℱ as the antidiagonal generator
`(inr (φ m), -ι(kernelIso.inv m))` in the fibre product. -/
private def pushoutAntidiagonalSection (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (m : ((toCommModules X).obj ℱ).val.obj U) :
    (pushoutProduct φ E).obj.obj U :=
  pullbackSectionMk (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)) E.proj U
    (inr.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)
      (((toCommModules X).map φ).val.app U m))
    (- KernelIdeal.ιApp E.proj U
        ((E.proj_squareZero.targetModuleForgetIso E.proj_quotient_isIso).hom.hom.app U
          ((E.kernelIso.inv).val.app U m)))
    (pushoutAntidiagonalSection_compatible φ E U m)

private theorem pushoutAntidiagonalHom_laws (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (∀ U (x y : ((restrictionAlong (pushoutProduct_toOX φ E)).obj ((toCommModules X).obj ℱ)).val.obj U), pushoutAntidiagonalSection φ E U (x + y) = pushoutAntidiagonalSection φ E U x + pushoutAntidiagonalSection φ E U y) ∧
    (∀ {U V} (g : U ⟶ V) (x : ((restrictionAlong (pushoutProduct_toOX φ E)).obj ((toCommModules X).obj ℱ)).val.obj U),
      pushoutAntidiagonalSection φ E V (((restrictionAlong (pushoutProduct_toOX φ E)).obj ((toCommModules X).obj ℱ)).val.map g x) = (unitModule (smallEtaleTopology X) (pushoutProduct φ E)).val.map g (pushoutAntidiagonalSection φ E U x)) ∧
    (∀ U (r : (pushoutProduct φ E).obj.obj U) (x : ((restrictionAlong (pushoutProduct_toOX φ E)).obj ((toCommModules X).obj ℱ)).val.obj U),
      pushoutAntidiagonalSection φ E U (r • x) = r • pushoutAntidiagonalSection φ E U x) := by
  let κ : (restrictionAlong E.proj).obj ((toCommModules X).obj ℱ) ⟶
      unitModule (smallEtaleTopology X) E.middle :=
    (restrictionAlong E.proj).map E.kernelIso.inv ≫
      (E.proj_squareZero.targetModuleRestrictIso E.proj_quotient_isIso).hom ≫
        KernelIdeal.ι E.proj
  have hf (U : (smallEtaleSite X)ᵒᵖ) (m : ((toCommModules X).obj ℱ).val.obj U) :
      (pushoutProduct_fst φ E).hom.app U (pushoutAntidiagonalSection φ E U m) =
        inr (commStructureSheaf X) ((toCommModules X).obj 𝒢)
          (((toCommModules X).map φ).val.app U m) :=
    pullbackSectionMk_fst _ _ _ _ _ _
  have hs (U : (smallEtaleSite X)ᵒᵖ) (m : ((toCommModules X).obj ℱ).val.obj U) :
      (pushoutProduct_snd φ E).hom.app U (pushoutAntidiagonalSection φ E U m) =
        -κ.val.app U m :=
    pullbackSectionMk_snd _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro U x y
    apply pullbackSection_ext _ _ U
    · change (pushoutProduct_fst φ E).hom.app U (pushoutAntidiagonalSection φ E U (x + y)) =
        (pushoutProduct_fst φ E).hom.app U
          (pushoutAntidiagonalSection φ E U x + pushoutAntidiagonalSection φ E U y)
      rw [map_add, hf U (x + y), hf U x, hf U y]
      exact (congrArg (inr (commStructureSheaf X) ((toCommModules X).obj 𝒢))
        (map_add (((toCommModules X).map φ).val.app U).hom x y)).trans
          (_root_.TrivSqZeroExt.inr_add _ _ _)
    · change (pushoutProduct_snd φ E).hom.app U (pushoutAntidiagonalSection φ E U (x + y)) =
        (pushoutProduct_snd φ E).hom.app U
          (pushoutAntidiagonalSection φ E U x + pushoutAntidiagonalSection φ E U y)
      rw [map_add, hs U (x + y), hs U x, hs U y]
      exact (congrArg Neg.neg (map_add (κ.val.app U).hom x y)).trans (neg_add _ _)
  · intro U V g x
    apply pullbackSection_ext _ _ V
    · change (pushoutProduct_fst φ E).hom.app V _ =
        (pushoutProduct_fst φ E).hom.app V ((pushoutProduct φ E).obj.map g _)
      rw [NatTrans.naturality_apply (pushoutProduct_fst φ E).hom g
        (pushoutAntidiagonalSection φ E U x), hf V _, hf U x]
      apply Prod.ext
      · exact (map_zero ((commStructureSheaf X).obj.map g).hom).symm
      · exact PresheafOfModules.naturality_apply ((toCommModules X).map φ).val g x
    · change (pushoutProduct_snd φ E).hom.app V _ =
        (pushoutProduct_snd φ E).hom.app V ((pushoutProduct φ E).obj.map g _)
      rw [NatTrans.naturality_apply (pushoutProduct_snd φ E).hom g
        (pushoutAntidiagonalSection φ E U x), hs V _, hs U x, map_neg]
      exact congrArg Neg.neg (PresheafOfModules.naturality_apply κ.val g x)
  · intro U r x
    change ((toCommModules X).obj ℱ).val.obj U at x
    have hc : E.proj.hom.app U ((pushoutProduct_snd φ E).hom.app U r) =
        (pushoutProduct_toOX φ E).hom.app U r :=
      congrArg (fun k : pushoutProduct φ E ⟶ commStructureSheaf X ↦ k.hom.app U r)
        Limits.pullback.condition.symm
    apply pullbackSection_ext _ _ U
    · change (pushoutProduct_fst φ E).hom.app U
          (pushoutAntidiagonalSection φ E U ((pushoutProduct_toOX φ E).hom.app U r • x)) =
        (pushoutProduct_fst φ E).hom.app U (r * pushoutAntidiagonalSection φ E U x)
      rw [map_mul, hf U _, hf U x]
      apply Prod.ext
      · exact (mul_zero _).symm
      · change ((toCommModules X).map φ).val.app U
          ((pushoutProduct_toOX φ E).hom.app U r • x) =
          (pushoutProduct_toOX φ E).hom.app U r •
            ((toCommModules X).map φ).val.app U x + MulOpposite.op 0 • _
        simp only [map_smul, MulOpposite.op_zero, zero_smul, add_zero]
    · change (pushoutProduct_snd φ E).hom.app U
          (pushoutAntidiagonalSection φ E U ((pushoutProduct_toOX φ E).hom.app U r • x)) =
        (pushoutProduct_snd φ E).hom.app U (r * pushoutAntidiagonalSection φ E U x)
      rw [map_mul, hs U _, hs U x, ← hc]
      change -κ.val.app U
          ((((restrictionAlong E.proj).obj ((toCommModules X).obj ℱ)).val.obj U).isModule.smul
            ((pushoutProduct_snd φ E).hom.app U r) x) =
        (pushoutProduct_snd φ E).hom.app U r *
          -(show E.middle.obj.obj U from κ.val.app U x)
      exact (congrArg Neg.neg
        ((κ.val.app U).hom.map_smul ((pushoutProduct_snd φ E).hom.app U r) x)).trans
          (mul_neg ((pushoutProduct_snd φ E).hom.app U r)
            (show E.middle.obj.obj U from κ.val.app U x)).symm

/-- The antidiagonal coefficient map into the fibre product. -/
def pushoutAntidiagonalHom (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) : ((restrictionAlong (pushoutProduct_toOX φ E)).obj ((toCommModules X).obj ℱ)) ⟶ (unitModule (smallEtaleTopology X) (pushoutProduct φ E)) where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (pushoutAntidiagonalSection φ E U)
        ((pushoutAntidiagonalHom_laws φ E).1 U)
      naturality {U V} g := by
        ext x
        exact (pushoutAntidiagonalHom_laws φ E).2.1 g x }
    (fun U r x ↦ (pushoutAntidiagonalHom_laws φ E).2.2 U r x)

/-- The antidiagonal ideal sheaf of ℱ in the fibre product. -/
def pushoutAntidiagonal (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    Subobject (unitModule (smallEtaleTopology X) (pushoutProduct φ E)) :=
  imageSubobject (pushoutAntidiagonalHom φ E)

/-- The antidiagonal of ℱ is contained in the kernel of the fibre-product projection to 𝒪_X. -/
private theorem pushoutAntidiagonal_le_ker (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    pushoutAntidiagonal φ E ≤ KernelIdeal.subobject (pushoutProduct_toOX φ E) := by
  have hz : pushoutAntidiagonalHom φ E ≫ KernelIdeal.map (pushoutProduct_toOX φ E) = 0 := by
    apply SheafOfModules.hom_ext
    ext U m
    change (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)).hom.app U
      ((pushoutProduct_fst φ E).hom.app U
        (pushoutAntidiagonalSection φ E U m)) = 0
    exact congrArg
      ((fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)).hom.app U)
      (pullbackSectionMk_fst (fst.{u + 1, u, u} (commStructureSheaf X)
        ((toCommModules X).obj 𝒢)) E.proj U _ _ _)
  exact imageSubobject_le (pushoutAntidiagonalHom φ E)
    (factorThruKernelSubobject _ _ hz) (by simp)

/-- The algebra pushout as the sheafified quotient of the fibre product by the antidiagonal. -/
def pushoutSheaf (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    Sheaf (smallEtaleTopology X) CommRingCat.{u} :=
  IdealSheaf.Quotient.sheaf.{u + 1, u, u} (pushoutAntidiagonal φ E)

/-- The projection of the algebra pushout onto 𝒪_X. -/
def pushout_toOX (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    pushoutSheaf φ E ⟶ commStructureSheaf X :=
  IdealSheaf.Quotient.lift.{u + 1, u, u} (pushoutAntidiagonal φ E)
    (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E)

/-- The structure map f⁻¹𝒪_B ⟶ 𝒪'_pushout of the algebra pushout. -/
def pushout_fromOB (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    commInverseImageStructureSheaf f ⟶ pushoutSheaf φ E :=
  Limits.pullback.lift
      (commInverseImageStructureSheafMap f ≫
        inl.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢))
      E.structureMap (by
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun h ↦ commInverseImageStructureSheafMap f ≫ h)
            (SheafOfModules.RingedSite.TrivSqZeroExt.fst_comp_inl
              (commStructureSheaf X) ((toCommModules X).obj 𝒢))).trans
            ((Category.comp_id _).trans E.commutes.symm))) ≫
    IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E)

/-- The vertical map 𝒪' ⟶ 𝒪'_pushout of the coefficient-pushout square. -/
def pushout_fromMiddle (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    E.middle ⟶ pushoutSheaf φ E :=
  Limits.pullback.lift
      (E.proj ≫ inl.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢))
      (𝟙 E.middle) (by
        exact (Category.assoc _ _ _).trans
          ((congrArg (fun h ↦ E.proj ≫ h)
            (SheafOfModules.RingedSite.TrivSqZeroExt.fst_comp_inl
              (commStructureSheaf X) ((toCommModules X).obj 𝒢))).trans
            ((Category.comp_id _).trans (Category.id_comp _).symm))) ≫
    IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E)

/-- The class of `(inr n, 0)` in the algebra pushout. -/
def pushout_inrSection (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (n : ((toCommModules X).obj 𝒢).val.obj U) :
    (pushoutSheaf φ E).obj.obj U :=
  (IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E)).hom.app U
    (pullbackSectionMk (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)) E.proj U
      (inr.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) n) 0 (by exact (map_zero (E.proj.hom.app U).hom).symm))

private theorem pushout_inrProduct_fst (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (n : ((toCommModules X).obj 𝒢).val.obj U) :
    (pushoutProduct_fst φ E).hom.app U
      (pullbackSectionMk (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)) E.proj U
        (inr.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) n) 0
          (by exact (map_zero (E.proj.hom.app U).hom).symm)) =
      inr.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) n :=
  pullbackSectionMk_fst _ _ _ _ _ _

private theorem pushout_inrProduct_snd (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (n : ((toCommModules X).obj 𝒢).val.obj U) :
    (pushoutProduct_snd φ E).hom.app U
      (pullbackSectionMk (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)) E.proj U
        (inr.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) n) 0
          (by exact (map_zero (E.proj.hom.app U).hom).symm)) = 0 :=
  pullbackSectionMk_snd _ _ _ _ _ _

private theorem pushout_inrSection_add (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (x y : ((toCommModules X).obj 𝒢).val.obj U) :
    pushout_inrSection φ E U (x + y) =
      pushout_inrSection φ E U x + pushout_inrSection φ E U y := by
  unfold pushout_inrSection
  refine (congrArg ((IdealSheaf.Quotient.projection.{u + 1, u, u}
    (pushoutAntidiagonal φ E)).hom.app U) ?_).trans (map_add _ _ _)

  apply pullbackSection_ext _ _ U
  · change (pushoutProduct_fst φ E).hom.app U _ =
      (pushoutProduct_fst φ E).hom.app U (_ + _)
    rw [map_add, pushout_inrProduct_fst φ E, pushout_inrProduct_fst φ E, pushout_inrProduct_fst φ E]
    exact _root_.TrivSqZeroExt.inr_add _ _ _
  · change (pushoutProduct_snd φ E).hom.app U _ =
      (pushoutProduct_snd φ E).hom.app U (_ + _)
    rw [map_add, pushout_inrProduct_snd φ E, pushout_inrProduct_snd φ E, pushout_inrProduct_snd φ E, add_zero]

private theorem pushout_inrSection_natural (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V)
    (x : ((toCommModules X).obj 𝒢).val.obj U) :
    pushout_inrSection φ E V (((toCommModules X).obj 𝒢).val.map g x) =
      (pushoutSheaf φ E).obj.map g (pushout_inrSection φ E U x) := by
  unfold pushout_inrSection
  refine (congrArg ((IdealSheaf.Quotient.projection.{u + 1, u, u}
    (pushoutAntidiagonal φ E)).hom.app V) ?_).trans
      (NatTrans.naturality_apply (IdealSheaf.Quotient.projection.{u + 1, u, u}
        (pushoutAntidiagonal φ E)).hom g _)

  apply pullbackSection_ext _ _ V
  · change (pushoutProduct_fst φ E).hom.app V _ =
      (pushoutProduct_fst φ E).hom.app V ((pushoutProduct φ E).obj.map g _)
    rw [NatTrans.naturality_apply]
    rw [pushout_inrProduct_fst φ E, pushout_inrProduct_fst φ E]
    apply Prod.ext
    · exact (map_zero ((commStructureSheaf X).obj.map g).hom).symm
    · rfl
  · change (pushoutProduct_snd φ E).hom.app V _ =
      (pushoutProduct_snd φ E).hom.app V ((pushoutProduct φ E).obj.map g _)
    rw [NatTrans.naturality_apply]
    rw [pushout_inrProduct_snd φ E, pushout_inrProduct_snd φ E, map_zero]

private theorem pushout_inrSection_mul (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (a : (pushoutProduct φ E).obj.obj U)
    (n : ((toCommModules X).obj 𝒢).val.obj U) :
    pushout_inrSection φ E U ((pushoutProduct_toOX φ E).hom.app U a • n) =
      @Mul.mul ((pushoutSheaf φ E).obj.obj U) inferInstance
        ((IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E)).hom.app U a)
        (pushout_inrSection φ E U n) := by
  unfold pushout_inrSection
  refine (congrArg ((IdealSheaf.Quotient.projection.{u + 1, u, u}
    (pushoutAntidiagonal φ E)).hom.app U) ?_).trans (map_mul _ _ _)

  apply pullbackSection_ext _ _ U
  · change (pushoutProduct_fst φ E).hom.app U _ =
      (pushoutProduct_fst φ E).hom.app U (a * _)
    rw [map_mul, pushout_inrProduct_fst φ E, pushout_inrProduct_fst φ E]
    apply Prod.ext
    · exact (mul_zero _).symm
    · change _ = _ + MulOpposite.op 0 • _
      rw [MulOpposite.op_zero, zero_smul, add_zero]
      rfl
  · change (pushoutProduct_snd φ E).hom.app U _ =
      (pushoutProduct_snd φ E).hom.app U (a * _)
    rw [map_mul, pushout_inrProduct_snd φ E, pushout_inrProduct_snd φ E, mul_zero]

/-- The projection of the algebra pushout onto 𝒪_X is locally surjective. -/
theorem isLocallySurjective_pushout_toOX (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    Sheaf.IsLocallySurjective (pushout_toOX φ E) := by
  have h : pushout_fromMiddle φ E ≫ pushout_toOX φ E = E.proj := by
    unfold pushout_fromMiddle pushout_toOX
    rw [Category.assoc,
      IdealSheaf.Quotient.projection_comp_lift.{u + 1, u, u}
        (pushoutAntidiagonal φ E) (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E)]
    unfold pushoutProduct_toOX pushoutProduct_fst
    rw [← Category.assoc, Limits.pullback.lift_fst, Category.assoc]
    exact (congrArg (fun k ↦ E.proj ≫ k)
      (SheafOfModules.RingedSite.TrivSqZeroExt.fst_comp_inl
        (commStructureSheaf X) ((toCommModules X).obj 𝒢))).trans (Category.comp_id _)
  letI := E.proj_locallySurjective
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac
    (smallEtaleTopology X) (congrArg (fun k ↦ k.hom) h)

/-- The quotient of the coefficient pushout by the kernel of its projection is isomorphic
 to the structure sheaf. -/
def pushout_quotient_isIso (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    IsIso (KernelIdeal.quotientComparison (pushout_toOX φ E)) :=
  @KernelIdeal.quotientComparison_isIso _ _ _ _ _ _ _ (pushout_toOX φ E)
    (smallEtaleTopology_wEqualsLocallyBijective_commRingCat X)
    (isLocallySurjective_pushout_toOX φ E)

/-- The projection of the algebra pushout onto 𝒪_X is a square-zero extension. -/
theorem isSquareZero_pushout_toOX (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    KernelIdeal.IsSquareZero (pushout_toOX φ E) := by
  have product_zero (U : (smallEtaleSite X)ᵒᵖ)
      (a b : (pushoutProduct φ E).obj.obj U)
      (ha : (pushoutProduct_toOX φ E).hom.app U a = 0)
      (hb : (pushoutProduct_toOX φ E).hom.app U b = 0) : a * b = 0 := by
    have ha₁ : ((pushoutProduct_fst φ E).hom.app U a).1 = 0 := ha
    have hb₁ : ((pushoutProduct_fst φ E).hom.app U b).1 = 0 := hb
    apply pullbackSection_ext _ _ U
    · change (pushoutProduct_fst φ E).hom.app U (a * b) =
        (pushoutProduct_fst φ E).hom.app U 0
      rw [map_mul, map_zero]
      apply Prod.ext
      · change ((pushoutProduct_fst φ E).hom.app U a).1 *
          ((pushoutProduct_fst φ E).hom.app U b).1 = 0
        rw [ha₁, zero_mul]
      · change ((pushoutProduct_fst φ E).hom.app U a).1 •
          ((pushoutProduct_fst φ E).hom.app U b).2 +
          MulOpposite.op ((pushoutProduct_fst φ E).hom.app U b).1 •
            ((pushoutProduct_fst φ E).hom.app U a).2 = 0
        rw [ha₁, hb₁, MulOpposite.op_zero, zero_smul, zero_smul, add_zero]
    · change (pushoutProduct_snd φ E).hom.app U (a * b) =
        (pushoutProduct_snd φ E).hom.app U 0
      rw [map_mul, map_zero]
      have hcomm (r : (pushoutProduct φ E).obj.obj U) :
          E.proj.hom.app U ((pushoutProduct_snd φ E).hom.app U r) =
            (pushoutProduct_toOX φ E).hom.app U r :=
        congrArg (fun k : pushoutProduct φ E ⟶ commStructureSheaf X ↦ k.hom.app U r)
          Limits.pullback.condition.symm
      have ha₂ : (pushoutProduct_snd φ E).hom.app U a ∈ KernelIdeal.sectionIdeal E.proj U :=
        (hcomm a).trans ha
      have hb₂ : (pushoutProduct_snd φ E).hom.app U b ∈ KernelIdeal.sectionIdeal E.proj U :=
        (hcomm b).trans hb
      have hm := Ideal.mul_mem_mul ha₂ hb₂
      rw [← pow_two, E.proj_squareZero U] at hm
      exact hm
  let p : pushoutProduct φ E ⟶ pushoutSheaf φ E :=
    IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E)
  letI : Presheaf.IsLocallySurjective (smallEtaleTopology X)
      (IdealSheaf.Quotient.presheafProjection.{u + 1, u, u} (pushoutAntidiagonal φ E)) :=
    Presheaf.isLocallySurjective_of_surjective (smallEtaleTopology X) _
      (fun _ q ↦ Ideal.Quotient.mk_surjective q)
  haveI : Sheaf.IsLocallySurjective p := by
    change Presheaf.IsLocallySurjective (smallEtaleTopology X)
      (IdealSheaf.Quotient.presheafProjection.{u + 1, u, u} (pushoutAntidiagonal φ E) ≫
        CategoryTheory.toSheafify (smallEtaleTopology X)
          (IdealSheaf.Quotient.presheaf.{u + 1, u, u} (pushoutAntidiagonal φ E)))
    infer_instance
  have hp : p ≫ pushout_toOX φ E = pushoutProduct_toOX φ E :=
    IdealSheaf.Quotient.projection_comp_lift.{u + 1, u, u}
      (pushoutAntidiagonal φ E) (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E)
  have hQ := (isSheaf_iff_isSheaf_of_type (smallEtaleTopology X)
    ((pushoutSheaf φ E).obj ⋙ forget CommRingCat.{u})).mp
      ((sheafCompose (smallEtaleTopology X) (forget CommRingCat.{u})).obj
        (pushoutSheaf φ E)).property
  intro U
  rw [pow_two]
  refine le_antisymm (Ideal.mul_le.mpr ?_) bot_le
  intro x hx y hy
  change (pushout_toOX φ E).hom.app U x = 0 at hx
  change (pushout_toOX φ E).hom.app U y = 0 at hy
  change x * y = 0
  apply (hQ.isSeparated _ ((smallEtaleTopology X).intersection_covering
    (Presheaf.imageSieve_mem (smallEtaleTopology X) p.hom x)
    (Presheaf.imageSieve_mem (smallEtaleTopology X) p.hom y))).ext
  rintro V g ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have lift_mem (z : (pushoutSheaf φ E).obj.obj U)
      (hz : (pushout_toOX φ E).hom.app U z = 0)
      (r : (pushoutProduct φ E).obj.obj (op V))
      (hr : p.hom.app (op V) r = (pushoutSheaf φ E).obj.map g.op z) :
      (pushoutProduct_toOX φ E).hom.app (op V) r = 0 := by
    calc
      _ = (pushout_toOX φ E).hom.app (op V) (p.hom.app (op V) r) :=
        (congrArg (fun k : pushoutProduct φ E ⟶ commStructureSheaf X ↦
          k.hom.app (op V) r) hp).symm
      _ = (pushout_toOX φ E).hom.app (op V) ((pushoutSheaf φ E).obj.map g.op z) :=
        congrArg _ hr
      _ = (commStructureSheaf X).obj.map g.op ((pushout_toOX φ E).hom.app U z) :=
        NatTrans.naturality_apply (pushout_toOX φ E).hom g.op z
      _ = 0 := by rw [hz]; exact map_zero _
  change (pushoutSheaf φ E).obj.map g.op (x * y) =
    (pushoutSheaf φ E).obj.map g.op 0
  rw [map_mul, map_zero, ← ha, ← hb, ← map_mul,
    product_zero (op V) a b (lift_mem x hx a ha) (lift_mem y hy b hb), map_zero]

private theorem pushout_inrSection_mem_kernel (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (n : ((toCommModules X).obj 𝒢).val.obj U) :
    pushout_inrSection φ E U n ∈ KernelIdeal.sectionIdeal (pushout_toOX φ E) U := by
  change (IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E) ≫
    IdealSheaf.Quotient.lift (pushoutAntidiagonal φ E)
      (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E)).hom.app U _ = 0
  rw [IdealSheaf.Quotient.projection_comp_lift.{u + 1, u, u}
    (pushoutAntidiagonal φ E) (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E)]
  change (fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)).hom.app U
    ((pushoutProduct_fst φ E).hom.app U
      (pullbackSectionMk _ _ U _ _ _)) = 0
  exact congrArg
    ((fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)).hom.app U)
    (pullbackSectionMk_fst (fst.{u + 1, u, u} (commStructureSheaf X)
      ((toCommModules X).obj 𝒢)) E.proj U _ _ _)

/-- The kernel section of the algebra pushout corresponding to a coefficient of 𝒢. -/
private def kernelIso_pushout_invApp (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (n : ((toCommModules X).obj 𝒢).val.obj U) :
    ((isSquareZero_pushout_toOX φ E).targetModule
        (pushout_quotient_isIso φ E)).val.obj U :=
  ((isSquareZero_pushout_toOX φ E).targetModuleForgetIso
        (pushout_quotient_isIso φ E)).inv.hom.app U
    ((KernelIdeal.sectionsIso.{u + 1, u, u} (pushout_toOX φ E) U).inv
      ⟨pushout_inrSection φ E U n, pushout_inrSection_mem_kernel φ E U n⟩)

private theorem kernelIso_pushout_invApp_coe (φ : ℱ ⟶ 𝒢)
    (E : SquareZeroAlgebraExtension f ℱ) (U : (smallEtaleSite X)ᵒᵖ)
    (n : ((toCommModules X).obj 𝒢).val.obj U) :
    KernelIdeal.ιApp (pushout_toOX φ E) U
      (((isSquareZero_pushout_toOX φ E).targetModuleForgetIso
        (pushout_quotient_isIso φ E)).hom.hom.app U
          (kernelIso_pushout_invApp φ E U n)) = pushout_inrSection φ E U n := by
  let e := (isSquareZero_pushout_toOX φ E).targetModuleForgetIso
    (pushout_quotient_isIso φ E)
  have he (z : (KernelIdeal.sheaf (pushout_toOX φ E)).val.obj U) :
      e.hom.hom.app U (e.inv.hom.app U z) = z :=
    congrArg (fun k ↦ k.hom.app U z) e.inv_hom_id
  change KernelIdeal.ιApp (pushout_toOX φ E) U
    (e.hom.hom.app U (e.inv.hom.app U _)) = _
  rw [he]
  exact (KernelIdeal.sectionsIso_hom_coe (pushout_toOX φ E) U _).symm.trans
    (congrArg Subtype.val
      (CategoryTheory.Iso.inv_hom_id_apply (KernelIdeal.sectionsIso (pushout_toOX φ E) U) _))

/-- The sectionwise lift of `pushoutProduct_toOX` through the antidiagonal quotient. -/
private abbrev pushout_sectionLift (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    IdealSheaf.Quotient.sections.{u + 1, u, u} (pushoutAntidiagonal φ E) U ⟶
      (commStructureSheaf X).obj.obj U :=
  IdealSheaf.Quotient.sectionLift.{u + 1, u, u} (pushoutAntidiagonal φ E)
    (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E) U

/-- `pushout_sectionLift` is the sectionwise antidiagonal quotient eliminator. -/
private theorem pushout_sectionLift_eq (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    pushout_sectionLift φ E U =
      IdealSheaf.Quotient.sectionLift.{u + 1, u, u} (pushoutAntidiagonal φ E)
        (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E) U :=
  rfl

/-- A presheaf class already in the kernel of `pushout_sectionLift`. -/
private abbrev pushout_presheafKernelSection (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) :=
  RingHom.ker (pushout_sectionLift φ E U).hom

/-- Membership in `pushout_presheafKernelSection` is vanishing of `pushout_sectionLift`. -/
private theorem mem_pushout_presheafKernelSection (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ)
    (q : IdealSheaf.Quotient.sections.{u + 1, u, u} (pushoutAntidiagonal φ E) U) :
    q ∈ pushout_presheafKernelSection φ E U ↔ pushout_sectionLift φ E U q = 0 :=
  Iff.rfl

/-- On a kernel class of `sectionLift`, `toOX (Quotient.out q) = 0`. -/
private theorem pushout_toOX_out_eq_zero (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (q : pushout_presheafKernelSection φ E U) :
    (pushoutProduct_toOX φ E).hom.app U (Quotient.out q.1) = 0 :=
  (congrArg (fun x ↦ pushout_sectionLift φ E U x) (Quotient.out_eq q.1)).trans q.2

/-- The 𝒢-component of a presheaf class already in the kernel of `sectionLift`:
`snd(fst r) + φ(kernel of snd r)` on a `Quotient.out` representative. -/
private def kernelIso_pushout_presheafHomApp (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (q : pushout_presheafKernelSection φ E U) :
    ((toCommModules X).obj 𝒢).val.obj U :=
  let r := Quotient.out q.1
  let hr := pushout_toOX_out_eq_zero φ E U q
  let hsnd :
      (pushoutProduct_snd φ E).hom.app U r ∈ RingHom.ker (E.proj.hom.app U).hom :=
    RingHom.mem_ker.mpr
      ((congrArg (fun ψ : pushoutProduct φ E ⟶ commStructureSheaf X => ψ.hom.app U r)
          (Limits.pullback.condition :
            pushoutProduct_fst φ E ≫
                fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) =
              pushoutProduct_snd φ E ≫ E.proj)).symm.trans hr)
  snd.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)
      ((pushoutProduct_fst φ E).hom.app U r) +
    ((toCommModules X).map φ).val.app U
      ((E.kernelIso.hom).val.app U
        ((E.proj_squareZero.targetModuleForgetIso E.proj_quotient_isIso).inv.hom.app U
          ((KernelIdeal.sectionsIso E.proj U).inv
            ⟨(pushoutProduct_snd φ E).hom.app U r, hsnd⟩)))

/-- `kernelIso_pushout_presheafHomApp` is `snd(fst r) + φ(kernel of snd r)`. -/
private theorem kernelIso_pushout_presheafHomApp_spec (φ : ℱ ⟶ 𝒢)
    (E : SquareZeroAlgebraExtension f ℱ) (U : (smallEtaleSite X)ᵒᵖ)
    (q : pushout_presheafKernelSection φ E U) :
    kernelIso_pushout_presheafHomApp φ E U q =
      (let r := Quotient.out q.1
      let hr := pushout_toOX_out_eq_zero φ E U q
      let hsnd :
          (pushoutProduct_snd φ E).hom.app U r ∈ RingHom.ker (E.proj.hom.app U).hom :=
        RingHom.mem_ker.mpr
          ((congrArg (fun ψ : pushoutProduct φ E ⟶ commStructureSheaf X => ψ.hom.app U r)
              (Limits.pullback.condition :
                pushoutProduct_fst φ E ≫
                    fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) =
                  pushoutProduct_snd φ E ≫ E.proj)).symm.trans hr)
      snd.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)
          ((pushoutProduct_fst φ E).hom.app U r) +
        ((toCommModules X).map φ).val.app U
          ((E.kernelIso.hom).val.app U
            ((E.proj_squareZero.targetModuleForgetIso E.proj_quotient_isIso).inv.hom.app U
              ((KernelIdeal.sectionsIso E.proj U).inv
                ⟨(pushoutProduct_snd φ E).hom.app U r, hsnd⟩)))) :=
  rfl

private theorem pushout_presheafKernel_laws (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    ∀ {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V) (q : (pushout_presheafKernelSection φ E U)),
      IdealSheaf.Quotient.restriction.{u + 1, u, u} (pushoutAntidiagonal φ E) g q.1 ∈ pushout_presheafKernelSection φ E V := by
  intro U V g q
  change pushout_sectionLift φ E V
    (IdealSheaf.Quotient.restriction (pushoutAntidiagonal φ E) g q.1) = 0
  calc
    _ = (commStructureSheaf X).obj.map g (pushout_sectionLift φ E U q.1) :=
      congrArg (fun k ↦ k q.1)
        (IdealSheaf.Quotient.sectionLift_naturality (pushoutAntidiagonal φ E)
          (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E) g)
    _ = 0 := by rw [q.2]; exact map_zero _

private def pushout_presheafKernel (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (smallEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (pushout_presheafKernelSection φ E U)
  map {U V} g := AddCommGrpCat.ofHom <|
    AddMonoidHom.mk'
      (fun q ↦ ⟨IdealSheaf.Quotient.restriction.{u + 1, u, u} (pushoutAntidiagonal φ E) g q.1, pushout_presheafKernel_laws φ E g q⟩)
      (by intro x y; apply Subtype.ext; exact map_add (IdealSheaf.Quotient.restriction.{u + 1, u, u} (pushoutAntidiagonal φ E) g).hom _ _)
  map_id U := by
    ext q
    exact congrArg (fun h ↦ h q.1) (IdealSheaf.Quotient.restriction_id (pushoutAntidiagonal φ E) U)
  map_comp g h := by
    ext q
    exact congrArg (fun k ↦ k q.1) (IdealSheaf.Quotient.restriction_comp (pushoutAntidiagonal φ E) g h)

/-- `pushout_presheafKernel` is objectwise the kernel of `pushout_sectionLift`. -/
private theorem pushout_presheafKernel_obj (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) :
    (pushout_presheafKernel φ E).obj U =
      AddCommGrpCat.of (pushout_presheafKernelSection φ E U) :=
  rfl

private theorem pushout_presheafKernelHom_laws (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (∀ U (x y : (pushout_presheafKernel φ E).obj U),
      kernelIso_pushout_presheafHomApp φ E U (x + y) =
        kernelIso_pushout_presheafHomApp φ E U x + kernelIso_pushout_presheafHomApp φ E U y) ∧
    (∀ {U V} (g : U ⟶ V) (x : (pushout_presheafKernel φ E).obj U),
      kernelIso_pushout_presheafHomApp φ E V ((pushout_presheafKernel φ E).map g x) =
        (((SheafOfModules.toSheaf
      (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))).obj
    ((toCommModules X).obj 𝒢)).obj).map g (kernelIso_pushout_presheafHomApp φ E U x)) := by
  sorry

private def pushout_presheafKernelHom (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    pushout_presheafKernel φ E ⟶ ((SheafOfModules.toSheaf
      (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))).obj
    ((toCommModules X).obj 𝒢)).obj where
  app U := AddCommGrpCat.ofHom <|
    AddMonoidHom.mk' (kernelIso_pushout_presheafHomApp φ E U)
      ((pushout_presheafKernelHom_laws φ E).1 U)
  naturality {U V} g := by
    ext x
    exact (pushout_presheafKernelHom_laws φ E).2 g x

/-- `pushout_presheafKernelHom` is `kernelIso_pushout_presheafHomApp` on each object. -/
private theorem pushout_presheafKernelHom_app (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (q : pushout_presheafKernelSection φ E U) :
    (pushout_presheafKernelHom φ E).app U q =
      kernelIso_pushout_presheafHomApp φ E U q :=
  rfl

/-- The sheafification unit sends a kernel class of `sectionLift` into the kernel of
`pushout_toOX`. -/
private theorem pushout_toSheafify_mem_ker (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (q : pushout_presheafKernelSection φ E U) :
    (CategoryTheory.toSheafify (smallEtaleTopology X)
        (IdealSheaf.Quotient.presheaf.{u + 1, u, u} (pushoutAntidiagonal φ E))).app U q.1 ∈
      KernelIdeal.sectionIdeal (pushout_toOX φ E) U :=
  by
    change (pushout_toOX φ E).hom.app U
      ((CategoryTheory.toSheafify (smallEtaleTopology X)
        (IdealSheaf.Quotient.presheaf.{u + 1, u, u}
          (pushoutAntidiagonal φ E))).app U q.1) = 0
    calc
      _ = pushout_sectionLift φ E U q.1 :=
        congrArg (fun k ↦ k.app U q.1)
          (CategoryTheory.toSheafify_sheafifyLift (smallEtaleTopology X)
            (IdealSheaf.Quotient.presheafLift.{u + 1, u, u} (pushoutAntidiagonal φ E)
              (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E))
            (commStructureSheaf X).property)
      _ = 0 := q.2

private def pushout_presheafKernelιApp (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) (U : (smallEtaleSite X)ᵒᵖ)
    (q : (pushout_presheafKernel φ E).obj U) : (((SheafOfModules.toSheaf
      (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (pushoutSheaf φ E))).obj
    (KernelIdeal.sheaf.{u + 1, u, u} (pushout_toOX φ E))).obj).obj U :=
  (KernelIdeal.sectionsIso.{u + 1, u, u} (pushout_toOX φ E) U).inv
            ⟨(CategoryTheory.toSheafify (smallEtaleTopology X)
                (IdealSheaf.Quotient.presheaf.{u + 1, u, u} (pushoutAntidiagonal φ E))).app U q.1,
              pushout_toSheafify_mem_ker φ E U q⟩

private theorem pushout_presheafKernelιApp_coe (φ : ℱ ⟶ 𝒢)
    (E : SquareZeroAlgebraExtension f ℱ) (U : (smallEtaleSite X)ᵒᵖ)
    (q : pushout_presheafKernelSection φ E U) :
    KernelIdeal.ιApp (pushout_toOX φ E) U (pushout_presheafKernelιApp φ E U q) =
      (CategoryTheory.toSheafify (smallEtaleTopology X)
        (IdealSheaf.Quotient.presheaf.{u + 1, u, u}
          (pushoutAntidiagonal φ E))).app U q.1 := by
  exact (KernelIdeal.sectionsIso_hom_coe (pushout_toOX φ E) U
    (pushout_presheafKernelιApp φ E U q)).symm.trans
      (congrArg Subtype.val
        (CategoryTheory.Iso.inv_hom_id_apply
          (KernelIdeal.sectionsIso (pushout_toOX φ E) U) _))

private theorem pushout_presheafKernelι_laws (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (∀ U (x y : (pushout_presheafKernel φ E).obj U),
      pushout_presheafKernelιApp φ E U (x + y) =
        pushout_presheafKernelιApp φ E U x + pushout_presheafKernelιApp φ E U y) ∧
    (∀ {U V} (g : U ⟶ V) (x : (pushout_presheafKernel φ E).obj U),
      pushout_presheafKernelιApp φ E V ((pushout_presheafKernel φ E).map g x) =
        (((SheafOfModules.toSheaf
      (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (pushoutSheaf φ E))).obj
    (KernelIdeal.sheaf.{u + 1, u, u} (pushout_toOX φ E))).obj).map g (pushout_presheafKernelιApp φ E U x)) := by
  let η := CategoryTheory.toSheafify (smallEtaleTopology X)
    (IdealSheaf.Quotient.presheaf.{u + 1, u, u} (pushoutAntidiagonal φ E))
  constructor
  · intro U x y
    apply KernelIdeal.ιApp_injective (pushout_toOX φ E) U
    calc
      _ = η.app U (x.1 + y.1) := pushout_presheafKernelιApp_coe φ E U (x + y)
      _ = η.app U x.1 + η.app U y.1 := map_add _ _ _
      _ = KernelIdeal.ιApp (pushout_toOX φ E) U (pushout_presheafKernelιApp φ E U x) +
          KernelIdeal.ιApp (pushout_toOX φ E) U (pushout_presheafKernelιApp φ E U y) :=
        congrArg₂ (· + ·) (pushout_presheafKernelιApp_coe φ E U x).symm
          (pushout_presheafKernelιApp_coe φ E U y).symm
      _ = _ := (map_add ((KernelIdeal.ι (pushout_toOX φ E)).val.app U).hom _ _).symm
  · intro U V g x
    apply KernelIdeal.ιApp_injective (pushout_toOX φ E) V
    calc
      _ = η.app V (IdealSheaf.Quotient.restriction (pushoutAntidiagonal φ E) g x.1) :=
        pushout_presheafKernelιApp_coe φ E V _
      _ = (pushoutSheaf φ E).obj.map g (η.app U x.1) :=
        NatTrans.naturality_apply η g x.1
      _ = (pushoutSheaf φ E).obj.map g
          (KernelIdeal.ιApp (pushout_toOX φ E) U (pushout_presheafKernelιApp φ E U x)) :=
        congrArg _ (pushout_presheafKernelιApp_coe φ E U x).symm
      _ = _ := (PresheafOfModules.naturality_apply
        (KernelIdeal.ι (pushout_toOX φ E)).val g (pushout_presheafKernelιApp φ E U x)).symm

private def pushout_presheafKernelι (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    pushout_presheafKernel φ E ⟶ ((SheafOfModules.toSheaf
      (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (pushoutSheaf φ E))).obj
    (KernelIdeal.sheaf.{u + 1, u, u} (pushout_toOX φ E))).obj where
  app U := AddCommGrpCat.ofHom <|
    AddMonoidHom.mk' (pushout_presheafKernelιApp φ E U)
      ((pushout_presheafKernelι_laws φ E).1 U)
  naturality {U V} g := by
    ext x
    exact (pushout_presheafKernelι_laws φ E).2 g x

/-- `pushout_presheafKernelι` sends a kernel class to the kernel-ideal preimage of its
`toSheafify` image. -/
private theorem pushout_presheafKernelι_app (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (q : pushout_presheafKernelSection φ E U) :
    (pushout_presheafKernelι φ E).app U q =
      (KernelIdeal.sectionsIso.{u + 1, u, u} (pushout_toOX φ E) U).inv
        ⟨(CategoryTheory.toSheafify (smallEtaleTopology X)
            (IdealSheaf.Quotient.presheaf.{u + 1, u, u} (pushoutAntidiagonal φ E))).app U q.1,
          pushout_toSheafify_mem_ker φ E U q⟩ :=
  rfl

private theorem pushout_presheafKernelι_locallyBijective (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    Presheaf.IsLocallySurjective (smallEtaleTopology X)
      (Functor.whiskerRight (pushout_presheafKernelι φ E) (forget AddCommGrpCat.{u})) ∧
    Presheaf.IsLocallyInjective (smallEtaleTopology X)
      (Functor.whiskerRight (pushout_presheafKernelι φ E) (forget AddCommGrpCat.{u})) := by
  let η := CategoryTheory.toSheafify (smallEtaleTopology X)
    (IdealSheaf.Quotient.presheaf.{u + 1, u, u} (pushoutAntidiagonal φ E))
  have hη (U : (smallEtaleSite X)ᵒᵖ)
      (q : IdealSheaf.Quotient.sections.{u + 1, u, u} (pushoutAntidiagonal φ E) U) :
      (pushout_toOX φ E).hom.app U (η.app U q) = pushout_sectionLift φ E U q :=
    congrArg (fun k ↦ k.app U q)
      (CategoryTheory.toSheafify_sheafifyLift (smallEtaleTopology X)
        (IdealSheaf.Quotient.presheafLift.{u + 1, u, u} (pushoutAntidiagonal φ E)
          (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E))
        (commStructureSheaf X).property)
  constructor
  · constructor
    intro U x
    apply (smallEtaleTopology X).superset_covering ?_
      (Presheaf.imageSieve_mem (smallEtaleTopology X) η
        (KernelIdeal.ιApp (pushout_toOX φ E) (op U) x))
    intro V g hg
    obtain ⟨q, hq⟩ := hg
    have hqker : q ∈ pushout_presheafKernelSection φ E (op V) := by
      change pushout_sectionLift φ E (op V) q = 0
      calc
        _ = (pushout_toOX φ E).hom.app (op V) (η.app (op V) q) := (hη _ q).symm
        _ = (pushout_toOX φ E).hom.app (op V)
            ((pushoutSheaf φ E).obj.map g.op
              (KernelIdeal.ιApp (pushout_toOX φ E) (op U) x)) := congrArg _ hq
        _ = (commStructureSheaf X).obj.map g.op
            ((pushout_toOX φ E).hom.app (op U)
              (KernelIdeal.ιApp (pushout_toOX φ E) (op U) x)) :=
          NatTrans.naturality_apply (pushout_toOX φ E).hom g.op _
        _ = 0 := by
          rw [show (pushout_toOX φ E).hom.app (op U)
              (KernelIdeal.ιApp (pushout_toOX φ E) (op U) x) = 0 from
            KernelIdeal.ιApp_mem_sectionIdeal (pushout_toOX φ E) (op U) x]
          exact map_zero _
    refine ⟨⟨q, hqker⟩, ?_⟩
    apply KernelIdeal.ιApp_injective (pushout_toOX φ E) (op V)
    calc
      _ = η.app (op V) q := pushout_presheafKernelιApp_coe φ E (op V) ⟨q, hqker⟩
      _ = _ := hq
      _ = _ := (PresheafOfModules.naturality_apply
        (KernelIdeal.ι (pushout_toOX φ E)).val g.op x).symm
  · constructor
    intro U x y h
    have h' : η.app U x.1 = η.app U y.1 :=
      (pushout_presheafKernelιApp_coe φ E U x).symm.trans
        ((congrArg (KernelIdeal.ιApp (pushout_toOX φ E) U) h).trans
          (pushout_presheafKernelιApp_coe φ E U y))
    apply (smallEtaleTopology X).superset_covering ?_
      (Presheaf.equalizerSieve_mem (smallEtaleTopology X) η x.1 y.1 h')
    intro V g hg
    exact Subtype.ext hg

/-- The 𝒢-component of a genuine kernel class of the sheafified antidiagonal quotient. -/
private def kernelIso_pushout_homApp (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ)
    (x : ((isSquareZero_pushout_toOX φ E).targetModule
        (pushout_quotient_isIso φ E)).val.obj U) :
    ((toCommModules X).obj 𝒢).val.obj U :=
  let y :=
    ((isSquareZero_pushout_toOX φ E).targetModuleForgetIso
        (pushout_quotient_isIso φ E)).hom.hom.app U x
  Presheaf.LocalIsoDescent.app (smallEtaleTopology X)
    (Functor.whiskerRight (pushout_presheafKernelι φ E) (forget AddCommGrpCat.{u}))
    (Functor.whiskerRight (pushout_presheafKernelHom φ E) (forget AddCommGrpCat.{u}))
    (hηs := (pushout_presheafKernelι_locallyBijective φ E).1)
    (hηi := (pushout_presheafKernelι_locallyBijective φ E).2)
    ((sheafCompose (smallEtaleTopology X) (forget AddCommGrpCat.{u})).obj
      ((SheafOfModules.toSheaf
        (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))).obj
          ((toCommModules X).obj 𝒢))).property y

private theorem kernelIso_pushout_hom_laws (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (∀ U (x y : ((isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)).val.obj U), kernelIso_pushout_homApp φ E U (x + y) = kernelIso_pushout_homApp φ E U x + kernelIso_pushout_homApp φ E U y) ∧
    (∀ {U V} (g : U ⟶ V) (x : ((isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)).val.obj U),
      kernelIso_pushout_homApp φ E V (((isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)).val.map g x) = ((toCommModules X).obj 𝒢).val.map g (kernelIso_pushout_homApp φ E U x)) ∧
    (∀ U (r : (commStructureSheaf X).obj.obj U) (x : ((isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)).val.obj U),
      kernelIso_pushout_homApp φ E U (r • x) = r • kernelIso_pushout_homApp φ E U x) := by
  sorry

private def kernelIso_pushout_hom (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) : ((isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)) ⟶ ((toCommModules X).obj 𝒢) where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (kernelIso_pushout_homApp φ E U)
        ((kernelIso_pushout_hom_laws φ E).1 U)
      naturality {U V} g := by
        ext x
        exact (kernelIso_pushout_hom_laws φ E).2.1 g x }
    (fun U r x ↦ (kernelIso_pushout_hom_laws φ E).2.2 U r x)

private theorem kernelIso_pushout_inv_laws (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (∀ U (x y : ((toCommModules X).obj 𝒢).val.obj U), kernelIso_pushout_invApp φ E U (x + y) = kernelIso_pushout_invApp φ E U x + kernelIso_pushout_invApp φ E U y) ∧
    (∀ {U V} (g : U ⟶ V) (x : ((toCommModules X).obj 𝒢).val.obj U),
      kernelIso_pushout_invApp φ E V (((toCommModules X).obj 𝒢).val.map g x) = ((isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)).val.map g (kernelIso_pushout_invApp φ E U x)) ∧
    (∀ U (r : (commStructureSheaf X).obj.obj U) (x : ((toCommModules X).obj 𝒢).val.obj U),
      kernelIso_pushout_invApp φ E U (r • x) = r • kernelIso_pushout_invApp φ E U x) := by
  let K := (isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)
  let e := (isSquareZero_pushout_toOX φ E).targetModuleForgetIso
    (pushout_quotient_isIso φ E)
  let κ := e.hom ≫ (SheafOfModules.toSheaf
    (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (pushoutSheaf φ E))).map
      (KernelIdeal.ι (pushout_toOX φ E))
  have hinj (U : (smallEtaleSite X)ᵒᵖ) : Function.Injective (κ.hom.app U) := by
    intro x y h
    have h' := KernelIdeal.ιApp_injective (pushout_toOX φ E) U h
    have h'' := congrArg (e.inv.hom.app U) h'
    exact (congrArg (fun k ↦ k.hom.app U x) e.hom_inv_id).symm.trans
      (h''.trans (congrArg (fun k ↦ k.hom.app U y) e.hom_inv_id))
  have hκ (U : (smallEtaleSite X)ᵒᵖ) (n : ((toCommModules X).obj 𝒢).val.obj U) :
      κ.hom.app U (kernelIso_pushout_invApp φ E U n) = pushout_inrSection φ E U n :=
    kernelIso_pushout_invApp_coe φ E U n
  have hκnat {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V) (z : K.val.obj U) :
      κ.hom.app V (K.val.map g z) = (pushoutSheaf φ E).obj.map g (κ.hom.app U z) :=
    NatTrans.naturality_apply κ.hom g z
  have hadd (U : (smallEtaleSite X)ᵒᵖ) (x y : ((toCommModules X).obj 𝒢).val.obj U) :
      kernelIso_pushout_invApp φ E U (x + y) =
        kernelIso_pushout_invApp φ E U x + kernelIso_pushout_invApp φ E U y := by
    apply hinj U
    rw [map_add, hκ, hκ, hκ]
    exact pushout_inrSection_add φ E U x y
  have hnat {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V)
      (x : ((toCommModules X).obj 𝒢).val.obj U) :
      kernelIso_pushout_invApp φ E V (((toCommModules X).obj 𝒢).val.map g x) =
        K.val.map g (kernelIso_pushout_invApp φ E U x) := by
    apply hinj V
    rw [hκnat, hκ, hκ]
    exact pushout_inrSection_natural φ E g x
  refine ⟨hadd, hnat, ?_⟩
  intro U r x
  apply hinj U
  have hQ := (isSheaf_iff_isSheaf_of_type (smallEtaleTopology X)
    ((pushoutSheaf φ E).obj ⋙ forget CommRingCat.{u})).mp
      ((sheafCompose (smallEtaleTopology X) (forget CommRingCat.{u})).obj
        (pushoutSheaf φ E)).property
  letI := E.proj_locallySurjective
  apply (hQ.isSeparated _ (Presheaf.imageSieve_mem (smallEtaleTopology X) E.proj.hom r)).ext
  rintro V g ⟨b, hb⟩
  change (pushoutSheaf φ E).obj.map g.op (κ.hom.app U _) =
    (pushoutSheaf φ E).obj.map g.op (κ.hom.app U _)
  rw [← hκnat, ← hκnat]
  change κ.hom.app (op V) (K.val.map g.op (kernelIso_pushout_invApp φ E U (r • x))) =
    κ.hom.app (op V) (K.val.map g.op (r • kernelIso_pushout_invApp φ E U x))
  rw [← hnat, ((toCommModules X).obj 𝒢).val.map_smul, K.val.map_smul, ← hnat]
  change κ.hom.app (op V) (kernelIso_pushout_invApp φ E (op V)
      ((commStructureSheaf X).obj.map g.op r • ((toCommModules X).obj 𝒢).val.map g.op x)) =
    κ.hom.app (op V) ((commStructureSheaf X).obj.map g.op r •
      kernelIso_pushout_invApp φ E (op V) (((toCommModules X).obj 𝒢).val.map g.op x))
  rw [← hb]
  let n := ((toCommModules X).obj 𝒢).val.map g.op x
  let a : (pushoutProduct φ E).obj.obj (op V) :=
    pullbackSectionMk (fst.{u + 1, u, u} (commStructureSheaf X)
      ((toCommModules X).obj 𝒢)) E.proj (op V)
      ((inl.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)).hom.app (op V)
        (E.proj.hom.app (op V) b)) b rfl
  have ha : (pushoutProduct_toOX φ E).hom.app (op V) a = E.proj.hom.app (op V) b :=
    congrArg ((fst.{u + 1, u, u} (commStructureSheaf X)
      ((toCommModules X).obj 𝒢)).hom.app (op V)) (pullbackSectionMk_fst _ _ _ _ _ _)
  let p : pushoutProduct φ E ⟶ pushoutSheaf φ E :=
    IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E)
  have hp : (pushout_toOX φ E).hom.app (op V) (p.hom.app (op V) a) =
      E.proj.hom.app (op V) b :=
    (congrArg (fun k ↦ k.hom.app (op V) a)
      (IdealSheaf.Quotient.projection_comp_lift.{u + 1, u, u}
        (pushoutAntidiagonal φ E) (pushoutProduct_toOX φ E)
          (pushoutAntidiagonal_le_ker φ E))).trans ha
  change κ.hom.app (op V) (kernelIso_pushout_invApp φ E (op V) (E.proj.hom.app (op V) b • n)) =
    κ.hom.app (op V) (E.proj.hom.app (op V) b • kernelIso_pushout_invApp φ E (op V) n)
  rw [hκ, ← hp]
  let z := kernelIso_pushout_invApp φ E (op V) n
  have he : e.inv.hom.app (op V) (e.hom.hom.app (op V) z) = z :=
    congrArg (fun k ↦ k.hom.app (op V) z) e.hom_inv_id
  have hs := (isSquareZero_pushout_toOX φ E).targetModule_smul_projection
    (pushout_quotient_isIso φ E) (op V) (p.hom.app (op V) a) (e.hom.hom.app (op V) z)
  rw [he] at hs
  change _ = KernelIdeal.ιApp (pushout_toOX φ E) (op V)
    (e.hom.hom.app (op V) ((pushout_toOX φ E).hom.app (op V) (p.hom.app (op V) a) • z))
  refine Eq.trans ?_ (congrArg (KernelIdeal.ιApp (pushout_toOX φ E) (op V)) hs).symm
  have hι := ((KernelIdeal.ι (pushout_toOX φ E)).val.app (op V)).hom.map_smul
    (show (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (pushoutSheaf φ E)).obj.obj (op V)
      from p.hom.app (op V) a)
    (show (KernelIdeal.sheaf (pushout_toOX φ E)).val.obj (op V) from e.hom.hom.app (op V) z)
  refine Eq.trans ?_ hι.symm
  change _ = @Mul.mul ((pushoutSheaf φ E).obj.obj (op V)) inferInstance
    (p.hom.app (op V) a) (κ.hom.app (op V) z)
  rw [show κ.hom.app (op V) z = pushout_inrSection φ E (op V) n from hκ _ n]
  rw [hp, ← ha]
  exact pushout_inrSection_mul φ E (op V) a n

private def kernelIso_pushout_inv (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) : ((toCommModules X).obj 𝒢) ⟶ ((isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)) where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (kernelIso_pushout_invApp φ E U)
        ((kernelIso_pushout_inv_laws φ E).1 U)
      naturality {U V} g := by
        ext x
        exact (kernelIso_pushout_inv_laws φ E).2.1 g x }
    (fun U r x ↦ (kernelIso_pushout_inv_laws φ E).2.2 U r x)

private theorem kernelIso_pushout_inverse_laws (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    kernelIso_pushout_hom φ E ≫ kernelIso_pushout_inv φ E = 𝟙 _ ∧
    kernelIso_pushout_inv φ E ≫ kernelIso_pushout_hom φ E = 𝟙 _ := by
  sorry

/-- The kernel of the coefficient pushout is identified with the target coefficient module. -/
def kernelIso_pushout (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) : ((isSquareZero_pushout_toOX φ E).targetModule (pushout_quotient_isIso φ E)) ≅ ((toCommModules X).obj 𝒢) where
  hom := kernelIso_pushout_hom φ E
  inv := kernelIso_pushout_inv φ E
  hom_inv_id := (kernelIso_pushout_inverse_laws φ E).1
  inv_hom_id := (kernelIso_pushout_inverse_laws φ E).2

/-- The forward kernel identification is `kernelIso_pushout_homApp` on sections. -/
theorem kernelIso_pushout_hom_app (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ)
    (x : ((isSquareZero_pushout_toOX φ E).targetModule
        (pushout_quotient_isIso φ E)).val.obj U) :
    (kernelIso_pushout φ E).hom.val.app U x = kernelIso_pushout_homApp φ E U x :=
  rfl

/-- The inverse kernel identification is `kernelIso_pushout_invApp` on sections. -/
theorem kernelIso_pushout_inv_app (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ)
    (U : (smallEtaleSite X)ᵒᵖ) (n : ((toCommModules X).obj 𝒢).val.obj U) :
    (kernelIso_pushout φ E).inv.val.app U n = kernelIso_pushout_invApp φ E U n :=
  rfl

/-- Pushout of `0 ⟶ ℱ ⟶ 𝒪' ⟶ 𝒪_X ⟶ 0` along φ, as a square-zero f⁻¹𝒪_B-algebra
extension of 𝒪_X by 𝒢. -/
def pushout (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    SquareZeroAlgebraExtension f 𝒢 where
  middle := pushoutSheaf φ E
  proj := pushout_toOX φ E
  structureMap := pushout_fromOB φ E
  proj_locallySurjective := isLocallySurjective_pushout_toOX φ E
  proj_squareZero := isSquareZero_pushout_toOX φ E
  proj_quotient_isIso := pushout_quotient_isIso φ E
  commutes := by
    let p := fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)
    let i := inl.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢)
    let a := commInverseImageStructureSheafMap f
    have hi : i ≫ p = 𝟙 _ :=
      SheafOfModules.RingedSite.TrivSqZeroExt.fst_comp_inl.{u + 1, u, u}
        (commStructureSheaf X) ((toCommModules X).obj 𝒢)
    have hc : (a ≫ i) ≫ p = E.structureMap ≫ E.proj :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun h ↦ a ≫ h) hi).trans
          ((Category.comp_id _).trans E.commutes.symm))
    let l : commInverseImageStructureSheaf f ⟶ pushoutProduct φ E :=
      Limits.pullback.lift (a ≫ i) E.structureMap hc
    have hl : l ≫ pushoutProduct_fst φ E = a ≫ i :=
      Limits.pullback.lift_fst _ _ _
    change (l ≫ IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E)) ≫
      IdealSheaf.Quotient.lift (pushoutAntidiagonal φ E)
        (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E) = a
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun h ↦ l ≫ h)
        (IdealSheaf.Quotient.projection_comp_lift (pushoutAntidiagonal φ E)
          (pushoutProduct_toOX φ E) (pushoutAntidiagonal_le_ker φ E))).trans
        ((Category.assoc l (pushoutProduct_fst φ E) p).symm.trans
          ((congrArg (fun h ↦ h ≫ p) hl).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (fun h ↦ a ≫ h) hi).trans (Category.comp_id _))))))
  kernelIso := kernelIso_pushout φ E

/-- The carrier of `pushout φ E` is the antidiagonal quotient of the fibre product. -/
theorem pushout_middle (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (pushout φ E).middle = pushoutSheaf φ E :=
  rfl

/-- The projection of `pushout φ E` is the quotient lift of the fibre-product map to 𝒪_X. -/
theorem pushout_proj (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (pushout φ E).proj = pushout_toOX φ E :=
  rfl

/-- The structure map of `pushout φ E` is the composite of the fibre-product lift from
f⁻¹𝒪_B with the quotient projection. -/
theorem pushout_structureMap (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (pushout φ E).structureMap = pushout_fromOB φ E :=
  rfl

/-- The kernel identification of `pushout φ E` is `kernelIso_pushout`. -/
theorem pushout_kernelIso (φ : ℱ ⟶ 𝒢) (E : SquareZeroAlgebraExtension f ℱ) :
    (pushout φ E).kernelIso = kernelIso_pushout φ E :=
  rfl

/-- The induced kernel map is the given ring map after the kernel inclusions. -/
private theorem pushout_kernelHom_coe {ℋ : X.Modules}
    {E₁ E₂ : SquareZeroAlgebraExtension f ℋ}
    (a : E₁.middle ⟶ E₂.middle) (h : a ≫ E₂.proj = E₁.proj)
    (U : (smallEtaleSite X)ᵒᵖ)
    (x : (E₁.proj_squareZero.targetModule E₁.proj_quotient_isIso).val.obj U) :
    KernelIdeal.ιApp E₂.proj U
      ((E₂.proj_squareZero.targetModuleForgetIso E₂.proj_quotient_isIso).hom.hom.app U
        ((kernelHom a h).val.app U x)) =
      a.hom.app U (KernelIdeal.ιApp E₁.proj U
        ((E₁.proj_squareZero.targetModuleForgetIso E₁.proj_quotient_isIso).hom.hom.app U x)) := by
  let e := E₂.proj_squareZero.targetModuleForgetIso E₂.proj_quotient_isIso
  have he (z : (KernelIdeal.sheaf E₂.proj).val.obj U) :
      e.hom.hom.app U (e.inv.hom.app U z) = z :=
    congrArg (fun k ↦ k.hom.app U z) e.inv_hom_id
  change KernelIdeal.ιApp E₂.proj U
    (e.hom.hom.app U (e.inv.hom.app U ((KernelIdeal.sectionsIso E₂.proj U).inv ⟨_, _⟩))) = _
  rw [he]
  exact (KernelIdeal.sectionsIso_hom_coe E₂.proj U _).symm.trans
    (congrArg Subtype.val
      (CategoryTheory.Iso.inv_hom_id_apply (KernelIdeal.sectionsIso E₂.proj U) _))

/-- A morphism of extensions preserves the specified inclusion of the coefficient. -/
private theorem pushout_kernelSection_map {E₁ E₂ : SquareZeroAlgebraExtension f ℱ}
    (α : Hom E₁ E₂) (U : (smallEtaleSite X)ᵒᵖ)
    (m : ((toCommModules X).obj ℱ).val.obj U) :
    α.hom.hom.app U (kernelSection E₁ U m) = kernelSection E₂ U m := by
  have hk : E₁.kernelIso.inv ≫ kernelHom α.hom α.comm_proj = E₂.kernelIso.inv := by
    apply (cancel_mono E₂.kernelIso.hom).mp
    rw [Category.assoc, α.induces_id, Iso.inv_hom_id, Iso.inv_hom_id]
  let e₂ := E₂.proj_squareZero.targetModuleForgetIso E₂.proj_quotient_isIso
  have hx := congrArg (fun k ↦ k.val.app U m) hk
  have he (z : (KernelIdeal.sheaf E₂.proj).val.obj U) :
      e₂.hom.hom.app U (e₂.inv.hom.app U z) = z :=
    congrArg (fun k ↦ k.hom.app U z) e₂.inv_hom_id
  have hx' := congrArg (fun z ↦ KernelIdeal.ιApp E₂.proj U (e₂.hom.hom.app U z)) hx
  change KernelIdeal.ιApp E₂.proj U
      (e₂.hom.hom.app U (e₂.inv.hom.app U
        ((KernelIdeal.sectionsIso E₂.proj U).inv ⟨_, _⟩))) = _ at hx'
  rw [he] at hx'
  exact ((KernelIdeal.sectionsIso_hom_coe E₂.proj U _).symm.trans
    (congrArg Subtype.val
      (CategoryTheory.Iso.inv_hom_id_apply (KernelIdeal.sectionsIso E₂.proj U) _))).symm.trans hx'

/-- The ring-sheaf map of fibre products induced by a morphism of extensions. -/
private def pushoutProduct_map (φ : ℱ ⟶ 𝒢) {E₁ E₂ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂) :
    pushoutProduct φ E₁ ⟶ pushoutProduct φ E₂ :=
  Limits.pullback.lift (pushoutProduct_fst φ E₁)
    (pushoutProduct_snd φ E₁ ≫ α.hom) (by
      rw [Category.assoc, α.comm_proj]
      exact Limits.pullback.condition)

private theorem pushout_map_annihilates (φ : ℱ ⟶ 𝒢)
    {E₁ E₂ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂) :
    pushoutAntidiagonal φ E₁ ≤ KernelIdeal.subobject
      (pushoutProduct_map φ α ≫ IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E₂)) := by
  have hmap (U : (smallEtaleSite X)ᵒᵖ)
      (m : ((toCommModules X).obj ℱ).val.obj U) :
      (pushoutProduct_map φ α).hom.app U (pushoutAntidiagonalSection φ E₁ U m) =
        pushoutAntidiagonalSection φ E₂ U m := by
    apply pullbackSection_ext _ _ U
    · change ((pushoutProduct_map φ α ≫ pushoutProduct_fst φ E₂).hom.app U) _ = _
      rw [show pushoutProduct_map φ α ≫ pushoutProduct_fst φ E₂ =
        pushoutProduct_fst φ E₁ from Limits.pullback.lift_fst _ _ _]
      exact (pullbackSectionMk_fst _ _ _ _ _ _).trans
        (pullbackSectionMk_fst _ _ _ _ _ _).symm
    · change ((pushoutProduct_map φ α ≫ pushoutProduct_snd φ E₂).hom.app U) _ = _
      rw [show pushoutProduct_map φ α ≫ pushoutProduct_snd φ E₂ =
        pushoutProduct_snd φ E₁ ≫ α.hom from Limits.pullback.lift_snd _ _ _]
      change α.hom.hom.app U ((pushoutProduct_snd φ E₁).hom.app U _) = _
      rw [show (pushoutProduct_snd φ E₁).hom.app U
          (pushoutAntidiagonalSection φ E₁ U m) = -kernelSection E₁ U m from
        pullbackSectionMk_snd _ _ _ _ _ _, map_neg, pushout_kernelSection_map]
      exact (pullbackSectionMk_snd _ _ _ _ _ _).symm
  have hz : pushoutAntidiagonalHom φ E₁ ≫ KernelIdeal.map
      (pushoutProduct_map φ α ≫ IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂)) = 0 := by
    apply SheafOfModules.hom_ext
    ext U m
    change (IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂)).hom.app U
      ((pushoutProduct_map φ α).hom.app U (pushoutAntidiagonalSection φ E₁ U m)) = 0
    rw [hmap]
    change (CategoryTheory.toSheafify (smallEtaleTopology X)
      (IdealSheaf.Quotient.presheaf.{u + 1, u, u} (pushoutAntidiagonal φ E₂))).app U
        (Ideal.Quotient.mk _ (pushoutAntidiagonalSection φ E₂ U m)) = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ?_, map_zero]
    apply (IdealSheaf.mem_sections (pushoutAntidiagonal φ E₂) U _).mpr
    refine ⟨(factorThruImageSubobject (pushoutAntidiagonalHom φ E₂)).val.app U m, ?_⟩
    exact congrArg (fun k ↦ k.val.app U m)
      (imageSubobject_arrow_comp (pushoutAntidiagonalHom φ E₂))
  exact imageSubobject_le (pushoutAntidiagonalHom φ E₁)
    (factorThruKernelSubobject _ _ hz) (by simp)

/-- The ring-sheaf map of algebra pushouts induced by a morphism of extensions. -/
private def pushout_map (φ : ℱ ⟶ 𝒢) {E₁ E₂ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂) :
    pushoutSheaf φ E₁ ⟶ pushoutSheaf φ E₂ :=
  IdealSheaf.Quotient.lift.{u + 1, u, u} (pushoutAntidiagonal φ E₁)
    (pushoutProduct_map φ α ≫ IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E₂))
    (pushout_map_annihilates φ α)

private theorem pushout_map_inrSection (φ : ℱ ⟶ 𝒢)
    {E₁ E₂ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂)
    (U : (smallEtaleSite X)ᵒᵖ) (n : ((toCommModules X).obj 𝒢).val.obj U) :
    (pushout_map φ α).hom.app U (pushout_inrSection φ E₁ U n) =
      pushout_inrSection φ E₂ U n := by
  have hmap : (pushoutProduct_map φ α).hom.app U
      (pullbackSectionMk (fst.{u + 1, u, u} (commStructureSheaf X)
        ((toCommModules X).obj 𝒢)) E₁.proj U (inr.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) n) 0
          (by exact (map_zero (E₁.proj.hom.app U).hom).symm)) =
      pullbackSectionMk (fst.{u + 1, u, u} (commStructureSheaf X)
        ((toCommModules X).obj 𝒢)) E₂.proj U (inr.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢) n) 0
          (by exact (map_zero (E₂.proj.hom.app U).hom).symm) := by
    apply pullbackSection_ext _ _ U
    · change ((pushoutProduct_map φ α ≫ pushoutProduct_fst φ E₂).hom.app U) _ = _
      rw [show pushoutProduct_map φ α ≫ pushoutProduct_fst φ E₂ =
        pushoutProduct_fst φ E₁ from Limits.pullback.lift_fst _ _ _]
      exact (pullbackSectionMk_fst _ _ _ _ _ _).trans
        (pullbackSectionMk_fst _ _ _ _ _ _).symm
    · change ((pushoutProduct_map φ α ≫ pushoutProduct_snd φ E₂).hom.app U) _ = _
      rw [show pushoutProduct_map φ α ≫ pushoutProduct_snd φ E₂ =
        pushoutProduct_snd φ E₁ ≫ α.hom from Limits.pullback.lift_snd _ _ _]
      change α.hom.hom.app U ((pushoutProduct_snd φ E₁).hom.app U _) = _
      exact (congrArg (α.hom.hom.app U) (pushout_inrProduct_snd φ E₁ U n)).trans
        ((map_zero (α.hom.hom.app U).hom).trans (pushout_inrProduct_snd φ E₂ U n).symm)
  have hp : IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₁) ≫ pushout_map φ α =
      pushoutProduct_map φ α ≫ IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂) :=
     IdealSheaf.Quotient.projection_comp_lift.{u + 1, u, u}
    (pushoutAntidiagonal φ E₁)
    (pushoutProduct_map φ α ≫ IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E₂))
    (pushout_map_annihilates φ α)
  change ((IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₁) ≫
    pushout_map φ α).hom.app U) _ = _
  rw [hp]
  change (IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂)).hom.app U
    ((pushoutProduct_map φ α).hom.app U _) = _
  exact congrArg ((IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂)).hom.app U) hmap

private theorem pushoutHom_laws (φ : ℱ ⟶ 𝒢)
    {E₁ E₂ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂) :
    (pushout_map φ α ≫ (pushout φ E₂).proj = (pushout φ E₁).proj) ∧
    ((pushout φ E₁).structureMap ≫ pushout_map φ α = (pushout φ E₂).structureMap) ∧
    (∀ (h : pushout_map φ α ≫ (pushout φ E₂).proj = (pushout φ E₁).proj),
      kernelHom (pushout_map φ α) h ≫ (pushout φ E₂).kernelIso.hom =
        (pushout φ E₁).kernelIso.hom) := by
  have hp : IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₁) ≫ pushout_map φ α =
      pushoutProduct_map φ α ≫ IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂) :=
    IdealSheaf.Quotient.projection_comp_lift.{u + 1, u, u}
    (pushoutAntidiagonal φ E₁)
    (pushoutProduct_map φ α ≫ IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E₂))
    (pushout_map_annihilates φ α)
  have hproj : pushout_map φ α ≫ (pushout φ E₂).proj = (pushout φ E₁).proj := by
    apply IdealSheaf.Quotient.lift_unique.{u + 1, u, u}
      (pushoutAntidiagonal φ E₁) (pushoutProduct_toOX φ E₁) (pushoutAntidiagonal_le_ker φ E₁)
    rw [← Category.assoc, hp, Category.assoc]
    change pushoutProduct_map φ α ≫
      (IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂) ≫ pushout_toOX φ E₂) = _
    have hp₂ : IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂) ≫ pushout_toOX φ E₂ =
        pushoutProduct_toOX φ E₂ :=
      IdealSheaf.Quotient.projection_comp_lift.{u + 1, u, u}
        (pushoutAntidiagonal φ E₂) (pushoutProduct_toOX φ E₂) (pushoutAntidiagonal_le_ker φ E₂)
    rw [hp₂]
    unfold pushoutProduct_toOX
    rw [← Category.assoc]
    exact congrArg (fun k ↦ k ≫ fst.{u + 1, u, u} (commStructureSheaf X) ((toCommModules X).obj 𝒢))
      (Limits.pullback.lift_fst _ _ _)
  refine ⟨hproj, ?_, ?_⟩
  · change pushout_fromOB φ E₁ ≫ pushout_map φ α = pushout_fromOB φ E₂
    unfold pushout_fromOB
    rw [Category.assoc, hp, ← Category.assoc]
    apply congrArg (fun k ↦ k ≫ IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂))
    apply Limits.pullback.hom_ext
    · simp [pushoutProduct_map, pushoutProduct_fst, Category.assoc]
    · simpa [pushoutProduct_map, pushoutProduct_snd, Category.assoc] using α.comm_structure
  · intro h
    have hinv : (pushout φ E₁).kernelIso.inv ≫ kernelHom (E₁ := pushout φ E₁) (E₂ := pushout φ E₂) (pushout_map φ α) h =
        (pushout φ E₂).kernelIso.inv := by
      apply SheafOfModules.hom_ext
      ext U n
      let e := (isSquareZero_pushout_toOX φ E₂).targetModuleForgetIso (pushout_quotient_isIso φ E₂)
      have hinj : Function.Injective (e.hom.hom.app U) := by
        intro x y hxy
        have h' := congrArg (e.inv.hom.app U) hxy
        exact (congrArg (fun k ↦ k.hom.app U x) e.hom_inv_id).symm.trans
          (h'.trans (congrArg (fun k ↦ k.hom.app U y) e.hom_inv_id))
      apply hinj
      apply KernelIdeal.ιApp_injective (pushout_toOX φ E₂) U
      change KernelIdeal.ιApp (pushout_toOX φ E₂) U
        (e.hom.hom.app U ((kernelHom (E₁ := pushout φ E₁) (E₂ := pushout φ E₂) (pushout_map φ α) h).val.app U
          (kernelIso_pushout_invApp φ E₁ U n))) = _
      refine (pushout_kernelHom_coe (E₁ := pushout φ E₁) (E₂ := pushout φ E₂)
        (pushout_map φ α) h U (kernelIso_pushout_invApp φ E₁ U n)).trans ?_
      change (pushout_map φ α).hom.app U
        (KernelIdeal.ιApp (pushout_toOX φ E₁) U
          (((isSquareZero_pushout_toOX φ E₁).targetModuleForgetIso
            (pushout_quotient_isIso φ E₁)).hom.hom.app U (kernelIso_pushout_invApp φ E₁ U n))) =
        KernelIdeal.ιApp (pushout_toOX φ E₂) U (e.hom.hom.app U (kernelIso_pushout_invApp φ E₂ U n))
      rw [kernelIso_pushout_invApp_coe φ E₁ U n, kernelIso_pushout_invApp_coe φ E₂ U n]
      exact pushout_map_inrSection φ α U n
    apply (cancel_epi (pushout φ E₁).kernelIso.inv).mp
    rw [← Category.assoc, hinv, Iso.inv_hom_id, Iso.inv_hom_id]

/-- The morphism `pushout φ E₁ ⟶ pushout φ E₂` induced by a morphism of extensions. -/
def pushoutHom (φ : ℱ ⟶ 𝒢) {E₁ E₂ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂) :
    Hom (pushout φ E₁) (pushout φ E₂) :=
  Hom.of (pushout_map φ α) (pushoutHom_laws φ α).1
    (pushoutHom_laws φ α).2.1 ((pushoutHom_laws φ α).2.2 _)

private theorem pushoutFunctor_laws (f : X ⟶ B) {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) :
    (∀ E : SquareZeroAlgebraExtension f ℱ, pushoutHom φ (Hom.id E) = Hom.id (pushout φ E)) ∧
    (∀ {E₁ E₂ E₃ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂) (β : Hom E₂ E₃),
      pushoutHom φ (Hom.comp α β) = Hom.comp (pushoutHom φ α) (pushoutHom φ β)) := by
  have quotient_ext (E : SquareZeroAlgebraExtension f ℱ)
      {R : Sheaf (smallEtaleTopology X) CommRingCat.{u}}
      (a b : pushoutSheaf φ E ⟶ R)
      (h : IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E) ≫ a =
        IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E) ≫ b) : a = b := by
    apply Sheaf.hom_ext
    apply CategoryTheory.sheafify_hom_ext (smallEtaleTopology X) a.hom b.hom R.property
    apply NatTrans.ext
    funext U
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact congrArg (fun k ↦ k.hom.app U r) h
  have projection_comp_map {E₁ E₂ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂) :
      IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₁) ≫ pushout_map φ α =
        pushoutProduct_map φ α ≫
          IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E₂) :=
    IdealSheaf.Quotient.projection_comp_lift.{u + 1, u, u}
      (pushoutAntidiagonal φ E₁)
      (pushoutProduct_map φ α ≫
        IdealSheaf.Quotient.projection.{u + 1, u, u} (pushoutAntidiagonal φ E₂))
      (pushout_map_annihilates φ α)
  constructor
  · intro E
    have hid : pushoutProduct_map φ (Hom.id E) = 𝟙 (pushoutProduct φ E) := by
      apply Limits.pullback.hom_ext <;>
        simp [pushoutProduct_map, pushoutProduct_fst, pushoutProduct_snd,
          Hom.id, Hom.of, Hom.hom] <;> exact Category.id_comp _
    apply Hom.ext
    change pushout_map φ (Hom.id E) = 𝟙 (pushoutSheaf φ E)
    apply quotient_ext E
    exact (projection_comp_map (Hom.id E)).trans
      ((congrArg (fun k ↦ k ≫ IdealSheaf.Quotient.projection (pushoutAntidiagonal φ E)) hid).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  · intro E₁ E₂ E₃ α β
    have hcomp : pushoutProduct_map φ (Hom.comp α β) =
        pushoutProduct_map φ α ≫ pushoutProduct_map φ β := by
      apply Limits.pullback.hom_ext <;>
        simp [pushoutProduct_map, pushoutProduct_fst, pushoutProduct_snd,
          Hom.comp, Hom.of, Hom.hom, Category.assoc]
    apply Hom.ext
    change pushout_map φ (Hom.comp α β) = pushout_map φ α ≫ pushout_map φ β
    apply quotient_ext E₁
    rw [projection_comp_map, ← Category.assoc, projection_comp_map,
      Category.assoc, projection_comp_map, ← Category.assoc, hcomp]

/-- The coefficient-pushout functor, sending an identity-base square-zero f⁻¹𝒪_B-algebra extension
of 𝒪_X by ℱ to the pushout along φ : ℱ ⟶ 𝒢. -/
def pushoutFunctor (f : X ⟶ B) {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) :
    SquareZeroAlgebraExtension f ℱ ⥤ SquareZeroAlgebraExtension f 𝒢 where
  obj := pushout φ
  map α := pushoutHom φ α
  map_id := (pushoutFunctor_laws f φ).1
  map_comp := (pushoutFunctor_laws f φ).2

/-- On objects, `pushoutFunctor f φ` is `pushout φ`. -/
theorem pushoutFunctor_obj (f : X ⟶ B) {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢)
    (E : SquareZeroAlgebraExtension f ℱ) :
    (pushoutFunctor f φ).obj E = pushout φ E :=
  rfl

/-- On morphisms, `pushoutFunctor f φ` is `pushoutHom φ`. -/
theorem pushoutFunctor_map (f : X ⟶ B) {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢)
    {E₁ E₂ : SquareZeroAlgebraExtension f ℱ} (α : Hom E₁ E₂) :
    (pushoutFunctor f φ).map α = pushoutHom φ α :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Hom.SquareZeroAlgebraExtension
