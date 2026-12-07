module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.DifferentialGraded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction.Complex
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Unit
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Complex
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Pairing

/-!
# Tensoring with a complex over a commutative algebra sheaf

This is the coefficient-linear owner of the sectionwise construction used by Lemma 22.35.1.
The coefficient ring `R` is kept explicit, while the cohomological grading remains `ℤ`.
The older integral ringed-site API is intentionally independent of this file.
-/

@[expose] public section

noncomputable section

universe r u v w z t

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open SheafOfModules.RingedSite.ModuleSheafification
open scoped SheafOfModules.CommAlg

set_option backward.isDefEq.respectTransparency false

namespace SheafOfModules.CommAlg.TensorWithObject

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J (CommAlgCat.{w} R)}

/-- Right DG modules over the endomorphism DGA. -/
@[stacks 09LV "right DG modules over the endomorphism DGA"]
abbrev Modules (K : Complex.{r, u, v, w, max u z} O) :=
  DifferentialGradedModule.{r, max u z, max u z} (endDGA K)

/-- Degree-`n` sections of `K`, restricted along the base-ring map to an `R`-module. -/
@[stacks 09LV "degreewise sections as restricted scalar modules"]
abbrev Section (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ) (n : ℤ) :
    ModuleCat.{max u z} R :=
  (ModuleCat.restrictScalars (SheafOfModules.CommAlg.baseRingHom O U)).obj
    ((K.X n).val.obj U)

/-- Evaluation of a homogeneous endomorphism on sections. -/
@[stacks 09LV "evaluation of a homogeneous endomorphism on sections"]
def actionValue (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ) (i p : ℤ)
    (a : (endDGA K).X i) (x : Section K U p) : Section K U (i + p) :=
  ((((a : Cochain K K i).v p (p + i) rfl) ≫
      eqToHom (congrArg K.X (add_comm p i))).val.app U) x

/-- The homogeneous endomorphism action on sections as an `R`-bilinear map. -/
@[stacks 09LV "sectionwise endomorphism action"]
def action (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ) (i p : ℤ) :
    (endDGA K).X i →ₗ[R] Section K U p →ₗ[R] Section K U (i + p) where
  toFun a :=
    { toFun := actionValue K U i p a
      map_add' := fun x y ↦ map_add
        ((((a : Cochain K K i).v p (p + i) rfl) ≫
          eqToHom (congrArg K.X (add_comm p i))).val.app U).hom x y
      map_smul' := fun r x ↦
        ((((a : Cochain K K i).v p (p + i) rfl) ≫
          eqToHom (congrArg K.X (add_comm p i))).val.app U).hom.map_smul
            (SheafOfModules.CommAlg.baseRingHom O U r) x }
  map_add' := by
    intro a b
    ext x
    have h : ((a + b : (endDGA K).X i) : Cochain K K i).v p (p + i) rfl =
        (a : Cochain K K i).v p (p + i) rfl +
          (b : Cochain K K i).v p (p + i) rfl := rfl
    change actionValue K U i p (a + b) x =
      actionValue K U i p a x + actionValue K U i p b x
    unfold actionValue
    rw [h, Preadditive.add_comp]
    simp
  map_smul' := by
    intro r a
    ext x
    have h : ((r • a : (endDGA K).X i) : Cochain K K i).v p (p + i) rfl =
        r • (a : Cochain K K i).v p (p + i) rfl := rfl
    change actionValue K U i p (r • a) x = r • actionValue K U i p a x
    unfold actionValue
    rw [h, Linear.smul_comp]
    exact SheafOfModules.CommAlg.smul_app_apply O r _ U x

private theorem actionValue_eq (K : Complex.{r, u, v, w, max u z} O)
    (U : Cᵒᵖ) (i p : ℤ) (a : (endDGA K).X i) (x : Section K U p) :
    actionValue K U i p a x =
      ((a : Cochain K K i).v p (i + p) (add_comm p i)).val.app U x := by
  unfold actionValue
  exact congrArg (fun f ↦ f.val.app U x)
    (Cochain.v_comp_XIsoOfEq_hom (a : Cochain K K i) p (p + i) (i + p)
      rfl (add_comm p i))

private theorem actionValue_cast (K : Complex.{r, u, v, w, max u z} O)
    (U : Cᵒᵖ) {i j : ℤ} (h : i = j) (p : ℤ)
    (a : (endDGA K).X i) (x : Section K U p) :
    actionValue K U j p (@_root_.castHom ℤ (fun n : ℤ ↦ Cochain K K n) i j h a) x =
      cast (congrArg (fun i ↦ (Section K U (i + p) : Type (max u z))) h)
        (actionValue K U i p a x) := by
  subst j
  rfl

private theorem section_cast_eval (K : Complex.{r, u, v, w, max u z} O)
    (U : Cᵒᵖ) {i p q q' : ℤ} (a : Cochain K K i)
    (hpq : p + i = q) (h : q = q') (x : Section K U p) :
    cast (congrArg (fun q ↦ (Section K U q : Type (max u z))) h)
      ((a.v p q hpq).val.app U x) =
      (a.v p q' (hpq.trans h)).val.app U x := by
  subst q'
  rfl

private theorem actionValue_comp (K : Complex.{r, u, v, w, max u z} O)
    (U : Cᵒᵖ) (i j p : ℤ) (a : (endDGA K).X i) (b : (endDGA K).X j)
    (x : Section K U p) :
    actionValue K U (j + i) p (Cochain.comp b a rfl) x =
      cast (congrArg (fun q ↦ (Section K U q : Type (max u z)))
        (show i + (j + p) = (j + i) + p by omega))
        (actionValue K U i (j + p) a (actionValue K U j p b x)) := by
  rw [actionValue_eq, actionValue_eq, actionValue_eq,
    section_cast_eval]
  · exact congrArg (fun f ↦ f.val.app U x)
      (Cochain.comp_v b a rfl p (j + p) ((j + i) + p) (add_comm p j) (by omega))
  · omega

private theorem action_mul (K : Complex.{r, u, v, w, max u z} O)
    (U : Cᵒᵖ) (i j p : ℤ) (a : (endDGA K).X i) (b : (endDGA K).X j)
    (x : Section K U p) :
    action K U (i + j) p ((endDGA K).mul i j a b) x =
      cast (LeftDifferentialGradedModule.mulActionTarget p i j)
        (action K U i (j + p) a (action K U j p b x)) := by
  change actionValue K U (i + j) p
    (@_root_.castHom ℤ (fun n : ℤ ↦ Cochain K K n) (j + i) (i + j)
      (add_comm j i) (Cochain.comp b a rfl)) x = _
  rw [actionValue_cast, actionValue_comp, cast_cast]
  rfl

/-- Sections of `K` with their left action by the endomorphism DGA. -/
@[stacks 09LV "sections as a left endomorphism module"]
def sectionModule (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ) :
    LeftDifferentialGradedModule.{r, max u z, max u z} (endDGA K) where
  X := Section K U
  d n :=
    { toFun := fun x ↦ (K.d n (n + 1)).val.app U x
      map_add' := fun x y ↦ map_add ((K.d n (n + 1)).val.app U).hom x y
      map_smul' := fun r x ↦ ((K.d n (n + 1)).val.app U).hom.map_smul
        (SheafOfModules.CommAlg.baseRingHom O U r) x }
  smul := action K U
  d_sq := by
    intro n x
    exact congrArg (fun f ↦ f.val.app U x) (K.d_comp_d n (n + 1) (n + 1 + 1))
  smul_one := by
    intro r p x
    change (action K U 0 p (r • (endDGA K).one)) x = _
    erw [(action K U 0 p).map_smul]
    change r • actionValue K U 0 p (Cochain.ofHom (𝟙 K)) x =
      cast (LeftDifferentialGradedModule.zeroActionTarget p) (r • x)
    have hx : actionValue K U 0 p (Cochain.ofHom (𝟙 K)) x =
        cast (LeftDifferentialGradedModule.zeroActionTarget p) x := by
      have hh : (Cochain.ofHom (𝟙 K)).v p (p + 0) rfl ≫
          eqToHom (congrArg K.X (add_comm p 0)) =
          eqToHom (congrArg K.X (zero_add p).symm) := by
        unfold Cochain.ofHom Cochain.ofHoms
        simp only [Cochain.mk_v]
        change (𝟙 (K.X p) ≫ _) ≫ _ = _
        simp only [Category.id_comp, eqToHom_trans]
      unfold actionValue
      rw [hh]
      have heval (i j : ℤ) (h : i = j) (y : Section K U i) :
          (eqToHom (congrArg K.X h)).val.app U y =
            cast (congrArg (fun n ↦ (Section K U n : Type (max u z))) h) y := by
        subst j
        rfl
      exact heval p (0 + p) (zero_add p).symm x
    rw [hx]
    have he (i j : ℤ) (h : i = j) (y : Section K U i) :
        r • cast (congrArg (fun n ↦ (Section K U n : Type (max u z))) h) y =
          cast (congrArg (fun n ↦ (Section K U n : Type (max u z))) h) (r • y) := by
      subst j
      rfl
    exact he p (0 + p) (zero_add p).symm x
  smul_mul := by exact action_mul K U
  comm_d := sorry

/-- Restriction of sections is a morphism of left endomorphism modules. -/
@[stacks 09LV "restriction of endomorphism modules of sections"]
def restriction (K : Complex.{r, u, v, w, max u z} O) {U V : Cᵒᵖ} (f : U ⟶ V) :
    sectionModule K U ⟶ sectionModule K V where
  hom n :=
    { toFun := fun x ↦ (K.X n).val.map f x
      map_add' := fun x y ↦ map_add ((K.X n).val.map f).hom x y
      map_smul' := by
        change ∀ (r : R) (x : (K.X n).val.obj U),
          (K.X n).val.map f (SheafOfModules.CommAlg.baseRingHom O U r • x) =
            SheafOfModules.CommAlg.baseRingHom O V r •
              ((K.X n).val.map f x : (K.X n).val.obj V)
        intro r x
        rw [(K.X n).val.map_smul, SheafOfModules.CommAlg.map_baseRingHom] }
  comm_d := by
    intro n x
    exact (PresheafOfModules.naturality_apply (K.d n (n + 1)).val f x).symm
  comm_smul := by
    intro i p a x
    exact (PresheafOfModules.naturality_apply
      (((a : Cochain K K i).v p (p + i) rfl) ≫
        eqToHom (congrArg K.X (add_comm p i))).val f x).symm

/-- Multiplication by a local structure-ring section on a homogeneous section module. -/
@[stacks 09LV "local scalar action on homogeneous sections"]
def scalarValue (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ) (n : ℤ)
    (rU : (CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U)
    (x : Section K U n) : Section K U n :=
  rU • (x : ((K.X n).val.obj U))

/-- Multiplication by a local section is an endomorphism of the left section module. -/
@[stacks 09LV "local scalar endomorphism of the section module"]
def scalarAction (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ)
    (rU : (CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U) :
    sectionModule K U ⟶ sectionModule K U where
  hom n :=
    { toFun := scalarValue K U n rU
      map_add' := by
        change ∀ (x y : (K.X n).val.obj U), rU • (x + y) = rU • x + rU • y
        exact smul_add rU
      map_smul' := by
        change ∀ (r : R) (x : (K.X n).val.obj U),
          rU • (SheafOfModules.CommAlg.baseRingHom O U r • x) =
            SheafOfModules.CommAlg.baseRingHom O U r • (rU • x)
        intro r x
        rw [smul_smul, smul_smul,
          SheafOfModules.CommAlg.baseRingHom_comm O U r rU] }
  comm_d := by
    intro n x
    exact (((K.d n (n + 1)).val.app U).hom.map_smul rU x).symm
  comm_smul := by
    intro i p a x
    exact (((((a : Cochain K K i).v p (p + i) rfl) ≫
      eqToHom (congrArg K.X (add_comm p i))).val.app U).hom.map_smul rU x).symm

/-- The degree-`n` sectionwise relative tensor product before sheafification. -/
@[stacks 09LV "sectionwise relative tensor family"]
def Family (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (U : Cᵒᵖ) (n : ℤ) :
    ModuleCat.{max u z} R :=
  DifferentialGradedModule.TensorProduct.family M (sectionModule K U) n

/-- Linear maps out of a sectionwise tensor family are determined by homogeneous pure tensors. -/
private theorem familyLinear_ext (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (U : Cᵒᵖ) {n : ℤ} {P : ModuleCat.{max u z} R}
    {f g : Family K M U n →ₗ[R] P}
    (h : ∀ (p q : ℤ) (hpq : p + q = n) (m : M.X p) (x : Section K U q),
      f (cast (congrArg (fun t ↦ (Family K M U t : Type (max u z))) hpq)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)) =
      g (cast (congrArg (fun t ↦ (Family K M U t : Type (max u z))) hpq)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x))) : f = g := by
  exact congrArg ModuleCat.Hom.hom
    (DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U) h)

/-- The structure-ring action on one degree of the sectionwise relative tensor family. -/
@[stacks 09LV "structure-ring action on the relative tensor family"]
def familyAction (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (U : Cᵒᵖ) (n : ℤ) :
    (CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U →+* Module.End R (Family K M U n) where
  toFun rU :=
    { toFun := DifferentialGradedModule.TensorProduct.mapLeftLinear
        (R := R) (A := endDGA K) M (scalarAction K U rU) n
      map_add' := (DifferentialGradedModule.TensorProduct.mapLeftLinear
        (R := R) (A := endDGA K) M (scalarAction K U rU) n).map_add
      map_smul' := (DifferentialGradedModule.TensorProduct.mapLeftLinear
        (R := R) (A := endDGA K) M (scalarAction K U rU) n).map_smul }
  map_one' := by
    apply familyLinear_ext.{r, u, v, w, z} K M U
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M
      (scalarAction K U 1) (p + q) _ = _
    rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
    dsimp only [scalarAction, scalarValue, LinearMap.coe_mk, AddHom.coe_mk]
    change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m
      (1 • (x : (K.X q).val.obj U)) = _
    rw [one_smul]
    rfl
  map_mul' := by
    intro a b
    apply familyLinear_ext.{r, u, v, w, z} K M U
    intro p q hpq m x
    subst n
    simp only [cast_eq, Module.End.mul_apply]
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M
      (scalarAction K U (a * b)) (p + q) _ =
      DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U a) (p + q)
        (DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U b) (p + q) _)
    rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
    exact congrArg (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m)
      (mul_smul a b (x : (K.X q).val.obj U))
  map_zero' := by
    apply familyLinear_ext.{r, u, v, w, z} K M U
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M
      (scalarAction K U 0) (p + q) _ = 0
    rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
    dsimp only [scalarAction, scalarValue, LinearMap.coe_mk, AddHom.coe_mk]
    change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m
      (0 • (x : (K.X q).val.obj U)) = 0
    rw [zero_smul]
    exact (DifferentialGradedModule.TensorProduct.tmulRight M (sectionModule K U) m).map_zero
  map_add' := by
    intro a b
    apply familyLinear_ext.{r, u, v, w, z} K M U
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M
      (scalarAction K U (a + b)) (p + q) _ =
      DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U a) (p + q) _ +
        DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U b) (p + q) _
    rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
    change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m
      ((a + b) • (x : (K.X q).val.obj U)) = _
    rw [add_smul]
    exact (DifferentialGradedModule.TensorProduct.tmulRight M (sectionModule K U) m).map_add _ _

/-- The canonical local-ring module structure on the sectionwise relative tensor family. -/
@[stacks 09LV "module structure on the relative tensor family"]
noncomputable instance familyModule (K : Complex.{r, u, v, w, max u z} O)
    (M : Modules K) (U : Cᵒᵖ) (n : ℤ) :
    Module ((CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U) (Family K M U n) :=
  Module.compHom _ (familyAction K M U n)

/-- Restriction on the section factor induces a semilinear map on each relative tensor family. -/
@[stacks 09LV "restriction on the sectionwise relative tensor family"]
def familyRestriction (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : ℤ) :
    Family K M U n →ₛₗ[((CategoryTheory.Sheaf.CommAlg.ring O).obj.map f).hom]
      Family K M V n where
  toFun := DifferentialGradedModule.TensorProduct.mapLeftLinear
    (R := R) (A := endDGA K) M (restriction K f) n
  map_add' := (DifferentialGradedModule.TensorProduct.mapLeftLinear
    (R := R) (A := endDGA K) M (restriction K f) n).map_add
  map_smul' := by
    intro r x
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n
      (DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U r) n x) =
      DifferentialGradedModule.TensorProduct.mapLeftLinear M
        (scalarAction K V (((CategoryTheory.Sheaf.CommAlg.ring O).obj.map f).hom r)) n
        (DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n x)
    have h :
        (DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n).comp
          (DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U r) n) =
        (DifferentialGradedModule.TensorProduct.mapLeftLinear M
          (scalarAction K V (((CategoryTheory.Sheaf.CommAlg.ring O).obj.map f).hom r)) n).comp
          (DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n) := by
      apply familyLinear_ext.{r, u, v, w, z} K M U
      intro p q hpq m y
      subst n
      simp only [cast_eq]
      dsimp only [Family] at *
      dsimp only [LinearMap.comp_apply]
      erw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
        DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
        DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
        DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
      exact congrArg (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K V) m)
        ((K.X q).val.map_smul f r y)
    exact LinearMap.congr_fun h x

/-- Restriction on a relative tensor family as a morphism after restricting scalars. -/
@[stacks 09LV "restriction morphism on the sectionwise relative tensor family"]
def familyRestrictionHom (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    {U V : Cᵒᵖ} (f : U ⟶ V) (n : ℤ) :
    ModuleCat.of ((CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U) (Family K M U n) ⟶
      (ModuleCat.restrictScalars
        ((CategoryTheory.Sheaf.CommAlg.ring O).obj.map f).hom).obj
        (ModuleCat.of ((CategoryTheory.Sheaf.CommAlg.ring O).obj.obj V) (Family K M V n)) :=
  ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars
      ((CategoryTheory.Sheaf.CommAlg.ring O).obj.map f).hom).obj
      (ModuleCat.of ((CategoryTheory.Sheaf.CommAlg.ring O).obj.obj V) (Family K M V n)))
    { toFun := DifferentialGradedModule.TensorProduct.mapLeftLinear
        (R := R) (A := endDGA K) M (restriction K f) n
      map_add' := (familyRestriction K M f n).map_add
      map_smul' := fun r x ↦ (familyRestriction K M f n).map_smulₛₗ r x }

/-- Degree `n` of the relative tensor construction as a presheaf of local modules. -/
@[stacks 09LV "degreewise relative tensor presheaf"]
def term (K : Complex.{r, u, v, w, max u z} O) (M : Modules K) (n : ℤ) :
    PresheafOfModules.{max u z} (CategoryTheory.Sheaf.CommAlg.ring O).obj where
  obj U := ModuleCat.of ((CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U)
    (Family K M U n)
  map f := familyRestrictionHom K M f n
  map_id := by
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hr : restriction K (𝟙 U) = 𝟙 (sectionModule K U) := by
      apply LeftDifferentialGradedModule.hom_ext
      intro q y
      change (K.X q).val.map (𝟙 U) y = y
      simp
    have h := congrArg (fun f ↦ f.f n x)
      ((DifferentialGradedModule.TensorProduct.leftModuleFunctor M).map_id (sectionModule K U))
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M
      (restriction K (𝟙 U)) n x = x
    dsimp only [Family] at *
    erw [hr]
    exact h
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hr : restriction K (f ≫ g) = restriction K f ≫ restriction K g := by
      apply LeftDifferentialGradedModule.hom_ext
      intro q y
      exact (K.X q).val.map_comp_apply f g y
    have h := congrArg (fun t ↦ t.f n x)
      ((DifferentialGradedModule.TensorProduct.leftModuleFunctor M).map_comp
        (restriction K f) (restriction K g))
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K (f ≫ g)) n x =
      DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K g) n
        (DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n x)
    dsimp only [Family] at *
    erw [hr]
    exact h

/-- A left-factor map commutes with the differential on the balancing quotient. -/
private theorem tensorDifferential_comm {A : CochainDGAlgebra.{r, z} R}
    (M : DifferentialGradedModule.{r, u} A)
    {L L' : LeftDifferentialGradedModule.{r, v} A} (f : L ⟶ L') (n : ℤ) :
    (DifferentialGradedModule.TensorProduct.differential M L' n).comp
      (DifferentialGradedModule.TensorProduct.mapLeftLinear M f n) =
    (DifferentialGradedModule.TensorProduct.mapLeftLinear M f (n + 1)).comp
      (DifferentialGradedModule.TensorProduct.differential M L n) := by
  have h := congrArg ModuleCat.Hom.hom
    ((DifferentialGradedModule.TensorProduct.mapLeft M f).comm n (n + 1))
  simpa only [DifferentialGradedModule.TensorProduct.complex_d, ModuleCat.hom_comp,
    DifferentialGradedModule.TensorProduct.mapLeft, ModuleCat.hom_ofHom] using h

/-- The relative tensor differential as a morphism of module presheaves. -/
@[stacks 09LV "relative tensor differential"]
def differential (K : Complex.{r, u, v, w, max u z} O) (M : Modules K) (n : ℤ) :
    term K M n ⟶ term K M (n + 1) where
  app U := ModuleCat.ofHom
    { toFun := DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n
      map_add' := (DifferentialGradedModule.TensorProduct.differential
        M (sectionModule K U) n).map_add
      map_smul' := by
        intro r x
        change DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n
          (DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U r) n x) =
          DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U r) (n + 1)
            (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n x)
        exact LinearMap.congr_fun (tensorDifferential_comm M (scalarAction K U r) n) x }
  naturality := by
    intro U V f
    ext x
    change DifferentialGradedModule.TensorProduct.differential M (sectionModule K V) n
      (DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n x) =
      DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) (n + 1)
        (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n x)
    exact LinearMap.congr_fun (tensorDifferential_comm M (restriction K f) n) x

/-- Consecutive relative tensor differentials compose to zero. -/
@[stacks 09LV "square-zero law for the relative tensor differential"]
theorem differential_comp (K : Complex.{r, u, v, w, max u z} O)
    (M : Modules K) (n : ℤ) :
    differential K M n ≫ differential K M (n + 1) = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  change DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) (n + 1)
    (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n x) = 0
  exact congrArg (fun f ↦ f x)
    (DifferentialGradedModule.TensorProduct.differential_comp M (sectionModule K U) n)

/-- The sectionwise relative tensor product as a cochain complex of module presheaves. -/
@[stacks 09LV "relative tensor presheaf complex"]
def presheafComplex (K : Complex.{r, u, v, w, max u z} O) (M : Modules K) :
    CochainComplex (PresheafOfModules.{max u z} (CategoryTheory.Sheaf.CommAlg.ring O).obj) ℤ :=
  CochainComplex.of (term K M) (differential K M) (differential_comp K M)

/-- Maps on the two factors of a relative tensor product commute, including the degree shift. -/
private theorem tensorMaps_comm {A : CochainDGAlgebra.{r, z} R}
    {M N : DifferentialGradedModule.{r, u} A}
    {L L' : LeftDifferentialGradedModule.{r, v} A} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom A M N j) (f : L ⟶ L') (n : ℤ) :
    (DifferentialGradedModule.TensorProduct.mapLinear L' g n).comp
      (DifferentialGradedModule.TensorProduct.mapLeftLinear M f n) =
    (DifferentialGradedModule.TensorProduct.mapLeftLinear N f (n + j)).comp
      (DifferentialGradedModule.TensorProduct.mapLinear L g n) := by
  have h : ModuleCat.ofHom
      ((DifferentialGradedModule.TensorProduct.mapLinear L' g n).comp
        (DifferentialGradedModule.TensorProduct.mapLeftLinear M f n)) =
      ModuleCat.ofHom
        ((DifferentialGradedModule.TensorProduct.mapLeftLinear N f (n + j)).comp
          (DifferentialGradedModule.TensorProduct.mapLinear L g n)) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M L
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLinear L' g (p + q)
      (DifferentialGradedModule.TensorProduct.mapLeftLinear M f (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M L m x)) =
      DifferentialGradedModule.TensorProduct.mapLeftLinear N f ((p + q) + j)
        (DifferentialGradedModule.TensorProduct.mapLinear L g (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M L m x))
    rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.apply_cast
        (fun n y ↦ DifferentialGradedModule.TensorProduct.mapLeftLinear N f n y)
        (DifferentialGradedModule.TensorProduct.mapDegree p q (p + q) j rfl),
      DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
  exact congrArg ModuleCat.Hom.hom h

/-- A homogeneous DG-module map induces a degree-shifting map of relative tensor terms. -/
@[stacks 09LV "homogeneous map on relative tensor terms"]
def termMap (K : Complex.{r, u, v, w, max u z} O) {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) (n : ℤ) :
    term K M n ⟶ term K N (n + j) where
  app U := ModuleCat.ofHom
    { toFun := DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g n
      map_add' := (DifferentialGradedModule.TensorProduct.mapLinear
        (sectionModule K U) g n).map_add
      map_smul' := by
        intro r x
        exact LinearMap.congr_fun (tensorMaps_comm g (scalarAction K U r) n) x }
  naturality := by
    intro U V f
    ext x
    exact LinearMap.congr_fun (tensorMaps_comm g (restriction K f) n) x

private theorem tensorCast_add (F : ℤ → Type*) [∀ n, Add (F n)]
    {i j : ℤ} (h : i = j) (x y : F i) :
    cast (congrArg F h) (x + y) = cast (congrArg F h) x + cast (congrArg F h) y := by
  subst j
  rfl

/-- The map on the balancing quotient is additive in its homogeneous map. -/
private theorem tensorMapLinear_add {A : CochainDGAlgebra.{r, z} R}
    (L : LeftDifferentialGradedModule.{r, z} A)
    {M N : DifferentialGradedModule.{r, z} A} {j : ℤ}
    (g h : DifferentialGradedModule.GradedHom A M N j) (n : ℤ) :
    DifferentialGradedModule.TensorProduct.mapLinear L (g + h) n =
      DifferentialGradedModule.TensorProduct.mapLinear L g n +
        DifferentialGradedModule.TensorProduct.mapLinear L h n := by
  have he : ModuleCat.ofHom (DifferentialGradedModule.TensorProduct.mapLinear L (g + h) n) =
      ModuleCat.ofHom (DifferentialGradedModule.TensorProduct.mapLinear L g n +
        DifferentialGradedModule.TensorProduct.mapLinear L h n) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M L
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLinear L (g + h) (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M L m x) =
      DifferentialGradedModule.TensorProduct.mapLinear L g (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M L m x) +
      DifferentialGradedModule.TensorProduct.mapLinear L h (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M L m x)
    rw [DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul]
    change cast _ (DifferentialGradedModule.TensorProduct.tmul N L
      (g p m + h p m) x) = _
    rw [show DifferentialGradedModule.TensorProduct.tmul N L (g p m + h p m) x = _ from
      (DifferentialGradedModule.TensorProduct.tmulLeft N L x).map_add _ _]
    exact tensorCast_add
      (fun n ↦ (DifferentialGradedModule.TensorProduct.family N L n : Type z))
      (DifferentialGradedModule.TensorProduct.mapDegree p q (p + q) j rfl) _ _
  exact congrArg ModuleCat.Hom.hom he

/-- The map on tensor presheaves is additive in the homogeneous right-module map. -/
theorem termMap_add (K : Complex.{r, u, v, w, max u z} O)
    {M N : Modules K} {j : ℤ}
    (g h : DifferentialGradedModule.GradedHom (endDGA K) M N j) (n : ℤ) :
    termMap K (g + h) n = termMap K g n + termMap K h n := by
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  exact LinearMap.congr_fun
    (tensorMapLinear_add (sectionModule.{r, u, v, w, z} K U) g h n) x

/-- The homogeneous map of tensor terms assembled as a cochain of presheaves. -/
@[stacks 09LV "relative tensor presheaf map"]
def presheafMap (K : Complex.{r, u, v, w, max u z} O) {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) :
    Cochain (presheafComplex K M) (presheafComplex K N) j :=
  Cochain.mk fun p _q hpq ↦ termMap K g p ≫ eqToHom (congrArg (term K N) hpq)

private theorem tmul_cast_left {A : CochainDGAlgebra.{r, z} R}
    (M : DifferentialGradedModule.{r, u} A)
    (N : LeftDifferentialGradedModule.{r, v} A) {p p' q : ℤ}
    (h : p = p') (m : M.X p) (x : N.X q) :
    DifferentialGradedModule.TensorProduct.tmul M N
      (cast (congrArg (fun p ↦ (M.X p : Type u)) h) m) x =
    cast (congrArg (fun n ↦ (DifferentialGradedModule.TensorProduct.family M N n : Type (max u v)))
      (congrArg (· + q) h)) (DifferentialGradedModule.TensorProduct.tmul M N m x) := by
  subst p'
  rfl

private theorem tensorCastLinearMap_apply {M N N' : ModuleCat.{z} R}
    (h : N = N') (f : M →ₗ[R] N) (x : M) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{z} R ↦ (X : Type z)) h) (f x) := by
  subst N'
  rfl

private theorem tensorMapLinear_id {A : CochainDGAlgebra.{r, z} R}
    (L : LeftDifferentialGradedModule.{r, z} A)
    (M : DifferentialGradedModule.{r, z} A) (n : ℤ) :
    DifferentialGradedModule.TensorProduct.mapLinear L (DifferentialGradedModule.gradedHomId M) n =
      ModuleCat.castLinearMap
        (congrArg (DifferentialGradedModule.TensorProduct.family M L) (add_zero n).symm)
        LinearMap.id := by
  have he : ModuleCat.ofHom
      (DifferentialGradedModule.TensorProduct.mapLinear L (DifferentialGradedModule.gradedHomId M) n) =
      ModuleCat.ofHom (ModuleCat.castLinearMap
        (congrArg (DifferentialGradedModule.TensorProduct.family M L) (add_zero n).symm)
        LinearMap.id) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M L
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLinear L
      (DifferentialGradedModule.gradedHomId M) (p + q)
      (DifferentialGradedModule.TensorProduct.tmul M L m x) = _
    rw [DifferentialGradedModule.TensorProduct.mapLinear_tmul]
    change cast _ (DifferentialGradedModule.TensorProduct.tmul M L
      (ModuleCat.castLinearMap (congrArg M.X (add_zero p).symm) LinearMap.id m) x) =
      ModuleCat.castLinearMap
        (congrArg (DifferentialGradedModule.TensorProduct.family M L) (add_zero (p + q)).symm)
        LinearMap.id (DifferentialGradedModule.TensorProduct.tmul M L m x)
    rw [tensorCastLinearMap_apply, LinearMap.id_apply, tmul_cast_left, cast_cast,
      tensorCastLinearMap_apply, LinearMap.id_apply]
    all_goals first | rfl | omega
  exact congrArg ModuleCat.Hom.hom he

private theorem tensorMapLinear_comp {A : CochainDGAlgebra.{r, z} R}
    (L : LeftDifferentialGradedModule.{r, z} A)
    {M N P : DifferentialGradedModule.{r, z} A} {i j : ℤ}
    (g : DifferentialGradedModule.GradedHom A N P j)
    (f : DifferentialGradedModule.GradedHom A M N i) (n : ℤ) :
    DifferentialGradedModule.TensorProduct.mapLinear L (DifferentialGradedModule.gradedHomComp g f) n =
      ModuleCat.castLinearMap
        (congrArg (DifferentialGradedModule.TensorProduct.family P L)
          (DifferentialGradedModule.gradedHom_comp_index n i j))
        ((DifferentialGradedModule.TensorProduct.mapLinear L g (n + i)).comp
          (DifferentialGradedModule.TensorProduct.mapLinear L f n)) := by
  have he : ModuleCat.ofHom
      (DifferentialGradedModule.TensorProduct.mapLinear L (DifferentialGradedModule.gradedHomComp g f) n) =
      ModuleCat.ofHom (ModuleCat.castLinearMap
        (congrArg (DifferentialGradedModule.TensorProduct.family P L)
          (DifferentialGradedModule.gradedHom_comp_index n i j))
        ((DifferentialGradedModule.TensorProduct.mapLinear L g (n + i)).comp
          (DifferentialGradedModule.TensorProduct.mapLinear L f n))) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M L
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLinear L
      (DifferentialGradedModule.gradedHomComp g f) (p + q)
      (DifferentialGradedModule.TensorProduct.tmul M L m x) =
      ModuleCat.castLinearMap _
        ((DifferentialGradedModule.TensorProduct.mapLinear L g ((p + q) + i)).comp
          (DifferentialGradedModule.TensorProduct.mapLinear L f (p + q)))
        (DifferentialGradedModule.TensorProduct.tmul M L m x)
    rw [DifferentialGradedModule.TensorProduct.mapLinear_tmul]
    change cast _ (DifferentialGradedModule.TensorProduct.tmul P L
      (ModuleCat.castLinearMap (congrArg P.X (DifferentialGradedModule.gradedHom_comp_index p i j))
        ((g (p + i)).comp (f p)) m) x) =
      ModuleCat.castLinearMap
        (congrArg (DifferentialGradedModule.TensorProduct.family P L)
          (DifferentialGradedModule.gradedHom_comp_index (p + q) i j))
        ((DifferentialGradedModule.TensorProduct.mapLinear L g ((p + q) + i)).comp
          (DifferentialGradedModule.TensorProduct.mapLinear L f (p + q)))
        (DifferentialGradedModule.TensorProduct.tmul M L m x)
    simp only [tensorCastLinearMap_apply, LinearMap.comp_apply]
    refine Eq.trans ?_ (tensorCastLinearMap_apply
      (congrArg (DifferentialGradedModule.TensorProduct.family P L)
        (DifferentialGradedModule.gradedHom_comp_index (p + q) i j))
      ((DifferentialGradedModule.TensorProduct.mapLinear L g ((p + q) + i)).comp
        (DifferentialGradedModule.TensorProduct.mapLinear L f (p + q)))
      (DifferentialGradedModule.TensorProduct.tmul M L m x)).symm
    simp only [LinearMap.comp_apply]
    rw [tmul_cast_left, cast_cast,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.apply_cast
        (fun n y ↦ DifferentialGradedModule.TensorProduct.mapLinear L g n y)
        (DifferentialGradedModule.TensorProduct.mapDegree p q (p + q) i rfl),
      DifferentialGradedModule.TensorProduct.mapLinear_tmul, cast_cast, cast_cast]
    all_goals first | rfl | omega
  exact congrArg ModuleCat.Hom.hom he

set_option maxHeartbeats 800000 in
private theorem termMap_comp (K : Complex.{r, u, v, w, max u z} O)
    {M N P : Modules K} {i j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) N P j)
    (f : DifferentialGradedModule.GradedHom (endDGA K) M N i) (n : ℤ) :
    termMap.{r, u, v, w, z} K (DifferentialGradedModule.gradedHomComp g f) n =
      termMap.{r, u, v, w, z} K f n ≫ termMap.{r, u, v, w, z} K g (n + i) ≫
        eqToHom (congrArg (term.{r, u, v, w, z} K P) (DifferentialGradedModule.gradedHom_comp_index n i j)) := by
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  have heval (i j : ℤ) (h : i = j) (y : Family.{r, u, v, w, z} K P U i) :
      (eqToHom (congrArg (term.{r, u, v, w, z} K P) h)).app U y =
        cast (congrArg (fun n ↦ (Family.{r, u, v, w, z} K P U n : Type (max u z))) h) y := by
    subst j
    rfl
  change DifferentialGradedModule.TensorProduct.mapLinear
    (sectionModule.{r, u, v, w, z} K U) (DifferentialGradedModule.gradedHomComp g f) n x =
    (eqToHom (congrArg (term.{r, u, v, w, z} K P) (DifferentialGradedModule.gradedHom_comp_index n i j))).app U
      (DifferentialGradedModule.TensorProduct.mapLinear
        (sectionModule.{r, u, v, w, z} K U) g (n + i)
        (DifferentialGradedModule.TensorProduct.mapLinear
          (sectionModule.{r, u, v, w, z} K U) f n x))
  rw [heval, tensorMapLinear_comp, tensorCastLinearMap_apply, LinearMap.comp_apply]
  all_goals first | rfl | omega

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]

/-- The sheafified sectionwise relative tensor product. -/
@[stacks 09LV "sheafified relative tensor complex"]
def obj (K : Complex.{r, u, v, w, max u z} O) (M : Modules K) :
    Complex.{r, u, v, w, max u z} O :=
  ((moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (presheafComplex K M)

/-- Sheafification of the homogeneous relative tensor map. -/
@[stacks 09LV "sheafified relative tensor map"]
def map (K : Complex.{r, u, v, w, max u z} O) {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) :
    Cochain (obj K M) (obj K N) j :=
  (presheafMap K g).map (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O))

/-- Sheafifying tensor maps preserves addition of homogeneous maps. -/
theorem tensorMap_add (K : Complex.{r, u, v, w, max u z} O)
    {M N : Modules K} {j : ℤ}
    (g h : DifferentialGradedModule.GradedHom (endDGA K) M N j) :
    map K (g + h) = map K g + map K h := by
  have he : presheafMap K (g + h) = presheafMap K g + presheafMap K h := by
    apply Cochain.ext
    intro p q hpq
    change termMap K (g + h) p ≫ eqToHom (congrArg (term K N) hpq) =
      termMap K g p ≫ eqToHom (congrArg (term K N) hpq) +
        termMap K h p ≫ eqToHom (congrArg (term K N) hpq)
    rw [termMap_add, Preadditive.add_comp]
  change (presheafMap K (g + h)).map (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)) = _
  rw [he, Cochain.map_add]
  rfl

set_option maxHeartbeats 800000 in
/-- Tensoring preserves the homogeneous identity map. -/
theorem tensorMap_id (K : Complex.{r, u, v, w, max u z} O) (M : Modules K) :
    map K (DifferentialGradedModule.gradedHomId M) = Cochain.ofHom (𝟙 (obj K M)) := by
  have hi (n : ℤ) : termMap K (DifferentialGradedModule.gradedHomId M) n =
      eqToHom (congrArg (term K M) (add_zero n).symm) := by
    apply PresheafOfModules.hom_ext
    intro U
    ext x
    have heval (i j : ℤ) (h : i = j) (y : Family.{r, u, v, w, z} K M U i) :
        (eqToHom (congrArg (term K M) h)).app U y =
          cast (congrArg (fun n ↦ (Family.{r, u, v, w, z} K M U n : Type (max u z))) h) y := by
      subst j
      rfl
    rw [heval n (n + 0) (add_zero n).symm]
    change DifferentialGradedModule.TensorProduct.mapLinear
      (sectionModule.{r, u, v, w, z} K U) (DifferentialGradedModule.gradedHomId M) n x = _
    rw [tensorMapLinear_id, tensorCastLinearMap_apply, LinearMap.id_apply]
  have he : presheafMap K (DifferentialGradedModule.gradedHomId M) =
      Cochain.ofHom (𝟙 (presheafComplex K M)) := by
    apply Cochain.ext₀
    intro n
    change termMap K (DifferentialGradedModule.gradedHomId M) n ≫
      eqToHom (congrArg (term K M) (add_zero n)) = 𝟙 (term K M n)
    rw [hi, eqToHom_trans]
    rfl
  change (presheafMap K (DifferentialGradedModule.gradedHomId M)).map
    (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)) = _
  rw [he, Cochain.map_ofHom, CategoryTheory.Functor.map_id]
  rfl

set_option maxHeartbeats 800000 in
/-- Tensoring preserves homogeneous composition. -/
theorem tensorMap_comp (K : Complex.{r, u, v, w, max u z} O)
    {M N P : Modules K} {i j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) N P j)
    (f : DifferentialGradedModule.GradedHom (endDGA K) M N i) :
    map K (DifferentialGradedModule.gradedHomComp g f) =
      Cochain.comp (map K f) (map K g) rfl := by
  have he : presheafMap K (DifferentialGradedModule.gradedHomComp g f) =
      Cochain.comp (presheafMap K f) (presheafMap K g) rfl := by
    apply Cochain.ext
    intro n q hnq
    subst q
    rw [Cochain.comp_v _ _ rfl n (n + i) (n + (i + j)) rfl (by omega)]
    dsimp only [presheafMap, Cochain.mk_v]
    simp only [eqToHom_refl, Category.comp_id]
    exact termMap_comp K g f n
  change (presheafMap K (DifferentialGradedModule.gradedHomComp g f)).map
    (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)) = _
  rw [he, Cochain.map_comp]
  rfl

/-- Lemma 22.35.1 (09LV): the sheafified relative tensor DG functor. -/
@[stacks 09LV "tensor with a complex over its endomorphism DGA"]
def tensorFunctor (K : Complex.{r, u, v, w, max u z} O) :
    DgFunctor R (Modules K) (Complex.{r, u, v, w, max u z} O) where
  obj := obj K
  map := map K
  map_add := tensorMap_add K
  map_smul := sorry
  map_d := sorry
  map_id := tensorMap_id K
  map_comp := tensorMap_comp K

/-- Tensoring with `K` sends a right DG module to its sheafified tensor complex. -/
@[simp, stacks 09LV "object formula for tensoring with a complex"]
theorem tensorFunctor_obj (K : Complex.{r, u, v, w, max u z} O) (M : Modules K) :
    (tensorFunctor K).obj M = obj K M := rfl

/-- The homogeneous map of tensoring with `K` is the sheafified tensor map. -/
@[simp, stacks 09LV "map formula for tensoring with a complex"]
theorem tensorFunctor_map (K : Complex.{r, u, v, w, max u z} O)
    {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) :
    (tensorFunctor K).map g = map K g := rfl

end Sheafification

/-- Regular tensor evaluation is natural in the left DG module. -/
private theorem regularTensor_naturality {A : CochainDGAlgebra.{r, z} R}
    {L L' : LeftDifferentialGradedModule.{r, z} A} (f : L ⟶ L') (n : ℤ) :
    ((DifferentialGradedModule.TensorProduct.regularTensorIso L').hom.f n).hom.comp
        (DifferentialGradedModule.TensorProduct.mapLeftLinear A.regularModule f n) =
      (f.hom n).comp
        ((DifferentialGradedModule.TensorProduct.regularTensorIso L).hom.f n).hom := by
  have he : ModuleCat.ofHom
      (((DifferentialGradedModule.TensorProduct.regularTensorIso L').hom.f n).hom.comp
        (DifferentialGradedModule.TensorProduct.mapLeftLinear A.regularModule f n)) =
      ModuleCat.ofHom ((f.hom n).comp
        ((DifferentialGradedModule.TensorProduct.regularTensorIso L).hom.f n).hom) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext A.regularModule L
    intro p q hpq a x
    subst n
    simp only [cast_eq]
    change (DifferentialGradedModule.TensorProduct.regularTensorIso L').hom.f (p + q)
        (DifferentialGradedModule.TensorProduct.mapLeftLinear A.regularModule f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul A.regularModule L a x)) =
      f.hom (p + q)
        ((DifferentialGradedModule.TensorProduct.regularTensorIso L).hom.f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul A.regularModule L a x))
    rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
      DifferentialGradedModule.TensorProduct.regularTensorIso_hom_tmul,
      DifferentialGradedModule.TensorProduct.regularTensorIso_hom_tmul]
    exact (f.comm_smul p q a x).symm
  exact congrArg ModuleCat.Hom.hom he

/-- Tensor-unit evaluation commutes with the local structure-ring action. -/
theorem regularTensorEvaluation_smul (K : Complex.{r, u, v, w, max u z} O)
    (U : Cᵒᵖ) (n : ℤ) (r : (CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U)
    (x : Family.{r, u, v, w, z} K (endDGA K).regularModule U n) :
    ModuleCat.Hom.hom ((DifferentialGradedModule.TensorProduct.regularTensorIso
      (sectionModule.{r, u, v, w, z} K U)).hom.f n) (r • x) =
      scalarValue.{r, u, v, w, z} K U n r (ModuleCat.Hom.hom
        ((DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule.{r, u, v, w, z} K U)).hom.f n) x) := by
  exact LinearMap.congr_fun
    (regularTensor_naturality (scalarAction.{r, u, v, w, z} K U r) n) x

set_option maxHeartbeats 800000 in
/-- The tensor-unit isomorphism on one site object and one degree. -/
@[stacks 09LV "sectionwise tensor-unit isomorphism"]
def regularTermIso (K : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ) (n : ℤ) :
    (term K (endDGA K).regularModule n).obj U ≅ (K.X n).val.obj U where
  hom := ModuleCat.ofHom
    { toFun := fun x ↦ ModuleCat.Hom.hom
        ((DifferentialGradedModule.TensorProduct.regularTensorIso
          (sectionModule.{r, u, v, w, z} K U)).hom.f n) x
      map_add' := ((DifferentialGradedModule.TensorProduct.regularTensorIso
        (sectionModule.{r, u, v, w, z} K U)).hom.f n).hom.map_add
      map_smul' := regularTensorEvaluation_smul.{r, u, v, w, z} K U n }
  inv := ModuleCat.ofHom
    { toFun := fun x ↦ ModuleCat.Hom.hom
        ((DifferentialGradedModule.TensorProduct.regularTensorIso
          (sectionModule.{r, u, v, w, z} K U)).inv.f n) x
      map_add' := ((DifferentialGradedModule.TensorProduct.regularTensorIso
        (sectionModule.{r, u, v, w, z} K U)).inv.f n).hom.map_add
      map_smul' := by
        intro r x
        let e := DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule.{r, u, v, w, z} K U)
        have hleft (y : Family.{r, u, v, w, z} K (endDGA K).regularModule U n) :
            e.inv.f n (e.hom.f n y) = y :=
          congrArg (fun f :
            DifferentialGradedModule.TensorProduct.complex (endDGA K).regularModule (sectionModule.{r, u, v, w, z} K U) ⟶
              DifferentialGradedModule.TensorProduct.complex (endDGA K).regularModule (sectionModule.{r, u, v, w, z} K U) ↦
              f.f n y) e.hom_inv_id
        have hright : e.hom.f n (e.inv.f n x) = x :=
          congrArg (fun f : (sectionModule.{r, u, v, w, z} K U).toCochainComplex ⟶
            (sectionModule.{r, u, v, w, z} K U).toCochainComplex ↦ f.f n x) e.inv_hom_id
        change e.inv.f n (scalarValue.{r, u, v, w, z} K U n r x) =
          familyAction.{r, u, v, w, z} K (endDGA K).regularModule U n r (e.inv.f n x)
        calc
          e.inv.f n (scalarValue.{r, u, v, w, z} K U n r x) =
              e.inv.f n (scalarValue.{r, u, v, w, z} K U n r (e.hom.f n (e.inv.f n x))) := by rw [hright]
          _ = e.inv.f n (e.hom.f n
              (familyAction.{r, u, v, w, z} K (endDGA K).regularModule U n r (e.inv.f n x))) := by
            exact congrArg (fun y : Section K U n ↦ e.inv.f n y)
              (regularTensorEvaluation_smul.{r, u, v, w, z} K U n r (e.inv.f n x)).symm
          _ = _ := hleft _ }
  hom_inv_id := by
    ext x
    exact congrArg (fun f ↦ f.f n x)
      (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule.{r, u, v, w, z} K U)).hom_inv_id
  inv_hom_id := by
    ext x
    exact congrArg (fun f ↦ f.f n x)
      (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule.{r, u, v, w, z} K U)).inv_hom_id

set_option maxHeartbeats 800000 in
/-- The sectionwise tensor-unit isomorphism as an isomorphism of module presheaves. -/
@[stacks 09LV "presheaf tensor-unit isomorphism"]
def regularPresheafTermIso (K : Complex.{r, u, v, w, max u z} O) (n : ℤ) :
    term K (endDGA K).regularModule n ≅ (K.X n).val :=
  PresheafOfModules.isoMk (fun U ↦ regularTermIso K U n) (by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun
      (regularTensor_naturality (restriction.{r, u, v, w, z} K f) n) x)

/-- Before sheafification, tensoring the regular module recovers the underlying module presheaf. -/
@[stacks 09LV "presheaf-level tensor-unit comparison"]
def regularPresheafIso (K : Complex.{r, u, v, w, max u z} O) :
    presheafComplex K (endDGA K).regularModule ≅
      underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) K :=
  HomologicalComplex.Hom.isoOfComponents (regularPresheafTermIso K) (by
    intro i j hij
    have hj : i + 1 = j := hij
    subst j
    apply PresheafOfModules.hom_ext
    intro U
    ext x
    simp only [presheafComplex, CochainComplex.of_d] at *
    change (K.d i (i + 1)).val.app U
      (((DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f i).hom x) =
      ((DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f (i + 1)).hom
        (DifferentialGradedModule.TensorProduct.differential (endDGA K).regularModule (sectionModule K U) i x)
    have h := congrArg ModuleCat.Hom.hom
      ((DifferentialGradedModule.TensorProduct.regularTensorIso
        (sectionModule K U)).hom.comm i (i + 1))
    simp only [DifferentialGradedModule.TensorProduct.complex_d,
      LeftDifferentialGradedModule.toCochainComplex, CochainComplex.of_d,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom] at h
    exact LinearMap.congr_fun h x)


section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]

/-- Sheafification of the underlying presheaf complex recovers `K`. -/
@[stacks 09LV "sheafification bridge for the tensor unit"]
def sheafifiedUnderlyingIso (K : Complex.{r, u, v, w, max u z} O) :
    ((moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        (underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ SheafOfModules.RingedSite.moduleSheafificationValIso
      (CategoryTheory.Sheaf.CommAlg.commRing O) (K.X n)) (by
      intro i j hij
      have h := (Functor.whiskerRight
        (SheafOfModules.RingedSite.ValRestriction.natTrans
          (CategoryTheory.Sheaf.CommAlg.commRing O))
        (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)) ≫
        SheafOfModules.RingedSite.moduleSheafificationCounit
          (CategoryTheory.Sheaf.CommAlg.commRing O)).naturality (K.d i j)
      exact h.symm)

/-- Lemma 22.35.1 (09LV): the regular endomorphism module maps to `K`. -/
@[stacks 09LV "the regular endomorphism module maps to the original complex"]
def objRegularIso (K : Complex.{r, u, v, w, max u z} O) :
    (tensorFunctor K).obj (endDGA K).regularModule ≅ K :=
  ((moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso (regularPresheafIso K) ≪≫
    sheafifiedUnderlyingIso K

/-- Lemma 22.35.1 (09LV): tensoring with `K` preserves arbitrary direct sums. -/
@[stacks 09LV "tensor with a complex preserves arbitrary direct sums"]
instance preservesCoproducts (K : Complex.{r, u, v, w, max u z} O) (ι : Type t) :
    PreservesColimitsOfShape (Discrete ι) (tensorFunctor K).mapComp := sorry

end Sheafification

end SheafOfModules.CommAlg.TensorWithObject
