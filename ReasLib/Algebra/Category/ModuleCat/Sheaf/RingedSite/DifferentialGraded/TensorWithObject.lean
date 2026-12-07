module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Universe
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction.Complex
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Unit
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Complex
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct

/-!
# Tensoring with a complex on a ringed site

For a complex `K` of modules on a ringed site, this file constructs the sectionwise left action
of the ordinary endomorphism DGA `End(K)` on `K(U)`.  Relative tensor products with these
section modules are assembled into module presheaves and then sheafified.  The resulting
construction is the source-faithful DG functor `- ⊗_End(K) K` of Lemma 22.35.1 (09LV).

All enrichments and tensor products use the canonical coefficient ring `ℤ`.  The section and
DG-module carriers live in `max u v w`, where `w` is the independent structure-ring universe.
The site-object and site-morphism universes remain `u` and `v`.
-/

@[expose] public section

noncomputable section

universe u v w z

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open SheafOfModules.RingedSite.ModuleSheafification

namespace SheafOfModules.RingedSite.TensorWithObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Additive presheaves admit sheafification in the carrier universe used by the tensor
construction. The bound includes the independent structure-ring universe. -/
theorem additiveSheafification (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{max u v w} := by
  letI : Small.{max u v w} C := small_max.{max v w} C
  letI : LocallySmall.{max u v w} C :=
    ⟨fun X Y ↦ small_max.{max u w} (X ⟶ Y)⟩
  letI : EssentiallySmall.{max u v w} C :=
    @essentiallySmall_of_small_of_locallySmall _ _ inferInstance inferInstance
  exact CategoryTheory.hasSheafifyEssentiallySmallSite
    J AddCommGrpCat.{max u v w}

attribute [local instance] additiveSheafification

variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}}

/-- Complexes of modules on the fixed ringed site. -/
@[stacks 09LV "complexes of modules on a ringed site"]
abbrev Complex :=
  CochainComplex (ringedSiteModuleCategory.{u, v, max u v w, w} J O) ℤ

/-- The ordinary integral endomorphism DGA of a complex on the ringed site. -/
@[stacks 09LV "endomorphism DGA of a ringed-site complex"]
abbrev endDGA (K : Complex (J := J) (O := O)) :=
  DifferentialGradedCategory.endomorphismDGA (R := ℤ) K

/-- Right DG modules over the endomorphism DGA in the universe used by sectionwise tensoring. -/
@[stacks 09LV "right modules over the endomorphism DGA"]
abbrev Modules (K : Complex (J := J) (O := O)) :=
  DifferentialGradedModule.{0, max u v w} (endDGA K)

/-- Degree `n` sections of `K` over `U`, viewed as an integral module. -/
@[stacks 09LV "degreewise sections of a ringed-site complex"]
abbrev Section (K : Complex (J := J) (O := O)) (U : Cᵒᵖ) (n : ℤ) :
    ModuleCat.{max u v w} ℤ :=
  ModuleCat.of ℤ ((K.X n).val.obj U)

/-- Evaluation of a degree-`i` endomorphism on degree-`p` sections over `U`. -/
@[stacks 09LV "evaluation of a homogeneous endomorphism on sections"]
def actionValue (K : Complex (J := J) (O := O)) (U : Cᵒᵖ) (i p : ℤ)
    (a : (endDGA K).X i) (x : Section K U p) : Section K U (i + p) :=
  ((((a : Cochain K K i).v p (p + i) rfl) ≫
      eqToHom (congrArg K.X (add_comm p i))).val.app U) x

/-- The homogeneous endomorphism action on sections, as an integral bilinear map. -/
@[stacks 09LV "sectionwise endomorphism action"]
def action (K : Complex (J := J) (O := O)) (U : Cᵒᵖ) (i p : ℤ) :
    (endDGA K).X i →ₗ[ℤ] Section K U p →ₗ[ℤ] Section K U (i + p) where
  toFun a :=
    { toFun := actionValue K U i p a
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r x
        exact map_zsmul _ r x }
  map_add' := by
    intro a b
    ext x
    change (((((a : Cochain K K i).v p (p + i) rfl) +
      ((b : Cochain K K i).v p (p + i) rfl)) ≫
        eqToHom (congrArg K.X (add_comm p i))).val.app U) x = _
    rw [Preadditive.add_comp]
    rfl
  map_smul' := by
    intro r a
    ext x
    change (((r • ((a : Cochain K K i).v p (p + i) rfl)) ≫
      eqToHom (congrArg K.X (add_comm p i))).val.app U) x = _
    rw [Linear.smul_comp]
    have h := (SheafOfModules.forget (ringSheaf J O) ⋙
      PresheafOfModules.evaluation (ringSheaf J O).obj U).map_zsmul
        (f := ((a : Cochain K K i).v p (p + i) rfl) ≫
          eqToHom (congrArg K.X (add_comm p i))) (r := r)
    have hx := congrArg (fun f : (K.X p).val.obj U ⟶ (K.X (i + p)).val.obj U ↦
      ModuleCat.Hom.hom f x) h
    exact hx

private theorem actionValue_eq_v (K : Complex (J := J) (O := O)) (U : Cᵒᵖ)
    (i p : ℤ) (a : (endDGA K).X i) (x : Section K U p) :
    actionValue K U i p a x =
      ((a : Cochain K K i).v p (i + p) (add_comm p i)).val.app U x := by
  have h := Cochain.v_comp_XIsoOfEq_hom (a : Cochain K K i)
    p (p + i) (i + p) rfl (add_comm p i)
  exact congrArg (fun f : K.X p ⟶ K.X (i + p) ↦ f.val.app U x) h

private theorem sectionCast_eq (K : Complex (J := J) (O := O)) (U : Cᵒᵖ)
    {p q : ℤ} (h : p = q) (x : Section K U p) :
    cast (congrArg (fun n ↦ (Section K U n : Type (max u v w))) h) x =
      (eqToHom (congrArg K.X h)).val.app U x := by
  subst q
  rfl

private theorem actionValue_cast (K : Complex (J := J) (O := O)) (U : Cᵒᵖ)
    (i p q : ℤ) (h : i + p = q) (a : (endDGA K).X i) (x : Section K U p) :
    cast (congrArg (fun n ↦ (Section K U n : Type (max u v w))) h)
        (actionValue K U i p a x) =
      ((a : Cochain K K i).v p q (by omega)).val.app U x := by
  subst q
  simpa only [cast_eq] using actionValue_eq_v K U i p a x

private theorem cochain_cast_v (K : Complex (J := J) (O := O))
    {i j : ℤ} (h : i = j) (a : Cochain K K i) (p q : ℤ) (hpq : p + j = q) :
    (castHom h a).v p q hpq = a.v p q (by omega) := by
  subst j
  rfl

/-- Sections of `K` over `U`, with their explicit left action by the global endomorphism DGA. -/
@[stacks 09LV "sections as a left endomorphism module"]
def sectionModule (K : Complex (J := J) (O := O)) (U : Cᵒᵖ) :
    LeftDifferentialGradedModule (endDGA K) where
  X := Section K U
  d n :=
    { toFun := fun x ↦ (K.d n (n + 1)).val.app U x
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r x
        exact map_zsmul _ r x }
  smul := action K U
  d_sq := by
    intro n x
    exact congrArg (fun f : K.X n ⟶ K.X (n + 1 + 1) ↦ f.val.app U x)
      (K.d_comp_d n (n + 1) (n + 1 + 1))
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
        simp only [Cochain.mk_v, HomologicalComplex.id_f, Category.id_comp, eqToHom_trans]
      unfold actionValue
      rw [hh]
      have heval (i j : ℤ) (h : i = j) (y : Section K U i) :
          (eqToHom (congrArg K.X h)).val.app U y =
            cast (congrArg (fun n ↦ (Section K U n : Type (max u v w))) h) y := by
        subst j
        rfl
      exact heval p (0 + p) (zero_add p).symm x
    rw [hx]
    have he (i j : ℤ) (h : i = j) (y : Section K U i) :
        r • cast (congrArg (fun n ↦ (Section K U n : Type (max u v w))) h) y =
          cast (congrArg (fun n ↦ (Section K U n : Type (max u v w))) h) (r • y) := by
      subst j
      rfl
    exact he p (0 + p) (zero_add p).symm x
  smul_mul := by
    intro i j p a b x
    change actionValue K U (i + j) p ((endDGA K).mul i j a b) x =
      cast (congrArg (fun n ↦ (Section K U n : Type (max u v w)))
        (add_assoc i j p).symm)
        (actionValue K U i (j + p) a (actionValue K U j p b x))
    rw [actionValue_eq_v, actionValue_eq_v, actionValue_eq_v, sectionCast_eq K U (add_assoc i j p).symm]
    change ((castHom (add_comm j i)
      (Cochain.comp (b : Cochain K K j) (a : Cochain K K i) rfl)).v
        p ((i + j) + p) (by omega)).val.app U x = _
    rw [cochain_cast_v, Cochain.comp_v _ _ rfl p (j + p) ((i + j) + p)
      (add_comm p j) (by omega)]
    have h := Cochain.v_comp_XIsoOfEq_hom (a : Cochain K K i)
      (j + p) (i + (j + p)) ((i + j) + p) (add_comm (j + p) i)
        (add_assoc i j p).symm
    exact congrArg (fun f : K.X (j + p) ⟶ K.X ((i + j) + p) ↦
      f.val.app U (((b : Cochain K K j).v p (j + p) (add_comm p j)).val.app U x)) h.symm
  comm_d := by
    intro i p a x
    have hd : (endDGA K).d i a = δ i (i + 1) (a : Cochain K K i) := by
      change ((homComplex K K).d i (i + 1)).hom a = _
      rw [show (homComplex K K).d i (i + 1) = ModuleCat.ofHom (homDifferential K K i) from
        CochainComplex.of_d (homComponent K K) (fun n ↦ ModuleCat.ofHom (homDifferential K K n)) i]
      rfl
    change (K.d (i + p) (i + p + 1)).val.app U (actionValue K U i p a x) =
      cast (congrArg (fun n ↦ (Section K U n : Type (max u v w))) (by omega : (i + 1) + p = i + p + 1))
        (actionValue K U (i + 1) p ((endDGA K).d i a) x) +
      i.negOnePow • cast (congrArg (fun n ↦ (Section K U n : Type (max u v w)))
        (by omega : i + (p + 1) = i + p + 1))
        (actionValue K U i (p + 1) a ((K.d p (p + 1)).val.app U x))
    rw [actionValue_eq_v,
      actionValue_cast K U (i + 1) p (i + p + 1) (by omega),
      actionValue_cast K U i (p + 1) (i + p + 1) (by omega), hd]
    have h := δ_v i (i + 1) rfl (a : Cochain K K i) p (i + p + 1)
      (by omega) (i + p) (p + 1) (by omega) rfl
    let ev : (K.X p ⟶ K.X (i + p + 1)) →+ Section K U (i + p + 1) :=
      { toFun := fun f ↦ f.val.app U x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have he := congrArg ev h
    rw [map_add] at he
    change ev _ = ev _ + ev (((i + 1).negOnePow : ℤ) • _) at he
    rw [map_zsmul] at he
    change ((δ i (i + 1) (a : Cochain K K i)).v p (i + p + 1) (by omega)).val.app U x =
      (K.d (i + p) (i + p + 1)).val.app U
        (((a : Cochain K K i).v p (i + p) (add_comm p i)).val.app U x) +
      (i + 1).negOnePow •
        (((a : Cochain K K i).v (p + 1) (i + p + 1) (by omega)).val.app U
          ((K.d p (p + 1)).val.app U x)) at he
    rw [he, Int.negOnePow_succ, Units.neg_smul]
    simp only [add_assoc, neg_add_cancel, add_zero]

/-- Restriction of sections is a morphism of left `endDGA K`-modules. -/
@[stacks 09LV "restriction of endomorphism modules of sections"]
def restriction (K : Complex (J := J) (O := O)) {U V : Cᵒᵖ} (f : U ⟶ V) :
    sectionModule K U ⟶ sectionModule K V where
  hom n :=
    { toFun := fun x ↦ (K.X n).val.map f x
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r x
        exact map_zsmul _ r x }
  comm_d := by
    intro n x
    exact (PresheafOfModules.naturality_apply (K.d n (n + 1)).val f x).symm
  comm_smul := by
    intro i p a x
    exact (PresheafOfModules.naturality_apply
      (((a : Cochain K K i).v p (p + i) rfl) ≫
        eqToHom (congrArg K.X (add_comm p i))).val f x).symm

/-- Multiplication by a local structure-ring section on a fixed homogeneous section module. -/
@[stacks 09LV "local scalar action on homogeneous sections"]
def scalarValue (K : Complex (J := J) (O := O)) (U : Cᵒᵖ) (n : ℤ)
    (r : (ringSheaf J O).obj.obj U) (x : Section K U n) : Section K U n :=
  r • x

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a local section of the structure sheaf is an endomorphism of the
left `endDGA K`-module of sections. -/
@[stacks 09LV "local scalar endomorphism of the section module"]
def scalarAction (K : Complex (J := J) (O := O)) (U : Cᵒᵖ)
    (r : (ringSheaf J O).obj.obj U) : sectionModule K U ⟶ sectionModule K U where
  hom n :=
    { toFun := scalarValue K U n r
      map_add' := by
        change ∀ x y : (K.X n).val.obj U, r • (x + y) = r • x + r • y
        exact smul_add r
      map_smul' := by
        change ∀ (s : ℤ) (x : (K.X n).val.obj U), r • (s • x) = s • (r • x)
        exact fun s x ↦ smul_comm r s x }
  comm_d := by
    intro n x
    exact ((K.d n (n + 1)).val.app U).hom.map_smul r x |>.symm
  comm_smul := by
    intro i p a x
    exact ((((a : Cochain K K i).v p (p + i) rfl) ≫
      eqToHom (congrArg K.X (add_comm p i))).val.app U).hom.map_smul r x |>.symm

/-- The degree-`n` sectionwise relative tensor product before sheafification. -/
@[stacks 09LV "sectionwise relative tensor family"]
abbrev Family (K : Complex (J := J) (O := O))
    (M : Modules K) (U : Cᵒᵖ) (n : ℤ) :
    ModuleCat.{max u v w} ℤ :=
  DifferentialGradedModule.TensorProduct.family M (sectionModule K U) n

/-- The structure-ring action on one degree of the sectionwise relative tensor product. -/
@[stacks 09LV "structure-ring action on the relative tensor family"]
def familyAction (K : Complex (J := J) (O := O))
    (M : Modules K) (U : Cᵒᵖ) (n : ℤ) :
    (ringSheaf J O).obj.obj U →+*
      Module.End ℤ (Family K M U n) where
  toFun r :=
    { toFun := DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U r) n
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r x
        exact map_zsmul _ r x }
  map_one' := by
    apply LinearMap.ext
    intro z
    have h : (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U 1)).f n = 𝟙 _ := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      letI : Module ((ringSheaf J O).obj.obj U) ((sectionModule K U).X q) :=
        ((K.X q).val.obj U).isModule
      simp only [cast_eq]
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul]
      change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m
        ((1 : (ringSheaf J O).obj.obj U) • (x : (K.X q).val.obj U)) = _
      rw [one_smul]
      rfl
    exact congrArg (fun f : Family K M U n ⟶ Family K M U n ↦ f z) h
  map_mul' := by
    intro r s
    apply LinearMap.ext
    intro z
    have h : (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U (r * s))).f n =
        (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U s)).f n ≫
          (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f n := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      letI : Module ((ringSheaf J O).obj.obj U) ((sectionModule K U).X q) :=
        ((K.X q).val.obj U).isModule
      simp only [cast_eq]
      change _ = (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f (p + q)
        ((DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U s)).f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x))
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.mapLeft_tmul]
      exact congrArg (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m)
        (mul_smul r s (x : (K.X q).val.obj U))
    exact congrArg (fun f : Family K M U n ⟶ Family K M U n ↦ f z) h
  map_zero' := by
    apply LinearMap.ext
    intro z
    have h : (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U 0)).f n = 0 := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      letI : Module ((ringSheaf J O).obj.obj U) ((sectionModule K U).X q) :=
        ((K.X q).val.obj U).isModule
      simp only [cast_eq]
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul]
      change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m
        ((0 : (ringSheaf J O).obj.obj U) • (x : (K.X q).val.obj U)) = 0
      rw [zero_smul]
      exact map_zero (DifferentialGradedModule.TensorProduct.tmulRight M (sectionModule K U) m)
    exact congrArg (fun f : Family K M U n ⟶ Family K M U n ↦ f z) h
  map_add' := by
    intro r s
    apply LinearMap.ext
    intro z
    have h : (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U (r + s))).f n =
        (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f n +
          (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U s)).f n := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      letI : Module ((ringSheaf J O).obj.obj U) ((sectionModule K U).X q) :=
        ((K.X q).val.obj U).isModule
      simp only [cast_eq]
      change _ = (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x) +
        (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U s)).f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.mapLeft_tmul]
      change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m
        (((scalarAction K U (r + s)).hom q) x) = _
      rw [show ((scalarAction K U (r + s)).hom q) x =
          ((scalarAction K U r).hom q) x + ((scalarAction K U s).hom q) x from
        add_smul r s (x : (K.X q).val.obj U)]
      exact map_add (DifferentialGradedModule.TensorProduct.tmulRight M (sectionModule K U) m) _ _
    exact congrArg (fun f : Family K M U n ⟶ Family K M U n ↦ f z) h

/-- The canonical `O(U)`-module structure on the sectionwise relative tensor product. -/
@[stacks 09LV "module structure on the relative tensor family"]
noncomputable instance familyModule (K : Complex (J := J) (O := O))
    (M : Modules K) (U : Cᵒᵖ) (n : ℤ) :
    Module ((ringSheaf J O).obj.obj U) (Family K M U n) :=
  Module.compHom _ (familyAction K M U n)

/-- Degree `n` of the relative tensor construction as a presheaf of `O`-modules. -/
@[stacks 09LV "degreewise relative tensor presheaf"]
def term (K : Complex (J := J) (O := O))
    (M : Modules K) (n : ℤ) :
    PresheafOfModules.{max u v w} (ringSheaf J O).obj where
  obj U := ModuleCat.of ((ringSheaf J O).obj.obj U) (Family K M U n)
  map {U V} f := ModuleCat.semilinearMapAddEquiv ((ringSheaf J O).obj.map f).hom
    (ModuleCat.of ((ringSheaf J O).obj.obj U) (Family K M U n))
    (ModuleCat.of ((ringSheaf J O).obj.obj V) (Family K M V n))
    { toFun := fun x ↦
        DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n x
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r z
        have h : (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f n ≫
            (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f n =
          (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f n ≫
            (DifferentialGradedModule.TensorProduct.mapLeft M
              (scalarAction K V ((ringSheaf J O).obj.map f r))).f n := by
          apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
          intro p q hpq m x
          subst n
          simp only [cast_eq]
          change (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f (p + q)
              ((DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f (p + q)
                (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)) =
            (DifferentialGradedModule.TensorProduct.mapLeft M
              (scalarAction K V ((ringSheaf J O).obj.map f r))).f (p + q)
              ((DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f (p + q)
                (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x))
          erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
            DifferentialGradedModule.TensorProduct.mapLeft_tmul,
            DifferentialGradedModule.TensorProduct.mapLeft_tmul,
            DifferentialGradedModule.TensorProduct.mapLeft_tmul]
          exact congrArg (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K V) m)
            ((K.X q).val.map_smul f r x)
        exact congrArg (fun g : Family K M U n ⟶ Family K M V n ↦ g z) h }
  map_id := by
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have h : (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K (𝟙 U))).f n = 𝟙 _ := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      simp only [cast_eq]
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul]
      change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m
        ((K.X q).val.map (𝟙 U) x) = DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x
      simp only [PresheafOfModules.map_id, ModuleCat.restrictScalarsId'_inv_app,
        ModuleCat.restrictScalarsId'App_inv_apply]
    have hz := congrArg (fun g : Family K M U n ⟶ Family K M U n ↦ g z) h
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K (𝟙 U)) n z = z
    exact hz
  map_comp := by
    intro U V W f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have h : (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K (f ≫ g))).f n =
        (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f n ≫
          (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K g)).f n := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      simp only [cast_eq]
      change _ = (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K g)).f (p + q)
        ((DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x))
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.mapLeft_tmul]
      exact congrArg (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K W) m)
        ((K.X q).val.map_comp_apply f g x)
    exact congrArg (fun h : Family K M U n ⟶ Family K M W n ↦ h z) h

/-- The relative tensor differential as a morphism of module presheaves. -/
@[stacks 09LV "relative tensor differential"]
def differential (K : Complex (J := J) (O := O))
    (M : Modules K) (n : ℤ) :
    term K M n ⟶ term K M (n + 1) where
  app U := ModuleCat.ofHom
    { toFun := DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r x
        have h := congrArg (fun f : Family K M U n ⟶ Family K M U (n + 1) ↦ f x)
          ((DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).comm n (n + 1))
        simp only [DifferentialGradedModule.TensorProduct.complex_d] at h
        exact h }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    ext x
    have h := congrArg (fun g : Family K M U n ⟶ Family K M V (n + 1) ↦
      ModuleCat.Hom.hom g x)
      ((DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).comm n (n + 1))
    simp only [DifferentialGradedModule.TensorProduct.complex_d] at h
    change DifferentialGradedModule.TensorProduct.differential M (sectionModule K V) n
        (DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n x) =
      DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) (n + 1)
        (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n x)
    exact h

/-- Consecutive relative tensor differentials compose to zero as module-presheaf maps. -/
@[stacks 09LV "square-zero law for the relative tensor differential"]
theorem differential_comp (K : Complex (J := J) (O := O))
    (M : Modules K) (n : ℤ) :
    differential K M n ≫ differential K M (n + 1) = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext x
  exact congrArg (fun f : Family K M U n ⟶ Family K M U (n + 1 + 1) ↦
      ModuleCat.Hom.hom f x)
    (DifferentialGradedModule.TensorProduct.differential_comp M (sectionModule K U) n)

/-- The sectionwise relative tensor product as a cochain complex of module presheaves. -/
@[stacks 09LV "relative tensor presheaf complex"]
def presheafComplex (K : Complex (J := J) (O := O))
    (M : Modules K) :
    CochainComplex (PresheafOfModules.{max u v w} (ringSheaf J O).obj) ℤ :=
  CochainComplex.of (term K M) (differential K M) (differential_comp K M)

/-- The sheafified sectionwise relative tensor product. -/
@[stacks 09LV "sheafified relative tensor complex"]
def obj (K : Complex (J := J) (O := O))
    (M : Modules K) : Complex (J := J) (O := O) :=
  ((moduleSheafification.{u, v, w, max u v w} O).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (presheafComplex K M)

private theorem tensorApply_cast {F G : ℤ → Type*} (f : ∀ n, F n → G n)
    {i j : ℤ} (h : i = j) (z : F i) :
    f j (cast (congrArg F h) z) = cast (congrArg G h) (f i z) := by
  subst j
  rfl

/-- A homogeneous DG-module map induces a degree-shifting map of relative tensor terms. -/
@[stacks 09LV "homogeneous map on relative tensor terms"]
def termMap (K : Complex (J := J) (O := O))
    {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) (n : ℤ) :
    term K M n ⟶ term K N (n + j) where
  app U := ModuleCat.ofHom
    { toFun := DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g n
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r z
        letI : ∀ k, Module ℤ (Family K M U k) := fun k ↦ (Family K M U k).isModule
        letI : ∀ k, Module ℤ (Family K N U k) := fun k ↦ (Family K N U k).isModule
        have h : ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + j))
            ((DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g n).comp
              (DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U r) n)) =
            ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + j))
              ((DifferentialGradedModule.TensorProduct.mapLeftLinear N (scalarAction K U r) (n + j)).comp
                (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g n)) := by
          apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
          intro p q hpq m x
          subst n
          simp only [cast_eq]
          change DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g (p + q)
              (DifferentialGradedModule.TensorProduct.mapLeftLinear M (scalarAction K U r) (p + q)
                (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)) =
            DifferentialGradedModule.TensorProduct.mapLeftLinear N (scalarAction K U r) ((p + q) + j)
              (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g (p + q)
                (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x))
          rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
            DifferentialGradedModule.TensorProduct.mapLinear_tmul,
            DifferentialGradedModule.TensorProduct.mapLinear_tmul,
            tensorApply_cast (fun n z ↦ DifferentialGradedModule.TensorProduct.mapLeftLinear N
              (scalarAction K U r) n z), DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
          all_goals omega
        exact congrArg (fun f : Family K M U n ⟶ Family K N U (n + j) ↦ f z) h }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    letI : ∀ k, Module ℤ (Family K M U k) := fun k ↦ (Family K M U k).isModule
    letI : ∀ k, Module ℤ (Family K N U k) := fun k ↦ (Family K N U k).isModule
    letI : ∀ k, Module ℤ (Family K M V k) := fun k ↦ (Family K M V k).isModule
    letI : ∀ k, Module ℤ (Family K N V k) := fun k ↦ (Family K N V k).isModule
    have h : ModuleCat.ofHom (X := Family K M U n) (Y := Family K N V (n + j))
        ((DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K V) g n).comp
          (DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) n)) =
        ModuleCat.ofHom (X := Family K M U n) (Y := Family K N V (n + j))
          ((DifferentialGradedModule.TensorProduct.mapLeftLinear N (restriction K f) (n + j)).comp
            (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g n)) := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      simp only [cast_eq]
      change DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K V) g (p + q)
          (DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction K f) (p + q)
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)) =
        DifferentialGradedModule.TensorProduct.mapLeftLinear N (restriction K f) ((p + q) + j)
          (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g (p + q)
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x))
      rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul,
        DifferentialGradedModule.TensorProduct.mapLinear_tmul,
        DifferentialGradedModule.TensorProduct.mapLinear_tmul,
        tensorApply_cast (fun n z ↦ DifferentialGradedModule.TensorProduct.mapLeftLinear N
          (restriction K f) n z), DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
      all_goals omega
    exact congrArg (fun g : Family K M U n ⟶ Family K N V (n + j) ↦ g z) h

private theorem tensorCast_add (F : ℤ → Type*) [∀ n, Add (F n)]
    {i j : ℤ} (h : i = j) (x y : F i) :
    cast (congrArg F h) (x + y) = cast (congrArg F h) x + cast (congrArg F h) y := by
  subst j
  rfl

private theorem tensorCast_smul (F : ℤ → Type*) [∀ n, SMul ℤ (F n)]
    {i j : ℤ} (h : i = j) (r : ℤ) (x : F i) :
    cast (congrArg F h) (r • x) = r • cast (congrArg F h) x := by
  subst j
  rfl

/-- The map on tensor presheaves is additive in the homogeneous right-module map. -/
theorem termMap_add (K : Complex (J := J) (O := O))
    {M N : Modules K} {j : ℤ}
    (g h : DifferentialGradedModule.GradedHom (endDGA K) M N j) (n : ℤ) :
    termMap K (g + h) n = termMap K g n + termMap K h n := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  letI : ∀ k, Module ℤ (Family K M U k) := fun k ↦ (Family K M U k).isModule
  letI : ∀ k, Module ℤ (Family K N U k) := fun k ↦ (Family K N U k).isModule
  have he : ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + j))
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) (g + h) n) =
      ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + j))
        (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g n) +
        ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + j))
          (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) h n) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) (g + h) (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x) =
      DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x) +
      DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) h (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)
    rw [DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul]
    change cast _ (DifferentialGradedModule.TensorProduct.tmul N (sectionModule K U)
      (g p m + h p m) x) = _
    rw [show DifferentialGradedModule.TensorProduct.tmul N (sectionModule K U)
        (g p m + h p m) x = _ from
      map_add (DifferentialGradedModule.TensorProduct.tmulLeft N (sectionModule K U) x) _ _]
    exact tensorCast_add (fun k ↦ (Family K N U k : Type (max u v w)))
      (DifferentialGradedModule.TensorProduct.mapDegree p q (p + q) j rfl) _ _
  exact congrArg (fun f : Family K M U n ⟶ Family K N U (n + j) ↦ f z) he

/-- The map on tensor presheaves is integral-linear in the homogeneous map. -/
theorem termMap_zsmul (K : Complex (J := J) (O := O))
    {M N : Modules K} {j : ℤ} (r : ℤ)
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) (n : ℤ) :
    termMap K (r • g) n = r • termMap K g n := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  letI : ∀ k, Module ℤ (Family K M U k) := fun k ↦ (Family K M U k).isModule
  letI : ∀ k, Module ℤ (Family K N U k) := fun k ↦ (Family K N U k).isModule
  have he : ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + j))
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) (r • g) n) =
      r • ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + j))
        (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g n) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) (r • g) (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x) =
      r • DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)
    rw [DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul]
    change cast _ (DifferentialGradedModule.TensorProduct.tmul N (sectionModule K U)
      (r • g p m) x) = _
    rw [show DifferentialGradedModule.TensorProduct.tmul N (sectionModule K U)
        (r • g p m) x = _ from
      map_zsmul (DifferentialGradedModule.TensorProduct.tmulLeft N (sectionModule K U) x) r _]
    exact tensorCast_smul (fun k ↦ (Family K N U k : Type (max u v w)))
      (DifferentialGradedModule.TensorProduct.mapDegree p q (p + q) j rfl) r _
  have hz := congrArg (fun f : Family K M U n ⟶ Family K N U (n + j) ↦ f z) he
  rw [PresheafOfModules.zsmul_app]
  change DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) (r • g) n z =
    r • DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g n z
  exact hz

/-- The homogeneous map of sectionwise tensor terms assembled as a cochain of presheaves. -/
@[stacks 09LV "relative tensor presheaf map"]
def presheafMap (K : Complex (J := J) (O := O))
    {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) :
    Cochain (presheafComplex K M) (presheafComplex K N) j :=
  Cochain.mk fun p _q hpq ↦ termMap K g p ≫ eqToHom (congrArg (term K N) hpq)

/-- Sheafification of the homogeneous relative tensor map. -/
@[stacks 09LV "sheafified relative tensor map"]
def map (K : Complex (J := J) (O := O))
    {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) :
    Cochain (obj K M) (obj K N) j :=
  (presheafMap K g).map (moduleSheafification.{u, v, w, max u v w} O)

/-- Sheafifying tensor maps preserves addition of homogeneous maps. -/
theorem tensorMap_add (K : Complex (J := J) (O := O))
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
  change (presheafMap K (g + h)).map (moduleSheafification.{u, v, w, max u v w} O) = _
  rw [he, Cochain.map_add]
  rfl

private theorem moduleCast_apply (F : ℤ → ModuleCat.{w} ℤ)
    {p q : ℤ} (h : p = q) (z : F p) :
    (eqToHom (congrArg F h)) z =
      cast (congrArg (fun k ↦ (F k : Type (w))) h) z := by
  subst q
  rfl

private theorem termCast_apply (K : Complex (J := J) (O := O)) (M : Modules K)
    (U : Cᵒᵖ) {p q : ℤ} (h : p = q) (z : Family K M U p) :
    ((eqToHom (congrArg (term K M) h)).app U) z =
      cast (congrArg (fun k ↦ (Family K M U k : Type (max u v w))) h) z := by
  subst q
  rfl

/-- The presheaf tensor construction preserves the homogeneous identity. -/
theorem tensorPresheafMap_id (K : Complex (J := J) (O := O)) (M : Modules K) :
    presheafMap K (DifferentialGradedModule.gradedHomId M) = Cochain.ofHom (𝟙 _) := by
  apply Cochain.ext₀
  intro n
  change termMap K (DifferentialGradedModule.gradedHomId M) n ≫
    eqToHom (congrArg (term K M) (add_zero n)) = 𝟙 _
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  letI : ∀ k, Module ℤ (Family K M U k) := fun k ↦ (Family K M U k).isModule
  have h : ModuleCat.ofHom (X := Family K M U n) (Y := Family K M U (n + 0))
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
        (DifferentialGradedModule.gradedHomId M) n) ≫
      eqToHom (congrArg (Family K M U) (add_zero n)) = 𝟙 _ := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change (eqToHom (congrArg (Family K M U) (add_zero (p + q))))
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
        (DifferentialGradedModule.gradedHomId M) (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)) = _
    rw [moduleCast_apply (Family K M U) (add_zero (p + q))]
    change cast (congrArg (fun k ↦ (Family K M U k : Type (max u v w))) (add_zero (p + q)))
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
        (DifferentialGradedModule.gradedHomId M) (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)) =
      DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x
    rw [DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.gradedHomId_apply, ModuleCat.castLinearMap_apply]
    change cast _ (cast _ (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U)
      (cast (congrArg (fun k ↦ (M.X k : Type (max u v w))) (add_zero p).symm) m) x)) = _
    rw [tensorApply_cast (fun k m ↦
      DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) (p := k) m x),
      cast_cast, cast_cast]
    all_goals first | rfl | omega
  have hz := congrArg (fun f : Family K M U n ⟶ Family K M U n ↦ f z) h
  change ((eqToHom (congrArg (term K M) (add_zero n))).app U)
    (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
      (DifferentialGradedModule.gradedHomId M) n z) = z
  rw [termCast_apply K M U (add_zero n)]
  change (eqToHom (congrArg (Family K M U) (add_zero n)))
    (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
      (DifferentialGradedModule.gradedHomId M) n z) = z at hz
  rwa [moduleCast_apply (Family K M U) (add_zero n)] at hz

/-- The presheaf tensor construction preserves homogeneous composition. -/
theorem tensorPresheafMap_comp (K : Complex (J := J) (O := O))
    {M N P : Modules K} {i j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) N P j)
    (f : DifferentialGradedModule.GradedHom (endDGA K) M N i) :
    presheafMap K (DifferentialGradedModule.gradedHomComp g f) =
      Cochain.comp (presheafMap K f) (presheafMap K g) rfl := by
  apply Cochain.ext
  intro n t hnt
  subst t
  change termMap K (DifferentialGradedModule.gradedHomComp g f) n ≫ eqToHom _ =
    (termMap K f n ≫ eqToHom _) ≫
      (termMap K g (n + i) ≫ eqToHom (congrArg (term K P) (add_assoc n i j)))
  simp only [eqToHom_refl, Category.comp_id]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  letI : ∀ k, Module ℤ (Family K M U k) := fun k ↦ (Family K M U k).isModule
  letI : ∀ k, Module ℤ (Family K N U k) := fun k ↦ (Family K N U k).isModule
  letI : ∀ k, Module ℤ (Family K P U k) := fun k ↦ (Family K P U k).isModule
  have h : ModuleCat.ofHom (X := Family K M U n) (Y := Family K P U (n + (i + j)))
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
        (DifferentialGradedModule.gradedHomComp g f) n) =
      ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + i))
        (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) f n) ≫
      ModuleCat.ofHom (X := Family K N U (n + i)) (Y := Family K P U ((n + i) + j))
        (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g (n + i)) ≫
      eqToHom (congrArg (Family K P U) (add_assoc n i j)) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change _ = (eqToHom (congrArg (Family K P U) (add_assoc (p + q) i j)))
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g ((p + q) + i)
        (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)))
    rw [moduleCast_apply (Family K P U) (add_assoc (p + q) i j)]
    change DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
        (DifferentialGradedModule.gradedHomComp g f) (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x) =
      cast (congrArg (fun k ↦ (Family K P U k : Type (max u v w))) (add_assoc (p + q) i j))
        (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g ((p + q) + i)
          (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) f (p + q)
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)))
    rw [DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      tensorApply_cast (fun k z ↦ DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g k z)
        (DifferentialGradedModule.TensorProduct.mapDegree p q (p + q) i rfl),
      DifferentialGradedModule.TensorProduct.mapLinear_tmul,
      DifferentialGradedModule.gradedHomComp_apply, ModuleCat.castLinearMap_apply]
    change cast _ (DifferentialGradedModule.TensorProduct.tmul P (sectionModule K U)
        (cast (congrArg (fun k ↦ (P.X k : Type (max u v w))) (add_assoc p i j))
          (g (p + i) (f p m))) x) = _
    rw [tensorApply_cast (fun k m ↦
      DifferentialGradedModule.TensorProduct.tmul P (sectionModule K U) (p := k) m x),
      cast_cast, cast_cast, cast_cast]
    all_goals omega
  have hz := congrArg (fun f : Family K M U n ⟶ Family K P U (n + (i + j)) ↦ f z) h
  change DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
      (DifferentialGradedModule.gradedHomComp g f) n z =
    ((eqToHom (congrArg (term K P) (add_assoc n i j))).app U)
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g (n + i)
        (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) f n z))
  rw [termCast_apply K P U (add_assoc n i j)]
  change DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U)
      (DifferentialGradedModule.gradedHomComp g f) n z =
    (eqToHom (congrArg (Family K P U) (add_assoc n i j)))
      (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) g (n + i)
        (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule K U) f n z)) at hz
  rwa [moduleCast_apply (Family K P U) (add_assoc n i j)] at hz

section

open DifferentialGradedModule.TensorProduct

private theorem differential_tmul' (K : Complex (J := J) (O := O)) (U : Cᵒᵖ)
    (M : Modules K) (p q : ℤ) (m : M.X p) (x : (sectionModule K U).X q) :
    DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) (p + q)
        (tmul M (sectionModule K U) m x) =
      cast (congrArg (fun n ↦ (Family K M U n : Type (max u v w)))
        (differentialLeftDegree p q)) (tmul M (sectionModule K U) (M.d p m) x) +
      (p.negOnePow : ℤ) • cast (congrArg (fun n ↦ (Family K M U n : Type (max u v w)))
        (differentialRightDegree p q)) (tmul M (sectionModule K U) m ((sectionModule K U).d q x)) := by
  letI : Module ℤ (Family K M U ((p + q) + 1)) := (Family K M U ((p + q) + 1)).isModule
  have h := d_tmul M (sectionModule K U) p q m x
  rw [complex_d] at h
  rw [Int.cast_smul_eq_zsmul ℤ] at h
  exact h

private theorem cast_sub' {F : ℤ → Type*} [∀ n, AddGroup (F n)]
    {i j : ℤ} (h : i = j) (x y : F i) :
    cast (congrArg F h) (x - y) = cast (congrArg F h) x - cast (congrArg F h) y := by
  subst j
  rfl

private theorem cast_zsmul' {F : ℤ → Type*} [∀ n, AddGroup (F n)]
    {i j : ℤ} (h : i = j) (r : ℤ) (x : F i) :
    cast (congrArg F h) (r • x) = r • cast (congrArg F h) x := by
  subst j
  rfl

private theorem mapLinear_d_aux (K : Complex (J := J) (O := O)) (U : Cᵒᵖ)
    {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j)
    (n : ℤ) (z : Family K M U n) :
    cast (congrArg (fun k ↦ (Family K N U k : Type (max u v w))) (add_assoc n j 1).symm)
        (mapLinear (sectionModule K U) (DifferentialGradedModule.gradedHomDifferential j g) n z) =
      DifferentialGradedModule.TensorProduct.differential N (sectionModule K U) (n + j)
        (mapLinear (sectionModule K U) g n z) +
      ((j + 1).negOnePow : ℤ) •
        cast (congrArg (fun k ↦ (Family K N U k : Type (max u v w))) (add_right_comm n 1 j))
          (mapLinear (sectionModule K U) g (n + 1)
            (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n z)) := by
  letI : ∀ k, Module ℤ (Family K M U k) := fun k ↦ (Family K M U k).isModule
  letI : ∀ k, Module ℤ (Family K N U k) := fun k ↦ (Family K N U k).isModule
  letI : ∀ k, Module ℤ (N.X k) := fun k ↦ (N.X k).isModule
  have he : ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + (j + 1)))
      (mapLinear (sectionModule K U) (DifferentialGradedModule.gradedHomDifferential j g) n) ≫
        eqToHom (congrArg (Family K N U) (add_assoc n j 1).symm) =
      ModuleCat.ofHom (X := Family K M U n) (Y := Family K N U (n + j))
        (mapLinear (sectionModule K U) g n) ≫
      ModuleCat.ofHom (X := Family K N U (n + j)) (Y := Family K N U ((n + j) + 1))
        (DifferentialGradedModule.TensorProduct.differential N (sectionModule K U) (n + j)) +
      ((j + 1).negOnePow : ℤ) •
        (ModuleCat.ofHom (X := Family K M U n) (Y := Family K M U (n + 1))
          (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n) ≫
        ModuleCat.ofHom (X := Family K M U (n + 1)) (Y := Family K N U ((n + 1) + j))
          (mapLinear (sectionModule K U) g (n + 1)) ≫
        eqToHom (congrArg (Family K N U) (add_right_comm n 1 j))) := by
    apply family_hom_ext M (sectionModule K U)
    intro p q hpq m x
    subst n
    simp only [cast_eq]
    change (eqToHom (congrArg (Family K N U) (add_assoc (p + q) j 1).symm))
      (mapLinear (sectionModule K U) (DifferentialGradedModule.gradedHomDifferential j g) (p + q)
        (tmul M (sectionModule K U) m x)) =
      DifferentialGradedModule.TensorProduct.differential N (sectionModule K U) ((p + q) + j)
        (mapLinear (sectionModule K U) g (p + q) (tmul M (sectionModule K U) m x)) +
      ((j + 1).negOnePow : ℤ) •
        (eqToHom (congrArg (Family K N U) (add_right_comm (p + q) 1 j)))
          (mapLinear (sectionModule K U) g ((p + q) + 1)
            (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) (p + q)
              (tmul M (sectionModule K U) m x)))
    rw [moduleCast_apply (Family K N U) (add_assoc (p + q) j 1).symm,
      moduleCast_apply (Family K N U) (add_right_comm (p + q) 1 j)]
    change cast (congrArg (fun k ↦ (Family K N U k : Type (max u v w)))
        (add_assoc (p + q) j 1).symm)
        (mapLinear (sectionModule K U) (DifferentialGradedModule.gradedHomDifferential j g) (p + q)
          (tmul M (sectionModule K U) m x)) =
      DifferentialGradedModule.TensorProduct.differential N (sectionModule K U) ((p + q) + j)
        (mapLinear (sectionModule K U) g (p + q) (tmul M (sectionModule K U) m x)) +
      ((j + 1).negOnePow : ℤ) •
        cast (congrArg (fun k ↦ (Family K N U k : Type (max u v w))) (add_right_comm (p + q) 1 j))
          (mapLinear (sectionModule K U) g ((p + q) + 1)
            (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) (p + q)
              (tmul M (sectionModule K U) m x)))
    rw [mapLinear_tmul, mapLinear_tmul,
      tensorApply_cast (fun k z ↦ DifferentialGradedModule.TensorProduct.differential N (sectionModule K U) k z)
        (mapDegree p q (p + q) j rfl),
      differential_tmul', differential_tmul', map_add, map_zsmul,
      tensorApply_cast (fun k z ↦ mapLinear (sectionModule K U) g k z) (differentialLeftDegree p q),
      tensorApply_cast (fun k z ↦ mapLinear (sectionModule K U) g k z) (differentialRightDegree p q),
      mapLinear_tmul, mapLinear_tmul]
    rw [DifferentialGradedModule.gradedHomDifferential_apply]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ModuleCat.castLinearMap_apply]
    simp only [Int.cast_smul_eq_zsmul ℤ]
    change cast _ (cast _ (tmul N (sectionModule K U)
      (cast (congrArg (fun k ↦ (N.X k : Type (max u v w)))
          (DifferentialGradedModule.gradedHom_differential_left_index p j)) (N.d (p + j) (g p m)) -
        (j.negOnePow : ℤ) • cast (congrArg (fun k ↦ (N.X k : Type (max u v w)))
          (DifferentialGradedModule.gradedHom_differential_right_index p j)) (g (p + 1) (M.d p m))) x)) = _
    rw [show tmul N (sectionModule K U)
        (cast (congrArg (fun k ↦ (N.X k : Type (max u v w)))
          (DifferentialGradedModule.gradedHom_differential_left_index p j)) (N.d (p + j) (g p m)) -
        (j.negOnePow : ℤ) • cast (congrArg (fun k ↦ (N.X k : Type (max u v w)))
          (DifferentialGradedModule.gradedHom_differential_right_index p j)) (g (p + 1) (M.d p m))) x = _ from
        map_sub (tmulLeft N (sectionModule K U) x) _ _]
    rw [map_zsmul]
    change cast _ (cast _
      (tmul N (sectionModule K U)
        (cast (congrArg (fun k ↦ (N.X k : Type (max u v w)))
          (DifferentialGradedModule.gradedHom_differential_left_index p j)) (N.d (p + j) (g p m))) x -
      (j.negOnePow : ℤ) • tmul N (sectionModule K U)
        (cast (congrArg (fun k ↦ (N.X k : Type (max u v w)))
          (DifferentialGradedModule.gradedHom_differential_right_index p j)) (g (p + 1) (M.d p m))) x)) = _
    rw [tensorApply_cast (fun k m ↦ tmul N (sectionModule K U) (p := k) m x)
        (DifferentialGradedModule.gradedHom_differential_left_index p j),
      tensorApply_cast (fun k m ↦ tmul N (sectionModule K U) (p := k) m x)
        (DifferentialGradedModule.gradedHom_differential_right_index p j)]
    simp only [cast_cast]
    have hL : (p + (j + 1)) + q = ((p + q) + j) + 1 := by omega
    have hR : ((p + j) + q) + 1 = ((p + q) + j) + 1 := by omega
    have hS : ((p + q) + 1) + j = ((p + q) + j) + 1 := by omega
    rw [cast_sub' (F := fun k ↦ (Family K N U k : Type (max u v w))) hL,
      tensorCast_add (fun k ↦ (Family K N U k : Type (max u v w))) hR,
      tensorCast_add (fun k ↦ (Family K N U k : Type (max u v w))) hS]
    rw [cast_zsmul' (F := fun k ↦ (Family K N U k : Type (max u v w))) hL,
      cast_zsmul' (F := fun k ↦ (Family K N U k : Type (max u v w))) hR,
      cast_zsmul' (F := fun k ↦ (Family K N U k : Type (max u v w))) hS]
    simp only [cast_cast]
    rw [Int.negOnePow_succ]
    simp only [Units.val_neg, neg_zsmul, zsmul_add]
    rw [Int.negOnePow_add]
    simp only [Units.val_mul]
    simp only [mul_zsmul, mul_comm]
    abel_nf
    all_goals omega
  have hz := congrArg (fun f : Family K M U n ⟶ Family K N U ((n + j) + 1) ↦ f z) he
  change (eqToHom (congrArg (Family K N U) (add_assoc n j 1).symm))
    (mapLinear (sectionModule K U) (DifferentialGradedModule.gradedHomDifferential j g) n z) =
      DifferentialGradedModule.TensorProduct.differential N (sectionModule K U) (n + j)
        (mapLinear (sectionModule K U) g n z) +
      ((j + 1).negOnePow : ℤ) •
        (eqToHom (congrArg (Family K N U) (add_right_comm n 1 j)))
          (mapLinear (sectionModule K U) g (n + 1)
            (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n z)) at hz
  rw [moduleCast_apply (Family K N U) (add_assoc n j 1).symm,
    moduleCast_apply (Family K N U) (add_right_comm n 1 j)] at hz
  simpa only [Int.cast_smul_eq_zsmul] using hz

/-- The presheaf tensor construction commutes with the Hom-complex differential. -/
theorem tensorPresheafMap_d (K : Complex (J := J) (O := O))
    {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) :
    presheafMap K (DifferentialGradedModule.gradedHomDifferential j g) =
      δ j (j + 1) (presheafMap K g) := by
  apply Cochain.ext
  intro n t hnt
  have ht : t = ((n + j) + 1) := by omega
  subst ht
  rw [δ_v j (j + 1) rfl _ n ((n + j) + 1) (by omega)
    (n + j) (n + 1) (by omega) rfl]
  rw [show (presheafComplex K N).d (n + j) ((n + j) + 1) =
      SheafOfModules.RingedSite.TensorWithObject.differential K N (n + j) from
        CochainComplex.of_d _ _ (n + j),
    show (presheafComplex K M).d n (n + 1) =
      SheafOfModules.RingedSite.TensorWithObject.differential K M n from
        CochainComplex.of_d _ _ n]
  change termMap K (DifferentialGradedModule.gradedHomDifferential j g) n ≫
    eqToHom (congrArg (term K N) (add_assoc n j 1).symm) =
      (termMap K g n ≫ eqToHom _) ≫
        SheafOfModules.RingedSite.TensorWithObject.differential K N (n + j) +
      ((j + 1).negOnePow : ℤ) • SheafOfModules.RingedSite.TensorWithObject.differential K M n ≫
        (termMap K g (n + 1) ≫ eqToHom (congrArg (term K N) (add_right_comm n 1 j)))
  simp only [eqToHom_refl, Category.comp_id]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hz := mapLinear_d_aux K U g n z
  rw [PresheafOfModules.add_app, PresheafOfModules.zsmul_app]
  change ((eqToHom (congrArg (term K N) (add_assoc n j 1).symm)).app U)
      (mapLinear (sectionModule K U) (DifferentialGradedModule.gradedHomDifferential j g) n z) =
    DifferentialGradedModule.TensorProduct.differential N (sectionModule K U) (n + j)
      (mapLinear (sectionModule K U) g n z) +
    ((j + 1).negOnePow : ℤ) •
      (show Family K N U ((n + j) + 1) from
      ((eqToHom (congrArg (term K N) (add_right_comm n 1 j))).app U)
        (mapLinear (sectionModule K U) g (n + 1)
          (DifferentialGradedModule.TensorProduct.differential M (sectionModule K U) n z)))
  rw [termCast_apply K N U (add_assoc n j 1).symm,
    termCast_apply K N U (add_right_comm n 1 j)]
  exact hz

end

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 22.35.1 (09LV) (1): for a complex `K` of modules on a ringed site, sectionwise relative
tensor product followed by module sheafification gives the DG functor
`- ⊗_(endDGA K) K`. -/
@[stacks 09LV "tensor with a complex over its endomorphism DGA"]
def tensorFunctor (K : Complex (J := J) (O := O)) :
    DgFunctor ℤ (Modules K) (Complex (J := J) (O := O)) where
  obj := obj K
  map := map K
  map_add := tensorMap_add K
  map_smul := by
    intro M N j r g
    letI : Module ℤ (M ⟶[j] N) := homModule (R := ℤ) M N j
    letI : Module ℤ ((obj K M) ⟶[j] (obj K N)) :=
      homModule (R := ℤ) (obj K M) (obj K N) j
    let f : (M ⟶[j] N) →+ ((obj K M) ⟶[j] (obj K N)) :=
      AddMonoidHom.mk' (map K) (tensorMap_add K)
    simpa only [Int.cast_id, f, AddMonoidHom.mk'_apply] using
      (map_intCast_smul f ℤ ℤ r g)
  map_d := by
    intro M N j g
    change (presheafMap K (DifferentialGradedModule.gradedHomDifferential j g)).map
      (moduleSheafification.{u, v, w, max u v w} O) = δ j (j + 1) ((presheafMap K g).map (moduleSheafification.{u, v, w, max u v w} O))
    rw [tensorPresheafMap_d, δ_map]
  map_id := by
    intro M
    change (presheafMap K (DifferentialGradedModule.gradedHomId M)).map
      (moduleSheafification.{u, v, w, max u v w} O) = Cochain.ofHom (𝟙 _)
    rw [tensorPresheafMap_id, Cochain.map_ofHom, CategoryTheory.Functor.map_id]
  map_comp := by
    intro M N P i j g f
    change (presheafMap K (DifferentialGradedModule.gradedHomComp g f)).map
      (moduleSheafification.{u, v, w, max u v w} O) =
      Cochain.comp ((presheafMap K f).map (moduleSheafification.{u, v, w, max u v w} O))
        ((presheafMap K g).map (moduleSheafification.{u, v, w, max u v w} O)) rfl
    rw [tensorPresheafMap_comp, Cochain.map_comp]

/-- Tensoring with `K` sends a right DG module to its explicitly sheafified sectionwise
relative tensor complex. -/
@[simp, stacks 09LV "object formula for tensoring with a complex"]
theorem tensorFunctor_obj (K : Complex (J := J) (O := O)) (M : Modules K) :
    (tensorFunctor K).obj M = obj K M := by rfl

/-- The homogeneous map of tensoring with `K` is the sheafified sectionwise relative tensor
map. -/
@[simp, stacks 09LV "map formula for tensoring with a complex"]
theorem tensorFunctor_map (K : Complex (J := J) (O := O))
    {M N : Modules K} {j : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M N j) :
    (tensorFunctor K).map g = map K g := by rfl

set_option maxHeartbeats 800000 in
/-- Tensor-unit evaluation commutes with the local structure-ring action. -/
theorem regularTensorEvaluation_smul (K : Complex (J := J) (O := O))
    (U : Cᵒᵖ) (n : ℤ) (r : (ringSheaf J O).obj.obj U)
    (z : Family K (endDGA K).regularModule U n) :
    ModuleCat.Hom.hom ((DifferentialGradedModule.TensorProduct.regularTensorIso
      (sectionModule K U)).hom.f n) (r • z) =
      scalarValue K U n r (ModuleCat.Hom.hom
        ((DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f n) z) := by
  have h :
      (DifferentialGradedModule.TensorProduct.mapLeft (endDGA K).regularModule
        (scalarAction K U r)).f n ≫
          (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f n =
      (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f n ≫
        ModuleCat.ofHom ((scalarAction K U r).hom n) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext
      (endDGA K).regularModule (sectionModule K U)
    intro p q hpq a x
    subst n
    simp only [cast_eq]
    change (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f (p + q)
        ((DifferentialGradedModule.TensorProduct.mapLeft (endDGA K).regularModule
          (scalarAction K U r)).f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul (endDGA K).regularModule (sectionModule K U) a x)) =
      (scalarAction K U r).hom (p + q)
        ((DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f (p + q)
          (DifferentialGradedModule.TensorProduct.tmul (endDGA K).regularModule (sectionModule K U) a x))
    erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
      DifferentialGradedModule.TensorProduct.regularTensorIso_hom_tmul,
      DifferentialGradedModule.TensorProduct.regularTensorIso_hom_tmul]
    exact ((scalarAction K U r).comm_smul p q a x).symm
  exact congrArg (fun f : Family K (endDGA K).regularModule U n ⟶ Section K U n ↦ f z) h

/-- The tensor-unit isomorphism on one open and in one degree, with its recovered
`O(U)`-linear structure. -/
@[stacks 09LV "sectionwise tensor-unit isomorphism"]
def regularTermIso (K : Complex (J := J) (O := O)) (U : Cᵒᵖ) (n : ℤ) :
    (term K (endDGA K).regularModule n).obj U ≅ (K.X n).val.obj U where
  hom := ModuleCat.ofHom
    { toFun := fun x ↦ ModuleCat.Hom.hom
        ((DifferentialGradedModule.TensorProduct.regularTensorIso
          (sectionModule K U)).hom.f n) x
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := regularTensorEvaluation_smul K U n }
  inv := ModuleCat.ofHom
    { toFun := fun x ↦ ModuleCat.Hom.hom
        ((DifferentialGradedModule.TensorProduct.regularTensorIso
          (sectionModule K U)).inv.f n) x
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r x
        let e := DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)
        have hleft (y : Family K (endDGA K).regularModule U n) :
            e.inv.f n (e.hom.f n y) = y :=
          congrArg (fun f :
            DifferentialGradedModule.TensorProduct.complex (endDGA K).regularModule (sectionModule K U) ⟶
              DifferentialGradedModule.TensorProduct.complex (endDGA K).regularModule (sectionModule K U) ↦
              f.f n y) e.hom_inv_id
        have hright : e.hom.f n (e.inv.f n x) = x :=
          congrArg (fun f : (sectionModule K U).toCochainComplex ⟶
            (sectionModule K U).toCochainComplex ↦ f.f n x) e.inv_hom_id
        change e.inv.f n (scalarValue K U n r x) =
          familyAction K (endDGA K).regularModule U n r (e.inv.f n x)
        calc
          e.inv.f n (scalarValue K U n r x) =
              e.inv.f n (scalarValue K U n r (e.hom.f n (e.inv.f n x))) := by rw [hright]
          _ = e.inv.f n (e.hom.f n
              (familyAction K (endDGA K).regularModule U n r (e.inv.f n x))) := by
            exact congrArg (fun y : Section K U n ↦ e.inv.f n y)
              (regularTensorEvaluation_smul K U n r (e.inv.f n x)).symm
          _ = _ := hleft _ }
  hom_inv_id := by
    apply ModuleCat.hom_ext
    ext x
    have h := congrArg (fun f :
        DifferentialGradedModule.TensorProduct.complex (endDGA K).regularModule (sectionModule K U) ⟶
          DifferentialGradedModule.TensorProduct.complex (endDGA K).regularModule (sectionModule K U) ↦
        ModuleCat.Hom.hom (f.f n) x)
      (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom_inv_id
    exact h
  inv_hom_id := by
    apply ModuleCat.hom_ext
    ext x
    have h := congrArg (fun f :
        (sectionModule K U).toCochainComplex ⟶ (sectionModule K U).toCochainComplex ↦
        ModuleCat.Hom.hom (f.f n) x)
      (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).inv_hom_id
    exact h

set_option maxHeartbeats 800000 in
/-- The sectionwise tensor-unit isomorphism as an isomorphism of module presheaves. -/
@[stacks 09LV "presheaf tensor-unit isomorphism"]
def regularPresheafTermIso (K : Complex (J := J) (O := O)) (n : ℤ) :
    term K (endDGA K).regularModule n ≅ (K.X n).val :=
  PresheafOfModules.isoMk (fun U ↦ regularTermIso K U n) (by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have h : (DifferentialGradedModule.TensorProduct.mapLeft (endDGA K).regularModule
        (restriction K f)).f n ≫
          (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K V)).hom.f n =
        (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f n ≫
          ModuleCat.ofHom ((restriction K f).hom n) := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext
        (endDGA K).regularModule (sectionModule K U)
      intro p q hpq a x
      subst n
      simp only [cast_eq]
      change (DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K V)).hom.f (p + q)
          ((DifferentialGradedModule.TensorProduct.mapLeft (endDGA K).regularModule (restriction K f)).f (p + q)
            (DifferentialGradedModule.TensorProduct.tmul (endDGA K).regularModule (sectionModule K U) a x)) =
        (restriction K f).hom (p + q)
          ((DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.f (p + q)
            (DifferentialGradedModule.TensorProduct.tmul (endDGA K).regularModule (sectionModule K U) a x))
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.regularTensorIso_hom_tmul,
        DifferentialGradedModule.TensorProduct.regularTensorIso_hom_tmul]
      exact ((restriction K f).comm_smul p q a x).symm
    have hz := congrArg (fun g : Family K (endDGA K).regularModule U n ⟶ Section K V n ↦ g z) h
    exact hz)

/-- Before sheafification, tensoring the regular module with `K` recovers the underlying
module-presheaf complex of `K`. -/
@[stacks 09LV "presheaf-level tensor-unit comparison"]
def regularPresheafIso (K : Complex (J := J) (O := O)) :
    presheafComplex K (endDGA K).regularModule ≅ underlyingComplex O K :=
  HomologicalComplex.Hom.isoOfComponents (regularPresheafTermIso K) (by
    intro i j hij
    have hj : i + 1 = j := hij
    subst j
    have hdP : (presheafComplex K (endDGA K).regularModule).d i (i + 1) =
        differential K (endDGA K).regularModule i :=
      CochainComplex.of_d _ _ i
    rw [hdP]
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := congrArg (fun f : Family K (endDGA K).regularModule U i ⟶ Section K U (i + 1) ↦ f x)
      ((DifferentialGradedModule.TensorProduct.regularTensorIso (sectionModule K U)).hom.comm i (i + 1))
    have hd : (sectionModule K U).toCochainComplex.d i (i + 1) =
        ModuleCat.ofHom ((sectionModule K U).d i) :=
      CochainComplex.of_d (sectionModule K U).X
        (fun n ↦ ModuleCat.ofHom ((sectionModule K U).d n)) i
    rw [hd, DifferentialGradedModule.TensorProduct.complex_d] at h
    exact h)

set_option maxHeartbeats 800000 in
/-- Degreewise module sheafification of the underlying presheaf complex recovers `K`. -/
@[stacks 09LV "sheafification bridge for the tensor unit"]
def sheafifiedUnderlyingIso (K : Complex (J := J) (O := O)) :
    ((moduleSheafification.{u, v, w, max u v w} O).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (underlyingComplex O K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ moduleSheafificationValIso.{u, v, w, max u v w} O (K.X n)) (by
      intro i j hij
      have h := (Functor.whiskerRight (ValRestriction.natTrans.{u, v, w, max u v w} O) (moduleSheafification.{u, v, w, max u v w} O) ≫
        moduleSheafificationCounit.{u, v, w, max u v w} O).naturality (K.d i j)
      exact h.symm)

/-- Lemma 22.35.1 (09LV) (2): the tensor DG functor sends the regular endomorphism module to
the original complex `K`. -/
@[stacks 09LV "the regular endomorphism module maps to the original complex"]
def objRegularIso (K : Complex (J := J) (O := O)) :
    (tensorFunctor K).obj (endDGA K).regularModule ≅ K :=
  ((moduleSheafification.{u, v, w, max u v w} O).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (regularPresheafIso K) ≪≫
    sheafifiedUnderlyingIso K

/-- Lemma 22.35.1 (09LV) (3): tensoring with `K` over its endomorphism DGA preserves arbitrary
direct sums. -/
@[stacks 09LV "tensor with a complex preserves arbitrary direct sums"]
instance preservesCoproducts (K : Complex (J := J) (O := O)) (ι : Type z) :
    PreservesColimitsOfShape (Discrete ι) (tensorFunctor K).mapComp := sorry

end SheafOfModules.RingedSite.TensorWithObject
