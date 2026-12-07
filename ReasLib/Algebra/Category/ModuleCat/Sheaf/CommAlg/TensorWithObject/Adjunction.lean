module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CommAlg.TensorWithObject
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Complex

/-!
# Tensor-representable adjunction over an algebra sheaf

This file constructs the coefficient-linear currying equivalence for sectionwise relative
tensoring over `endDGA K`.  The presheaf-level construction is integral, while the final
homogeneous Hom equivalence records the canonical linearity over the coefficient ring `R`.
It then descends the equivalence to closed maps and enriched homotopy categories.
-/

@[expose] public section

noncomputable section

universe r u v w z

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory SheafOfModules.CommAlg
open SheafOfModules.RingedSite.ModuleSheafification
open SheafOfModules.RingedSite
  (moduleSheafificationHomEquiv moduleSheafificationHomEquiv_apply
    moduleSheafificationAdjunction valRestrictionIso)

set_option backward.isDefEq.respectTransparency false

namespace SheafOfModules.CommAlg.TensorWithObject

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} R) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]
variable {O : Sheaf J (CommAlgCat.{w} R)}

omit [HasWeakSheafify J AddCommGrpCat.{max u z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}] in
private theorem family_base_smul (K : Complex.{r, u, v, w, max u z} O)
    (M : Modules K) (U : Cᵒᵖ) (n : ℤ) (r : R) (x : Family.{r, u, v, w, z} K M U n) :
    SheafOfModules.CommAlg.baseRingHom O U r • x = r • x := by
  have h : ModuleCat.ofHom (DifferentialGradedModule.TensorProduct.mapLeftLinear M
      (scalarAction.{r, u, v, w, z} K U (SheafOfModules.CommAlg.baseRingHom O U r)) n) =
      ModuleCat.ofHom (r • (LinearMap.id : Family.{r, u, v, w, z} K M U n →ₗ[R] Family.{r, u, v, w, z} K M U n)) := by
    apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule.{r, u, v, w, z} K U)
    intro p q hpq m y
    subst n
    simp only [cast_eq]
    change DifferentialGradedModule.TensorProduct.mapLeftLinear M
      (scalarAction.{r, u, v, w, z} K U (SheafOfModules.CommAlg.baseRingHom O U r)) (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m y) =
      r • DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m y
    rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
    exact (DifferentialGradedModule.TensorProduct.tmulRight M (sectionModule.{r, u, v, w, z} K U) m).map_smul r y
  exact congrArg (fun f ↦ f x) h

/-- Pure tensor formation after fixing a homogeneous right-module element, as a morphism of
module presheaves in the remaining section variable. -/
@[stacks 09LY "pure tensors in the arbitrary-ring sectionwise construction"]
def tmulPresheaf (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (p q : ℤ) (m : M.X p) : (K.X q).val ⟶ term.{r, u, v, w, z} K M (p + q) where
  app U := ModuleCat.ofHom
    { toFun := fun x ↦
        DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x
      map_add' := (DifferentialGradedModule.TensorProduct.tmulRight
        M (sectionModule.{r, u, v, w, z} K U) m).map_add
      map_smul' := by
        intro r x
        change DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m
          (r • x) = DifferentialGradedModule.TensorProduct.mapLeftLinear M
            (scalarAction.{r, u, v, w, z} K U r) (p + q)
              (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x)
        rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
        rfl }
  naturality := by
    intro U V f
    ext x
    change DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K V) m
      ((K.X q).val.map f x) =
        DifferentialGradedModule.TensorProduct.mapLeftLinear M (restriction.{r, u, v, w, z} K f) (p + q)
          (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x)
    rw [DifferentialGradedModule.TensorProduct.mapLeftLinear_tmul]
    rfl

/-- Reassociation of the target degree in sectionwise homogeneous currying. -/
@[stacks 09LY "degree reassociation for arbitrary-ring currying"]
theorem curryDegree (p q k n : ℤ) (h : q + (p + k) = n) :
    (p + q) + k = n := by omega

/-- Curry a presheaf cochain after fixing a homogeneous element of the right DG module. -/
@[stacks 09LY "arbitrary-ring sectionwise curried cochain"]
def curryCochain (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {k : ℤ}
    (f : Cochain (presheafComplex.{r, u, v, w, z} K M)
      (underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) X) k)
    (p : ℤ) (m : M.X p) : Cochain K X (p + k) :=
  Cochain.mk fun q n h ↦
    (SheafOfModules.fullyFaithfulForget
      (CategoryTheory.Sheaf.CommAlg.ring O)).preimage
        (tmulPresheaf.{r, u, v, w, z} K M p q m ≫ f.v (p + q) n (curryDegree p q k n h))

set_option maxHeartbeats 1600000 in
/-- Homogeneous currying in one fixed degree of the right DG module. -/
@[stacks 09LY "linear component of arbitrary-ring sectionwise currying"]
def curryComponent (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {k : ℤ}
    (f : Cochain (presheafComplex.{r, u, v, w, z} K M)
      (underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) X) k)
    (p : ℤ) : M.X p →ₗ[R] (representableModule K X).X (p + k) where
  toFun := curryCochain.{r, u, v, w, z} K M X f p
  map_add' := by
    intro m₁ m₂
    apply Cochain.ext
    intro q n hqn
    ext U x
    obtain rfl : n = (p + q) + k := by omega
    change ((f.v (p + q) ((p + q) + k) rfl).app U).hom
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) (m₁ + m₂) x) = _
    rw [show DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U)
        (m₁ + m₂) x =
        DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m₁ x +
          DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m₂ x from
      (DifferentialGradedModule.TensorProduct.tmulLeft M (sectionModule K U) x).map_add _ _]
    exact ((f.v (p + q) ((p + q) + k) rfl).app U).hom.map_add _ _
  map_smul' := by
    intro r m
    apply Cochain.ext
    intro q n h
    apply SheafOfModules.hom_ext
    ext U x
    letI : Module ((CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U)
        (Family.{r, u, v, w, z} K M U (p + q)) :=
      familyModule.{r, u, v, w, z} K M U (p + q)
    change (f.v (p + q) n (curryDegree p q _ n h)).app U
      (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) (r • m) x) =
        ((r • (curryCochain.{r, u, v, w, z} K M X f p m).v q n h).val.app U) x
    have ht := (DifferentialGradedModule.TensorProduct.tmulLeft
      M (sectionModule.{r, u, v, w, z} K U) x).map_smul r m
    change DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) (r • m) x =
      r • DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x at ht
    rw [ht, ← family_base_smul.{r, u, v, w, z} K M U (p + q) r
      (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x)]
    exact (((f.v (p + q) n (curryDegree p q _ n h)).app U).hom.map_smul
      (SheafOfModules.CommAlg.baseRingHom O U r) _).trans
        (SheafOfModules.CommAlg.smul_app_apply O r
          ((curryCochain.{r, u, v, w, z} K M X f p m).v q n h) U x).symm

omit [HasWeakSheafify J AddCommGrpCat.{max u z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}] in
/-- Changing the degree of a cochain preserves its components. -/
theorem cochainDegreeCast_v (K X : Complex.{r, u, v, w, max u z} O)
    {i j : ℤ} (e : i = j) (f : Cochain K X i)
    (p q : ℤ) (h : p + j = q) :
    (cast (congrArg (fun n ↦ Cochain K X n) e) f).v p q h =
      f.v p q (by omega) := by
  subst j
  rfl

omit [HasWeakSheafify J AddCommGrpCat.{max u z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}] in
/-- The right representable action evaluates by precomposition, in any target degree. -/
theorem representableAction_v (K X : Complex.{r, u, v, w, max u z} O)
    (s i : ℤ) (f : Cochain K X s) (a : (endDGA K).X i)
    (q r : ℤ) (h : q + (s + i) = r) :
    ((representableModule K X).smul s i f a : Cochain K X (s + i)).v q r h =
      (a : Cochain K K i).v q (i + q) (add_comm q i) ≫
        f.v (i + q) r (by omega) := by
  change (castHom (add_comm i s)
    (Cochain.comp (a : Cochain K K i) f rfl)).v q r h = _
  rw [← cast_eq_castHom, cochainDegreeCast_v K X (add_comm i s), Cochain.comp_v _ _ rfl q (i + q) r
    (add_comm q i) (by omega)]

omit [HasWeakSheafify J AddCommGrpCat.{max u z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}] in
/-- Transport of the value of a cochain is composition with the target degree equality. -/
theorem cochainValue_cast (K X : Complex.{r, u, v, w, max u z} O) (U : Cᵒᵖ)
    {k : ℤ} (f : Cochain K X k) (q r t : ℤ) (h : q + k = r) (e : r = t)
    (x : Section.{r, u, v, w, z} K U q) :
    cast (congrArg (fun n ↦ (Section.{r, u, v, w, z} X U n : Type (max u z))) e)
        ((f.v q r h).val.app U x) =
      (f.v q t (h.trans e)).val.app U x := by
  subst t
  rfl

set_option maxHeartbeats 1600000 in
/-- Curry a homogeneous map from the sectionwise tensor presheaf complex. -/
@[stacks 09LY "arbitrary-ring homogeneous tensor-representable currying"]
def curry (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {k : ℤ}
    (f : Cochain (presheafComplex.{r, u, v, w, z} K M)
      (underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) X) k) :
    DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k :=
  ⟨curryComponent.{r, u, v, w, z} K M X f, by
    intro p i m a
    change curryCochain.{r, u, v, w, z} K M X f (p + i) (M.smul p i m a) =
      cast (congrArg (fun n ↦ Cochain K X n)
        (DifferentialGradedModule.gradedHom_smul_index p i k))
        ((representableModule K X).smul (p + k) i (curryCochain.{r, u, v, w, z} K M X f p m) a)
    apply Cochain.ext
    intro q r h
    rw [cochainDegreeCast_v K X (DifferentialGradedModule.gradedHom_smul_index p i k),
      representableAction_v]
    apply (SheafOfModules.fullyFaithfulForget (CategoryTheory.Sheaf.CommAlg.ring O)).map_injective
    simp only [curryCochain, Cochain.mk_v, Functor.FullyFaithful.map_preimage,
      Functor.map_comp]
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f.v ((p + i) + q) r _).app U
      (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) (M.smul p i m a) x) =
      (f.v (p + (i + q)) r _).app U
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m
          (((a : Cochain K K i).v q (i + q) (add_comm q i)).val.app U x))
    rw [DifferentialGradedModule.TensorProduct.tmul_smul]
    have hs (s t : ℤ) (e : s = t) (ht : t + k = r) (z : Family.{r, u, v, w, z} K M U s) :
        (f.v t r ht).app U
            (cast (congrArg (fun n ↦ (Family.{r, u, v, w, z} K M U n : Type (max u z))) e) z) =
          (f.v s r (by omega)).app U z := by
      subst t
      rfl
    erw [hs (p + (i + q)) ((p + i) + q) (add_assoc p i q).symm (by omega)]
    have ha : (sectionModule.{r, u, v, w, z} K U).smul i q a x =
        ((a : Cochain K K i).v q (i + q) (add_comm q i)).val.app U x := by
      change actionValue K U i q a x = _
      exact congrArg (fun f : K.X q ⟶ K.X (i + q) ↦ f.val.app U x)
        (Cochain.v_comp_XIsoOfEq_hom (a : Cochain K K i)
          q (q + i) (i + q) rfl (add_comm q i))
    exact congrArg (fun y ↦ (f.v (p + (i + q)) r (by omega)).app U
      (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m y)) ha⟩

/-- Reassociation of source and target degrees in sectionwise homogeneous uncurrying. -/
@[stacks 09LY "degree reassociation for arbitrary-ring uncurrying"]
theorem uncurryDegree (p q k : ℤ) : q + (p + k) = (p + q) + k := by omega

/-- Evaluation of homogeneous uncurrying on two homogeneous elements over one site object. -/
@[stacks 09LY "evaluation of arbitrary-ring sectionwise uncurrying"]
def uncurryValue (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k)
    (p q : ℤ) (U : Cᵒᵖ) (m : M.X p) (x : (sectionModule.{r, u, v, w, z} K U).X q) :
    Section.{r, u, v, w, z} X U ((p + q) + k) :=
  ((((g p m : Cochain K X (p + k)).v q ((p + q) + k)
    (uncurryDegree p q k)).val.app U).hom x)

/-- The degree-`k` sectionwise pairing obtained by evaluating a homogeneous representable-module
map on local sections. -/
@[stacks 09LY "arbitrary-ring sectionwise uncurrying pairing"]
def uncurryPairing (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k)
    (U : Cᵒᵖ) :
    DifferentialGradedModule.TensorProduct.GradedPairing M (sectionModule.{r, u, v, w, z} K U)
      (sectionModule.{r, u, v, w, z} X U).toCochainComplex k :=
  fun p q ↦ ModuleCat.TensorProduct.lift R
    (LinearMap.mk₂ R (uncurryValue.{r, u, v, w, z} K M X g p q U)
      (by
        intro m m' x
        unfold uncurryValue
        rw [(g p).map_add, Cochain.add_v]
        rfl)
      (by
        intro r m x
        unfold uncurryValue
        rw [(g p).map_smul, Cochain.smul_v]
        exact SheafOfModules.CommAlg.smul_app_apply O r _ U x)
      (by
        intro m x y
        exact map_add
          ((((g p m : Cochain K X _).v q _ (uncurryDegree p q _)).val.app U).hom) x y)
      (by
        intro r m x
        exact ((((g p m : Cochain K X _).v q _ (uncurryDegree p q _)).val.app U).hom).map_smul
          (SheafOfModules.CommAlg.baseRingHom O U r) x))

omit [HasWeakSheafify J AddCommGrpCat.{max u z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}] in
/-- The sectionwise evaluation pairing is balanced over the endomorphism DGA. -/
@[stacks 09LY "balanced arbitrary-ring sectionwise uncurrying pairing"]
theorem uncurryPairing_isBalanced
    (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k)
    (U : Cᵒᵖ) :
    DifferentialGradedModule.TensorProduct.GradedIsBalanced M (sectionModule.{r, u, v, w, z} K U)
      (uncurryPairing.{r, u, v, w, z} K M X g U) := by
  intro p i q m a x
  change uncurryValue.{r, u, v, w, z} K M X g (p + i) q U (M.smul p i m a) x =
    cast (congrArg (fun n ↦ (Section.{r, u, v, w, z} X U (n + k) : Type (max u z)))
      (add_assoc p i q).symm)
      (uncurryValue.{r, u, v, w, z} K M X g p (i + q) U m ((sectionModule.{r, u, v, w, z} K U).smul i q a x))
  have hg := g.property p i m a
  change g (p + i) (M.smul p i m a) =
    cast (congrArg (fun n ↦ Cochain K X n)
      (DifferentialGradedModule.gradedHom_smul_index p i k))
      ((representableModule K X).smul (p + k) i (g p m) a) at hg
  unfold uncurryValue
  rw [hg, cochainDegreeCast_v K X (DifferentialGradedModule.gradedHom_smul_index p i k),
    representableAction_v]
  have ha : (sectionModule.{r, u, v, w, z} K U).smul i q a x =
      ((a : Cochain K K i).v q (i + q) (add_comm q i)).val.app U x := by
    change actionValue K U i q a x = _
    exact congrArg (fun f : K.X q ⟶ K.X (i + q) ↦ f.val.app U x)
      (Cochain.v_comp_XIsoOfEq_hom (a : Cochain K K i)
        q (q + i) (i + q) rfl (add_comm q i))
  rw [ha]
  exact (cochainValue_cast K X U (g p m) (i + q) ((p + (i + q)) + k)
    (((p + i) + q) + k) (uncurryDegree p (i + q) k) (by omega) _).symm


set_option maxHeartbeats 1600000 in
/-- Homogeneous uncurrying in one total degree as a morphism of module presheaves. -/
@[stacks 09LY "term of arbitrary-ring sectionwise uncurrying"]
def uncurryTerm (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k)
    (n : ℤ) : term.{r, u, v, w, z} K M n ⟶
      (underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) X).X (n + k) where
  app U := ModuleCat.ofHom
    { toFun := (DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule.{r, u, v, w, z} K U)
          (uncurryPairing.{r, u, v, w, z} K M X g U) (uncurryPairing_isBalanced.{r, u, v, w, z} K M X g U)).v
        n (n + k) rfl
      map_add' := by
        intro x y
        exact ((DifferentialGradedModule.TensorProduct.gradedLift M
          (sectionModule K U) (uncurryPairing K M X g U)
          (uncurryPairing_isBalanced K M X g U)).v n (n + k) rfl).hom.map_add _ _
      map_smul' := by
        intro r z
        let e := DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule.{r, u, v, w, z} K U)
          (uncurryPairing.{r, u, v, w, z} K M X g U) (uncurryPairing_isBalanced.{r, u, v, w, z} K M X g U)
        have h : (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction.{r, u, v, w, z} K U r)).f n ≫
            e.v n (n + k) rfl =
          e.v n (n + k) rfl ≫ ModuleCat.ofHom
            (X := Section.{r, u, v, w, z} X U (n + k)) (Y := Section.{r, u, v, w, z} X U (n + k))
              ((scalarAction.{r, u, v, w, z} X U r).hom (n + k)) := by
          apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule.{r, u, v, w, z} K U)
          intro p q hpq m x
          subst n
          simp only [cast_eq]
          change e.v (p + q) ((p + q) + k) rfl
              ((DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction.{r, u, v, w, z} K U r)).f (p + q)
                (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x)) =
            (scalarAction.{r, u, v, w, z} X U r).hom ((p + q) + k)
              (e.v (p + q) ((p + q) + k) rfl
                (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x))
          erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
            DifferentialGradedModule.TensorProduct.gradedLift_tmul,
            DifferentialGradedModule.TensorProduct.gradedLift_tmul]
          letI : Module ((CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U) ((sectionModule.{r, u, v, w, z} K U).X q) :=
            ((K.X q).val.obj U).isModule
          letI : Module ((CategoryTheory.Sheaf.CommAlg.ring O).obj.obj U) ((sectionModule.{r, u, v, w, z} X U).X ((p + q) + k)) :=
            ((X.X ((p + q) + k)).val.obj U).isModule
          change uncurryValue.{r, u, v, w, z} K M X g p q U m (r • x) =
            r • uncurryValue.{r, u, v, w, z} K M X g p q U m x
          exact (((g p m : Cochain K X (p + k)).v q ((p + q) + k)
            (uncurryDegree p q k)).val.app U).hom.map_smul r x
        exact congrArg (fun φ : Family.{r, u, v, w, z} K M U n ⟶ Section.{r, u, v, w, z} X U (n + k) ↦ φ z) h }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let eU := DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule.{r, u, v, w, z} K U)
      (uncurryPairing.{r, u, v, w, z} K M X g U) (uncurryPairing_isBalanced.{r, u, v, w, z} K M X g U)
    let eV := DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule.{r, u, v, w, z} K V)
      (uncurryPairing.{r, u, v, w, z} K M X g V) (uncurryPairing_isBalanced.{r, u, v, w, z} K M X g V)
    have h : (DifferentialGradedModule.TensorProduct.mapLeft M (restriction.{r, u, v, w, z} K f)).f n ≫
        eV.v n (n + k) rfl =
      eU.v n (n + k) rfl ≫ ModuleCat.ofHom
        (X := Section.{r, u, v, w, z} X U (n + k)) (Y := Section.{r, u, v, w, z} X V (n + k))
          ((restriction.{r, u, v, w, z} X f).hom (n + k)) := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule.{r, u, v, w, z} K U)
      intro p q hpq m x
      subst n
      simp only [cast_eq]
      change eV.v (p + q) ((p + q) + k) rfl
          ((DifferentialGradedModule.TensorProduct.mapLeft M (restriction.{r, u, v, w, z} K f)).f (p + q)
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x)) =
        (restriction.{r, u, v, w, z} X f).hom ((p + q) + k)
          (eU.v (p + q) ((p + q) + k) rfl
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x))
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.gradedLift_tmul,
        DifferentialGradedModule.TensorProduct.gradedLift_tmul]
      exact PresheafOfModules.naturality_apply
        ((g p m : Cochain K X (p + k)).v q ((p + q) + k) (uncurryDegree p q k)).val f x
    exact congrArg (fun φ : Family.{r, u, v, w, z} K M U n ⟶ Section.{r, u, v, w, z} X V (n + k) ↦ φ z) h

/-- Uncurry a homogeneous map into the representable module to a cochain of module presheaves. -/
@[stacks 09LY "arbitrary-ring homogeneous tensor-representable uncurrying"]
def uncurry (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k) :
    Cochain (presheafComplex.{r, u, v, w, z} K M)
      (underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) X) k :=
  Cochain.mk fun n _ h ↦
    uncurryTerm.{r, u, v, w, z} K M X g n ≫
      eqToHom (congrArg
        (fun i ↦ (underlyingComplex
          (CategoryTheory.Sheaf.CommAlg.commRing O) X).X i) h)

set_option maxHeartbeats 1600000 in
/-- Degree-`k` currying before sheafification, retaining the canonical integral linearity of
presheaf morphisms. -/
@[stacks 09LY "presheaf-level arbitrary-ring tensor-representable equivalence"]
def presheafHomEquiv (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) (k : ℤ) :
    Cochain (presheafComplex.{r, u, v, w, z} K M)
        (underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) X) k ≃ₗ[ℤ]
      DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k where
  toFun := curry.{r, u, v, w, z} K M X
  invFun := uncurry.{r, u, v, w, z} K M X
  map_add' := by
    intro f g
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro m
    apply Cochain.ext
    intro q r h
    apply (SheafOfModules.fullyFaithfulForget (CategoryTheory.Sheaf.CommAlg.ring O)).map_injective
    change (SheafOfModules.forget (CategoryTheory.Sheaf.CommAlg.ring O)).map
      ((curryCochain.{r, u, v, w, z} K M X (f + g) p m).v q r h) =
      (SheafOfModules.forget (CategoryTheory.Sheaf.CommAlg.ring O)).map
        ((curryCochain.{r, u, v, w, z} K M X f p m).v q r h + (curryCochain.{r, u, v, w, z} K M X g p m).v q r h)
    simp only [curryCochain, Cochain.mk_v, Cochain.add_v, Functor.map_add,
      Functor.FullyFaithful.map_preimage]
    exact Preadditive.comp_add _ _ _ _ _ _
  map_smul' := by
    intro s f
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro m
    apply Cochain.ext
    intro q r h
    apply (SheafOfModules.fullyFaithfulForget (CategoryTheory.Sheaf.CommAlg.ring O)).map_injective
    change (SheafOfModules.forget (CategoryTheory.Sheaf.CommAlg.ring O)).map
      ((curryCochain.{r, u, v, w, z} K M X (s • f) p m).v q r h) =
      (SheafOfModules.forget (CategoryTheory.Sheaf.CommAlg.ring O)).map
        (s • (curryCochain.{r, u, v, w, z} K M X f p m).v q r h)
    simp only [curryCochain, Cochain.mk_v, Functor.map_smul,
      Functor.FullyFaithful.map_preimage]
    change tmulPresheaf.{r, u, v, w, z} K M p q m ≫ (s • f.v (p + q) r _) =
      s • (tmulPresheaf.{r, u, v, w, z} K M p q m ≫ f.v (p + q) r _)
    exact Linear.comp_smul _ _ _ _ _ _
  left_inv := by
    intro f
    apply Cochain.ext
    intro n t hnt
    subst t
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let e := DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule.{r, u, v, w, z} K U)
      (uncurryPairing.{r, u, v, w, z} K M X (curry.{r, u, v, w, z} K M X f) U)
      (uncurryPairing_isBalanced.{r, u, v, w, z} K M X (curry.{r, u, v, w, z} K M X f) U)
    letI : Module R (Family.{r, u, v, w, z} K M U n) := (Family.{r, u, v, w, z} K M U n).isModule
    letI : Module R (Section.{r, u, v, w, z} X U (n + k)) := (Section.{r, u, v, w, z} X U (n + k)).isModule
    let a : Family.{r, u, v, w, z} K M U n →ₗ[R] Section.{r, u, v, w, z} X U (n + k) :=
      { toFun := fun z ↦ (f.v n (n + k) rfl).app U z
        map_add' := fun x y ↦ map_add _ x y
        map_smul' := by
          intro r z
          change (f.v n (n + k) rfl).app U (r • z) =
            SheafOfModules.CommAlg.baseRingHom O U r • (f.v n (n + k) rfl).app U z
          rw [← family_base_smul K M U n r z]
          exact ((f.v n (n + k) rfl).app U).hom.map_smul _ _ }
    have heq : e.v n (n + k) rfl = ModuleCat.ofHom a := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule.{r, u, v, w, z} K U)
      intro p q hpq m x
      subst n
      simp only [cast_eq]
      change (DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule.{r, u, v, w, z} K U)
          (uncurryPairing.{r, u, v, w, z} K M X (curry.{r, u, v, w, z} K M X f) U)
          (uncurryPairing_isBalanced.{r, u, v, w, z} K M X (curry.{r, u, v, w, z} K M X f) U)).v
            (p + q) ((p + q) + k) rfl
              (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x) = _
      rw [DifferentialGradedModule.TensorProduct.gradedLift_tmul]
      change (((curryCochain.{r, u, v, w, z} K M X f p m).v q ((p + q) + k)
        (uncurryDegree p q k)).val.app U).hom x = _
      simp only [curryCochain, Cochain.mk_v]
      have hh := (SheafOfModules.fullyFaithfulForget (CategoryTheory.Sheaf.CommAlg.ring O)).map_preimage
        (tmulPresheaf.{r, u, v, w, z} K M p q m ≫ f.v (p + q) ((p + q) + k) rfl)
      exact congrArg (fun φ : (K.X q).val ⟶ (X.X ((p + q) + k)).val ↦ φ.app U x) hh
    exact congrArg (fun φ : Family.{r, u, v, w, z} K M U n ⟶ Section.{r, u, v, w, z} X U (n + k) ↦ φ z) heq
  right_inv := by
    intro g
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro m
    apply Cochain.ext
    intro q r h
    have hr : (p + q) + k = r := curryDegree p q k r h
    cases hr
    apply (SheafOfModules.fullyFaithfulForget (CategoryTheory.Sheaf.CommAlg.ring O)).map_injective
    change (SheafOfModules.forget (CategoryTheory.Sheaf.CommAlg.ring O)).map
      ((curryCochain.{r, u, v, w, z} K M X (uncurry.{r, u, v, w, z} K M X g) p m).v q ((p + q) + k)
        (uncurryDegree p q k)) = _
    simp only [curryCochain, Cochain.mk_v, Functor.FullyFaithful.map_preimage]
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule.{r, u, v, w, z} K U)
        (uncurryPairing.{r, u, v, w, z} K M X g U) (uncurryPairing_isBalanced.{r, u, v, w, z} K M X g U)).v
          (p + q) ((p + q) + k) rfl
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x) = _
    rw [DifferentialGradedModule.TensorProduct.gradedLift_tmul]
    rfl

set_option maxHeartbeats 1600000 in
/-- Degree-`k` tensor-representable currying as an `R`-linear equivalence of homogeneous maps. -/
@[stacks 09LY "arbitrary-ring tensor-representable homogeneous Hom equivalence"]
def homEquiv (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) (k : ℤ) :
    Cochain (obj.{r, u, v, w, z} K M) X k ≃ₗ[R]
      DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k where
  toFun f := curry.{r, u, v, w, z} K M X
    (cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O)
      (presheafComplex.{r, u, v, w, z} K M) X k f)
  invFun g := (cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O)
    (presheafComplex.{r, u, v, w, z} K M) X k).symm (uncurry.{r, u, v, w, z} K M X g)
  map_add' := by
    intro f g
    change (presheafHomEquiv.{r, u, v, w, z} K M X k)
      (cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O) (presheafComplex.{r, u, v, w, z} K M) X k (f + g)) =
      (presheafHomEquiv.{r, u, v, w, z} K M X k)
        (cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O) (presheafComplex.{r, u, v, w, z} K M) X k f) +
      (presheafHomEquiv.{r, u, v, w, z} K M X k)
        (cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O) (presheafComplex.{r, u, v, w, z} K M) X k g)
    rw [map_add, map_add]
  map_smul' := by
    intro r f
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro m
    apply Cochain.ext
    intro q n h
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((curryCochain.{r, u, v, w, z} K M X
      (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O)
        (presheafComplex.{r, u, v, w, z} K M) X (r • f)) p m).v q n h).val.app U x =
      ((r • (curryCochain.{r, u, v, w, z} K M X
        (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O)
          (presheafComplex.{r, u, v, w, z} K M) X f) p m).v q n h).val.app U) x
    rw [SheafOfModules.CommAlg.smul_app_apply O]
    change (moduleSheafificationHomEquiv (CategoryTheory.Sheaf.CommAlg.commRing O)
      (term.{r, u, v, w, z} K M (p + q)) (X.X n) (r • f.v (p + q) n (curryDegree p q k n h))).app U
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x) =
      SheafOfModules.CommAlg.baseRingHom O U r •
        (moduleSheafificationHomEquiv (CategoryTheory.Sheaf.CommAlg.commRing O)
          (term.{r, u, v, w, z} K M (p + q)) (X.X n) (f.v (p + q) n (curryDegree p q k n h))).app U
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x)
    rw [moduleSheafificationHomEquiv_apply, moduleSheafificationHomEquiv_apply]
    exact SheafOfModules.CommAlg.smul_app_apply O r _ U _
  left_inv := by
    intro f
    change (cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O)
      (presheafComplex.{r, u, v, w, z} K M) X k).symm
        ((presheafHomEquiv.{r, u, v, w, z} K M X k).symm
          ((presheafHomEquiv.{r, u, v, w, z} K M X k)
            (cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O)
              (presheafComplex.{r, u, v, w, z} K M) X k f))) = f
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv := by
    intro g
    change (presheafHomEquiv.{r, u, v, w, z} K M X k)
      ((cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O)
        (presheafComplex.{r, u, v, w, z} K M) X k)
          ((cochainEquiv.{u, v, w, max u z} (CategoryTheory.Sheaf.CommAlg.commRing O)
            (presheafComplex.{r, u, v, w, z} K M) X k).symm
              ((presheafHomEquiv.{r, u, v, w, z} K M X k).symm g))) = g
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Currying in every degree gives a morphism between the tensor and representable Hom
complexes. -/
@[stacks 09LY "forward arbitrary-ring tensor-representable Hom-complex map"]
def homComplexForward (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) :
    DifferentialGradedCategory.homComplex (obj.{r, u, v, w, z} K M) X ⟶
      DifferentialGradedCategory.homComplex M (representableModule K X) where
  f k := ModuleCat.ofHom (homEquiv.{r, u, v, w, z} K M X k).toLinearMap
  comm' := sorry

set_option maxHeartbeats 1600000 in
/-- Uncurrying in every degree gives the inverse morphism between the representable and tensor
Hom complexes. -/
@[stacks 09LY "inverse arbitrary-ring tensor-representable Hom-complex map"]
def homComplexBackward (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) :
    DifferentialGradedCategory.homComplex M (representableModule K X) ⟶
      DifferentialGradedCategory.homComplex (obj.{r, u, v, w, z} K M) X where
  f k := ModuleCat.ofHom (homEquiv.{r, u, v, w, z} K M X k).symm.toLinearMap
  comm' := by
    intro i j hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    have h := congrArg (fun f :
        (DifferentialGradedCategory.homComplex (obj.{r, u, v, w, z} K M) X).X i ⟶
          (DifferentialGradedCategory.homComplex M (representableModule K X)).X j ↦
        f ((homEquiv.{r, u, v, w, z} K M X i).symm g))
      ((homComplexForward.{r, u, v, w, z} K M X).comm i j).symm
    change homEquiv.{r, u, v, w, z} K M X j
        ((DifferentialGradedCategory.homComplex (obj.{r, u, v, w, z} K M) X).d i j
          ((homEquiv.{r, u, v, w, z} K M X i).symm g)) =
      (DifferentialGradedCategory.homComplex M (representableModule K X)).d i j
        (homEquiv.{r, u, v, w, z} K M X i ((homEquiv.{r, u, v, w, z} K M X i).symm g)) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact ((congrArg (homEquiv.{r, u, v, w, z} K M X j).symm h).symm.trans
      ((homEquiv.{r, u, v, w, z} K M X j).symm_apply_apply _)).symm

/-- The homogeneous tensor-representable equivalence is an isomorphism of DG Hom complexes. -/
@[stacks 09LY "arbitrary-ring tensor-representable Hom-complex isomorphism"]
def homComplexIso (K : Complex.{r, u, v, w, max u z} O) (M : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) :
    DifferentialGradedCategory.homComplex (obj K M) X ≅
      DifferentialGradedCategory.homComplex M (representableModule K X) where
  hom := homComplexForward K M X
  inv := homComplexBackward K M X
  hom_inv_id := by
    ext n x
    exact (homEquiv K M X n).symm_apply_apply x
  inv_hom_id := by
    ext n x
    exact (homEquiv K M X n).apply_symm_apply x

set_option backward.isDefEq.respectTransparency true

set_option maxHeartbeats 1600000 in
/-- The tensor-representable equivalence restricted to closed degree-zero morphisms. -/
@[stacks 09LY "arbitrary-ring tensor-representable closed Hom equivalence"]
def compHomEquiv (K : Complex.{r, u, v, w, max u z} O)
    (M : Comp R (Modules K))
    (X : Comp R (Complex.{r, u, v, w, max u z} O)) :
    ((tensorFunctor K).mapComp.obj M ⟶ X) ≃
      (M ⟶ (representableDgFunctor K).mapComp.obj X) where
  toFun f := ⟨homEquiv.{r, u, v, w, z} K M.obj X.obj 0 f.val, by
    have h := congrArg (fun φ :
        (DifferentialGradedCategory.homComplex (obj.{r, u, v, w, z} K M.obj) X.obj).X 0 ⟶
          (DifferentialGradedCategory.homComplex M.obj (representableModule K X.obj)).X 1 ↦
        φ f.val) ((homComplexForward.{r, u, v, w, z} K M.obj X.obj).comm 0 1).symm
    simp only [homComplex, CochainComplex.of_d] at h
    change homEquiv.{r, u, v, w, z} K M.obj X.obj 1 (δ 0 1 f.val) =
      DifferentialGradedModule.gradedHomDifferential 0 (homEquiv.{r, u, v, w, z} K M.obj X.obj 0 f.val) at h
    have hf : δ 0 1 f.val = 0 := f.property
    exact h.symm.trans ((congrArg (homEquiv.{r, u, v, w, z} K M.obj X.obj 1) hf).trans
      ((homEquiv.{r, u, v, w, z} K M.obj X.obj 1).map_zero))⟩
  invFun g := ⟨(homEquiv.{r, u, v, w, z} K M.obj X.obj 0).symm g.val, by
    have h := congrArg (fun φ :
        (DifferentialGradedCategory.homComplex M.obj (representableModule K X.obj)).X 0 ⟶
          (DifferentialGradedCategory.homComplex (obj.{r, u, v, w, z} K M.obj) X.obj).X 1 ↦
        φ g.val) ((homComplexBackward.{r, u, v, w, z} K M.obj X.obj).comm 0 1).symm
    simp only [homComplex, CochainComplex.of_d] at h
    change (homEquiv.{r, u, v, w, z} K M.obj X.obj 1).symm
        (DifferentialGradedModule.gradedHomDifferential 0 g.val) =
      δ 0 1 ((homEquiv.{r, u, v, w, z} K M.obj X.obj 0).symm g.val) at h
    have hg : DifferentialGradedModule.gradedHomDifferential 0 g.val = 0 := g.property
    exact h.symm.trans ((congrArg (homEquiv.{r, u, v, w, z} K M.obj X.obj 1).symm hg).trans
      ((homEquiv.{r, u, v, w, z} K M.obj X.obj 1).symm.map_zero))⟩
  left_inv := by
    intro f
    apply CompHom.ext
    exact (homEquiv.{r, u, v, w, z} K M.obj X.obj 0).symm_apply_apply f.val
  right_inv := by
    intro g
    apply CompHom.ext
    exact (homEquiv.{r, u, v, w, z} K M.obj X.obj 0).apply_symm_apply g.val

set_option maxHeartbeats 1600000 in
/-- Closed currying commutes with postcomposition in the target complex. -/
theorem compHomEquiv_naturality_right (K : Complex.{r, u, v, w, max u z} O)
    (M : Comp R (Modules K)) (X X' : Comp R (Complex.{r, u, v, w, max u z} O))
    (f : (tensorFunctor K).mapComp.obj M ⟶ X) (g : X ⟶ X') :
    compHomEquiv K M X' (f ≫ g) =
      compHomEquiv K M X f ≫ (representableDgFunctor K).mapComp.map g := by
  apply Subtype.ext
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro m
  apply Cochain.ext
  intro q r h
  change (curryCochain.{r, u, v, w, z} K M.obj X'.obj
    (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O) (presheafComplex.{r, u, v, w, z} K M.obj) X'.obj (Cochain.comp f.val g.val rfl))
    p m).v q r h =
      ((ModuleCat.castLinearMap
        (congrArg (representableModule K X'.obj).X
          (DifferentialGradedModule.gradedHom_comp_index p 0 0))
        (((representableGradedMap K g.val) (p + 0)).comp
          ((homEquiv.{r, u, v, w, z} K M.obj X.obj 0 f.val) p))) m : Cochain K X'.obj (p + 0)).v q r h
  rw [ModuleCat.castLinearMap_apply]
  change (curryCochain.{r, u, v, w, z} K M.obj X'.obj
    (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O) (presheafComplex.{r, u, v, w, z} K M.obj) X'.obj (Cochain.comp f.val g.val rfl))
    p m).v q r h =
      (cast (congrArg (fun n ↦ Cochain K X'.obj n)
        (DifferentialGradedModule.gradedHom_comp_index p 0 0))
        (Cochain.comp (curryCochain.{r, u, v, w, z} K M.obj X.obj
          (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O) (presheafComplex.{r, u, v, w, z} K M.obj) X.obj f.val) p m) g.val rfl)).v q r h
  erw [cochainDegreeCast_v K X'.obj (DifferentialGradedModule.gradedHom_comp_index p 0 0),
    Cochain.comp_zero_cochain_v
      (curryCochain.{r, u, v, w, z} K M.obj X.obj
        (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O) (presheafComplex.{r, u, v, w, z} K M.obj) X.obj f.val) p m)
      g.val q r (by omega)]
  apply (SheafOfModules.fullyFaithfulForget (CategoryTheory.Sheaf.CommAlg.ring O)).map_injective
  simp only [curryCochain, Cochain.mk_v, Functor.FullyFaithful.map_preimage,
    Functor.map_comp, cochainForward]
  erw [Cochain.comp_zero_cochain_v f.val g.val (p + q) r (by omega)]
  change tmulPresheaf.{r, u, v, w, z} K M.obj p q m ≫
      moduleSheafificationHomEquiv (CategoryTheory.Sheaf.CommAlg.commRing O) (term.{r, u, v, w, z} K M.obj (p + q)) (X'.obj.X r)
        (f.val.v (p + q) r (by omega) ≫ g.val.v r r (add_zero r)) =
    (tmulPresheaf.{r, u, v, w, z} K M.obj p q m ≫
      moduleSheafificationHomEquiv (CategoryTheory.Sheaf.CommAlg.commRing O) (term.{r, u, v, w, z} K M.obj (p + q)) (X.obj.X r)
        (f.val.v (p + q) r (by omega))) ≫ (g.val.v r r (add_zero r)).val
  erw [moduleSheafificationHomEquiv_apply (CategoryTheory.Sheaf.CommAlg.commRing O) (term.{r, u, v, w, z} K M.obj (p + q)) (X'.obj.X r),
    moduleSheafificationHomEquiv_apply (CategoryTheory.Sheaf.CommAlg.commRing O) (term.{r, u, v, w, z} K M.obj (p + q)) (X.obj.X r)]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
  all_goals exact h

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1600000 in
private theorem sheafificationHom_precomp
    (P Q : PresheafOfModules.{max u z} (CategoryTheory.Sheaf.CommAlg.ring O).obj)
    (X : SheafOfModules.{max u z} (CategoryTheory.Sheaf.CommAlg.ring O))
    (a : P ⟶ Q)
    (f : (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)).obj Q ⟶ X) :
    moduleSheafificationHomEquiv (CategoryTheory.Sheaf.CommAlg.commRing O) P X
      ((moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)).map a ≫ f) =
    a ≫ moduleSheafificationHomEquiv (CategoryTheory.Sheaf.CommAlg.commRing O) Q X f := by
  change (𝟙 P) ≫
    (moduleSheafificationAdjunction (CategoryTheory.Sheaf.CommAlg.commRing O)).homEquiv P X
      ((moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)).map a ≫ f) ≫
      (valRestrictionIso (CategoryTheory.Sheaf.CommAlg.commRing O) X).inv =
    a ≫ ((𝟙 Q) ≫
      (moduleSheafificationAdjunction (CategoryTheory.Sheaf.CommAlg.commRing O)).homEquiv Q X f ≫
      (valRestrictionIso (CategoryTheory.Sheaf.CommAlg.commRing O) X).inv)
  rw [Category.id_comp, Category.id_comp, Adjunction.homEquiv_naturality_left, Category.assoc]

set_option maxHeartbeats 1600000 in
private theorem cochainForward_precomp
    (P Q : CochainComplex
      (PresheafOfModules.{max u z} (CategoryTheory.Sheaf.CommAlg.ring O).obj) ℤ)
    (X : Complex.{r, u, v, w, max u z} O) {j k : ℤ}
    (a : Cochain P Q j)
    (f : Cochain
      (((moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q) X k) :
    cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O) P X
      (Cochain.comp (a.map (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O))) f rfl) =
    Cochain.comp a (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O) Q X f) rfl := by
  apply Cochain.ext
  intro n t h
  change moduleSheafificationHomEquiv (CategoryTheory.Sheaf.CommAlg.commRing O) (P.X n) (X.X t)
    ((Cochain.comp (a.map (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O))) f rfl).v n t h) =
      (Cochain.comp a (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O) Q X f) rfl).v n t h
  erw [Cochain.comp_v _ _ rfl n (n + j) t rfl (by omega),
    Cochain.comp_v _ _ rfl n (n + j) t rfl (by omega)]
  exact sheafificationHom_precomp (P.X n) (Q.X (n + j)) (X.X t)
    (a.v n (n + j) rfl) (f.v (n + j) t (by omega))

omit [HasWeakSheafify J AddCommGrpCat.{max u z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}] in
set_option maxHeartbeats 1600000 in
private theorem curry_precomp
    (K : Complex.{r, u, v, w, max u z} O) (M N : Modules K)
    (X : Complex.{r, u, v, w, max u z} O) {j k : ℤ}
    (a : DifferentialGradedModule.GradedHom (endDGA K) M N j)
    (f : Cochain (presheafComplex.{r, u, v, w, z} K N)
      (underlyingComplex (CategoryTheory.Sheaf.CommAlg.commRing O) X) k) :
    curry.{r, u, v, w, z} K M X (Cochain.comp (presheafMap.{r, u, v, w, z} K a) f rfl) =
      DifferentialGradedModule.gradedHomComp (curry.{r, u, v, w, z} K N X f) a := by
  apply Subtype.ext
  funext p
  apply LinearMap.ext
  intro m
  apply Cochain.ext
  intro q t h
  change (curryCochain.{r, u, v, w, z} K M X (Cochain.comp (presheafMap.{r, u, v, w, z} K a) f rfl) p m).v q t h =
    ((ModuleCat.castLinearMap
      (congrArg (representableModule K X).X
        (DifferentialGradedModule.gradedHom_comp_index p j k))
        (((curry.{r, u, v, w, z} K N X f) (p + j)).comp (a p))) m :
          Cochain K X (p + (j + k))).v q t h
  rw [ModuleCat.castLinearMap_apply]
  change (curryCochain.{r, u, v, w, z} K M X (Cochain.comp (presheafMap.{r, u, v, w, z} K a) f rfl) p m).v q t h =
    (cast (congrArg (fun n ↦ Cochain K X n)
      (DifferentialGradedModule.gradedHom_comp_index p j k))
        (curryCochain.{r, u, v, w, z} K N X f (p + j) (a p m))).v q t h
  rw [cochainDegreeCast_v K X (DifferentialGradedModule.gradedHom_comp_index p j k)]
  apply (SheafOfModules.fullyFaithfulForget (CategoryTheory.Sheaf.CommAlg.ring O)).map_injective
  simp only [curryCochain, Cochain.mk_v, Functor.FullyFaithful.map_preimage]
  erw [Cochain.comp_v (presheafMap.{r, u, v, w, z} K a) f rfl (p + q) ((p + q) + j) t rfl (by omega)]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (f.v ((p + q) + j) t (by omega)).app U
    (DifferentialGradedModule.TensorProduct.mapLinear (sectionModule.{r, u, v, w, z} K U) a (p + q)
      (DifferentialGradedModule.TensorProduct.tmul M (sectionModule.{r, u, v, w, z} K U) m x)) =
    (f.v ((p + j) + q) t (by omega)).app U
      (DifferentialGradedModule.TensorProduct.tmul N (sectionModule.{r, u, v, w, z} K U) (a p m) x)
  have hs (s n : ℤ) (e : s = n) (ht : n + k = t) (y : Family.{r, u, v, w, z} K N U s) :
      (f.v n t ht).app U
        (cast (congrArg (fun n ↦ (Family.{r, u, v, w, z} K N U n : Type (max u z))) e) y) =
      (f.v s t (by omega)).app U y := by
    subst n
    rfl
  exact (congrArg (fun y : Family.{r, u, v, w, z} K N U ((p + q) + j) ↦
      (f.v ((p + q) + j) t (by omega)).app U y)
        (DifferentialGradedModule.TensorProduct.mapLinear_tmul (sectionModule.{r, u, v, w, z} K U) a p q m x)).trans
    (hs ((p + j) + q) ((p + q) + j)
      (DifferentialGradedModule.TensorProduct.mapDegree p q (p + q) j rfl) (by omega) _)

set_option maxHeartbeats 1600000 in
/-- Closed currying commutes with precomposition in the module variable. -/
theorem compHomEquiv_naturality_left (K : Complex.{r, u, v, w, max u z} O)
    (M' M : Comp R (Modules K)) (X : Comp R (Complex.{r, u, v, w, max u z} O))
    (f : M' ⟶ M) (g : (tensorFunctor.{r, u, v, w, z} K).mapComp.obj M ⟶ X) :
    compHomEquiv.{r, u, v, w, z} K M' X ((tensorFunctor.{r, u, v, w, z} K).mapComp.map f ≫ g) =
      f ≫ compHomEquiv.{r, u, v, w, z} K M X g := by
  apply CompHom.ext
  change curry.{r, u, v, w, z} K M'.obj X.obj
    (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O) (presheafComplex.{r, u, v, w, z} K M'.obj) X.obj
      (Cochain.comp ((presheafMap.{r, u, v, w, z} K f.val).map
        (moduleSheafification (CategoryTheory.Sheaf.CommAlg.commRing O))) g.val rfl)) =
      DifferentialGradedModule.gradedHomComp
        (curry.{r, u, v, w, z} K M.obj X.obj (cochainForward (CategoryTheory.Sheaf.CommAlg.commRing O)
          (presheafComplex.{r, u, v, w, z} K M.obj) X.obj g.val)) f.val
  rw [cochainForward_precomp]
  exact curry_precomp K M'.obj M.obj X.obj f.val _
set_option backward.isDefEq.respectTransparency true

/-- Tensoring with `K` is left adjoint to the enriched representable functor on closed
degree-zero categories. -/
@[stacks 09LY "arbitrary-ring underived tensor-representable adjunction"]
def adjunction (K : Complex.{r, u, v, w, max u z} O) :
    (tensorFunctor K).mapComp ⊣ (representableDgFunctor K).mapComp :=
  Adjunction.mkOfHomEquiv
    { homEquiv := compHomEquiv K
      homEquiv_naturality_left_symm := by
        intro M' M X f g
        apply (compHomEquiv K M' X).injective
        rw [Equiv.apply_symm_apply, compHomEquiv_naturality_left,
          Equiv.apply_symm_apply]
      homEquiv_naturality_right := by
        intro M X X' f g
        exact compHomEquiv_naturality_right K M X X' f g }

/-- The Hom equivalence of the closed tensor-representable adjunction is currying. -/
@[stacks 09LY "Hom equivalence of the arbitrary-ring underived adjunction"]
theorem adjunction_homEquiv (K : Complex.{r, u, v, w, max u z} O)
    (M : Comp R (Modules K))
    (X : Comp R (Complex.{r, u, v, w, max u z} O)) :
    (adjunction K).homEquiv M X = compHomEquiv K M X := by
  rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]

set_option maxHeartbeats 1600000 in
/-- Closed currying preserves the homotopy relation on tensor morphisms. -/
@[stacks 09LY "arbitrary-ring currying preserves homotopy"]
theorem homotopyForward_sound (K : Complex.{r, u, v, w, max u z} O)
    {M : Modules K} {X : Complex.{r, u, v, w, max u z} O}
    {f g : CompHom ((tensorFunctor K).obj M) X}
    (h : Homotopic ((tensorFunctor K).obj M) X f g) :
    Homotopic M (representableModule K X)
      (compHomEquiv K ⟨M⟩ ⟨X⟩ f) (compHomEquiv K ⟨M⟩ ⟨X⟩ g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨homEquiv.{r, u, v, w, z} K M X (-1) s, ?_⟩
  have hc := congrArg (fun φ :
      (DifferentialGradedCategory.homComplex (obj.{r, u, v, w, z} K M) X).X (-1) ⟶
        (DifferentialGradedCategory.homComplex M (representableModule K X)).X 0 ↦
      φ s) ((homComplexForward.{r, u, v, w, z} K M X).comm (-1) 0).symm
  simp only [homComplex, CochainComplex.of_d] at hc
  change homEquiv.{r, u, v, w, z} K M X 0 (DifferentialGradedCategory.d (-1) s) =
    DifferentialGradedCategory.d (X := M) (Y := representableModule K X) (-1) (homEquiv.{r, u, v, w, z} K M X (-1) s) at hc
  change homEquiv.{r, u, v, w, z} K M X 0 f.val - homEquiv.{r, u, v, w, z} K M X 0 g.val = _
  exact ((homEquiv.{r, u, v, w, z} K M X 0).map_sub f.val g.val).symm.trans
    ((congrArg (homEquiv.{r, u, v, w, z} K M X 0) hs).trans hc)

set_option maxHeartbeats 1600000 in
/-- Closed uncurrying preserves the homotopy relation on representable-module morphisms. -/
@[stacks 09LY "arbitrary-ring uncurrying preserves homotopy"]
theorem homotopyBackward_sound (K : Complex.{r, u, v, w, max u z} O)
    {M : Modules K} {X : Complex.{r, u, v, w, max u z} O}
    {f g : CompHom M (representableModule K X)}
    (h : Homotopic M (representableModule K X) f g) :
    Homotopic ((tensorFunctor K).obj M) X
      ((compHomEquiv K ⟨M⟩ ⟨X⟩).symm f)
      ((compHomEquiv K ⟨M⟩ ⟨X⟩).symm g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(homEquiv.{r, u, v, w, z} K M X (-1)).symm s, ?_⟩
  have hc := congrArg (fun φ :
      (DifferentialGradedCategory.homComplex M (representableModule K X)).X (-1) ⟶
        (DifferentialGradedCategory.homComplex (obj.{r, u, v, w, z} K M) X).X 0 ↦
      φ s) ((homComplexBackward.{r, u, v, w, z} K M X).comm (-1) 0).symm
  simp only [homComplex, CochainComplex.of_d] at hc
  change (homEquiv.{r, u, v, w, z} K M X 0).symm (DifferentialGradedCategory.d (-1) s) =
    DifferentialGradedCategory.d (X := obj.{r, u, v, w, z} K M) (Y := X) (-1) ((homEquiv.{r, u, v, w, z} K M X (-1)).symm s) at hc
  change (homEquiv.{r, u, v, w, z} K M X 0).symm f.val - (homEquiv.{r, u, v, w, z} K M X 0).symm g.val = _
  exact ((homEquiv.{r, u, v, w, z} K M X 0).symm.map_sub f.val g.val).symm.trans
    ((congrArg (homEquiv.{r, u, v, w, z} K M X 0).symm hs).trans hc)

/-- Currying on homotopy classes, defined by mapping closed representatives. -/
@[stacks 09LY "arbitrary-ring currying on homotopy classes"]
def homotopyForward (K : Complex.{r, u, v, w, max u z} O)
    {M : Modules K} {X : Complex.{r, u, v, w, max u z} O} :
    HomotopyClass ((tensorFunctor K).obj M) X →
      HomotopyClass M (representableModule K X) :=
  _root_.Quotient.map (compHomEquiv K ⟨M⟩ ⟨X⟩)
    (fun _ _ h ↦ homotopyForward_sound K h)

/-- Uncurrying on homotopy classes, defined by mapping closed representatives. -/
@[stacks 09LY "arbitrary-ring uncurrying on homotopy classes"]
def homotopyBackward (K : Complex.{r, u, v, w, max u z} O)
    {M : Modules K} {X : Complex.{r, u, v, w, max u z} O} :
    HomotopyClass M (representableModule K X) →
      HomotopyClass ((tensorFunctor K).obj M) X :=
  _root_.Quotient.map (compHomEquiv K ⟨M⟩ ⟨X⟩).symm
    (fun _ _ h ↦ homotopyBackward_sound K h)

/-- Tensor-representable currying as an equivalence on enriched homotopy-category morphisms. -/
@[stacks 09LY "arbitrary-ring tensor-representable homotopy Hom equivalence"]
def homotopyHomEquiv (K : Complex.{r, u, v, w, max u z} O)
    (M : DifferentialGradedCategory.K R (Modules K))
    (X : DifferentialGradedCategory.K R (Complex.{r, u, v, w, max u z} O)) :
    ((tensorFunctor K).mapK.obj M ⟶ X) ≃
      (M ⟶ (representableDgFunctor K).mapK.obj X) where
  toFun := homotopyForward K
  invFun := homotopyBackward K
  left_inv := by
    intro f
    refine Quotient.inductionOn f ?_
    intro f
    change Quotient.mk _ ((compHomEquiv K ⟨M⟩ ⟨X⟩).symm
      ((compHomEquiv K ⟨M⟩ ⟨X⟩) f)) = Quotient.mk _ f
    rw [Equiv.symm_apply_apply]
    exact Quotient.sound (Homotopic.refl _)
  right_inv := by
    intro g
    refine Quotient.inductionOn g ?_
    intro g
    change Quotient.mk _ ((compHomEquiv K ⟨M⟩ ⟨X⟩)
      ((compHomEquiv K ⟨M⟩ ⟨X⟩).symm g)) = Quotient.mk _ g
    rw [Equiv.apply_symm_apply]
    exact Quotient.sound (Homotopic.refl _)

/-- The explicit tensor-representable adjunction on enriched homotopy categories. -/
@[stacks 09LY "arbitrary-ring tensor-representable homotopy adjunction"]
def homotopyAdjunction (K : Complex.{r, u, v, w, max u z} O) :
    (tensorFunctor K).mapK ⊣ (representableDgFunctor K).mapK :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homotopyHomEquiv K
      homEquiv_naturality_left_symm := by
        intro M' M X f g
        refine Quotient.inductionOn₂ f g ?_
        intro f g
        have h := (adjunction K).homEquiv_naturality_left_symm
          (X' := ⟨M'.obj⟩) (X := ⟨M.obj⟩) (Y := ⟨X.obj⟩) f g
        rw [adjunction_homEquiv, adjunction_homEquiv] at h
        exact congrArg CompHom.toHomotopyClass h
      homEquiv_naturality_right := by
        intro M X X' f g
        refine Quotient.inductionOn₂ f g ?_
        intro f g
        have h := (adjunction K).homEquiv_naturality_right
          (X := ⟨M.obj⟩) (Y := ⟨X.obj⟩) (Y' := ⟨X'.obj⟩) f g
        rw [adjunction_homEquiv, adjunction_homEquiv] at h
        exact congrArg CompHom.toHomotopyClass h }

/-- The Hom equivalence of the homotopy adjunction is quotient-level currying. -/
@[stacks 09LY "Hom equivalence of the arbitrary-ring homotopy adjunction"]
theorem homotopyAdjunction_homEquiv
    (K : Complex.{r, u, v, w, max u z} O)
    (M : DifferentialGradedCategory.K R (Modules K))
    (X : DifferentialGradedCategory.K R (Complex.{r, u, v, w, max u z} O)) :
    (homotopyAdjunction K).homEquiv M X = homotopyHomEquiv K M X := by
  rw [homotopyAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

section Checks

variable (K : Complex.{r, u, v, w, max u z} O)

#synth (tensorFunctor K).mapComp.Additive
#synth (tensorFunctor K).mapComp.Linear R
#synth (representableDgFunctor K).mapComp.Additive
#synth (representableDgFunctor K).mapComp.Linear R
#synth (tensorFunctor K).mapK.Additive
#synth (tensorFunctor K).mapK.Linear R
#synth (representableDgFunctor K).mapK.Additive
#synth (representableDgFunctor K).mapK.Linear R

end Checks

end SheafOfModules.CommAlg.TensorWithObject
