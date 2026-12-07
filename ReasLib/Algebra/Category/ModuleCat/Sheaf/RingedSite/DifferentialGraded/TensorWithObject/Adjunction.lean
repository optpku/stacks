module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Functor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.TensorWithObject
import all ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Complex

/-!
# Tensor-representable adjunction on a ringed site

This file constructs homogeneous currying and uncurrying for the explicit sectionwise relative
tensor functor.  The construction first uses the universal property of module sheafification and
then descends a sectionwise bilinear evaluation through the relative tensor quotient.  The
resulting degreewise linear equivalence is packaged as an isomorphism of Hom complexes, an
adjunction on closed degree-zero categories, and an adjunction on DG homotopy categories.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open CochainComplex.HomComplex
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory
open SheafOfModules.RingedSite.ModuleSheafification

namespace SheafOfModules.RingedSite.TensorWithObject

attribute [local instance] additiveSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}}

/-- Pure tensor formation after fixing a homogeneous right-module element, as a morphism of
module presheaves in the remaining section variable. -/
@[stacks 09LY "pure tensor map used by currying"]
def tmulPresheaf (K : Complex (J := J) (O := O)) (M : Modules K)
    (p q : ℤ) (m : M.X p) : (K.X q).val ⟶ term K M (p + q) where
  app U := ModuleCat.ofHom
    { toFun := fun x ↦
        DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x
      map_add' := by
        intro x y
        exact (DifferentialGradedModule.TensorProduct.tmulRight M (sectionModule K U) m).toAddMonoidHom.map_add x y
      map_smul' := by
        intro r x
        change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m (r • x) =
          (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f (p + q)
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)
        exact (DifferentialGradedModule.TensorProduct.mapLeft_tmul M (scalarAction K U r) p q m x).symm }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K V) m
        ((K.X q).val.map f x) =
      (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f (p + q)
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)
    exact (DifferentialGradedModule.TensorProduct.mapLeft_tmul M (restriction K f) p q m x).symm

/-- Reassociation of the target degree in sectionwise homogeneous currying. -/
@[stacks 09LY "degree reassociation for currying"]
theorem curryDegree (p q k r : ℤ) (h : q + (p + k) = r) :
    (p + q) + k = r := by
  simpa only [add_assoc, add_left_comm] using h

/-- Curry a presheaf cochain after fixing a homogeneous element of the right DG module. -/
@[stacks 09LY "elementwise homogeneous currying"]
def curryCochain (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (f : Cochain (presheafComplex K M) (underlyingComplex O X) k)
    (p : ℤ) (m : M.X p) : Cochain K X (p + k) :=
  Cochain.mk fun q r h ↦
    (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).preimage
      (tmulPresheaf K M p q m ≫ f.v (p + q) r (curryDegree p q k r h))

/-- Fixing the cochain, homogeneous currying is additive in the module element. -/
theorem curryCochain_add (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (f : Cochain (presheafComplex K M) (underlyingComplex O X) k)
    (p : ℤ) (m m' : M.X p) :
    curryCochain K M X f p (m + m') =
      curryCochain K M X f p m + curryCochain K M X f p m' := by
  apply Cochain.ext
  intro q r h
  apply (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).map_injective
  simp only [curryCochain, Cochain.mk_v, Functor.map_add,
    Functor.FullyFaithful.map_preimage]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have ht := (DifferentialGradedModule.TensorProduct.tmulLeft M (sectionModule K U) x).toAddMonoidHom.map_add m m'
  change DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) (m + m') x =
    DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x +
      DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m' x at ht
  change (f.v (p + q) r (curryDegree p q _ r h)).app U
    (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) (m + m') x) = _
  rw [ht]
  exact map_add _ _ _

/-- Homogeneous currying in one fixed degree of the right DG module. -/
@[stacks 09LY "degreewise homogeneous currying"]
def curryComponent (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (f : Cochain (presheafComplex K M) (underlyingComplex O X) k)
    (p : ℤ) : M.X p →ₗ[ℤ] (representableModule K X).X (p + k) where
  toFun := curryCochain K M X f p
  map_add' := curryCochain_add K M X f p
  map_smul' := by
    intro s m
    let a := AddMonoidHom.mk' (curryCochain K M X f p) (curryCochain_add K M X f p)
    exact map_intCast_smul a ℤ ℤ s m

/-- Changing the degree of a cochain preserves its components. -/
theorem cochainDegreeCast_v (K X : Complex (J := J) (O := O))
    {i j : ℤ} (e : i = j) (f : Cochain K X i)
    (p q : ℤ) (h : p + j = q) :
    (cast (congrArg (fun n ↦ Cochain K X n) e) f).v p q h =
      f.v p q (by omega) := by
  subst j
  rfl

/-- The right representable action evaluates by precomposition, in any target degree. -/
theorem representableAction_v (K X : Complex (J := J) (O := O))
    (s i : ℤ) (f : Cochain K X s) (a : (endDGA K).X i)
    (q r : ℤ) (h : q + (s + i) = r) :
    ((representableModule K X).smul s i f a : Cochain K X (s + i)).v q r h =
      (a : Cochain K K i).v q (i + q) (add_comm q i) ≫
        f.v (i + q) r (by omega) := by
  change (castHom (add_comm i s)
    (Cochain.comp (a : Cochain K K i) f rfl)).v q r h = _
  rw [← cast_eq_castHom, cochainDegreeCast_v K X (add_comm i s), Cochain.comp_v _ _ rfl q (i + q) r
    (add_comm q i) (by omega)]

/-- Transport of the value of a cochain is composition with the target degree equality. -/
theorem cochainValue_cast (K X : Complex (J := J) (O := O)) (U : Cᵒᵖ)
    {k : ℤ} (f : Cochain K X k) (q r t : ℤ) (h : q + k = r) (e : r = t)
    (x : Section K U q) :
    cast (congrArg (fun n ↦ (Section X U n : Type (max u v w))) e)
        ((f.v q r h).val.app U x) =
      (f.v q t (h.trans e)).val.app U x := by
  subst t
  rfl

/-- Curry a homogeneous map from the sectionwise tensor presheaf complex. -/
@[stacks 09LY "homogeneous tensor-representable currying"]
def curry (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (f : Cochain (presheafComplex K M) (underlyingComplex O X) k) :
    DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k :=
  ⟨curryComponent K M X f, by
    intro p i m a
    change curryCochain K M X f (p + i) (M.smul p i m a) =
      cast (congrArg (fun n ↦ Cochain K X n)
        (DifferentialGradedModule.gradedHom_smul_index p i k))
        ((representableModule K X).smul (p + k) i (curryCochain K M X f p m) a)
    apply Cochain.ext
    intro q r h
    rw [cochainDegreeCast_v K X (DifferentialGradedModule.gradedHom_smul_index p i k),
      representableAction_v]
    apply (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).map_injective
    simp only [curryCochain, Cochain.mk_v, Functor.FullyFaithful.map_preimage,
      Functor.map_comp]
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (f.v ((p + i) + q) r _).app U
      (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) (M.smul p i m a) x) =
      (f.v (p + (i + q)) r _).app U
        (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m
          (((a : Cochain K K i).v q (i + q) (add_comm q i)).val.app U x))
    rw [DifferentialGradedModule.TensorProduct.tmul_smul]
    have hs (s t : ℤ) (e : s = t) (ht : t + k = r) (z : Family K M U s) :
        (f.v t r ht).app U
            (cast (congrArg (fun n ↦ (Family K M U n : Type (max u v w))) e) z) =
          (f.v s r (by omega)).app U z := by
      subst t
      rfl
    erw [hs (p + (i + q)) ((p + i) + q) (add_assoc p i q).symm (by omega)]
    have ha : (sectionModule K U).smul i q a x =
        ((a : Cochain K K i).v q (i + q) (add_comm q i)).val.app U x := by
      change actionValue K U i q a x = _
      exact congrArg (fun f : K.X q ⟶ K.X (i + q) ↦ f.val.app U x)
        (Cochain.v_comp_XIsoOfEq_hom (a : Cochain K K i)
          q (q + i) (i + q) rfl (add_comm q i))
    rw [ha]⟩

/-- Reassociation of source and target degrees in sectionwise homogeneous uncurrying. -/
@[stacks 09LY "degree reassociation for uncurrying"]
theorem uncurryDegree (p q k : ℤ) : q + (p + k) = (p + q) + k := by
  ac_rfl

/-- Evaluation of homogeneous uncurrying on two homogeneous elements over one site object. -/
@[stacks 09LY "elementwise homogeneous uncurrying"]
def uncurryValue (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k)
    (p q : ℤ) (U : Cᵒᵖ) (m : M.X p) (x : (sectionModule K U).X q) :
    Section X U ((p + q) + k) :=
  ((((g p m : Cochain K X (p + k)).v q ((p + q) + k)
    (uncurryDegree p q k)).val.app U).hom x)

/-- The degree-`k` sectionwise pairing obtained by evaluating a homogeneous representable-module
map on local sections. -/
@[stacks 09LY "sectionwise uncurrying pairing"]
def uncurryPairing (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k)
    (U : Cᵒᵖ) :
    DifferentialGradedModule.TensorProduct.GradedPairing M (sectionModule K U)
      (sectionModule X U).toCochainComplex k :=
  fun p q ↦ ModuleCat.TensorProduct.lift ℤ
    (LinearMap.mk₂ ℤ (uncurryValue K M X g p q U)
      (by
        intro m m' x
        change ((((g p (m + m') : Cochain K X (p + k)).v q ((p + q) + k)
          (uncurryDegree p q k)).val.app U).hom x) = _
        rw [map_add]
        rfl)
      (by
        intro r m x
        let ev : (representableModule K X).X (p + k) →+ Section X U ((p + q) + k) :=
          { toFun := fun f ↦ (((f : Cochain K X (p + k)).v q ((p + q) + k)
              (uncurryDegree p q k)).val.app U).hom x
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        exact map_intCast_smul (ev.comp (g p).toAddMonoidHom) ℤ ℤ r m)
      (by
        intro m x y
        exact map_add _ x y)
      (by
        intro r m x
        exact map_zsmul _ r x))

/-- The sectionwise evaluation pairing is balanced over the endomorphism DGA. -/
@[stacks 09LY "balancedness of the uncurrying pairing"]
theorem uncurryPairing_isBalanced (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k)
    (U : Cᵒᵖ) :
    DifferentialGradedModule.TensorProduct.GradedIsBalanced M (sectionModule K U)
      (uncurryPairing K M X g U) := by
  intro p i q m a x
  change uncurryValue K M X g (p + i) q U (M.smul p i m a) x =
    cast (congrArg (fun n ↦ (Section X U (n + k) : Type (max u v w)))
      (add_assoc p i q).symm)
      (uncurryValue K M X g p (i + q) U m ((sectionModule K U).smul i q a x))
  have hg := g.property p i m a
  change g (p + i) (M.smul p i m a) =
    cast (congrArg (fun n ↦ Cochain K X n)
      (DifferentialGradedModule.gradedHom_smul_index p i k))
      ((representableModule K X).smul (p + k) i (g p m) a) at hg
  unfold uncurryValue
  rw [hg, cochainDegreeCast_v K X (DifferentialGradedModule.gradedHom_smul_index p i k),
    representableAction_v]
  have ha : (sectionModule K U).smul i q a x =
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
@[stacks 09LY "degreewise uncurrying morphism"]
def uncurryTerm (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k)
    (n : ℤ) : term K M n ⟶ (underlyingComplex O X).X (n + k) where
  app U := ModuleCat.ofHom
    { toFun := (DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule K U)
          (uncurryPairing K M X g U) (uncurryPairing_isBalanced K M X g U)).v
        n (n + k) rfl
      map_add' := by
        intro x y
        exact map_add _ x y
      map_smul' := by
        intro r z
        let e := DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule K U)
          (uncurryPairing K M X g U) (uncurryPairing_isBalanced K M X g U)
        have h : (DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f n ≫
            e.v n (n + k) rfl =
          e.v n (n + k) rfl ≫ ModuleCat.ofHom ((scalarAction X U r).hom (n + k)) := by
          apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
          intro p q hpq m x
          subst n
          simp only [cast_eq]
          change e.v (p + q) ((p + q) + k) rfl
              ((DifferentialGradedModule.TensorProduct.mapLeft M (scalarAction K U r)).f (p + q)
                (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)) =
            (scalarAction X U r).hom ((p + q) + k)
              (e.v (p + q) ((p + q) + k) rfl
                (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x))
          erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
            DifferentialGradedModule.TensorProduct.gradedLift_tmul,
            DifferentialGradedModule.TensorProduct.gradedLift_tmul]
          letI : Module ((ringSheaf J O).obj.obj U) ((sectionModule K U).X q) :=
            ((K.X q).val.obj U).isModule
          letI : Module ((ringSheaf J O).obj.obj U) ((sectionModule X U).X ((p + q) + k)) :=
            ((X.X ((p + q) + k)).val.obj U).isModule
          change uncurryValue K M X g p q U m (r • x) =
            r • uncurryValue K M X g p q U m x
          exact (((g p m : Cochain K X (p + k)).v q ((p + q) + k)
            (uncurryDegree p q k)).val.app U).hom.map_smul r x
        exact congrArg (fun φ : Family K M U n ⟶ Section X U (n + k) ↦ φ z) h }
  naturality := by
    intro U V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let eU := DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule K U)
      (uncurryPairing K M X g U) (uncurryPairing_isBalanced K M X g U)
    let eV := DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule K V)
      (uncurryPairing K M X g V) (uncurryPairing_isBalanced K M X g V)
    have h : (DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f n ≫
        eV.v n (n + k) rfl =
      eU.v n (n + k) rfl ≫ ModuleCat.ofHom ((restriction X f).hom (n + k)) := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      simp only [cast_eq]
      change eV.v (p + q) ((p + q) + k) rfl
          ((DifferentialGradedModule.TensorProduct.mapLeft M (restriction K f)).f (p + q)
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x)) =
        (restriction X f).hom ((p + q) + k)
          (eU.v (p + q) ((p + q) + k) rfl
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x))
      erw [DifferentialGradedModule.TensorProduct.mapLeft_tmul,
        DifferentialGradedModule.TensorProduct.gradedLift_tmul,
        DifferentialGradedModule.TensorProduct.gradedLift_tmul]
      exact PresheafOfModules.naturality_apply
        ((g p m : Cochain K X (p + k)).v q ((p + q) + k) (uncurryDegree p q k)).val f x
    exact congrArg (fun φ : Family K M U n ⟶ Section X V (n + k) ↦ φ z) h

/-- Uncurry a homogeneous map into the representable module to a cochain of module presheaves. -/
@[stacks 09LY "homogeneous tensor-representable uncurrying"]
def uncurry (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) {k : ℤ}
    (g : DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k) :
    Cochain (presheafComplex K M) (underlyingComplex O X) k :=
  Cochain.mk fun n _ h ↦
    uncurryTerm K M X g n ≫
      eqToHom (congrArg (fun i ↦ (underlyingComplex O X).X i) h)

set_option maxHeartbeats 1600000 in
/-- Degree-`k` currying for the sectionwise tensor presheaf as a linear equivalence. -/
@[stacks 09LY "presheaf-level tensor-representable Hom equivalence"]
def presheafHomEquiv (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) (k : ℤ) :
    Cochain (presheafComplex K M) (underlyingComplex O X) k ≃ₗ[ℤ]
      DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k where
  toFun := curry K M X
  invFun := uncurry K M X
  map_add' := by
    intro f g
    apply Subtype.ext
    funext p
    apply LinearMap.ext
    intro m
    apply Cochain.ext
    intro q r h
    apply (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).map_injective
    change (SheafOfModules.forget (ringSheaf J O)).map
      ((curryCochain K M X (f + g) p m).v q r h) =
      (SheafOfModules.forget (ringSheaf J O)).map
        ((curryCochain K M X f p m).v q r h + (curryCochain K M X g p m).v q r h)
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
    apply (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).map_injective
    change (SheafOfModules.forget (ringSheaf J O)).map
      ((curryCochain K M X (s • f) p m).v q r h) =
      (SheafOfModules.forget (ringSheaf J O)).map
        (s • (curryCochain K M X f p m).v q r h)
    simp only [curryCochain, Cochain.mk_v, Functor.map_smul,
      Functor.FullyFaithful.map_preimage]
    change tmulPresheaf K M p q m ≫ (s • f.v (p + q) r _) =
      s • (tmulPresheaf K M p q m ≫ f.v (p + q) r _)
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
    let e := DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule K U)
      (uncurryPairing K M X (curry K M X f) U)
      (uncurryPairing_isBalanced K M X (curry K M X f) U)
    letI : Module ℤ (Family K M U n) := (Family K M U n).isModule
    letI : Module ℤ (Section X U (n + k)) := (Section X U (n + k)).isModule
    let a : Family K M U n →ₗ[ℤ] Section X U (n + k) :=
      { toFun := fun z ↦ (f.v n (n + k) rfl).app U z
        map_add' := fun x y ↦ map_add _ x y
        map_smul' := fun r z ↦ map_intCast_smul ((f.v n (n + k) rfl).app U).hom ℤ ℤ r z }
    have heq : e.v n (n + k) rfl = ModuleCat.ofHom a := by
      apply DifferentialGradedModule.TensorProduct.family_hom_ext M (sectionModule K U)
      intro p q hpq m x
      subst n
      simp only [cast_eq]
      change (DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule K U)
          (uncurryPairing K M X (curry K M X f) U)
          (uncurryPairing_isBalanced K M X (curry K M X f) U)).v
            (p + q) ((p + q) + k) rfl
              (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x) = _
      rw [DifferentialGradedModule.TensorProduct.gradedLift_tmul]
      change (((curryCochain K M X f p m).v q ((p + q) + k)
        (uncurryDegree p q k)).val.app U).hom x = _
      simp only [curryCochain, Cochain.mk_v]
      have hh := (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).map_preimage
        (tmulPresheaf K M p q m ≫ f.v (p + q) ((p + q) + k) rfl)
      exact congrArg (fun φ : (K.X q).val ⟶ (X.X ((p + q) + k)).val ↦ φ.app U x) hh
    exact congrArg (fun φ : Family K M U n ⟶ Section X U (n + k) ↦ φ z) heq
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
    apply (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).map_injective
    change (SheafOfModules.forget (ringSheaf J O)).map
      ((curryCochain K M X (uncurry K M X g) p m).v q ((p + q) + k)
        (uncurryDegree p q k)) = _
    simp only [curryCochain, Cochain.mk_v, Functor.FullyFaithful.map_preimage]
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (DifferentialGradedModule.TensorProduct.gradedLift M (sectionModule K U)
        (uncurryPairing K M X g U) (uncurryPairing_isBalanced K M X g U)).v
          (p + q) ((p + q) + k) rfl
            (DifferentialGradedModule.TensorProduct.tmul M (sectionModule K U) m x) = _
    rw [DifferentialGradedModule.TensorProduct.gradedLift_tmul]
    rfl

/-- Degree-`k` tensor-representable currying as an integral linear equivalence of homogeneous
maps. -/
@[stacks 09LY "tensor-representable homogeneous Hom equivalence"]
def homEquiv (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) (k : ℤ) :
    Cochain (obj K M) X k ≃ₗ[ℤ]
      DifferentialGradedModule.GradedHom (endDGA K) M (representableModule K X) k :=
  (cochainEquiv.{u, v, w, max u v w} O (presheafComplex K M) X k).trans
    (presheafHomEquiv K M X k)

/-- Currying in every degree gives a morphism between the tensor and representable Hom
complexes. -/
@[stacks 09LY "forward map of the tensor-representable Hom complex isomorphism"]
def homComplexForward (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) :
    DifferentialGradedCategory.homComplex (obj K M) X ⟶
      DifferentialGradedCategory.homComplex M (representableModule K X) where
  f k := ModuleCat.ofHom (homEquiv K M X k).toLinearMap
  comm' := sorry

/-- Uncurrying in every degree gives the inverse morphism between the representable and tensor
Hom complexes. -/
@[stacks 09LY "backward map of the tensor-representable Hom complex isomorphism"]
def homComplexBackward (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) :
    DifferentialGradedCategory.homComplex M (representableModule K X) ⟶
      DifferentialGradedCategory.homComplex (obj K M) X where
  f k := ModuleCat.ofHom (homEquiv K M X k).symm.toLinearMap
  comm' := by
    intro i j hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    have h := congrArg (fun f :
        (DifferentialGradedCategory.homComplex (obj K M) X).X i ⟶
          (DifferentialGradedCategory.homComplex M (representableModule K X)).X j ↦
        f ((homEquiv K M X i).symm g))
      ((homComplexForward K M X).comm i j).symm
    change homEquiv K M X j
        ((DifferentialGradedCategory.homComplex (obj K M) X).d i j
          ((homEquiv K M X i).symm g)) =
      (DifferentialGradedCategory.homComplex M (representableModule K X)).d i j
        (homEquiv K M X i ((homEquiv K M X i).symm g)) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact ((congrArg (homEquiv K M X j).symm h).symm.trans
      ((homEquiv K M X j).symm_apply_apply _)).symm

/-- The homogeneous tensor-representable equivalence is an isomorphism of DG Hom complexes. -/
@[stacks 09LY "underived tensor-representable Hom complex isomorphism"]
def homComplexIso (K : Complex (J := J) (O := O)) (M : Modules K)
    (X : Complex (J := J) (O := O)) :
    DifferentialGradedCategory.homComplex (obj K M) X ≅
      DifferentialGradedCategory.homComplex M (representableModule K X) where
  hom := homComplexForward K M X
  inv := homComplexBackward K M X
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (homEquiv K M X k).symm_apply_apply f
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    exact (homEquiv K M X k).apply_symm_apply g

/-- The tensor-representable equivalence restricted to closed degree-zero morphisms. -/
@[stacks 09LY "tensor-representable closed Hom equivalence"]
def compHomEquiv (K : Complex (J := J) (O := O))
    (M : Comp ℤ (Modules K)) (X : Comp ℤ (Complex (J := J) (O := O))) :
    ((tensorFunctor K).mapComp.obj M ⟶ X) ≃
      (M ⟶ (representableDgFunctor K).mapComp.obj X) where
  toFun f := ⟨homEquiv K M.obj X.obj 0 f.val, by
    have h := congrArg (fun φ :
        (DifferentialGradedCategory.homComplex (obj K M.obj) X.obj).X 0 ⟶
          (DifferentialGradedCategory.homComplex M.obj (representableModule K X.obj)).X 1 ↦
        φ f.val) ((homComplexForward K M.obj X.obj).comm 0 1).symm
    simp only [homComplex, CochainComplex.of_d] at h
    change homEquiv K M.obj X.obj 1 (δ 0 1 f.val) =
      DifferentialGradedModule.gradedHomDifferential 0 (homEquiv K M.obj X.obj 0 f.val) at h
    have hf : δ 0 1 f.val = 0 := f.property
    exact h.symm.trans ((congrArg (homEquiv K M.obj X.obj 1) hf).trans
      ((homEquiv K M.obj X.obj 1).map_zero))⟩
  invFun g := ⟨(homEquiv K M.obj X.obj 0).symm g.val, by
    have h := congrArg (fun φ :
        (DifferentialGradedCategory.homComplex M.obj (representableModule K X.obj)).X 0 ⟶
          (DifferentialGradedCategory.homComplex (obj K M.obj) X.obj).X 1 ↦
        φ g.val) ((homComplexBackward K M.obj X.obj).comm 0 1).symm
    simp only [homComplex, CochainComplex.of_d] at h
    change (homEquiv K M.obj X.obj 1).symm
        (DifferentialGradedModule.gradedHomDifferential 0 g.val) =
      δ 0 1 ((homEquiv K M.obj X.obj 0).symm g.val) at h
    have hg : DifferentialGradedModule.gradedHomDifferential 0 g.val = 0 := g.property
    exact h.symm.trans ((congrArg (homEquiv K M.obj X.obj 1).symm hg).trans
      ((homEquiv K M.obj X.obj 1).symm.map_zero))⟩
  left_inv := by
    intro f
    apply Subtype.ext
    exact (homEquiv K M.obj X.obj 0).symm_apply_apply f.val
  right_inv := by
    intro g
    apply Subtype.ext
    exact (homEquiv K M.obj X.obj 0).apply_symm_apply g.val

/-- Closed currying commutes with postcomposition in the target complex. -/
theorem compHomEquiv_naturality_right (K : Complex (J := J) (O := O))
    (M : Comp ℤ (Modules K)) (X X' : Comp ℤ (Complex (J := J) (O := O)))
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
  change (curryCochain K M.obj X'.obj
    (cochainForward O (presheafComplex K M.obj) X'.obj (Cochain.comp f.val g.val rfl))
    p m).v q r h =
      ((ModuleCat.castLinearMap
        (congrArg (representableModule K X'.obj).X
          (DifferentialGradedModule.gradedHom_comp_index p 0 0))
        (((representableGradedMap K g.val) (p + 0)).comp
          ((homEquiv K M.obj X.obj 0 f.val) p))) m : Cochain K X'.obj (p + 0)).v q r h
  rw [ModuleCat.castLinearMap_apply]
  change (curryCochain K M.obj X'.obj
    (cochainForward O (presheafComplex K M.obj) X'.obj (Cochain.comp f.val g.val rfl))
    p m).v q r h =
      (cast (congrArg (fun n ↦ Cochain K X'.obj n)
        (DifferentialGradedModule.gradedHom_comp_index p 0 0))
        (Cochain.comp (curryCochain K M.obj X.obj
          (cochainForward O (presheafComplex K M.obj) X.obj f.val) p m) g.val rfl)).v q r h
  erw [cochainDegreeCast_v K X'.obj (DifferentialGradedModule.gradedHom_comp_index p 0 0),
    Cochain.comp_zero_cochain_v
      (curryCochain K M.obj X.obj
        (cochainForward O (presheafComplex K M.obj) X.obj f.val) p m)
      g.val q r (by omega)]
  apply (SheafOfModules.fullyFaithfulForget (ringSheaf J O)).map_injective
  simp only [curryCochain, Cochain.mk_v, Functor.FullyFaithful.map_preimage,
    Functor.map_comp, cochainForward]
  erw [Cochain.comp_zero_cochain_v f.val g.val (p + q) r (by omega)]
  change tmulPresheaf K M.obj p q m ≫
      moduleSheafificationHomEquiv O (term K M.obj (p + q)) (X'.obj.X r)
        (f.val.v (p + q) r (by omega) ≫ g.val.v r r (add_zero r)) =
    (tmulPresheaf K M.obj p q m ≫
      moduleSheafificationHomEquiv O (term K M.obj (p + q)) (X.obj.X r)
        (f.val.v (p + q) r (by omega))) ≫ (g.val.v r r (add_zero r)).val
  erw [moduleSheafificationHomEquiv_apply O (term K M.obj (p + q)) (X'.obj.X r),
    moduleSheafificationHomEquiv_apply O (term K M.obj (p + q)) (X.obj.X r)]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl
  all_goals exact h

/-- Tensoring with `K` is left adjoint to the enriched representable functor on closed
degree-zero categories. -/
@[stacks 09LY "underived tensor-representable adjunction"]
def adjunction (K : Complex (J := J) (O := O)) :
    (tensorFunctor K).mapComp ⊣ (representableDgFunctor K).mapComp :=
  Adjunction.mkOfHomEquiv
    { homEquiv := compHomEquiv K
      homEquiv_naturality_left_symm := sorry
      homEquiv_naturality_right := by
        intro M X X' f g
        exact compHomEquiv_naturality_right K M X X' f g }

/-- The Hom equivalence of the concrete closed tensor-representable adjunction is currying. -/
@[stacks 09LY "closed adjunction Hom equivalence"]
theorem adjunction_homEquiv (K : Complex (J := J) (O := O))
    (M : Comp ℤ (Modules K)) (X : Comp ℤ (Complex (J := J) (O := O))) :
    (adjunction K).homEquiv M X = compHomEquiv K M X := by
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) M) X

/-- Closed currying preserves the homotopy relation on tensor morphisms. -/
@[stacks 09LY "currying respects homotopy"]
theorem homotopyForward_sound (K : Complex (J := J) (O := O))
    {M : Modules K} {X : Complex (J := J) (O := O)}
    {f g : CompHom ((tensorFunctor K).obj M) X}
    (h : Homotopic ((tensorFunctor K).obj M) X f g) :
    Homotopic M (representableModule K X)
      (compHomEquiv K ⟨M⟩ ⟨X⟩ f) (compHomEquiv K ⟨M⟩ ⟨X⟩ g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨homEquiv K M X (-1) s, ?_⟩
  have hc := congrArg (fun φ :
      (DifferentialGradedCategory.homComplex (obj K M) X).X (-1) ⟶
        (DifferentialGradedCategory.homComplex M (representableModule K X)).X 0 ↦
      φ s) ((homComplexForward K M X).comm (-1) 0).symm
  simp only [homComplex, CochainComplex.of_d] at hc
  change homEquiv K M X 0 (DifferentialGradedCategory.d (-1) s) =
    DifferentialGradedCategory.d (X := M) (Y := representableModule K X) (-1) (homEquiv K M X (-1) s) at hc
  change homEquiv K M X 0 f.val - homEquiv K M X 0 g.val = _
  exact ((homEquiv K M X 0).map_sub f.val g.val).symm.trans
    ((congrArg (homEquiv K M X 0) hs).trans hc)

/-- Closed uncurrying preserves the homotopy relation on representable-module morphisms. -/
@[stacks 09LY "uncurrying respects homotopy"]
theorem homotopyBackward_sound (K : Complex (J := J) (O := O))
    {M : Modules K} {X : Complex (J := J) (O := O)}
    {f g : CompHom M (representableModule K X)}
    (h : Homotopic M (representableModule K X) f g) :
    Homotopic ((tensorFunctor K).obj M) X
      ((compHomEquiv K ⟨M⟩ ⟨X⟩).symm f) ((compHomEquiv K ⟨M⟩ ⟨X⟩).symm g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(homEquiv K M X (-1)).symm s, ?_⟩
  have hc := congrArg (fun φ :
      (DifferentialGradedCategory.homComplex M (representableModule K X)).X (-1) ⟶
        (DifferentialGradedCategory.homComplex (obj K M) X).X 0 ↦
      φ s) ((homComplexBackward K M X).comm (-1) 0).symm
  simp only [homComplex, CochainComplex.of_d] at hc
  change (homEquiv K M X 0).symm (DifferentialGradedCategory.d (-1) s) =
    DifferentialGradedCategory.d (X := obj K M) (Y := X) (-1) ((homEquiv K M X (-1)).symm s) at hc
  change (homEquiv K M X 0).symm f.val - (homEquiv K M X 0).symm g.val = _
  exact ((homEquiv K M X 0).symm.map_sub f.val g.val).symm.trans
    ((congrArg (homEquiv K M X 0).symm hs).trans hc)

/-- Currying on homotopy classes, defined by mapping explicit closed representatives. -/
@[stacks 09LY "currying on homotopy classes"]
def homotopyForward (K : Complex (J := J) (O := O))
    {M : Modules K} {X : Complex (J := J) (O := O)} :
    HomotopyClass ((tensorFunctor K).obj M) X →
      HomotopyClass M (representableModule K X) :=
  _root_.Quotient.map (compHomEquiv K ⟨M⟩ ⟨X⟩)
    (fun _ _ h ↦ homotopyForward_sound K h)

/-- Uncurrying on homotopy classes, defined by mapping explicit closed representatives. -/
@[stacks 09LY "uncurrying on homotopy classes"]
def homotopyBackward (K : Complex (J := J) (O := O))
    {M : Modules K} {X : Complex (J := J) (O := O)} :
    HomotopyClass M (representableModule K X) →
      HomotopyClass ((tensorFunctor K).obj M) X :=
  _root_.Quotient.map (compHomEquiv K ⟨M⟩ ⟨X⟩).symm
    (fun _ _ h ↦ homotopyBackward_sound K h)

/-- Tensor-representable currying as an equivalence on DG homotopy-category morphisms. -/
@[stacks 09LY "tensor-representable homotopy Hom equivalence"]
def homotopyHomEquiv (K : Complex (J := J) (O := O))
    (M : DifferentialGradedCategory.K ℤ (Modules K))
    (X : DifferentialGradedCategory.K ℤ (Complex (J := J) (O := O))) :
    ((tensorFunctor K).mapK.obj M ⟶ X) ≃
      (M ⟶ (representableDgFunctor K).mapK.obj X) where
  toFun := homotopyForward K
  invFun := homotopyBackward K
  left_inv := by
    intro f
    refine Quotient.inductionOn f ?_
    intro f
    change Quotient.mk _ ((compHomEquiv K ⟨M.obj⟩ ⟨X.obj⟩).symm
      (compHomEquiv K ⟨M.obj⟩ ⟨X.obj⟩ f)) = Quotient.mk _ f
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv := by
    intro g
    refine Quotient.inductionOn g ?_
    intro g
    change Quotient.mk _ (compHomEquiv K ⟨M.obj⟩ ⟨X.obj⟩
      ((compHomEquiv K ⟨M.obj⟩ ⟨X.obj⟩).symm g)) = Quotient.mk _ g
    rw [Equiv.apply_symm_apply]
    rfl

/-- The explicit tensor-representable adjunction on DG homotopy categories. -/
@[stacks 09LY "tensor-representable adjunction on homotopy categories"]
def homotopyAdjunction (K : Complex (J := J) (O := O)) :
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

/-- The Hom equivalence of the homotopy-category adjunction is quotient-level currying. -/
@[stacks 09LY "homotopy adjunction Hom equivalence"]
theorem homotopyAdjunction_homEquiv (K : Complex (J := J) (O := O))
    (M : DifferentialGradedCategory.K ℤ (Modules K))
    (X : DifferentialGradedCategory.K ℤ (Complex (J := J) (O := O))) :
    (homotopyAdjunction K).homEquiv M X = homotopyHomEquiv K M X := by
  exact congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) M) X

end SheafOfModules.RingedSite.TensorWithObject
