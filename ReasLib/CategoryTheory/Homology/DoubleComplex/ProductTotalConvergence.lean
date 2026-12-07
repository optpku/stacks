module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import ReasLib.CategoryTheory.Homology.DoubleComplex.ProductTotal

/-!
# Assembly of corrections for product totals

The induction in Stacks 09J0 may change the last component of the preceding
partial primitive. Thus component `p` stabilizes at stage `p + 1`, rather than
at stage `p`. The assembly below keeps this delay explicit and proves that the
assembled map is a primitive whenever the finite-stage equations hold.

The initial and successor corrections below are proved from the actual total-cycle
and stage equations and exactness of the relevant homology rows, up to epimorphic
refinement. Finite histories below are constructed from a pullback and kernels
of finite systems of correction equations; their transition maps are proved epi.
The kernel of the tower defect enforces genuine transition compatibility.
Epimorphy of its projection is proved under the separately stated sufficient
hypothesis of enough projectives. A CountableAB4Star-only result is not asserted:
Stacks, immediately before the Mittag-Leffler lemma, warns that AB4* alone does
not make Mittag-Leffler inverse limits exact. Arbitrary maps into an epimorphism
need not lift.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape HomologicalComplex
open scoped HomologicalComplex₂

noncomputable section

universe v u

namespace HomologicalComplex₂.ProductTotal.Convergence

section CommonRefinement

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    (X : C) (Y : ℕ → C) (π : ∀ n, Y n ⟶ X)

/-- A canonical common refinement of a countable family over a fixed object:
pull back the product of the family along the diagonal. This does not impose
compatibility with any transition maps between the members of the family. -/
def commonRefinement : C :=
  pullback (Pi.lift (fun _ : ℕ => 𝟙 X)) (Limits.Pi.map π)

/-- The projection of the common refinement to its base. -/
def commonRefinementMap : commonRefinement X Y π ⟶ X :=
  pullback.fst _ _

/-- The specified projection to one of the refinements. -/
def commonRefinementToStage (n : ℕ) : commonRefinement X Y π ⟶ Y n :=
  pullback.snd _ _ ≫ Pi.π Y n

set_option backward.isDefEq.respectTransparency false in
/-- Every stage projection lies over the same base morphism. -/
@[reassoc]
theorem commonRefinementToStage_fac (n : ℕ) :
    commonRefinementToStage X Y π n ≫ π n = commonRefinementMap X Y π := by
  have h := congrArg (fun t => t ≫ Pi.π (fun _ : ℕ => X) n)
    (pullback.condition (f := Pi.lift (fun _ : ℕ => 𝟙 X)) (g := Limits.Pi.map π))
  simpa only [commonRefinementToStage, commonRefinementMap, Category.assoc,
    Pi.lift_π, Category.comp_id, Limits.Pi.map_π] using h.symm

set_option backward.isDefEq.respectTransparency false in
/-- Exact countable products make the canonical common refinement epimorphic.
This is a statement about morphisms, and uses no sections of the input epis. -/
theorem epi_commonRefinementMap [CountableAB4Star C] [∀ n, Epi (π n)] :
    Epi (commonRefinementMap X Y π) := by
  let α : Discrete.functor Y ⟶ Discrete.functor (fun _ : ℕ => X) :=
    Discrete.natTrans (fun n => π n.as)
  haveI (i : Discrete ℕ) : Epi (α.app i) := by
    change Epi (π i.as)
    infer_instance
  haveI : Epi α := NatTrans.epi_of_epi_app α
  haveI : Epi (Limits.Pi.map π) := by
    change Epi ((lim : (Discrete ℕ ⥤ C) ⥤ C).map α)
    infer_instance
  exact Abelian.epi_pullback_of_epi_g _ (Limits.Pi.map π)

end CommonRefinement

section CompatibleRefinementTower

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- An explicitly supplied epi tower over a test object. This records a tower;
it does not construct finite corrections or their transitions. -/
structure RefinementTower (X : C) (Y : ℕ → C) (π : ∀ n, Y n ⟶ X) where
  transition : ∀ n, Y (n + 1) ⟶ Y n
  transition_fac : ∀ n, transition n ≫ π n = π (n + 1)
  transition_epi : ∀ n, Epi (transition n)
  stage_epi : ∀ n, Epi (π n)

/-- The pullback of two stages over the test object. This alone does not
impose the transition equation or the finite correction equations. -/
def finiteStagePullback {X : C} {Y : ℕ → C} (π : ∀ n, Y n ⟶ X)
    (n : ℕ) : C := pullback (π n) (π (n + 1))

def finiteStagePullback_fst {X : C} {Y : ℕ → C} (π : ∀ n, Y n ⟶ X)
    (n : ℕ) : finiteStagePullback π n ⟶ Y n := pullback.fst _ _

def finiteStagePullback_snd {X : C} {Y : ℕ → C} (π : ∀ n, Y n ⟶ X)
    (n : ℕ) : finiteStagePullback π n ⟶ Y (n + 1) := pullback.snd _ _

@[reassoc]
theorem finiteStagePullback_condition {X : C} {Y : ℕ → C}
    (π : ∀ n, Y n ⟶ X) (n : ℕ) :
    finiteStagePullback_fst π n ≫ π n =
      finiteStagePullback_snd π n ≫ π (n + 1) :=
  pullback.condition

/-- The product containing all finite stages of a refinement tower. -/
def refinementTowerProduct {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (_R : RefinementTower X Y π) : C := ∏ᶜ Y

/-- The shift map records the transition equation in every component. -/
def refinementTowerShift {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) : refinementTowerProduct R ⟶ refinementTowerProduct R :=
  Pi.lift (fun n => Pi.π Y (n + 1) ≫ R.transition n)

/-- The shift-minus-identity defect of a family of finite solutions. -/
def refinementTowerDefect {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) : refinementTowerProduct R ⟶ refinementTowerProduct R :=
  refinementTowerShift R - 𝟙 _

/-- The compatible infinite refinement is the kernel of the shift-minus-identity
map. Its elements therefore satisfy every successive transition equation. -/
def infiniteRefinement {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) : C := kernel (refinementTowerDefect R)

/-- Projection of the compatible infinite refinement to a finite stage. -/
def infiniteRefinementToStage {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) (n : ℕ) : infiniteRefinement R ⟶ Y n :=
  kernel.ι (refinementTowerDefect R) ≫ Pi.π Y n

/-- Projection to the test object used by the finite correction. -/
def infiniteRefinementToTest {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) : infiniteRefinement R ⟶ X :=
  infiniteRefinementToStage R 0 ≫ π 0

set_option backward.isDefEq.respectTransparency false in
/-- The kernel equation gives the genuine transition compatibility. -/
theorem infiniteRefinementToStage_transition
    {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) (n : ℕ) :
    infiniteRefinementToStage R (n + 1) ≫ R.transition n =
      infiniteRefinementToStage R n := by
  have h := congrArg (fun t => t ≫ Pi.π Y n)
    (kernel.condition (refinementTowerDefect R))
  apply sub_eq_zero.mp
  simpa only [refinementTowerDefect, refinementTowerShift, Preadditive.comp_sub,
    Preadditive.sub_comp, Category.assoc, Pi.lift_π, Category.id_comp, Category.comp_id,
    zero_comp, infiniteRefinementToStage] using h

/-- The commuting triangles make all stage projections induce the same map to
 the test object. -/
theorem infiniteRefinementToTest_stage
    {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) (n : ℕ) :
    infiniteRefinementToStage R n ≫ π n = infiniteRefinementToTest R := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← R.transition_fac n, ← Category.assoc,
      infiniteRefinementToStage_transition R n]
    exact ih


set_option backward.isDefEq.respectTransparency false in
/-- A projective epimorphic cover of the test object suffices to prove that the
compatible kernel projects epimorphically. Lifts are made only from the
projective object and their transition equations are verified before taking
the kernel. No epimorphism is assumed to have a section. -/
theorem epi_infiniteRefinementToTest_of_projectiveCover
    {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) {P : C} [Projective P]
    (f : P ⟶ X) [Epi f] : Epi (infiniteRefinementToTest R) := by
  letI (n : ℕ) : Epi (R.transition n) := R.transition_epi n
  letI : Epi (π 0) := R.stage_epi 0
  let a : ∀ n : ℕ, P ⟶ Y n :=
    Nat.rec (motive := fun n => P ⟶ Y n) (Projective.factorThru f (π 0))
      (fun n a => Projective.factorThru a (R.transition n))
  have ha : ∀ n : ℕ, a (n + 1) ≫ R.transition n = a n := by
    intro n
    exact Projective.factorThru_comp (a n) (R.transition n)
  have h₀ : a 0 ≫ π 0 = f := Projective.factorThru_comp f (π 0)
  have hb : Pi.lift a ≫ refinementTowerDefect R = 0 := by
    apply Pi.hom_ext
    intro n
    simp only [refinementTowerDefect, refinementTowerShift, refinementTowerProduct,
      Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Pi.lift_π, Pi.lift_π_assoc,
      Category.comp_id, Category.id_comp, zero_comp]
    exact sub_eq_zero.mpr (ha n)
  let l : P ⟶ infiniteRefinement R := kernel.lift _ (Pi.lift a) hb
  have hl : l ≫ infiniteRefinementToTest R = f := by
    simpa only [l, infiniteRefinementToTest, infiniteRefinementToStage,
      Category.assoc, kernel.lift_ι_assoc, Pi.lift_π_assoc] using h₀
  exact epi_of_epi_fac hl

/-- In a category with enough projectives the compatible infinite projection is
an epimorphism. This sufficient hypothesis is stated explicitly; exactness of
countable products alone is not used as a substitute for a lifting argument. -/
theorem epi_infiniteRefinementToTest_of_enoughProjectives [EnoughProjectives C]
    {X : C} {Y : ℕ → C} {π : ∀ n, Y n ⟶ X}
    (R : RefinementTower X Y π) : Epi (infiniteRefinementToTest R) :=
  epi_infiniteRefinementToTest_of_projectiveCover R (Projective.π X)

end CompatibleRefinementTower

/-- The finite homology correction used in Stacks 09J0, expressed without
elementwise lifting. After an epimorphic refinement a cycle whose image class
vanishes is the sum of a cycle from the preceding column and a boundary.
No splitting of an epimorphism or choice of representatives is assumed. -/
theorem cycle_correction_up_to_refinement
    {C : Type u} [Category.{v} C] [Abelian C]
    {S₀ S₁ S₂ : ShortComplex C} (φ : S₀ ⟶ S₁) (ψ : S₁ ⟶ S₂)
    (w : ShortComplex.homologyMap φ ≫ ShortComplex.homologyMap ψ = 0)
    (hex : (ShortComplex.mk _ _ w).Exact)
    {X : C} (z : X ⟶ S₁.X₂) (hz : z ≫ S₁.g = 0)
    (hclass : (S₁.liftCycles z hz ≫ S₁.homologyπ) ≫
      ShortComplex.homologyMap ψ = 0) :
    ∃ (X' : C) (π : X' ⟶ X) (_ : Epi π)
      (a : X' ⟶ S₀.X₂) (_ : a ≫ S₀.g = 0) (b : X' ⟶ S₁.X₁),
      π ≫ z = a ≫ φ.τ₂ + b ≫ S₁.f := by
  obtain ⟨X₁, π₁, hπ₁, α, hα⟩ :=
    hex.exact_up_to_refinements (S₁.liftCycles z hz ≫ S₁.homologyπ) hclass
  obtain ⟨X₂, π₂, hπ₂, a, ha, hα'⟩ := S₀.eq_liftCycles_homologyπ_up_to_refinements α
  have hc : (π₂ ≫ π₁ ≫ S₁.liftCycles z hz) ≫ S₁.homologyπ =
      (S₀.liftCycles a ha ≫ ShortComplex.cyclesMap φ) ≫ S₁.homologyπ := by
    calc
      _ = (π₂ ≫ α) ≫ ShortComplex.homologyMap φ := by
        simpa only [Category.assoc] using congrArg (fun t => π₂ ≫ t) hα
      _ = _ := by
        rw [hα']
        simp only [Category.assoc, ShortComplex.homologyπ_naturality]
  obtain ⟨X₃, π₃, hπ₃, b, hb⟩ :=
    (S₁.comp_homologyπ_eq_iff_up_to_refinements _ _).mp hc
  refine ⟨X₃, π₃ ≫ π₂ ≫ π₁, inferInstance, π₃ ≫ a,
    by simp only [Category.assoc, ha, comp_zero], b, ?_⟩
  simpa only [Preadditive.add_comp, Category.assoc, ShortComplex.liftCycles_i,
    ShortComplex.liftCycles_i_assoc, ShortComplex.cyclesMap_i, ShortComplex.toCycles_i] using
    congrArg (fun t => t ≫ S₁.iCycles) hb

set_option backward.isDefEq.respectTransparency false in
/-- The finite correction for three actual consecutive columns. The preceding
column contributes a vertical cycle, so changing the previous primitive by this
term preserves its previous vertical boundary equation. -/
theorem row_cycle_correction_up_to_refinement
    {C : Type u} [Category.{v} C] [Abelian C]
    (A : CochainComplex (CochainComplex C ℤ) ℕ) (n : ℕ) (q : ℤ)
    (hex : (((homologyFunctor C (up ℤ) q).mapHomologicalComplex (up ℕ)).obj A).ExactAt (n + 1))
    {X : C} (z : X ⟶ (A.X (n + 1)).X q)
    (hz : z ≫ (A.X (n + 1)).d q (q + 1) = 0)
    (hclass : ((A.X (n + 1)).liftCycles z (q + 1) (by simp) hz ≫
      (A.X (n + 1)).homologyπ q) ≫ homologyMap (A.d (n + 1) (n + 2)) q = 0) :
    ∃ (X' : C) (π : X' ⟶ X) (_ : Epi π)
      (a : X' ⟶ (A.X n).X q) (_ : a ≫ (A.X n).d q (q + 1) = 0)
      (b : X' ⟶ (A.X (n + 1)).X (q - 1)),
      π ≫ z = a ≫ (A.d n (n + 1)).f q + b ≫ (A.X (n + 1)).d (q - 1) q := by
  let φ := (shortComplexFunctor C (up ℤ) q).map (A.d n (n + 1))
  let ψ := (shortComplexFunctor C (up ℤ) q).map (A.d (n + 1) (n + 2))
  have w : ShortComplex.homologyMap φ ≫ ShortComplex.homologyMap ψ = 0 := by
    change homologyMap (A.d n (n + 1)) q ≫
      homologyMap (A.d (n + 1) (n + 2)) q = 0
    rw [← homologyMap_comp, A.d_comp_d, homologyMap_zero]
  have hex' : (ShortComplex.mk _ _ w).Exact :=
    (exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)).mp hex
  have hz' : z ≫ ((A.X (n + 1)).sc q).g = 0 := by
    change z ≫ (A.X (n + 1)).d q ((up ℤ).next q) = 0
    rw [CochainComplex.next ℤ q]
    exact hz
  obtain ⟨X', π, hπ, a, ha, b, hb⟩ :=
    cycle_correction_up_to_refinement φ ψ w hex' z hz' hclass
  refine ⟨X', π, hπ, a, ?_,
    b ≫ ((A.X (n + 1)).XIsoOfEq (CochainComplex.prev ℤ q)).hom, ?_⟩
  · change a ≫ (A.X n).d q ((up ℤ).next q) = 0 at ha
    rw [CochainComplex.next ℤ q] at ha
    exact ha
  · rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
    exact hb

set_option backward.isDefEq.respectTransparency false in
/-- A correction using three specified cochain complexes and an exact homology row.
The representatives are produced only after epimorphic refinement. -/
theorem complex_cycle_correction_up_to_refinement
    {C : Type u} [Category.{v} C] [Abelian C]
    {L M N : CochainComplex C ℤ} (φ : L ⟶ M) (ψ : M ⟶ N)
    (hφψ : φ ≫ ψ = 0) (q₀ q : ℤ) (hq : q₀ + 1 = q)
    (hex : (ShortComplex.mk (homologyMap φ q) (homologyMap ψ q)
      (by rw [← homologyMap_comp, hφψ, homologyMap_zero])).Exact)
    {X : C} (z : X ⟶ M.X q) (hz : z ≫ M.d q (q + 1) = 0)
    (hclass : (M.liftCycles z (q + 1) (by simp) hz ≫ M.homologyπ q) ≫
      homologyMap ψ q = 0) :
    ∃ (X' : C) (π : X' ⟶ X) (_ : Epi π)
      (a : X' ⟶ L.X q) (_ : a ≫ L.d q (q + 1) = 0)
      (b : X' ⟶ M.X q₀),
      π ≫ z = a ≫ φ.f q + b ≫ M.d q₀ q := by
  let φ' := (shortComplexFunctor C (up ℤ) q).map φ
  let ψ' := (shortComplexFunctor C (up ℤ) q).map ψ
  have w : ShortComplex.homologyMap φ' ≫ ShortComplex.homologyMap ψ' = 0 := by
    change homologyMap φ q ≫ homologyMap ψ q = 0
    rw [← homologyMap_comp, hφψ, homologyMap_zero]
  have hz' : z ≫ (M.sc q).g = 0 := by
    change z ≫ M.d q ((up ℤ).next q) = 0
    rw [CochainComplex.next ℤ q]
    exact hz
  obtain ⟨X', π, hπ, a, ha, b, hb⟩ :=
    cycle_correction_up_to_refinement φ' ψ' w hex z hz' hclass
  refine ⟨X', π, hπ, a, ?_, b ≫ (M.XIsoOfEq (by rw [CochainComplex.prev ℤ q]; omega)).hom, ?_⟩
  · change a ≫ L.d q ((up ℤ).next q) = 0 at ha
    rw [CochainComplex.next ℤ q] at ha
    exact ha
  · rw [Category.assoc, HomologicalComplex.XIsoOfEq_hom_comp_d]
    exact hb

variable {C : Type u} [Category.{v} C] [Preadditive C]
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [HasTotal K]

/-- Projection onto horizontal degree `p` in total degree `n`. -/
def component (n p : ℤ) : (complex K).X n ⟶ (K.X p).X (n - p) :=
  πOfEq K p (n - p) (by omega)

/-- Assemble components indexed just by the horizontal degree. -/
def assemble {X : C} {n : ℤ}
    (f : ∀ p : ℤ, X ⟶ (K.X p).X (n - p)) : X ⟶ (complex K).X n :=
  lift K fun p q h ↦ f p ≫ ((K.X p).XIsoOfEq (by omega)).hom

@[reassoc (attr := simp)]
theorem assemble_component {X : C} {n : ℤ}
    (f : ∀ p : ℤ, X ⟶ (K.X p).X (n - p)) (p : ℤ) :
    assemble K f ≫ component K n p = f p := by
  simp [assemble, component]

/-- Equality into a product-total degree can be checked one horizontal degree at a time. -/
theorem component_hom_ext {X : C} {n : ℤ} (f g : X ⟶ (complex K).X n)
    (h : ∀ p : ℤ, f ≫ component K n p = g ≫ component K n p) : f = g := by
  apply π_hom_ext
  intro p q hpq
  obtain rfl : q = n - p := by omega
  exact h p

/-- Agreement below a column does not constrain the component in that column. -/
def AgreesBelow {X : C} {n : ℤ} (f g : X ⟶ (complex K).X n) (r : ℤ) : Prop :=
  ∀ p : ℤ, p < r → f ≫ component K n p = g ≫ component K n p

/-- A partial primitive satisfies the boundary equation through the stated column. -/
def CorrectThrough {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n) (r : ℤ) : Prop :=
  ∀ p : ℤ, p ≤ r →
    y ≫ (complex K).d n (n + 1) ≫ component K (n + 1) p =
      x ≫ component K (n + 1) p

/-- A correction in one specified column, extended by zero in every other column. -/
def columnCorrection {X : C} {n : ℤ} (r : ℤ)
    (z : X ⟶ (K.X r).X (n - r)) : X ⟶ (complex K).X n :=
  assemble K fun p ↦ if h : p = r then z ≫ eqToHom (by subst p; rfl) else 0

@[reassoc (attr := simp)]
theorem columnCorrection_component_self {X : C} {n : ℤ} (r : ℤ)
    (z : X ⟶ (K.X r).X (n - r)) :
    columnCorrection K r z ≫ component K n r = z := by
  simp [columnCorrection]

@[reassoc (attr := simp)]
theorem columnCorrection_component_ne {X : C} {n : ℤ} (r p : ℤ)
    (z : X ⟶ (K.X r).X (n - r)) (hp : p ≠ r) :
    columnCorrection K r z ≫ component K n p = 0 := by
  simp [columnCorrection, hp]

/-- Insert one specified bidegree into a product-total degree. The degree equality
is explicit, so finite correction calculations need no arbitrary identifications. -/
def columnCorrectionOfEq {X : C} {n : ℤ} (r s : ℤ) (h : r + s = n)
    (z : X ⟶ (K.X r).X s) : X ⟶ (complex K).X n :=
  lift K fun p q hpq ↦ if hp : p = r then
    z ≫ (XXIsoOfEq C (up ℤ) (up ℤ) K hp.symm (by omega)).hom else 0

@[reassoc (attr := simp)]
theorem columnCorrectionOfEq_π_self {X : C} {n : ℤ} (r s : ℤ) (h : r + s = n)
    (z : X ⟶ (K.X r).X s) :
    columnCorrectionOfEq K r s h z ≫ πOfEq K r s h = z := by
  simp [columnCorrectionOfEq, XXIsoOfEq]

@[reassoc (attr := simp)]
theorem columnCorrectionOfEq_π_ne {X : C} {n : ℤ} (r s : ℤ) (h : r + s = n)
    (z : X ⟶ (K.X r).X s) (p q : ℤ) (hpq : p + q = n) (hp : p ≠ r) :
    columnCorrectionOfEq K r s h z ≫ πOfEq K p q hpq = 0 := by
  simp [columnCorrectionOfEq, hp]

/-- Correctness can be used at any presentation of the same antidiagonal degree. -/
theorem CorrectThrough.πOfEq {X : C} {n : ℤ}
    {x : X ⟶ (complex K).X (n + 1)} {y : X ⟶ (complex K).X n} {r : ℤ}
    (hy : CorrectThrough K x y r) (p q : ℤ) (hpq : p + q = n + 1) (hp : p ≤ r) :
    y ≫ (complex K).d n (n + 1) ≫ πOfEq K p q hpq = x ≫ πOfEq K p q hpq := by
  obtain rfl : q = n + 1 - p := by omega
  exact hy p hp

/-- A correction supported in columns at least `r` preserves every earlier component. -/
theorem agreesBelow_add {X : C} {n : ℤ} (y z : X ⟶ (complex K).X n) (r : ℤ)
    (hz : ∀ p : ℤ, p < r → z ≫ component K n p = 0) :
    AgreesBelow K (y + z) y r := by
  intro p hp
  simp only [Preadditive.add_comp, hz p hp, add_zero]

/-- The finite step can add a correction in the previous last column and a new
component in the next column. Both increments are actual maps into the product
total. Every component strictly before the previous last column is preserved. -/
theorem agreesBelow_add_twoColumnCorrections {X : C} {n : ℤ}
    (y : X ⟶ (complex K).X n) (r : ℤ)
    (a : X ⟶ (K.X r).X (n - r))
    (b : X ⟶ (K.X (r + 1)).X (n - (r + 1))) :
    AgreesBelow K (y + columnCorrection K r a + columnCorrection K (r + 1) b) y r := by
  intro p hp
  simp only [Preadditive.add_comp,
    columnCorrection_component_ne K r p a (by omega),
    columnCorrection_component_ne K (r + 1) p b (by omega), add_zero]

/-- Earlier boundary equations are unchanged when the two components on which
they depend are unchanged. This is the locality used in a finite correction step. -/
theorem comp_d_component_eq_of_agreesBelow {X : C} {n : ℤ}
    (y z : X ⟶ (complex K).X n) {r p : ℤ}
    (h : AgreesBelow K y z r) (hp : p < r) :
    y ≫ (complex K).d n (n + 1) ≫ component K (n + 1) p =
      z ≫ (complex K).d n (n + 1) ≫ component K (n + 1) p := by
  have H (i j : ℤ) (hij : i + j = n) (hi : i < r) :
      y ≫ πOfEq K i j hij = z ≫ πOfEq K i j hij := by
    obtain rfl : j = n - i := by omega
    exact h i hi
  apply comp_d_πOfEq_eq_of_components_eq K y z p (n + 1 - p) (by omega)
  · exact H (p - 1) _ _ (by omega)
  · exact H p _ _ hp

/-- To extend correctness through column `r` to column `r + 1`, it suffices to
preserve components strictly before `r`, and check the last two boundary equations.
The component in column `r` is deliberately allowed to change. -/
theorem correctThrough_succ {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y z : X ⟶ (complex K).X n) (r : ℤ)
    (hy : CorrectThrough K x y r) (hzy : AgreesBelow K z y r)
    (hr : z ≫ (complex K).d n (n + 1) ≫ component K (n + 1) r =
      x ≫ component K (n + 1) r)
    (hr' : z ≫ (complex K).d n (n + 1) ≫ component K (n + 1) (r + 1) =
      x ≫ component K (n + 1) (r + 1)) :
    CorrectThrough K x z (r + 1) := by
  intro p hp
  by_cases hpr : p < r
  · exact (comp_d_component_eq_of_agreesBelow K z y hzy hpr).trans (hy p (by omega))
  · rcases (show p = r ∨ p = r + 1 by omega) with rfl | rfl
    · exact hr
    · exact hr'

/-- At each step the last component may change; all earlier components agree.
Consequently component `p` is constant from stage `p + 1` onwards. -/
theorem stage_component_eq {X : C} {n : ℤ}
    (y : ℕ → (X ⟶ (complex K).X n))
    (hstep : ∀ m : ℕ, AgreesBelow K (y (m + 1)) (y m) m)
    (p m : ℕ) (hm : p + 1 ≤ m) :
    y m ≫ component K n p = y (p + 1) ≫ component K n p := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact (hstep m p (by exact_mod_cast (show p < m by omega))).trans ih

/-- Assemble the stabilized components, using stage `p + 1` for component `p`.
Negative columns are assigned zero; applications to a coresolution use its actual
vanishing in those columns. No inverse or selection from an existence proof is used. -/
def stabilized {X : C} {n : ℤ} (y : ℕ → (X ⟶ (complex K).X n)) :
    X ⟶ (complex K).X n :=
  assemble K fun p ↦ if 0 ≤ p then
    y (p.toNat + 1) ≫ component K n p else 0

@[reassoc (attr := simp)]
theorem stabilized_component {X : C} {n : ℤ}
    (y : ℕ → (X ⟶ (complex K).X n)) (p : ℕ) :
    stabilized K y ≫ component K n p = y (p + 1) ≫ component K n p := by
  simp [stabilized]

/-- The assembled primitive agrees below column `m` with the finite primitive at
stage `m`. In particular it need not agree with that stage in column `m`. -/
theorem stabilized_agreesBelow
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (y : ℕ → (X ⟶ (complex K).X n))
    (hstep : ∀ m : ℕ, AgreesBelow K (y (m + 1)) (y m) m) (m : ℕ) :
    AgreesBelow K (stabilized K y) (y m) m := by
  intro p hp
  by_cases hp0 : 0 ≤ p
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
    rw [stabilized_component]
    exact (stage_component_eq K y hstep p m (by
      have hpm : p < m := by exact_mod_cast hp
      omega)).symm
  · exact (hK p (n - p) (by omega)).eq_of_tgt _ _

/-- Delayed stabilization assembles the finite boundary equations into an actual
boundary in the infinite product total. This statement is about morphisms from an
arbitrary object, not elements of an underlying set. -/
theorem stabilized_d
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : ℕ → (X ⟶ (complex K).X n))
    (hstep : ∀ m : ℕ, AgreesBelow K (y (m + 1)) (y m) m)
    (hcorrect : ∀ m : ℕ, CorrectThrough K x (y m) m) :
    stabilized K y ≫ (complex K).d n (n + 1) = x := by
  apply component_hom_ext
  intro p
  by_cases hp0 : 0 ≤ p
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
    have hp : (p : ℤ) < ((p + 1 : ℕ) : ℤ) := by omega
    simpa only [Category.assoc] using (comp_d_component_eq_of_agreesBelow K _ _
      (stabilized_agreesBelow K hK y hstep (p + 1)) hp).trans
      (hcorrect (p + 1) p (by omega))
  · exact (hK p (n + 1 - p) (by omega)).eq_of_tgt _ _

/-- The actual reindexing used for a coaugmented coresolution has zero negative
columns. The assembly theorem therefore needs no extra vanishing assumption
when applied to that reindexing. -/
theorem isZero_extendUpNat_negative [HasZeroObject C]
    (A : CochainComplex (CochainComplex C ℤ) ℕ) (p q : ℤ) (hp : p < 0) :
    IsZero (((A.extend embeddingUpNat).X p).X q) := by
  apply (eval C (up ℤ) q).map_isZero
  apply HomologicalComplex.isZero_extend_X A embeddingUpNat p
  intro i hi
  have hi' : (i : ℤ) = p := by simpa [embeddingUpNat] using hi
  omega

/-- Projection to the zeroth column detects injectivity on homology. The
monomorphism hypothesis on column homology is one of the consequences of the
exact augmented homology rows, and no infinite-product exactness is needed here. -/
theorem mono_homologyMap_toTotal [CategoryWithHomology C]
    {M : CochainComplex C ℤ} (f : M ⟶ K.zeroColumn) (hf : f ≫ K.d 0 1 = 0)
    (hin : K.d (-1) 0 = 0) (q : ℤ) [hmono : Mono (homologyMap f q)] :
    Mono (homologyMap (ZeroColumn.ToTotal.map f hf) q) := by
  let ρ := ZeroColumn.FromTotal.map (𝟙 K.zeroColumn) (by simp [hin])
  have hcomp : ZeroColumn.ToTotal.map f hf ≫ ρ = f := by
    simpa [ρ] using ZeroColumn.toTotal_comp_fromTotal f hf (𝟙 K.zeroColumn) (by simp [hin])
  haveI : Mono (homologyMap (ZeroColumn.ToTotal.map f hf) q ≫ homologyMap ρ q) := by
    rw [← homologyMap_comp, hcomp]
    infer_instance
  exact mono_of_mono (homologyMap (ZeroColumn.ToTotal.map f hf) q) (homologyMap ρ q)

/-- The preceding injectivity criterion applies to the actual reindexed
coresolution, since its incoming differential at the zeroth column is zero. -/
theorem mono_homologyMap_toTotal_extendUpNat [HasZeroObject C]
    [HasCountableProducts C] [CategoryWithHomology C]
    (A : CochainComplex (CochainComplex C ℤ) ℕ)
    {M : CochainComplex C ℤ} (f : M ⟶ (A.extend embeddingUpNat).X 0)
    (hf : f ≫ (A.extend embeddingUpNat).d 0 1 = 0)
    (q : ℤ) [hmono : Mono (homologyMap f q)] :
    Mono (homologyMap (ZeroColumn.ToTotal.map (A := A.extend embeddingUpNat) f hf) q) := by
  have hin : (A.extend embeddingUpNat).d (-1) 0 = 0 := by
    ext r
    exact (isZero_extendUpNat_negative A (-1) r (by omega)).eq_of_src _ _
  exact mono_homologyMap_toTotal (A.extend embeddingUpNat) f hf hin q (hmono := hmono)

/-- The original coaugmentation relation, transported along the canonical
identification of the extended zeroth column. -/
theorem extendUpNat_coaugmentation_comp_d [HasZeroObject C]
    (A : CochainComplex (CochainComplex C ℤ) ℕ)
    {M : CochainComplex C ℤ} (ι : M ⟶ A.X 0) (hι : ι ≫ A.d 0 1 = 0) :
    (ι ≫ (A.extendXIso embeddingUpNat (rfl : (0 : ℤ) = 0)).inv) ≫
      (A.extend embeddingUpNat).d 0 1 = 0 := by
  rw [HomologicalComplex.extend_d_eq (K := A) (e := embeddingUpNat)
    (i := 0) (j := 1) (by simp) (by simp)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hι, zero_comp]

/-- Injectivity on homology for the actual coaugmentation-to-product-total map.
Only injectivity on the homology of the original coaugmentation is assumed;
the identification of its target with the extended zeroth column is canonical. -/
theorem mono_homologyMap_coaugmentation [HasZeroObject C]
    [HasCountableProducts C] [CategoryWithHomology C]
    (A : CochainComplex (CochainComplex C ℤ) ℕ)
    {M : CochainComplex C ℤ} (ι : M ⟶ A.X 0) (hι : ι ≫ A.d 0 1 = 0)
    (q : ℤ) [Mono (homologyMap ι q)] :
    Mono (homologyMap (ZeroColumn.ToTotal.map (A := A.extend embeddingUpNat)
      (ι ≫ (A.extendXIso embeddingUpNat (rfl : (0 : ℤ) = 0)).inv)
      (extendUpNat_coaugmentation_comp_d A ι hι)) q) := by
  haveI : Mono (homologyMap
      (ι ≫ (A.extendXIso embeddingUpNat (rfl : (0 : ℤ) = 0)).inv) q) := by
    rw [homologyMap_comp]
    infer_instance
  exact mono_homologyMap_toTotal_extendUpNat A
    (ι ≫ (A.extendXIso embeddingUpNat (rfl : (0 : ℤ) = 0)).inv)
    (extendUpNat_coaugmentation_comp_d A ι hι) q

/-- Assembly for the actual nonnegative-column reindexing used in Stacks 09J0.
Exactness of countable products is needed for the separate lifting problem, not
for this assembly of an already specified family of morphisms. -/
theorem stabilized_d_extendUpNat [HasZeroObject C] [HasCountableProducts C]
    (A : CochainComplex (CochainComplex C ℤ) ℕ)
    {X : C} {n : ℤ}
    (x : X ⟶ (complex (A.extend embeddingUpNat)).X (n + 1))
    (y : ℕ → (X ⟶ (complex (A.extend embeddingUpNat)).X n))
    (hstep : ∀ m : ℕ,
      AgreesBelow (A.extend embeddingUpNat) (y (m + 1)) (y m) m)
    (hcorrect : ∀ m : ℕ, CorrectThrough (A.extend embeddingUpNat) x (y m) m) :
    stabilized (A.extend embeddingUpNat) y ≫
      (complex (A.extend embeddingUpNat)).d n (n + 1) = x :=
  stabilized_d (A.extend embeddingUpNat) (isZero_extendUpNat_negative A) x y hstep hcorrect

end HomologicalComplex₂.ProductTotal.Convergence

namespace HomologicalComplex₂.ProductTotal.Convergence
variable {C : Type u} [Category.{v} C] [Abelian C]
    (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [HasTotal K]

/-- The actual total - complex residual of a partial primitive. -/
def residual {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n) : X ⟶ (complex K).X (n + 1) :=
  x - y ≫ (complex K).d n (n + 1)

set_option backward.isDefEq.respectTransparency false in
/-- Subtracting a total boundary preserves the total - cycle condition. -/
theorem residual_isCycle {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0) :
    residual K x y ≫ (complex K).d (n + 1) (n + 1 + 1) = 0 := by
  simp only [residual, Preadditive.sub_comp, Category.assoc,
    HomologicalComplex.d_comp_d, comp_zero, hx, sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- Stage correctness makes every already corrected residual component vanish. -/
theorem residual_πOfEq_zero {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) {r : ℤ}
    (hy : CorrectThrough K x y r) (p q : ℤ) (hpq : p + q = n + 1) (hp : p ≤ r) :
    residual K x y ≫ πOfEq K p q hpq = 0 := by
  simp only [residual, Preadditive.sub_comp, Category.assoc, hy.πOfEq K p q hpq hp,
    sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- The next residual component is a vertical cycle, derived from the actual
total - cycle equation and the preceding stage equations. -/
theorem successor_residual_cycle {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (r q : ℤ) (hrq : r + q = n) (hy : CorrectThrough K x y r) :
    (residual K x y ≫ πOfEq K (r + 1) q (by omega)) ≫
      (K.X (r + 1)).d q (q + 1) = 0 := by
  have H := comp_d_πOfEq K (residual K x y) r (r + 1) q (q + 1) rfl rfl (by omega) rfl
  rw [← Category.assoc, residual_isCycle K x y hx, zero_comp] at H
  rw [← Category.assoc, residual_πOfEq_zero K x y hy r (q + 1) (by omega) le_rfl,
    zero_comp, zero_add] at H
  have H' := congrArg (fun t => (r + 1).negOnePow • t) H
  simpa only [Category.assoc, Linear.units_smul_comp, smul_zero, smul_smul, Int.units_mul_self, one_smul] using H'.symm

set_option backward.isDefEq.respectTransparency false in
/-- The image of the next residual component is a vertical boundary in the
following column, hence its homology class vanishes. -/
theorem successor_residual_class_zero {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (r q : ℤ) (hrq : r + q = n) (hy : CorrectThrough K x y r) :
    ((K.X (r + 1)).liftCycles
      (residual K x y ≫ πOfEq K (r + 1) q (by omega)) (q + 1) (by simp)
      (successor_residual_cycle K x y hx r q hrq hy) ≫ (K.X (r + 1)).homologyπ q) ≫
        homologyMap (K.d (r + 1) (r + 1 + 1)) q = 0 := by
  have H := comp_d_πOfEq K (residual K x y) (r + 1) (r + 1 + 1) (q - 1) q rfl (by omega) (by omega) rfl
  rw [← Category.assoc, residual_isCycle K x y hx, zero_comp] at H
  have hb : (residual K x y ≫ πOfEq K (r + 1) q (by omega)) ≫
      (K.d (r + 1) (r + 1 + 1)).f q =
      (-((r + 1 + 1).negOnePow •
        (residual K x y ≫ πOfEq K (r + 1 + 1) (q - 1) (by omega)))) ≫
          (K.X (r + 1 + 1)).d (q - 1) q := by
    rw [Preadditive.neg_comp, Linear.units_smul_comp, Category.assoc]
    apply eq_neg_iff_add_eq_zero.mpr
    simpa only [Linear.units_smul_comp, Category.assoc] using H.symm
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality, ← Category.assoc,
    HomologicalComplex.liftCycles_comp_cyclesMap]
  exact (K.X (r + 1 + 1)).liftCycles_homologyπ_eq_zero_of_boundary _ (q + 1) (by simp) _ hb


set_option backward.isDefEq.respectTransparency false in
/-- A single - column map is a total cycle when both outgoing components vanish. -/
theorem columnCorrectionOfEq_isCycle {X : C} {n : ℤ}
    (r s : ℤ) (h : r + s = n) (z : X ⟶ (K.X r).X s)
    (hzv : z ≫ (K.X r).d s (s + 1) = 0)
    (hzh : z ≫ (K.d r (r + 1)).f s = 0) :
    columnCorrectionOfEq K r s h z ≫ (complex K).d n (n + 1) = 0 := by
  apply π_hom_ext
  intro p q hpq
  rw [zero_comp, Category.assoc]
  by_cases hp : p = r
  · subst p
    obtain rfl : q = s + 1 := by omega
    rw [comp_d_πOfEq K _ (r - 1) r s (s + 1) (by omega) rfl hpq rfl]
    simp only [← Category.assoc, columnCorrectionOfEq_π_self,
      columnCorrectionOfEq_π_ne K r s h z (r - 1) (s + 1) (by omega) (by omega),
      zero_comp, zero_add, Linear.units_smul_comp, hzv, smul_zero]
  · by_cases hp' : p = r + 1
    · subst p
      have hqs : q = s := by omega
      subst q
      rw [comp_d_πOfEq K _ r (r + 1) (s - 1) s rfl (by omega) hpq rfl]
      simp only [← Category.assoc, columnCorrectionOfEq_π_self,
        columnCorrectionOfEq_π_ne K r s h z (r + 1) (s - 1) (by omega) (by omega),
        zero_comp, Linear.units_smul_comp, smul_zero, add_zero, hzh]
    · rw [comp_d_πOfEq K _ (p - 1) p (q - 1) q (by omega) (by omega) hpq rfl]
      simp only [← Category.assoc,
        columnCorrectionOfEq_π_ne K r s h z (p - 1) q (by omega) (by omega),
        columnCorrectionOfEq_π_ne K r s h z p (q - 1) (by omega) hp,
        zero_comp, Linear.units_smul_comp, smul_zero, zero_add]

set_option backward.isDefEq.respectTransparency false in
/-- Check stage correctness at arbitrary presentations of antidiagonal degrees. -/
theorem correctThrough_of_πOfEq {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℤ)
    (h : ∀ p q : ℤ, ∀ hpq : p + q = n + 1, p ≤ r →
      y ≫ (complex K).d n (n + 1) ≫ πOfEq K p q hpq = x ≫ πOfEq K p q hpq) :
    CorrectThrough K x y r := by
  intro p hp
  exact h p (n + 1 - p) (by omega) hp

set_option backward.isDefEq.respectTransparency false in
/-- The initial correction for an actual total cycle. Exactness of the augmented
homology row produces a source cycle and a boundary primitive after refinement.
The remaining total cycle is correct through column zero. -/
@[stacks 09J0 "initial finite correction in the product total"]
theorem initial_correction_up_to_refinement
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {M : CochainComplex C ℤ} (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hex : (ShortComplex.mk (homologyMap f (n + 1)) (homologyMap (K.d 0 1) (n + 1))
      (by rw [← homologyMap_comp, hf, homologyMap_zero])).Exact) :
    ∃ (X' : C) (π : X' ⟶ X) (_ : Epi π)
      (m : X' ⟶ M.X (n + 1)) (_ : m ≫ M.d (n + 1) (n + 1 + 1) = 0)
      (y : X' ⟶ (complex K).X n),
      let c := columnCorrectionOfEq K (n := n + 1) 0 (n + 1) (by omega) (m ≫ f.f (n + 1))
      CorrectThrough K (π ≫ x - c) y 0 ∧
      (π ≫ x - c) ≫ (complex K).d (n + 1) (n + 1 + 1) = 0 := by
  have hyneg : CorrectThrough K x (0 : X ⟶ (complex K).X n) (-1) := by
    intro p hp
    exact (hK p (n + 1 - p) (by omega)).eq_of_tgt _ _
  have hz : (x ≫ πOfEq K 0 (n + 1) (by omega)) ≫ (K.X 0).d (n + 1) (n + 1 + 1) = 0 := by
    simpa [residual] using successor_residual_cycle K x 0 hx (-1) (n + 1) (by omega) hyneg
  have hclass : ((K.X 0).liftCycles (x ≫ πOfEq K 0 (n + 1) (by omega))
      (n + 1 + 1) (by simp) hz ≫ (K.X 0).homologyπ (n + 1)) ≫
      homologyMap (K.d 0 1) (n + 1) = 0 := by
    simpa [residual] using successor_residual_class_zero K x 0 hx (-1) (n + 1) (by omega) hyneg
  obtain ⟨X', π, hπ, m, hm, b, hb⟩ :=
    complex_cycle_correction_up_to_refinement f (K.d 0 1) hf n (n + 1) rfl hex
      (x ≫ πOfEq K 0 (n + 1) (by omega))
      hz
      hclass
  let y := columnCorrectionOfEq K (n := n) 0 n (by omega) b
  let c := columnCorrectionOfEq K (n := n + 1) 0 (n + 1) (by omega) (m ≫ f.f (n + 1))
  refine ⟨X', π, hπ, m, hm, y, ?_, ?_⟩
  · apply correctThrough_of_πOfEq K
    intro p q hpq hp
    by_cases hp0 : p = 0
    · subst p
      obtain rfl : q = n + 1 := by omega
      rw [comp_d_πOfEq K _ (-1) 0 n (n + 1) (by decide) rfl (by omega) rfl]
      simp only [y, c, Preadditive.sub_comp, Category.assoc,
        columnCorrectionOfEq_π_self,
        columnCorrectionOfEq_π_self_assoc,
        columnCorrectionOfEq_π_ne_assoc K (n := n) 0 n (by omega) b (-1) (n + 1) (by omega) (by omega),
        zero_comp, zero_add, Int.negOnePow_zero, one_smul, add_sub_cancel_right]
      rw [hb]
      simp only [add_sub_cancel_left]
    · exact (hK p q (by omega)).eq_of_tgt _ _
  · have hcv : (m ≫ f.f (n + 1)) ≫ (K.X 0).d (n + 1) (n + 1 + 1) = 0 := by
      rw [Category.assoc, f.comm, ← Category.assoc, hm, zero_comp]
    have hch : (m ≫ f.f (n + 1)) ≫ (K.d 0 (0 + 1)).f (n + 1) = 0 := by
      have H := congrArg (fun φ => φ.f (n + 1)) hf
      change f.f (n + 1) ≫ (K.d 0 1).f (n + 1) = 0 at H
      change (m ≫ f.f (n + 1)) ≫ (K.d 0 1).f (n + 1) = 0
      rw [Category.assoc, H, comp_zero]
    have hc := columnCorrectionOfEq_isCycle K (n := n + 1) 0 (n + 1) (by omega) (m ≫ f.f (n + 1)) hcv hch
    simp only [Preadditive.sub_comp, Category.assoc, hx, comp_zero, hc, sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- Extend a partial primitive by one column after epimorphic refinement.
Both residual conditions are derived internally. The preceding component is
changed by a vertical cycle, and the new boundary primitive is multiplied by
`(r + 1).negOnePow`. All components strictly below `r` are preserved. -/
@[stacks 09J0 "successor finite correction in the product total"]
theorem successor_correction_up_to_refinement {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (r q : ℤ) (hrq : r + q = n) (hy : CorrectThrough K x y r)
    (hex : (((homologyFunctor C (up ℤ) q).mapHomologicalComplex (up ℤ)).obj K).ExactAt (r + 1)) :
    ∃ (X' : C) (π : X' ⟶ X) (_ : Epi π) (y' : X' ⟶ (complex K).X n),
      AgreesBelow K y' (π ≫ y) r ∧ CorrectThrough K (π ≫ x) y' (r + 1) := by
  have hdd : K.d r (r + 1) ≫ K.d (r + 1) (r + 1 + 1) = 0 := K.d_comp_d _ _ _
  have hex' : (ShortComplex.mk (homologyMap (K.d r (r + 1)) q)
      (homologyMap (K.d (r + 1) (r + 1 + 1)) q)
      (by rw [← homologyMap_comp, hdd, homologyMap_zero])).Exact :=
    (exactAt_iff' _ r (r + 1) (r + 1 + 1) (by simp) (by simp)).mp hex
  obtain ⟨X', π, hπ, a, ha, b, hb⟩ :=
    complex_cycle_correction_up_to_refinement (K.d r (r + 1))
      (K.d (r + 1) (r + 1 + 1)) hdd (q - 1) q (by omega) hex'
      (residual K x y ≫ πOfEq K (r + 1) q (by omega))
      (successor_residual_cycle K x y hx r q hrq hy)
      (successor_residual_class_zero K x y hx r q hrq hy)
  let t := columnCorrectionOfEq K r q hrq a +
    columnCorrectionOfEq K (r + 1) (q - 1) (by omega) ((r + 1).negOnePow • b)
  have hagree : AgreesBelow K (π ≫ y + t) (π ≫ y) r := by
    intro p hp
    simp only [t, Preadditive.add_comp, component,
      columnCorrectionOfEq_π_ne K r q hrq a p (n - p) (by omega) (by omega),
      columnCorrectionOfEq_π_ne K (n := n) (r + 1) (q - 1) (by omega)
        ((r + 1).negOnePow • b) p (n - p) (by omega) (by omega), add_zero]
  have hπy : CorrectThrough K (π ≫ x) (π ≫ y) r := by
    intro p hp
    simpa only [Category.assoc] using congrArg (fun v => π ≫ v) (hy p hp)
  have htr : t ≫ (complex K).d n (n + 1) ≫ πOfEq K r (q + 1) (by omega) = 0 := by
    rw [comp_d_πOfEq K _ (r - 1) r q (q + 1) (by omega) rfl (by omega) rfl]
    simp only [t, Preadditive.add_comp, ← Category.assoc, add_sub_cancel_right,
      columnCorrectionOfEq_π_self,
      columnCorrectionOfEq_π_ne K r q hrq a (r - 1) (q + 1) (by omega) (by omega),
      columnCorrectionOfEq_π_ne K (n := n) (r + 1) (q - 1) (by omega)
        ((r + 1).negOnePow • b) (r - 1) (q + 1) (by omega) (by omega),
      columnCorrectionOfEq_π_ne K (n := n) (r + 1) (q - 1) (by omega)
        ((r + 1).negOnePow • b) r q (by omega) (by omega),
      zero_comp, zero_add, add_zero, Linear.units_smul_comp, ha, smul_zero]
  have htr' : t ≫ (complex K).d n (n + 1) ≫ πOfEq K (r + 1) q (by omega) =
      π ≫ residual K x y ≫ πOfEq K (r + 1) q (by omega) := by
    rw [comp_d_πOfEq K _ r (r + 1) (q - 1) q rfl (by omega) (by omega) rfl]
    simp only [t, Preadditive.add_comp, ← Category.assoc, add_sub_cancel_right,
      columnCorrectionOfEq_π_self,
      columnCorrectionOfEq_π_ne K (n := n) (r + 1) (q - 1) (by omega)
        ((r + 1).negOnePow • b) r q (by omega) (by omega),
      columnCorrectionOfEq_π_ne K r q hrq a (r + 1) (q - 1) (by omega) (by omega),
      zero_comp, zero_add, add_zero, Linear.units_smul_comp, smul_smul,
      Int.units_mul_self, one_smul]
    simpa only [Category.assoc] using hb.symm
  have hr : (π ≫ y + t) ≫ (complex K).d n (n + 1) ≫ πOfEq K r (q + 1) (by omega) =
      (π ≫ x) ≫ πOfEq K r (q + 1) (by omega) := by
    rw [Preadditive.add_comp, htr, add_zero]
    exact hπy.πOfEq K r (q + 1) (by omega) le_rfl
  have hr' : (π ≫ y + t) ≫ (complex K).d n (n + 1) ≫ πOfEq K (r + 1) q (by omega) =
      (π ≫ x) ≫ πOfEq K (r + 1) q (by omega) := by
    rw [Preadditive.add_comp, htr']
    simp only [residual, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
    abel
  refine ⟨X', π, hπ, π ≫ y + t, hagree, ?_⟩
  apply correctThrough_of_πOfEq K
  intro p s hps hp
  by_cases hpr : p < r
  · obtain rfl : s = n + 1 - p := by omega
    exact (comp_d_component_eq_of_agreesBelow K _ _ hagree hpr).trans (hπy p (by omega))
  · rcases (show p = r ∨ p = r + 1 by omega) with rfl | rfl
    · obtain rfl : s = q + 1 := by omega
      exact hr
    · obtain rfl : s = q := by omega
      exact hr'

/-- Pulling finite primitives to the kernel of the tower defect preserves the
actual delayed agreement equation, using transition compatibility rather than
just equality of the maps to the test object. -/
theorem infiniteRefinement_agreesBelow [HasCountableProducts C]
    {X : C} {Y : ℕ → C} {π : ∀ m, Y m ⟶ X}
    (R : RefinementTower X Y π) {n : ℤ}
    (y : ∀ m, Y m ⟶ (complex K).X n)
    (hstep : ∀ m, AgreesBelow K (y (m + 1)) (R.transition m ≫ y m) m)
    (m : ℕ) :
    AgreesBelow K
      (infiniteRefinementToStage R (m + 1) ≫ y (m + 1))
      (infiniteRefinementToStage R m ≫ y m) m := by
  intro p hp
  calc
    _ = infiniteRefinementToStage R (m + 1) ≫
        ((R.transition m ≫ y m) ≫ component K n p) := by
      simpa only [Category.assoc] using
        congrArg (fun t => infiniteRefinementToStage R (m + 1) ≫ t) (hstep m p hp)
    _ = _ := by rw [← Category.assoc, ← Category.assoc,
      infiniteRefinementToStage_transition R m]

/-- Once a finite correction tower has been supplied, its compatible kernel
supports the old delayed stabilization construction. This statement does not
assert that the projection to the test object is epi. -/
theorem infiniteRefinement_stabilized_d [HasCountableProducts C]
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {Y : ℕ → C} {π : ∀ m, Y m ⟶ X}
    (R : RefinementTower X Y π) {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1))
    (y : ∀ m, Y m ⟶ (complex K).X n)
    (hstep : ∀ m, AgreesBelow K (y (m + 1)) (R.transition m ≫ y m) m)
    (hcorrect : ∀ m, CorrectThrough K (π m ≫ x) (y m) m) :
    stabilized K (fun m => infiniteRefinementToStage R m ≫ y m) ≫
      (complex K).d n (n + 1) = infiniteRefinementToTest R ≫ x := by
  apply stabilized_d K hK
  · exact infiniteRefinement_agreesBelow K R y hstep
  · intro m p hp
    calc
      _ = infiniteRefinementToStage R m ≫
          ((π m ≫ x) ≫ component K (n + 1) p) := by
        simpa only [Category.assoc] using
          congrArg (fun t => infiniteRefinementToStage R m ≫ t) (hcorrect m p hp)
      _ = _ := by
        simp only [← Category.assoc, infiniteRefinementToTest_stage R m]


section FiniteCorrectionSolutions

/-- The equations for one successor, with the old stage retained as a coordinate.
The finite product records agreement strictly below `r`; the other two factors
record the two boundary equations which may change at this step. -/
def successorSolutionDefect {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ) :
    X ⊞ (complex K).X n ⟶
      (∏ᶜ fun i : Fin r => (K.X (i : ℤ)).X (n - i)) ⊞
        ((K.X (r : ℤ)).X (n + 1 - r) ⊞
          (K.X ((r : ℤ) + 1)).X (n + 1 - ((r : ℤ) + 1))) :=
  biprod.lift
    (Pi.lift fun i =>
      (biprod.snd - biprod.fst ≫ y) ≫ component K n (i : ℤ))
    (biprod.lift
      ((biprod.snd ≫ (complex K).d n (n + 1) - biprod.fst ≫ x) ≫
        component K (n + 1) r)
      ((biprod.snd ≫ (complex K).d n (n + 1) - biprod.fst ≫ x) ≫
        component K (n + 1) ((r : ℤ) + 1)))

/-- The finite successor solution object is a kernel, rather than a chosen
witness of the existence of a correction. Its first coordinate retains the
entire preceding history. -/
def successorSolution {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ) : C :=
  kernel (successorSolutionDefect K x y r)

/-- Forget the last correction, retaining the old history. -/
def successorSolutionToPrevious {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ) :
    successorSolution K x y r ⟶ X :=
  kernel.ι (successorSolutionDefect K x y r) ≫ biprod.fst

/-- The corrected primitive is the second coordinate of the kernel. -/
def successorSolutionPrimitive {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ) :
    successorSolution K x y r ⟶ (complex K).X n :=
  kernel.ι (successorSolutionDefect K x y r) ≫ biprod.snd

set_option backward.isDefEq.respectTransparency false in
/-- The agreement equations imposed by the kernel, including the zero negative columns. -/
theorem successorSolution_agreesBelow
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n) (r : ℕ) :
    AgreesBelow K (successorSolutionPrimitive K x y r)
      (successorSolutionToPrevious K x y r ≫ y) r := by
  intro p hp
  by_cases hp0 : p < 0
  · exact (hK p (n - p) hp0).eq_of_tgt _ _
  · let i : Fin r := ⟨p.toNat, by omega⟩
    have hi : (i : ℤ) = p := by dsimp [i]; omega
    have h := congrArg (fun t => t ≫ biprod.fst ≫
      Pi.π (fun j : Fin r => (K.X (j : ℤ)).X (n - j)) i)
      (kernel.condition (successorSolutionDefect K x y r))
    rw [← hi]
    apply sub_eq_zero.mp
    simpa only [successorSolutionDefect, Category.assoc, biprod.lift_fst_assoc,
      Pi.lift_π, Preadditive.comp_sub, Preadditive.sub_comp, zero_comp, hi,
      successorSolutionPrimitive, successorSolutionToPrevious] using h

set_option backward.isDefEq.respectTransparency false in
/-- The kernel imposes both boundary equations at the moving end of a history. -/
theorem successorSolution_lastEquations {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ) :
    (successorSolutionPrimitive K x y r ≫ (complex K).d n (n + 1) ≫
      component K (n + 1) r =
      (successorSolutionToPrevious K x y r ≫ x) ≫ component K (n + 1) r) ∧
    (successorSolutionPrimitive K x y r ≫ (complex K).d n (n + 1) ≫
      component K (n + 1) ((r : ℤ) + 1) =
      (successorSolutionToPrevious K x y r ≫ x) ≫
        component K (n + 1) ((r : ℤ) + 1)) := by
  constructor
  · have h := congrArg (fun t => t ≫ biprod.snd ≫ biprod.fst)
      (kernel.condition (successorSolutionDefect K x y r))
    apply sub_eq_zero.mp
    simpa only [successorSolutionDefect, Category.assoc, biprod.lift_snd_assoc,
      biprod.lift_fst, Preadditive.comp_sub, Preadditive.sub_comp, zero_comp,
      successorSolutionPrimitive, successorSolutionToPrevious] using h
  · have h := congrArg (fun t => t ≫ biprod.snd ≫ biprod.snd)
      (kernel.condition (successorSolutionDefect K x y r))
    apply sub_eq_zero.mp
    simpa only [successorSolutionDefect, Category.assoc, biprod.lift_snd_assoc,
      biprod.lift_snd, Preadditive.comp_sub, Preadditive.sub_comp, zero_comp,
      successorSolutionPrimitive, successorSolutionToPrevious] using h

/-- The old equations and the explicit kernel equations give the new finite solution. -/
theorem successorSolution_correctThrough
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n) (r : ℕ) (hy : CorrectThrough K x y r) :
    CorrectThrough K (successorSolutionToPrevious K x y r ≫ x)
      (successorSolutionPrimitive K x y r) ((r : ℤ) + 1) := by
  have hy' : CorrectThrough K (successorSolutionToPrevious K x y r ≫ x)
      (successorSolutionToPrevious K x y r ≫ y) r := by
    intro p hp
    simpa only [Category.assoc] using
      congrArg (fun t => successorSolutionToPrevious K x y r ≫ t) (hy p hp)
  exact correctThrough_succ K _ _ _ r hy'
    (successorSolution_agreesBelow K hK x y r)
    (successorSolution_lastEquations K x y r).1
    (successorSolution_lastEquations K x y r).2

set_option backward.isDefEq.respectTransparency false in
/-- The universal property of the finite successor kernel. -/
def successorSolutionLift {X Z : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ)
    (a : Z ⟶ X) (b : Z ⟶ (complex K).X n)
    (ha : AgreesBelow K b (a ≫ y) r)
    (hb : CorrectThrough K (a ≫ x) b ((r : ℤ) + 1)) :
    Z ⟶ successorSolution K x y r :=
  kernel.lift _ (biprod.lift a b) (by
    apply biprod.hom_ext
    · apply Pi.hom_ext
      intro i
      simpa only [successorSolutionDefect, Category.assoc, biprod.lift_fst_assoc,
        Pi.lift_π, Preadditive.comp_sub, Preadditive.sub_comp, biprod.lift_snd,
        biprod.lift_fst, biprod.lift_snd_assoc, zero_comp, sub_eq_zero] using ha (i : ℤ) (by exact_mod_cast i.isLt)
    · apply biprod.hom_ext
      · simpa only [successorSolutionDefect, Category.assoc, biprod.lift_snd_assoc,
          biprod.lift_fst, Preadditive.comp_sub, Preadditive.sub_comp,
          biprod.lift_snd, biprod.lift_fst_assoc, zero_comp, sub_eq_zero] using
          hb (r : ℤ) (by omega)
      · simpa only [successorSolutionDefect, Category.assoc, biprod.lift_snd_assoc,
          biprod.lift_snd, Preadditive.comp_sub, Preadditive.sub_comp,
          biprod.lift_fst, biprod.lift_fst_assoc, zero_comp, sub_eq_zero] using
          hb ((r : ℤ) + 1) le_rfl)

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem successorSolutionLift_toPrevious {X Z : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ)
    (a : Z ⟶ X) (b : Z ⟶ (complex K).X n)
    (ha : AgreesBelow K b (a ≫ y) r)
    (hb : CorrectThrough K (a ≫ x) b ((r : ℤ) + 1)) :
    successorSolutionLift K x y r a b ha hb ≫ successorSolutionToPrevious K x y r = a := by
  simp only [successorSolutionLift, successorSolutionToPrevious, ← Category.assoc,
    kernel.lift_ι, biprod.lift_fst]

/-- Epimorphy follows from the finite correction theorem and the kernel's universal
property. In particular it is not a claim that truncating primitives is epi. -/
theorem epi_successorSolutionToPrevious {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hy : CorrectThrough K x y r)
    (hex : (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
      ((r : ℤ) + 1)) :
    Epi (successorSolutionToPrevious K x y r) := by
  obtain ⟨Z, a, ha, b, hab, hb⟩ :=
    successor_correction_up_to_refinement K x y hx r (n - r) (by omega) hy hex
  let l := successorSolutionLift K x y r a b hab hb
  have hl : l ≫ successorSolutionToPrevious K x y r = a :=
    successorSolutionLift_toPrevious K x y r a b hab hb
  exact epi_of_epi_fac hl

/-- Only the three pieces of finite-stage data are bundled. No correctness or
epimorphy assumption is hidden in this record. -/
structure CorrectionHistoryData (X : C) (n : ℤ) where
  obj : C
  toTest : obj ⟶ X
  primitive : obj ⟶ (complex K).X n

/-- Append one explicit kernel solution to a finite correction history. -/
def CorrectionHistoryData.next {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (S : CorrectionHistoryData K X n) (r : ℕ) :
    CorrectionHistoryData K X n where
  obj := successorSolution K (S.toTest ≫ x) S.primitive r
  toTest := successorSolutionToPrevious K (S.toTest ≫ x) S.primitive r ≫ S.toTest
  primitive := successorSolutionPrimitive K (S.toTest ≫ x) S.primitive r

/-- Finite histories obtained by recursion from a specified zeroth primitive.
All later objects and arrows are determined by kernel formulas. -/
def correctionHistory {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) :
    ℕ → CorrectionHistoryData K X n
  | 0 => ⟨X, 𝟙 X, y⟩
  | r + 1 => (correctionHistory x y r).next K x r

/-- The transition forgets precisely the last kernel coordinate. -/
def correctionHistoryTransition {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ) :
    (correctionHistory K x y (r + 1)).obj ⟶ (correctionHistory K x y r).obj :=
  successorSolutionToPrevious K
    ((correctionHistory K x y r).toTest ≫ x) (correctionHistory K x y r).primitive r

/-- Histories lie over the test object by construction. -/
theorem correctionHistoryTransition_fac {X : C} {n : ℤ}
    (x : X ⟶ (complex K).X (n + 1)) (y : X ⟶ (complex K).X n) (r : ℕ) :
    correctionHistoryTransition K x y r ≫ (correctionHistory K x y r).toTest =
      (correctionHistory K x y (r + 1)).toTest := rfl

/-- The explicit recursive histories have the delayed transition equation. -/
theorem correctionHistory_agreesBelow
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n) (r : ℕ) :
    AgreesBelow K (correctionHistory K x y (r + 1)).primitive
      (correctionHistoryTransition K x y r ≫ (correctionHistory K x y r).primitive) r :=
  successorSolution_agreesBelow K hK _ _ r

/-- Every recursively constructed stage solves the appropriate finite equations. -/
theorem correctionHistory_correctThrough
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n) (hy : CorrectThrough K x y 0) (r : ℕ) :
    CorrectThrough K ((correctionHistory K x y r).toTest ≫ x)
      (correctionHistory K x y r).primitive r := by
  induction r with
  | zero => simpa only [correctionHistory, Category.id_comp, Nat.cast_zero] using hy
  | succ r ih =>
    simpa only [correctionHistory, CorrectionHistoryData.next, Category.assoc,
      Nat.cast_add, Nat.cast_one] using successorSolution_correctThrough K hK _ _ r ih

/-- The finite histories have epi transitions under the actual row exactness
hypotheses. These conditions are used only for the proof, not to choose data. -/
theorem epi_correctionHistoryTransition
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hy : CorrectThrough K x y 0)
    (hex : ∀ r : ℕ,
      (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
        ((r : ℤ) + 1)) (r : ℕ) :
    Epi (correctionHistoryTransition K x y r) := by
  apply epi_successorSolutionToPrevious K
  · simp only [Category.assoc, hx, comp_zero]
  · exact correctionHistory_correctThrough K hK x y hy r
  · exact hex r

/-- The projection of each finite history to the original test object is epi. -/
theorem epi_correctionHistoryToTest
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hy : CorrectThrough K x y 0)
    (hex : ∀ r : ℕ,
      (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
        ((r : ℤ) + 1)) (r : ℕ) :
    Epi (correctionHistory K x y r).toTest := by
  induction r with
  | zero => change Epi (𝟙 X); infer_instance
  | succ r ih =>
    letI := epi_correctionHistoryTransition K hK x y hx hy hex r
    change Epi (correctionHistoryTransition K x y r ≫ (correctionHistory K x y r).toTest)
    infer_instance

/-- The concrete compatible epi tower obtained from finite corrections. -/
def correctionHistoryTower
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hy : CorrectThrough K x y 0)
    (hex : ∀ r : ℕ,
      (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
        ((r : ℤ) + 1)) :
    RefinementTower X (fun r => (correctionHistory K x y r).obj)
      (fun r => (correctionHistory K x y r).toTest) where
  transition := correctionHistoryTransition K x y
  transition_fac := correctionHistoryTransition_fac K x y
  transition_epi := epi_correctionHistoryTransition K hK x y hx hy hex
  stage_epi := epi_correctionHistoryToTest K hK x y hx hy hex


/-- The initial solution is a pullback of the sum of a source cycle and a
column-zero boundary along the zeroth component of the given total cycle. -/
def initialSolution {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) : C :=
  pullback (x ≫ πOfEq K 0 (n + 1) (by omega))
    (biprod.desc (M.iCycles (n + 1) ≫ f.f (n + 1)) ((K.X 0).d n (n + 1)))

def initialSolutionToTest {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) :
    initialSolution K f x ⟶ X := pullback.fst _ _

/-- The actual source cycle, not an arbitrary representative of its class. -/
def initialSolutionSourceCycle {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) :
    initialSolution K f x ⟶ M.X (n + 1) :=
  pullback.snd _ _ ≫ biprod.fst ≫ M.iCycles (n + 1)

/-- The actual column-zero boundary coordinate of the initial pullback. -/
def initialSolutionBoundary {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) :
    initialSolution K f x ⟶ (K.X 0).X n := pullback.snd _ _ ≫ biprod.snd

def initialSolutionPrimitive {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) :
    initialSolution K f x ⟶ (complex K).X n :=
  columnCorrectionOfEq K 0 n (by omega) (initialSolutionBoundary K f x)

/-- Remove the canonically recorded source cycle from the refined total cycle. -/
def initialSolutionResidual {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) :
    initialSolution K f x ⟶ (complex K).X (n + 1) :=
  initialSolutionToTest K f x ≫ x -
    columnCorrectionOfEq K 0 (n + 1) (by omega)
      (initialSolutionSourceCycle K f x ≫ f.f (n + 1))

/-- The initial source coordinate is a cycle by construction. -/
theorem initialSolutionSourceCycle_isCycle {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) :
    initialSolutionSourceCycle K f x ≫ M.d (n + 1) (n + 1 + 1) = 0 := by
  simp [initialSolutionSourceCycle, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The pullback equation gives correctness through column zero. -/
theorem initialSolution_correctThrough
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) :
    CorrectThrough K (initialSolutionResidual K f x) (initialSolutionPrimitive K f x) 0 := by
  apply correctThrough_of_πOfEq K
  intro p q hpq hp
  by_cases hp0 : p = 0
  · subst p
    obtain rfl : q = n + 1 := by omega
    have h := pullback.condition (f := x ≫ πOfEq K 0 (n + 1) (by omega))
      (g := biprod.desc (M.iCycles (n + 1) ≫ f.f (n + 1)) ((K.X 0).d n (n + 1)))
    have hdesc (a : initialSolution K f x ⟶ M.cycles (n + 1) ⊞ (K.X 0).X n) :
        a ≫ biprod.desc (M.iCycles (n + 1) ≫ f.f (n + 1)) ((K.X 0).d n (n + 1)) =
          a ≫ biprod.fst ≫ M.iCycles (n + 1) ≫ f.f (n + 1) +
            a ≫ biprod.snd ≫ (K.X 0).d n (n + 1) := by
      rw [biprod.desc_eq, Preadditive.comp_add]
    rw [hdesc] at h
    rw [comp_d_πOfEq K _ (-1) 0 n (n + 1) (by omega) rfl (by omega) rfl]
    simp only [initialSolutionPrimitive, initialSolutionResidual, Preadditive.sub_comp,
      Category.assoc, columnCorrectionOfEq_π_self, columnCorrectionOfEq_π_self_assoc,
      columnCorrectionOfEq_π_ne_assoc K (n := n) 0 n (by omega)
        (initialSolutionBoundary K f x) (-1) (n + 1) (by omega) (by omega),
      zero_comp, zero_add, Int.negOnePow_zero, one_smul]
    have h' : (initialSolutionToTest K f x ≫ x) ≫ πOfEq K 0 (n + 1) (by omega) =
        initialSolutionSourceCycle K f x ≫ f.f (n + 1) +
          initialSolutionBoundary K f x ≫ (K.X 0).d n (n + 1) := by
      simpa only [initialSolutionToTest, initialSolutionSourceCycle, initialSolutionBoundary, component,
        Category.assoc, sub_zero] using h
    rw [Category.assoc] at h'
    rw [h', add_sub_cancel_left]
  · exact (hK p q (by omega)).eq_of_tgt _ _

set_option backward.isDefEq.respectTransparency false in
/-- Removing the recorded source cycle preserves the total-cycle equation. -/
theorem initialSolutionResidual_isCycle {M : CochainComplex C ℤ}
    (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0) :
    initialSolutionResidual K f x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0 := by
  have hv : (initialSolutionSourceCycle K f x ≫ f.f (n + 1)) ≫
      (K.X 0).d (n + 1) (n + 1 + 1) = 0 := by
    rw [Category.assoc, f.comm, ← Category.assoc,
      initialSolutionSourceCycle_isCycle K f x, zero_comp]
  have hh : (initialSolutionSourceCycle K f x ≫ f.f (n + 1)) ≫
      (K.d 0 (0 + 1)).f (n + 1) = 0 := by
    have H := congrArg (fun φ => φ.f (n + 1)) hf
    change f.f (n + 1) ≫ (K.d 0 1).f (n + 1) = 0 at H
    change (initialSolutionSourceCycle K f x ≫ f.f (n + 1)) ≫ (K.d 0 1).f (n + 1) = 0
    rw [Category.assoc, H, comp_zero]
  have hc := columnCorrectionOfEq_isCycle K (n := n + 1) 0 (n + 1) (by omega)
    (initialSolutionSourceCycle K f x ≫ f.f (n + 1)) hv hh
  simp only [initialSolutionResidual, Preadditive.sub_comp, Category.assoc, hx,
    comp_zero, hc, sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- The old initial correction theorem proves epimorphy of the explicit
pullback projection; it is used solely in a Prop proof. -/
theorem epi_initialSolutionToTest
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {M : CochainComplex C ℤ} (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hex : (ShortComplex.mk (homologyMap f (n + 1)) (homologyMap (K.d 0 1) (n + 1))
      (by rw [← homologyMap_comp, hf, homologyMap_zero])).Exact) :
    Epi (initialSolutionToTest K f x) := by
  obtain ⟨Z, a, ha, m, hm, y, hy, _⟩ :=
    initial_correction_up_to_refinement K hK f hf x hx hex
  let b : Z ⟶ M.cycles (n + 1) ⊞ (K.X 0).X n :=
    biprod.lift (M.liftCycles m (n + 1 + 1) (by simp) hm) (y ≫ πOfEq K 0 n (by omega))
  have hb : a ≫ (x ≫ πOfEq K 0 (n + 1) (by omega)) =
      b ≫ biprod.desc (M.iCycles (n + 1) ≫ f.f (n + 1)) ((K.X 0).d n (n + 1)) := by
    have H := hy.πOfEq K 0 (n + 1) (by omega) le_rfl
    rw [comp_d_πOfEq K y (-1) 0 n (n + 1) (by omega) rfl (by omega) rfl] at H
    have hn : y ≫ πOfEq K (-1) (n + 1) (by omega) = 0 :=
      (hK (-1) (n + 1) (by omega)).eq_of_tgt _ _
    rw [← Category.assoc, hn, zero_comp, zero_add, Int.negOnePow_zero, one_smul] at H
    simp only [Preadditive.sub_comp, Category.assoc, columnCorrectionOfEq_π_self] at H
    simp only [b, biprod.lift_desc, Category.assoc, HomologicalComplex.liftCycles_i_assoc,
      HomologicalComplex.liftCycles_i, component]
    change a ≫ x ≫ πOfEq K (n := n + 1) 0 (n + 1) (by omega) = _
    rw [eq_sub_iff_add_eq] at H
    rw [← H]
    abel
  let l : Z ⟶ initialSolution K f x := pullback.lift a b hb
  have hl : l ≫ initialSolutionToTest K f x = a := by simp [l, initialSolutionToTest]
  exact epi_of_epi_fac hl

/-- The compatible inverse-limit kernel now carries primitives constructed from
finite equations, with no externally supplied transition compatibility. -/
theorem correctionHistory_stabilized_d [HasCountableProducts C]
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (y : X ⟶ (complex K).X n)
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hy : CorrectThrough K x y 0)
    (hex : ∀ r : ℕ,
      (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
        ((r : ℤ) + 1)) :
    let R := correctionHistoryTower K hK x y hx hy hex
    stabilized K (fun r => infiniteRefinementToStage R r ≫
      (correctionHistory K x y r).primitive) ≫ (complex K).d n (n + 1) =
        infiniteRefinementToTest R ≫ x := by
  exact infiniteRefinement_stabilized_d K hK _ x _
    (correctionHistory_agreesBelow K hK x y)
    (correctionHistory_correctThrough K hK x y hy)


/-- The finite histories attached to the canonical initial pullback. No initial
representative or primitive is selected from an existential proposition. -/
def initialCorrectionHistory {M : CochainComplex C ℤ} (f : M ⟶ K.X 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1)) :
    ℕ → CorrectionHistoryData K (initialSolution K f x) n :=
  correctionHistory K (initialSolutionResidual K f x) (initialSolutionPrimitive K f x)

/-- The actual finite solution tower, including the initial correction. -/
def initialCorrectionTower
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {M : CochainComplex C ℤ} (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hex : ∀ r : ℕ,
      (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
        ((r : ℤ) + 1)) :
    RefinementTower (initialSolution K f x)
      (fun r => (initialCorrectionHistory K f x r).obj)
      (fun r => (initialCorrectionHistory K f x r).toTest) :=
  correctionHistoryTower K hK (initialSolutionResidual K f x)
    (initialSolutionPrimitive K f x) (initialSolutionResidual_isCycle K f hf x hx)
    (initialSolution_correctThrough K hK f x) hex

/-- Every finite solution projects epimorphically all the way to the original
test object, using the initial exactness only at this final composition. -/
theorem epi_initialCorrectionHistoryToTest
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {M : CochainComplex C ℤ} (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hex₀ : (ShortComplex.mk (homologyMap f (n + 1)) (homologyMap (K.d 0 1) (n + 1))
      (by rw [← homologyMap_comp, hf, homologyMap_zero])).Exact)
    (hex : ∀ r : ℕ,
      (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
        ((r : ℤ) + 1)) (r : ℕ) :
    Epi ((initialCorrectionHistory K f x r).toTest ≫ initialSolutionToTest K f x) := by
  letI := (initialCorrectionTower K hK f hf x hx hex).stage_epi r
  letI := epi_initialSolutionToTest K hK f hf x hx hex₀
  infer_instance

/-- The explicitly constructed finite histories give an actual primitive on
the compatible kernel. The assertion deliberately contains no claim that its
projection to the original test object is epi. -/
theorem initialCorrectionHistory_stabilized_d [HasCountableProducts C]
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {M : CochainComplex C ℤ} (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hex : ∀ r : ℕ,
      (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
        ((r : ℤ) + 1)) :
    let R := initialCorrectionTower K hK f hf x hx hex
    stabilized K (fun r => infiniteRefinementToStage R r ≫
      (initialCorrectionHistory K f x r).primitive) ≫ (complex K).d n (n + 1) =
        infiniteRefinementToTest R ≫ initialSolutionResidual K f x := by
  exact correctionHistory_stabilized_d K hK (initialSolutionResidual K f x)
    (initialSolutionPrimitive K f x) (initialSolutionResidual_isCycle K f hf x hx)
    (initialSolution_correctThrough K hK f x) hex


/-- The full initial/successor construction gives an infinite epimorphic
refinement when the test object has a projective cover. The finite solution
data are the same kernel/pullback data as above. -/
theorem epi_initialCorrectionInfiniteToTest_of_enoughProjectives [HasCountableProducts C] [EnoughProjectives C]
    (hK : ∀ p q : ℤ, p < 0 → IsZero ((K.X p).X q))
    {M : CochainComplex C ℤ} (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0)
    {X : C} {n : ℤ} (x : X ⟶ (complex K).X (n + 1))
    (hx : x ≫ (complex K).d (n + 1) (n + 1 + 1) = 0)
    (hex₀ : (ShortComplex.mk (homologyMap f (n + 1)) (homologyMap (K.d 0 1) (n + 1))
      (by rw [← homologyMap_comp, hf, homologyMap_zero])).Exact)
    (hex : ∀ r : ℕ,
      (((homologyFunctor C (up ℤ) (n - r)).mapHomologicalComplex (up ℤ)).obj K).ExactAt
        ((r : ℤ) + 1)) :
    Epi (infiniteRefinementToTest (initialCorrectionTower K hK f hf x hx hex) ≫
      initialSolutionToTest K f x) := by
  letI := epi_infiniteRefinementToTest_of_enoughProjectives
    (initialCorrectionTower K hK f hf x hx hex)
  letI := epi_initialSolutionToTest K hK f hf x hx hex₀
  infer_instance

end FiniteCorrectionSolutions

end HomologicalComplex₂.ProductTotal.Convergence
