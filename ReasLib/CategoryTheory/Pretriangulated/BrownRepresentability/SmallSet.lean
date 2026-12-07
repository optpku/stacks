module

public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Logic.Small.Set
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import ReasLib.CategoryTheory.Pretriangulated.BrownRepresentability
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Brown representability from a small detecting set

The seed coproduct ranges over generator-element pairs; successor cones kill the kernel
morphisms. Their telescope defines an approximation object and a compatible element, hence an
additive Yoneda transformation. The coproduct indexing universe is independent of the object
universe, with explicit smallness conditions on the seed and kernel indices.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Pretriangulated

universe w z v u i v₁ v₂ u₁ u₂

namespace CategoryTheory.BrownRepresentability.SmallSet

variable {D : Type u} [Category.{v} D]

section Generators

variable [HasZeroMorphisms D] [HasShift D ℤ]

/-- Compatibility name for the canonical shifted-generator set. -/
abbrev shiftedGenerators {I : Type w} (E : I → D) : Set D :=
  Construction.shiftedGenerators E

-- Compatibility aliases; the canonical smallness instance is already imported.
alias small_shiftedGenerators := Construction.small_shiftedGenerators
alias shiftedGenerators_inverse_shift := Construction.shiftedGenerators_inverse_shift
alias shiftedGenerators_detects_nonzero_objects :=
  Construction.shiftedGenerators_detects_nonzero_objects
alias shiftedGenerators_small := Construction.small_shiftedGenerators

end Generators

section CompactGenerators

variable [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive]

alias isCompactObject_shift := Construction.isCompactObject_shift

set_option backward.isDefEq.respectTransparency false in
/-- A compact object factors through a finite subcoproduct in any index universe
that embeds into the category's Hom universe. The canonical Hom-universe theorem is
transported along the `Shrink` equivalence. -/
theorem compact_finite_sum (K : D) (hK : IsCompactObject K) {I : Type w}
    [UnivLE.{w, v}] (X : I → D) [HasCoproduct X] (f : K ⟶ ∐ X) :
    ∃ (s : Finset I) (g : ∀ i, K ⟶ X i), ∑ i ∈ s, g i ≫ Sigma.ι X i = f := by
  classical
  let I' := Shrink.{v} I
  let e : I' ≃ I := (equivShrink I).symm
  let X' : I' → D := X ∘ e
  letI : HasCoproduct X' := by
    exact hasCoproduct_of_equiv_of_iso X X' e
      (fun _ ↦ Iso.refl _)
  let σ := Sigma.reindex e X
  obtain ⟨s, g, hg⟩ := Construction.compact_finite_sum K hK X' (f ≫ σ.inv)
  let s' : Finset I := s.image e
  let g' : ∀ i, K ⟶ X i := fun i ↦ by
    simpa [X'] using g (e.symm i)
  refine ⟨s', g', ?_⟩
  apply (cancel_mono σ.inv).mp
  rw [← hg, Preadditive.sum_comp]
  apply Finset.sum_bij (fun i hi ↦ e.symm i)
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨b, hb, rfl⟩
    simpa using hb
  · intro i hi j hj hij
    exact e.symm.injective hij
  · intro b hb
    exact ⟨e b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, e.symm_apply_apply b⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨b, hb, rfl⟩
    have hg' : g' (e b) = g b := by
      dsimp [g']
      simpa [X'] using g (e.symm (e b))
    rw [hg']
    rw [e.symm_apply_apply]
    rw [Category.assoc, Sigma.ι_reindex_inv]

set_option backward.isDefEq.respectTransparency false in
/-- The small set of shifts of compact generators satisfies both Brown-set conditions. -/
theorem shiftedGenerators_isSet [HasCoproducts.{w} D]
    {I : Type i} [Small.{w} I] (E : I → D)
    (hcompact : ∀ i, IsCompactObject (E i)) (hgen : IsGeneratingFamily E) :
    BrownRepresentability.IsSet (shiftedGenerators E) := by
  classical
  constructor
  · exact shiftedGenerators_detects_nonzero_objects E hgen
  · intro X K hK α
    obtain ⟨⟨i, n⟩, rfl⟩ := hK
    obtain ⟨s, g, hg⟩ := compact_finite_sum (E i⟦n⟧)
      (isCompactObject_shift (E i) (hcompact i) n) X α
    refine ⟨fun _ ↦ E i⟦n⟧, fun _ ↦ ⟨(i, n), rfl⟩,
      g, ∑ k ∈ s, Sigma.ι (fun _ : ℕ ↦ E i⟦n⟧) k, ?_⟩
    simpa only [Preadditive.sum_comp, Sigma.ι_map] using hg

end CompactGenerators

section BrownShiftClosure

variable [Preadditive D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasCountableCoproducts D]

alias shiftedGenerators_isSet_of_isSet := Construction.shiftedGenerators_isSet_of_isSet

end BrownShiftClosure

section CoproductElements

variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})

set_option backward.privateInPublic true in
private def coproductElementsIsLimit {I : Type w} (X : I → D) [HasCoproduct X]
    [PreservesLimitsOfShape (Discrete I) H] :
    IsLimit (Fan.mk ((H ⋙ forget _).obj (op (∐ X)))
      (fun i ↦ (H ⋙ forget _).map (Sigma.ι X i).op) :
      Fan (fun i ↦ (H ⋙ forget _).obj (op (X i)))) :=
  isLimitFanMkObjOfIsLimit (H ⋙ forget _) (fun i ↦ op (X i)) _
    (Cofan.IsColimit.op (coproductIsCoproduct X))

set_option backward.privateInPublic true in
private def coproductElement {I : Type w} (X : I → D) [HasCoproduct X]
    [PreservesLimitsOfShape (Discrete I) H]
    (a : ∀ i, H.obj (op (X i))) : H.obj (op (∐ X)) :=
  (Fan.IsLimit.lift (coproductElementsIsLimit H X)
    (A := PUnit.{v + 1}) (fun i ↦ ↾fun _ ↦ a i)) PUnit.unit

set_option backward.privateInPublic true in
private theorem coproductElement_ι {I : Type w} (X : I → D) [HasCoproduct X]
    [PreservesLimitsOfShape (Discrete I) H]
    (a : ∀ i, H.obj (op (X i))) (i : I) :
    H.map (Sigma.ι X i).op (coproductElement H X a) = a i := by
  exact congrArg (fun f ↦ f PUnit.unit)
    (Fan.IsLimit.fac (coproductElementsIsLimit H X) (fun i ↦ ↾fun _ : PUnit.{v + 1} ↦ a i) i)

variable [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]

set_option backward.privateInPublic true in
private theorem preservesNatProducts : PreservesLimitsOfShape (Discrete ℕ) H :=
  preservesLimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{w}) H

end CoproductElements

section Cones

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

set_option backward.privateInPublic true in
private def coneObject {X Y : D} (f : X ⟶ Y) : D :=
  (distinguished_cocone_triangle f).choose

set_option backward.privateInPublic true in
private def coneInclusion {X Y : D} (f : X ⟶ Y) : Y ⟶ coneObject f :=
  (distinguished_cocone_triangle f).choose_spec.choose

set_option backward.privateInPublic true in
private def coneConnecting {X Y : D} (f : X ⟶ Y) : coneObject f ⟶ X⟦(1 : ℤ)⟧ :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose

set_option backward.privateInPublic true in
private theorem cone_distinguished {X Y : D} (f : X ⟶ Y) :
    Triangle.mk f (coneInclusion f) (coneConnecting f) ∈ distTriang D :=
  (distinguished_cocone_triangle f).choose_spec.choose_spec.choose_spec

variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) [H.rightOp.IsHomological]
set_option backward.privateInPublic true in
private theorem exists_lift {X Y : D} (f : X ⟶ Y) (a : H.obj (op Y))
    (ha : H.map f.op a = 0) :
    ∃ b : H.obj (op (coneObject f)), H.map (coneInclusion f).op b = a := by
  have hS := (H.rightOp.map_distinguished_exact _ (cone_distinguished f)).unop
  exact (ShortComplex.ab_exact_iff _).mp hS a ha

set_option backward.privateInPublic true in
private theorem map_sub_apply {X Y : D} (f g : X ⟶ Y) (a : H.obj (op Y)) :
    H.map (f - g).op a = H.map f.op a - H.map g.op a := by
  change ((H.rightOp.map (f - g)).unop) a = _
  rw [H.rightOp.map_sub]
  rfl

end Cones

section CountableKernels

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCountableCoproducts D]

omit [HasCountableCoproducts D] in
set_option backward.isDefEq.respectTransparency false in
/-- A kernel calculation before shifting transports through the additive shift adjunction. -/
theorem shift_map_kernel_of_inverse_shift {X Y E : D} (f : X ⟶ Y)
    (hker : ∀ a : E⟦(-1 : ℤ)⟧ ⟶ X, a ≫ f = 0 → a = 0)
    (α : E ⟶ X⟦(1 : ℤ)⟧) (hα : α ≫ f⟦(1 : ℤ)⟧' = 0) : α = 0 := by
  let adj : shiftFunctor D (-1 : ℤ) ⊣ shiftFunctor D (1 : ℤ) :=
    (shiftEquiv D (1 : ℤ)).symm.toAdjunction
  let eX := adj.homAddEquiv E X
  let eY := adj.homAddEquiv E Y
  let a := eX.symm α
  have hea : eX a = α := eX.apply_symm_apply α
  have hecomp : eY (a ≫ f) = eX a ≫ f⟦(1 : ℤ)⟧' :=
    adj.homEquiv_naturality_right a f
  have ha : a ≫ f = 0 := by
    apply eY.injective
    rw [hecomp, hea, map_zero]
    exact hα
  rw [← hea, hker a ha, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct-to-product comparison intertwines the objectwise maps. -/
theorem sigmaMap_op_naturality {X Y : ℕ → D} (f : ∀ n, X n ⟶ Y n) :
    (Limits.Sigma.map f).op ≫ (opCoproductIsoProduct X).hom =
      (opCoproductIsoProduct Y).hom ≫ Limits.Pi.map (fun n ↦ (f n).op) := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, opCoproductIsoProduct_hom_comp_π,
    Pi.map_π, ← op_comp, Sigma.ι_map]
  rw [← Category.assoc, opCoproductIsoProduct_hom_comp_π, ← op_comp]

open Pretriangulated.Opposite in
set_option backward.isDefEq.respectTransparency false in
/-- Hom into a countable coproduct of distinguished triangles is exact in the middle.
The proof uses the product triangle in the opposite category. -/
theorem coproduct_triangle_exact (T : ℕ → Triangle D)
    (hT : ∀ n, T n ∈ distTriang D) {E : D}
    (α : E ⟶ ∐ (fun n ↦ (T n).obj₂))
    (hα : α ≫ Limits.Sigma.map (fun n ↦ (T n).mor₂) = 0) :
    ∃ β : E ⟶ ∐ (fun n ↦ (T n).obj₁),
      β ≫ Limits.Sigma.map (fun n ↦ (T n).mor₁) = α := by
  let U := fun n ↦ (triangleOpEquivalence D).functor.obj (op (T n))
  let P := productTriangle U
  have hP : P ∈ distTriang Dᵒᵖ :=
    productTriangle_distinguished U (fun n ↦ op_distinguished _ (hT n))
  let e₁ := opCoproductIsoProduct (fun n ↦ (T n).obj₁)
  let e₂ := opCoproductIsoProduct (fun n ↦ (T n).obj₂)
  let e₃ := opCoproductIsoProduct (fun n ↦ (T n).obj₃)
  have hc₁ : (Limits.Sigma.map (fun n ↦ (T n).mor₁)).op ≫ e₁.hom =
      e₂.hom ≫ P.mor₂ := sigmaMap_op_naturality _
  have hc₂ : (Limits.Sigma.map (fun n ↦ (T n).mor₂)).op ≫ e₂.hom =
      e₃.hom ≫ P.mor₁ := sigmaMap_op_naturality _
  have hz : P.mor₁ ≫ (e₂.inv ≫ α.op) = 0 := by
    apply (cancel_epi e₃.hom).mp
    rw [← Category.assoc, ← hc₂, Category.assoc, Iso.hom_inv_id_assoc,
      ← op_comp, hα, op_zero, comp_zero]
  obtain ⟨β, hβ⟩ := P.yoneda_exact₂ hP (e₂.inv ≫ α.op) hz
  refine ⟨β.unop ≫ e₁.hom.unop, ?_⟩
  apply Quiver.Hom.op_inj
  change (Limits.Sigma.map (fun n ↦ (T n).mor₁)).op ≫ (e₁.hom ≫ β) = α.op
  rw [← Category.assoc, hc₁, Category.assoc, ← hβ, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The Brown factorization condition passes an implication between the component
kernels to the corresponding countable coproduct maps. -/
theorem countable_coproduct_kernel_implication (S : Set D)
    (hS : BrownRepresentability.IsSet S) {X Y Z : ℕ → D}
    (f : ∀ n, X n ⟶ Y n) (g : ∀ n, X n ⟶ Z n)
    (hfg : ∀ n (E : S) (a : E.1 ⟶ X n), a ≫ f n = 0 → a ≫ g n = 0)
    (E : S) (α : E.1 ⟶ ∐ X)
    (hα : α ≫ Limits.Sigma.map f = 0) : α ≫ Limits.Sigma.map g = 0 := by
  classical
  choose K κ η hT using fun n ↦ distinguished_cocone_triangle₁ (f n)
  let T := fun n ↦ Triangle.mk (κ n) (f n) (η n)
  obtain ⟨β, hβ⟩ := coproduct_triangle_exact T hT α hα
  change β ≫ Limits.Sigma.map κ = α at hβ
  obtain ⟨E', hE', δ, γ, hγ⟩ :=
    hS.factors_through_countable_coproducts K E.2 β
  have hz (n : ℕ) : (δ n ≫ κ n) ≫ g n = 0 := by
    apply hfg n ⟨E' n, hE' n⟩ (δ n ≫ κ n)
    have hκ : κ n ≫ f n = 0 := comp_distTriang_mor_zero₁₂ _ (hT n)
    rw [Category.assoc, hκ, comp_zero]
  rw [← hβ, ← hγ, Category.assoc, Category.assoc]
  have heq : Limits.Sigma.map δ ≫ Limits.Sigma.map κ ≫ Limits.Sigma.map g = 0 := by
    apply Sigma.hom_ext
    intro n
    simp only [Sigma.ι_map_assoc, Sigma.ι_map, comp_zero]
    rw [← Category.assoc, ← Category.assoc, hz, zero_comp]
  rw [heq, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The shift of a constant countable coproduct has an explicit retraction. -/
theorem constant_coproduct_shift_cancel (X : D) {E : D}
    (α : E ⟶ ∐ (fun _ : ℕ ↦ X))
    (hα : α ≫ Sigma.desc (fun n ↦ Sigma.ι (fun _ : ℕ ↦ X) (n + 1)) = 0) :
    α = 0 := by
  let q := Sigma.desc (fun n ↦ Sigma.ι (fun _ : ℕ ↦ X) (n + 1))
  let r : (∐ (fun _ : ℕ ↦ X)) ⟶ ∐ (fun _ : ℕ ↦ X) := Sigma.desc (fun n ↦ match n with
    | 0 => (0 : X ⟶ ∐ (fun _ : ℕ ↦ X))
    | n + 1 => Sigma.ι (fun _ : ℕ ↦ X) n)
  have hqr : q ≫ r = 𝟙 _ := by
    apply Sigma.hom_ext
    intro n
    simp only [q, r, Sigma.ι_desc_assoc, Sigma.ι_desc, Category.comp_id]
  calc
    α = (α ≫ q) ≫ r := by rw [Category.assoc, hqr, Category.comp_id]
    _ = 0 := by rw [hα, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The telescope map for the constant sequence is split monic; its retraction
is the descent of the negative finite prefix sums of the coproduct inclusions. -/
theorem constant_coproduct_telescope_cancel (X : D) {E : D}
    (α : E ⟶ ∐ (fun _ : ℕ ↦ X))
    (hα : α ≫ (𝟙 _ - Sigma.desc (fun n ↦ Sigma.ι (fun _ : ℕ ↦ X) (n + 1))) = 0) :
    α = 0 := by
  let q := Sigma.desc (fun n ↦ Sigma.ι (fun _ : ℕ ↦ X) (n + 1))
  let r := Sigma.desc (fun n ↦ -∑ k ∈ Finset.range n, Sigma.ι (fun _ : ℕ ↦ X) k)
  have hqr : (𝟙 _ - q) ≫ r = 𝟙 _ := by
    apply Sigma.hom_ext
    intro n
    rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id,
      Preadditive.sub_comp]
    simp only [q, r, Sigma.ι_desc_assoc, Sigma.ι_desc, Finset.sum_range_succ,
      sub_neg_eq_add, neg_add_cancel_left, Category.comp_id]
  calc
    α = (α ≫ (𝟙 _ - q)) ≫ r := by rw [Category.assoc, hqr, Category.comp_id]
    _ = 0 := by rw [hα, zero_comp]

end CountableKernels

section Kernel

variable [HasCoproducts.{w} D] [LocallySmall.{w} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) (S : Set D) [Small.{w} S]

/-- The kernel seed index is small once the Brown source is `w`-locally small.
This exposes the exact sigma/subtype index used by `kernelObject`. -/
theorem kernelPairs_small (X : D) (a : H.obj (op X)) :
    Small.{w} (Σ E : S, {f : E.1 ⟶ X // H.map f.op a = 0}) := by
  infer_instance

set_option backward.privateInPublic true in
private abbrev kernelPairs (X : D) (a : H.obj (op X)) :=
  Σ E : S, {f : E.1 ⟶ X // H.map f.op a = 0}

set_option backward.privateInPublic true in
private def kernelFamily (X : D) (a : H.obj (op X)) :
    Shrink.{w} (kernelPairs H S X a) → D :=
  fun i ↦ ((equivShrink (kernelPairs H S X a)).symm i).1.1

set_option backward.privateInPublic true in
/-- The coproduct of generators indexed by morphisms annihilating a specified element. -/
def kernelObject (X : D) (a : H.obj (op X)) : D :=
  ∐ (kernelFamily H S X a)

set_option backward.privateInPublic true in
/-- The map from the kernel-indexed coproduct to the current approximation object. -/
def kernelMap (X : D) (a : H.obj (op X)) : kernelObject H S X a ⟶ X :=
  Sigma.desc (fun i ↦ ((equivShrink (kernelPairs H S X a)).symm i).2.1)

/-- Every generator morphism annihilating the current element occurs in the kernel coproduct.
The witness is its indexed coproduct inclusion. -/
theorem kernelMap_factors (X : D) (a : H.obj (op X)) (E : S) (f : E.1 ⟶ X)
    (hf : H.map f.op a = 0) :
    ∃ g : E.1 ⟶ kernelObject.{w} H S X a, g ≫ kernelMap H S X a = f := by
  have h (i : Shrink.{w} (kernelPairs H S X a)) :
      ∃ g : ((equivShrink (kernelPairs H S X a)).symm i).1.1 ⟶ kernelObject.{w} H S X a,
        g ≫ kernelMap H S X a = ((equivShrink (kernelPairs H S X a)).symm i).2.1 := by
    refine ⟨Sigma.ι (kernelFamily H S X a) i, ?_⟩
    exact Sigma.ι_desc _ i
  have h' := h (equivShrink (kernelPairs H S X a) ⟨E, f, hf⟩)
  rw [(equivShrink (kernelPairs H S X a)).symm_apply_apply] at h'
  exact h'

variable [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The kernel-indexed coproduct map annihilates its defining element. -/
theorem kernelMap_element (X : D) (a : H.obj (op X)) :
    H.map (kernelMap H S X a).op a = 0 := by
  apply Concrete.isLimit_ext _ (coproductElementsIsLimit H (kernelFamily H S X a))
  intro i
  change H.map (Sigma.ι (kernelFamily H S X a) i.as).op
    (H.map (kernelMap H S X a).op a) = H.map _ 0
  dsimp only [kernelObject, kernelMap]
  simp only [map_zero, ← ConcreteCategory.comp_apply, ← H.map_comp, ← op_comp]
  simp only [Sigma.ι_desc]
  exact ((equivShrink (kernelPairs H S X a)).symm i.as).2.2

end Kernel

section Approximation

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCoproducts.{w} D] [LocallySmall.{w} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) [H.rightOp.IsHomological]
  [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]
variable (S : Set D) [Small.{w} S] [∀ E : S, Small.{w} (H.obj (op E.1))]

/-- The seed index pairs each Brown generator with an element of its functor
value; both factors are explicitly required to be `w`-small. -/
theorem seedPairs_small :
    Small.{w} (Σ E : S, H.obj (op E.1)) := by
  infer_instance

set_option backward.privateInPublic true in
private def successor (p : Σ X : D, H.obj (op X)) : Σ X : D, H.obj (op X) :=
  ⟨coneObject (kernelMap H S p.1 p.2),
    (exists_lift H (kernelMap H S p.1 p.2) p.2 (kernelMap_element H S p.1 p.2)).choose⟩

set_option backward.privateInPublic true in
private abbrev seedPairs := Σ E : S, H.obj (op E.1)

set_option backward.privateInPublic true in
private def seedFamily : Shrink.{w} (seedPairs H S) → D :=
  fun i ↦ ((equivShrink (seedPairs H S)).symm i).1.1

set_option backward.privateInPublic true in
private def seedValue (i : Shrink.{w} (seedPairs H S)) : H.obj (op (seedFamily H S i)) :=
  ((equivShrink (seedPairs H S)).symm i).2

set_option backward.privateInPublic true in
private def stagePair : ℕ → Σ X : D, H.obj (op X)
  | 0 => ⟨∐ (seedFamily H S), coproductElement H (seedFamily H S) (seedValue H S)⟩
  | n + 1 => successor H S (stagePair n)

set_option backward.privateInPublic true in
/-- The object at stage `n` of the Brown approximation tower, with the seed at stage zero. -/
def stage (n : ℕ) : D := (stagePair H S n).1

set_option backward.privateInPublic true in
/-- The compatible element of the functor at the `n`th approximation stage. -/
def stageElement (n : ℕ) : H.obj (op (stage.{w} H S n)) := (stagePair H S n).2

/-- Every element at a generator is the pullback of the seed element along its indexed
coproduct inclusion. No final representability theorem is used here. -/
theorem stage_zero_surjective (E : S) (a : H.obj (op E.1)) :
    ∃ f : E.1 ⟶ stage.{w} H S 0, H.map f.op (stageElement.{w} H S 0) = a := by
  have h (i : Shrink.{w} (seedPairs H S)) :
      ∃ f : ((equivShrink (seedPairs H S)).symm i).1.1 ⟶ stage.{w} H S 0,
        H.map f.op (stageElement.{w} H S 0) = ((equivShrink (seedPairs H S)).symm i).2 := by
    refine ⟨Sigma.ι (seedFamily H S) i, ?_⟩
    exact coproductElement_ι H (seedFamily H S) (seedValue H S) i
  have h' := h (equivShrink (seedPairs H S) ⟨E, a⟩)
  rw [(equivShrink (seedPairs H S)).symm_apply_apply] at h'
  exact h'

set_option backward.privateInPublic true in
/-- The successor map obtained by taking the cone of the kernel-indexed coproduct map. -/
def transition (n : ℕ) : stage.{w} H S n ⟶ stage.{w} H S (n + 1) :=
  coneInclusion (kernelMap H S (stage.{w} H S n) (stageElement.{w} H S n))

set_option backward.privateInPublic true in
/-- Pullback along a successor map recovers the preceding stage element. -/
lemma transition_element (n : ℕ) :
    H.map (transition.{w} H S n).op (stageElement.{w} H S (n + 1)) = stageElement.{w} H S n :=
  (exists_lift H (kernelMap H S (stage.{w} H S n) (stageElement.{w} H S n))
    (stageElement.{w} H S n) (kernelMap_element H S _ _)).choose_spec

set_option backward.privateInPublic true in
/-- The sequential diagram of Brown approximation stages and their successor maps. -/
abbrev tower : ℕ ⥤ D := Functor.ofSequence (transition.{w} H S)

set_option backward.privateInPublic true in
private abbrev towerCoproduct : ColimitCocone (Discrete.functor (tower.{w} H S).obj) :=
  getColimitCocone _

set_option backward.privateInPublic true in
private def telescope : ∐ (tower.{w} H S).obj ⟶ ∐ (tower.{w} H S).obj :=
  Sequential.CoproductCocone.telescopeMap (tower.{w} H S) (towerCoproduct.{w} H S)

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
private theorem ι_telescope (n : ℕ) :
    Sigma.ι (tower.{w} H S).obj n ≫ telescope.{w} H S =
      Sigma.ι (tower.{w} H S).obj n - (tower.{w} H S).map (homOfLE (Nat.le_succ n)) ≫
        Sigma.ι (tower.{w} H S).obj (n + 1) := by
  change Sigma.ι (tower.{w} H S).obj n ≫ Sigma.desc _ = _
  exact (Sigma.ι_desc (fun n ↦ Sigma.ι (tower.{w} H S).obj n -
      (tower.{w} H S).map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι (tower.{w} H S).obj (n + 1)) n)

set_option backward.privateInPublic true in
private def towerElement : H.obj (op (∐ (tower.{w} H S).obj)) := by
  -- Local instance justification (proof-local temporary data): restrict the supplied product
  -- preservation to the countable telescope index.
  letI : PreservesLimitsOfShape (Discrete ℕ) H := preservesNatProducts H
  exact coproductElement H (tower.{w} H S).obj (stageElement.{w} H S)

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
private theorem towerElement_ι (n : ℕ) :
    H.map (Sigma.ι (tower.{w} H S).obj n).op (towerElement.{w} H S) = stageElement.{w} H S n := by
  -- Local instance justification (proof-local temporary data): the same countable
  -- product-preservation instance used to assemble the tower element.
  letI : PreservesLimitsOfShape (Discrete ℕ) H := preservesNatProducts H
  exact coproductElement_ι H (tower.{w} H S).obj (stageElement.{w} H S) n

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
private theorem telescope_zero : H.map (telescope.{w} H S).op (towerElement.{w} H S) = 0 := by
  -- Local instance justification (proof-local temporary data): use preserved countable
  -- products to test equality at every stage.
  letI : PreservesLimitsOfShape (Discrete ℕ) H := preservesNatProducts H
  apply Concrete.isLimit_ext _ (coproductElementsIsLimit H (tower.{w} H S).obj)
  intro n
  change H.map (Sigma.ι (tower.{w} H S).obj n.as).op
    (H.map (telescope.{w} H S).op (towerElement.{w} H S)) = H.map _ 0
  rw [map_zero]
  refine (congrArg (fun k ↦ k (towerElement.{w} H S))
    (H.map_comp (telescope.{w} H S).op (Sigma.ι (tower.{w} H S).obj n.as).op)).symm.trans ?_
  change H.map ((Sigma.ι (tower.{w} H S).obj n.as ≫ telescope.{w} H S).op)
    (towerElement.{w} H S) = 0
  rw [ι_telescope, map_sub_apply, towerElement_ι.{w} H S n.as]
  rw [op_comp, H.map_comp, ConcreteCategory.comp_apply, towerElement_ι.{w} H S (n.as + 1),
    Functor.ofSequence_map_homOfLE_succ]
  exact sub_eq_zero.mpr (transition_element.{w} H S n.as).symm

set_option backward.privateInPublic true in
/-- The homotopy colimit of the Brown approximation tower. -/
def approximationObject : D := coneObject (telescope.{w} H S)

set_option backward.privateInPublic true in
/-- The distinguished telescope triangle of the Brown approximation object. -/
def approximationPresentation :
    HomotopyColimit.Presentation (tower.{w} H S) (approximationObject.{w} H S) where
  coproduct := towerCoproduct.{w} H S
  toCocone := coneInclusion (telescope.{w} H S)
  connecting := coneConnecting (telescope.{w} H S)
  distinguished := cone_distinguished (telescope.{w} H S)

set_option backward.privateInPublic true in
/-- A lift of the compatible stage elements through the distinguished telescope triangle. -/
def approximationElement : H.obj (op (approximationObject.{w} H S)) :=
  (exists_lift H (telescope.{w} H S) (towerElement.{w} H S) (telescope_zero H S)).choose

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The lifted telescope element restricts to the selected element at each stage. -/
lemma approximationElement_ι (n : ℕ) :
    H.map ((approximationPresentation.{w} H S).ι n).op (approximationElement.{w} H S) =
      stageElement.{w} H S n := by
  change H.map (Sigma.ι (tower.{w} H S).obj n ≫ coneInclusion (telescope.{w} H S)).op _ = _
  rw [op_comp, H.map_comp, ConcreteCategory.comp_apply]
  have hlift : H.map (coneInclusion (telescope.{w} H S)).op (approximationElement.{w} H S) =
      towerElement.{w} H S :=
    (exists_lift H (telescope.{w} H S) (towerElement.{w} H S) (telescope_zero H S)).choose_spec
  exact (congrArg (fun a ↦ H.map (Sigma.ι (tower.{w} H S).obj n).op a) hlift).trans
    (towerElement_ι H S n)

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The additive Yoneda transformation induced by the lifted approximation element. -/
def comparison : preadditiveYoneda.obj (approximationObject.{w} H S) ⟶ H where
  app Y := AddCommGrpCat.ofHom
    { toFun := fun f ↦ H.map f.op (approximationElement.{w} H S)
      map_zero' := by
        change ((H.rightOp.map 0).unop) (approximationElement.{w} H S) = 0
        rw [H.rightOp.map_zero]
        rfl
      map_add' := by
        intro f g
        change ((H.rightOp.map (f + g)).unop) (approximationElement.{w} H S) = _
        rw [H.rightOp.map_add]
        rfl }
  naturality := by
    intro X Y f
    ext g
    change H.map (f.unop ≫ g).op (approximationElement.{w} H S) =
      H.map f (H.map g.op (approximationElement.{w} H S))
    rw [op_comp, H.map_comp]
    rfl

end Approximation

section ApproximationLaws

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [HasCoproducts.{w} D] [LocallySmall.{w} D]
variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) [H.rightOp.IsHomological]
  [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]
variable (S : Set D) [Small.{w} S] [∀ E : S, Small.{w} (H.obj (op E.1))]

set_option backward.privateInPublic true in
/-- Each successor map kills the kernel-indexed coproduct map from which it was constructed. -/
theorem kernelMap_comp_transition (n : ℕ) :
    kernelMap H S (stage.{w} H S n) (stageElement.{w} H S n) ≫ transition.{w} H S n = 0 :=
  comp_distTriang_mor_zero₁₂ _ (cone_distinguished _)

/-- A generator morphism in the kernel at a stage is killed at the next stage. The
factorization is through its actual summand of the kernel-indexed coproduct. -/
theorem transition_kills_kernel (n : ℕ) (E : S) (f : E.1 ⟶ stage.{w} H S n)
    (hf : H.map f.op (stageElement.{w} H S n) = 0) :
    f ≫ transition.{w} H S n = 0 := by
  obtain ⟨g, rfl⟩ := kernelMap_factors H S _ _ E f hf
  rw [Category.assoc, kernelMap_comp_transition, comp_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The explicitly constructed comparison is surjective at every generator. The witness
comes from the seed summand followed by the telescope inclusion. -/
theorem comparison_surjective_on_generators (E : S) :
    Function.Surjective ((comparison.{w} H S).app (op E.1)) := by
  intro a
  obtain ⟨f, hf⟩ := stage_zero_surjective H S E a
  refine ⟨f ≫ (approximationPresentation.{w} H S).ι 0, ?_⟩
  change H.map (f ≫ (approximationPresentation.{w} H S).ι 0).op
    (approximationElement.{w} H S) = a
  rw [op_comp, H.map_comp, ConcreteCategory.comp_apply]
  exact (congrArg (fun b ↦ H.map f.op b) (approximationElement_ι.{w} H S 0)).trans hf

/-- Evaluation of the approximation comparison is pullback of the lifted element. -/
@[simp]
theorem comparison_app (Y : D) (f : Y ⟶ approximationObject.{w} H S) :
    (comparison.{w} H S).app (op Y) f = H.map f.op (approximationElement.{w} H S) := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Consecutive legs of the constructed telescope agree along the transition map.
This follows directly from its distinguished triangle, without choosing a colimit. -/
theorem transition_comp_approximation_ι (n : ℕ) :
    transition.{w} H S n ≫ (approximationPresentation.{w} H S).ι (n + 1) =
      (approximationPresentation.{w} H S).ι n := by
  have h := congrArg (fun f ↦ Sigma.ι (tower.{w} H S).obj n ≫ f)
    (comp_distTriang_mor_zero₁₂ _ (cone_distinguished (telescope.{w} H S)))
  change Sigma.ι (tower.{w} H S).obj n ≫
    (telescope.{w} H S ≫ coneInclusion (telescope.{w} H S)) = _ at h
  rw [← Category.assoc, ι_telescope, Preadditive.sub_comp,
    Category.assoc, Functor.ofSequence_map_homOfLE_succ, comp_zero] at h
  exact (sub_eq_zero.mp h).symm

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the approximation elements along any finite part of the tower. -/
theorem tower_map_element (n : ℕ) :
    H.map ((tower.{w} H S).map (homOfLE (Nat.zero_le n))).op
      (stageElement.{w} H S n) = stageElement.{w} H S 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_succ n), Functor.map_comp,
        op_comp, H.map_comp, ConcreteCategory.comp_apply,
        Functor.ofSequence_map_homOfLE_succ]
      exact (congrArg (fun a ↦ H.map ((tower.{w} H S).map
        (homOfLE (Nat.zero_le n))).op a) (transition_element.{w} H S n)).trans ih

set_option backward.isDefEq.respectTransparency false in
/-- Every leg agrees with the seed leg along the tower map from stage zero. -/
theorem tower_map_comp_approximation_ι (n : ℕ) :
    (tower.{w} H S).map (homOfLE (Nat.zero_le n)) ≫
      (approximationPresentation.{w} H S).ι n =
        (approximationPresentation.{w} H S).ι 0 := by
  induction n with
  | zero =>
      change (𝟙 _) ≫ (approximationPresentation.{w} H S).ι 0 = _
      exact Category.id_comp _
  | succ n ih =>
      rw [← homOfLE_comp (Nat.zero_le n) (Nat.le_succ n), Functor.map_comp,
        Category.assoc, Functor.ofSequence_map_homOfLE_succ,
        transition_comp_approximation_ι]
      exact ih

set_option backward.isDefEq.respectTransparency false in
/-- A generator map into a stage agrees with a seed map after the successor transition.
Only the difference of the two maps is killed. -/
theorem stage_to_successor_factors (n : ℕ) (E : S)
    (f : E.1 ⟶ stage.{w} H S n) :
    ∃ g : E.1 ⟶ stage.{w} H S 0,
      f ≫ transition.{w} H S n =
        (g ≫ (tower.{w} H S).map (homOfLE (Nat.zero_le n))) ≫ transition.{w} H S n := by
  obtain ⟨g, hg⟩ := stage_zero_surjective H S E
    (H.map f.op (stageElement.{w} H S n))
  let g' : E.1 ⟶ stage.{w} H S n :=
    g ≫ (tower.{w} H S).map (homOfLE (Nat.zero_le n))
  have hzero : H.map (f - g').op (stageElement.{w} H S n) = 0 := by
    rw [map_sub_apply]
    have hmap : H.map g'.op (stageElement.{w} H S n) =
        H.map g.op (stageElement.{w} H S 0) := by
      dsimp only [g']
      rw [op_comp, H.map_comp, ConcreteCategory.comp_apply]
      exact congrArg (fun a ↦ H.map g.op a) (tower_map_element.{w} H S n)
    exact sub_eq_zero.mpr (hg.symm.trans hmap.symm)
  have hkill := transition_kills_kernel H S n E (f - g') hzero
  rw [Preadditive.sub_comp, sub_eq_zero] at hkill
  exact ⟨g, hkill⟩

set_option backward.isDefEq.respectTransparency false in
/-- A generator map into a stage has the same image in the telescope as a seed map. -/
theorem stage_to_approximation_factors (n : ℕ) (E : S)
    (f : E.1 ⟶ stage.{w} H S n) :
    ∃ g : E.1 ⟶ stage.{w} H S 0,
      g ≫ (approximationPresentation.{w} H S).ι 0 =
        f ≫ (approximationPresentation.{w} H S).ι n := by
  obtain ⟨g, hkill⟩ := stage_to_successor_factors H S n E f
  have heq := congrArg (fun k ↦ k ≫ (approximationPresentation.{w} H S).ι (n + 1)) hkill
  simp only [Category.assoc, transition_comp_approximation_ι] at heq
  refine ⟨g, ?_⟩
  simpa only [Category.assoc, tower_map_comp_approximation_ι] using heq.symm

set_option backward.isDefEq.respectTransparency false in
/-- A seed morphism dies at any positive stage exactly when it dies at the first transition. -/
theorem seed_map_kernel_iff (n : ℕ) (E : S) (f : E.1 ⟶ stage.{w} H S 0) :
    f ≫ (tower.{w} H S).map (homOfLE (Nat.zero_le (n + 1))) = 0 ↔
      f ≫ transition.{w} H S 0 = 0 := by
  constructor
  · intro hf
    have hval : H.map f.op (stageElement.{w} H S 0) = 0 := by
      have hcomp : H.map
          (f ≫ (tower.{w} H S).map (homOfLE (Nat.zero_le (n + 1)))).op
          (stageElement.{w} H S (n + 1)) = H.map f.op (stageElement.{w} H S 0) := by
        rw [op_comp, H.map_comp, ConcreteCategory.comp_apply]
        exact congrArg (fun a ↦ H.map f.op a) (tower_map_element.{w} H S (n + 1))
      rw [← hcomp, hf]
      change (H.rightOp.map (0 : E.1 ⟶ stage.{w} H S (n + 1))).unop _ = 0
      rw [H.rightOp.map_zero]
      rfl
    exact transition_kills_kernel H S 0 E f hval
  · intro hf
    have hp : (tower.{w} H S).map (homOfLE (Nat.zero_le (n + 1))) =
        transition.{w} H S 0 ≫ (tower.{w} H S).map (homOfLE (Nat.succ_le_succ (Nat.zero_le n))) := by
      rw [← Functor.ofSequence_map_homOfLE_succ (transition.{w} H S) 0,
        ← Functor.map_comp, homOfLE_comp]
    rw [hp, ← Category.assoc, hf, zero_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The Brown countable factorization condition reduces maps into the tower coproduct,
after passage to the telescope, to seed maps. It does not assert that an arbitrary map
into the telescope lifts to the coproduct or factors through a stage. -/
theorem coproduct_to_approximation_factors (hS : BrownRepresentability.IsSet S) (E : S)
    (α : E.1 ⟶ ∐ (tower.{w} H S).obj) :
    ∃ g : E.1 ⟶ stage.{w} H S 0,
      g ≫ (approximationPresentation.{w} H S).ι 0 =
        α ≫ (approximationPresentation.{w} H S).toCocone := by
  classical
  obtain ⟨E', hE', β, γ, hγ⟩ :=
    hS.factors_through_countable_coproducts (tower.{w} H S).obj E.2 α
  choose δ hδ using fun n ↦ stage_to_approximation_factors H S n ⟨E' n, hE' n⟩ (β n)
  refine ⟨γ ≫ Sigma.desc δ, ?_⟩
  rw [Category.assoc, ← hγ, Category.assoc]
  congr 1
  apply Sigma.hom_ext
  intro n
  simp only [Sigma.ι_desc_assoc, Sigma.ι_map_assoc]
  exact hδ n

set_option backward.isDefEq.respectTransparency false in
/-- On the image of the tower coproduct, the comparison has trivial kernel at each
generator. Passing from this image to all maps into the telescope requires a separate
lifting argument. -/
theorem comparison_kernel_on_coproduct_image (hS : BrownRepresentability.IsSet S) (E : S)
    (α : E.1 ⟶ ∐ (tower.{w} H S).obj)
    (hα : (comparison.{w} H S).app (op E.1)
      (α ≫ (approximationPresentation.{w} H S).toCocone) = 0) :
    α ≫ (approximationPresentation.{w} H S).toCocone = 0 := by
  obtain ⟨g, hg⟩ := coproduct_to_approximation_factors H S hS E α
  rw [← hg] at hα
  change H.map (g ≫ (approximationPresentation.{w} H S).ι 0).op
    (approximationElement.{w} H S) = 0 at hα
  rw [op_comp, H.map_comp, ConcreteCategory.comp_apply] at hα
  have hgzero : H.map g.op (stageElement.{w} H S 0) = 0 :=
    (congrArg (fun a ↦ H.map g.op a) (approximationElement_ι.{w} H S 0)).symm.trans hα
  have hkill := transition_kills_kernel H S 0 E g hgzero
  calc
    α ≫ (approximationPresentation.{w} H S).toCocone =
        g ≫ (approximationPresentation.{w} H S).ι 0 := hg.symm
    _ = (g ≫ transition.{w} H S 0) ≫
        (approximationPresentation.{w} H S).ι 1 := by
          rw [Category.assoc, transition_comp_approximation_ι]
    _ = 0 := by rw [hkill, zero_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The telescope map is injective on morphisms from the Brown set. The proof uses
the countable kernel implication twice, and explicit retractions for the constant
coproduct shift and telescope. -/
theorem approximation_telescope_kernel (hS : BrownRepresentability.IsSet S) (E : S)
    (α : E.1 ⟶ ∐ (tower.{w} H S).obj)
    (hα : α ≫ telescope.{w} H S = 0) : α = 0 := by
  classical
  let X := (tower.{w} H S).obj
  let B := fun _ : ℕ ↦ stage.{w} H S 0
  let C := fun _ : ℕ ↦ stage.{w} H S 1
  let p : ∀ n : ℕ, stage.{w} H S 0 ⟶ X n :=
    fun n ↦ (tower.{w} H S).map (homOfLE (Nat.zero_le n))
  let s : (∐ X) ⟶ ∐ X :=
    Sigma.desc (fun n ↦ transition.{w} H S n ≫ Sigma.ι X (n + 1))
  let q : (∐ B) ⟶ ∐ B := Sigma.desc (fun n ↦ Sigma.ι B (n + 1))
  let q' : (∐ C) ⟶ ∐ C := Sigma.desc (fun n ↦ Sigma.ι C (n + 1))
  let j : (∐ B) ⟶ ∐ X := Limits.Sigma.map p
  let Q : (∐ B) ⟶ ∐ C := Limits.Sigma.map (fun _ : ℕ ↦ transition.{w} H S 0)
  have ht : telescope.{w} H S = 𝟙 _ - s := by
    apply Sigma.hom_ext
    intro n
    rw [ι_telescope, Functor.ofSequence_map_homOfLE_succ,
      Preadditive.comp_sub, Category.comp_id]
    simp only [s, X, Sigma.ι_desc]
  have hp (n : ℕ) : p n ≫ transition.{w} H S n = p (n + 1) := by
    dsimp only [p]
    rw [← Functor.ofSequence_map_homOfLE_succ (transition.{w} H S) n,
      ← Functor.map_comp, homOfLE_comp]
  have hjs : j ≫ s = q ≫ j := by
    apply Sigma.hom_ext
    intro n
    simp only [j, s, q, Sigma.ι_map_assoc, Sigma.ι_desc_assoc,
      Category.assoc, Sigma.ι_desc, Sigma.ι_map]
    rw [← Category.assoc, hp]
  have hjt : j ≫ telescope.{w} H S = (𝟙 _ - q) ≫ j := by
    rw [ht, Preadditive.comp_sub, Category.comp_id,
      Preadditive.sub_comp, Category.id_comp, hjs]
  have hqQ : q ≫ Q = Q ≫ q' := by
    apply Sigma.hom_ext
    intro n
    simp only [q, q', Q, Sigma.ι_desc_assoc, Sigma.ι_map_assoc,
      Sigma.ι_desc, Sigma.ι_map]
  have hTQ : (𝟙 _ - q) ≫ Q = Q ≫ (𝟙 _ - q') := by
    rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub,
      Category.comp_id, hqQ]
  have hcombined : q ≫ (𝟙 _ - q) ≫ Q = Q ≫ q' ≫ (𝟙 _ - q') := by
    rw [hTQ, ← Category.assoc, hqQ, Category.assoc]
  obtain ⟨E', hE', β, γ, hγ⟩ :=
    hS.factors_through_countable_coproducts X E.2 α
  choose δ hδ using fun n ↦ stage_to_successor_factors H S n ⟨E' n, hE' n⟩ (β n)
  let b : E.1 ⟶ ∐ B := γ ≫ Limits.Sigma.map δ
  have himages : α ≫ s = b ≫ q ≫ j := by
    dsimp only [b]
    rw [← hγ]
    simp only [Category.assoc]
    congr 1
    apply Sigma.hom_ext
    intro n
    simp only [s, q, j, Sigma.ι_map_assoc, Sigma.ι_desc_assoc,
      Sigma.ι_desc, Sigma.ι_map, Category.assoc]
    have hn : β n ≫ transition.{w} H S n = (δ n ≫ p n) ≫ transition.{w} H S n := hδ n
    simpa only [Category.assoc, hp] using
      congrArg (fun k ↦ k ≫ Sigma.ι X (n + 1)) hn
  have ha : α = b ≫ q ≫ j := by
    have h := hα
    rw [ht, Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at h
    exact h.trans himages
  have hv : (b ≫ q ≫ (𝟙 _ - q)) ≫ j = 0 := by
    have h := hα
    rw [ha] at h
    simp only [Category.assoc, hjt] at h
    simpa only [Category.assoc] using h
  have hker (n : ℕ) (F : S) (a : F.1 ⟶ stage.{w} H S 0)
      (h : a ≫ p n = 0) : a ≫ transition.{w} H S 0 = 0 := by
    cases n with
    | zero =>
        change a ≫ (𝟙 _) = 0 at h
        rw [Category.comp_id] at h
        rw [h, zero_comp]
    | succ n => exact (seed_map_kernel_iff H S n F a).mp h
  have hu₀ := countable_coproduct_kernel_implication S hS p
    (fun _ : ℕ ↦ transition.{w} H S 0) hker E (b ≫ q ≫ (𝟙 _ - q)) hv
  change (b ≫ q ≫ (𝟙 _ - q)) ≫ Q = 0 at hu₀
  simp only [Category.assoc] at hu₀
  rw [hcombined] at hu₀
  have hu : ((b ≫ Q) ≫ q') ≫ (𝟙 _ - q') = 0 := by
    simpa only [Category.assoc] using hu₀
  have hbQ : b ≫ Q = 0 :=
    constant_coproduct_shift_cancel (stage.{w} H S 1) (b ≫ Q)
      (constant_coproduct_telescope_cancel (stage.{w} H S 1) ((b ≫ Q) ≫ q') hu)
  have hbplus : b ≫ Limits.Sigma.map (fun n : ℕ ↦ p (n + 1)) = 0 :=
    countable_coproduct_kernel_implication S hS
      (fun _ : ℕ ↦ transition.{w} H S 0) (fun n : ℕ ↦ p (n + 1))
      (fun n F a h ↦ (seed_map_kernel_iff H S n F a).mpr h) E b hbQ
  let tail : (∐ (fun n : ℕ ↦ X (n + 1))) ⟶ ∐ X :=
    Sigma.desc (fun n ↦ Sigma.ι X (n + 1))
  have htail : q ≫ j = Limits.Sigma.map (fun n : ℕ ↦ p (n + 1)) ≫ tail := by
    apply Sigma.hom_ext
    intro n
    simp only [q, j, tail, Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_map,
      Category.assoc, Sigma.ι_desc]
  rw [ha, htail, ← Category.assoc, hbplus, zero_comp]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- The same kernel statement after a shift, transported through the additive shift adjunction. -/
theorem approximation_telescope_shift_kernel (hS : BrownRepresentability.IsSet S)
    (hshift : ∀ E : S, ∃ F : S, Nonempty (E.1⟦(-1 : ℤ)⟧ ≅ F.1)) (E : S)
    (α : E.1 ⟶ (∐ (tower.{w} H S).obj)⟦(1 : ℤ)⟧)
    (hα : α ≫ (telescope.{w} H S)⟦(1 : ℤ)⟧' = 0) : α = 0 := by
  apply shift_map_kernel_of_inverse_shift (telescope.{w} H S) ?_ α hα
  intro a ha
  obtain ⟨F, ⟨e⟩⟩ := hshift E
  have hz := approximation_telescope_kernel H S hS F (e.inv ≫ a) (by
    rw [Category.assoc, ha, comp_zero])
  have h := congrArg (fun k ↦ e.hom ≫ k) hz
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, comp_zero] using h

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Every generator map into the approximation lifts to the tower coproduct.
The lift follows from the distinguished telescope triangle and the shifted kernel lemma. -/
theorem approximation_lift_from_generator (hS : BrownRepresentability.IsSet S)
    (hshift : ∀ E : S, ∃ F : S, Nonempty (E.1⟦(-1 : ℤ)⟧ ≅ F.1)) (E : S)
    (f : E.1 ⟶ approximationObject.{w} H S) :
    ∃ α : E.1 ⟶ ∐ (tower.{w} H S).obj,
      α ≫ (approximationPresentation.{w} H S).toCocone = f := by
  have hc : coneConnecting (telescope.{w} H S) ≫ (telescope.{w} H S)⟦(1 : ℤ)⟧' = 0 :=
    comp_distTriang_mor_zero₃₁ _ (cone_distinguished (telescope.{w} H S))
  have hf : f ≫ coneConnecting (telescope.{w} H S) = 0 :=
    approximation_telescope_shift_kernel H S hS hshift E _ (by
      rw [Category.assoc, hc, comp_zero])
  obtain ⟨α, hα⟩ := (Triangle.mk (telescope.{w} H S)
    (coneInclusion (telescope.{w} H S)) (coneConnecting (telescope.{w} H S))).coyoneda_exact₃
      (cone_distinguished (telescope.{w} H S)) f hf
  exact ⟨α, hα.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The constructed comparison is bijective at the generators once the Brown set
is closed under the inverse shift. -/
theorem comparison_bijective_on_generators (hS : BrownRepresentability.IsSet S)
    (hshift : ∀ E : S, ∃ F : S, Nonempty (E.1⟦(-1 : ℤ)⟧ ≅ F.1)) (E : S) :
    Function.Bijective ((comparison.{w} H S).app (op E.1)) := by
  refine ⟨?_, comparison_surjective_on_generators H S E⟩
  intro f g hfg
  apply sub_eq_zero.mp
  obtain ⟨α, hα⟩ := approximation_lift_from_generator H S hS hshift E (f - g)
  rw [← hα]
  apply comparison_kernel_on_coproduct_image H S hS E α
  rw [hα, map_sub, hfg, sub_self]

end ApproximationLaws

section ComparisonClosure

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

set_option backward.isDefEq.respectTransparency false in
/-- The five lemma for a transformation of cohomological functors, at the third
object of a distinguished triangle. The two following shifted components are explicit. -/
theorem homological_comparison_third
    {F G : Dᵒᵖ ⥤ AddCommGrpCat.{v}} [F.rightOp.IsHomological]
    [G.rightOp.IsHomological] (η : F ⟶ G)
    (T : Triangle D) (hT : T ∈ distTriang D)
    [IsIso (η.app (op T.obj₁))] [IsIso (η.app (op T.obj₂))]
    [IsIso (η.app (op (T.obj₁⟦(1 : ℤ)⟧)))]
    [IsIso (η.app (op (T.obj₂⟦(1 : ℤ)⟧)))] :
    IsIso (η.app (op T.obj₃)) := by
  let R (K : D ⥤ AddCommGrpCat.{v}ᵒᵖ) := ComposableArrows.mk₄
    (K.map T.mor₁) (K.map T.mor₂) (K.map T.mor₃) (K.map T.rotate.mor₃)
  have hex (K : D ⥤ AddCommGrpCat.{v}ᵒᵖ) [K.IsHomological] : (R K).Exact := by
    exact ComposableArrows.exact_of_δ₀
      (K.map_distinguished_exact T hT).exact_toComposableArrows
      (ComposableArrows.exact_of_δ₀
        (K.map_distinguished_exact T.rotate (rot_of_distTriang T hT)).exact_toComposableArrows
        (K.map_distinguished_exact T.rotate.rotate
          (rot_of_distTriang T.rotate (rot_of_distTriang T hT))).exact_toComposableArrows)
  let α := η.rightOp
  let φ : R G.rightOp ⟶ R F.rightOp := ComposableArrows.homMk₄
    (α.app T.obj₁) (α.app T.obj₂) (α.app T.obj₃)
    (α.app (T.obj₁⟦(1 : ℤ)⟧)) (α.app (T.obj₂⟦(1 : ℤ)⟧))
    (α.naturality T.mor₁) (α.naturality T.mor₂)
    (α.naturality T.mor₃) (α.naturality T.rotate.mor₃)
  have hi := Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (hex G.rightOp) (hex F.rightOp) φ
    (by change Epi (η.app (op T.obj₁)).op; infer_instance)
    (by change IsIso (η.app (op T.obj₂)).op; infer_instance)
    (by change IsIso (η.app (op (T.obj₁⟦(1 : ℤ)⟧))).op; infer_instance)
    (by change Mono (η.app (op (T.obj₂⟦(1 : ℤ)⟧))).op; infer_instance)
  change IsIso (η.app (op T.obj₃)).op at hi
  exact isIso_of_op _

omit [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
set_option backward.isDefEq.respectTransparency false in
/-- Invertibility of a component transports along the specified source isomorphism. -/
theorem comparison_iso_transport {F G : Dᵒᵖ ⥤ AddCommGrpCat.{v}} (η : F ⟶ G)
    {X Y : D} (e : X ≅ Y) [IsIso (η.app (op X))] : IsIso (η.app (op Y)) := by
  have he : η.app (op Y) = F.map e.hom.op ≫ η.app (op X) ≫ G.map e.inv.op := by
    rw [← η.naturality, ← Category.assoc, ← F.map_comp, ← op_comp, e.inv_hom_id,
      op_id, F.map_id, Category.id_comp]
  rw [he]
  infer_instance

omit [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- A product-preserving transformation is bijective on a coproduct when it is
bijective on the summands. Both directions use the actual coproduct evaluation cone. -/
theorem comparison_coproduct {F G : Dᵒᵖ ⥤ AddCommGrpCat.{v}} (η : F ⟶ G)
    {I : Type w} (X : I → D) [HasCoproduct X]
    [PreservesLimitsOfShape (Discrete I) F] [PreservesLimitsOfShape (Discrete I) G]
    (hX : ∀ i, Function.Bijective (η.app (op (X i)))) :
    Function.Bijective (η.app (op (∐ X))) := by
  constructor
  · intro a b hab
    apply Concrete.isLimit_ext _ (coproductElementsIsLimit F X)
    intro i
    apply (hX i.as).injective
    have hn (x) := congrArg (fun f ↦ f x) (η.naturality (Sigma.ι X i.as).op)
    change η.app (op (X i.as)) (F.map (Sigma.ι X i.as).op a) =
      η.app (op (X i.as)) (F.map (Sigma.ι X i.as).op b)
    simp only [ConcreteCategory.comp_apply] at hn
    rw [hn a, hn b, hab]
  · intro b
    choose a ha using fun i ↦ (hX i).surjective (G.map (Sigma.ι X i).op b)
    refine ⟨coproductElement F X a, ?_⟩
    apply Concrete.isLimit_ext _ (coproductElementsIsLimit G X)
    intro i
    change G.map (Sigma.ι X i.as).op (η.app (op (∐ X)) _) = _
    have hn := congrArg (fun f ↦ f (coproductElement F X a))
      (η.naturality (Sigma.ι X i.as).op)
    change _ = G.map (Sigma.ι X i.as).op b
    simp only [ConcreteCategory.comp_apply] at hn
    rw [← hn, coproductElement_ι, ha]

set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Every stage and the telescope inherit a property closed under isomorphisms,
small coproducts, and cones, once all the generators have the property. -/
theorem approximation_mem
    [HasCoproducts.{w} D] [LocallySmall.{w} D]
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) [H.rightOp.IsHomological]
    [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]
    (S : Set D) [Small.{w} S] [∀ E : S, Small.{w} (H.obj (op E.1))]
    (P : D → Prop) (hS : ∀ E : S, P E.1)
    (hiso : ∀ {X Y : D}, (X ≅ Y) → P X → P Y)
    (hcoprod : ∀ (I : Type w) (X : I → D), (∀ i, P (X i)) → P (∐ X))
    (hcone : ∀ (T : Triangle D), T ∈ distTriang D → P T.obj₁ → P T.obj₂ → P T.obj₃) :
    P (approximationObject.{w} H S) := by
  have hstage : ∀ n, P (stage.{w} H S n) := by
    intro n
    induction n with
    | zero => exact hcoprod _ (seedFamily H S) (fun i ↦ hS _)
    | succ n hn =>
      exact hcone _ (cone_distinguished (kernelMap H S _ _))
        (hcoprod _ (kernelFamily H S _ _) (fun i ↦ hS _)) hn
  have hsum : P (∐ (tower.{w} H S).obj) := by
    exact hiso (Sigma.reindex Equiv.ulift.{w} (tower.{w} H S).obj)
      (hcoprod _ (fun i : ULift.{w} ℕ ↦ (tower.{w} H S).obj i.down)
        (fun i ↦ hstage i.down))
  exact hcone _ (cone_distinguished (telescope.{w} H S)) hsum hsum

end ComparisonClosure

section Criterion

variable [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] [HasCoproducts.{w} D]

omit [IsTriangulated D] [HasCoproducts.{w} D] in
set_option backward.isDefEq.respectTransparency false in
/-- A detecting family reflects isomorphisms using surjectivity before a cone and
injectivity after one shift. No compactness or coproduct factorization is needed here. -/
theorem isIso_of_detecting_surjective_shift_injective (S : Set D)
    (hdetect : ∀ {Z : D}, ¬ IsZero Z →
      ∃ E : D, E ∈ S ∧ ∃ k : E ⟶ Z, k ≠ 0)
    {X Y : D} (f : X ⟶ Y)
    (hsurj : ∀ E : S, Function.Surjective (fun g : E.1 ⟶ X ↦ g ≫ f))
    (hinj : ∀ E : S, Function.Injective
      (fun g : E.1 ⟶ X⟦(1 : ℤ)⟧ ↦ g ≫ f⟦(1 : ℤ)⟧')) : IsIso f := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hhf : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  apply (Triangle.isZero₃_iff_isIso₁ (Triangle.mk f g h) hT).mp
  change IsZero Z
  by_contra hz
  obtain ⟨E, hE, k, hk⟩ := hdetect hz
  have hkh : k ≫ h = 0 := by
    apply hinj ⟨E, hE⟩
    change (k ≫ h) ≫ f⟦(1 : ℤ)⟧' = 0 ≫ f⟦(1 : ℤ)⟧'
    rw [zero_comp, Category.assoc, hhf, comp_zero]
  obtain ⟨l, hl⟩ := (Triangle.mk f g h).coyoneda_exact₃ hT k hkh
  obtain ⟨m, hm⟩ := hsurj ⟨E, hE⟩ l
  apply hk
  change k = l ≫ g at hl
  change m ≫ f = l at hm
  rw [hl, ← hm, Category.assoc, hfg, comp_zero]

section Reconstruction

variable [LocallySmall.{w} D]

omit [IsTriangulated D] [HasCoproducts.{w} D] [LocallySmall.{w} D] in
theorem representable_rightOp_isHomological (Y : D) :
    (preadditiveYoneda.obj Y).rightOp.IsHomological := by
  constructor
  intro T hT
  exact (preadditiveYoneda_map_distinguished T hT Y).op

omit [IsTriangulated D] [HasCoproducts.{w} D] [LocallySmall.{w} D] in
theorem representable_preservesProducts (Y : D) (I : Type w) :
    PreservesLimitsOfShape (Discrete I) (preadditiveYoneda.obj Y) := by
  letI : PreservesLimitsOfShape (Discrete I)
      (preadditiveYoneda.obj Y ⋙ forget AddCommGrpCat) := by
    change PreservesLimitsOfShape (Discrete I) (yoneda.obj Y)
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget AddCommGrpCat)

omit [IsTriangulated D] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.privateInPublic true in
/-- Applying the approximation to a representable functor reconstructs its target.
The morphism is the actual lifted telescope element, and detecting the zero cone
proves its invertibility. -/
theorem representable_approximation_isIso (Y : D) (S : Set D) [Small.{w} S]
    (hS : BrownRepresentability.IsSet S)
    (hshift : ∀ E : S, ∃ F : S, Nonempty (E.1⟦(-1 : ℤ)⟧ ≅ F.1)) :
    letI := representable_rightOp_isHomological Y
    letI : ∀ I : Type w, PreservesLimitsOfShape (Discrete I) (preadditiveYoneda.obj Y) :=
      representable_preservesProducts Y
    letI : ∀ E : S, Small.{w} ((preadditiveYoneda.obj Y).obj (op E.1)) :=
      fun E ↦ inferInstanceAs (Small.{w} (E.1 ⟶ Y))
    IsIso (approximationElement.{w} (preadditiveYoneda.obj Y) S) := by
  let H := preadditiveYoneda.obj Y
  letI : H.rightOp.IsHomological := representable_rightOp_isHomological Y
  letI : ∀ I : Type w, PreservesLimitsOfShape (Discrete I) H :=
    representable_preservesProducts Y
  letI : ∀ E : S, Small.{w} (H.obj (op E.1)) :=
    fun E ↦ inferInstanceAs (Small.{w} (E.1 ⟶ Y))
  let ε : approximationObject.{w} H S ⟶ Y := approximationElement.{w} H S
  refine isIso_of_detecting_surjective_shift_injective S
    (fun {_} hz ↦ hS.detects_nonzero_objects hz) ε ?_ ?_
  · intro E
    exact comparison_surjective_on_generators H S E
  · intro E a b hab
    apply sub_eq_zero.mp
    apply shift_map_kernel_of_inverse_shift ε ?_ (a - b) ?_
    · intro k hk
      obtain ⟨F, ⟨e⟩⟩ := hshift E
      have hz : e.inv ≫ k = 0 := by
        apply (comparison_bijective_on_generators H S hS hshift F).injective
        change (e.inv ≫ k) ≫ ε = 0 ≫ ε
        rw [Category.assoc, hk, comp_zero, zero_comp]
      have h := congrArg (fun l ↦ e.hom ≫ l) hz
      simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, comp_zero] using h
    · rw [Preadditive.sub_comp]
      exact sub_eq_zero.mpr hab

end Reconstruction

omit [IsTriangulated D] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual Brown telescope comparison is bijective on every integer shift of
the supplied set. This statement does not assert bijectivity at arbitrary objects. -/
theorem exists_generator_bijective_comparison
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) (hH : H.rightOp.IsHomological)
    [∀ I : Type w, PreservesLimitsOfShape (Discrete I) H]
    [LocallySmall.{w} D]
    (S : Set D) [Small.{w} S] (hS : BrownRepresentability.IsSet S)
    (hsmall : ∀ (E : S) (n : ℤ), Small.{w} (H.obj (op (E.1⟦n⟧)))) :
    ∃ (X : D) (η : preadditiveYoneda.obj X ⟶ H),
      ∀ (E : S) (n : ℤ), Function.Bijective (η.app (op (E.1⟦n⟧))) := by
  letI := hH
  let S' := shiftedGenerators (fun E : S ↦ E.1)
  letI : Small.{w} S' := by
    dsimp only [S', shiftedGenerators]
    infer_instance
  letI : ∀ E : S', Small.{w} (H.obj (op E.1)) := by
    intro E
    obtain ⟨K, hK⟩ := E
    obtain ⟨⟨E, n⟩, rfl⟩ := hK
    exact hsmall E n
  refine ⟨approximationObject.{w} H S', comparison.{w} H S', ?_⟩
  intro E n
  exact comparison_bijective_on_generators H S' (shiftedGenerators_isSet_of_isSet S hS)
    (shiftedGenerators_inverse_shift (fun E : S ↦ E.1)) ⟨E.1⟦n⟧, ⟨(E, n), rfl⟩⟩

/-- Smallness of the shifted values, used by the explicit telescope producer. -/
theorem shiftedValuesSmall (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (S : Set D) (hsmall : ∀ (E : S) (n : ℤ), Small.{w} (H.obj (op (E.1⟦n⟧))))
    (K : shiftedGenerators (fun E : S ↦ E.1)) : Small.{w} (H.obj (op K.1)) := by
  obtain ⟨K, ⟨⟨E, n⟩, rfl⟩⟩ := K
  exact hsmall E n

section Representation

variable (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) [H.rightOp.IsHomological]
  [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H] [LocallySmall.{w} D]
  (S : Set D) [Small.{w} S]
  (hsmall : ∀ (E : S) (n : ℤ), Small.{w} (H.obj (op (E.1⟦n⟧))))

/-- The representing object is the telescope on the shifts of the given Brown set. -/
def representationObject : D := by
  letI := shiftedValuesSmall H S hsmall
  exact approximationObject.{w} H (shiftedGenerators (fun E : S ↦ E.1))

/-- The specified forward Hom comparison comes from the telescope element. -/
def representationComparison : preadditiveYoneda.obj (representationObject H S hsmall) ⟶ H := by
  letI := shiftedValuesSmall H S hsmall
  exact comparison.{w} H (shiftedGenerators (fun E : S ↦ E.1))

set_option backward.isDefEq.respectTransparency false in
/-- Invertibility of the specified telescope comparison, using reconstruction of
representable functors. No representing object is selected from existence. -/
theorem representationComparison_isIso (hS : BrownRepresentability.IsSet S) :
    IsIso (representationComparison H S hsmall) := by
  classical
  letI := shiftedValuesSmall H S hsmall
  let X := representationObject H S hsmall
  let η := representationComparison H S hsmall
  have hη (E : S) (n : ℤ) : Function.Bijective (η.app (op (E.1⟦n⟧))) :=
    comparison_bijective_on_generators H _ (shiftedGenerators_isSet_of_isSet S hS)
      (shiftedGenerators_inverse_shift (fun E : S ↦ E.1)) ⟨_, ⟨(E, n), rfl⟩⟩
  let F := preadditiveYoneda.obj X
  letI : F.rightOp.IsHomological := representable_rightOp_isHomological X
  letI : ∀ I : Type w, PreservesLimitsOfShape (Discrete I) F :=
    representable_preservesProducts X
  let P : D → Prop := fun Y ↦ ∀ n : ℤ, IsIso (η.app (op (Y⟦n⟧)))
  have hiso : ∀ {Y Z : D}, (Y ≅ Z) → P Y → P Z := by
    intro Y Z e hY n
    letI := hY n
    exact comparison_iso_transport η ((shiftFunctor D n).mapIso e)
  have hshift : ∀ (Y : D) (n : ℤ), P Y → P (Y⟦n⟧) := by
    intro Y n hY m
    letI := hY (n + m)
    exact comparison_iso_transport η ((shiftFunctorAdd D n m).app Y)
  have hcoprod : ∀ (I : Type w) (Y : I → D), (∀ i, P (Y i)) → P (∐ Y) := by
    intro I Y hY n
    let Z := fun i ↦ (Y i)⟦n⟧
    have hz := comparison_coproduct η Z (fun i ↦
      (ConcreteCategory.isIso_iff_bijective _).mp (hY i n))
    letI : IsIso (η.app (op (∐ Z))) := (ConcreteCategory.isIso_iff_bijective _).mpr hz
    exact comparison_iso_transport η (asIso (sigmaComparison (shiftFunctor D n) Y))
  have hcone : ∀ (T : Triangle D), T ∈ distTriang D → P T.obj₁ → P T.obj₂ → P T.obj₃ := by
    intro T hT h₁ h₂ n
    let T' := (shiftFunctor (Triangle D) n).obj T
    letI : IsIso (η.app (op T'.obj₁)) := by simpa [T', Triangle.shiftFunctor, Triangle.mk] using h₁ n
    letI : IsIso (η.app (op T'.obj₂)) := by simpa [T', Triangle.shiftFunctor, Triangle.mk] using h₂ n
    letI : IsIso (η.app (op (T'.obj₁⟦(1 : ℤ)⟧))) := by
      simpa [T', Triangle.shiftFunctor, Triangle.mk] using hshift T.obj₁ n h₁ (1 : ℤ)
    letI : IsIso (η.app (op (T'.obj₂⟦(1 : ℤ)⟧))) := by
      simpa [T', Triangle.shiftFunctor, Triangle.mk] using hshift T.obj₂ n h₂ (1 : ℤ)
    simpa [T', Triangle.shiftFunctor, Triangle.mk] using homological_comparison_third η T' (Triangle.shift_distinguished T hT n)
  have hall (Y : D) : P Y := by
    let S' := shiftedGenerators (fun E : S ↦ E.1)
    letI : Small.{w} S' := by
      dsimp only [S', shiftedGenerators]
      infer_instance
    let hS' := shiftedGenerators_isSet_of_isSet S hS
    let hshift' := shiftedGenerators_inverse_shift (fun E : S ↦ E.1)
    let K := preadditiveYoneda.obj Y
    letI : K.rightOp.IsHomological := representable_rightOp_isHomological Y
    letI : ∀ I : Type w, PreservesLimitsOfShape (Discrete I) K :=
      representable_preservesProducts Y
    letI : ∀ E : S', Small.{w} (K.obj (op E.1)) :=
      fun E ↦ inferInstanceAs (Small.{w} (E.1 ⟶ Y))
    have hg : ∀ E : S', P E.1 := by
      rintro ⟨_, ⟨⟨E, n⟩, rfl⟩⟩
      apply hshift _ n
      intro m
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (hη E m)
    have ha := approximation_mem K S' P hg hiso hcoprod hcone
    letI := representable_approximation_isIso Y S' hS' hshift'
    exact hiso (asIso (approximationElement.{w} K S')) ha
  have hi (Y : D) : IsIso (η.app (op Y)) := by
    letI := hall Y 0
    exact comparison_iso_transport η ((shiftFunctorZero D ℤ).app Y)
  letI : ∀ Y : Dᵒᵖ, IsIso (η.app Y) := fun Y ↦ hi Y.unop
  exact NatIso.isIso_of_isIso_app η

/-- The representing isomorphism inverts only the specified comparison. -/
def representationIso (hS : BrownRepresentability.IsSet S) :
    preadditiveYoneda.obj (representationObject H S hsmall) ≅ H := by
  letI := representationComparison_isIso H S hsmall hS
  exact asIso (representationComparison H S hsmall)

/-- The Hom equivalence has the specified comparison as its forward map. -/
def representationHomEquiv (hS : BrownRepresentability.IsSet S) (Y : D) :
    (Y ⟶ representationObject H S hsmall) ≃ H.obj (op Y) :=
  ((representationIso H S hsmall hS).app (op Y)).addCommGroupIsoToAddEquiv.toEquiv

/-- Naturality of the explicit forward comparison. -/
theorem representationHomEquiv_comp (hS : BrownRepresentability.IsSet S)
    {Y Y' : D} (f : Y' ⟶ Y) (g : Y ⟶ representationObject H S hsmall) :
    representationHomEquiv H S hsmall hS Y' (f ≫ g) =
      H.map f.op (representationHomEquiv H S hsmall hS Y g) :=
  congrArg (fun k ↦ k g) ((representationComparison H S hsmall).naturality f.op)

end Representation

/-- Brown representability from a small Brown set and small generator-shift values. -/
@[stacks 0GYG "small-set representability criterion"]
theorem existsRepresentation
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) (hH : H.rightOp.IsHomological)
    [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H] [LocallySmall.{w} D]
    (S : Set D) [Small.{w} S] (hS : BrownRepresentability.IsSet S)
    (hsmall : ∀ (E : S) (n : ℤ), Small.{w} (H.obj (op (E.1⟦n⟧)))) :
    ∃ X : D, Nonempty (preadditiveYoneda.obj X ≅ H) := by
  letI := hH
  exact ⟨representationObject H S hsmall, ⟨representationIso H S hsmall hS⟩⟩

/-- Underlying type-valued representability with the same generator-shift value and Hom
smallness conditions as `existsRepresentation`. -/
@[stacks 0GYG "small-set underlying representability"]
theorem isRepresentable
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v}) (hH : H.rightOp.IsHomological)
    [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]
    [LocallySmall.{w} D]
    (S : Set D) [Small.{w} S] (hS : BrownRepresentability.IsSet S)
    (hsmall : ∀ (E : S) (n : ℤ), Small.{w} (H.obj (op (E.1⟦n⟧)))) :
    (H ⋙ forget AddCommGrpCat).IsRepresentable := by
  obtain ⟨X, ⟨comparison⟩⟩ := existsRepresentation H hH S hS hsmall
  exact Functor.IsRepresentable.mk'
    (Functor.isoWhiskerRight comparison (forget AddCommGrpCat))

end Criterion

section CompactCriterion

variable [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] [HasCoproducts.{v} D]

/-- Brown representability from a compact generating family indexed in the
coproduct universe. The object universe is independent of that index. -/
theorem ofCompactGeneration
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hD : ∃ (I : Type v) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (hH : H.rightOp.IsHomological)
    [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H] :
    ∃ X : D, Nonempty (preadditiveYoneda.obj X ≅ H) := by
  obtain ⟨I, E, hcompact, hgen⟩ := hD
  have hset := shiftedGenerators_isSet (D := D) (I := I) E hcompact hgen
  exact existsRepresentation.{v, v, u} H hH (shiftedGenerators E) hset
    (fun _ _ ↦ inferInstance)

/-- Type-valued representability under the small-coproduct compact-generation hypotheses. -/
theorem isRepresentable_ofCompactGeneration
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    (hD : ∃ (I : Type v) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (hH : H.rightOp.IsHomological)
    [∀ J : Type v, PreservesLimitsOfShape (Discrete J) H] :
    (H ⋙ forget AddCommGrpCat).IsRepresentable := by
  obtain ⟨I, E, hcompact, hgen⟩ := hD
  have hset := shiftedGenerators_isSet (D := D) (I := I) E hcompact hgen
  exact isRepresentable.{v, v, u} H hH (shiftedGenerators E) hset
    (fun _ _ ↦ inferInstance)

omit [HasCoproducts.{v} D] in
/-- Brown representability from a compact generating family when the coproduct
universe is supplied independently.  The family index is in the object
universe, while its `Small` witness, the source local smallness, and the
generator-shift functor values are all required explicitly in the chosen
coproduct universe. -/
theorem ofCompactGeneratingFamilyAt
    [HasCoproducts.{w} D] [LocallySmall.{w} D]
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    {I : Type u} [Small.{w} I] (E : I → D)
    (hcompact : ∀ i, IsCompactObject (E i))
    (hgen : IsGeneratingFamily E)
    (hH : H.rightOp.IsHomological)
    [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]
    (hsmall : ∀ (K : shiftedGenerators E) (n : ℤ),
      Small.{w} (H.obj (op (K.1⟦n⟧)))) :
    ∃ X : D, Nonempty (preadditiveYoneda.obj X ≅ H) := by
  exact existsRepresentation H hH (shiftedGenerators E)
    (shiftedGenerators_isSet E hcompact hgen) hsmall

omit [HasCoproducts.{v} D] in
/-- Type-valued companion of `ofCompactGeneratingFamilyAt`. -/
theorem isRepresentable_ofCompactGeneratingFamilyAt
    [HasCoproducts.{w} D] [LocallySmall.{w} D]
    (H : Dᵒᵖ ⥤ AddCommGrpCat.{v})
    {I : Type u} [Small.{w} I] (E : I → D)
    (hcompact : ∀ i, IsCompactObject (E i))
    (hgen : IsGeneratingFamily E)
    (hH : H.rightOp.IsHomological)
    [∀ J : Type w, PreservesLimitsOfShape (Discrete J) H]
    (hsmall : ∀ (K : shiftedGenerators E) (n : ℤ),
      Small.{w} (H.obj (op (K.1⟦n⟧)))) :
    (H ⋙ forget AddCommGrpCat).IsRepresentable := by
  obtain ⟨X, ⟨e⟩⟩ := ofCompactGeneratingFamilyAt H E hcompact hgen hH hsmall
  exact Functor.IsRepresentable.mk'
    (Functor.isoWhiskerRight e (forget AddCommGrpCat))

end CompactCriterion

end CategoryTheory.BrownRepresentability.SmallSet

namespace CategoryTheory.Functor.Brown.SmallSet

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']
  [_root_.CategoryTheory.IsTriangulated D]
  [_root_.CategoryTheory.IsTriangulated D'] [HasCoproducts.{w} D]

/-- The contravariant Hom functor resized to the source Hom universe. Its maps
are transported through the proved `Shrink.addEquiv`, with the same composition formula. -/
def homFunctorSmall (F : D ⥤ D') [LocallySmall.{v₁} D'] (Y : D') :
    Dᵒᵖ ⥤ AddCommGrpCat.{v₁} where
  obj U := AddCommGrpCat.of (Shrink.{v₁} (F.obj U.unop ⟶ Y))
  map {U V} f := AddCommGrpCat.ofHom
    ((Shrink.addEquiv.{v₁} (α := F.obj V.unop ⟶ Y)).symm.toAddMonoidHom.comp
      (((preadditiveYoneda.obj Y).map (F.map f.unop).op).hom.comp
        (Shrink.addEquiv.{v₁} (α := F.obj U.unop ⟶ Y)).toAddMonoidHom))
  map_id U := by
    apply AddCommGrpCat.ext
    intro a
    change (Shrink.addEquiv.{v₁} (α := F.obj U.unop ⟶ Y)).symm
      (F.map (𝟙 U.unop) ≫ (Shrink.addEquiv.{v₁} (α := F.obj U.unop ⟶ Y)) a) = a
    rw [F.map_id, Category.id_comp]
    exact AddEquiv.symm_apply_apply _ a
  map_comp {U V W} f g := by
    apply AddCommGrpCat.ext
    intro a
    change (Shrink.addEquiv.{v₁} (α := F.obj W.unop ⟶ Y)).symm
      (F.map (g.unop ≫ f.unop) ≫ (Shrink.addEquiv.{v₁} (α := F.obj U.unop ⟶ Y)) a) =
      (Shrink.addEquiv.{v₁} (α := F.obj W.unop ⟶ Y)).symm
        (F.map g.unop ≫ (Shrink.addEquiv.{v₁} (α := F.obj V.unop ⟶ Y))
          ((Shrink.addEquiv.{v₁} (α := F.obj V.unop ⟶ Y)).symm
            (F.map f.unop ≫ (Shrink.addEquiv.{v₁} (α := F.obj U.unop ⟶ Y)) a)))
    rw [F.map_comp, Category.assoc, AddEquiv.apply_symm_apply]

omit [HasZeroObject D] [HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D] [Pretriangulated D']
  [_root_.CategoryTheory.IsTriangulated D] [_root_.CategoryTheory.IsTriangulated D']
  [HasCoproducts.{w} D] in
/-- The resizing equivalence respects precomposition by the given functor. -/
theorem homFunctorSmall_equiv_map (F : D ⥤ D') [LocallySmall.{v₁} D'] (Y : D')
    {U V : Dᵒᵖ} (f : U ⟶ V) (a : (homFunctorSmall F Y).obj U) :
    (Shrink.addEquiv.{v₁} (α := F.obj V.unop ⟶ Y)) ((homFunctorSmall F Y).map f a) =
      F.map f.unop ≫ (Shrink.addEquiv.{v₁} (α := F.obj U.unop ⟶ Y)) a :=
  AddEquiv.apply_symm_apply _ _

omit [_root_.CategoryTheory.IsTriangulated D] [_root_.CategoryTheory.IsTriangulated D']
  [HasCoproducts.{w} D] in
set_option backward.isDefEq.respectTransparency false in
/-- Resizing the Hom groups preserves the homological exactness, by the actual
resizing equivalence on elements and the distinguished triangle obtained by applying `F`. -/
theorem homFunctorSmall_rightOp_isHomological (F : D ⥤ D') [LocallySmall.{v₁} D']
    [F.CommShift ℤ] [F.IsTriangulated] (Y : D') :
    (homFunctorSmall F Y).rightOp.IsHomological where
  map_zero U V := by
    apply Quiver.Hom.unop_inj
    apply AddCommGrpCat.ext
    intro a
    change (Shrink.addEquiv.{v₁} (α := F.obj U ⟶ Y)).symm
      (F.map (0 : U ⟶ V) ≫ (Shrink.addEquiv.{v₁} (α := F.obj V ⟶ Y)) a) = 0
    rw [F.map_zero, zero_comp, map_zero]
  exact T hT := by
    rw [← ShortComplex.exact_unop_iff]
    apply (ShortComplex.ab_exact_iff _).mpr
    intro a ha
    change (homFunctorSmall F Y).map T.mor₁.op a = 0 at ha
    have hz : F.map T.mor₁ ≫ (Shrink.addEquiv.{v₁} (α := F.obj T.obj₂ ⟶ Y)) a = 0 := by
      exact (homFunctorSmall_equiv_map F Y T.mor₁.op a).symm.trans
        ((congrArg (Shrink.addEquiv.{v₁} (α := F.obj T.obj₁ ⟶ Y)) ha).trans
          (map_zero _))
    obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff _).mp
      (preadditiveYoneda_map_distinguished _ (F.map_distinguished T hT) Y)
      ((Shrink.addEquiv.{v₁} (α := F.obj T.obj₂ ⟶ Y)) a) hz
    refine ⟨(Shrink.addEquiv.{v₁} (α := F.obj T.obj₃ ⟶ Y)).symm b, ?_⟩
    change (homFunctorSmall F Y).map T.mor₂.op _ = a
    apply (Shrink.addEquiv.{v₁} (α := F.obj T.obj₂ ⟶ Y)).injective
    rw [homFunctorSmall_equiv_map F Y T.mor₂.op, AddEquiv.apply_symm_apply]
    exact hb

set_option backward.isDefEq.respectTransparency false in
/-- The small and original Hom functors agree after lifting to a common universe.
The isomorphism uses precisely the resizing equivalence on each Hom group. -/
def homFunctorSmallUliftIso (F : D ⥤ D') [LocallySmall.{v₁} D'] (Y : D') :
    homFunctorSmall F Y ⋙ AddCommGrpCat.uliftFunctor.{v₂} ≅
      (F.op ⋙ preadditiveYoneda.obj Y) ⋙ AddCommGrpCat.uliftFunctor.{v₁} :=
  NatIso.ofComponents (fun U ↦
    ((AddEquiv.ulift.trans (Shrink.addEquiv.{v₁} (α := F.obj U.unop ⟶ Y))).trans
      AddEquiv.ulift.symm).toAddCommGrpIso)
    (by
      intro U V f
      apply AddCommGrpCat.ext
      intro a
      apply ULift.ext
      exact homFunctorSmall_equiv_map F Y f a.down)

omit [HasZeroObject D] [HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D] [Pretriangulated D']
  [_root_.CategoryTheory.IsTriangulated D] [_root_.CategoryTheory.IsTriangulated D']
  [HasCoproducts.{w} D] in
set_option backward.isDefEq.respectTransparency false in
/-- Product preservation of the resized Hom functor is reflected from the common
universe lift; hence it uses exactly the supplied coproduct universe. -/
theorem homFunctorSmall_preservesProducts (F : D ⥤ D') [LocallySmall.{v₁} D']
    [∀ I : Type w, PreservesColimitsOfShape (Discrete I) F] (Y : D') (I : Type w) :
    PreservesLimitsOfShape (Discrete I) (homFunctorSmall F Y) := by
  letI : PreservesColimitsOfShape (Discrete I)ᵒᵖ F :=
    preservesColimitsOfShape_of_equiv (Discrete.opposite I).symm F
  letI : PreservesLimitsOfShape (Discrete I) F.op := preservesLimitsOfShape_op (Discrete I) F
  letI : PreservesLimitsOfShape (Discrete I)
      (preadditiveYoneda.obj Y ⋙ forget AddCommGrpCat) := by
    change PreservesLimitsOfShape (Discrete I) (yoneda.obj Y)
    infer_instance
  letI : PreservesLimitsOfShape (Discrete I) (preadditiveYoneda.obj Y) :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (forget AddCommGrpCat)
  letI : PreservesLimitsOfShape (Discrete I)
      (homFunctorSmall F Y ⋙ AddCommGrpCat.uliftFunctor.{v₂}) :=
    preservesLimitsOfShape_of_natIso (homFunctorSmallUliftIso F Y).symm
  exact preservesLimitsOfShape_of_reflects_of_preserves _ AddCommGrpCat.uliftFunctor.{v₂}

section ExplicitAdjoint

variable (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F] [LocallySmall.{w} D]
  (S : Set D) [Small.{w} S]
  (hsmall : ∀ (E : S) (n : ℤ) (Y : D'), Small.{w} (F.obj (E.1⟦n⟧) ⟶ Y))

attribute [local instance] homFunctorSmall_rightOp_isHomological
  homFunctorSmall_preservesProducts

include hsmall in
theorem homFunctorSmall_valuesSmall (Y : D') (E : S) (n : ℤ) :
    Small.{w} ((homFunctorSmall F Y).obj (op (E.1⟦n⟧))) := by
  letI := hsmall E n Y
  exact small_of_injective (Shrink.addEquiv.{v₁} (α := F.obj (E.1⟦n⟧) ⟶ Y)).injective

/-- The right adjoint object is the small-index Brown telescope for the resized Hom functor. -/
def rightAdjointObjectOfSet (Y : D') : D :=
  BrownRepresentability.SmallSet.representationObject (homFunctorSmall F Y)
    S (homFunctorSmall_valuesSmall F S hsmall Y)

/-- The explicit Hom comparison, with inverse given by the proved telescope isomorphism. -/
def rightAdjointHomEquiv (hS : BrownRepresentability.IsSet S) (X : D) (Y : D') :
    (X ⟶ rightAdjointObjectOfSet F S hsmall Y) ≃ (F.obj X ⟶ Y) :=
  BrownRepresentability.SmallSet.representationHomEquiv (homFunctorSmall F Y)
    S (homFunctorSmall_valuesSmall F S hsmall Y) hS X |>.trans
      (Shrink.addEquiv.{v₁} (α := F.obj X ⟶ Y)).toEquiv

/-- Precomposition rule for the constructed comparison. -/
theorem rightAdjointHomEquiv_comp (hS : BrownRepresentability.IsSet S)
    {X X' : D} (Y : D') (f : X' ⟶ X) (g : X ⟶ rightAdjointObjectOfSet F S hsmall Y) :
    rightAdjointHomEquiv F S hsmall hS X' Y (f ≫ g) =
      F.map f ≫ rightAdjointHomEquiv F S hsmall hS X Y g :=
  by
    change (Shrink.addEquiv.{v₁} (α := F.obj X' ⟶ Y))
      (BrownRepresentability.SmallSet.representationHomEquiv (homFunctorSmall F Y)
        S (homFunctorSmall_valuesSmall F S hsmall Y) hS X' (f ≫ g)) = _
    rw [BrownRepresentability.SmallSet.representationHomEquiv_comp]
    exact homFunctorSmall_equiv_map F Y f.op _

theorem rightAdjointEquiv_natural (hS : BrownRepresentability.IsSet S)
    (X' X : D) (Y : D') (f : X' ⟶ X) (g : F.obj X ⟶ Y) :
    (rightAdjointHomEquiv F S hsmall hS X' Y).symm (F.map f ≫ g) =
      f ≫ (rightAdjointHomEquiv F S hsmall hS X Y).symm g := by
  apply (rightAdjointHomEquiv F S hsmall hS X' Y).injective
  rw [Equiv.apply_symm_apply, rightAdjointHomEquiv_comp, Equiv.apply_symm_apply]

/-- The actual right adjoint, with telescope objects and maps induced by Hom comparison. -/
def rightAdjointOfSet (hS : BrownRepresentability.IsSet S) : D' ⥤ D :=
  Adjunction.rightAdjointOfEquiv
    (fun X Y ↦ (rightAdjointHomEquiv F S hsmall hS X Y).symm)
    (rightAdjointEquiv_natural F S hsmall hS)

/-- The actual adjunction on the telescope-valued functor. -/
def adjunctionOfSet (hS : BrownRepresentability.IsSet S) : F ⊣ rightAdjointOfSet F S hsmall hS :=
  Adjunction.adjunctionOfEquivRight
    (fun X Y ↦ (rightAdjointHomEquiv F S hsmall hS X Y).symm)
    (rightAdjointEquiv_natural F S hsmall hS)

@[simp] theorem rightAdjointOfSet_obj (hS : BrownRepresentability.IsSet S) (Y : D') :
    (rightAdjointOfSet F S hsmall hS).obj Y = rightAdjointObjectOfSet F S hsmall Y := rfl

/-- The counit evaluates the telescope comparison on its identity. -/
@[simp] theorem adjunctionOfSet_counit_app (hS : BrownRepresentability.IsSet S) (Y : D') :
    (adjunctionOfSet F S hsmall hS).counit.app Y =
      rightAdjointHomEquiv F S hsmall hS _ Y (𝟙 _) := rfl

/-- The map is the unique inverse comparison applied to postcomposition with the counit. -/
theorem rightAdjointOfSet_map (hS : BrownRepresentability.IsSet S) {Y Z : D'} (f : Y ⟶ Z) :
    (rightAdjointOfSet F S hsmall hS).map f =
      (rightAdjointHomEquiv F S hsmall hS _ Z).symm
        (rightAdjointHomEquiv F S hsmall hS _ Y (𝟙 _) ≫ f) := rfl

end ExplicitAdjoint

/-- A triangulated functor preserving coproducts indexed in the universe of a small Brown set
is a left adjoint when the source is locally small there and morphisms from the images of
all integer shifts of the generators to each target object are small there. -/
@[stacks 0GYH "small-set left-adjoint criterion"]
theorem isLeftAdjoint
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    [LocallySmall.{w} D]
    (S : Set D) [Small.{w} S] (hS : BrownRepresentability.IsSet S)
    (hsmall : ∀ (E : S) (n : ℤ) (Y : D'),
      Small.{w} (F.obj (E.1⟦n⟧) ⟶ Y)) :
    F.IsLeftAdjoint := by
  exact (adjunctionOfSet F S hsmall hS).isLeftAdjoint

/-- Under the same generator-image and source Hom smallness conditions as `isLeftAdjoint`,
a triangulated functor preserving coproducts has a right adjoint with its canonical
triangulated shift comparison. -/
@[stacks 0GYH "small-set triangulated-right-adjoint criterion"]
theorem hasTriangulatedRightAdjoint
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    [LocallySmall.{w} D]
    (S : Set D) [Small.{w} S] (hS : BrownRepresentability.IsSet S)
    (hsmall : ∀ (E : S) (n : ℤ) (Y : D'),
      Small.{w} (F.obj (E.1⟦n⟧) ⟶ Y)) :
    ∃ (G : D' ⥤ D) (adj : F ⊣ G),
      G.IsTriangulatedWith (adj.rightAdjointCommShift ℤ) := by
  let adj := adjunctionOfSet F S hsmall hS
  refine ⟨rightAdjointOfSet F S hsmall hS, adj, ?_⟩
  letI := adj.rightAdjointCommShift ℤ
  letI := adj.commShift_of_leftAdjoint ℤ
  exact adj.isTriangulated_rightAdjoint

end CategoryTheory.Functor.Brown.SmallSet

namespace CategoryTheory.Functor.Brown.SmallSet

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  [HasZeroObject D] [HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
  [Preadditive D] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']
  [_root_.CategoryTheory.IsTriangulated D]
  [_root_.CategoryTheory.IsTriangulated D'] [HasCoproducts.{v₁} D]

/-- A compact generating family indexed in the coproduct universe satisfies
Brown's left-adjoint criterion. -/
theorem isLeftAdjoint_ofCompactGeneration
    (hD : ∃ (I : Type v₁) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F] :
    F.IsLeftAdjoint := by
  obtain ⟨I, E, hcompact, hgen⟩ := hD
  have hset := BrownRepresentability.SmallSet.shiftedGenerators_isSet
    (D := D) (I := I) E hcompact hgen
  exact isLeftAdjoint.{v₁, v₁, v₂, u₁, u₂} F
    (BrownRepresentability.SmallSet.shiftedGenerators E) hset
    (fun _ _ _ ↦ inferInstance)

/-- Existence and exactness of the right adjoint from a compact generating family
indexed in the coproduct universe. -/
theorem hasTriangulatedRightAdjoint_ofCompactGeneration
    (hD : ∃ (I : Type v₁) (E : I → D),
      (∀ i, IsCompactObject (E i)) ∧ IsGeneratingFamily E)
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type v₁, PreservesColimitsOfShape (Discrete J) F] :
    ∃ (G : D' ⥤ D) (adj : F ⊣ G),
      G.IsTriangulatedWith (adj.rightAdjointCommShift ℤ) := by
  obtain ⟨I, E, hcompact, hgen⟩ := hD
  have hset := BrownRepresentability.SmallSet.shiftedGenerators_isSet
    (D := D) (I := I) E hcompact hgen
  exact hasTriangulatedRightAdjoint.{v₁, v₁, v₂, u₁, u₂} F
    (BrownRepresentability.SmallSet.shiftedGenerators E) hset
    (fun _ _ _ ↦ inferInstance)

omit [HasCoproducts.{v₁} D] in
/-- Left-adjoint criterion for a compact generating family with an independent
coproduct universe.  The target Hom smallness is an explicit argument because
it need not follow from local smallness at the source universe. -/
theorem isLeftAdjoint_ofCompactGeneratingFamilyAt
    [HasCoproducts.{w} D] [LocallySmall.{w} D]
    {I : Type u₁} [Small.{w} I] (E : I → D)
    (hcompact : ∀ i, IsCompactObject (E i))
    (hgen : IsGeneratingFamily E)
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    (hsmall : ∀ (K : BrownRepresentability.SmallSet.shiftedGenerators E) (n : ℤ) (Y : D'),
      Small.{w} (F.obj (K.1⟦n⟧) ⟶ Y)) :
    F.IsLeftAdjoint := by
  have hset := BrownRepresentability.SmallSet.shiftedGenerators_isSet.{w, v₁, u₁, _}
    (D := D) (I := I) E hcompact hgen
  apply isLeftAdjoint F (BrownRepresentability.SmallSet.shiftedGenerators E) hset
  intro K n Y
  exact hsmall K n Y

omit [HasCoproducts.{v₁} D] in
/-- Right-adjoint companion of `isLeftAdjoint_ofCompactGeneratingFamilyAt`. -/
theorem hasTriangulatedRightAdjoint_ofCompactGeneratingFamilyAt
    [HasCoproducts.{w} D] [LocallySmall.{w} D]
    {I : Type u₁} [Small.{w} I] (E : I → D)
    (hcompact : ∀ i, IsCompactObject (E i))
    (hgen : IsGeneratingFamily E)
    (F : D ⥤ D') [LocallySmall.{v₁} D'] [F.CommShift ℤ] [F.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
    (hsmall : ∀ (K : BrownRepresentability.SmallSet.shiftedGenerators E) (n : ℤ) (Y : D'),
      Small.{w} (F.obj (K.1⟦n⟧) ⟶ Y)) :
    ∃ (G : D' ⥤ D) (adj : F ⊣ G),
      G.IsTriangulatedWith (adj.rightAdjointCommShift ℤ) := by
  have hset := BrownRepresentability.SmallSet.shiftedGenerators_isSet.{w, v₁, u₁, _}
    (D := D) (I := I) E hcompact hgen
  apply hasTriangulatedRightAdjoint F (BrownRepresentability.SmallSet.shiftedGenerators E) hset
  intro K n Y
  exact hsmall K n Y

end CategoryTheory.Functor.Brown.SmallSet
