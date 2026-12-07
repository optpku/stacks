module

public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.LocalHypercover
public import ReasLib.CategoryTheory.Sites.Simplicial.Augmented.Homology.LocalCech
import ReasLib.AlgebraicTopology.Cech.Nerve.Coskeletal
import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The coskeleton tower of a simplicial presheaf

For a simplicial object `K`, the object `cosk n (truncation n K)` is the
`n`-coskeletal approximation to `K`.  This file records the canonical map
between two consecutive approximations.  The map is obtained from the
counit of the `(truncation n) ⊣ (cosk n)` adjunction; in particular no
choice of a representative or of an inverse is involved.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.Augmented

open Opposite Limits
open scoped Simplicial

variable {C : Type u} [Category.{v} C]

namespace Coskeleton

set_option backward.isDefEq.respectTransparency false

section RelativeZero

set_option backward.defeqAttrib.useBackward true

variable (A : SimplicialObject.Augmented C)
variable [hwide : ∀ n : ℕ, HasWidePullback A.right
  (fun _ : Fin (n + 1) ↦ A.left.obj (op ⦋0⦌)) (fun _ ↦ A.zeroMap)]

/-- The relative zero layer of Stacks, Tag 01GE. Unlike `level A.left 0`,
its vertices have the same image in the specified augmentation target. -/
abbrev relativeZero : SimplicialObject.Augmented C :=
  @Arrow.augmentedCechNerve C _ (Arrow.mk A.zeroMap) (fun n ↦ hwide n)

/-- In degree `m`, the relative zero layer is the `(m+1)`-fold fibre product. -/
theorem relativeZero_obj (m : ℕ) :
    (relativeZero A).left.obj (op ⦋m⦌) =
      widePullback A.right (fun _ : Fin (m + 1) ↦ A.left.obj (op ⦋0⦌))
        (fun _ ↦ A.zeroMap) := rfl

/-- The augmentation of the relative zero layer is the common image of its vertices. -/
theorem relativeZero_hom_app (m : ℕ) :
    (relativeZero A).hom.app (op ⦋m⦌) =
      WidePullback.base (fun _ : Fin (m + 1) ↦ A.zeroMap) := rfl

/-- A single vertex identifies degree zero with the original degree-zero object.
Both directions are given by the wide-pullback universal property. -/
def relativeZeroZeroIso : (relativeZero A).left.obj (op ⦋0⦌) ≅ A.left.obj (op ⦋0⦌) where
  hom := WidePullback.π (fun _ : Fin 1 ↦ A.zeroMap) 0
  inv := WidePullback.lift (arrows := fun _ : Fin 1 ↦ A.zeroMap)
    A.zeroMap (fun _ ↦ 𝟙 _) (by simp)
  hom_inv_id := by
    apply WidePullback.hom_ext (arrows := fun _ : Fin 1 ↦ A.zeroMap)
    · intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      simp [Category.assoc, WidePullback.lift_π]
    · simp [Category.assoc, WidePullback.lift_base]
  inv_hom_id := by simp [WidePullback.lift_π]

/-- Under the degree-zero comparison, the augmentation is exactly `A.zeroMap`. -/
@[reassoc (attr := simp)]
theorem relativeZeroZeroIso_hom_zeroMap :
    (relativeZeroZeroIso A).hom ≫ A.zeroMap = (relativeZero A).zeroMap :=
  WidePullback.π_arrow _ 0

variable [HasPullback A.zeroMap A.zeroMap]

/-- Degree one is the actual pullback used by `A.oneMap`. The projection order
is the face-map order: first `δ 0` (vertex 1), then `δ 1` (vertex 0). -/
def relativeZeroOneIso :
    (relativeZero A).left.obj (op ⦋1⦌) ≅ pullback A.zeroMap A.zeroMap where
  hom := pullback.lift (WidePullback.π (fun _ : Fin 2 ↦ A.zeroMap) 1)
    (WidePullback.π (fun _ : Fin 2 ↦ A.zeroMap) 0)
    ((WidePullback.π_arrow _ 1).trans (WidePullback.π_arrow _ 0).symm)
  inv := WidePullback.lift (arrows := fun _ : Fin 2 ↦ A.zeroMap)
    (pullback.fst A.zeroMap A.zeroMap ≫ A.zeroMap)
    (fun i : Fin 2 ↦ if i = 0 then pullback.snd _ _ else pullback.fst _ _)
    (by intro i; fin_cases i <;> simp [pullback.condition])
  hom_inv_id := by
    apply WidePullback.hom_ext (arrows := fun _ : Fin 2 ↦ A.zeroMap)
    · intro i
      fin_cases i <;> simp [Category.assoc, WidePullback.lift_π]
    · simp [Category.assoc, WidePullback.lift_base]
  inv_hom_id := by
    apply pullback.hom_ext <;> simp [Category.assoc, WidePullback.lift_π]

@[reassoc (attr := simp)]
theorem relativeZeroOneIso_hom_fst :
    (relativeZeroOneIso A).hom ≫ pullback.fst A.zeroMap A.zeroMap =
      WidePullback.π (fun _ : Fin 2 ↦ A.zeroMap) 1 := by
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem relativeZeroOneIso_hom_snd :
    (relativeZeroOneIso A).hom ≫ pullback.snd A.zeroMap A.zeroMap =
      WidePullback.π (fun _ : Fin 2 ↦ A.zeroMap) 0 := by
  exact pullback.lift_snd _ _ _

/-- The first face of the Čech nerve is the first pullback projection. -/
theorem relativeZero_δ_zero :
    (relativeZero A).left.δ 0 ≫ (relativeZeroZeroIso A).hom =
      (relativeZeroOneIso A).hom ≫ pullback.fst A.zeroMap A.zeroMap := by
  simp [relativeZero, Arrow.augmentedCechNerve, relativeZeroZeroIso, Arrow.cechNerve,
    SimplicialObject.δ,
    WidePullback.lift_π, SimplexCategory.δ_zero_eq_const, Arrow.mk_hom]

/-- The second face of the Čech nerve is the second pullback projection. -/
theorem relativeZero_δ_one :
    (relativeZero A).left.δ 1 ≫ (relativeZeroZeroIso A).hom =
      (relativeZeroOneIso A).hom ≫ pullback.snd A.zeroMap A.zeroMap := by
  simp [relativeZero, Arrow.augmentedCechNerve, relativeZeroZeroIso, Arrow.cechNerve,
    SimplicialObject.δ,
    WidePullback.lift_π, SimplexCategory.δ_one_eq_const, Arrow.mk_hom]

end RelativeZero

/-- The relative zero layer is the very Čech object used by the local Čech
homology calculation, including its augmentation. No sheafification is needed. -/
def relativeZeroLocalCechIso (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) :
    relativeZero A ≅ SimplicialPresheaf.Homology.LocalCech.cech A.zeroMap :=
  Iso.refl _

section Comparison

set_option backward.defeqAttrib.useBackward true

/-- Free abelianization preserves local surjectivity: each formal sum
uses only finitely many generators and hence finitely many local lifts. -/
theorem freeAbelianMap_locallySurjective (J : GrothendieckTopology C)
    {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q) [Presheaf.IsLocallySurjective J f] :
    Presheaf.IsLocallySurjective J (FreeAbelianPresheaf.map f) := by
  constructor
  intro U z
  let q := FreeAbelianPresheaf.map f
  change Presheaf.imageSieve q z ∈ J U
  induction z using FreeAbelianGroup.induction_on with
  | zero =>
    apply J.superset_covering _ (J.top_mem U)
    intro V g _
    refine ⟨0, ?_⟩
    change FreeAbelianGroup.map (f.app (op V)) 0 = FreeAbelianGroup.map (Q.map g.op) 0
    simp only [map_zero]
  | of x =>
    apply J.superset_covering _ (Presheaf.imageSieve_mem J f x)
    rintro V g ⟨y, hy⟩
    refine ⟨FreeAbelianGroup.of y, ?_⟩
    change FreeAbelianGroup.map (f.app (op V)) _ = FreeAbelianGroup.map (Q.map g.op) _
    simp only [FreeAbelianGroup.map_of_apply, hy]
  | neg z hz =>
    apply J.superset_covering _ hz
    rintro V g ⟨y, hy⟩
    exact ⟨-y, by simpa only [map_neg, hy]⟩
  | add z t hz ht =>
    apply J.superset_covering _ (J.intersection_covering hz ht)
    rintro V g ⟨⟨y, hy⟩, ⟨y', hy'⟩⟩
    exact ⟨y + y', by simpa only [map_add, hy, hy']⟩

/-- The actual free abelian sheaf map of a locally surjective map is epi.
Cancellation uses the weak sheafification universal property and separatedness,
without any exactness or finite-limit preservation assertion. -/
theorem freeAbelianSheafMap_epi (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat.{w}]
    {P Q : Cᵒᵖ ⥤ Type w} (f : P ⟶ Q) [Presheaf.IsLocallySurjective J f] :
    Epi (J.freeAbelianSheafFunctor.map f) where
  left_cancellation {T} a b h := by
    let q := FreeAbelianPresheaf.map f
    letI := freeAbelianMap_locallySurjective J f
    let a' := toSheafify J (FreeAbelianPresheaf.obj Q) ≫ a.hom
    let b' := toSheafify J (FreeAbelianPresheaf.obj Q) ≫ b.hom
    have h' : q ≫ a' = q ≫ b' := by
      calc
        q ≫ a' = toSheafify J (FreeAbelianPresheaf.obj P) ≫
            (sheafifyMap J q ≫ a.hom) := by
          dsimp only [a']
          rw [← Category.assoc, toSheafify_naturality, Category.assoc]
        _ = toSheafify J (FreeAbelianPresheaf.obj P) ≫
            (sheafifyMap J q ≫ b.hom) := by
          exact congrArg (fun k => toSheafify J (FreeAbelianPresheaf.obj P) ≫ k.hom) h
        _ = q ≫ b' := by
          dsimp only [b']
          rw [← Category.assoc, ← toSheafify_naturality, Category.assoc]
    apply Sheaf.hom_ext
    apply sheafify_hom_ext J _ _ T.property
    change a' = b'
    let T' := (sheafCompose J (forget AddCommGrpCat.{w})).obj T
    apply (Functor.whiskeringRight Cᵒᵖ AddCommGrpCat (Type w)).obj
      (forget AddCommGrpCat) |>.map_injective
    ext U s
    apply (((isSheaf_iff_isSheaf_of_type J _).1 T'.property).isSeparated _
      (Presheaf.imageSieve_mem J q s)).ext
    rintro V i ⟨t, ht⟩
    change T.obj.map i.op (a'.app U s) = T.obj.map i.op (b'.app U s)
    have ha : a'.app (op V) ((FreeAbelianPresheaf.obj Q).map i.op s) =
        T.obj.map i.op (a'.app U s) := NatTrans.naturality_apply a' i.op s
    have hb : b'.app (op V) ((FreeAbelianPresheaf.obj Q).map i.op s) =
        T.obj.map i.op (b'.app U s) := NatTrans.naturality_apply b' i.op s
    rw [← ha, ← hb, ← ht]
    exact ConcreteCategory.congr_hom (congr_app h' (op V)) t

/-- Comparison below the first possibly noninvertible component, including
zeroth homology and the boundary degree `p + 1 = n`. At the incoming term
an epimorphism suffices; no coskeletal hypothesis is needed in this range.
This does not assert the all-degree comparison of Stacks, Tag 01GD. -/
theorem homologyMap_isIso_below {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) {L K : SimplicialObject C} (f : L ⟶ K) (n p : ℕ)
    (hiso : ∀ i, i < n → IsIso (f.app (op ⦋i⦌)))
    (hepi : Epi (F.map (f.app (op ⦋n⦌)))) (hp : p < n) :
    IsIso (HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex D).map
        (Functor.whiskerRight f F)) p) := by
  let φ := (AlgebraicTopology.alternatingFaceMapComplex D).map
    (Functor.whiskerRight f F)
  have hφ (j : ℕ) (hj : j < n) : IsIso (φ.f j) := by
    letI := hiso j hj
    change IsIso (F.map (f.app (op ⦋j⦌)))
    infer_instance
  have hprev : (ComplexShape.down ℕ).prev p = p + 1 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hnext : (ComplexShape.down ℕ).next p = p - 1 := by
    by_cases h : p = 0
    · subst p; simp
    · exact (ComplexShape.down ℕ).next_eq' (by change p - 1 + 1 = p; omega)
  let ψ := (HomologicalComplex.shortComplexFunctor' D (ComplexShape.down ℕ)
    (p + 1) p (p - 1)).map φ
  letI : Epi ψ.τ₁ := by
    change Epi (φ.f (p + 1))
    by_cases h : p + 1 = n
    · subst n; exact hepi
    · letI := hφ (p + 1) (by omega)
      infer_instance
  letI : IsIso ψ.τ₂ := hφ p hp
  letI : Mono ψ.τ₃ := by
    letI := hφ (p - 1) (by omega)
    change Mono (φ.f (p - 1))
    infer_instance
  letI : ShortComplex.QuasiIso ψ := ShortComplex.quasiIso_of_epi_of_isIso_of_mono ψ
  haveI : QuasiIsoAt φ p :=
    (quasiIsoAt_iff' φ (p + 1) p (p - 1) hprev hnext).mpr inferInstance
  exact inferInstance

/-- The below-critical-degree part of Tag 01GD for the specified natural
transformation and the actual free abelian sheaf alternating-face complex.
In particular this includes degree zero whenever `0 < n`. -/
theorem freeAbelianSheaf_homologyMap_isIso_below (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}]
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type w)} (f : L ⟶ K) (n p : ℕ)
    (hiso : ∀ i, i < n → IsIso (f.app (op ⦋i⦌)))
    (hsurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌))) (hp : p < n) :
    IsIso (HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex (Sheaf J AddCommGrpCat.{w})).map
        (Functor.whiskerRight f J.freeAbelianSheafFunctor)) p) := by
  letI := hsurj
  exact homologyMap_isIso_below J.freeAbelianSheafFunctor f n p hiso
    (freeAbelianSheafMap_epi J (f.app (op ⦋n⦌))) hp

/-- The complete coskeletal comparison of Stacks, Tag 01GD, for the actual
free abelian sheaf alternating-face-map complex.  The two coskeletal
hypotheses are essential: they supply the comparison in and above the
critical degree, including degree zero when `n = 0`. -/
theorem freeAbelianSheaf_homologyMap_isIso_coskeletal
    (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{max w v}]
    {L K : SimplicialObject (Cᵒᵖ ⥤ Type (max w v))}
    (f : L ⟶ K) (n p : ℕ)
    (hiso : ∀ i, i < n → IsIso (f.app (op ⦋i⦌)))
    (hsurj : Presheaf.IsLocallySurjective J (f.app (op ⦋n⦌)))
    (hL : L.IsCoskeletal n) (hK : K.IsCoskeletal n) :
    IsIso (HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex
        (Sheaf J AddCommGrpCat.{max w v})).map
        (Functor.whiskerRight f J.freeAbelianSheafFunctor)) p) := by
  exact SimplicialPresheaf.Homology.Comparison.ofCoskeletal J f n p
    hiso hsurj hL hK

end Comparison

variable
    [∀ (n : ℕ) (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
      (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F]

/-- The `n`-coskeletal approximation of a simplicial object. -/
abbrev level (K : SimplicialObject C) (n : ℕ) : SimplicialObject C :=
  (SimplicialObject.cosk n).obj K

/-- The map on `n`-truncations induced by the counit at the `(n+1)`-truncation of `K`.

The two occurrences of `truncationCompTrunc` only identify iterated truncation with
the direct truncation.  Thus this is a canonical map, rather than data selected from
an existence statement.
-/
noncomputable def truncationCounitMap (K : SimplicialObject C) (n : ℕ) :
    (SimplicialObject.truncation n).obj (level K (n + 1)) ⟶
      (SimplicialObject.truncation n).obj K := by
  let e := SimplicialObject.truncationCompTrunc (C := C)
    (n := n + 1) (m := n) (Nat.le_succ n)
  let c := (SimplicialObject.coskAdj (C := C) (n + 1)).counit.app
    ((SimplicialObject.truncation (n + 1)).obj K)
  exact e.hom.app (level K (n + 1)) ≫
      (SimplicialObject.Truncated.trunc C (n + 1) n).map c ≫
      e.hom.app K

/-- The canonical transition `Kⁿ⁺¹ ⟶ Kⁿ` in the coskeleton tower. -/
noncomputable def succToSelf (K : SimplicialObject C) (n : ℕ) :
    level K (n + 1) ⟶ level K n :=
  (SimplicialObject.coskAdj (C := C) n).homEquiv
    (level K (n + 1)) ((SimplicialObject.truncation n).obj K)
    (truncationCounitMap K n)

/-- The transition map is the adjunction transpose of the truncation counit map. -/
theorem succToSelf_transpose (K : SimplicialObject C) (n : ℕ) :
    (SimplicialObject.coskAdj (C := C) n).homEquiv
      (level K (n + 1)) ((SimplicialObject.truncation n).obj K)
      (truncationCounitMap K n) = succToSelf K n := rfl

/-- The defining counit equation for the transition. -/
theorem succToSelf_counit (K : SimplicialObject C) (n : ℕ)
    (q : (SimplexCategory.Truncated n)ᵒᵖ) :
    (succToSelf K n).app ((SimplexCategory.Truncated.inclusion n).op.obj q) ≫
        ((SimplicialObject.coskAdj n).counit.app
          ((SimplicialObject.truncation n).obj K)).app q =
      (truncationCounitMap K n).app q := by
  have h := ((SimplicialObject.coskAdj (C := C) n).homEquiv
    (level K (n + 1)) ((SimplicialObject.truncation n).obj K)).symm_apply_apply
      (truncationCounitMap K n)
  exact NatTrans.congr_app h q

/-- The tower maps commute with the canonical maps from `K`. -/
theorem unit_comp_succToSelf (K : SimplicialObject C) (n : ℕ) :
    (SimplicialObject.coskAdj (n + 1)).unit.app K ≫ succToSelf K n =
      (SimplicialObject.coskAdj n).unit.app K := by
  apply ((SimplicialObject.coskAdj n).homEquiv K
    ((SimplicialObject.truncation n).obj K)).symm.injective
  rw [Adjunction.homEquiv_symm_unit]
  apply NatTrans.ext
  funext q
  change (((SimplicialObject.coskAdj (n + 1)).unit.app K).app _ ≫
      (succToSelf K n).app _) ≫ _ = 𝟙 _
  rw [Category.assoc, succToSelf_counit]
  let q' := (SimplexCategory.Truncated.incl n (n + 1) (Nat.le_succ n)).op.obj q
  change ((SimplicialObject.coskAdj (n + 1)).unit.app K).app
      ((SimplexCategory.Truncated.inclusion (n + 1)).op.obj q') ≫
      (𝟙 _ ≫ ((SimplicialObject.coskAdj (n + 1)).counit.app
        ((SimplicialObject.truncation (n + 1)).obj K)).app q' ≫ 𝟙 _) = 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact NatTrans.congr_app
    ((SimplicialObject.coskAdj (n + 1)).left_triangle_components K) q'

section RelativeTransition

set_option backward.defeqAttrib.useBackward true

variable (A : SimplicialObject.Augmented C)

/-- The counit identifies every retained term of `K¹` with the corresponding term of `A`. -/
def oneCounit (m : ℕ) (hm : m ≤ 1) :
    (level A.left 1).obj (op ⦋m⦌) ⟶ A.left.obj (op ⦋m⦌) :=
  ((SimplicialObject.coskAdj 1).counit.app
    ((SimplicialObject.truncation 1).obj A.left)).app (op ⟨⦋m⦌, hm⟩)

/-- The degree-zero counit and the augmentation equalize the two faces of `K¹`. -/
theorem oneCounit_zeroMap_condition :
    (level A.left 1).δ 0 ≫ (oneCounit A 0 (by decide) ≫ A.zeroMap) =
      (level A.left 1).δ 1 ≫ (oneCounit A 0 (by decide) ≫ A.zeroMap) := by
  let ε := (SimplicialObject.coskAdj 1).counit.app
    ((SimplicialObject.truncation 1).obj A.left)
  have h (i : Fin 2) :
      (level A.left 1).δ i ≫ oneCounit A 0 (by decide) =
        oneCounit A 1 (by decide) ≫ A.left.δ i :=
    ε.naturality (SimplexCategory.Truncated.δ 1 i).op
  rw [← Category.assoc, h 0, Category.assoc, A.oneMap_condition,
    ← Category.assoc, ← h 1, Category.assoc]

/-- The absolute first coskeleton, augmented to the original target. The
augmentation is reconstructed from its specified degree-zero counit map. -/
def relativeOne : SimplicialObject.Augmented C :=
  Augmentation.toAugmented (Augmentation.ofZeroSimplex
    ⟨oneCounit A 0 (by decide) ≫ A.zeroMap, oneCounit_zeroMap_condition A⟩)

@[simp]
theorem relativeOne_zeroMap :
    (relativeOne A).zeroMap = oneCounit A 0 (by decide) ≫ A.zeroMap :=
  Augmentation.ofZeroSimplex.app_zero _

variable [hwide : ∀ n : ℕ, HasWidePullback A.right
  (fun _ : Fin (n + 1) ↦ A.left.obj (op ⦋0⦌)) (fun _ ↦ A.zeroMap)]

/-- The canonical augmented transition `K¹ ⟶ K⁰`. In each degree it lists all
vertices, mapped by the degree-zero counit, with their common augmentation. -/
def oneToRelativeZero : relativeOne A ⟶ relativeZero A where
  left :=
    { app := fun x ↦ WidePullback.lift
        (arrows := fun _ : Fin (x.unop.len + 1) ↦ A.zeroMap)
        ((relativeOne A).hom.app x)
        (fun i ↦ (level A.left 1).map (SimplexCategory.const _ x.unop i).op ≫
          oneCounit A 0 (by decide))
        (by
          intro i
          rw [Category.assoc, ← relativeOne_zeroMap]
          exact toOver_naturality (relativeOne A) _)
      naturality := by
        intro x y f
        dsimp only [relativeZero, Arrow.augmentedCechNerve]
        apply WidePullback.hom_ext
          (arrows := fun _ : Fin (y.unop.len + 1) ↦ A.zeroMap)
        · intro i
          simp only [Category.assoc, WidePullback.lift_π, Arrow.cechNerve_map,
            Arrow.mk_hom,
            ← (level A.left 1).map_comp_assoc]
          change (level A.left 1).map f ≫ _ = _
          rw [← Functor.map_comp_assoc]
          rfl
        · simp [relativeZero, Arrow.cechNerve, Category.assoc, WidePullback.lift_base,
            toOver_naturality] }
  right := 𝟙 _
  w := by
    apply NatTrans.ext
    funext x
    simp [relativeZero, Arrow.augmentedCechNerve, WidePullback.lift_base]

/-- The underlying natural transformation from the absolute first layer to the
relative zeroth layer. -/
abbrev firstToRelativeZero : level A.left 1 ⟶ (relativeZero A).left :=
  (oneToRelativeZero A).left

/-- The transition preserves the given augmentation. -/
theorem firstToRelativeZero_augmentation :
    firstToRelativeZero A ≫ (relativeZero A).hom = (relativeOne A).hom := by
  apply NatTrans.ext
  funext x
  have h := SimplicialObject.Augmented.w_app (oneToRelativeZero A) x
  change (firstToRelativeZero A).app x ≫ (relativeZero A).hom.app x =
    (relativeOne A).hom.app x ≫ 𝟙 A.right at h
  exact h.trans (Category.comp_id _)

/-- In degree zero, the transition is the counit comparison. -/
theorem firstToRelativeZero_zero :
    (firstToRelativeZero A).app (op ⦋0⦌) ≫ (relativeZeroZeroIso A).hom =
      oneCounit A 0 (by decide) := by
  simp [firstToRelativeZero, oneToRelativeZero, relativeZeroZeroIso,
    WidePullback.lift_π, SimplexCategory.const_eq_id]
  exact Category.id_comp _

variable [HasPullbacks C]

/-- In degree one, the transition is `A.oneMap`, after the degree-one counit
comparison. This is precisely the special first transition of Tag 01GE. -/
theorem firstToRelativeZero_one :
    (firstToRelativeZero A).app (op ⦋1⦌) ≫ (relativeZeroOneIso A).hom =
      oneCounit A 1 (by decide) ≫ A.oneMap := by
  let ε := (SimplicialObject.coskAdj 1).counit.app
    ((SimplicialObject.truncation 1).obj A.left)
  apply pullback.hom_ext
  · rw [Category.assoc, relativeZeroOneIso_hom_fst, Category.assoc, oneMap_fst]
    simp only [firstToRelativeZero, oneToRelativeZero, WidePullback.lift_π]
    rw [← SimplexCategory.δ_zero_eq_const]
    exact ε.naturality (SimplexCategory.Truncated.δ 1 (0 : Fin 2)).op
  · rw [Category.assoc, relativeZeroOneIso_hom_snd, Category.assoc, oneMap_snd]
    simp only [firstToRelativeZero, oneToRelativeZero, WidePullback.lift_π]
    rw [← SimplexCategory.δ_one_eq_const]
    exact ε.naturality (SimplexCategory.Truncated.δ 1 (1 : Fin 2)).op

end RelativeTransition

section Pointwise

variable [∀ (n : ℕ) (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
  (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]

/-- In the pointwise setting, the counit comparisons used in the degree-zero
and degree-one formulas for the relative transition are isomorphisms. -/
theorem oneCounit_isIso (A : SimplicialObject.Augmented C) (m : ℕ) (hm : m ≤ 1) :
    IsIso (oneCounit A m hm) := by
  dsimp only [oneCounit]
  infer_instance

/-- The unit of a pointwise coskeleton is invertible in every retained degree. -/
theorem unit_app_isIso (K : SimplicialObject C) (n m : ℕ) (hmn : m ≤ n) :
    IsIso (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋m⦌)) := by
  let q : (SimplexCategory.Truncated n)ᵒᵖ := op ⟨⦋m⦌, hmn⟩
  let ε := (SimplicialObject.coskAdj n).counit.app
    ((SimplicialObject.truncation n).obj K)
  have h := NatTrans.congr_app ((SimplicialObject.coskAdj n).left_triangle_components K) q
  change ((SimplicialObject.coskAdj n).unit.app K).app (op ⦋m⦌) ≫ ε.app q = 𝟙 _ at h
  haveI : IsIso (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋m⦌) ≫ ε.app q) := by
    rw [h]
    infer_instance
  exact (isIso_comp_right_iff _ (ε.app q)).mp inferInstance

/-- Fixed degrees are unchanged once a pointwise coskeleton retains that degree. -/
theorem lowDegree_isIso (K : SimplicialObject C) (n m : ℕ) (hmn : m ≤ n) :
    IsIso ((succToSelf K n).app (op ⦋m⦌)) := by
  letI := unit_app_isIso K n m hmn
  letI := unit_app_isIso K (n + 1) m (hmn.trans (Nat.le_succ n))
  have h := NatTrans.congr_app (unit_comp_succToSelf K n) (op ⦋m⦌)
  haveI : IsIso (((SimplicialObject.coskAdj (n + 1)).unit.app K).app (op ⦋m⦌) ≫
      (succToSelf K n).app (op ⦋m⦌)) := by
    rw [← NatTrans.comp_app, h]
    infer_instance
  exact (isIso_comp_left_iff
    (((SimplicialObject.coskAdj (n + 1)).unit.app K).app (op ⦋m⦌))
    ((succToSelf K n).app (op ⦋m⦌))).mp inferInstance

/-- Each actual tower layer is coskeletal at every higher level. -/
theorem level_isCoskeletal (K : SimplicialObject C) (n m : ℕ) (h : n ≤ m) :
    (level K n).IsCoskeletal m :=
  SimplicialObject.Truncated.cosk.isCoskeletal_of_le
    ((SimplicialObject.truncation n).obj K) h

/-- The canonical map from the original object computes any fixed homology
once the incoming boundary term is retained, including degree zero. -/
theorem unit_homologyMap_isIso_stable {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) (K : SimplicialObject C) (n p : ℕ) (hn : p + 1 ≤ n) :
    IsIso (HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex D).map
        (Functor.whiskerRight ((SimplicialObject.coskAdj n).unit.app K) F)) p) := by
  letI := unit_app_isIso K n n (le_refl n)
  exact homologyMap_isIso_below F _ n p
    (fun i hi ↦ unit_app_isIso K n i (by omega))
    (inferInstance : Epi (F.map
      (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n⦌)))) (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- After applying any functor to an abelian category, the transition induces an
isomorphism on homology in a fixed positive degree once its three terms are retained.
This is the finite-degree stability statement, not the comparison at the first
locally surjective component. -/
theorem stable_homologyMap_isIso {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) (K : SimplicialObject C) (n p : ℕ)
    (hp : 0 < p) (hn : p + 1 ≤ n) :
    IsIso (HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex D).map
        (Functor.whiskerRight (succToSelf K n) F)) p) := by
  let φ := (AlgebraicTopology.alternatingFaceMapComplex D).map
    (Functor.whiskerRight (succToSelf K n) F)
  have hφ (j : ℕ) (hj : j ≤ n) : IsIso (φ.f j) := by
    letI := lowDegree_isIso K n j hj
    change IsIso (F.map ((succToSelf K n).app (op ⦋j⦌)))
    infer_instance
  have hprev : (ComplexShape.down ℕ).prev p = p + 1 :=
    (ComplexShape.down ℕ).prev_eq' (by rfl)
  have hnext : (ComplexShape.down ℕ).next p = p - 1 :=
    (ComplexShape.down ℕ).next_eq' (by change p - 1 + 1 = p; omega)
  let f := (HomologicalComplex.shortComplexFunctor' D (ComplexShape.down ℕ)
    (p + 1) p (p - 1)).map φ
  letI : IsIso f.τ₁ := hφ (p + 1) hn
  letI : IsIso f.τ₂ := hφ p (by omega)
  letI : IsIso f.τ₃ := hφ (p - 1) (by omega)
  letI : IsIso f := ShortComplex.isIso_of_isIso f
  haveI : QuasiIsoAt φ p :=
    (quasiIsoAt_iff' φ (p + 1) p (p - 1) hprev hnext).mpr
      (inferInstance : ShortComplex.QuasiIso f)
  exact inferInstance

/-- Finite-degree stability including degree zero. The positive-degree branch
reuses `stable_homologyMap_isIso`; this needs no topology or hypercover. -/
theorem stable_homologyMap_isIso_including_zero {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) (K : SimplicialObject C) (n p : ℕ) (hn : p + 1 ≤ n) :
    IsIso (HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex D).map
        (Functor.whiskerRight (succToSelf K n) F)) p) := by
  by_cases hp : 0 < p
  · exact stable_homologyMap_isIso F K n p hp hn
  · letI := lowDegree_isIso K n n (le_refl n)
    exact homologyMap_isIso_below F _ n p
      (fun i hi ↦ lowDegree_isIso K n i (by omega))
      (inferInstance : Epi (F.map ((succToSelf K n).app (op ⦋n⦌)))) (by omega)

end Pointwise

/-- A matching map of a local hypercover is locally surjective at every positive level. -/
theorem matchingMap_locallySurjective
    {J : GrothendieckTopology C}
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}
    (hA : A.IsLocalHypercover J) (n : ℕ) :
    Presheaf.IsLocallySurjective J
      (SimplicialObject.matchingMap A.left (n + 1)) :=
  hA.higher n

omit [∀ (n : ℕ) (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
  (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F] in
/-- The actual transition has a locally surjective component in the first degree
not retained by its target. The unit-transition triangle identifies this component
with the hypercover matching map, after the canonical source comparison. -/
theorem succToSelf_locallySurjective
    {J : GrothendieckTopology C}
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}
    (hA : A.IsLocalHypercover J) (n : ℕ) :
    Presheaf.IsLocallySurjective J
      ((succToSelf A.left (n + 1)).app (op ⦋n + 2⦌)) := by
  letI : Presheaf.IsLocallySurjective J
      (((SimplicialObject.coskAdj (n + 1)).unit.app A.left).app (op ⦋n + 2⦌)) :=
    hA.higher n
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
    (NatTrans.congr_app (unit_comp_succToSelf A.left (n + 1)) (op ⦋n + 2⦌))

omit [∀ (n : ℕ) (F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ C),
  (SimplexCategory.Truncated.inclusion n).op.HasRightKanExtension F]

/-- The first relative transition is invertible in degree zero. -/
theorem firstToRelativeZero_zero_isIso
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) :
    IsIso ((firstToRelativeZero A).app (op ⦋0⦌)) := by
  letI := oneCounit_isIso A 0 (by decide)
  haveI : IsIso ((firstToRelativeZero A).app (op ⦋0⦌) ≫
      (relativeZeroZeroIso A).hom) := by
    rw [firstToRelativeZero_zero]
    infer_instance
  exact (isIso_comp_right_iff _ (relativeZeroZeroIso A).hom).mp inferInstance

/-- The first critical component uses the relative degree-one matching map,
not the absolute higher matching condition. -/
theorem firstToRelativeZero_locallySurjective
    {J : GrothendieckTopology C}
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)}
    (hA : A.IsLocalHypercover J) :
    Presheaf.IsLocallySurjective J
      ((firstToRelativeZero A).app (op ⦋1⦌)) := by
  letI := hA.one
  letI := oneCounit_isIso A 1 (by decide)
  apply (Presheaf.isLocallySurjective_comp_iff J _ (relativeZeroOneIso A).hom).mp
  rw [firstToRelativeZero_one]
  infer_instance

/-- Tag 01GD applied to the actual higher adjacent layers. This includes every
homology degree, with no finite-stability bound on `p`. -/
theorem succToSelf_homologyMap_isIso
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max w v}]
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))}
    (hA : A.IsLocalHypercover J) (n p : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex
        (Sheaf J AddCommGrpCat.{max w v})).map
        (Functor.whiskerRight (succToSelf A.left (n + 1))
          J.freeAbelianSheafFunctor)) p) := by
  exact freeAbelianSheaf_homologyMap_isIso_coskeletal J _ (n + 2) p
    (fun i hi ↦ lowDegree_isIso A.left (n + 1) i (by omega))
    (succToSelf_locallySurjective hA n)
    (level_isCoskeletal A.left (n + 2) (n + 2) (le_refl _))
    (level_isCoskeletal A.left (n + 1) (n + 2) (Nat.le_succ _))

/-- The separate first step of Tag 01GE, using `IsLocalHypercover.one` through
`firstToRelativeZero_locallySurjective`. Its target retains the augmentation. -/
theorem firstToRelativeZero_homologyMap_isIso
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max w v}]
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))}
    (hA : A.IsLocalHypercover J) (p : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((AlgebraicTopology.alternatingFaceMapComplex
        (Sheaf J AddCommGrpCat.{max w v})).map
        (Functor.whiskerRight (firstToRelativeZero A)
          J.freeAbelianSheafFunctor)) p) := by
  apply freeAbelianSheaf_homologyMap_isIso_coskeletal J _ 1 p
  · intro i hi
    have : i = 0 := by omega
    subst i
    exact firstToRelativeZero_zero_isIso A
  · exact firstToRelativeZero_locallySurjective hA
  · exact level_isCoskeletal A.left 1 1 (le_refl _)
  · exact Arrow.cechNerve.isCoskeletalOne (Arrow.mk A.zeroMap)

/-- Compose the actual tower transitions down to the relative zero layer.
The index `n` denotes the absolute layer `n + 1`. -/
def toRelativeZero (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) :
    (n : ℕ) → level A.left (n + 1) ⟶ (relativeZero A).left
  | 0 => firstToRelativeZero A
  | n + 1 => succToSelf A.left (n + 1) ≫ toRelativeZero A n

@[simp]
theorem toRelativeZero_zero (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) :
    toRelativeZero A 0 = firstToRelativeZero A := rfl

@[simp]
theorem toRelativeZero_succ (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) (n : ℕ) :
    toRelativeZero A (n + 1) = succToSelf A.left (n + 1) ≫ toRelativeZero A n := rfl

/-- The comparisons to the relative zero layer are compatible with the maps
from the original object, so fixed-degree stability uses the same comparison. -/
theorem unit_comp_toRelativeZero
    (A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type w)) (n : ℕ) :
    (SimplicialObject.coskAdj (n + 1)).unit.app A.left ≫ toRelativeZero A n =
      (SimplicialObject.coskAdj 1).unit.app A.left ≫ firstToRelativeZero A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [toRelativeZero_succ, ← Category.assoc, unit_comp_succToSelf]
    exact ih

/-- The canonical composite to the relative Čech layer induces the comparison;
callers supply no comparison isomorphism. Together with
`relativeZeroLocalCechIso` this connects the tower to the augmented Čech calculation. -/
theorem toRelativeZero_homologyMap_isIso
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max w v}]
    {A : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type (max w v))}
    (hA : A.IsLocalHypercover J) (n p : ℕ) :
    IsIso ((SimplicialPresheaf.Homology.functor J p).map (toRelativeZero A n)) := by
  induction n with
  | zero => exact firstToRelativeZero_homologyMap_isIso hA p
  | succ n ih =>
    letI := ih
    letI : IsIso ((SimplicialPresheaf.Homology.functor J p).map
        (succToSelf A.left (n + 1))) := succToSelf_homologyMap_isIso hA n p
    rw [toRelativeZero_succ, Functor.map_comp]
    infer_instance

end Coskeleton

end CategoryTheory.SimplicialObject.Augmented
