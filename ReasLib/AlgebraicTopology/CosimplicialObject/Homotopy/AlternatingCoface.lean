module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.DeltaOne.Comparison
public import ReasLib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import ReasLib.Algebra.Homology.Homotopy.Equiv
public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Opposite
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Alternating coface complexes and cosimplicial homotopy equivalences

This module records that the alternating coface map complex carries product-free cosimplicial
homotopy equivalences to chain homotopy equivalences. The proof uses the opposite simplicial
presentation and mathlib's chain-homotopy construction, without Dold--Kan assumptions.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable {U V : CosimplicialObject A} {a : U ⟶ V}

namespace DeltaOneHomotopy

namespace alternatingCoface

/-- The component family underlying the alternating-coface homotopy induced by a product-free
`Δ[1]`-homotopy. It is supported in bidegrees `(n + 1, n)` and uses the source sign convention
`(-1) ^ (i + 1)`. -/
@[stacks 01A0 "alternating-coface homotopy components"]
noncomputable def components {b : U ⟶ V} (H : DeltaOneHomotopy a b) (p q : ℕ) :
    U.obj (SimplexCategory.mk p) ⟶ V.obj (SimplexCategory.mk q) :=
  if hpq : q + 1 = p then
    eqToHom (congrArg (fun n : ℕ ↦ U.obj (SimplexCategory.mk n)) hpq).symm ≫
      ∑ i : Fin (q + 1), ((-1 : ℤ) ^ ((i : ℕ) + 1)) •
        (H.hom (SSet.stdSimplex.objMk₁ i.succ.castSucc) ≫ V.map (SimplexCategory.σ i))
  else 0

/-- The alternating-coface component family vanishes away from the relation of the cochain
complex shape. -/
@[stacks 01A0 "alternating-coface component support"]
theorem zero {b : U ⟶ V} (H : DeltaOneHomotopy a b) :
    ∀ p q, ¬(ComplexShape.up ℕ).Rel q p → components H p q = 0 := by
  intro p q hpq
  exact dif_neg hpq

set_option backward.isDefEq.respectTransparency false in
private lemma middleFace {b : U ⟶ V} (H : DeltaOneHomotopy a b) {n : ℕ} (j : Fin (n + 1)) :
    opposite.component H j.succ ≫ SimplicialObject.δ U.op j.castSucc.succ =
      opposite.component H j.castSucc ≫ SimplicialObject.δ U.op j.castSucc.succ := by
  apply Quiver.Hom.unop_inj
  change U.δ j.castSucc.succ ≫
    (H.hom (SSet.stdSimplex.objMk₁ j.succ.succ.castSucc) ≫ V.σ j.succ) =
    U.δ j.castSucc.succ ≫
    (H.hom (SSet.stdSimplex.objMk₁ j.castSucc.succ.castSucc) ≫ V.σ j.castSucc)
  have slide {n m : SimplexCategory} (f : n ⟶ m)
      (x : (Δ[1] : SSet).obj (op m)) :
      U.map f ≫ H.hom x = H.hom ((Δ[1] : SSet).map f.op x) ≫ V.map f :=
    (H.naturality f x).w
  simp only [CosimplicialObject.δ, ← Category.assoc, slide]
  simp only [Category.assoc]
  change H.hom ((Δ[1] : SSet).δ _ (SSet.stdSimplex.objMk₁ _)) ≫ _ =
    H.hom ((Δ[1] : SSet).δ _ (SSet.stdSimplex.objMk₁ _)) ≫ _
  rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by simp),
    SSet.stdSimplex.δ_objMk₁_of_le _ _ (by simp)]
  have hself : V.map (SimplexCategory.δ j.castSucc.succ) ≫ V.σ j.succ = 𝟙 _ := by
    simpa [CosimplicialObject.δ] using (V.δ_comp_σ_self (i := j.succ))
  have hsucc : V.map (SimplexCategory.δ j.castSucc.succ) ≫ V.σ j.castSucc = 𝟙 _ := by
    simpa [CosimplicialObject.δ] using (V.δ_comp_σ_succ (i := j.castSucc))
  rw [hself, hsucc]
  simp <;> congr 2 <;> rfl

private def dual {b : U ⟶ V} (H : DeltaOneHomotopy a b) :
    SimplicialObject.Homotopy (NatTrans.op a) (NatTrans.op b) where
  h i := opposite.component H i
  h_zero_comp_δ_zero := opposite.component.face.zero_comp H
  h_last_comp_δ_last := opposite.component.face.last_comp H
  h_succ_comp_δ_castSucc_of_lt := opposite.component.face.succ_comp_castSucc_of_lt H
  h_succ_comp_δ_castSucc_succ := middleFace H
  h_castSucc_comp_δ_succ_of_lt := opposite.component.face.castSucc_comp_succ_of_lt H
  h_comp_σ_castSucc_of_le := opposite.component.degeneracy.comp_castSucc_of_le H
  h_comp_σ_succ_of_lt := opposite.component.degeneracy.comp_succ_of_lt H

set_option backward.isDefEq.respectTransparency false in
private lemma dual_hom {b : U ⟶ V} (H : DeltaOneHomotopy a b) (n : ℕ) :
    ((dual H).toChainHomotopy.hom n (n + 1)).unop = components H (n + 1) n := by
  change (SimplicialObject.Homotopy.ToChainHomotopy.hom (dual H) n (n + 1)).unop = _
  rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
  simp [components, dual, opposite.component, pow_succ, Finset.sum_neg_distrib]

private lemma unop_d (X : CosimplicialObject A) (n : ℕ) :
    (((alternatingFaceMapComplex Aᵒᵖ).obj X.op).d (n + 1) n).unop =
      ((alternatingCofaceMapComplex A).obj X).d n (n + 1) := by
  rw [alternatingFaceMapComplex_obj_d]
  change (AlternatingFaceMapComplex.objD X.op n).unop =
    CochainComplex.of.d (fun k => X.obj (SimplexCategory.mk k))
      (AlternatingCofaceMapComplex.objD X) n (n + 1)
  rw [CochainComplex.of_d]
  exact (AlternatingCofaceMapComplex.d_eq_unop_d X n).symm

set_option backward.isDefEq.respectTransparency false in
private lemma unop_map {b : U ⟶ V} (n : ℕ) :
    (((alternatingFaceMapComplex Aᵒᵖ).map (NatTrans.op b)).f n).unop =
      ((alternatingCofaceMapComplex A).map b).f n := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The alternating-coface component family satisfies the cochain-homotopy equation. -/
@[stacks 01A0 "alternating-coface component equation"]
theorem comm {b : U ⟶ V} (H : DeltaOneHomotopy a b) :
    ∀ n, ((alternatingCofaceMapComplex A).map a).f n =
      dNext (C := (alternatingCofaceMapComplex A).obj U)
          (D := (alternatingCofaceMapComplex A).obj V) n (components H) +
        prevD (C := (alternatingCofaceMapComplex A).obj U)
          (D := (alternatingCofaceMapComplex A).obj V) n (components H) +
        ((alternatingCofaceMapComplex A).map b).f n := by
  intro n
  have h := (dual H).toChainHomotopy.comm n
  cases n with
  | zero =>
    rw [dNext_eq_zero _ _ (by simp),
      prevD_eq (j' := 1) (w := by simp), zero_add] at h
    rw [dNext_eq (i' := 1) (w := by simp),
      prevD_eq_zero _ _ (by simp), add_zero]
    have h' := congrArg Quiver.Hom.unop h
    simpa only [unop_add, unop_comp, dual_hom, unop_d, unop_map] using h'
  | succ n =>
    rw [dNext_eq (i' := n) (w := by simp),
      prevD_eq (j' := n + 2) (w := by simp)] at h
    rw [dNext_eq (i' := n + 2) (w := by simp),
      prevD_eq (j' := n) (w := by simp)]
    have h' := congrArg Quiver.Hom.unop h
    simp only [unop_add, unop_comp, dual_hom, unop_d, unop_map] at h'
    convert h' using 1 <;> first | rfl | abel

end alternatingCoface

/-- A product-free `Δ[1]`-homotopy induces a concrete homotopy between the corresponding maps
of alternating coface complexes. -/
@[stacks 01A0 "directed homotopy on alternating cochains"]
noncomputable def alternatingCoface {b : U ⟶ V} (H : DeltaOneHomotopy a b) :
    _root_.Homotopy
      ((alternatingCofaceMapComplex A).map a)
      ((alternatingCofaceMapComplex A).map b) where
  hom := alternatingCoface.components H
  zero := alternatingCoface.zero H
  comm := alternatingCoface.comm H

namespace alternatingCoface

/-- The degree-`(n + 1, n)` component of the alternating-coface homotopy is the alternating sum
of the product-free homotopy components followed by the codegeneracy maps of the target. -/
@[stacks 01A0 "alternating-coface homotopy component formula"]
theorem hom {b : U ⟶ V} (H : DeltaOneHomotopy a b) (n : ℕ) :
    H.alternatingCoface.hom (n + 1) n =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ ((i : ℕ) + 1)) •
        (H.hom (SSet.stdSimplex.objMk₁ i.succ.castSucc) ≫
          V.map (SimplexCategory.σ i)) := by
  simp [DeltaOneHomotopy.alternatingCoface, components]

/-- Every component of the alternating-coface homotopy outside bidegrees `(n + 1, n)` is zero. -/
@[simp, stacks 01A0 "alternating-coface homotopy component support"]
theorem hom_eq_zero {b : U ⟶ V} (H : DeltaOneHomotopy a b)
    (p q : ℕ) (hpq : q + 1 ≠ p) :
    H.alternatingCoface.hom p q = 0 := by
  exact dif_neg hpq

end alternatingCoface

end DeltaOneHomotopy

namespace homotopyRel.alternatingCoface

/-- The alternating-coface complex functor maps product-free cosimplicial homotopy into cochain
homotopy. -/
@[stacks 01A0 "alternating-coface functor maps homotopy relations"]
instance isMappedBy :
    HomRel.IsMappedBy (homotopyRel A) (alternatingCofaceMapComplex A)
      (homotopic A (ComplexShape.up ℕ)) where
  map_rel := by
    intro U V a b h
    change Relation.EqvGen DeltaOneHomotopy.directed a b at h
    induction h with
    | rel x y hxy =>
        obtain ⟨H⟩ := hxy
        exact ⟨H.alternatingCoface⟩
    | refl x => exact ⟨_root_.Homotopy.refl _⟩
    | symm x y hxy ih =>
        obtain ⟨H⟩ := ih
        exact ⟨H.symm⟩
    | trans x y z hxy hyz ihxy ihyz =>
        obtain ⟨H⟩ := ihxy
        obtain ⟨K⟩ := ihyz
        exact ⟨H.trans K⟩

end homotopyRel.alternatingCoface

/-- The alternating-coface complex functor preserves the full morphism property of product-free
cosimplicial homotopy equivalences. -/
@[stacks 0FKK "alternating-coface functor preserves homotopy equivalences"]
theorem homotopyEquivalences.alternatingCoface :
    homotopyEquivalences A ≤
      (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℕ)).inverseImage
        (alternatingCofaceMapComplex A) := by
  intro U V f hf
  obtain ⟨e, rfl⟩ := (HomRel.equivalences_iff (homotopyRel A) f).mp hf
  let e' := e.map (s := homotopic A (ComplexShape.up ℕ)) (alternatingCofaceMapComplex A)
  obtain ⟨h⟩ := e'.hom_inv_id
  obtain ⟨k⟩ := e'.inv_hom_id
  exact ⟨⟨e'.hom, e'.inv, h, k⟩, rfl⟩

namespace DeltaOneHomotopic

/-- Lemma 14.28.6 (1): product-free `Δ[1]`-homotopic morphisms of cosimplicial objects induce
the canonical chain-homotopy relation on alternating coface map complexes. -/
@[stacks 01A0 "homotopic maps on alternating cochains"]
theorem alternatingCoface
    {b : U ⟶ V} (h : DeltaOneHomotopic a b) :
    homotopic A (ComplexShape.up ℕ)
      ((alternatingCofaceMapComplex A).map a)
      ((alternatingCofaceMapComplex A).map b) := by
  exact HomRel.IsMappedBy.map_rel (r := homotopyRel A)
    (F := alternatingCofaceMapComplex A) (s := homotopic A (ComplexShape.up ℕ)) h

end DeltaOneHomotopic

namespace Homotopic

/-- Under an available `Δ[1]` cotensor, the alternating-coface functor also preserves the
cotensor-valued cosimplicial homotopy relation. The product-free theorem remains the core API. -/
@[stacks 01A0 "cotensor homotopy on alternating cochains"]
theorem alternatingCoface
    {b : U ⟶ V} [HasCotensor (Δ[1] : SSet.{0}) V] (h : Homotopic a b) :
    homotopic A (ComplexShape.up ℕ)
      ((alternatingCofaceMapComplex A).map a)
      ((alternatingCofaceMapComplex A).map b) := by
  change Relation.EqvGen DirectedHomotopy a b at h
  induction h with
  | rel x y hxy =>
      obtain ⟨H⟩ := hxy
      let K : DeltaOneHomotopy x y :=
        { hom := fun i ↦ H.app i
          zero_endpoint := H.zero_endpoint
          one_endpoint := H.one_endpoint
          naturality := by
            intro n₁ n₂ f i
            exact Functor.indexedProd.op.hom_naturality (Δ[1] : SSet.{0}) V H.hom f i }
      exact ⟨K.alternatingCoface⟩
  | refl x => exact ⟨_root_.Homotopy.refl _⟩
  | symm x y hxy ih =>
      obtain ⟨H⟩ := ih
      exact ⟨H.symm⟩
  | trans x y z hxy hyz ihxy ihyz =>
      obtain ⟨H⟩ := ihxy
      obtain ⟨K⟩ := ihyz
      exact ⟨H.trans K⟩

end Homotopic

namespace HomotopyEquiv

/-- The alternating-coface complex of a product-free cosimplicial homotopy equivalence,
retaining the image of its chosen inverse. -/
@[stacks 0FKK "structured alternating-coface homotopy equivalence"]
noncomputable def alternatingCoface (e : HomotopyEquiv U V) :
    HomRel.Equiv (homotopic A (ComplexShape.up ℕ))
      ((alternatingCofaceMapComplex A).obj U) ((alternatingCofaceMapComplex A).obj V) :=
  e.map (alternatingCofaceMapComplex A)

namespace alternatingCoface

/-- The forward map of the alternating-coface image is induced by the original forward
morphism. -/
@[simp, stacks 0FKK "alternating-coface homotopy-equivalence forward map"]
theorem hom (e : HomotopyEquiv U V) :
    e.alternatingCoface.hom = (alternatingCofaceMapComplex A).map e.hom := rfl

/-- The chosen inverse of the alternating-coface image is induced by the original chosen
inverse. -/
@[simp, stacks 0FKK "alternating-coface homotopy-equivalence inverse map"]
theorem inv (e : HomotopyEquiv U V) :
    e.alternatingCoface.inv = (alternatingCofaceMapComplex A).map e.inv := rfl

/-- The alternating coface map complex sends a product-free cosimplicial homotopy equivalence to
a chain homotopy equivalence. -/
@[stacks 0FKK "alternating cochains preserve homotopy equivalences"]
theorem isHomotopyEquivalence (e : HomotopyEquiv U V) :
    HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℕ)
      ((alternatingCofaceMapComplex A).map e.hom) := by
  exact homotopyEquivalences.alternatingCoface e.hom e.mem_equivalences

end alternatingCoface

end HomotopyEquiv

/-- Lemma 14.28.7 (1): if `a` is a product-free homotopy equivalence of cosimplicial objects,
then its induced map on alternating coface map complexes is a homotopy equivalence of cochain
complexes. -/
@[stacks 0FKK "alternating cochains preserve homotopy equivalences"]
theorem IsHomotopyEquivalence.alternatingCoface
    (ha : IsHomotopyEquivalence a) :
    HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℕ)
      ((alternatingCofaceMapComplex A).map a) := by
  exact homotopyEquivalences.alternatingCoface a ha

end CategoryTheory.CosimplicialObject
