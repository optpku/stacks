module

public import ReasLib.CategoryTheory.Adjunction.SimplicialResolution.Construction
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.LastExtraDegeneracy.Homotopy
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.ExtraDegeneracy

/-!
# Contracting simplicial resolutions from adjunctions

The triangle identities provide canonical sections after composing an adjunction resolution
with either adjoint. This leaf packages the two endpoint conventions as extra degeneracies,
together with their inverses and structured simplicial homotopy equivalences.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.SimplicialObject
open Opposite
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe uA uS vA vS

namespace CategoryTheory.Adjunction.SimplicialResolution

variable {A : Type uA} {S : Type uS} [Category.{vA} A] [Category.{vS} S]
variable {U : S ⥤ A} {V : A ⥤ S}

/-- The unit-induced section of the degree-zero augmentation after postcomposition by the right
adjoint. -/
@[stacks 08ND "postcomposed resolution zero-section"]
noncomputable def postcompose.zeroSection (adj : U ⊣ V) :
    V ⟶ (postcompose adj).left _⦋0⦌ :=
  V.rightUnitor.inv ≫ V.whiskerLeft adj.unit ≫ (V.associator U V).inv

/-- Objectwise, the postcomposed zero-section is the adjunction unit at the image under the right
adjoint. -/
@[simp, stacks 08ND "postcomposed resolution zero-section component"]
theorem postcompose.zeroSection.app (adj : U ⊣ V) (X : A) :
    (postcompose.zeroSection adj).app X = adj.unit.app (V.obj X) := by
  change (𝟙 (V.obj X) ≫ adj.unit.app (V.obj X) ≫ 𝟙 _) = _
  simp

/-- The postcomposed zero-section is a strict section of the degree-zero augmentation. -/
@[simp, stacks 08ND "postcomposed resolution zero-section law"]
theorem postcompose.zeroSection.comp_hom_app_zero (adj : U ⊣ V) :
    postcompose.zeroSection adj ≫ (postcompose adj).hom.app (op ⦋0⦌) = 𝟙 V := by
  ext X
  change (postcompose.zeroSection adj).app X ≫
      ((postcompose adj).hom.app (op ⦋0⦌)).app X = 𝟙 _
  rw [postcompose.zeroSection.app]
  change adj.unit.app (V.obj X) ≫
    ((((Functor.whiskeringRight A A S).obj V).map
      ((Comonad.simplicialResolution.augmentation adj.toComonad).app
        (op ⦋0⦌))).app X ≫
      𝟙 _) = _
  change adj.unit.app (V.obj X) ≫
    ((Functor.whiskerRight
      ((Comonad.simplicialResolution.augmentation adj.toComonad).app
        (op ⦋0⦌)) V).app X ≫
      𝟙 _) = _
  rw [augmentation.app_zero]
  rw [Functor.whiskerRight_app]
  change (adj.unit.app (V.obj X) ≫ V.map (adj.counit.app X) ≫
      𝟙 (V.obj X)) = 𝟙 (V.obj X)
  have htri : adj.unit.app (V.obj X) ≫ V.map (adj.counit.app X) =
      𝟙 (V.obj X) := by
    exact adj.right_triangle_components X
  calc
    (adj.unit.app (V.obj X) ≫ V.map (adj.counit.app X) ≫ 𝟙 (V.obj X)) =
        (adj.unit.app (V.obj X) ≫ V.map (adj.counit.app X)) ≫
          𝟙 (V.obj X) := by rw [Category.assoc]
    _ = 𝟙 (V.obj X) ≫ 𝟙 (V.obj X) := by rw [htri]; rfl
    _ = 𝟙 (V.obj X) := by simp

/-- The unit-induced section of the degree-zero augmentation after precomposition by the left
adjoint. -/
@[stacks 08ND "precomposed resolution zero-section"]
noncomputable def precompose.zeroSection (adj : U ⊣ V) :
    U ⟶ (precompose adj).left _⦋0⦌ :=
  U.leftUnitor.inv ≫ whiskerRight adj.unit U ≫ (U.associator V U).hom

/-- Objectwise, the precomposed zero-section is obtained by applying the left adjoint to the
adjunction unit. -/
@[simp, stacks 08ND "precomposed resolution zero-section component"]
theorem precompose.zeroSection.app (adj : U ⊣ V) (X : S) :
    (precompose.zeroSection adj).app X = U.map (adj.unit.app X) := by
  change (𝟙 (U.obj X) ≫ U.map (adj.unit.app X) ≫ 𝟙 _) = _
  simp

/-- The precomposed zero-section is a strict section of the degree-zero augmentation. -/
@[simp, stacks 08ND "precomposed resolution zero-section law"]
theorem precompose.zeroSection.comp_hom_app_zero (adj : U ⊣ V) :
    precompose.zeroSection adj ≫ (precompose adj).hom.app (op ⦋0⦌) = 𝟙 U := by
  ext X
  change (precompose.zeroSection adj).app X ≫
      ((precompose adj).hom.app (op ⦋0⦌)).app X = 𝟙 _
  rw [precompose.zeroSection.app]
  change U.map (adj.unit.app X) ≫
    ((((Functor.whiskeringLeft S A A).obj U).map
      ((Comonad.simplicialResolution.augmentation adj.toComonad).app
        (op ⦋0⦌))).app X ≫
      𝟙 _) = _
  change U.map (adj.unit.app X) ≫
    ((Functor.whiskerLeft U
      ((Comonad.simplicialResolution.augmentation adj.toComonad).app
        (op ⦋0⦌))).app X ≫
      𝟙 _) = _
  rw [augmentation.app_zero]
  rw [Functor.whiskerLeft_app]
  change (U.map (adj.unit.app X) ≫ adj.counit.app (U.obj X) ≫
      𝟙 (U.obj X)) = 𝟙 (U.obj X)
  have htri : U.map (adj.unit.app X) ≫ adj.counit.app (U.obj X) =
      𝟙 (U.obj X) := by
    exact adj.left_triangle_components X
  calc
    (U.map (adj.unit.app X) ≫ adj.counit.app (U.obj X) ≫ 𝟙 (U.obj X)) =
        (U.map (adj.unit.app X) ≫ adj.counit.app (U.obj X)) ≫
          𝟙 (U.obj X) := by rw [Category.assoc]
    _ = 𝟙 (U.obj X) ≫ 𝟙 (U.obj X) := by rw [htri]; rfl
    _ = 𝟙 (U.obj X) := by simp

/-- The last extra degeneracy in degree `n` of the postcomposed adjunction resolution inserts the
adjunction unit after the final copy of the right adjoint. -/
@[stacks 08ND "postcomposed adjunction-resolution last degeneracy"]
noncomputable def postcompose.lastDegeneracy (adj : U ⊣ V) (n : ℕ) :
    (postcompose adj).left _⦋n⦌ ⟶ (postcompose adj).left _⦋n + 1⦌ :=
  Functor.whiskerLeft (adj.toComonad.toFunctor ⁺⦋n⦌)
      (postcompose.zeroSection adj) ≫
    (Functor.associator (adj.toComonad.toFunctor ⁺⦋n⦌)
      adj.toComonad.toFunctor V).inv

/-- Objectwise, the last degeneracy is the unit at the right adjoint of the
corresponding positive iterate. -/
@[simp]
theorem postcompose.lastDegeneracy.app (adj : U ⊣ V) (n : ℕ) (X : A) :
    (postcompose.lastDegeneracy adj n).app X =
      adj.unit.app (V.obj ((adj.toComonad.toFunctor ⁺⦋n⦌).obj X)) := by
  change (postcompose.zeroSection adj).app
      ((adj.toComonad.toFunctor ⁺⦋n⦌).obj X) ≫ 𝟙 _ = _
  rw [postcompose.zeroSection.app]
  exact Category.comp_id _

/-- The first postcomposed last degeneracy followed by the zeroth face factors through the
augmentation and its unit-induced section. -/
@[stacks 08ND "initial relation for the postcomposed last degeneracy"]
theorem postcompose.lastDegeneracy.s₀_comp_δ₀ (adj : U ⊣ V) :
    postcompose.lastDegeneracy adj 0 ≫ (postcompose adj).left.δ 0 =
      (postcompose adj).hom.app (op ⦋0⦌) ≫ postcompose.zeroSection adj := by
  ext X
  change (postcompose.lastDegeneracy adj 0).app X ≫
      V.map ((adj.toComonad.simplicialResolution.δ 0).app X) =
    ((postcompose adj).hom.app (op ⦋0⦌)).app X ≫
      (postcompose.zeroSection adj).app X
  have hface : (adj.toComonad.simplicialResolution.δ (0 : Fin 2)).app X =
      U.map (V.map (adj.counit.app X)) := by
    rw [Comonad.simplicialResolution.face]
    change (IteratedEndofunctor.face adj.counit 0 (0 : Fin 1).castSucc).app X = _
    simp only [IteratedEndofunctor.face, Fin.lastCases_castSucc]
    change U.map (V.map (adj.counit.app X)) ≫ 𝟙 _ = _
    exact Category.comp_id _
  rw [hface, postcompose.lastDegeneracy.app, postcompose.zeroSection.app]
  change adj.unit.app (V.obj ((V ⋙ U).obj X)) ≫
      (U ⋙ V).map (V.map (adj.counit.app X)) =
    (V.map (((Comonad.simplicialResolution.augmentation adj.toComonad).app
      (op ⦋0⦌)).app X) ≫ 𝟙 _) ≫ adj.unit.app (V.obj X)
  rw [augmentation.app_zero]
  change _ = (V.map (adj.counit.app X) ≫ 𝟙 _) ≫ _
  rw [Category.comp_id]
  exact (adj.unit.naturality (V.map (adj.counit.app X))).symm

/-- Every postcomposed last degeneracy is a section of the final face. -/
@[stacks 08ND "final-face relation for the postcomposed last degeneracy"]
theorem postcompose.lastDegeneracy.s_comp_δ_last (adj : U ⊣ V) (n : ℕ) :
    postcompose.lastDegeneracy adj n ≫
        (postcompose adj).left.δ (Fin.last (n + 1)) =
      𝟙 _ := by
  ext X
  change (postcompose.lastDegeneracy adj n).app X ≫
      V.map ((adj.toComonad.simplicialResolution.δ (Fin.last (n + 1))).app X) = 𝟙 _
  rw [Comonad.simplicialResolution.face]
  have hface : (IteratedEndofunctor.face adj.toComonad.ε n (Fin.last (n + 1))).app X =
      adj.counit.app ((adj.toComonad.toFunctor ⁺⦋n⦌).obj X) := by
    cases n with
    | zero =>
        simp only [IteratedEndofunctor.face, Fin.lastCases_last]
        change adj.counit.app ((V ⋙ U).obj X) ≫ 𝟙 _ = _
        exact Category.comp_id _
    | succ n =>
        simp only [IteratedEndofunctor.face, Fin.lastCases_last]
        change adj.counit.app ((adj.toComonad.toFunctor ⁺⦋n + 1⦌).obj X) ≫ 𝟙 _ = _
        exact Category.comp_id _
  rw [hface, postcompose.lastDegeneracy.app]
  exact adj.right_triangle_components _

/-- Postcomposed last degeneracies commute with all nonfinal faces. -/
@[stacks 08ND "face relations for the postcomposed last degeneracy"]
theorem postcompose.lastDegeneracy.s_comp_δ (adj : U ⊣ V)
    (n : ℕ) (i : Fin (n + 2)) :
    postcompose.lastDegeneracy adj (n + 1) ≫
        (postcompose adj).left.δ i.castSucc =
      (postcompose adj).left.δ i ≫ postcompose.lastDegeneracy adj n := by
  ext X
  change (postcompose.lastDegeneracy adj (n + 1)).app X ≫
      V.map ((adj.toComonad.simplicialResolution.δ i.castSucc).app X) =
    V.map ((adj.toComonad.simplicialResolution.δ i).app X) ≫
      (postcompose.lastDegeneracy adj n).app X
  rw [Comonad.simplicialResolution.face, Comonad.simplicialResolution.face,
    postcompose.lastDegeneracy.app, postcompose.lastDegeneracy.app]
  simp only [IteratedEndofunctor.face, Fin.lastCases_castSucc,
    Functor.whiskerRight_app]
  exact (adj.unit.naturality
    (V.map ((IteratedEndofunctor.face adj.toComonad.ε n i).app X))).symm

/-- Postcomposed last degeneracies commute with the ordinary degeneracies. -/
@[stacks 08ND "degeneracy relations for the postcomposed last degeneracy"]
theorem postcompose.lastDegeneracy.s_comp_σ (adj : U ⊣ V)
    (n : ℕ) (i : Fin (n + 1)) :
    postcompose.lastDegeneracy adj n ≫ (postcompose adj).left.σ i.castSucc =
      (postcompose adj).left.σ i ≫
        postcompose.lastDegeneracy adj (n + 1) := by
  ext X
  change (postcompose.lastDegeneracy adj n).app X ≫
      V.map ((adj.toComonad.simplicialResolution.σ i.castSucc).app X) =
    V.map ((adj.toComonad.simplicialResolution.σ i).app X) ≫
      (postcompose.lastDegeneracy adj (n + 1)).app X
  rw [Comonad.simplicialResolution.degeneracy, Comonad.simplicialResolution.degeneracy,
    postcompose.lastDegeneracy.app, postcompose.lastDegeneracy.app]
  simp only [IteratedEndofunctor.degeneracy, Fin.lastCases_castSucc,
    Functor.whiskerRight_app]
  exact (adj.unit.naturality
    (V.map ((IteratedEndofunctor.degeneracy adj.toComonad.δ n i).app X))).symm

/-- Postcomposition by the right adjoint equips the canonical comonad resolution with the last
extra degeneracy induced by the adjunction unit. -/
@[stacks 08ND "last extra degeneracy on the postcomposed adjunction resolution"]
noncomputable def postcompose.lastExtraDegeneracy (adj : U ⊣ V) :
    SimplicialObject.Augmented.LastExtraDegeneracy (postcompose adj) where
  s' := postcompose.zeroSection adj
  s := postcompose.lastDegeneracy adj
  s'_comp_ε := postcompose.zeroSection.comp_hom_app_zero adj
  s₀_comp_δ₀ := postcompose.lastDegeneracy.s₀_comp_δ₀ adj
  s_comp_δ_last := postcompose.lastDegeneracy.s_comp_δ_last adj
  s_comp_δ := postcompose.lastDegeneracy.s_comp_δ adj
  s_comp_σ := postcompose.lastDegeneracy.s_comp_σ adj

/-- The section stored by the postcomposed last extra degeneracy is the unit-induced
zero-section. -/
@[simp, stacks 08ND "section of the postcomposed last extra degeneracy"]
theorem postcompose.lastExtraDegeneracy.s' (adj : U ⊣ V) :
    (postcompose.lastExtraDegeneracy adj).s' = postcompose.zeroSection adj := rfl

/-- The maps stored by the postcomposed last extra degeneracy are the explicit unit
insertions. -/
@[simp, stacks 08ND "maps of the postcomposed last extra degeneracy"]
theorem postcompose.lastExtraDegeneracy.s (adj : U ⊣ V) (n : ℕ) :
    (postcompose.lastExtraDegeneracy adj).s n =
      postcompose.lastDegeneracy adj n := rfl

/-- The extra degeneracy in degree `n` of the precomposed adjunction resolution inserts the
adjunction unit before the iterated comonad factors. -/
@[stacks 08ND "precomposed adjunction-resolution extra degeneracy"]
noncomputable def precompose.extraDegeneracyMap (adj : U ⊣ V) (n : ℕ) :
    (precompose adj).left _⦋n⦌ ⟶ (precompose adj).left _⦋n + 1⦌ :=
  Functor.whiskerRight (precompose.zeroSection adj)
      (adj.toComonad.toFunctor ⁺⦋n⦌) ≫
    (Functor.associator U adj.toComonad.toFunctor
      (adj.toComonad.toFunctor ⁺⦋n⦌)).hom ≫
    Functor.whiskerLeft U
      (IteratedEndofunctor.prependIso adj.toComonad.toFunctor n).hom

/-- Objectwise, the precomposed extra degeneracy is the split-counit construction on the
comparison coalgebra supplied by the adjunction. -/
@[simp, stacks 08ND "precomposed extra degeneracy as a split-counit construction"]
theorem precompose.extraDegeneracyMap.app (adj : U ⊣ V) (n : ℕ) (X : S) :
    (precompose.extraDegeneracyMap adj n).app X =
      Comonad.simplicialResolution.eval.splitCounit.degeneracy
        ((Comonad.comparison adj).obj X).counitSplitEpi n := by
  change (precompose.extraDegeneracyMap adj n).app X = _
  dsimp [precompose.extraDegeneracyMap]
  dsimp [Comonad.simplicialResolution.eval.splitCounit.degeneracy,
    Comonad.simplicialResolution.eval.splitCounit.iteratedSection,
    Comonad.Coalgebra.counitSplitEpi]
  simp only [Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, Category.comp_id]
  rw [precompose.zeroSection.app]
  change adj.toComonad.toFunctor ⁺⦋n⦌.map (U.map (adj.unit.app X)) ≫
      𝟙 _ ≫ (IteratedEndofunctor.prependIso adj.toComonad.toFunctor n).hom.app (U.obj X) =
    adj.toComonad.toFunctor ⁺⦋n⦌.map (U.map (adj.unit.app X)) ≫
      (IteratedEndofunctor.prependIso adj.toComonad.toFunctor n).hom.app (U.obj X)
  simp

/-- The first precomposed extra degeneracy followed by the last face factors through the
augmentation and its unit-induced section. -/
@[stacks 08ND "initial relation for the precomposed extra degeneracy"]
theorem precompose.extraDegeneracy.s₀_comp_δ₁ (adj : U ⊣ V) :
    precompose.extraDegeneracyMap adj 0 ≫ (precompose adj).left.δ 1 =
      (precompose adj).hom.app (op ⦋0⦌) ≫ precompose.zeroSection adj := by
  ext X
  change (precompose.extraDegeneracyMap adj 0).app X ≫
      ((precompose adj).left.δ 1).app X =
    ((precompose adj).hom.app (op ⦋0⦌)).app X ≫
      (precompose.zeroSection adj).app X
  rw [precompose.extraDegeneracyMap.app, precompose.zeroSection.app]
  have hδ : ((precompose adj).left.δ 1).app X =
      (((Comonad.simplicialResolution.eval adj.toComonad).obj (U.obj X)).left.δ
        (n := 0) 1) := by
    rfl
  have hhom : ((precompose adj).hom.app (op ⦋0⦌)).app X =
      (((Comonad.simplicialResolution.eval adj.toComonad).obj (U.obj X)).hom.app
        (op ⦋0⦌)) := by
    change (Functor.whiskerLeft U
        ((Comonad.simplicialResolution.augmentation adj.toComonad).app
          (op ⦋0⦌))).app X ≫ 𝟙 _ = _
    rw [Functor.whiskerLeft_app]
    rw [augmentation.app_zero]
    rw [Category.comp_id]
    change adj.counit.app (U.obj X) =
      ((Comonad.simplicialResolution.augmentation adj.toComonad).app
        (op ⦋0⦌)).app (U.obj X)
    exact congr_app (augmentation.app_zero adj).symm (U.obj X)
  rw [hδ, hhom]
  convert Comonad.simplicialResolution.eval.splitCounit.s₀_comp_δ₁
      ((Comonad.comparison adj).obj X).counitSplitEpi using 1 <;> rfl

/-- Every precomposed extra degeneracy is a section of the zeroth face. -/
@[stacks 08ND "zeroth-face relation for the precomposed extra degeneracy"]
theorem precompose.extraDegeneracy.s_comp_δ₀ (adj : U ⊣ V) (n : ℕ) :
    precompose.extraDegeneracyMap adj n ≫ (precompose adj).left.δ 0 = 𝟙 _ := by
  ext X
  change (precompose.extraDegeneracyMap adj n).app X ≫
      ((precompose adj).left.δ 0).app X = 𝟙 _
  rw [precompose.extraDegeneracyMap.app]
  exact Comonad.simplicialResolution.eval.splitCounit.s_comp_δ₀
    ((Comonad.comparison adj).obj X).counitSplitEpi n

/-- Precomposed extra degeneracies commute with the remaining faces. -/
@[stacks 08ND "face relations for the precomposed extra degeneracy"]
theorem precompose.extraDegeneracy.s_comp_δ (adj : U ⊣ V)
    (n : ℕ) (i : Fin (n + 2)) :
    precompose.extraDegeneracyMap adj (n + 1) ≫
        (precompose adj).left.δ i.succ =
      (precompose adj).left.δ i ≫ precompose.extraDegeneracyMap adj n := by
  ext X
  change (precompose.extraDegeneracyMap adj (n + 1)).app X ≫
      ((precompose adj).left.δ i.succ).app X =
    ((precompose adj).left.δ i).app X ≫
      (precompose.extraDegeneracyMap adj n).app X
  rw [precompose.extraDegeneracyMap.app, precompose.extraDegeneracyMap.app]
  exact Comonad.simplicialResolution.eval.splitCounit.s_comp_δ
    ((Comonad.comparison adj).obj X).counitSplitEpi n i

/-- Precomposed extra degeneracies commute with the ordinary degeneracies. -/
@[stacks 08ND "degeneracy relations for the precomposed extra degeneracy"]
theorem precompose.extraDegeneracy.s_comp_σ (adj : U ⊣ V)
    (n : ℕ) (i : Fin (n + 1)) :
    precompose.extraDegeneracyMap adj n ≫ (precompose adj).left.σ i.succ =
      (precompose adj).left.σ i ≫
        precompose.extraDegeneracyMap adj (n + 1) := by
  ext X
  change (precompose.extraDegeneracyMap adj n).app X ≫
      ((precompose adj).left.σ i.succ).app X =
    ((precompose adj).left.σ i).app X ≫
      (precompose.extraDegeneracyMap adj (n + 1)).app X
  rw [precompose.extraDegeneracyMap.app, precompose.extraDegeneracyMap.app]
  exact Comonad.simplicialResolution.eval.splitCounit.s_comp_σ
    ((Comonad.comparison adj).obj X).counitSplitEpi n i

/-- Precomposition by the left adjoint equips the canonical comonad resolution with the extra
degeneracy induced by the adjunction unit. -/
@[stacks 08ND "extra degeneracy on the precomposed adjunction resolution"]
noncomputable def precompose.extraDegeneracy (adj : U ⊣ V) :
    SimplicialObject.Augmented.ExtraDegeneracy (precompose adj) where
  s' := precompose.zeroSection adj
  s := precompose.extraDegeneracyMap adj
  s'_comp_ε := precompose.zeroSection.comp_hom_app_zero adj
  s₀_comp_δ₁ := precompose.extraDegeneracy.s₀_comp_δ₁ adj
  s_comp_δ₀ := precompose.extraDegeneracy.s_comp_δ₀ adj
  s_comp_δ := precompose.extraDegeneracy.s_comp_δ adj
  s_comp_σ := precompose.extraDegeneracy.s_comp_σ adj

/-- The section stored by the precomposed extra degeneracy is the unit-induced zero-section. -/
@[simp, stacks 08ND "section of the precomposed extra degeneracy"]
theorem precompose.extraDegeneracy.s' (adj : U ⊣ V) :
    (precompose.extraDegeneracy adj).s' = precompose.zeroSection adj := rfl

/-- The maps stored by the precomposed extra degeneracy are the explicit unit insertions. -/
@[simp, stacks 08ND "maps of the precomposed extra degeneracy"]
theorem precompose.extraDegeneracy.s (adj : U ⊣ V) (n : ℕ) :
    (precompose.extraDegeneracy adj).s n =
      precompose.extraDegeneracyMap adj n := rfl

/-- The simplicial inverse of the postcomposed augmentation induced by its zero-section. -/
@[stacks 08ND "postcomposed resolution inverse"]
noncomputable def postcompose.inverse (adj : U ⊣ V) :
    (const (A ⥤ S)).obj V ⟶ (postcompose adj).left :=
  (postcompose.lastExtraDegeneracy adj).section_

/-- In every simplicial degree, the postcomposed inverse is its zero-section followed by the
unique simplex operator from degree zero. -/
@[simp, stacks 08ND "postcomposed resolution inverse component"]
theorem postcompose.inverse.app (adj : U ⊣ V) (Δ : SimplexCategoryᵒᵖ) :
    (postcompose.inverse adj).app Δ =
      postcompose.zeroSection adj ≫
        (postcompose adj).left.map
          (SimplexCategory.isTerminalZero.from (unop Δ)).op := by
  exact SimplicialObject.Augmented.LastExtraDegeneracy.section_app
    (postcompose.lastExtraDegeneracy adj) Δ

/-- The degree-zero component of the postcomposed inverse is its defining zero-section. -/
@[simp, stacks 08ND "postcomposed resolution inverse in degree zero"]
theorem postcompose.inverse.app_zero (adj : U ⊣ V) :
    (postcompose.inverse adj).app (op ⦋0⦌) = postcompose.zeroSection adj := by
  exact SimplicialObject.Augmented.LastExtraDegeneracy.section_app_zero
    (postcompose.lastExtraDegeneracy adj)

/-- Evaluating a component of the postcomposed inverse gives the unit component followed by the
corresponding simplicial structure map. -/
@[simp, stacks 08ND "evaluated postcomposed resolution inverse component"]
theorem postcompose.inverse.app_app (adj : U ⊣ V)
    (Δ : SimplexCategoryᵒᵖ) (X : A) :
    ((postcompose.inverse adj).app Δ).app X =
      adj.unit.app (V.obj X) ≫
        ((postcompose adj).left.map
          (SimplexCategory.isTerminalZero.from (unop Δ)).op).app X := by
  rw [postcompose.inverse.app adj Δ]
  change (postcompose.zeroSection adj).app X ≫
    ((postcompose adj).left.map
      (SimplexCategory.isTerminalZero.from (unop Δ)).op).app X = _
  rw [postcompose.zeroSection.app]
  rfl

/-- The canonical postcomposed inverse is a strict right inverse to the augmentation. -/
@[simp, stacks 08ND "postcomposed resolution inverse law"]
theorem postcompose.inverse.comp_hom (adj : U ⊣ V) :
    postcompose.inverse adj ≫ (postcompose adj).hom =
      𝟙 ((const (A ⥤ S)).obj V) := by
  exact SimplicialObject.Augmented.LastExtraDegeneracy.section_comp_hom
    (postcompose.lastExtraDegeneracy adj)

/-- The simplicial inverse of the precomposed augmentation induced by its zero-section. -/
@[stacks 08ND "precomposed resolution inverse"]
noncomputable def precompose.inverse (adj : U ⊣ V) :
    (const (S ⥤ A)).obj U ⟶ (precompose adj).left :=
  (precompose.extraDegeneracy adj).section_

/-- In every simplicial degree, the precomposed inverse is its zero-section followed by the
unique simplex operator from degree zero. -/
@[simp, stacks 08ND "precomposed resolution inverse component"]
theorem precompose.inverse.app (adj : U ⊣ V) (Δ : SimplexCategoryᵒᵖ) :
    (precompose.inverse adj).app Δ =
      precompose.zeroSection adj ≫
        (precompose adj).left.map
          (SimplexCategory.isTerminalZero.from (unop Δ)).op := by
  change (precompose.extraDegeneracy adj).section_.app Δ = _
  rfl

/-- The degree-zero component of the precomposed inverse is its defining zero-section. -/
@[simp, stacks 08ND "precomposed resolution inverse in degree zero"]
theorem precompose.inverse.app_zero (adj : U ⊣ V) :
    (precompose.inverse adj).app (op ⦋0⦌) = precompose.zeroSection adj := by
  change (precompose.extraDegeneracy adj).section_.app (op ⦋0⦌) = _
  exact CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy.section_app_op_mk_zero
    (precompose.extraDegeneracy adj)

/-- Evaluating a component of the precomposed inverse applies the left adjoint to the unit and
then follows the corresponding simplicial structure map. -/
@[simp, stacks 08ND "evaluated precomposed resolution inverse component"]
theorem precompose.inverse.app_app (adj : U ⊣ V)
    (Δ : SimplexCategoryᵒᵖ) (X : S) :
    ((precompose.inverse adj).app Δ).app X =
      U.map (adj.unit.app X) ≫
        ((precompose adj).left.map
          (SimplexCategory.isTerminalZero.from (unop Δ)).op).app X := by
  rw [precompose.inverse.app adj Δ]
  change (precompose.zeroSection adj).app X ≫
    ((precompose adj).left.map
      (SimplexCategory.isTerminalZero.from (unop Δ)).op).app X = _
  rw [precompose.zeroSection.app]
  rfl

/-- The canonical precomposed inverse is a strict right inverse to the augmentation. -/
@[simp, stacks 08ND "precomposed resolution inverse law"]
theorem precompose.inverse.comp_hom (adj : U ⊣ V) :
    precompose.inverse adj ≫ (precompose adj).hom =
      𝟙 ((const (S ⥤ A)).obj U) := by
  exact SimplicialObject.Augmented.ExtraDegeneracy.section_comp_hom
    (precompose.extraDegeneracy adj)

/-- The augmentation followed by its unit-induced inverse is homotopic to the identity.  This is
the postcomposed specialization of the canonical pre/postcomposition interchange homotopy. -/
@[stacks 08ND "postcomposed resolution augmentation-section homotopy"]
theorem postcompose.hom_inv_id (adj : U ⊣ V) :
    Homotopic
      ((postcompose adj).hom ≫ postcompose.inverse adj)
      (𝟙 (postcompose adj).left) := by
  exact SimplicialObject.Augmented.LastExtraDegeneracy.simplicialHomotopyEquiv.hom_inv_id
    (postcompose.lastExtraDegeneracy adj)

/-- The unit-induced inverse followed by the augmentation is homotopic to the identity.  In fact,
the composite is already the strict identity by `postcompose.inverse.comp_hom`. -/
@[stacks 08ND "postcomposed resolution section-augmentation homotopy"]
theorem postcompose.inv_hom_id (adj : U ⊣ V) :
    Homotopic
      (postcompose.inverse adj ≫ (postcompose adj).hom)
      (𝟙 ((const (A ⥤ S)).obj V)) := by
  exact SimplicialObject.Augmented.LastExtraDegeneracy.simplicialHomotopyEquiv.inv_hom_id
    (postcompose.lastExtraDegeneracy adj)

/-- The postcomposed adjunction resolution with its canonical unit-induced homotopy inverse. -/
@[stacks 08ND "postcomposed resolution homotopy equivalence"]
noncomputable def postcompose.homotopyEquiv (adj : U ⊣ V) :
    HomotopyEquiv (postcompose adj).left ((const (A ⥤ S)).obj V) :=
  (postcompose.lastExtraDegeneracy adj).simplicialHomotopyEquiv

/-- The precomposed adjunction resolution with its canonical unit-induced homotopy inverse. -/
@[stacks 08ND "precomposed resolution homotopy equivalence"]
noncomputable def precompose.homotopyEquiv (adj : U ⊣ V) :
    HomotopyEquiv (precompose adj).left ((const (S ⥤ A)).obj U) :=
  (precompose.extraDegeneracy adj).simplicialHomotopyEquiv

/-- The forward map of the canonical postcomposed homotopy equivalence is the resolution
augmentation. -/
@[simp, stacks 08ND "forward map of the postcomposed resolution equivalence"]
theorem postcompose.homotopyEquiv.hom (adj : U ⊣ V) :
    (postcompose.homotopyEquiv adj).hom = (postcompose adj).hom := by
  exact SimplicialObject.Augmented.LastExtraDegeneracy.simplicialHomotopyEquiv.hom
    (postcompose.lastExtraDegeneracy adj)

/-- The inverse map of the canonical postcomposed homotopy equivalence is induced by the
adjunction unit. -/
@[simp, stacks 08ND "inverse map of the postcomposed resolution equivalence"]
theorem postcompose.homotopyEquiv.inv (adj : U ⊣ V) :
    (postcompose.homotopyEquiv adj).inv = postcompose.inverse adj := by
  exact SimplicialObject.Augmented.LastExtraDegeneracy.simplicialHomotopyEquiv.inv
    (postcompose.lastExtraDegeneracy adj)

/-- The forward map of the canonical precomposed homotopy equivalence is the resolution
augmentation. -/
@[simp, stacks 08ND "forward map of the precomposed resolution equivalence"]
theorem precompose.homotopyEquiv.hom (adj : U ⊣ V) :
    (precompose.homotopyEquiv adj).hom = (precompose adj).hom := by
  exact SimplicialObject.Augmented.ExtraDegeneracy.simplicialHomotopyEquiv.hom
    (precompose.extraDegeneracy adj)

/-- The inverse map of the canonical precomposed homotopy equivalence is induced by the
adjunction unit. -/
@[simp, stacks 08ND "inverse map of the precomposed resolution equivalence"]
theorem precompose.homotopyEquiv.inv (adj : U ⊣ V) :
    (precompose.homotopyEquiv adj).inv = precompose.inverse adj := by
  exact SimplicialObject.Augmented.ExtraDegeneracy.simplicialHomotopyEquiv.inv
    (precompose.extraDegeneracy adj)

/-- The precomposed augmentation followed by its unit-induced inverse is homotopic to the
identity. -/
@[stacks 08ND "precomposed resolution augmentation-section homotopy"]
theorem precompose.hom_inv_id (adj : U ⊣ V) :
    Homotopic
      ((precompose adj).hom ≫ precompose.inverse adj)
      (𝟙 (precompose adj).left) := by
  simpa [precompose.inverse] using
    SimplicialObject.Homotopic.of_homotopy (precompose.extraDegeneracy adj).homotopy

/-- The unit-induced inverse followed by the precomposed augmentation is homotopic to the
identity. In fact, this composite is strict by `precompose.inverse.comp_hom`. -/
@[stacks 08ND "precomposed resolution section-augmentation homotopy"]
theorem precompose.inv_hom_id (adj : U ⊣ V) :
    Homotopic
      (precompose.inverse adj ≫ (precompose adj).hom)
      (𝟙 ((const (S ⥤ A)).obj U)) := by
  exact SimplicialObject.Homotopic.of_eq (precompose.inverse.comp_hom adj)

/-- Postcomposing the adjunction resolution by the right adjoint makes its augmentation a
simplicial homotopy equivalence. -/
@[stacks 08ND "postcomposed augmentation is a homotopy equivalence"]
theorem postcompose.isHomotopyEquivalence (adj : U ⊣ V) :
    IsHomotopyEquivalence (postcompose adj).hom := by
  exact SimplicialObject.Augmented.LastExtraDegeneracy.isHomotopyEquivalence
    (postcompose.lastExtraDegeneracy adj)

/-- Precomposing the adjunction resolution by the left adjoint makes its augmentation a
simplicial homotopy equivalence. -/
@[stacks 08ND "precomposed augmentation is a homotopy equivalence"]
theorem precompose.isHomotopyEquivalence (adj : U ⊣ V) :
    IsHomotopyEquivalence (precompose adj).hom := by
  exact SimplicialObject.Augmented.ExtraDegeneracy.isHomotopyEquivalence
    (precompose.extraDegeneracy adj)

end CategoryTheory.Adjunction.SimplicialResolution
