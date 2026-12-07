module

public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Realization
public import ReasLib.AlgebraicTopology.SimplexCategory.HomCode
public import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generator presentations of monad resolutions

Typed simplex generator words evaluate to maps between positive endofunctor iterates. The three
degree-zero relations bundle raw unit and multiplication data into a Mathlib `Monad` and construct
the corresponding source-facing cosimplicial resolution.
-/

@[expose] public section

open CategoryTheory.CosimplicialObject
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace EndofunctorResolution

namespace cosimplicial

/-- Rewrite a simplex morphism between its canonical skeletal representatives. -/
@[stacks 0G5N "canonical covariant simplex morphism representative"]
def canonicalHom {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    SimplexCategory.mk Δ.len ⟶ SimplexCategory.mk Δ'.len :=
  eqToHom (SimplexCategory.mk_len Δ) ≫ θ ≫
    eqToHom (SimplexCategory.mk_len Δ').symm

/-- Evaluate a simplex generator code by inserting the specified unit-like and
multiplication-like transformations. -/
@[stacks 0G5N "cosimplicial generator-code evaluation"]
def evalCode {Y : C ⥤ C} (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y) :
    {m n : ℕ} → SimplexCategory.HomCode m n → (Y ⁺⦋m⦌ ⟶ Y ⁺⦋n⦌)
  | _, _, .id _ => 𝟙 _
  | _, _, .face i code => evalCode d s code ≫ IteratedEndofunctor.coface d _ i
  | _, _, .degeneracy i code =>
      IteratedEndofunctor.codegeneracy s _ i ≫ evalCode d s code

/-- Generator words representing the same simplex morphism have the same evaluation whenever
the unit-like and multiplication-like maps satisfy the monad identities. -/
@[stacks 0G5N "cosimplicial generator-code evaluation independence"]
theorem evalCode.eq_of_toHom_eq {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0)
    {m n : ℕ} (a b : SimplexCategory.HomCode m n)
    (h : a.toHom = b.toHom) :
    evalCode d s a = evalCode d s b := sorry

/-- The computational action of the iterated-endofunctor cosimplicial resolution on a simplex
morphism. -/
@[stacks 0G5N "iterated-endofunctor cosimplicial resolution map"]
noncomputable def map {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y) {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    Y ⁺⦋Δ.len⦌ ⟶ Y ⁺⦋Δ'.len⦌ :=
  evalCode d s
    (SimplexCategory.HomCode.ofHom Δ.len Δ'.len (canonicalHom θ))

/-- The canonical cosimplicial resolution map may be computed from any generator word
representing its skeletal simplex morphism. -/
@[stacks 0G5N "cosimplicial resolution map from any generator code"]
theorem map.eq_evalCode {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0)
    {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ')
    (code : SimplexCategory.HomCode Δ.len Δ'.len)
    (hcode : code.toHom = canonicalHom θ) :
    map d s θ = evalCode d s code := by
  unfold map
  apply evalCode.eq_of_toHom_eq d s hδσ₀ hδσ₁ hσσ
  rw [SimplexCategory.HomCode.ofHom.toHom]
  exact hcode.symm

/-- The canonical cosimplicial resolution map preserves identities. -/
@[stacks 0G5N "cosimplicial resolution map preserves identities"]
theorem map.id {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0)
    (Δ : SimplexCategory) :
    map d s (𝟙 Δ) = 𝟙 _ := by
  have hcan : canonicalHom (𝟙 Δ) = 𝟙 (SimplexCategory.mk Δ.len) := by
    simp [canonicalHom]
  have h := map.eq_evalCode d s hδσ₀ hδσ₁ hσσ (𝟙 Δ)
    (.id Δ.len) (by simpa [hcan])
  simpa [evalCode] using h

set_option backward.isDefEq.respectTransparency false in
/-- Move a final codegeneracy through a generator word, preserving both interpretations. -/
private theorem evalCode.comp_codegeneracy_exists {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    {m k : ℕ} (code : SimplexCategory.HomCode m k) :
    match k, code with
    | 0, _ => True
    | n + 1, code => ∀ i : Fin (n + 1), ∃ c : SimplexCategory.HomCode m n,
        c.toHom = code.toHom ≫ SimplexCategory.σ i ∧
        evalCode d s c = evalCode d s code ≫ IteratedEndofunctor.codegeneracy s n i := by
  induction code with
  | id k =>
      cases k with
      | zero => trivial
      | succ n =>
          intro i
          exact ⟨.degeneracy i (.id n), by simp [SimplexCategory.HomCode.toHom],
            by simp [evalCode]⟩
  | @face m n j code ih =>
      intro i
      by_cases h₀ : j = i.castSucc
      · exact ⟨code, by simp only [SimplexCategory.HomCode.toHom, h₀, Category.assoc,
            SimplexCategory.δ_comp_σ_self, Category.comp_id],
          by simp only [evalCode, h₀, Category.assoc,
            IteratedEndofunctor.codegeneracy.coface_comp_castSucc d s hδσ₀ hδσ₁,
            Category.comp_id]⟩
      by_cases h₁ : j = i.succ
      · exact ⟨code, by simp only [SimplexCategory.HomCode.toHom, h₁, Category.assoc,
            SimplexCategory.δ_comp_σ_succ, Category.comp_id],
          by simp only [evalCode, h₁, Category.assoc,
            IteratedEndofunctor.codegeneracy.coface_comp_succ d s hδσ₀ hδσ₁,
            Category.comp_id]⟩
      cases n with
      | zero =>
          exfalso
          have hj₀ : j.val ≠ i.val := by
            intro h
            exact h₀ (Fin.ext h)
          have hj₁ : j.val ≠ i.val + 1 := by
            intro h
            exact h₁ (Fin.ext h)
          have hi := i.isLt
          have hj := j.isLt
          omega
      | succ n =>
          by_cases hlt : j < i.castSucc
          · let i' : Fin (n + 1) := ⟨i.val - 1, by
              have := i.isLt
              have : j.val < i.val := hlt
              omega⟩
            let j' : Fin (n + 2) := ⟨j.val, by
              have := i.isLt
              have : j.val < i.val := hlt
              omega⟩
            have hi : i = i'.succ := by
              apply Fin.ext
              simp only [Fin.val_succ, i']
              have : j.val < i.val := hlt
              omega
            have hj : j = j'.castSucc := by apply Fin.ext; rfl
            have hji : j' ≤ i'.castSucc := by
              change j.val ≤ i.val - 1
              have : j.val < i.val := hlt
              omega
            obtain ⟨c, hc, he⟩ := ih i'
            refine ⟨.face j' c, ?_, ?_⟩
            · simp only [SimplexCategory.HomCode.toHom, hc, hi, hj, Category.assoc,
                SimplexCategory.δ_comp_σ_of_le hji]
            · simp only [evalCode, he, hi, hj, Category.assoc,
                IteratedEndofunctor.codegeneracy.coface_comp_of_le d s n hji]
          · have hgt : i.val + 1 < j.val := by
              have hj₀ : j.val ≠ i.val := by
                intro h
                exact h₀ (Fin.ext h)
              have hj₁ : j.val ≠ i.val + 1 := by
                intro h
                exact h₁ (Fin.ext h)
              have : ¬j.val < i.val := hlt
              omega
            let i' : Fin (n + 1) := ⟨i.val, by have := j.isLt; omega⟩
            let j' : Fin (n + 2) := ⟨j.val - 1, by have := j.isLt; omega⟩
            have hi : i = i'.castSucc := by apply Fin.ext; rfl
            have hj : j = j'.succ := by
              apply Fin.ext
              simp only [Fin.val_succ, j']
              omega
            have hji : i'.castSucc < j' := by
              change i.val < j.val - 1
              omega
            obtain ⟨c, hc, he⟩ := ih i'
            refine ⟨.face j' c, ?_, ?_⟩
            · simp only [SimplexCategory.HomCode.toHom, hc, hi, hj, Category.assoc,
                SimplexCategory.δ_comp_σ_of_gt hji]
            · simp only [evalCode, he, hi, hj, Category.assoc,
                IteratedEndofunctor.codegeneracy.coface_comp_of_gt d s n hji]
  | @degeneracy m k j code ih =>
      cases k with
      | zero => trivial
      | succ n =>
          intro i
          obtain ⟨c, hc, he⟩ := ih i
          exact ⟨.degeneracy j c,
            by simp [SimplexCategory.HomCode.toHom, hc, Category.assoc],
            by simp [evalCode, he, Category.assoc]⟩

/-- Generator words are closed under composition in both interpretations. -/
private theorem evalCode.comp_exists {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    {m n k : ℕ} (a : SimplexCategory.HomCode m n) (b : SimplexCategory.HomCode n k) :
    ∃ c : SimplexCategory.HomCode m k, c.toHom = a.toHom ≫ b.toHom ∧
      evalCode d s c = evalCode d s a ≫ evalCode d s b := by
  induction b generalizing m with
  | id n => exact ⟨a, by simp [SimplexCategory.HomCode.toHom], by simp [evalCode]⟩
  | face i b ih =>
      obtain ⟨c, hc, he⟩ := ih a
      exact ⟨.face i c, by simp [SimplexCategory.HomCode.toHom, hc, Category.assoc],
        by simp [evalCode, he, Category.assoc]⟩
  | degeneracy i b ih =>
      obtain ⟨c, hc, he⟩ := evalCode.comp_codegeneracy_exists d s hδσ₀ hδσ₁ a i
      obtain ⟨e, hec, hee⟩ := ih c
      exact ⟨e, by simp [hec, hc, SimplexCategory.HomCode.toHom, Category.assoc],
        by simp [hee, he, evalCode, Category.assoc]⟩

/-- The canonical cosimplicial resolution map preserves composition. -/
@[stacks 0G5N "cosimplicial resolution map preserves composition"]
theorem map.comp {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0)
    {Δ₀ Δ₁ Δ₂ : SimplexCategory} (θ₁ : Δ₀ ⟶ Δ₁) (θ₂ : Δ₁ ⟶ Δ₂) :
    map d s (θ₁ ≫ θ₂) = map d s θ₁ ≫ map d s θ₂ := by
  let a := SimplexCategory.HomCode.ofHom Δ₀.len Δ₁.len (canonicalHom θ₁)
  let b := SimplexCategory.HomCode.ofHom Δ₁.len Δ₂.len (canonicalHom θ₂)
  obtain ⟨c, hc, he⟩ := evalCode.comp_exists d s hδσ₀ hδσ₁ a b
  have hcode : c.toHom = canonicalHom (θ₁ ≫ θ₂) := by
    rw [hc]
    simp only [a, b, SimplexCategory.HomCode.ofHom.toHom]
    simp [canonicalHom]
  exact (map.eq_evalCode d s hδσ₀ hδσ₁ hσσ (θ₁ ≫ θ₂) c hcode).trans he

/-- The explicit cosimplicial object generated by unit-like and multiplication-like maps
satisfying the two unit laws and associativity. -/
@[stacks 0G5N "iterated-endofunctor cosimplicial resolution"]
noncomputable def resolution {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0) :
    CosimplicialObject (C ⥤ C) where
  obj Δ := Y ⁺⦋Δ.len⦌
  map θ := map d s θ
  map_id := map.id d s hδσ₀ hδσ₁ hσσ
  map_comp := map.comp d s hδσ₀ hδσ₁ hσσ

/-- The object field of the explicit cosimplicial resolution is the corresponding positive
iterate. -/
@[simp, stacks 0G5N "raw cosimplicial resolution object formula"]
theorem resolution.obj {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0)
    (Δ : SimplexCategory) :
    (resolution d s hδσ₀ hδσ₁ hσσ).obj Δ = Y ⁺⦋Δ.len⦌ := by
  rfl

/-- The map field of the explicit cosimplicial resolution is generator-code evaluation. -/
@[simp, stacks 0G5N "raw cosimplicial resolution map formula"]
theorem resolution.map {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0)
    {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    (resolution d s hδσ₀ hδσ₁ hσσ).map θ = map d s θ := by
  rfl

end cosimplicial

/-- A cosimplicial realization evaluates every simplex morphism by canonical generator-code
evaluation after transport along its degree identifications. -/
@[stacks 0G5N "cosimplicial realization map formula"]
theorem CosimplicialRealization.map.eq {Y : C ⥤ C} {d : 𝟭 C ⟶ Y} {s : Y ⋙ Y ⟶ Y}
    {U : CosimplicialObject (C ⥤ C)} (hU : CosimplicialRealization d s U)
    {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    (hU.objIso Δ.len).hom ≫ cosimplicial.map d s θ =
      U.map θ ≫ (hU.objIso Δ'.len).hom := by
  have heval {m n : ℕ} (code : SimplexCategory.HomCode m n) :
      (hU.objIso m).hom ≫ cosimplicial.evalCode d s code =
        U.map code.toHom ≫ (hU.objIso n).hom := by
    induction code with
    | id n => simp [cosimplicial.evalCode, SimplexCategory.HomCode.toHom]
    | face i code ih =>
        simp only [cosimplicial.evalCode, SimplexCategory.HomCode.toHom, U.map_comp,
          Category.assoc]
        rw [← Category.assoc, ih, Category.assoc, CosimplicialRealization.objIso.δ hU]
        rfl
    | degeneracy i code ih =>
        simp only [cosimplicial.evalCode, SimplexCategory.HomCode.toHom, U.map_comp,
          Category.assoc]
        rw [← Category.assoc, CosimplicialRealization.objIso.σ hU, Category.assoc, ih]
        rfl
  simpa only [cosimplicial.map, SimplexCategory.HomCode.ofHom.toHom,
    cosimplicial.canonicalHom, eqToHom_refl, Category.id_comp, Category.comp_id] using
    heval (SimplexCategory.HomCode.ofHom Δ.len Δ'.len (cosimplicial.canonicalHom θ))

/-- The explicit cosimplicial resolution realizes its positive-iterate formulas. -/
@[stacks 0G5N "explicit cosimplicial resolution realization"]
theorem cosimplicial.resolution.realization {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0) :
    CosimplicialRealization d s (cosimplicial.resolution d s hδσ₀ hδσ₁ hσσ) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro n i
    change 𝟙 _ ≫ IteratedEndofunctor.coface d n i =
      cosimplicial.map d s (SimplexCategory.δ i) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    have h := cosimplicial.map.eq_evalCode d s hδσ₀ hδσ₁ hσσ (SimplexCategory.δ i)
      (.face i (.id n)) (by simp [SimplexCategory.HomCode.toHom,
        cosimplicial.canonicalHom])
    simpa only [cosimplicial.evalCode, Category.id_comp] using h.symm
  · intro n i
    change 𝟙 _ ≫ IteratedEndofunctor.codegeneracy s n i =
      cosimplicial.map d s (SimplexCategory.σ i) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
    have h := cosimplicial.map.eq_evalCode d s hδσ₀ hδσ₁ hσσ (SimplexCategory.σ i)
      (.degeneracy i (.id n)) (by simp [SimplexCategory.HomCode.toHom,
        cosimplicial.canonicalHom])
    simpa only [cosimplicial.evalCode, Category.comp_id] using h.symm

/-- The objectwise associativity law extracted from multiplication generator identities. -/
@[stacks 0G5N "generator associativity in components"]
theorem generators.assoc.app {Y : C ⥤ C} (s : Y ⋙ Y ⟶ Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0) (X : C) :
    Y.map (s.app X) ≫ s.app X = s.app (Y.obj X) ≫ s.app X := by
  have h := NatTrans.congr_app hσσ X
  change Y.map (s.app X) ≫ s.app X =
    (𝟙 _ ≫ s.app (Y.obj X)) ≫ s.app X at h
  simpa only [Category.id_comp] using h

/-- The objectwise left unit law extracted from the second unit generator identity. -/
@[stacks 0G5N "generator left unit in components"]
theorem generators.left_unit.app {Y : C ⥤ C} (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y) (X : C) :
    d.app (Y.obj X) ≫ s.app X = 𝟙 (Y.obj X) := by
  have h := NatTrans.congr_app hδσ₁ X
  try dsimp [IteratedEndofunctor.coface, IteratedEndofunctor.codegeneracy,
    Fin.lastCases, Fin.reverseInduction, Fin.reverseInduction.go] at h
  try dsimp [IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp,
    Functor.id] at h ⊢
  simpa only [IteratedEndofunctor.coface.zero_one,
    IteratedEndofunctor.codegeneracy.zero, NatTrans.comp_app,
    NatTrans.id_app, Functor.whiskerLeft_app, Functor.rightUnitor_inv_app,
    Category.assoc, Category.id_comp, Category.comp_id] using h

/-- The objectwise right unit law extracted from the first unit generator identity. -/
@[stacks 0G5N "generator right unit in components"]
theorem generators.right_unit.app {Y : C ⥤ C} (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y) (X : C) :
    Y.map (d.app X) ≫ s.app X = 𝟙 (Y.obj X) := by
  have h := NatTrans.congr_app hδσ₀ X
  try dsimp [IteratedEndofunctor.coface, IteratedEndofunctor.codegeneracy,
    Fin.lastCases, Fin.reverseInduction, Fin.reverseInduction.go] at h
  try dsimp [IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp,
    Functor.id] at h ⊢
  simpa only [IteratedEndofunctor.coface.zero_zero,
    IteratedEndofunctor.codegeneracy.zero, NatTrans.comp_app,
    NatTrans.id_app, Functor.whiskerRight_app, Functor.leftUnitor_inv_app,
    Category.assoc, Category.id_comp, Category.comp_id] using h

/-- Turn raw unit and multiplication generators into the canonical Mathlib `Monad` owner. -/
@[stacks 0G5N "monad from iterated-endofunctor generators"]
def toMonad {Y : C ⥤ C} (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0) : Monad C where
  toFunctor := Y
  η := d
  μ := s
  assoc := generators.assoc.app s hσσ
  left_unit := generators.left_unit.app d s hδσ₁
  right_unit := generators.right_unit.app d s hδσ₀

namespace toMonad

variable {Y : C ⥤ C} (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
variable
  (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
    IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
  (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
    IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
  (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 =
    IteratedEndofunctor.codegeneracy s 1 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0)

/-- The endofunctor underlying the monad constructed from resolution generators. -/
@[simp, stacks 0G5N "underlying endofunctor of the generated monad"]
theorem coe :
    (EndofunctorResolution.toMonad d s hδσ₀ hδσ₁ hσσ : C ⥤ C) = Y := by
  rfl

/-- The unit of the monad constructed from resolution generators. -/
@[simp, stacks 0G5N "unit of the generated monad"]
theorem η : (EndofunctorResolution.toMonad d s hδσ₀ hδσ₁ hσσ).η = d := by
  rfl

/-- The multiplication of the monad constructed from resolution generators. -/
@[simp, stacks 0G5N "multiplication of the generated monad"]
theorem μ : (EndofunctorResolution.toMonad d s hδσ₀ hδσ₁ hσσ).μ = s := by
  rfl

end toMonad

namespace CosimplicialRealization

set_option backward.isDefEq.respectTransparency false in
/-- Cosimplicial realizations of fixed unit and multiplication formulas are unique. -/
@[stacks 0G5N "uniqueness of an iterated-endofunctor cosimplicial resolution"]
theorem existsUnique {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0) :
    ∃! U : CosimplicialObject (C ⥤ C), CosimplicialRealization d s U := by
  refine ⟨cosimplicial.resolution d s hδσ₀ hδσ₁ hσσ,
    cosimplicial.resolution.realization d s hδσ₀ hδσ₁ hσσ, ?_⟩
  intro U hU
  refine Functor.ext (fun Δ => hU.obj_eq Δ.len) ?_
  intro Δ Δ' θ
  apply (cancel_mono (eqToHom (hU.obj_eq Δ'.len))).mp
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    cosimplicial.resolution.map, objIso.hom_eqToHom] using (map.eq hU θ).symm

/-- Any realization of the iterated formulas is the explicit canonical resolution. -/
@[stacks 0G5N "identification with the canonical cosimplicial resolution"]
theorem eq_resolution {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0)
    {U : CosimplicialObject (C ⥤ C)} (hU : CosimplicialRealization d s U) :
    U = cosimplicial.resolution d s hδσ₀ hδσ₁ hσσ := by
  exact (existsUnique d s hδσ₀ hδσ₁ hσσ).unique hU
    (cosimplicial.resolution.realization d s hδσ₀ hδσ₁ hσσ)

end CosimplicialRealization

end EndofunctorResolution

end CategoryTheory
