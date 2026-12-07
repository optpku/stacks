module

public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Realization
public import ReasLib.AlgebraicTopology.SimplexCategory.HomCode
public import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generator presentations of comonad resolutions

Typed simplex generator words evaluate to maps between positive endofunctor iterates. The three
degree-zero relations bundle raw counit and comultiplication data into a Mathlib `Comonad` and
construct the corresponding source-facing simplicial resolution.
-/

@[expose] public section

open Opposite
open CategoryTheory.SimplicialObject
open CategoryTheory.SimplicialObject.Augmentation
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u v' u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace EndofunctorResolution

namespace simplicial

/-- Evaluate a simplex generator code by inserting the specified counit-like and
comultiplication-like transformations. -/
@[stacks 0G5N "generator-code evaluation"]
def evalCode {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y) :
    {m n : ℕ} → SimplexCategory.HomCode m n → (Y ⁺⦋n⦌ ⟶ Y ⁺⦋m⦌)
  | _, _, .id _ => 𝟙 _
  | _, _, .face i code => IteratedEndofunctor.face d _ i ≫ evalCode d s code
  | _, _, .degeneracy i code => evalCode d s code ≫ IteratedEndofunctor.degeneracy s _ i

/-- Generator words representing the same simplex morphism have the same evaluation whenever
the counit-like and comultiplication-like maps satisfy the comonad identities. -/
@[stacks 0G5N "generator-code evaluation independence"]
theorem evalCode.eq_of_toHom_eq {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫
        IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫
        IteratedEndofunctor.degeneracy s 1 1)
    {m n : ℕ} (a b : SimplexCategory.HomCode m n)
    (h : a.toHom = b.toHom) :
    evalCode d s a = evalCode d s b := sorry

/-- The computational action of the iterated-endofunctor resolution on a simplex morphism.
The chosen code is proof-independent; `map.eq_evalCode` gives semantic independence from the
chosen representation under the comonad identities. -/
@[stacks 0G5N "iterated-endofunctor resolution map"]
noncomputable def map {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y) {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') :
    Y ⁺⦋Δ.unop.len⦌ ⟶ Y ⁺⦋Δ'.unop.len⦌ :=
  evalCode d s
    (SimplexCategory.HomCode.ofHom Δ'.unop.len Δ.unop.len
      (SimplexCategory.canonicalHom θ))

/-- The canonical resolution map may be computed from any generator word representing the
canonical skeletal form of the simplex morphism. -/
@[stacks 0G5N "resolution map from any generator code"]
theorem map.eq_evalCode {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫
        IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫
        IteratedEndofunctor.degeneracy s 1 1)
    {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ')
    (code : SimplexCategory.HomCode Δ'.unop.len Δ.unop.len)
    (hcode : code.toHom = SimplexCategory.canonicalHom θ) :
    map d s θ = evalCode d s code := by
  unfold map
  apply evalCode.eq_of_toHom_eq d s hσδ₀ hσδ₁ hσσ
  rw [SimplexCategory.HomCode.ofHom.toHom]
  exact hcode.symm

end simplicial

/-- A realization intertwines the evaluation of every generator word with its simplicial map. -/
theorem Realization.evalCode_eq {Y : C ⥤ C} {d : Y ⟶ 𝟭 C} {s : Y ⟶ Y ⋙ Y}
    {U : SimplicialObject (C ⥤ C)} (hU : Realization d s U)
    {m n : ℕ} (code : SimplexCategory.HomCode m n) :
    eqToHom (hU.obj_eq n) ≫ simplicial.evalCode d s code =
      U.map code.toHom.op ≫ eqToHom (hU.obj_eq m) := by
  induction code with
  | id n =>
      simp only [simplicial.evalCode, SimplexCategory.HomCode.toHom, op_id,
        U.map_id, Category.comp_id, Category.id_comp]
  | face i code ih =>
      simp only [simplicial.evalCode, SimplexCategory.HomCode.toHom, op_comp, U.map_comp]
      rw [← Category.assoc, hU.δ_eq, Category.assoc, ih, ← Category.assoc]
      rfl
  | degeneracy i code ih =>
      simp only [simplicial.evalCode, SimplexCategory.HomCode.toHom, op_comp, U.map_comp]
      rw [← Category.assoc, ih, Category.assoc, hU.σ_eq, ← Category.assoc]
      rfl

/-- A realization evaluates every simplex morphism by the canonical generator-code map, after
transport along its object identifications. -/
@[stacks 0G5N "realization map formula"]
theorem Realization.map.eq {Y : C ⥤ C} {d : Y ⟶ 𝟭 C} {s : Y ⟶ Y ⋙ Y}
    {U : SimplicialObject (C ⥤ C)} (hU : Realization d s U)
    {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') :
    (hU.objIso Δ.unop.len).hom ≫ simplicial.map d s θ =
      U.map θ ≫ (hU.objIso Δ'.unop.len).hom := by
  have h := hU.evalCode_eq
    (SimplexCategory.HomCode.ofHom Δ'.unop.len Δ.unop.len
      (SimplexCategory.canonicalHom θ))
  rw [SimplexCategory.HomCode.ofHom.toHom] at h
  simpa only [simplicial.map, Realization.objIso, eqToIso.hom,
    SimplexCategory.canonicalHom, eqToHom_refl, Category.id_comp, Category.comp_id,
    Quiver.Hom.op_unop] using h

/-- The objectwise coassociativity law extracted from the generator presentation. -/
@[stacks 0G5N "generator coassociativity in components"]
theorem generators.coassoc.app {Y : C ⥤ C} (s : Y ⟶ Y ⋙ Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1) (X : C) :
    s.app X ≫ Y.map (s.app X) = s.app X ≫ s.app (Y.obj X) := by
  have h := NatTrans.congr_app hσσ X
  change s.app X ≫ Y.map (s.app X) =
    s.app X ≫ (s.app (Y.obj X) ≫ 𝟙 _) at h
  simpa only [Category.comp_id] using h

/-- The objectwise left counit law extracted from the generator presentation. -/
@[stacks 0G5N "generator left counit in components"]
theorem generators.left_counit.app {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y) (X : C) :
    s.app X ≫ d.app (Y.obj X) = 𝟙 (Y.obj X) := by
  have h := NatTrans.congr_app hσδ₁ X
  change s.app X ≫ (d.app (Y.obj X) ≫ 𝟙 _) = 𝟙 _ at h
  simpa only [Category.comp_id] using h

/-- The objectwise right counit law extracted from the generator presentation. -/
@[stacks 0G5N "generator right counit in components"]
theorem generators.right_counit.app {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y) (X : C) :
    s.app X ≫ Y.map (d.app X) = 𝟙 (Y.obj X) := by
  have h := NatTrans.congr_app hσδ₀ X
  change s.app X ≫ (Y.map (d.app X) ≫ 𝟙 _) = 𝟙 _ at h
  simpa only [Category.comp_id] using h

/-- Turn raw resolution generators and their degree-zero identities into the canonical
Mathlib `Comonad` owner.  Downstream constructions should consume the resulting comonad. -/
@[stacks 0G5N "comonad from iterated-endofunctor generators"]
def toComonad {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1) : Comonad C where
  toFunctor := Y
  ε := d
  δ := s
  coassoc := generators.coassoc.app s hσσ
  left_counit := generators.left_counit.app d s hσδ₁
  right_counit := generators.right_counit.app d s hσδ₀

namespace toComonad

variable {Y : C ⥤ C} (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
variable
  (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫
    IteratedEndofunctor.face d 0 0 = 𝟙 Y)
  (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫
    IteratedEndofunctor.face d 0 1 = 𝟙 Y)
  (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.degeneracy s 1 0 =
    IteratedEndofunctor.degeneracy s 0 0 ≫
      IteratedEndofunctor.degeneracy s 1 1)

/-- The endofunctor underlying the comonad constructed from resolution generators. -/
@[simp, stacks 0G5N "underlying endofunctor of the generated comonad"]
theorem coe :
    (EndofunctorResolution.toComonad d s hσδ₀ hσδ₁ hσσ : C ⥤ C) = Y := by rfl

/-- The counit of the comonad constructed from resolution generators. -/
@[simp, stacks 0G5N "counit of the generated comonad"]
theorem ε :
    (EndofunctorResolution.toComonad d s hσδ₀ hσδ₁ hσσ).ε = d := by rfl

/-- The comultiplication of the comonad constructed from resolution generators. -/
@[simp, stacks 0G5N "comultiplication of the generated comonad"]
theorem δ :
    (EndofunctorResolution.toComonad d s hσδ₀ hσδ₁ hσσ).δ = s := by rfl

end toComonad

namespace simplicial

/-- The canonical resolution map preserves identity simplex morphisms under the two counit laws
and coassociativity law. -/
@[stacks 0G5N "resolution map preserves identities"]
theorem map.id {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1)
    (Δ : SimplexCategoryᵒᵖ) :
    map d s (𝟙 Δ) = 𝟙 _ := by
  have hcan : SimplexCategory.canonicalHom (𝟙 Δ) = 𝟙 (SimplexCategory.mk Δ.unop.len) := by
    simp [SimplexCategory.canonicalHom]
  have h := map.eq_evalCode d s hσδ₀ hσδ₁ hσσ (𝟙 Δ)
    (.id Δ.unop.len) (by simpa [SimplexCategory.HomCode.toHom, hcan])
  simpa only [evalCode] using h

/-- The canonical resolution map preserves composition under the two counit laws and
coassociativity law. -/
@[stacks 0G5N "resolution map preserves composition"]
theorem map.comp {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1)
    {Δ₀ Δ₁ Δ₂ : SimplexCategoryᵒᵖ} (θ₁ : Δ₀ ⟶ Δ₁) (θ₂ : Δ₁ ⟶ Δ₂) :
    map d s (θ₁ ≫ θ₂) =
      map d s θ₁ ≫ map d s θ₂ := sorry

/-- The explicit simplicial object generated by counit-like and comultiplication-like maps
satisfying the two counit laws and coassociativity. Its object and map fields are computed by
`IteratedEndofunctor.obj` and `EndofunctorResolution.simplicial.map`. -/
@[stacks 0G5N "iterated-endofunctor resolution"]
noncomputable def resolution {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1) :
    SimplicialObject (C ⥤ C) where
  obj Δ := Y ⁺⦋Δ.unop.len⦌
  map θ := map d s θ
  map_id := map.id d s hσδ₀ hσδ₁ hσσ
  map_comp := map.comp d s hσδ₀ hσδ₁ hσσ

/-- The object field of the explicit resolution computes to the corresponding positive
iterate. -/
@[simp, stacks 0G5N "raw resolution object formula"]
theorem resolution.obj {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1)
    (Δ : SimplexCategoryᵒᵖ) :
    (resolution d s hσδ₀ hσδ₁ hσσ).obj Δ =
      Y ⁺⦋Δ.unop.len⦌ := by rfl

/-- The map field of the explicit resolution is the canonical generator-code evaluation. -/
@[simp, stacks 0G5N "raw resolution map formula"]
theorem resolution.map {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1)
    {Δ Δ' : SimplexCategoryᵒᵖ} (θ : Δ ⟶ Δ') :
    (resolution d s hσδ₀ hσδ₁ hσσ).map θ =
      map d s θ := by rfl

/-- The explicit iterated-endofunctor resolution satisfies its object, face, and degeneracy
formulas. -/
@[stacks 0G5N "raw resolution realization formulas"]
theorem resolution.realization {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1) :
    Realization d s
      (resolution d s hσδ₀ hσδ₁ hσσ) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro n i
    change 𝟙 _ ≫ IteratedEndofunctor.face d n i =
      simplicial.map d s (SimplexCategory.δ i).op ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    have h := map.eq_evalCode d s hσδ₀ hσδ₁ hσσ (SimplexCategory.δ i).op
      (.face i (.id n)) (by simp [SimplexCategory.HomCode.toHom,
        SimplexCategory.canonicalHom])
    simpa only [evalCode, Category.comp_id] using h.symm
  · intro n i
    change 𝟙 _ ≫ IteratedEndofunctor.degeneracy s n i =
      simplicial.map d s (SimplexCategory.σ i).op ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    have h := map.eq_evalCode d s hσδ₀ hσδ₁ hσσ (SimplexCategory.σ i).op
      (.degeneracy i (.id n)) (by simp [SimplexCategory.HomCode.toHom,
        SimplexCategory.canonicalHom])
    simpa only [evalCode, Category.id_comp] using h.symm

end simplicial

namespace Realization

/-- Simplicial realizations of fixed iterated-endofunctor face and degeneracy formulas are
unique. -/
@[stacks 0G5N "uniqueness of an iterated-endofunctor resolution"]
theorem existsUnique {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1) :
    ∃! U : SimplicialObject (C ⥤ C), Realization d s U := by
  refine ⟨simplicial.resolution d s hσδ₀ hσδ₁ hσσ,
    simplicial.resolution.realization d s hσδ₀ hσδ₁ hσσ, ?_⟩
  intro U hU
  refine Functor.ext (fun Δ => hU.obj_eq Δ.unop.len) ?_
  intro Δ Δ' θ
  have h := Realization.map.eq hU θ
  change eqToHom (hU.obj_eq Δ.unop.len) ≫ simplicial.map d s θ =
    U.map θ ≫ eqToHom (hU.obj_eq Δ'.unop.len) at h
  change U.map θ = eqToHom (hU.obj_eq Δ.unop.len) ≫ simplicial.map d s θ ≫
    eqToHom (hU.obj_eq Δ'.unop.len).symm
  rw [← Category.assoc]
  exact (CategoryTheory.comp_eqToHom_iff (hU.obj_eq Δ'.unop.len)
    (U.map θ) (eqToHom (hU.obj_eq Δ.unop.len) ≫ simplicial.map d s θ)).mp h.symm

/-- Any realization of the iterated-endofunctor formulas is equal to the explicit canonical
resolution. -/
@[stacks 0G5N "identification with the canonical resolution"]
theorem eq_resolution {Y : C ⥤ C}
    (d : Y ⟶ 𝟭 C) (s : Y ⟶ Y ⋙ Y)
    (hσδ₀ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 0 = 𝟙 Y)
    (hσδ₁ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.face d 0 1 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 0 =
      IteratedEndofunctor.degeneracy s 0 0 ≫ IteratedEndofunctor.degeneracy s 1 1)
    {U : SimplicialObject (C ⥤ C)} (hU : Realization d s U) :
    U = simplicial.resolution d s hσδ₀ hσδ₁ hσσ := by
  exact (existsUnique d s hσδ₀ hσδ₁ hσσ).unique hU
    (simplicial.resolution.realization d s hσδ₀ hσδ₁ hσσ)

end Realization

end EndofunctorResolution

end CategoryTheory
