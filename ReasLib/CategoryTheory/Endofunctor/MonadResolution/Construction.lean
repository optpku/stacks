module

public import ReasLib.CategoryTheory.Endofunctor.MonadResolution.Generators
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical cosimplicial resolutions of monads

This leaf makes the generated resolution canonical: it is functorial in the Mathlib `Monad`,
carries a realization witness, and is canonically isomorphic to every realization of the same
iterated-endofunctor formulas.
-/

@[expose] public section

open CategoryTheory.CosimplicialObject
open CategoryTheory.Functor
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace Monad

variable (T : Monad C)

/-- A cosimplicial endofunctor object realizes the iterated resolution formulas of `T`. -/
@[stacks 0G5N "monad cosimplicial resolution realization predicate"]
abbrev Realizes (T : Monad C) (U : CosimplicialObject (C ⥤ C)) : Prop :=
  EndofunctorResolution.CosimplicialRealization T.η T.μ U

/-- The left unit identity in the iterated-endofunctor presentation of a monad. -/
@[stacks 0G5N "monad resolution left unit"]
theorem cosimplicialResolution.left_unit :
    IteratedEndofunctor.coface T.η 0 0 ≫
      IteratedEndofunctor.codegeneracy T.μ 0 0 =
        𝟙 T.toFunctor := by
  ext X
  change (𝟙 _ ≫ T.map (T.η.app X)) ≫ T.μ.app X = 𝟙 _
  simpa only [Category.id_comp] using T.right_unit X

/-- The right unit identity in the iterated-endofunctor presentation of a monad. -/
@[stacks 0G5N "monad resolution right unit"]
theorem cosimplicialResolution.right_unit :
    IteratedEndofunctor.coface T.η 0 1 ≫
      IteratedEndofunctor.codegeneracy T.μ 0 0 =
        𝟙 T.toFunctor := by
  ext X
  change (𝟙 _ ≫ T.η.app (T.obj X)) ≫ T.μ.app X = 𝟙 _
  simpa only [Category.id_comp] using T.left_unit X

/-- Associativity in the iterated-endofunctor presentation of a monad. -/
@[stacks 0G5N "monad resolution associativity"]
theorem cosimplicialResolution.assoc :
    IteratedEndofunctor.codegeneracy T.μ 1 0 ≫
        IteratedEndofunctor.codegeneracy T.μ 0 0 =
      IteratedEndofunctor.codegeneracy T.μ 1 1 ≫
        IteratedEndofunctor.codegeneracy T.μ 0 0 := by
  ext X
  change T.map (T.μ.app X) ≫ T.μ.app X =
    (𝟙 _ ≫ T.μ.app (T.obj X)) ≫ T.μ.app X
  simpa only [Category.id_comp] using T.assoc X

/-- The canonical cosimplicial resolution of a monad. -/
@[stacks 0G5N "canonical cosimplicial resolution of a monad"]
noncomputable def cosimplicialResolution : CosimplicialObject (C ⥤ C) :=
  EndofunctorResolution.cosimplicial.resolution T.η T.μ
    (cosimplicialResolution.left_unit T) (cosimplicialResolution.right_unit T)
    (cosimplicialResolution.assoc T)

/-- The degree-`n` term of the canonical monad resolution is its positive `(n + 1)`-fold
iterate. -/
@[simp, stacks 0G5N "canonical monad resolution object formula"]
theorem cosimplicialResolution.obj (Δ : SimplexCategory) :
    T.cosimplicialResolution.obj Δ = T.toFunctor ⁺⦋Δ.len⦌ := by
  rfl

/-- The canonical monad resolution evaluates a simplex morphism by its generator code. -/
@[simp, stacks 0G5N "canonical monad resolution map formula"]
theorem cosimplicialResolution.map {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    T.cosimplicialResolution.map θ =
      EndofunctorResolution.cosimplicial.map T.η T.μ θ := by
  rfl

/-- Cofaces in the canonical monad resolution insert the unit. -/
@[simp, stacks 0G5N "canonical monad resolution coface formula"]
theorem cosimplicialResolution.δ {n : ℕ} (i : Fin (n + 2)) :
    T.cosimplicialResolution.δ i =
      IteratedEndofunctor.coface T.η n i := by
  set_option backward.isDefEq.respectTransparency false in
    change EndofunctorResolution.cosimplicial.map T.η T.μ (SimplexCategory.δ i) =
      IteratedEndofunctor.coface T.η n i
    have h := (EndofunctorResolution.cosimplicial.resolution.realization T.η T.μ
      (cosimplicialResolution.left_unit T) (cosimplicialResolution.right_unit T)
      (cosimplicialResolution.assoc T)).δ_eq i
    change 𝟙 _ ≫ IteratedEndofunctor.coface T.η n i =
      EndofunctorResolution.cosimplicial.map T.η T.μ (SimplexCategory.δ i) ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id] using h.symm

/-- Codegeneracies in the canonical monad resolution apply the multiplication. -/
@[simp, stacks 0G5N "canonical monad resolution codegeneracy formula"]
theorem cosimplicialResolution.σ {n : ℕ} (i : Fin (n + 1)) :
    T.cosimplicialResolution.σ i =
      IteratedEndofunctor.codegeneracy T.μ n i := by
  set_option backward.isDefEq.respectTransparency false in
    change EndofunctorResolution.cosimplicial.map T.η T.μ (SimplexCategory.σ i) =
      IteratedEndofunctor.codegeneracy T.μ n i
    have h := (EndofunctorResolution.cosimplicial.resolution.realization T.η T.μ
      (cosimplicialResolution.left_unit T) (cosimplicialResolution.right_unit T)
      (cosimplicialResolution.assoc T)).σ_eq i
    change 𝟙 _ ≫ IteratedEndofunctor.codegeneracy T.μ n i =
      EndofunctorResolution.cosimplicial.map T.η T.μ (SimplexCategory.σ i) ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id] using h.symm

/-- The raw degreewise component induced between the resolutions of two monads. -/
@[stacks 0G5N "component of the monad resolution map"]
noncomputable def cosimplicialResolution.homApp {T S : Monad C} (alpha : T ⟶ S)
    (Δ : SimplexCategory) :
    T.toFunctor ⁺⦋Δ.len⦌ ⟶ S.toFunctor ⁺⦋Δ.len⦌ :=
  Endofunctor.iterate.map alpha.toNatTrans (Δ.len + 1)

set_option backward.isDefEq.respectTransparency false in
/-- Inserting the unit commutes with the iterated underlying map of a monad morphism. -/
theorem cosimplicialResolution.homApp.coface_naturality {T S : Monad C} (alpha : T ⟶ S) (n : ℕ) (i : Fin (n + 2)) :
    IteratedEndofunctor.coface T.η n i ≫ Endofunctor.iterate.map alpha.toNatTrans (n + 2) =
      Endofunctor.iterate.map alpha.toNatTrans (n + 1) ≫ IteratedEndofunctor.coface S.η n i := by
  induction n with
  | zero =>
      refine Fin.lastCases ?_ (fun i => ?_) i
      · ext X
        change (𝟙 _ ≫ T.η.app (T.obj X)) ≫
            (alpha.app (T.obj X) ≫ S.map (alpha.app X ≫ S.map (𝟙 X))) =
          (alpha.app X ≫ S.map (𝟙 X)) ≫ (𝟙 _ ≫ S.η.app (S.obj X))
        simp only [S.map_id, Category.comp_id, Category.id_comp]
        rw [← Category.assoc, alpha.app_η]
        exact (S.η.naturality (alpha.app X)).symm
      · have hi : i = 0 := Subsingleton.elim _ _
        subst i
        ext X
        change (𝟙 _ ≫ T.map (T.η.app X)) ≫
            (alpha.app (T.obj X) ≫ S.map (alpha.app X ≫ S.map (𝟙 X))) =
          (alpha.app X ≫ S.map (𝟙 X)) ≫ (𝟙 _ ≫ S.map (S.η.app X))
        simp only [S.map_id, Category.comp_id, Category.id_comp]
        rw [← Category.assoc, alpha.toNatTrans.naturality, Category.assoc,
          ← S.map_comp, alpha.app_η]
        rfl
  | succ n ih =>
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [IteratedEndofunctor.coface.succ_last, IteratedEndofunctor.coface.succ_last]
        ext X
        change (𝟙 _ ≫ T.η.app ((Endofunctor.iterate T.toFunctor (n + 2)).obj X)) ≫
            (alpha.app ((Endofunctor.iterate T.toFunctor (n + 2)).obj X) ≫
              S.map ((Endofunctor.iterate.map alpha.toNatTrans (n + 2)).app X)) =
          (Endofunctor.iterate.map alpha.toNatTrans (n + 2)).app X ≫
            (𝟙 _ ≫ S.η.app ((Endofunctor.iterate S.toFunctor (n + 2)).obj X))
        dsimp [IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp, Functor.id] at *
        simp only [Category.id_comp]
        rw [← Category.assoc, alpha.app_η]
        exact (S.η.naturality _).symm
      · rw [IteratedEndofunctor.coface.succ_castSucc,
          IteratedEndofunctor.coface.succ_castSucc]
        ext X
        have h := NatTrans.congr_app (ih i) X
        dsimp only [NatTrans.comp_app] at h
        change T.map ((IteratedEndofunctor.coface T.η n i).app X) ≫
            (alpha.app ((Endofunctor.iterate T.toFunctor (n + 2)).obj X) ≫
              S.map ((Endofunctor.iterate.map alpha.toNatTrans (n + 2)).app X)) =
          (alpha.app ((Endofunctor.iterate T.toFunctor (n + 1)).obj X) ≫
              S.map ((Endofunctor.iterate.map alpha.toNatTrans (n + 1)).app X)) ≫
            S.map ((IteratedEndofunctor.coface S.η n i).app X)
        dsimp [IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp, Functor.id] at *
        rw [← Category.assoc, alpha.toNatTrans.naturality, Category.assoc,
          ← S.map_comp, h, S.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying adjacent factors commutes with the iterated underlying map of a monad morphism. -/
theorem cosimplicialResolution.homApp.codegeneracy_naturality {T S : Monad C} (alpha : T ⟶ S) (n : ℕ) (i : Fin (n + 1)) :
    IteratedEndofunctor.codegeneracy T.μ n i ≫ Endofunctor.iterate.map alpha.toNatTrans (n + 1) =
      Endofunctor.iterate.map alpha.toNatTrans (n + 2) ≫ IteratedEndofunctor.codegeneracy S.μ n i := by
  induction n with
  | zero =>
      ext X
      change T.μ.app X ≫ (alpha.app X ≫ S.map (𝟙 X)) =
        (alpha.app (T.obj X) ≫ S.map (alpha.app X ≫ S.map (𝟙 X))) ≫ S.μ.app X
      simp only [S.map_id, Category.comp_id]
      rw [alpha.app_μ, alpha.toNatTrans.naturality]
  | succ n ih =>
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [IteratedEndofunctor.codegeneracy.succ_last,
          IteratedEndofunctor.codegeneracy.succ_last]
        ext X
        change (𝟙 _ ≫ T.μ.app ((Endofunctor.iterate T.toFunctor (n + 1)).obj X)) ≫
            (alpha.app ((Endofunctor.iterate T.toFunctor (n + 1)).obj X) ≫
              S.map ((Endofunctor.iterate.map alpha.toNatTrans (n + 1)).app X)) =
          (alpha.app (T.obj ((Endofunctor.iterate T.toFunctor (n + 1)).obj X)) ≫
              S.map (alpha.app ((Endofunctor.iterate T.toFunctor (n + 1)).obj X) ≫
                S.map ((Endofunctor.iterate.map alpha.toNatTrans (n + 1)).app X))) ≫
            (𝟙 _ ≫ S.μ.app ((Endofunctor.iterate S.toFunctor (n + 1)).obj X))
        dsimp [IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp, Functor.id] at *
        simp only [Category.id_comp]
        rw [← Category.assoc, alpha.app_μ, alpha.toNatTrans.naturality]
        simp only [Category.assoc, Functor.map_comp]
        rw [← S.μ.naturality]
        rfl
      · rw [IteratedEndofunctor.codegeneracy.succ_castSucc,
          IteratedEndofunctor.codegeneracy.succ_castSucc]
        ext X
        have h := NatTrans.congr_app (ih i) X
        dsimp only [NatTrans.comp_app] at h
        change T.map ((IteratedEndofunctor.codegeneracy T.μ n i).app X) ≫
            (alpha.app ((Endofunctor.iterate T.toFunctor (n + 1)).obj X) ≫
              S.map ((Endofunctor.iterate.map alpha.toNatTrans (n + 1)).app X)) =
          (alpha.app ((Endofunctor.iterate T.toFunctor (n + 2)).obj X) ≫
              S.map ((Endofunctor.iterate.map alpha.toNatTrans (n + 2)).app X)) ≫
            S.map ((IteratedEndofunctor.codegeneracy S.μ n i).app X)
        dsimp [IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp, Functor.id] at *
        rw [← Category.assoc, alpha.toNatTrans.naturality, Category.assoc,
          ← S.map_comp, h, S.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of every generator word commutes with the iterated map of a monad morphism. -/
theorem cosimplicialResolution.homApp.evalCode_naturality {T S : Monad C} (alpha : T ⟶ S) {m n : ℕ}
    (code : SimplexCategory.HomCode m n) :
    EndofunctorResolution.cosimplicial.evalCode T.η T.μ code ≫
        Endofunctor.iterate.map alpha.toNatTrans (n + 1) =
      Endofunctor.iterate.map alpha.toNatTrans (m + 1) ≫
        EndofunctorResolution.cosimplicial.evalCode S.η S.μ code := by
  induction code with
  | id n =>
      change 𝟙 (T.toFunctor ⁺⦋n⦌) ≫ _ = _ ≫ 𝟙 (S.toFunctor ⁺⦋n⦌)
      dsimp [IteratedEndofunctor.obj, Endofunctor.iterate, Functor.comp, Functor.id]
      simp only [Category.id_comp, Category.comp_id]
  | face i code ih =>
      dsimp only [EndofunctorResolution.cosimplicial.evalCode]
      rw [Category.assoc, cosimplicialResolution.homApp.coface_naturality, ← Category.assoc, ih, Category.assoc]
  | degeneracy i code ih =>
      dsimp only [EndofunctorResolution.cosimplicial.evalCode]
      rw [Category.assoc, ih, ← Category.assoc, cosimplicialResolution.homApp.codegeneracy_naturality, Category.assoc]

/-- The raw components of a monad resolution map form a natural family. -/
@[stacks 0G5N "naturality of the monad resolution map"]
theorem cosimplicialResolution.homApp.naturality {T S : Monad C} (alpha : T ⟶ S)
    {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    T.cosimplicialResolution.map θ ≫ cosimplicialResolution.homApp alpha Δ' =
      cosimplicialResolution.homApp alpha Δ ≫ S.cosimplicialResolution.map θ := by
  exact cosimplicialResolution.homApp.evalCode_naturality alpha _

/-- The cosimplicial resolution map induced by a morphism of monads. -/
@[stacks 0G5N "map of monad cosimplicial resolutions"]
noncomputable def cosimplicialResolution.hom {T S : Monad C} (alpha : T ⟶ S) :
    T.cosimplicialResolution ⟶ S.cosimplicialResolution where
  app := cosimplicialResolution.homApp alpha
  naturality := fun _ _ θ ↦ cosimplicialResolution.homApp.naturality alpha θ

/-- A monad-resolution map is degreewise the iterated underlying natural transformation. -/
@[simp, stacks 0G5N "component formula for the monad resolution map"]
theorem cosimplicialResolution.hom_app {T S : Monad C} (alpha : T ⟶ S)
    (Δ : SimplexCategory) :
    (cosimplicialResolution.hom alpha).app Δ =
      cosimplicialResolution.homApp alpha Δ := by
  rfl

/-- The identity monad morphism induces the identity resolution map. -/
@[simp]
theorem cosimplicialResolution.hom.id (T : Monad C) :
    cosimplicialResolution.hom (𝟙 T) = 𝟙 T.cosimplicialResolution := by
  apply NatTrans.ext
  funext Δ
  change Endofunctor.iterate.map (𝟙 T : T ⟶ T).toNatTrans (Δ.len + 1) = 𝟙 _
  rw [MonadHom.id_toNatTrans, Endofunctor.iterate.map.id]

/-- Monad resolution maps preserve composition. -/
@[simp]
theorem cosimplicialResolution.hom.comp {T S R : Monad C}
    (alpha : T ⟶ S) (beta : S ⟶ R) :
    cosimplicialResolution.hom (alpha ≫ beta) =
      cosimplicialResolution.hom alpha ≫ cosimplicialResolution.hom beta := by
  apply NatTrans.ext
  funext Δ
  change Endofunctor.iterate.map (alpha ≫ beta).toNatTrans (Δ.len + 1) =
    Endofunctor.iterate.map alpha.toNatTrans (Δ.len + 1) ≫
      Endofunctor.iterate.map beta.toNatTrans (Δ.len + 1)
  rw [MonadHom.comp_toNatTrans]
  exact Endofunctor.iterate.map.comp alpha.toNatTrans beta.toNatTrans (Δ.len + 1)

/-- The canonical cosimplicial resolution as a functor of the monad. -/
@[stacks 0G5N "functorial monad cosimplicial resolution"]
noncomputable def cosimplicialResolution.functor :
    Monad C ⥤ CosimplicialObject (C ⥤ C) where
  obj T := T.cosimplicialResolution
  map alpha := cosimplicialResolution.hom alpha
  map_id := cosimplicialResolution.hom.id
  map_comp := cosimplicialResolution.hom.comp

/-- The canonical monad resolution realizes the positive iterates, unit cofaces, and
multiplication codegeneracies. -/
@[stacks 0G5N "canonical monad resolution realization"]
theorem cosimplicialResolution.realization : T.Realizes T.cosimplicialResolution := by
  exact EndofunctorResolution.cosimplicial.resolution.realization T.η T.μ
    (cosimplicialResolution.left_unit T) (cosimplicialResolution.right_unit T)
    (cosimplicialResolution.assoc T)

variable {T : Monad C}

/-- Every realization of a monad's iterated formulas is its canonical cosimplicial resolution. -/
@[stacks 0G5N "identification with the canonical monad resolution"]
theorem Realizes.eq_cosimplicialResolution {U : CosimplicialObject (C ⥤ C)}
    (hU : T.Realizes U) : U = T.cosimplicialResolution := by
  exact EndofunctorResolution.CosimplicialRealization.eq_resolution T.η T.μ
    (cosimplicialResolution.left_unit T) (cosimplicialResolution.right_unit T)
    (cosimplicialResolution.assoc T) hU

/-- The degree isomorphisms of a realization are natural with respect to the canonical
cosimplicial resolution. -/
@[stacks 0G5N "naturality of the canonical cosimplicial realization isomorphism"]
theorem Realizes.iso_hom_naturality {U : CosimplicialObject (C ⥤ C)}
    (hU : T.Realizes U) {Δ Δ' : SimplexCategory} (θ : Δ ⟶ Δ') :
    U.map θ ≫ (hU.objIso Δ'.len).hom =
      (hU.objIso Δ.len).hom ≫ T.cosimplicialResolution.map θ := by
  exact (EndofunctorResolution.CosimplicialRealization.map.eq hU θ).symm

/-- A realization is canonically isomorphic to the monad's cosimplicial resolution. Its
components are the explicit degree isomorphisms stored by the realization witness. -/
@[stacks 0G5N "canonical isomorphism from a realization to the monad resolution"]
noncomputable def Realizes.iso {U : CosimplicialObject (C ⥤ C)}
    (hU : T.Realizes U) : U ≅ T.cosimplicialResolution :=
  NatIso.ofComponents (fun Δ ↦ hU.objIso Δ.len)
    (fun θ ↦ Realizes.iso_hom_naturality hU θ)

/-- The forward component of the canonical realization isomorphism is the realization's
explicit degree transport. -/
@[simp, stacks 0G5N "forward component of the canonical cosimplicial realization isomorphism"]
theorem Realizes.iso_hom_app {U : CosimplicialObject (C ⥤ C)}
    (hU : T.Realizes U) (Δ : SimplexCategory) :
    (Realizes.iso hU).hom.app Δ = (hU.objIso Δ.len).hom := by
  rfl

/-- The inverse component of the canonical realization isomorphism is the reverse degree
transport supplied by the realization witness. -/
@[simp, stacks 0G5N "inverse component of the canonical cosimplicial realization isomorphism"]
theorem Realizes.iso_inv_app {U : CosimplicialObject (C ⥤ C)}
    (hU : T.Realizes U) (Δ : SimplexCategory) :
    (Realizes.iso hU).inv.app Δ = (hU.objIso Δ.len).inv := by
  rfl

variable (T : Monad C)

/-- The canonical cosimplicial resolution is the unique realization of a monad's formulas. -/
@[stacks 0G5N "uniqueness of the canonical monad resolution"]
theorem Realizes.existsUnique :
    ∃! U : CosimplicialObject (C ⥤ C), T.Realizes U := by
  exact ⟨T.cosimplicialResolution, cosimplicialResolution.realization T,
    fun U hU ↦ Realizes.eq_cosimplicialResolution hU⟩

end Monad

namespace EndofunctorResolution.toMonad

/-- The canonical cosimplicial resolution of the monad generated by raw unit and
multiplication data is the raw iterated-endofunctor resolution. -/
@[stacks 0G5N "raw cosimplicial resolution agrees with the generated monad resolution"]
theorem cosimplicialResolution_eq {Y : C ⥤ C}
    (d : 𝟭 C ⟶ Y) (s : Y ⋙ Y ⟶ Y)
    (hδσ₀ : IteratedEndofunctor.coface d 0 0 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hδσ₁ : IteratedEndofunctor.coface d 0 1 ≫
      IteratedEndofunctor.codegeneracy s 0 0 = 𝟙 Y)
    (hσσ : IteratedEndofunctor.codegeneracy s 1 0 ≫
        IteratedEndofunctor.codegeneracy s 0 0 =
      IteratedEndofunctor.codegeneracy s 1 1 ≫
        IteratedEndofunctor.codegeneracy s 0 0) :
    (EndofunctorResolution.toMonad d s hδσ₀ hδσ₁ hσσ).cosimplicialResolution =
      EndofunctorResolution.cosimplicial.resolution d s hδσ₀ hδσ₁ hσσ := by
  rfl

end EndofunctorResolution.toMonad

end CategoryTheory
