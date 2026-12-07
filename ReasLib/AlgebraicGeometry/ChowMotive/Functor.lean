module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import ReasLib.CategoryTheory.GradedObject.Instances
public import Mathlib.CategoryTheory.GradedObject
public import ReasLib.AlgebraicGeometry.ChowMotive.Factorization
public import ReasLib.AlgebraicGeometry.Correspondence.Graded.GraphFunctor
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Linear

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents

noncomputable section

universe u v w x

namespace ChowMotive

open AlgebraicGeometry
open AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

section ProjectorImage

variable {C : Type w} [Category.{x} C]
variable {R : Type v} [Ring R]
variable (G : C ⥤ GradedObject ℤ (ModuleCat.{u} R))

/-- The degreewise concrete image of a projector under a specified realization.
There is no choice of a splitting or of an isomorphic image object. -/
def projectorImage (M : Karoubi C) : GradedObject ℤ (ModuleCat.{u} R) :=
  fun i ↦ ModuleCat.image ((G.map M.p) i)

/-- An idempotent acts as the identity on its concrete range. -/
theorem projectorImage_fixed (M : Karoubi C) (i : ℤ)
    (a : projectorImage G M i) : (G.map M.p i).hom a.1 = a.1 := by
  obtain ⟨b, hb⟩ := a.2
  have h := congrArg (fun f ↦ ((G.map f) i).hom b) M.idem
  rw [G.map_comp] at h
  change (G.map M.p i).hom ((G.map M.p i).hom b) = (G.map M.p i).hom b at h
  rw [← hb]
  exact h

/-- A Karoubi morphism sends every element into the target projector's image. -/
theorem projectorImage_map_mem {M N : Karoubi C} (f : M ⟶ N) (i : ℤ)
    (a : G.obj M.X i) :
    (G.map f.f i).hom a ∈ LinearMap.range (G.map N.p i).hom := by
  refine ⟨(G.map f.f i).hom a, ?_⟩
  have h := congrArg (fun g ↦ ((G.map g) i).hom a) (Karoubi.comp_p f)
  rw [G.map_comp] at h
  exact h

/-- Extend any specified graded module realization to the Karoubi envelope by
actual projector ranges. Morphisms are restrictions of the original action. -/
def projectorImageRealization : Karoubi C ⥤ GradedObject ℤ (ModuleCat.{u} R) where
  obj M := projectorImage G M
  map f i := ModuleCat.ofHom
    { toFun := fun a ↦ ⟨(G.map f.f i).hom a.1,
        projectorImage_map_mem G f i a.1⟩
      map_add' := by intros; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intros; apply Subtype.ext; exact map_smul _ _ _ }
  map_id := by
    intro M
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact Subtype.ext (projectorImage_fixed G M i a)
  map_comp := by
    intro M N P f g
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    have h := congrArg (fun t ↦ (t i).hom a.1) (G.map_comp f.f g.f)
    exact h

/-- The extended action is literally the restriction of the supplied action. -/
theorem projectorImageRealization_map_apply {M N : Karoubi C} (f : M ⟶ N)
    (i : ℤ) (a : projectorImage G M i) :
    (((projectorImageRealization G).map f i).hom a).1 = (G.map f.f i).hom a.1 := rfl

/-- Passing to actual projector images preserves additivity. -/
instance projectorImageRealizationAdditive [Preadditive C] [G.Additive] :
    (projectorImageRealization G).Additive where
  map_add {X Y} {f g} := by
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun t ↦ (t i).hom a.1) (G.map_add (f := f.f) (g := g.f))

/-- Passing to actual projector images preserves linearity over a coefficient
field, in particular rational linearity. -/
instance projectorImageRealizationLinear {S : Type*} [Field S] [Algebra S R]
    [Preadditive C] [Linear S C] [G.Linear S] :
    (projectorImageRealization G).Linear S where
  map_smul f q := by
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact congrArg (fun t ↦ (t i).hom a.1) (G.map_smul q f.f)

/-- Evaluation on identity projectors recovers the specified realization by
inclusion of the full range. Both directions are explicit. -/
def projectorImageRealizationToKaroubiIso :
    toKaroubi C ⋙ projectorImageRealization G ≅ G :=
  NatIso.ofComponents (fun X ↦
    { hom := fun i ↦ ModuleCat.ofHom (LinearMap.range (G.map (𝟙 X) i).hom).subtype
      inv := fun i ↦ ModuleCat.ofHom
        { toFun := fun a ↦ ⟨a, ⟨a, by
            change ((G.map (𝟙 X)) i).hom a = a
            rw [G.map_id]
            rfl⟩⟩
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      hom_inv_id := by
        funext i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact Subtype.ext rfl
      inv_hom_id := rfl }) (by
        intro X Y f
        funext i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        rfl)

end ProjectorImage

/-- The contravariant graph functor from smooth projective schemes to Chow motives. -/
def hFunctor (k : Type u) [Field k] :
    (Correspondence.Graded.SchemeCategory k)ᵒᵖ ⥤
      Karoubi (Correspondence.GradedCategory k) :=
  let forget : Correspondence.Graded.DegreeZero k ⥤ Correspondence.Category k :=
    { obj := fun X => X.obj
      map := fun f => f
      map_id := by intro; rfl
      map_comp := by intros; rfl }
  Correspondence.Graded.graphFunctor k ⋙ forget ⋙ inclusionFunctor k

/-- On objects, the graph functor lands on the identity-projector motive in Tate twist zero. -/
theorem hFunctor_obj (X : (Correspondence.Graded.SchemeCategory k)ᵒᵖ) :
    (hFunctor k).obj X =
      (toKaroubi (Correspondence.GradedCategory k)).obj
        (Correspondence.GradedCategory.ofScheme X.unop.scheme 0) := sorry

/-- On morphisms, the underlying correspondence of the graph functor is the rational graph class. -/
theorem hFunctor_map_graph {X Y : (Correspondence.Graded.SchemeCategory k)ᵒᵖ}
    (f : X ⟶ Y) :
    ((hFunctor k).map f).f =
      Correspondence.GradedCategory.homOfDegreeZero
        (X := ((hFunctor k).obj X).X) (Y := ((hFunctor k).obj Y).X) rfl
        (@Correspondence.rationalGraph k _
          (((hFunctor k).obj X).X.1.scheme) (((hFunctor k).obj Y).X.1.scheme)
          _ _ _ f.unop.hom) := sorry

end ChowMotive
