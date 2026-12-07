module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Pi.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Covering simplices of a 1-morphism of categories fibred in groupoids

The category `U_n` attached to a 1-morphism `f : U ⟶ X` of categories fibred in
groupoids, with projection `f_n : U_n ⟶ X` and strictly functorial operators `U_φ`.
-/

@[expose] public section

open CategoryTheory
open scoped Bicategory Simplicial

noncomputable section

universe u v w vS

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Cech

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids C}

namespace Simplex

/-- Covering simplices are the categorical pullback of componentwise application
of the covering morphism and the diagonal on its target. -/
abbrev Obj (f : U ⟶ X) (n : SimplexCategory) :=
  Limits.CategoricalPullback
    (Functor.pi (fun _ : Fin (n.len + 1) ↦ toFunctor f))
    (Functor.pi' (fun _ : Fin (n.len + 1) ↦ Functor.id X.total))

/-- The vertices of a covering simplex. -/
def Obj.vertices {f : U ⟶ X} {n : SimplexCategory} (P : Obj f n) :
    Fin (n.len + 1) → U.total := P.fst

/-- The common apex of a covering simplex. -/
def Obj.apex {f : U ⟶ X} {n : SimplexCategory} (P : Obj f n) : X.total := P.snd

/-- The component structure isomorphisms of a covering simplex. -/
def Obj.iso {f : U ⟶ X} {n : SimplexCategory} (P : Obj f n)
    (i : Fin (n.len + 1)) : (toFunctor f).obj (P.vertices i) ≅ P.apex :=
  Pi.isoApp (Limits.CategoricalPullback.iso P) i

/-- Morphisms of covering simplices are the inherited categorical-pullback morphisms. -/
abbrev Hom {f : U ⟶ X} {n : SimplexCategory} (P Q : Obj f n) := P ⟶ Q

/-- The component vertex maps of a morphism of covering simplices. -/
def Hom.vertex {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n} (φ : Hom P Q) :
    ∀ i : Fin (n.len + 1), P.vertices i ⟶ Q.vertices i := φ.fst

/-- The apex map of a morphism of covering simplices. -/
def Hom.apex {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n} (φ : Hom P Q) :
    P.apex ⟶ Q.apex := φ.snd

/-- Vertex and apex maps commute with each component structure isomorphism. -/
theorem Hom.comm {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n} (φ : Hom P Q)
    (i : Fin (n.len + 1)) :
    (toFunctor f).map (φ.vertex i) ≫ (Q.iso i).hom = (P.iso i).hom ≫ φ.apex :=
  congrFun φ.w i

/-- Construct a covering simplex from vertices, an apex, and structure isomorphisms. -/
def objMk {f : U ⟶ X} {n : SimplexCategory}
    (vertices : Fin (n.len + 1) → U.total) (apex : X.total)
    (iso : ∀ i : Fin (n.len + 1), (toFunctor f).obj (vertices i) ≅ apex) :
    Obj f n :=
  ⟨vertices, apex, Pi.isoMk iso⟩

/-- Construct a covering-simplex morphism from compatible vertex and apex maps. -/
def homMk {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n}
    (vertex : ∀ i : Fin (n.len + 1), P.vertices i ⟶ Q.vertices i)
    (apex : P.apex ⟶ Q.apex)
    (comm : ∀ i : Fin (n.len + 1),
      (toFunctor f).map (vertex i) ≫ (Q.iso i).hom = (P.iso i).hom ≫ apex) :
    Hom P Q :=
  ⟨vertex, apex, funext comm⟩

/-- Covering-simplex objects are determined by vertices, apex, and structure
isomorphisms. -/
@[ext (iff := false)]
theorem ext {f : U ⟶ X} {n : SimplexCategory} {P Q : Obj f n}
    (hvertices : P.vertices = Q.vertices) (hapex : P.apex = Q.apex)
    (hiso : HEq P.iso Q.iso) : P = Q := by
  cases P with
  | mk pv pa pi =>
    cases Q with
    | mk qv qa qi =>
      dsimp [Obj.vertices, Obj.apex] at hvertices hapex
      subst qv
      subst qa
      have hi : pi = qi := by
        apply Iso.ext
        funext i
        exact congrArg (fun e ↦ (e i).hom) (eq_of_heq hiso)
      cases hi
      rfl

end Simplex

end CategoryTheory.FiberedCategoryOver.Groupoids.Cech

namespace CategoryTheory.Limits.CategoricalPullback.Hom

export CategoryTheory.FiberedCategoryOver.Groupoids.Cech.Simplex.Hom (vertex apex comm)

end CategoryTheory.Limits.CategoricalPullback.Hom

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Cech

variable {C : Type u} [Category.{v} C]
variable {U X : FiberedCategoryOver.Groupoids C}

/-- The functor sending a covering-simplex object to its apex in `X`. -/
def apexFunctor (f : U ⟶ X) (n : SimplexCategory) : Simplex.Obj f n ⥤ X.total :=
  Limits.CategoricalPullback.π₂ _ _

/-- The projection of `U_n` to the base category `C`, via the apex. -/
def projectionFunctor (f : U ⟶ X) (n : SimplexCategory) : Simplex.Obj f n ⥤ C :=
  apexFunctor f n ⋙ X.p

/-- The covering simplex `U_n` is fibred in groupoids over `C`. -/
instance projectionFunctor.fiberedInGroupoids (f : U ⟶ X) (n : SimplexCategory) :
    Functor.IsFibered.InGroupoids (projectionFunctor f n) := sorry

/-- The covering simplex `U_n` as a category fibred in groupoids over `C`. -/
def covering (f : U ⟶ X) (n : SimplexCategory) : FiberedCategoryOver.Groupoids C :=
  ofFunctor (projectionFunctor f n)

/-- The projection `f_n : U_n ⟶ X` sending a covering-simplex object to its apex. -/
def proj (f : U ⟶ X) (n : SimplexCategory) : covering f n ⟶ X :=
  ofBasedFunctor
    { toFunctor := apexFunctor f n
      w := rfl }

/-- Reindexing of covering-simplex objects along a morphism of simplices. -/
def reindex {f : U ⟶ X} {m n : SimplexCategory} (φ : m ⟶ n) :
    Simplex.Obj f n ⥤ Simplex.Obj f m := by
  refine {
    obj P := Simplex.objMk (fun i ↦ P.vertices (φ.toOrderHom i)) P.apex
      (fun i ↦ P.iso (φ.toOrderHom i))
    map ψ := Simplex.homMk (fun i ↦ ψ.vertex (φ.toOrderHom i)) ψ.apex ?_
    map_id := ?_
    map_comp := ?_
  }
  · intro i
    exact ψ.comm (φ.toOrderHom i)
  · intro P
    apply Limits.CategoricalPullback.hom_ext <;> rfl
  · intro P Q R a b
    apply Limits.CategoricalPullback.hom_ext <;> rfl

/-- The 1-morphism `U_φ : U_n ⟶ U_m` induced by `φ : m ⟶ n`. -/
def simplexMap {f : U ⟶ X} {m n : SimplexCategory} (φ : m ⟶ n) :
    covering f n ⟶ covering f m :=
  ofBasedFunctor
    { toFunctor := reindex φ
      w := rfl }

/-- Simplicial identity: `U_id` is the identity 1-morphism of `U_n`. -/
theorem simplexMap_id (f : U ⟶ X) (n : SimplexCategory) :
    simplexMap (CategoryStruct.id n) = 𝟙 (covering f n) := by
  rfl

/-- Simplicial identity: `U_{φ ≫ ψ} = U_ψ ≫ U_φ`. -/
theorem simplexMap_comp {f : U ⟶ X} {m n p : SimplexCategory} (φ : m ⟶ n) (ψ : n ⟶ p) :
    simplexMap (CategoryStruct.comp φ ψ) =
      (simplexMap ψ ≫ simplexMap φ : covering f p ⟶ covering f m) := by
  rfl

/-- The total-category functor `U ⟶ U_0` sending `u` to `(u, f(u), refl)`. -/
def degreeZeroToFunctor (f : U ⟶ X) :
    U.total ⥤ Simplex.Obj f (SimplexCategory.mk 0) := by
  refine {
    obj u := Simplex.objMk (fun _ ↦ u) ((toFunctor f).obj u) (fun _ ↦ Iso.refl _)
    map φ := Simplex.homMk (fun _ ↦ φ) ((toFunctor f).map φ) ?_
    map_id := ?_
    map_comp := ?_
  }
  · intro i
    change (toFunctor f).map _ ≫ 𝟙 _ = 𝟙 _ ≫ (toFunctor f).map _
    rw [Category.comp_id, Category.id_comp]
  · intro u
    apply Limits.CategoricalPullback.hom_ext
    · rfl
    · exact (toFunctor f).map_id u
  · intro u v w a b
    apply Limits.CategoricalPullback.hom_ext
    · rfl
    · exact (toFunctor f).map_comp a b

/-- The 1-morphism `U ⟶ U_0` sending `u` to `(u, f(u), refl)`. -/
def degreeZeroTo (f : U ⟶ X) : U ⟶ covering f (SimplexCategory.mk 0) :=
  ofBasedFunctor
    { toFunctor := degreeZeroToFunctor f
      w := comm f }

/-- Objectwise isomorphism identifying `(u_0, f(u_0), refl)` with a general object of `U_0`. -/
def degreeZeroObjIso (f : U ⟶ X) (P : Simplex.Obj f (SimplexCategory.mk 0)) :
    (degreeZeroToFunctor f).obj (P.vertices 0) ≅ P := by
  refine {
    hom := Simplex.homMk
      (fun i ↦ eqToHom (congrArg P.vertices (Fin.eq_zero i).symm)) (P.iso 0).hom ?_
    inv := Simplex.homMk
      (fun i ↦ eqToHom (congrArg P.vertices (Fin.eq_zero i))) (P.iso 0).inv ?_
    hom_inv_id := ?_
    inv_hom_id := ?_
  }
  · intro i
    have hi := Fin.eq_zero i
    subst i
    change (toFunctor f).map (𝟙 _) ≫ (P.iso 0).hom = 𝟙 _ ≫ (P.iso 0).hom
    rw [Functor.map_id, Category.id_comp]
  · intro i
    have hi := Fin.eq_zero i
    subst i
    change (toFunctor f).map (𝟙 _) ≫ 𝟙 _ = (P.iso 0).hom ≫ (P.iso 0).inv
    rw [Functor.map_id, Category.comp_id, Iso.hom_inv_id]
  · apply Limits.CategoricalPullback.hom_ext
    · funext i
      have hi := Fin.eq_zero i
      subst i
      change (𝟙 _ : P.vertices 0 ⟶ P.vertices 0) ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    · exact (P.iso 0).hom_inv_id
  · apply Limits.CategoricalPullback.hom_ext
    · funext i
      have hi := Fin.eq_zero i
      subst i
      change (𝟙 _ : P.vertices 0 ⟶ P.vertices 0) ≫ 𝟙 _ = 𝟙 _
      exact Category.id_comp _
    · exact (P.iso 0).inv_hom_id

/-- The degree-zero comparison identifies `f` with `degreeZeroTo ≫ proj`. -/
def degreeZeroTo_proj (f : U ⟶ X) :
    degreeZeroTo f ≫ proj f (SimplexCategory.mk 0) ≅ f := by
  refine BasedFunctorIso.lift
    (BasedNatIso.ofComponents (fun _ ↦ Iso.refl _) ?_ ?_)
  · intro x y a
    change (toFunctor f).map a ≫ 𝟙 _ = 𝟙 _ ≫ (toFunctor f).map a
    rw [Category.comp_id, Category.id_comp]
  · intro x
    change X.p.IsHomLift (𝟙 (U.p.obj x)) (𝟙 ((toFunctor f).obj x))
    have h := Functor.congr_obj (comm f) x
    change X.p.obj ((toFunctor f).obj x) = U.p.obj x at h
    rw [← h]
    infer_instance

universe uA vA uB vB

/-- A fully faithful based functor admitting vertical objectwise comparison isomorphisms
has a quasi-inverse over the base. The inverse maps are supplied by full faithfulness. -/
private theorem basedEquivalenceOfVerticalIso
    {A : BasedCategory.{vA, uA} C} {B : BasedCategory.{vB, uB} C}
    (F : BasedFunctor A B) (hF : F.toFunctor.FullyFaithful)
    (h : ∀ y : B.obj, ∃ x : A.obj, ∃ e : F.obj x ≅ y,
      B.p.IsHomLift (𝟙 (B.p.obj y)) e.hom) : F.IsEquivalence := by
  classical
  choose x e he using h
  letI (y : B.obj) : B.p.IsHomLift (𝟙 (B.p.obj y)) (e y).hom := he y
  let G : B.obj ⥤ A.obj :=
    { obj := x
      map := fun {y z} a ↦ hF.preimage ((e y).hom ≫ a ≫ (e z).inv)
      map_id := fun y ↦ hF.map_injective (by simp)
      map_comp := fun a b ↦ hF.map_injective (by simp) }
  have hG {y z : B.obj} (a : y ⟶ z) :
      A.p.IsHomLift (B.p.map a) (G.map a) := by
    apply (BasedFunctor.isHomLift_iff F _ _).mp
    change B.p.IsHomLift (B.p.map a)
      (F.toFunctor.map (hF.preimage ((e y).hom ≫ a ≫ (e z).inv)))
    rw [hF.map_preimage]
    infer_instance
  letI {y z : B.obj} (a : y ⟶ z) : A.p.IsHomLift (B.p.map a) (G.map a) := hG a
  let H : BasedFunctor B A :=
    { toFunctor := G
      w := by
        refine Functor.ext (fun y ↦ IsHomLift.domain_eq A.p (B.p.map (𝟙 y))
          (G.map (𝟙 y))) ?_
        intro y z a
        exact IsHomLift.fac' A.p (B.p.map a) (G.map a) }
  apply BasedFunctor.IsEquivalence.mk' H
  · apply BasedNatIso.ofComponents
      (fun a ↦ (hF.preimageIso (e (F.obj a))).symm)
    · intro a b k
      apply hF.map_injective
      simp only [Functor.map_comp]
      change F.toFunctor.map k ≫ F.toFunctor.map (hF.preimage (e (F.obj b)).inv) =
        F.toFunctor.map (hF.preimage (e (F.obj a)).inv) ≫
          F.toFunctor.map (hF.preimage ((e (F.obj a)).hom ≫ F.toFunctor.map k ≫
            (e (F.obj b)).inv))
      simp
    · intro a
      apply (BasedFunctor.isHomLift_iff F _ _).mp
      change B.p.IsHomLift (𝟙 (A.p.obj a))
        (F.toFunctor.map (hF.preimage (e (F.obj a)).inv))
      rw [hF.map_preimage]
      have hh : B.p.IsHomLift (𝟙 (B.p.obj (F.obj a))) (e (F.obj a)).inv :=
        inferInstance
      rw [F.w_obj a] at hh
      exact hh
  · apply BasedNatIso.ofComponents e
    · intro y z a
      change F.toFunctor.map (hF.preimage ((e y).hom ≫ a ≫ (e z).inv)) ≫
        (e z).hom = (e y).hom ≫ a
      simp
    · exact he

set_option backward.isDefEq.respectTransparency false in
/-- The 1-morphism `U ⟶ U_0` is an equivalence of categories fibred in groupoids. -/
instance degreeZeroTo_isEquivalence (f : U ⟶ X) :
    BasedFunctor.IsEquivalence (toBasedFunctor (degreeZeroTo f)) := by
  classical
  let F := toBasedFunctor (degreeZeroTo f)
  have hF : F.toFunctor.FullyFaithful :=
    { preimage := fun a ↦ a.vertex 0
      map_preimage := by
        intro u v a
        apply Limits.CategoricalPullback.hom_ext
        · funext i
          have hi := Fin.eq_zero i
          subst i
          rfl
        · have h := a.comm 0
          change (toFunctor f).map (a.vertex 0) ≫ 𝟙 _ = 𝟙 _ ≫ a.apex at h
          change (toFunctor f).map (a.vertex 0) = a.apex
          simpa only [Category.comp_id, Category.id_comp] using h
      preimage_map := fun _ ↦ rfl }
  apply basedEquivalenceOfVerticalIso F hF
  intro P
  let b : U.p.obj (P.vertices 0) ≅ X.p.obj P.apex :=
    (eqToIso ((toBasedFunctor f).w_obj (P.vertices 0))).symm ≪≫
      X.p.mapIso (P.iso 0)
  obtain ⟨u, a, ha⟩ := IsPreFibered.exists_isCartesian U.p rfl b.inv
  letI := ha
  letI : IsIso a := Functor.IsStronglyCartesian.isIso_of_base_isIso U.p b.inv a
  let e : F.obj u ≅ P :=
    (degreeZeroToFunctor f).mapIso (asIso a) ≪≫ degreeZeroObjIso f P
  refine ⟨u, e, ?_⟩
  have hb : X.p.IsHomLift b.hom (P.iso 0).hom := by
    change X.p.IsHomLift
      (eqToHom ((toBasedFunctor f).w_obj (P.vertices 0)).symm ≫
        X.p.map (P.iso 0).hom) (P.iso 0).hom
    infer_instance
  letI := hb
  letI : X.p.IsHomLift b.inv ((toFunctor f).map a) :=
    BasedFunctor.preserves_isHomLift (toBasedFunctor f) b.inv a
  have hv : X.p.IsHomLift (𝟙 (X.p.obj P.apex))
      ((apexFunctor f (SimplexCategory.mk 0)).map e.hom) := by
    change X.p.IsHomLift (𝟙 (X.p.obj P.apex))
      ((toFunctor f).map a ≫ (P.iso 0).hom)
    simpa only [b.inv_hom_id] using
      (inferInstance : X.p.IsHomLift (b.inv ≫ b.hom)
        ((toFunctor f).map a ≫ (P.iso 0).hom))
  letI := hv
  change (projectionFunctor f (SimplexCategory.mk 0)).IsHomLift
    (𝟙 (X.p.obj P.apex)) e.hom
  exact IsHomLift.of_fac' (projectionFunctor f (SimplexCategory.mk 0))
    (𝟙 (X.p.obj P.apex)) e.hom
    (IsHomLift.domain_eq X.p (𝟙 (X.p.obj P.apex))
      ((apexFunctor f (SimplexCategory.mk 0)).map e.hom))
    (IsHomLift.codomain_eq X.p (𝟙 (X.p.obj P.apex))
      ((apexFunctor f (SimplexCategory.mk 0)).map e.hom))
    (IsHomLift.fac' X.p (𝟙 (X.p.obj P.apex))
      ((apexFunctor f (SimplexCategory.mk 0)).map e.hom))

end CategoryTheory.FiberedCategoryOver.Groupoids.Cech
