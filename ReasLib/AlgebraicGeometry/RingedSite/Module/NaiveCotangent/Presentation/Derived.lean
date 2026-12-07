module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Map

/-!
# Derived-category presentation models of the naive cotangent complex

This file keeps a polynomial presentation visible while exposing presentation independence at the
derived-category level. Explicit comparison morphisms belong to the functorial presentation API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Sheaf

noncomputable section

universe c v w

namespace SheafOfModules
namespace RingedSite
namespace NaiveCotangent
variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable {A : Sheaf J CommRingCat.{w}} {B : Under A}

namespace Presentation

/-- The two-term naive cotangent complex associated to the polynomial presentation of `B`
induced by a map from a sheaf of generators. -/
@[stacks 08TL "presentation model", stacks 08TY "presentation model"]
abbrev ofGenerators
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    CochainComplex (SheafOfModules (ringSheaf J B.right)) ℤ :=
  complex (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right

/-- Degree `-1` of a presentation model is the conormal source of its presentation map. -/
theorem ofGenerators_X_negOne
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    (ofGenerators E α).X (-1) =
      conormalSource (FreeAlgebra.evaluation B E α).right := rfl

/-- Degree `0` of a presentation model is its base-changed relative-differentials term. -/
theorem ofGenerators_X_zero
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    (ofGenerators E α).X 0 =
      conormalTensorTerm (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right := rfl

/-- The differential from degree `-1` to degree `0` in a presentation model is its conormal map. -/
theorem ofGenerators_d_negOne_zero
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    (ofGenerators E α).d (-1) 0 =
      differential (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right (-1) := rfl

/-- The map from a chosen free presenting algebra to the canonical free presenting algebra,
obtained by sending each chosen generator to its canonical bracket. -/
noncomputable def toCanonicalMiddle
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    FreeAlgebra.underlying A E ⟶ FreeAlgebra.Presentation.underlying A B :=
  (FreeAlgebra.evaluation (FreeAlgebra.Presentation.obj A B) E
    (α ≫ FreeAlgebra.Presentation.generator A B)).right

/-- The coefficient square for the map from a chosen presentation to the canonical presentation
commutes. -/
theorem toCanonicalMiddle_baseSq
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    CommSq (𝟙 A) (FreeAlgebra.base A E) (FreeAlgebra.Presentation.base A B)
      (toCanonicalMiddle E α) := by
  exact ⟨by
    simpa only [Category.id_comp, toCanonicalMiddle, FreeAlgebra.base,
      FreeAlgebra.Presentation.base, FreeAlgebra.Presentation.underlying] using
      (FreeAlgebra.evaluation
        (FreeAlgebra.Presentation.obj A B) E
        (α ≫ FreeAlgebra.Presentation.generator A B)).w.symm⟩

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Evaluation recovers the assigned generators by the two defining adjunctions. -/
theorem evaluation_generator_eq
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    FreeAlgebra.generator A E ≫
      (sheafForget J).map (FreeAlgebra.evaluation B E α).right = α := FreeAlgebra.evaluation_generator B E α

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The two free adjunctions identify algebra maps with their generator assignments. Keeping
this conversion separate avoids reducing both adjunctions in the presentation comparison. -/
private theorem polynomialHom_ext
    (E : Sheaf J (Type w)) (g h : FreeAlgebra.obj A E ⟶ B)
    (hgen : FreeAlgebra.generator A E ≫ (sheafForget J).map g.right =
      FreeAlgebra.generator A E ≫ (sheafForget J).map h.right) : g = h := by
  letI : CategoryTheory.Limits.HasBinaryCoproducts (Sheaf J CommRingCat.{w}) :=
    CategoryTheory.Sheaf.instHasColimitsOfShape
  exact CategoryTheory.Sheaf.FreeAlgebra.hom_ext g h hgen

/-- The evaluation square for the map from a chosen presentation to the canonical presentation
commutes. -/
theorem toCanonicalMiddle_targetSq
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    CommSq (toCanonicalMiddle E α) (FreeAlgebra.evaluation B E α).right
      (FreeAlgebra.Presentation.map A B) (𝟙 B.right) := by
  let e := FreeAlgebra.evaluation (FreeAlgebra.Presentation.obj A B) E
    (α ≫ FreeAlgebra.Presentation.generator A B)
  let q := FreeAlgebra.Presentation.hom A B
  let r := FreeAlgebra.evaluation B E α
  have h : e ≫ q = r := by
    apply polynomialHom_ext E
    change FreeAlgebra.generator A E ≫
      (sheafForget J).map (e.right ≫ q.right) = _
    rw [Functor.map_comp, ← Category.assoc]
    rw [show FreeAlgebra.generator A E ≫ (sheafForget J).map e.right =
      α ≫ FreeAlgebra.Presentation.generator A B from evaluation_generator_eq E _]
    rw [Category.assoc,
      show FreeAlgebra.Presentation.generator A B ≫ (sheafForget J).map q.right =
        𝟙 _ from evaluation_generator_eq _ _, Category.comp_id]
    exact (evaluation_generator_eq E α).symm
  refine ⟨?_⟩
  rw [Category.comp_id]
  change e.right ≫ q.right = r.right
  exact congrArg Under.Hom.right h

/-- The canonical morphism from a chosen polynomial presentation to the canonical polynomial
presentation. -/
@[stacks 08TL "comparison of presentations", stacks 08TY "comparison of presentations"]
noncomputable def toCanonicalHom
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    Hom (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right
      (FreeAlgebra.Presentation.base A B) (FreeAlgebra.Presentation.map A B) where
  base := 𝟙 A
  middle := toCanonicalMiddle E α
  target := 𝟙 B.right
  baseSq := toCanonicalMiddle_baseSq E α
  targetSq := toCanonicalMiddle_targetSq E α

/-- The explicit cochain map from a chosen presentation model to the canonical naive cotangent
complex. -/
@[stacks 08TL "comparison map", stacks 08TY "comparison map"]
noncomputable def toCanonicalMap
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    ofGenerators E α ⟶ NaiveCotangent.obj A B :=
  (extendComplexIdIso B.right).inv.app (ofGenerators E α) ≫
    Hom.map (toCanonicalHom E α)

/-- Relabel a polynomial presentation along a map of generator sheaves. -/
def reindexMiddle
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E) :
    FreeAlgebra.underlying A E' ⟶ FreeAlgebra.underlying A E :=
  (FreeAlgebra.evaluation (FreeAlgebra.obj A E) E'
    (g ≫ FreeAlgebra.generator A E)).right

/-- Relabelling preserves the coefficient map. -/
theorem reindexMiddle_baseSq
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E) :
    CommSq (𝟙 A) (FreeAlgebra.base A E') (FreeAlgebra.base A E)
      (reindexMiddle g) := by
  exact ⟨by simpa only [Category.id_comp, reindexMiddle, FreeAlgebra.base] using
    (FreeAlgebra.evaluation_base (FreeAlgebra.obj A E) E'
      (g ≫ FreeAlgebra.generator A E)).symm⟩


section LocalImage

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The local image of a ring-sheaf map is a subring: binary operations use
an intersection of the two covering image sieves. -/
private def localImageSubring {X Y : Sheaf J CommRingCat.{w}} (f : X ⟶ Y)
    (U : Cᵒᵖ) : Subring (Y.obj.obj U) where
  carrier := {x | Presheaf.imageSieve f.hom x ∈ J U.unop}
  zero_mem' := by
    change Presheaf.imageSieve f.hom 0 ∈ J U.unop
    rw [← map_zero (f.hom.app U).hom]
    simpa only [Presheaf.imageSieve_app f.hom (0 : X.obj.obj U)] using J.top_mem U.unop

  one_mem' := by
    change Presheaf.imageSieve f.hom 1 ∈ J U.unop
    rw [← map_one (f.hom.app U).hom]
    simpa only [Presheaf.imageSieve_app f.hom (1 : X.obj.obj U)] using J.top_mem U.unop
  add_mem' := by
    intro x y hx hy
    apply J.superset_covering _ (J.intersection_covering hx hy)
    rintro V i ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a + b, by simp only [map_add, ha, hb]⟩
  mul_mem' := by
    intro x y hx hy
    apply J.superset_covering _ (J.intersection_covering hx hy)
    rintro V i ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a * b, by simp only [map_mul, ha, hb]⟩
  neg_mem' := by
    intro x hx
    apply J.superset_covering _ hx
    rintro V i ⟨a, ha⟩
    exact ⟨-a, by simp only [map_neg, ha]⟩

private def localImagePresheaf {X Y : Sheaf J CommRingCat.{w}} (f : X ⟶ Y) :
    Cᵒᵖ ⥤ CommRingCat.{w} where
  obj U := CommRingCat.of (localImageSubring f U)
  map {U V} i := CommRingCat.ofHom
    (((Y.obj.map i).hom.comp (localImageSubring f U).subtype).codRestrict
      (localImageSubring f V) (fun x ↦ by
        change Presheaf.imageSieve f.hom (Y.obj.map i x.val) ∈ J V.unop
        exact (Presheaf.pullback_imageSieve f.hom x.val i.unop) ▸
          J.pullback_stable i.unop x.property))
  map_id U := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (Y.obj.map_id U) x.val)
  map_comp i j := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact Subtype.ext (ConcreteCategory.congr_hom (Y.obj.map_comp i j) x.val)

private def localImageSheaf {X Y : Sheaf J CommRingCat.{w}} (f : X ⟶ Y) :
    Sheaf J CommRingCat.{w} :=
  ⟨localImagePresheaf f, by
    have h : Presheaf.IsSheaf J (localImagePresheaf f ⋙ CategoryTheory.forget CommRingCat.{w}) :=
      (isSheaf_iff_isSheaf_of_type J _).2 ( (Subfunctor.range (Functor.whiskerRight f.hom (CategoryTheory.forget CommRingCat))).sheafify_isSheaf
      ((isSheaf_iff_isSheaf_of_type J _).1 ((sheafForget J).obj Y).property))
    rw [Presheaf.isSheaf_iff_isLimit] at h ⊢
    intro U S hS
    obtain ⟨t⟩ := h S hS
    let D := S.arrows.diagram.op ⋙ localImagePresheaf f
    letI : HasLimit (D ⋙ CategoryTheory.forget CommRingCat.{w}) := ⟨⟨_, t⟩⟩
    letI : Small.{w} (D ⋙ CategoryTheory.forget CommRingCat.{w}).sections :=
      (Limits.Types.hasLimit_iff_small_sections _).1 inferInstance
    letI : PreservesLimit D (CategoryTheory.forget CommRingCat.{w}) :=
      preservesLimit_of_preserves_limit_cone (CommRingCat.limitConeIsLimit D)
        (Limits.Types.Small.limitConeIsLimit _)
    letI := reflectsLimit_of_reflectsIsomorphisms D (CategoryTheory.forget CommRingCat.{w})
    exact ⟨isLimitOfReflects (CategoryTheory.forget CommRingCat.{w}) t⟩⟩

private def localImageι {X Y : Sheaf J CommRingCat.{w}} (f : X ⟶ Y) :
    localImageSheaf f ⟶ Y :=
  ⟨{ app U := CommRingCat.ofHom (localImageSubring f U).subtype }⟩

private def localImageGeneratorLift {X Y : Sheaf J CommRingCat.{w}}
    (f : X ⟶ Y) {E' E : Sheaf J (Type w)}
    (e' : E' ⟶ (sheafForget J).obj X) (e : E ⟶ (sheafForget J).obj Y)
    (g : E' ⟶ E) [IsLocallySurjective g]
    (h : e' ≫ (sheafForget J).map f = g ≫ e) :
    E ⟶ (sheafForget J).obj (localImageSheaf f) := ⟨{
  app U := ↾fun x ↦ ⟨e.hom.app U x, by
    change Presheaf.imageSieve f.hom (e.hom.app U x) ∈ J U.unop
    apply J.superset_covering _ (Presheaf.imageSieve_mem J g.hom x)
    rintro V i ⟨y, hy⟩
    refine ⟨e'.hom.app _ y, ?_⟩
    exact (congrArg (fun k ↦ k.hom.app (Opposite.op V) y) h).trans
      ((congrArg (e.hom.app _) hy).trans (NatTrans.naturality_apply e.hom i.op x))⟩
  naturality {U V} i := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change e.hom.app V (E.obj.map i x) = Y.obj.map i (e.hom.app U x)
    exact NatTrans.naturality_apply e.hom i x }⟩

set_option maxHeartbeats 400000 in
/-- A locally surjective relabelling induces a locally surjective map on free
algebras. The local image is a ring subsheaf containing all coefficients and
all generators, so the free-algebra universal property makes it the whole sheaf.
This argument needs no compatibility assumption for ring-valued sheafification. -/
theorem reindexMiddle_isLocallySurjective
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E) [IsLocallySurjective g] :
    IsLocallySurjective (reindexMiddle (A := A) g) := by
  let f := reindexMiddle (A := A) g
  let I := localImageSheaf f
  let ι := localImageι f
  have hb := (reindexMiddle_baseSq (A := A) g).w
  have hg := FreeAlgebra.evaluation_generator (FreeAlgebra.obj A E) E'
    (g ≫ FreeAlgebra.generator A E)
  let b : A ⟶ I := ⟨{
    app U := CommRingCat.ofHom (((FreeAlgebra.base A E).hom.app U).hom.codRestrict
      (localImageSubring f U) (fun a ↦ by
        change Presheaf.imageSieve f.hom ((FreeAlgebra.base A E).hom.app U a) ∈ J U.unop
        have h : (FreeAlgebra.base A E).hom.app U a =
            f.hom.app U ((FreeAlgebra.base A E').hom.app U a) := by
          exact congrArg (fun k ↦ k.hom.app U a) hb
        rw [h]
        simpa only [Presheaf.imageSieve_app f.hom ((FreeAlgebra.base A E').hom.app U a)]
          using J.top_mem U.unop))
    naturality {U V} i := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      exact Subtype.ext (NatTrans.naturality_apply (FreeAlgebra.base A E).hom i a) }⟩
  let e : E ⟶ (sheafForget J).obj I :=
    localImageGeneratorLift f (FreeAlgebra.generator A E') (FreeAlgebra.generator A E) g hg
  let r : FreeAlgebra.underlying A E ⟶ I := (FreeAlgebra.evaluation (Under.mk b) E e).right
  have hr : r ≫ ι = 𝟙 (FreeAlgebra.underlying A E) := by
    have h := CategoryTheory.Sheaf.FreeAlgebra.hom_ext
      (Under.homMk (r ≫ ι) (by
        rw [← Category.assoc, FreeAlgebra.evaluation_base]
        rfl)) (𝟙 (FreeAlgebra.obj A E)) (by
          change FreeAlgebra.generator A E ≫ (sheafForget J).map (r ≫ ι) =
            FreeAlgebra.generator A E ≫ (sheafForget J).map (𝟙 _)
          rw [Functor.map_comp, ← Category.assoc]
          have he : FreeAlgebra.generator A E ≫ (sheafForget J).map r = e :=
            FreeAlgebra.evaluation_generator (Under.mk b) E e
          rw [he, CategoryTheory.Functor.map_id, Category.comp_id]
          rfl)
    exact congrArg Under.Hom.right h
  constructor
  intro U x
  have hx := (r.hom.app (Opposite.op U) x).property
  have heq : (r.hom.app (Opposite.op U) x).val = x :=
    congrArg (fun k ↦ k.hom.app (Opposite.op U) x) hr
  change Presheaf.imageSieve f.hom x ∈ J U
  rwa [heq] at hx

end LocalImage

/-- Relabelling followed by evaluation is evaluation at the relabelled assignment. -/
theorem reindexMiddle_evaluation
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    reindexMiddle g ≫ (FreeAlgebra.evaluation B E α).right =
      (FreeAlgebra.evaluation B E' (g ≫ α)).right := by
  apply FreeAlgebra.evaluation_unique
  · rw [← Category.assoc]
    change (FreeAlgebra.base A E' ≫ reindexMiddle g) ≫ _ = _
    rw [← (reindexMiddle_baseSq g).w, Category.id_comp]
    exact FreeAlgebra.evaluation_base B E α
  · rw [Functor.map_comp, ← Category.assoc]
    change (FreeAlgebra.generator A E' ≫
      (sheafForget J).map
        (FreeAlgebra.evaluation (FreeAlgebra.obj A E) E'
          (g ≫ FreeAlgebra.generator A E)).right) ≫ _ = _
    rw [FreeAlgebra.evaluation_generator, Category.assoc,
      FreeAlgebra.evaluation_generator]

/-- The morphism of presentations induced by relabelling generators. -/
def reindexHom
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    Hom (FreeAlgebra.base A E') (FreeAlgebra.evaluation B E' (g ≫ α)).right
      (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right where
  base := 𝟙 A
  middle := reindexMiddle g
  target := 𝟙 B.right
  baseSq := reindexMiddle_baseSq g
  targetSq := ⟨by simpa using reindexMiddle_evaluation g α⟩

/-- The comparison of presentation complexes induced by relabelling generators.
The conormal and differential maps are those of the existing presentation API. -/
def reindexMap
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    ofGenerators E' (g ≫ α) ⟶ ofGenerators E α :=
  (extendComplexIdIso B.right).inv.app _ ≫ Hom.map (reindexHom g α)

/-- Relabelling commutes with the specified map to the canonical presenting algebra. -/
theorem reindexMiddle_toCanonicalMiddle
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    reindexMiddle g ≫ toCanonicalMiddle E α = toCanonicalMiddle E' (g ≫ α) := by
  apply FreeAlgebra.evaluation_unique
  · rw [← Category.assoc, ← (reindexMiddle_baseSq g).w, Category.id_comp]
    exact FreeAlgebra.evaluation_base (FreeAlgebra.Presentation.obj A B) E
      (α ≫ FreeAlgebra.Presentation.generator A B)
  · rw [Functor.map_comp, ← Category.assoc]
    change (FreeAlgebra.generator A E' ≫ (sheafForget J).map
      (FreeAlgebra.evaluation (FreeAlgebra.obj A E) E'
        (g ≫ FreeAlgebra.generator A E)).right) ≫ _ = _
    rw [FreeAlgebra.evaluation_generator, Category.assoc]
    change g ≫ (FreeAlgebra.generator A E ≫ (sheafForget J).map
      (FreeAlgebra.evaluation (FreeAlgebra.Presentation.obj A B) E
        (α ≫ FreeAlgebra.Presentation.generator A B)).right) = _
    rw [FreeAlgebra.evaluation_generator, Category.assoc]

/-- Compatibility with the canonical comparison already holds as a morphism
of presentations, before applying the conormal-complex construction. -/
theorem reindexHom_comp_toCanonicalHom
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    (reindexHom g α).comp (toCanonicalHom E α) = toCanonicalHom E' (g ≫ α) := by
  apply Hom.ext
  · exact Category.id_comp _
  · exact reindexMiddle_toCanonicalMiddle g α
  · exact Category.id_comp _

/-- Equality of presentations induces heterogeneous equality before fixing scalar extension. -/
private theorem map_heq_of_eq
    {P P' : Sheaf J CommRingCat.{w}} {φ : A ⟶ P} {α : P ⟶ B.right}
    {φ' : A ⟶ P'} {α' : P' ⟶ B.right}
    {f g : Hom φ α φ' α'} (h : f = g) : HEq (Hom.map f) (Hom.map g) := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Relabelling commutes with the canonical comparison of complexes. -/
theorem reindexMap_comp_toCanonicalMap
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    reindexMap g α ≫ toCanonicalMap E α = toCanonicalMap E' (g ≫ α) := by
  have h : Hom.map (reindexHom g α) =
      (extendComplexCompIso (𝟙 B.right) (𝟙 B.right)).inv.app
          (ofGenerators E' (g ≫ α)) ≫
        (extendComplex (𝟙 B.right)).map (Hom.map (reindexHom g α)) ≫
          (extendComplexIdIso B.right).hom.app (ofGenerators E α) := by
    have hc := Hom.map_comp (reindexHom g α)
      (Hom.id (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right)
    have hi : Hom.map ((reindexHom g α).comp
        (Hom.id (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right)) =
        Hom.map (reindexHom g α) :=
      eq_of_heq (map_heq_of_eq (Hom.comp_id (reindexHom g α)))
    rw [hi, Hom.map_id] at hc
    exact hc
  have h' : Hom.map (reindexHom g α) ≫
      (extendComplexIdIso B.right).inv.app (ofGenerators E α) =
      (extendComplexCompIso (𝟙 B.right) (𝟙 B.right)).inv.app
          (ofGenerators E' (g ≫ α)) ≫
        (extendComplex (𝟙 B.right)).map (Hom.map (reindexHom g α)) := by
    simpa only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] using
      congrArg (fun k ↦ k ≫
        (extendComplexIdIso B.right).inv.app (ofGenerators E α)) h
  have hk : Hom.map (toCanonicalHom E' (g ≫ α)) =
      (extendComplexCompIso (𝟙 B.right) (𝟙 B.right)).inv.app
          (ofGenerators E' (g ≫ α)) ≫
        (extendComplex (𝟙 B.right)).map (Hom.map (reindexHom g α)) ≫
          Hom.map (toCanonicalHom E α) := by
    have hc := Hom.map_comp (reindexHom g α) (toCanonicalHom E α)
    have hi : Hom.map ((reindexHom g α).comp (toCanonicalHom E α)) =
        Hom.map (toCanonicalHom E' (g ≫ α)) :=
      eq_of_heq (map_heq_of_eq (reindexHom_comp_toCanonicalHom g α))
    rw [hi] at hc
    exact hc
  change ((extendComplexIdIso B.right).inv.app (ofGenerators E' (g ≫ α)) ≫
      Hom.map (reindexHom g α)) ≫
      ((extendComplexIdIso B.right).inv.app (ofGenerators E α) ≫
        Hom.map (toCanonicalHom E α)) =
      (extendComplexIdIso B.right).inv.app (ofGenerators E' (g ≫ α)) ≫
        Hom.map (toCanonicalHom E' (g ≫ α))
  calc
    _ = (extendComplexIdIso B.right).inv.app _ ≫
        (Hom.map (reindexHom g α) ≫
          (extendComplexIdIso B.right).inv.app (ofGenerators E α)) ≫
        Hom.map (toCanonicalHom E α) := by simp only [Category.assoc]
    _ = _ := by
      rw [h']
      simp only [Category.assoc]
      exact congrArg (fun k ↦ (extendComplexIdIso B.right).inv.app _ ≫ k) hk.symm

/-- The degree-zero comparison is the differential map of the relabelled presentation. -/
theorem reindexMap_f_zero
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    (reindexMap g α).f 0 =
      ((extendComplexIdIso B.right).inv.app (ofGenerators E' (g ≫ α))).f 0 ≫
        Hom.Differentials.map (reindexHom g α) := rfl

/-- The degreewise map of `toCanonicalMap` is the identity-extension comparison followed by
the corresponding component of the presentation map. -/
theorem toCanonicalMap_f
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) (n : ℤ) :
    (toCanonicalMap E α).f n =
      ((extendComplexIdIso B.right).inv.app (ofGenerators E α)).f n ≫
        (Hom.map (toCanonicalHom E α)).f n := rfl

/-- In degree `-1`, `toCanonicalMap` is the identity-extension comparison followed by the
conormal-term map of the canonical presentation morphism. -/
@[stacks 08TL "comparison in degree -1", stacks 08TY "comparison in degree -1"]
theorem toCanonicalMap_f_negOne
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    (toCanonicalMap E α).f (-1) =
      ((extendComplexIdIso B.right).inv.app (ofGenerators E α)).f (-1) ≫
        Hom.Conormal.map (toCanonicalHom E α) := by
  rw [toCanonicalMap_f]
  rfl

/-- In degree `0`, `toCanonicalMap` is the identity-extension comparison followed by the
differential-term map of the canonical presentation morphism. -/
@[stacks 08TL "comparison in degree 0", stacks 08TY "comparison in degree 0"]
theorem toCanonicalMap_f_zero
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    (toCanonicalMap E α).f 0 =
      ((extendComplexIdIso B.right).inv.app (ofGenerators E α)).f 0 ≫
        Hom.Differentials.map (toCanonicalHom E α) := by
  rw [toCanonicalMap_f]
  rfl

/-- The equality-induced differentials isomorphism has the expected forward map. -/
private theorem differentialsIso_hom_eqToHom :
    (NaiveCotangent.differentialsIso A B).hom =
      eqToHom (congrArg relativeDifferentials (FreeAlgebra.Presentation.base_map A B)) := rfl

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The degree-zero comparison respects the conormal projections to `Ω(B/A)`.
This is the general presentation calculation applied to the actual canonical comparison. -/
theorem toCanonicalMap_f_zero_comp_conormalToDifferentials
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    (toCanonicalMap E α).f 0 ≫
        conormalToDifferentials (FreeAlgebra.Presentation.base A B)
          (FreeAlgebra.Presentation.map A B) ≫ (NaiveCotangent.differentialsIso A B).hom =
      conormalToDifferentials (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right ≫
        eqToHom (congrArg relativeDifferentials (FreeAlgebra.evaluation_base B E α)) := by
  rw [toCanonicalMap_f_zero, differentialsIso_hom_eqToHom]
  dsimp only [toCanonicalHom]
  exact Hom.Differentials.complex_component_comp_conormalToDifferentials
    (toCanonicalMiddle E α) (toCanonicalMiddle_baseSq E α)
    (toCanonicalMiddle_targetSq E α) B.hom
    (FreeAlgebra.evaluation_base B E α) (FreeAlgebra.Presentation.base_map A B)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The specified comparison to the canonical presentation commutes with the
conormal augmentations, after identifying their relative-differentials targets. -/
theorem toCanonicalMap_comp_augmentation
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    toCanonicalMap E α ≫ NaiveCotangent.augmentation A B =
      augmentation (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right ≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
          (eqToHom (congrArg relativeDifferentials (FreeAlgebra.evaluation_base B E α))) := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, NaiveCotangent.augmentation_f_zero,
    augmentation_f_zero, HomologicalComplex.single_map_f_self]
  change (toCanonicalMap E α).f 0 ≫
      (conormalToDifferentials (FreeAlgebra.Presentation.base A B)
        (FreeAlgebra.Presentation.map A B) ≫ (NaiveCotangent.differentialsIso A B).hom) =
    conormalToDifferentials (FreeAlgebra.base A E) (FreeAlgebra.evaluation B E α).right ≫
      (𝟙 _ ≫ eqToHom (congrArg relativeDifferentials
        (FreeAlgebra.evaluation_base B E α)) ≫ 𝟙 _)
  simpa only [Category.id_comp, Category.comp_id, Category.assoc] using
    toCanonicalMap_f_zero_comp_conormalToDifferentials E α

/-- The specified presentation comparison induces an isomorphism on degree-zero homology.
The proof uses the conormal augmentations and does not use the quasi-isomorphism assertion. -/
@[stacks 08TY "degree-zero comparison"]
theorem toCanonicalMap_homology_zero_isIso
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    IsIso (HomologicalComplex.homologyMap (toCanonicalMap E α) 0) := by
  haveI : IsIso (HomologicalComplex.homologyMap
      (toCanonicalMap E α ≫ NaiveCotangent.augmentation A B) 0) := by
    rw [toCanonicalMap_comp_augmentation, HomologicalComplex.homologyMap_comp]
    infer_instance
  haveI : IsIso (HomologicalComplex.homologyMap (toCanonicalMap E α) 0 ≫
      HomologicalComplex.homologyMap (NaiveCotangent.augmentation A B) 0) := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      (inferInstance : IsIso (HomologicalComplex.homologyMap
        (toCanonicalMap E α ≫ NaiveCotangent.augmentation A B) 0))
  exact IsIso.of_isIso_comp_right
    (HomologicalComplex.homologyMap (toCanonicalMap E α) 0)
    (HomologicalComplex.homologyMap (NaiveCotangent.augmentation A B) 0)

variable [HasDerivedCategory (SheafOfModules (ringSheaf J B.right))]

/-- The canonical comparison in the derived category from a chosen presentation model to the
canonical naive cotangent complex. -/
@[stacks 08TL "derived comparison morphism", stacks 08TY "derived comparison morphism"]
noncomputable def derivedComparison
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    DerivedCategory.Q.obj (ofGenerators E α) ⟶
      DerivedCategory.Q.obj (NaiveCotangent.obj A B) :=
  DerivedCategory.Q.map (toCanonicalMap E α)

/-- The derived comparison is the image of the explicit presentation comparison map. -/
@[simp]
theorem derivedComparison_spec
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    derivedComparison E α = DerivedCategory.Q.map (toCanonicalMap E α) := rfl

/-- The canonical comparison of a locally surjective polynomial presentation is a
quasi-isomorphism. -/
instance toCanonicalMap_quasiIso
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    QuasiIso (toCanonicalMap E α) := sorry

/-- Relabelling is compatible with the comparison in the derived category. -/
theorem reindexMap_comp_derivedComparison
    {E' E : Sheaf J (Type w)} (g : E' ⟶ E)
    (α : E ⟶ FreeAlgebra.Presentation.generators B) :
    DerivedCategory.Q.map (reindexMap g α) ≫ derivedComparison E α =
      derivedComparison E' (g ≫ α) := by
  rw [derivedComparison_spec, ← Functor.map_comp,
    reindexMap_comp_toCanonicalMap, derivedComparison_spec]

/-- A locally surjective polynomial presentation gives an invertible canonical comparison in the
derived category. -/
instance derivedComparison_isIso
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    IsIso (derivedComparison E α) :=
  Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (toCanonicalMap E α) (toCanonicalMap_quasiIso E α)

/-- The inverse of the canonical derived comparison, using a supplied quasi-isomorphism proof. -/
noncomputable def derivedComparisonInvOf
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    (hq : QuasiIso (toCanonicalMap E α)) :
    DerivedCategory.Q.obj (NaiveCotangent.obj A B) ⟶
      DerivedCategory.Q.obj (ofGenerators E α) :=
  (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (toCanonicalMap E α) hq).inv

/-- The canonical derived comparison followed by its certified inverse is the identity. -/
theorem derivedComparison_comp_derivedComparisonInvOf
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    (hq : QuasiIso (toCanonicalMap E α)) :
    derivedComparison E α ≫ derivedComparisonInvOf E α hq = 𝟙 _ := by
  exact (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (toCanonicalMap E α) hq).hom_inv_id

/-- The certified inverse followed by the canonical derived comparison is the identity. -/
theorem derivedComparisonInvOf_comp_derivedComparison
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    (hq : QuasiIso (toCanonicalMap E α)) :
    derivedComparisonInvOf E α hq ≫ derivedComparison E α = 𝟙 _ := by
  exact (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (toCanonicalMap E α) hq).inv_hom_id

/-- The explicit inverse of the derived presentation comparison. -/
@[stacks 08TL "derived comparison inverse", stacks 08TY "derived comparison inverse"]
noncomputable def derivedComparisonInv
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    DerivedCategory.Q.obj (NaiveCotangent.obj A B) ⟶
      DerivedCategory.Q.obj (ofGenerators E α) :=
  derivedComparisonInvOf E α (toCanonicalMap_quasiIso E α)

/-- The derived presentation comparison followed by its explicit inverse is the identity. -/
@[simp, stacks 08TL "derived comparison forward-inverse law",
  stacks 08TY "derived comparison forward-inverse law"]
theorem derivedComparison_comp_derivedComparisonInv
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    derivedComparison E α ≫ derivedComparisonInv E α = 𝟙 _ := by
  exact (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (toCanonicalMap E α) (toCanonicalMap_quasiIso E α)).hom_inv_id

/-- The explicit inverse followed by the derived presentation comparison is the identity. -/
@[simp, stacks 08TL "derived comparison inverse-forward law",
  stacks 08TY "derived comparison inverse-forward law"]
theorem derivedComparisonInv_comp_derivedComparison
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    derivedComparisonInv E α ≫ derivedComparison E α = 𝟙 _ := by
  exact (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (toCanonicalMap E α) (toCanonicalMap_quasiIso E α)).inv_hom_id

/-- The canonical derived isomorphism from a polynomial presentation whose evaluation map is
locally surjective to the naive cotangent complex. -/
@[stacks 08TL "evaluation-surjective comparison",
  stacks 08TY "evaluation-surjective comparison"]
noncomputable def derivedComparisonIso
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    DerivedCategory.Q.obj (ofGenerators E α) ≅
      DerivedCategory.Q.obj (NaiveCotangent.obj A B) :=
  { hom := derivedComparison E α
    inv := derivedComparisonInv E α
    hom_inv_id := derivedComparison_comp_derivedComparisonInv E α
    inv_hom_id := derivedComparisonInv_comp_derivedComparison E α }

/-- The forward map of the derived presentation isomorphism is the canonical comparison. -/
@[simp]
theorem derivedComparisonIso_hom
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    (derivedComparisonIso E α).hom = derivedComparison E α := rfl

/-- The inverse of the derived presentation isomorphism is the named explicit inverse. -/
@[simp, stacks 08TL "derived comparison isomorphism inverse",
  stacks 08TY "derived comparison isomorphism inverse"]
theorem derivedComparisonIso_inv
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    (derivedComparisonIso E α).inv = derivedComparisonInv E α := rfl

/-- A locally surjective family of generators gives a canonical derived identification of its
polynomial presentation model with the naive cotangent complex. -/
@[stacks 08TL, stacks 08TY]
noncomputable def ofGeneratorsIso
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective α] :
    DerivedCategory.Q.obj (ofGenerators E α) ≅
      DerivedCategory.Q.obj (NaiveCotangent.obj A B) :=
  derivedComparisonIso E α

/-- The forward map of the generator-presentation isomorphism is the canonical derived
comparison. -/
@[simp]
theorem ofGeneratorsIso_hom
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective α] :
    (ofGeneratorsIso E α).hom = derivedComparison E α := rfl

/-- Compatibility corollary: a locally surjective polynomial presentation computes the
canonical naive cotangent complex in the derived category of `B`-module sheaves. -/
@[stacks 08TL "existence corollary", stacks 08TY "existence corollary"]
theorem isIsomorphic
    (E : Sheaf J (Type w))
    (α : E ⟶ FreeAlgebra.Presentation.generators B)
    [Sheaf.IsLocallySurjective (FreeAlgebra.evaluation B E α).right] :
    IsIsomorphic
      (DerivedCategory.Q.obj (ofGenerators E α))
      (DerivedCategory.Q.obj (NaiveCotangent.obj A B)) := ⟨derivedComparisonIso E α⟩

end Presentation

end NaiveCotangent
end RingedSite
end SheafOfModules
-- The complex terms and differential are explicit; only their Prop-valued laws may use `sorryAx`.
