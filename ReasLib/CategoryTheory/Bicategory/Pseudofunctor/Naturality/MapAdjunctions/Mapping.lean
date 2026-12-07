module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseAdjunction.Action.Coherence
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseAdjunction.Action.Modification
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseAdjunction.Constructors

/-!
# Pointwise comparison data for mapped adjunctions

The hom-category action and comparison isomorphisms underlying the canonical action on
adjunctions between pseudofunctors.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

section MapAdjunctionsNaturality

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]

/-- The image of a pseudofunctor, regarded as an object of the adjunction bicategory, under
the canonical action on adjunctions. -/
@[stacks 0040 "object action on adjunctions between pseudofunctors"]
def mapAdjunctions.object
    (F : Bicategory.Adj (Pseudofunctor B D)) :
    Pseudofunctor (Bicategory.Adj B) (Bicategory.Adj D) :=
  F.obj.mapAdj

/-- The pointwise adjunction obtained from an adjunction between strong transformations. -/
@[stacks 0040 "pointwise adjunction between mapped pseudofunctors"]
def mapAdjunctions.pointwiseAdjunction
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G) :
    StrongTrans.PointwiseAdjunction f.l :=
  StrongTrans.PointwiseAdjunction.ofAdjunction f.adj

/-- The chosen pointwise right adjoint is the corresponding component of the right adjoint
strong transformation. -/
@[simp]
theorem mapAdjunctions.pointwiseAdjunction.rightApp
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    (a : B) :
    (mapAdjunctions.pointwiseAdjunction f).rightApp a =
      f.r.app a := by rfl

/-- The chosen pointwise adjunction is obtained by strict evaluation of the original
adjunction. -/
@[simp]
theorem mapAdjunctions.pointwiseAdjunction.adj
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    (a : B) :
    (mapAdjunctions.pointwiseAdjunction f).adj a =
      (evaluationAt D a).mapAdjunction f.adj := by rfl

/-- An adjunction between strong transformations induces a strong transformation between
their canonical actions on adjunctions. -/
@[stacks 0040 "morphism action on adjunctions between pseudofunctors"]
def mapAdjunctions.hom
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G) :
    mapAdjunctions.object F ⟶ mapAdjunctions.object G :=
  (mapAdjunctions.pointwiseAdjunction f).mapAdj

/-- The component of the induced strong transformation is the evaluated component
adjunction. -/
@[simp]
theorem mapAdjunctions.hom.app
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    (a : Bicategory.Adj B) :
    (mapAdjunctions.hom f).app a =
      (mapAdjunctions.pointwiseAdjunction f).app a.obj := by rfl

/-- The left adjoint of an induced component is the corresponding component of the original
left adjoint strong transformation. -/
@[simp]
theorem mapAdjunctions.hom.app.l
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    (a : Bicategory.Adj B) :
    ((mapAdjunctions.hom f).app a).l =
      f.l.app a.obj := by rfl

/-- The right adjoint of an induced component is the corresponding component of the original
right adjoint strong transformation. -/
@[simp]
theorem mapAdjunctions.hom.app.r
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    (a : Bicategory.Adj B) :
    ((mapAdjunctions.hom f).app a).r =
      f.r.app a.obj := by rfl

/-- The left-adjoint naturality cell of an induced strong transformation is the evaluated
naturality cell of the original left adjoint transformation. -/
@[simp]
theorem mapAdjunctions.hom.naturality.τl.forward
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    {a b : Bicategory.Adj B} (g : a ⟶ b) :
    ((mapAdjunctions.hom f).naturality g).hom.τl =
      (f.l.naturality g.l).hom := by rfl

/-- The inverse left-adjoint naturality cell of an induced strong transformation. -/
@[simp]
theorem mapAdjunctions.hom.naturality.τl.backward
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    {a b : Bicategory.Adj B} (g : a ⟶ b) :
    ((mapAdjunctions.hom f).naturality g).inv.τl =
      (f.l.naturality g.l).inv := by rfl

/-- Naturality of the unit of an adjunction of strong transformations identifies
its pointwise mate with the inverse naturality cell of the right adjoint. -/
theorem mapAdjunctions.mate_naturality_ofAdjunction
    {F G : Pseudofunctor B D} {η : F ⟶ G} {θ : G ⟶ F}
    (adj : η ⊣ θ) {a b : B} (u : a ⟶ b) :
    Bicategory.mateEquiv ((evaluationAt D a).mapAdjunction adj)
      ((evaluationAt D b).mapAdjunction adj) (η.naturality u).hom =
      (θ.naturality u).inv := by
  have hu (x : B) : ((evaluationAt D x).mapAdjunction adj).unit =
      adj.unit.as.app x := by
    change 𝟙 _ ≫ adj.unit.as.app x ≫ 𝟙 _ = _
    simp
  rw [Bicategory.mateEquiv_eq_iff, Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₂_apply, hu, hu]
  change
    (λ_ (F.map u)).inv ≫ adj.unit.as.app a ▷ F.map u ≫
        (α_ (η.app a) (θ.app a) (F.map u)).hom ≫
          η.app a ◁ (θ.naturality u).inv =
      ((ρ_ (F.map u)).inv ≫ F.map u ◁ adj.unit.as.app b ≫
        (α_ (F.map u) (η.app b) (θ.app b)).inv ≫
          (η.naturality u).hom ▷ θ.app b) ≫
            (α_ (η.app a) (G.map u) (θ.app b)).hom
  have hn := adj.unit.as.naturality u
  simp only [StrongTrans.categoryStruct_comp_naturality_hom,
    StrongTrans.categoryStruct_id_naturality_hom] at hn
  apply (cancel_mono (η.app a ◁ (θ.naturality u).hom)).mp
  convert congrArg (fun t => (ρ_ (F.map u)).inv ≫ t ≫
      (α_ (η.app a) (θ.app a) (F.map u)).hom) hn.symm using 1 <;>
    simp [Category.assoc] <;> bicategory

/-- A strong transformation identifies the mate of its inverse naturality cell
along mapped adjunctions with its naturality cell at the right adjoint. -/
theorem mapAdjunctions.mate_naturality_mapAdjunction
    {F G : Pseudofunctor B D} (η : F ⟶ G) {a b : B}
    {l : a ⟶ b} {r : b ⟶ a}
    (adj : l ⊣ r) :
    Bicategory.mateEquiv (F.mapAdjunction adj) (G.mapAdjunction adj)
      (η.naturality l).inv = (η.naturality r).hom := by
  rw [Bicategory.mateEquiv_eq_iff, Bicategory.Adjunction.homEquiv₁_symm_apply,
    Bicategory.Adjunction.homEquiv₂_apply]
  apply (cancel_mono ((α_ (F.map l) (η.app b) (G.map r)).inv ≫
    (η.naturality l).hom ▷ G.map r)).mp
  convert congrArg (fun t => (λ_ (η.app a)).inv ≫
      (F.mapId a).inv ▷ η.app a ≫ t ≫
      η.app a ◁ (G.mapComp l r).hom ≫
      (α_ (η.app a) (G.map l) (G.map r)).inv)
    (η.naturality_naturality adj.unit) using 1
  · rw [StrongTrans.naturality_comp_hom]
    simp [Pseudofunctor.mapAdjunction_unit]
  · rw [StrongTrans.naturality_id_hom]
    simp [Pseudofunctor.mapAdjunction_unit]

/-- The right-adjoint naturality cell is the corresponding naturality cell of the right
adjoint strong transformation. -/
@[simp]
theorem mapAdjunctions.hom.naturality.τr.forward
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    {a b : Bicategory.Adj B} (g : a ⟶ b) :
    ((mapAdjunctions.hom f).naturality g).hom.τr =
      (f.r.naturality g.r).hom := by
  change Bicategory.conjugateEquiv
    (((evaluationAt D a.obj).mapAdjunction f.adj).comp (G.obj.mapAdjunction g.adj))
    ((F.obj.mapAdjunction g.adj).comp ((evaluationAt D b.obj).mapAdjunction f.adj))
    (f.l.naturality g.l).hom = _
  exact (Bicategory.iterated_mateEquiv_conjugateEquiv
    ((evaluationAt D a.obj).mapAdjunction f.adj)
    ((evaluationAt D b.obj).mapAdjunction f.adj)
    (F.obj.mapAdjunction g.adj) (G.obj.mapAdjunction g.adj)
    (f.l.naturality g.l).hom).symm.trans
      ((congrArg (Bicategory.mateEquiv (G.obj.mapAdjunction g.adj) (F.obj.mapAdjunction g.adj))
        (mapAdjunctions.mate_naturality_ofAdjunction f.adj g.l)).trans
          (mapAdjunctions.mate_naturality_mapAdjunction f.r g.adj))

/-- The inverse right-adjoint naturality cell is the inverse naturality cell of the right
adjoint strong transformation. -/
@[simp]
theorem mapAdjunctions.hom.naturality.τr.backward
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G)
    {a b : Bicategory.Adj B} (g : a ⟶ b) :
    ((mapAdjunctions.hom f).naturality g).inv.τr =
      (f.r.naturality g.r).inv := by
  change (StrongTrans.PointwiseAdjunction.naturality.rightIso
      (mapAdjunctions.pointwiseAdjunction f) g).inv = _
  have h : StrongTrans.PointwiseAdjunction.naturality.rightIso
      (mapAdjunctions.pointwiseAdjunction f) g = f.r.naturality g.r :=
    Iso.ext (mapAdjunctions.hom.naturality.τr.forward f g)
  exact congrArg Iso.inv h

/-- A mate `2`-morphism between adjunctions of strong transformations induces a modification
between their actions on adjunctions. -/
@[stacks 0040 "2-morphism action on adjunctions between pseudofunctors"]
def mapAdjunctions.hom₂
    {F G : Bicategory.Adj (Pseudofunctor B D)}
    {f g : F ⟶ G} (γ : f ⟶ g) :
    mapAdjunctions.hom f ⟶ mapAdjunctions.hom g :=
  StrongTrans.PointwiseAdjunction.mapAdj.map₂
    (mapAdjunctions.pointwiseAdjunction f)
    (mapAdjunctions.pointwiseAdjunction g) γ.τl

/-- The left-adjoint component of an induced modification is the evaluated original mate
component. -/
@[simp]
theorem mapAdjunctions.hom₂.app.τl
    {F G : Bicategory.Adj (Pseudofunctor B D)}
    {f g : F ⟶ G} (γ : f ⟶ g)
    (a : Bicategory.Adj B) :
    ((mapAdjunctions.hom₂ γ).as.app a).τl =
      γ.τl.as.app a.obj := by rfl

/-- The right-adjoint component of an induced modification is the evaluated original right
mate component. -/
@[simp]
theorem mapAdjunctions.hom₂.app.τr
    {F G : Bicategory.Adj (Pseudofunctor B D)}
    {f g : F ⟶ G} (γ : f ⟶ g)
    (a : Bicategory.Adj B) :
    ((mapAdjunctions.hom₂ γ).as.app a).τr =
      γ.τr.as.app a.obj := by
  change Bicategory.conjugateEquiv
      ((mapAdjunctions.pointwiseAdjunction g).adj a.obj)
      ((mapAdjunctions.pointwiseAdjunction f).adj a.obj)
      (γ.τl.as.app a.obj) = _
  rw [mapAdjunctions.pointwiseAdjunction.adj,
    mapAdjunctions.pointwiseAdjunction.adj]
  exact Pseudofunctor.mapAdj.hom₂.conjugate (evaluationAt D a.obj).toStrictlyUnitaryPseudofunctor.toPseudofunctor γ

/-- Mapping mate `2`-morphisms between adjunctions of strong transformations preserves
identities. -/
theorem mapAdjunctions.hom₂.id
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G) :
    mapAdjunctions.hom₂ (𝟙 f) =
      𝟙 (mapAdjunctions.hom f) := by
  change StrongTrans.PointwiseAdjunction.mapAdj.map₂
      (mapAdjunctions.pointwiseAdjunction f)
      (mapAdjunctions.pointwiseAdjunction f) (𝟙 f.l) =
    𝟙 (mapAdjunctions.pointwiseAdjunction f).mapAdj
  exact StrongTrans.PointwiseAdjunction.mapAdj.map₂.id
    (mapAdjunctions.pointwiseAdjunction f)

/-- Mapping mate `2`-morphisms between adjunctions of strong transformations preserves
vertical composition. -/
theorem mapAdjunctions.hom₂.comp
    {F G : Bicategory.Adj (Pseudofunctor B D)}
    {f g h : F ⟶ G} (γ : f ⟶ g) (δ : g ⟶ h) :
    mapAdjunctions.hom₂ (γ ≫ δ) =
      mapAdjunctions.hom₂ γ ≫ mapAdjunctions.hom₂ δ := by
  change StrongTrans.PointwiseAdjunction.mapAdj.map₂
      (mapAdjunctions.pointwiseAdjunction f)
      (mapAdjunctions.pointwiseAdjunction h) (γ.τl ≫ δ.τl) =
    StrongTrans.PointwiseAdjunction.mapAdj.map₂
      (mapAdjunctions.pointwiseAdjunction f)
      (mapAdjunctions.pointwiseAdjunction g) γ.τl ≫
      StrongTrans.PointwiseAdjunction.mapAdj.map₂
        (mapAdjunctions.pointwiseAdjunction g)
        (mapAdjunctions.pointwiseAdjunction h) δ.τl
  exact StrongTrans.PointwiseAdjunction.mapAdj.map₂.comp
    (mapAdjunctions.pointwiseAdjunction f)
    (mapAdjunctions.pointwiseAdjunction g)
    (mapAdjunctions.pointwiseAdjunction h) γ.τl δ.τl

/-- The functor on hom-categories induced by the canonical action on adjunctions. -/
@[stacks 0040 "hom-category action on adjunctions between pseudofunctors"]
def mapAdjunctions.hom.functor
    (F G : Bicategory.Adj (Pseudofunctor B D)) :
    (F ⟶ G) ⥤
      (mapAdjunctions.object F ⟶ mapAdjunctions.object G) where
  obj := mapAdjunctions.hom
  map := mapAdjunctions.hom₂
  map_id := mapAdjunctions.hom₂.id
  map_comp := mapAdjunctions.hom₂.comp

/-- The object action of the induced hom-category functor. -/
@[simp]
theorem mapAdjunctions.hom.functor.obj
    {F G : Bicategory.Adj (Pseudofunctor B D)} (f : F ⟶ G) :
    (mapAdjunctions.hom.functor F G).obj f =
      mapAdjunctions.hom f := by rfl

/-- The morphism action of the induced hom-category functor. -/
@[simp]
theorem mapAdjunctions.hom.functor.map
    {F G : Bicategory.Adj (Pseudofunctor B D)}
    {f g : F ⟶ G} (γ : f ⟶ g) :
    (mapAdjunctions.hom.functor F G).map γ =
      mapAdjunctions.hom₂ γ := by rfl

/-- The identity comparison for the canonical action of adjunctions between
pseudofunctors, obtained by comparing the two chosen pointwise identity
adjunctions and then applying the general action coherence. -/
@[stacks 0040 "identity comparison for the action on adjunctions between pseudofunctors"]
def mapAdjunctions.mapId.iso
    (F : Bicategory.Adj (Pseudofunctor B D)) :
    mapAdjunctions.hom (𝟙 F) ≅
      𝟙 (mapAdjunctions.object F) :=
  StrongTrans.PointwiseAdjunction.mapAdj.mapIso
      (mapAdjunctions.pointwiseAdjunction (𝟙 F))
      (StrongTrans.PointwiseAdjunction.id F.obj) (Iso.refl _) ≪≫
    StrongTrans.PointwiseAdjunction.mapAdj.idIso F.obj

/-- The composition comparison for the canonical action of adjunctions between
pseudofunctors, obtained by comparing the two chosen pointwise composite
adjunctions and then applying the general action coherence. -/
@[stacks 0040 "composition comparison for the action on adjunctions between pseudofunctors"]
def mapAdjunctions.mapComp.iso
    {F G H : Bicategory.Adj (Pseudofunctor B D)}
    (f : F ⟶ G) (g : G ⟶ H) :
    mapAdjunctions.hom (f ≫ g) ≅
      mapAdjunctions.hom f ≫ mapAdjunctions.hom g :=
  StrongTrans.PointwiseAdjunction.mapAdj.mapIso
      (mapAdjunctions.pointwiseAdjunction (f ≫ g))
      (StrongTrans.PointwiseAdjunction.comp
        (mapAdjunctions.pointwiseAdjunction f)
        (mapAdjunctions.pointwiseAdjunction g)) (Iso.refl _) ≪≫
    StrongTrans.PointwiseAdjunction.mapAdj.compIso
      (mapAdjunctions.pointwiseAdjunction f)
      (mapAdjunctions.pointwiseAdjunction g)

end MapAdjunctionsNaturality

end Pseudofunctor

end CategoryTheory
