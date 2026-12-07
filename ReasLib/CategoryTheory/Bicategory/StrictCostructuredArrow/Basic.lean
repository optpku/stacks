module

public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction

/-!
# Basic strict costructured arrows

The generic owner for strict costructured-arrow objects, maps, and cells.  Its
computational API for identities, composites, and whiskering is in
`StrictCostructuredArrow.Computations`; `StrictSlice` is the specialization to
the identity strict pseudofunctor.
-/

@[expose] public section

universe wA vA uA wC vC uC

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]

/-- An object of the strict costructured-arrow bicategory of `K` over `X`: an object `left : A`
together with a structural `1`-morphism `K.obj left ⟶ X`. -/
@[ext]
structure StrictCostructuredArrow (K : StrictPseudofunctor A C) (X : C) where
  /-- The source object of the structural arrow. -/
  left : A
  /-- The structural arrow to the fixed target. -/
  hom : K.obj left ⟶ X

namespace StrictCostructuredArrow

variable [Bicategory.Strict A] [Bicategory.Strict C]
variable {K : StrictPseudofunctor A C} {X : C}

namespace Implementation

/-- Regard a strict costructured-arrow object as a colax costructured arrow with the same
non-Prop data. -/
def toColax (S : StrictCostructuredArrow K X) :
    ColaxCostructuredArrow K.toPseudofunctor X :=
  ColaxCostructuredArrow.mk S.left S.hom

/-- The hom property selecting colax morphisms whose normalized comparison cell is induced by an
actual equality of structural arrows. -/
def strictHomProperty (K : StrictPseudofunctor A C) (X : C) :
    HomProperty (fun S : StrictCostructuredArrow K X ↦ toColax S) :=
  fun S T f ↦
    ∃ h : K.map (ColaxCostructuredArrow.map f) ≫ T.hom = S.hom,
      ColaxCostructuredArrow.fac f = eqToHom h

/-- Identity colax morphisms satisfy the strict comparison property. -/
theorem strictHomProperty.id_mem (K : StrictPseudofunctor A C) (X : C)
    (S : StrictCostructuredArrow K X) :
    strictHomProperty K X S S (𝟙 (toColax S)) := by
  refine ⟨?_, ?_⟩
  · change K.map (𝟙 S.left) ≫ S.hom = S.hom
    rw [K.map_id, Strict.id_comp]
  · change ((K.mapId S.left).hom ▷ S.hom ≫
      (λ_ S.hom).hom ≫ (ρ_ S.hom).inv ≫ S.hom ◁ 𝟙 (𝟙 X)) ≫
        (ρ_ S.hom).hom = _
    simp only [K.mapId_eq_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
      whiskerLeft_id, Category.comp_id, eqToHom_whiskerRight, eqToHom_trans]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The strict comparison property is closed under composition. -/
theorem strictHomProperty.comp_mem (K : StrictPseudofunctor A C) (X : C)
    {S T U : StrictCostructuredArrow K X}
    {f : toColax S ⟶ toColax T} {g : toColax T ⟶ toColax U}
    (hf : strictHomProperty K X S T f)
    (hg : strictHomProperty K X T U g) :
    strictHomProperty K X S U (f ≫ g) := by
  rcases hf with ⟨hf, hfc⟩
  rcases hg with ⟨hg, hgc⟩
  refine ⟨?_, ?_⟩
  · change K.map (f.left ≫ g.left) ≫ U.hom = S.hom
    rw [K.map_comp, Strict.assoc, hg, hf]
  · have hfcell : f.cell = eqToHom hf ≫ (ρ_ S.hom).inv := by
      change f.cell ≫ (ρ_ S.hom).hom = eqToHom hf at hfc
      exact (Iso.eq_comp_inv (ρ_ S.hom)).2 hfc
    have hgcell : g.cell = eqToHom hg ≫ (ρ_ T.hom).inv := by
      change g.cell ≫ (ρ_ T.hom).hom = eqToHom hg at hgc
      exact (Iso.eq_comp_inv (ρ_ T.hom)).2 hgc
    change ((K.mapComp f.left g.left).hom ▷ U.hom ≫
      (α_ (K.map f.left) (K.map g.left) U.hom).hom ≫
      K.map f.left ◁ g.cell ≫
      (α_ (K.map f.left) T.hom (𝟙 X)).inv ≫
      f.cell ▷ 𝟙 X ≫
      (α_ S.hom (𝟙 X) (𝟙 X)).hom ≫
      S.hom ◁ (λ_ (𝟙 X)).hom) ≫ (ρ_ S.hom).hom = _
    rw [hfcell, hgcell]
    dsimp only [toColax, ColaxCostructuredArrow.mk, ColaxComma.mk,
      ColaxComma.Object.ofComponents, ColaxComma.left, ColaxComma.hom] at *
    simp only [K.mapComp_eq_eqToIso, Strict.associator_eqToIso,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv, whiskerLeft_comp, comp_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- The strict comparison property is multiplicative. -/
instance strictHomProperty.isMultiplicative (K : StrictPseudofunctor A C) (X : C) :
    (strictHomProperty K X).IsMultiplicative where
  id_mem := strictHomProperty.id_mem K X
  comp_mem := strictHomProperty.comp_mem K X

end Implementation

/-- The bicategory of strict costructured arrows, obtained as the locally induced part of the
colax costructured-arrow bicategory whose comparison cells come from equalities. -/
instance bicategory : Bicategory (StrictCostructuredArrow K X) :=
  inferInstanceAs
    (Bicategory
      (LocallyInducedBicategory
        (ColaxCostructuredArrow K.toPseudofunctor X)
        (fun S : StrictCostructuredArrow K X ↦ Implementation.toColax S)
        (Implementation.strictHomProperty K X)))

namespace Implementation

/-- Selected colax morphisms with strict comparison cells are determined by their source maps. -/
theorem selected_hom_ext {S T : StrictCostructuredArrow K X} {f g : S ⟶ T}
    (h : ColaxCostructuredArrow.map f.obj = ColaxCostructuredArrow.map g.obj) : f = g := by
  apply ObjectProperty.FullSubcategory.ext
  apply ColaxCostructuredArrow.hom_ext f.obj g.obj h
  rw [f.property.choose_spec, g.property.choose_spec, eqToHom_map]
  exact eqToHom_trans _ _

/-- Source cells preserve equality transport between selected morphisms. -/
theorem selected_eqToHom_map₂ {S T : StrictCostructuredArrow K X} {f g : S ⟶ T}
    (h : f = g) :
    ColaxCostructuredArrow.map₂ (eqToHom h).hom =
      eqToHom (congrArg (fun f : S ⟶ T ↦ ColaxCostructuredArrow.map f.obj) h) := by
  cases h
  rfl

end Implementation

/-- Left composition by the identity is strictly unital for strict costructured arrows. -/
theorem strict_id_comp {S T : StrictCostructuredArrow K X} (f : S ⟶ T) :
    𝟙 S ≫ f = f := by
  apply Implementation.selected_hom_ext
  exact Strict.id_comp _

/-- Right composition by the identity is strictly unital for strict costructured arrows. -/
theorem strict_comp_id {S T : StrictCostructuredArrow K X} (f : S ⟶ T) :
    f ≫ 𝟙 T = f := by
  apply Implementation.selected_hom_ext
  exact Strict.comp_id _

/-- Composition of strict costructured-arrow morphisms is strictly associative. -/
theorem strict_assoc {R S T U : StrictCostructuredArrow K X}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) :
    (f ≫ g) ≫ h = f ≫ g ≫ h := by
  apply Implementation.selected_hom_ext
  exact Strict.assoc _ _ _

/-- The left unitor of a strict costructured-arrow morphism is induced by strict unitality. -/
theorem strict_leftUnitor_eqToIso {S T : StrictCostructuredArrow K X} (f : S ⟶ T) :
    λ_ f = eqToIso (strict_id_comp f) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply ColaxCostructuredArrow.hom₂_ext
  change (λ_ (ColaxCostructuredArrow.map f.obj)).hom =
    ColaxCostructuredArrow.map₂ (eqToHom (strict_id_comp f)).hom
  rw [Implementation.selected_eqToHom_map₂, Strict.leftUnitor_eqToIso]
  rfl

/-- The right unitor of a strict costructured-arrow morphism is induced by strict unitality. -/
theorem strict_rightUnitor_eqToIso {S T : StrictCostructuredArrow K X} (f : S ⟶ T) :
    ρ_ f = eqToIso (strict_comp_id f) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply ColaxCostructuredArrow.hom₂_ext
  change (ρ_ (ColaxCostructuredArrow.map f.obj)).hom =
    ColaxCostructuredArrow.map₂ (eqToHom (strict_comp_id f)).hom
  rw [Implementation.selected_eqToHom_map₂, Strict.rightUnitor_eqToIso]
  rfl

/-- The associator of strict costructured-arrow morphisms is induced by strict associativity. -/
theorem strict_associator_eqToIso {R S T U : StrictCostructuredArrow K X}
    (f : R ⟶ S) (g : S ⟶ T) (h : T ⟶ U) :
    α_ f g h = eqToIso (strict_assoc f g h) := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  apply ColaxCostructuredArrow.hom₂_ext
  change (α_ (ColaxCostructuredArrow.map f.obj)
    (ColaxCostructuredArrow.map g.obj) (ColaxCostructuredArrow.map h.obj)).hom =
    ColaxCostructuredArrow.map₂ (eqToHom (strict_assoc f g h)).hom
  rw [Implementation.selected_eqToHom_map₂, Strict.associator_eqToIso]
  rfl

/-- The strict costructured-arrow bicategory is strict. -/
instance strict : Bicategory.Strict (StrictCostructuredArrow K X) where
  id_comp := strict_id_comp
  comp_id := strict_comp_id
  assoc := strict_assoc
  leftUnitor_eqToIso := strict_leftUnitor_eqToIso
  rightUnitor_eqToIso := strict_rightUnitor_eqToIso
  associator_eqToIso := strict_associator_eqToIso

/-- The source map underlying a strict costructured-arrow `1`-morphism. -/
def map {S T : StrictCostructuredArrow K X} (f : S ⟶ T) :
    S.left ⟶ T.left :=
  ColaxCostructuredArrow.map f.obj

/-- The source map of a strict costructured-arrow morphism makes its structural triangle commute
strictly. -/
theorem comm {S T : StrictCostructuredArrow K X} (f : S ⟶ T) :
    K.map (map f) ≫ T.hom = S.hom := by
  exact f.property.choose

namespace Implementation

/-- The colax morphism built from a strictly commuting source map belongs to the strict hom
property. -/
theorem homMk_mem {S T : StrictCostructuredArrow K X}
    (map : S.left ⟶ T.left) (comm : K.map map ≫ T.hom = S.hom) :
    strictHomProperty K X S T
      (ColaxCostructuredArrow.homMk map (eqToHom comm)) := by
  refine ⟨comm, ?_⟩
  simp only [ColaxCostructuredArrow.homMk_fac]
  rfl

end Implementation

/-- Construct a strict costructured-arrow `1`-morphism from a source map and a strictly commuting
triangle. -/
def homMk {S T : StrictCostructuredArrow K X}
    (map : S.left ⟶ T.left) (comm : K.map map ≫ T.hom = S.hom) :
    S ⟶ T :=
  LocallyInducedBicategory.mkHom
    (ColaxCostructuredArrow.homMk map (eqToHom comm))
    (Implementation.homMk_mem map comm)

/-- The source map of a constructed strict costructured-arrow morphism is the supplied map. -/
@[simp]
theorem homMk_map {S T : StrictCostructuredArrow K X}
    (map : S.left ⟶ T.left) (comm : K.map map ≫ T.hom = S.hom) :
    StrictCostructuredArrow.map (homMk map comm) = map := by
  rfl

/-- Strict costructured-arrow morphisms are determined by their source maps. -/
@[ext]
theorem hom_ext {S T : StrictCostructuredArrow K X} {f g : S ⟶ T}
    (h : map f = map g) : f = g := by
  apply ObjectProperty.FullSubcategory.ext
  apply ColaxCostructuredArrow.hom_ext f.obj g.obj h
  rw [f.property.choose_spec, g.property.choose_spec, eqToHom_map]
  exact eqToHom_trans _ _

/-- The source `2`-morphism underlying a strict costructured-arrow `2`-morphism. -/
def map₂ {S T : StrictCostructuredArrow K X} {f g : S ⟶ T} (η : f ⟶ g) :
    map f ⟶ map g :=
  ColaxCostructuredArrow.map₂ η.hom

/-- A source `2`-morphism underlying a strict costructured-arrow `2`-morphism is compatible with
the two strict comparison equalities. -/
theorem map₂_comm {S T : StrictCostructuredArrow K X} {f g : S ⟶ T} (η : f ⟶ g) :
    K.map₂ (map₂ η) ▷ T.hom ≫ eqToHom (comm g) =
      eqToHom (comm f) := by
  have hf : ColaxCostructuredArrow.fac f.obj = eqToHom (comm f) :=
    f.property.choose_spec
  have hg : ColaxCostructuredArrow.fac g.obj = eqToHom (comm g) :=
    g.property.choose_spec
  have h := ColaxCostructuredArrow.map₂_fac η.hom
  change K.map₂ (map₂ η) ▷ T.hom ≫ ColaxCostructuredArrow.fac g.obj =
    ColaxCostructuredArrow.fac f.obj at h
  rw [← hf, ← hg]
  exact h

namespace Implementation

/-- Convert strict `2`-cell compatibility into the normalized colax compatibility equation. -/
theorem hom₂Mk_w {S T : StrictCostructuredArrow K X} {f g : S ⟶ T}
    (η : map f ⟶ map g)
    (comm : K.map₂ η ▷ T.hom ≫ eqToHom (StrictCostructuredArrow.comm g) =
      eqToHom (StrictCostructuredArrow.comm f)) :
    ((Implementation.toColax T).comparison S.left).map η ≫
        ColaxCostructuredArrow.fac g.obj =
      ColaxCostructuredArrow.fac f.obj := by
  have hf : ColaxCostructuredArrow.fac f.obj =
      eqToHom (StrictCostructuredArrow.comm f) := f.property.choose_spec
  have hg : ColaxCostructuredArrow.fac g.obj =
      eqToHom (StrictCostructuredArrow.comm g) := g.property.choose_spec
  change K.map₂ η ▷ T.hom ≫ ColaxCostructuredArrow.fac g.obj =
    ColaxCostructuredArrow.fac f.obj
  rw [hg, hf]
  exact comm

/-- The ambient colax `2`-morphism determined by a compatible source cell. -/
def rawHom₂Mk {S T : StrictCostructuredArrow K X} {f g : S ⟶ T}
    (η : map f ⟶ map g)
    (comm : K.map₂ η ▷ T.hom ≫ eqToHom (StrictCostructuredArrow.comm g) =
      eqToHom (StrictCostructuredArrow.comm f)) :
    f.obj ⟶ g.obj :=
  ColaxCostructuredArrow.hom₂Mk η (hom₂Mk_w η comm)

end Implementation

/-- Construct a strict costructured-arrow `2`-morphism from a source cell satisfying the strict
compatibility equation. -/
def hom₂Mk {S T : StrictCostructuredArrow K X} {f g : S ⟶ T}
    (η : map f ⟶ map g)
    (comm : K.map₂ η ▷ T.hom ≫ eqToHom (StrictCostructuredArrow.comm g) =
      eqToHom (StrictCostructuredArrow.comm f)) :
    f ⟶ g :=
  ObjectProperty.homMk (Implementation.rawHom₂Mk η comm)

/-- The source cell of a constructed strict costructured-arrow `2`-morphism is the supplied cell. -/
@[simp]
theorem hom₂Mk_map₂ {S T : StrictCostructuredArrow K X} {f g : S ⟶ T}
    (η : map f ⟶ map g)
    (comm : K.map₂ η ▷ T.hom ≫ eqToHom (StrictCostructuredArrow.comm g) =
      eqToHom (StrictCostructuredArrow.comm f)) :
    map₂ (hom₂Mk η comm) = η := by
  rfl

/-- Strict costructured-arrow `2`-morphisms are determined by their source cells. -/
@[ext]
theorem hom₂_ext {S T : StrictCostructuredArrow K X} {f g : S ⟶ T}
    {η θ : f ⟶ g} (h : map₂ η = map₂ θ) :
    η = θ := by
  apply ObjectProperty.hom_ext
  exact ColaxCostructuredArrow.hom₂_ext h

end StrictCostructuredArrow

end Bicategory

end CategoryTheory
