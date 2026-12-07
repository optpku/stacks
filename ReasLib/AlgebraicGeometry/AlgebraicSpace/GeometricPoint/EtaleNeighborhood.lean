module

public import Mathlib.CategoryTheory.Limits.Elements
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.Lift

/-!
# Étale neighborhoods of a geometric point of an algebraic space

An étale neighborhood of a geometric point `xbar` of an algebraic space `X` is an étale
morphism of algebraic spaces into `X` together with a chosen lift of `xbar`. Morphisms are
`X`-morphisms that preserve the chosen lifts.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

namespace GeometricPoint

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The functor on the étale slice of algebraic spaces over `X` sending `U` to the type of lifts
of a geometric point through `U.hom`. -/
abbrev etaleLiftFunctor (xbar : GeometricPoint X) : spacesEtaleSite X ⥤ Type (u + 1) :=
  MorphismProperty.Over.forget (@Etale S) ⊤ X ⋙ coyoneda.obj (op (Over.mk xbar.hom))

/-- The value of `etaleLiftFunctor xbar` at `U` is the type of morphisms in `Over X` from
`Over.mk xbar.hom` to the forgotten étale object. -/
theorem etaleLiftFunctor_obj (xbar : GeometricPoint X) (U : spacesEtaleSite X) :
    (etaleLiftFunctor xbar).obj U =
      (Over.mk xbar.hom ⟶ (MorphismProperty.Over.forget (@Etale S) ⊤ X).obj U) :=
  rfl

/-- The étale neighborhoods of a geometric point, represented by the category of elements of
the lift functor on the étale slice of algebraic spaces. -/
abbrev EtaleNeighborhood (xbar : GeometricPoint X) :=
  (etaleLiftFunctor xbar).Elements

/-- The category of étale neighborhoods is the category of elements of `etaleLiftFunctor`. -/
theorem etaleNeighborhood_eq (xbar : GeometricPoint X) :
    EtaleNeighborhood xbar = (etaleLiftFunctor xbar).Elements :=
  rfl

namespace EtaleNeighborhood

variable {xbar : GeometricPoint X}

/-- The object of the étale site of algebraic spaces underlying an étale neighborhood. -/
abbrev toSpacesEtale (U : EtaleNeighborhood xbar) : spacesEtaleSite X :=
  U.1

/-- The algebraic space underlying an étale neighborhood. -/
abbrev space (U : EtaleNeighborhood xbar) : AlgebraicSpace S :=
  U.toSpacesEtale.left

/-- The structure morphism of an étale neighborhood, as an étale morphism of algebraic spaces
into `X`. -/
abbrev hom (U : EtaleNeighborhood xbar) : U.space ⟶ X :=
  U.toSpacesEtale.hom

/-- The chosen lift of a geometric point to an étale neighborhood. -/
abbrev lift (U : EtaleNeighborhood xbar) : ofOver xbar.overObj ⟶ U.space :=
  U.2.left

/-- The chosen lift of a geometric point commutes with the étale structure morphism. -/
theorem lift_fac (U : EtaleNeighborhood xbar) : U.lift ≫ U.hom = xbar.hom :=
  U.2.w

/-- Reconstruct the geometric point of an étale neighborhood from its chosen lift, using the
same source field as `xbar`. -/
def geometricPoint (U : EtaleNeighborhood xbar) : GeometricPoint U.space where
  K := xbar.K
  structureHom := xbar.structureHom
  hom := U.lift
  isAlgClosed := xbar.isAlgClosed

/-- The morphism of `geometricPoint U` is the chosen lift. -/
@[simp]
theorem geometricPoint_hom (U : EtaleNeighborhood xbar) :
    (geometricPoint U).hom = U.lift :=
  rfl

/-- An étale neighborhood is an étale morphism of algebraic spaces together with a commuting
lift of the geometric point. -/
theorem spec (U : EtaleNeighborhood xbar) :
    Etale U.hom ∧ U.lift ≫ U.hom = xbar.hom :=
  ⟨U.toSpacesEtale.2, U.lift_fac⟩

/-- Construct an étale neighborhood from an étale algebraic space over `X` and a lift of the
geometric point. -/
def of (U : spacesEtaleSite X) (u : ofOver xbar.overObj ⟶ U.left)
    (hu : u ≫ U.hom = xbar.hom) : EtaleNeighborhood xbar :=
  Functor.elementsMk (etaleLiftFunctor xbar) U
    (Over.homMk u hu :
      Over.mk xbar.hom ⟶ (MorphismProperty.Over.forget (@Etale S) ⊤ X).obj U)

/-- The underlying étale object of `of U u hu` is `U`. -/
@[simp]
theorem of_toSpacesEtale (U : spacesEtaleSite X) (u : ofOver xbar.overObj ⟶ U.left)
    (hu : u ≫ U.hom = xbar.hom) : (of U u hu).toSpacesEtale = U :=
  rfl

/-- The underlying algebraic space of `of U u hu` is `U.left`. -/
@[simp]
theorem of_space (U : spacesEtaleSite X) (u : ofOver xbar.overObj ⟶ U.left)
    (hu : u ≫ U.hom = xbar.hom) : (of U u hu).space = U.left :=
  rfl

/-- The structure morphism of `of U u hu` is `U.hom`. -/
@[simp]
theorem of_hom (U : spacesEtaleSite X) (u : ofOver xbar.overObj ⟶ U.left)
    (hu : u ≫ U.hom = xbar.hom) : (of U u hu).hom = U.hom :=
  rfl

/-- The chosen lift of `of U u hu` is the supplied lift. -/
@[simp]
theorem of_lift (U : spacesEtaleSite X) (u : ofOver xbar.overObj ⟶ U.left)
    (hu : u ≫ U.hom = xbar.hom) : (of U u hu).lift = u :=
  rfl

/-- The identity étale neighborhood `(X, xbar)` with structure morphism `𝟙 X`. -/
def self (xbar : GeometricPoint X) : EtaleNeighborhood xbar :=
  of (MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance) xbar.hom (Category.comp_id _)

/-- The structure morphism of `self xbar` is the identity on `X`. -/
@[simp]
theorem self_hom (xbar : GeometricPoint X) : (self xbar).hom = 𝟙 X :=
  rfl

/-- The chosen lift of `self xbar` is `xbar.hom`. -/
@[simp]
theorem self_lift (xbar : GeometricPoint X) : (self xbar).lift = xbar.hom :=
  rfl

/-- A morphism of étale neighborhoods is a morphism in the category of elements, hence an
`X`-morphism preserving the chosen lifts. -/
abbrev Hom (V U : EtaleNeighborhood xbar) :=
  V ⟶ U

namespace Hom

/-- The morphism of étale algebraic spaces over `X` underlying a morphism of étale
neighborhoods. -/
abbrev toSpacesEtaleHom {V U : EtaleNeighborhood xbar} (f : Hom V U) :
    V.toSpacesEtale ⟶ U.toSpacesEtale :=
  f.val

/-- The morphism of algebraic spaces underlying a morphism of étale neighborhoods. -/
abbrev spaceHom {V U : EtaleNeighborhood xbar} (f : Hom V U) : V.space ⟶ U.space :=
  f.toSpacesEtaleHom.left

/-- A morphism of étale neighborhoods preserves the selected lifts. -/
theorem lift_fac {V U : EtaleNeighborhood xbar} (f : Hom V U) :
    V.lift ≫ f.spaceHom = U.lift :=
  congrArg CommaMorphism.left f.property

/-- The underlying algebraic-space map of a morphism of étale neighborhoods is an `X`-morphism. -/
theorem over_fac {V U : EtaleNeighborhood xbar} (f : Hom V U) :
    f.spaceHom ≫ U.hom = V.hom :=
  f.val.w

/-- A morphism of étale neighborhoods is an `X`-morphism identifying the selected lifts. -/
theorem spec {V U : EtaleNeighborhood xbar} (f : Hom V U) :
    f.spaceHom ≫ U.hom = V.hom ∧ V.lift ≫ f.spaceHom = U.lift :=
  ⟨f.over_fac, f.lift_fac⟩

/-- Construct a morphism of étale neighborhoods from an étale `X`-morphism preserving the
selected lifts. -/
def of {V U : EtaleNeighborhood xbar} (f : V.toSpacesEtale ⟶ U.toSpacesEtale)
    (hf : V.lift ≫ f.left = U.lift) : Hom V U :=
  CategoryOfElements.homMk V U f (Over.OverMorphism.ext hf)

/-- The underlying étale morphism of `Hom.of f hf` is the supplied morphism. -/
@[simp]
theorem of_toSpacesEtaleHom {V U : EtaleNeighborhood xbar} (f : V.toSpacesEtale ⟶ U.toSpacesEtale)
    (hf : V.lift ≫ f.left = U.lift) : (of f hf).toSpacesEtaleHom = f :=
  rfl

/-- The underlying algebraic-space map of `Hom.of f hf` is the left component of the supplied
morphism. -/
@[simp]
theorem of_spaceHom {V U : EtaleNeighborhood xbar} (f : V.toSpacesEtale ⟶ U.toSpacesEtale)
    (hf : V.lift ≫ f.left = U.lift) : (of f hf).spaceHom = f.left :=
  rfl

end Hom

/-- Covering sieves remain jointly surjective on points after arbitrary site base change. -/
private theorem exists_point_of_coveringSieve
    {U : spacesEtaleSite X} (R : Sieve U)
    (hR : R ∈ spacesEtaleTopology X U) (p : Points U.left) :
    ∃ (V : spacesEtaleSite X) (f : V ⟶ U), R f ∧
      ∃ q : Points V.left, Points.map f.left q = p := by
  suffices ∀ {V : spacesEtaleSite X} (f : V ⟶ U) (p : Points V.left),
      ∃ (W : spacesEtaleSite X) (g : W ⟶ V), (R.pullback f) g ∧
        ∃ q : Points W.left, Points.map g.left q = p by
    simpa using this (𝟙 U) p
  clear p
  induction hR with
  | of U R hR =>
    intro V q p
    obtain ⟨I, hI, W, g, rfl, h⟩ := hR
    have hit : Points.map q.left p ∈ ⋃ i, Set.range (Points.map (g i).left) := by
      rw [h]
      trivial
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hit
    obtain ⟨t, ht, hp⟩ := Points.exists_of_map_eq
      (IsPullback.of_hasPullback (g i).left q.left) z p hz
    refine ⟨SpacesEtaleCover.obj (g i) q, SpacesEtaleCover.snd (g i) q, ?_, t, hp⟩
    change Sieve.generate (Presieve.ofArrows W g) (SpacesEtaleCover.snd (g i) q ≫ q)
    rw [← SpacesEtaleCover.condition]
    exact (Sieve.generate (Presieve.ofArrows W g)).downward_closed
      (Sieve.le_generate _ _ _ ⟨i⟩) _
  | top U =>
    intro V q p
    exact ⟨V, 𝟙 V, trivial, p, Points.map_id p⟩
  | pullback U R hR V f ih =>
    intro W q p
    simpa only [← Sieve.pullback_comp] using ih (q ≫ f) p
  | transitive U R T hR hT ihR ihT =>
    intro V q p
    obtain ⟨W, g, hg, z, hz⟩ := ihR q p
    obtain ⟨W', g', hg', z', hz'⟩ := ihT hg (𝟙 W) z
    refine ⟨W', g' ≫ g, ?_, z', ?_⟩
    · simpa only [Sieve.pullback_apply, Category.comp_id, Category.assoc] using hg'
    · change Points.map (g'.left ≫ g.left) z' = p
      rw [Points.map_comp, hz', hz]

set_option backward.isDefEq.respectTransparency false in
/-- Every étale covering of an étale neighborhood of a geometric point has a member admitting
a lift from the same geometric point, compatible with the structure map and the chosen lift
in the original neighborhood. -/
theorem exists_lift_of_cover
    {S : Scheme.{u}} {X : AlgebraicSpace S} (xbar : GeometricPoint X)
    (U : EtaleNeighborhood xbar)
    {I : Type v} (V : I → spacesEtaleSite X)
    (φ : ∀ i, V i ⟶ U.toSpacesEtale)
    (hcover : Sieve.ofArrows V φ ∈ spacesEtaleTopology X U.toSpacesEtale) :
    ∃ (i : I) (u_i : ofOver xbar.overObj ⟶ (V i).left),
      u_i ≫ (V i).hom = xbar.hom ∧ u_i ≫ (φ i).left = U.lift := by
  obtain ⟨W, f, hf, w, hw⟩ :=
    exists_point_of_coveringSieve (Sieve.ofArrows V φ) hcover U.geometricPoint.image
  obtain ⟨i, g, rfl⟩ := Sieve.ofArrows.exists hf
  letI : Etale W.hom := W.prop
  letI : Etale U.hom := U.toSpacesEtale.prop
  letI : Etale (g ≫ φ i).left :=
    Etale.of_comp_eq W.hom U.hom (g ≫ φ i).left (g ≫ φ i).w
  obtain ⟨h, hh, _⟩ := exists_liftHom_of_etale U.geometricPoint
    U.geometricPoint.image rfl (g ≫ φ i).left w hw
  change ofOver xbar.overObj ⟶ W.left at h
  change h ≫ (g ≫ φ i).left = U.lift at hh
  refine ⟨i, h ≫ g.left, ?_, ?_⟩
  · have hg : g.left ≫ (V i).hom = W.hom := g.w
    rw [Category.assoc, hg]
    have hfac : h ≫ (g ≫ φ i).left ≫ U.hom = xbar.hom := by
      rw [← Category.assoc, hh]
      exact U.lift_fac
    have hφ : (φ i).left ≫ U.hom = (V i).hom := (φ i).w
    simpa only [MorphismProperty.Comma.comp_left, Category.assoc, hφ, hg] using hfac
  · simpa only [MorphismProperty.Comma.comp_left, Category.assoc] using hh

end EtaleNeighborhood

end GeometricPoint

end AlgebraicGeometry.AlgebraicSpace
