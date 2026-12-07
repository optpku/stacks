module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Slice.Restrict
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Factorization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial restriction along a discrete fibration

Restriction along `G : B ⥤ C` is functorial on strict-slice morphisms and
`2`-morphisms whenever `G` is a discrete fibration. Its public intermediate
based maps isolate the locally induced bicategory representation from
downstream consumers.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe uB uC vB vC uS vS

namespace CategoryTheory.FiberedCategoryOver.Slice.Restrict

open Bicategory
open scoped CategoryTheory.Bicategory

variable {B : Type uB} {C : Type uC}
variable [Category.{vB} B] [Category.{vC} C]
variable {G : B ⥤ C} [G.IsDiscreteFibration]

namespace basedMap

/-- The ambient total functor of a strict-slice morphism commutes with its
restricted projections to `B`. -/
theorem toFunctor_comm
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) :
    FiberedCategoryOver.toFunctor (StrictSlice.Hom.hom F) ⋙ (obj Y).p =
      (obj X).p := by
  change FiberedCategoryOver.toFunctor (StrictSlice.Hom.hom F) ⋙
    FiberedCategoryOver.toFunctor Y.hom = FiberedCategoryOver.toFunctor X.hom
  rw [← FiberedCategoryOver.toFunctor.comp]
  exact congrArg (fun q => FiberedCategoryOver.toFunctor q) (StrictSlice.Hom.comm F)

/-- The ambient based morphism and the two structural morphisms form the
strict factorization represented by a strict-slice triangle. -/
theorem comm
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) :
    BasedFunctor.comp
        (FiberedCategoryOver.toBasedFunctor (StrictSlice.Hom.hom F))
        (FiberedCategoryOver.toBasedFunctor Y.hom) =
      FiberedCategoryOver.toBasedFunctor X.hom := by
  simpa using congrArg (fun q => FiberedCategoryOver.toBasedFunctor q)
    (StrictSlice.Hom.comm F)

end basedMap

/-- The based functor over `B` underlying restriction of a strict-slice
morphism. -/
def basedMap
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) :
    (obj X).toBasedCategory ⥤ᵇ (obj Y).toBasedCategory :=
  BasedFunctor.Factorization.overTarget
    (FiberedCategoryOver.toBasedFunctor (StrictSlice.Hom.hom F))
    (basedMap.comm F)

namespace basedMap

set_option backward.isDefEq.respectTransparency false

private theorem lift_eq {S : Type uS} [Category.{vS} S] (p : S ⥤ B) {a b : S} (f : p.obj a ⟶ p.obj b)
    (φ : a ⟶ b) [p.IsHomLift f φ] : f = p.map φ := by
  simpa using IsHomLift.fac p f φ

/-- A strongly cartesian arrow remains strongly cartesian after composing its base
projection with a discrete fibration (Stacks, Tag 09WU). -/
theorem stronglyCartesian_comp {S : Type uS} [Category.{vS} S] (p : S ⥤ B) (G : B ⥤ C)
    [G.IsDiscreteFibration] {a b : S} (φ : a ⟶ b)
    (hφ : p.IsStronglyCartesian (p.map φ) φ) :
    (p ⋙ G).IsStronglyCartesian ((p ⋙ G).map φ) φ := by
  letI := hφ
  letI : G.IsStronglyCartesian (G.map (p.map φ)) (p.map φ) :=
    Functor.IsHomLift.isStronglyCartesian (Functor.IsHomLift.map (p.map φ))
  refine { universal_property' := ?_ }
  intro a' g φ' hφ'
  have hbase := lift_eq (p ⋙ G)
    (g ≫ (p ⋙ G).map φ) φ'
  change g ≫ G.map (p.map φ) = G.map (p.map φ') at hbase
  letI : G.IsHomLift (g ≫ G.map (p.map φ)) (p.map φ') := by
    rw [hbase]
    exact Functor.IsHomLift.map _
  obtain ⟨γ, hγ, _⟩ := Functor.IsStronglyCartesian.universal_property'
    (p := G) (φ := p.map φ) (G.map (p.map φ)) g (p.map φ')
  letI := hγ.1
  letI : p.IsHomLift (γ ≫ p.map φ) φ' := by
    rw [hγ.2]
    exact Functor.IsHomLift.map _
  obtain ⟨χ, hχ, huniq⟩ := Functor.IsStronglyCartesian.universal_property'
    (p := p) (φ := φ) (p.map φ) γ φ'
  letI := hχ.1
  have hg : g = G.map γ := lift_eq G g γ
  have hχmap : γ = p.map χ := lift_eq p γ χ
  refine ⟨χ, ⟨?_, hχ.2⟩, ?_⟩
  · rw [hg, hχmap]
    exact Functor.IsHomLift.map _
  · intro ψ hψ
    letI := hψ.1
    have hψmap : p.map ψ = γ := G.map_injective
      ((lift_eq (p ⋙ G) g ψ).symm.trans hg)
    apply huniq ψ
    refine ⟨?_, hψ.2⟩
    rw [← hψmap]
    exact Functor.IsHomLift.map _

/-- Faithful change of base reflects strong cartesianness over the image of an arrow. -/
theorem stronglyCartesian_of_comp {S : Type uS} [Category.{vS} S] (p : S ⥤ B) (G : B ⥤ C)
    [G.Faithful] {a b : S} (φ : a ⟶ b)
    (hφ : (p ⋙ G).IsStronglyCartesian ((p ⋙ G).map φ) φ) :
    p.IsStronglyCartesian (p.map φ) φ := by
  letI := hφ
  refine { universal_property' := ?_ }
  intro a' g φ' hφ'
  have hbase := lift_eq p (g ≫ p.map φ) φ'
  letI : (p ⋙ G).IsHomLift (G.map g ≫ (p ⋙ G).map φ) φ' := by
    change (p ⋙ G).IsHomLift (G.map g ≫ G.map (p.map φ)) φ'
    rw [← G.map_comp, hbase]
    exact Functor.IsHomLift.map _
  obtain ⟨χ, hχ, huniq⟩ := Functor.IsStronglyCartesian.universal_property'
    (p := p ⋙ G) (φ := φ) ((p ⋙ G).map φ) (G.map g) φ'
  letI := hχ.1
  have hχmap : g = p.map χ := G.map_injective
    (lift_eq (p ⋙ G) (G.map g) χ)
  refine ⟨χ, ⟨?_, hχ.2⟩, ?_⟩
  · rw [hχmap]
    exact Functor.IsHomLift.map _
  · intro ψ hψ
    letI := hψ.1
    have hψmap := lift_eq p g ψ
    apply huniq ψ
    refine ⟨?_, hψ.2⟩
    rw [hψmap]
    exact Functor.IsHomLift.map _

/-- Restriction of a strict-slice morphism preserves strongly cartesian
morphisms over `B`. -/
theorem preservesStronglyCartesian
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) :
    (basedMap F).PreservesStronglyCartesian := by
  intro a b φ hφ
  have hX := stronglyCartesian_comp (obj X).p G φ hφ
  have hprojX : (obj X).p ⋙ G = X.obj.p :=
    (FiberedCategoryOver.toBasedFunctor X.hom).w
  have hprojY : (obj Y).p ⋙ G = Y.obj.p :=
    (FiberedCategoryOver.toBasedFunctor Y.hom).w
  rw [hprojX] at hX
  have hY := (StrictSlice.Hom.hom F).property φ hX
  change Y.obj.p.IsStronglyCartesian
    (Y.obj.p.map ((FiberedCategoryOver.toFunctor (StrictSlice.Hom.hom F)).map φ))
    ((FiberedCategoryOver.toFunctor (StrictSlice.Hom.hom F)).map φ) at hY
  rw [← hprojY] at hY
  exact stronglyCartesian_of_comp (obj Y).p G
    ((FiberedCategoryOver.toFunctor (StrictSlice.Hom.hom F)).map φ) hY

/-- The total functor of the restricted based map is the ambient total functor
of the strict-slice morphism. -/
@[simp]
theorem toFunctor
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) :
    (basedMap F).toFunctor =
      FiberedCategoryOver.toFunctor (StrictSlice.Hom.hom F) := by
  simpa [basedMap] using
    (BasedFunctor.Factorization.overTarget.toFunctor
      (FiberedCategoryOver.toBasedFunctor (StrictSlice.Hom.hom F))
      (basedMap.comm F))

end basedMap

/-- Restriction on `1`-morphisms of the strict slice over `G`. -/
def map
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) : obj X ⟶ obj Y :=
  FiberedCategoryOver.ofBasedFunctor
    (basedMap F) (basedMap.preservesStronglyCartesian F)

namespace map

/-- The total functor underlying restriction on a morphism is its ambient total
functor. -/
@[simp]
theorem toFunctor
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) :
    FiberedCategoryOver.toFunctor (map F) =
      FiberedCategoryOver.toFunctor (StrictSlice.Hom.hom F) := by
  change (basedMap F).toFunctor = _
  exact basedMap.toFunctor F

end map

private theorem toNatTrans_eqToHom {X Y : FiberedCategoryOver C}
    {F H : X ⟶ Y} (h : F = H) :
    FiberedCategoryOver.toNatTrans (eqToHom h) =
      eqToHom (congrArg FiberedCategoryOver.toFunctor h) := by
  cases h
  rfl

namespace basedMap₂

set_option backward.isDefEq.respectTransparency false

/-- The ambient natural transformation of a strict-slice `2`-morphism is over
the identity for the restricted based maps. -/
theorem overId
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H : X ⟶ Y} (eta : F ⟶ H) :
    eqToHom (basedMap F).w.symm ≫
        Functor.whiskerRight
          (FiberedCategoryOver.toNatTrans (StrictSlice.Hom₂.hom eta))
          (obj Y).p ≫
          eqToHom (basedMap H).w =
      𝟙 (obj X).p := by
  have hc := congrArg (fun t => FiberedCategoryOver.toNatTrans t)
    (StrictSlice.Hom₂.comm eta)
  change Functor.whiskerRight
      (FiberedCategoryOver.toNatTrans (StrictSlice.Hom₂.hom eta)) (obj Y).p ≫
        FiberedCategoryOver.toNatTrans (eqToHom (StrictSlice.Hom.comm H)) =
      FiberedCategoryOver.toNatTrans (eqToHom (StrictSlice.Hom.comm F)) at hc
  rw [toNatTrans_eqToHom, toNatTrans_eqToHom] at hc
  change Functor.whiskerRight
      (FiberedCategoryOver.toNatTrans (StrictSlice.Hom₂.hom eta)) (obj Y).p ≫
        eqToHom (basedMap H).w = eqToHom (basedMap F).w at hc
  rw [hc]
  simp

end basedMap₂

/-- The based natural transformation over `B` underlying restriction of a
strict-slice `2`-morphism. -/
def basedMap₂
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H : X ⟶ Y} (eta : F ⟶ H) :
    basedMap F ⟶ basedMap H :=
  BasedNatTrans.ofOverId
    (FiberedCategoryOver.toNatTrans (StrictSlice.Hom₂.hom eta))
    (basedMap₂.overId eta)

namespace basedMap₂

/-- The total natural transformation of a restricted based `2`-morphism is
the ambient total natural transformation of the strict-slice cell. -/
@[simp]
theorem toNatTrans
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H : X ⟶ Y} (eta : F ⟶ H) :
    (basedMap₂ eta).toNatTrans =
      FiberedCategoryOver.toNatTrans (StrictSlice.Hom₂.hom eta) := by
  rfl

end basedMap₂

/-- Restriction on `2`-morphisms of the strict slice over `G`. -/
def map₂
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H : X ⟶ Y} (eta : F ⟶ H) : map F ⟶ map H :=
  FiberedCategoryOver.ofBasedNatTrans (basedMap₂ eta)

namespace map₂

/-- The total natural transformation underlying restriction on a `2`-morphism
is its ambient total natural transformation. -/
@[simp]
theorem toNatTrans
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H : X ⟶ Y} (eta : F ⟶ H) :
    FiberedCategoryOver.toNatTrans (map₂ eta) =
      FiberedCategoryOver.toNatTrans (StrictSlice.Hom₂.hom eta) := by
  change (basedMap₂ eta).toNatTrans = _
  exact basedMap₂.toNatTrans eta

end map₂

/-- Two restriction `2`-morphisms agree when all of their total-category
components agree. -/
theorem map₂.ext
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H : X ⟶ Y} {eta theta : F ⟶ H}
    (h : ∀ x : (obj X).total,
      (FiberedCategoryOver.toNatTrans (map₂ eta)).app x =
        (FiberedCategoryOver.toNatTrans (map₂ theta)).app x) :
    map₂ eta = map₂ theta := by
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  exact h x

/-- Restriction sends identity morphisms to identity morphisms. -/
@[simp]
theorem map.id
    (X : StrictSlice (FiberedCategoryOver.ofFunctor G)) :
    map (𝟙 X) = 𝟙 (obj X) := by
  apply ObjectProperty.FullSubcategory.ext
  apply BasedFunctor.ext
  change (basedMap (𝟙 X)).toFunctor = 𝟭 (obj X).total
  rw [basedMap.toFunctor]
  rw [StrictSlice.Hom.id_hom, FiberedCategoryOver.toFunctor.id]
  rfl

/-- Restriction sends composites to composites. -/
@[simp]
theorem map.comp
    {X Y Z : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) (H : Y ⟶ Z) :
    map (F ≫ H) = map F ≫ map H := by
  apply ObjectProperty.FullSubcategory.ext
  apply BasedFunctor.ext
  change (basedMap (F ≫ H)).toFunctor = (basedMap F).toFunctor ⋙ (basedMap H).toFunctor
  rw [basedMap.toFunctor, basedMap.toFunctor, basedMap.toFunctor,
    StrictSlice.Hom.comp_hom, FiberedCategoryOver.toFunctor.comp]
  rfl

/-- Restriction sends identity `2`-morphisms to identity `2`-morphisms. -/
@[simp]
theorem map₂.id
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) : map₂ (𝟙 F) = 𝟙 (map F) := by
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  change (FiberedCategoryOver.toNatTrans (map₂ (𝟙 F))).app x =
    (FiberedCategoryOver.toNatTrans (𝟙 (map F))).app x
  rw [map₂.toNatTrans, StrictSlice.Hom₂.id_hom]
  rfl

/-- Restriction preserves vertical composition of `2`-morphisms. -/
@[simp]
theorem map₂.comp
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H K : X ⟶ Y} (eta : F ⟶ H) (theta : H ⟶ K) :
    map₂ (eta ≫ theta) = map₂ eta ≫ map₂ theta := by
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  change (FiberedCategoryOver.toNatTrans (map₂ (eta ≫ theta))).app x =
    ((FiberedCategoryOver.toNatTrans (map₂ eta) ≫
      FiberedCategoryOver.toNatTrans (map₂ theta))).app x
  rw [map₂.toNatTrans, map₂.toNatTrans, map₂.toNatTrans,
    StrictSlice.Hom₂.comp_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves left whiskering with the transports determined by its
strict composition law. -/
theorem map₂.whiskerLeft
    {X Y Z : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) {H K : Y ⟶ Z} (eta : H ⟶ K) :
    map₂ (F ◁ eta) =
      eqToHom (map.comp F H) ≫ map F ◁ map₂ eta ≫
        eqToHom (map.comp F K).symm := by
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  change (FiberedCategoryOver.toNatTrans (map₂ (F ◁ eta))).app x =
    (FiberedCategoryOver.toNatTrans (eqToHom (map.comp F H)) ≫
      Functor.whiskerLeft (FiberedCategoryOver.toFunctor (map F))
        (FiberedCategoryOver.toNatTrans (map₂ eta)) ≫
      FiberedCategoryOver.toNatTrans (eqToHom (map.comp F K).symm)).app x
  rw [map₂.toNatTrans, StrictSlice.Hom₂.whiskerLeft_hom,
    toNatTrans_eqToHom, toNatTrans_eqToHom]
  simp only [eqToHom_refl, Category.id_comp, NatTrans.comp_app, NatTrans.id_app]
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restriction preserves right whiskering with the transports determined by
its strict composition law. -/
theorem map₂.whiskerRight
    {X Y Z : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H : X ⟶ Y} (eta : F ⟶ H) (K : Y ⟶ Z) :
    map₂ (eta ▷ K) =
      eqToHom (map.comp F K) ≫ map₂ eta ▷ map K ≫
        eqToHom (map.comp H K).symm := by
  apply ObjectProperty.hom_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext x
  change (FiberedCategoryOver.toNatTrans (map₂ (eta ▷ K))).app x =
    (FiberedCategoryOver.toNatTrans (eqToHom (map.comp F K)) ≫
      Functor.whiskerRight (FiberedCategoryOver.toNatTrans (map₂ eta))
        (FiberedCategoryOver.toFunctor (map K)) ≫
      FiberedCategoryOver.toNatTrans (eqToHom (map.comp H K).symm)).app x
  rw [map₂.toNatTrans, StrictSlice.Hom₂.whiskerRight_hom,
    toNatTrans_eqToHom, toNatTrans_eqToHom]
  simp only [eqToHom_refl, Category.id_comp, NatTrans.comp_app, NatTrans.id_app]
  exact (Category.comp_id _).symm

/-- The strict-pseudofunctor core of restriction along `G`. -/
private def core :
    StrictPseudofunctorPreCore
      (StrictSlice (FiberedCategoryOver.ofFunctor G))
      (FiberedCategoryOver.{uB, vB, uB, vB} B) where
  obj := obj
  map := map
  map₂ := map₂
  map_id := map.id
  map_comp := map.comp
  map₂_id := map₂.id
  map₂_comp := map₂.comp
  map₂_whisker_left := map₂.whiskerLeft
  map₂_whisker_right := map₂.whiskerRight

/-- Restriction from the strict slice over a discrete fibration `G` to fibred
categories over its domain `B`. -/
def functor (G : B ⥤ C) [G.IsDiscreteFibration] :
    StrictPseudofunctor
      (StrictSlice (FiberedCategoryOver.ofFunctor G))
      (FiberedCategoryOver.{uB, vB, uB, vB} B) :=
  StrictPseudofunctor.mk'' (core (G := G))

namespace functor

/-- The restriction strict pseudofunctor acts on objects by `Restrict.obj`. -/
@[simp]
theorem obj
    (G : B ⥤ C) [G.IsDiscreteFibration]
    (X : StrictSlice (FiberedCategoryOver.ofFunctor G)) :
    (functor G).obj X = Restrict.obj X := by
  rfl

/-- The restriction strict pseudofunctor acts on morphisms by `Restrict.map`. -/
@[simp]
theorem map
    (G : B ⥤ C) [G.IsDiscreteFibration]
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    (F : X ⟶ Y) : (functor G).map F = Restrict.map F := by
  rfl

/-- The restriction strict pseudofunctor acts on `2`-morphisms by
`Restrict.map₂`. -/
@[simp]
theorem map₂
    (G : B ⥤ C) [G.IsDiscreteFibration]
    {X Y : StrictSlice (FiberedCategoryOver.ofFunctor G)}
    {F H : X ⟶ Y} (eta : F ⟶ H) :
    (functor G).map₂ eta = Restrict.map₂ eta := by
  rfl

end functor

/- The non-`Prop` payload below is inherited from the supplied strict-slice
morphisms and cells. Any `sorryAx` is confined to compatibility and coherence
proofs. -/

end CategoryTheory.FiberedCategoryOver.Slice.Restrict
