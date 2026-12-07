module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ProjectionEquivalence.Right
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic

/-!
# Submersive morphisms of algebraic stacks

A morphism of algebraic stacks is submersive when it induces a quotient map on
underlying point spaces, and universally submersive when every 2-fibre-product
base change is submersive. The defining quotient-map property uses the canonical
topology on points, with a comparison to any topology satisfying its atlas characterization.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/-- The map on points induced by `f` is a quotient map with respect to the given
topologies on the source and target point spaces. -/
def isQuotientMapOnPoints {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y]
    (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y))
    (f : X ⟶ Y) : Prop :=
  @Topology.IsQuotientMap (Points X) (Points Y) τX τY (Points.map f)

private theorem points_map_eq_of_iso {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f g : X ⟶ Y} (e : f ≅ g) :
    Points.map f = Points.map g := by
  funext x
  refine Quotient.inductionOn x ?_
  intro p
  change Points.mk (p.map f) = Points.mk (p.map g)
  apply Quotient.sound
  exact ⟨{
    point := p.map f
    left := FieldValuedPoint.Factorization.refl (p.map f)
    right := {
      schemeHom := 𝟙 _
      fac_structure := Category.id_comp _
      fac_iso := (FieldValuedPoint.Factorization.refl (p.map g)).fac_iso ≪≫
        (Bicategory.whiskerLeftIso p.hom e).symm } }⟩

/-- Being a quotient map on points means the induced map is coinducing and
surjective for the given topologies. -/
theorem isQuotientMapOnPoints_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y]
    (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y))
    (f : X ⟶ Y) :
    isQuotientMapOnPoints τX τY f ↔
      @Topology.IsCoinducing (Points X) (Points Y) τX τY (Points.map f) ∧
        Function.Surjective (Points.map f) :=
  ⟨fun h ↦ ⟨h.isCoinducing, h.surjective⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A morphism of algebraic stacks induces a quotient map on canonical point
spaces. -/
def pointsIsQuotientMap {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop :=
  isQuotientMapOnPoints (Points.topology X) (Points.topology Y) f

/-- A morphism induces a quotient map on points if it does so for every pair of
canonical topologies on the source and target. -/
theorem pointsIsQuotientMap_iff {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) :
    pointsIsQuotientMap f ↔
      ∀ (τX : TopologicalSpace (Points X)) (τY : TopologicalSpace (Points Y)),
        IsPointsTopology X τX → IsPointsTopology Y τY →
          isQuotientMapOnPoints τX τY f :=
  by
    constructor
    · intro hf τX τY hX hY
      have hτX := isPointsTopology_unique hX (isPointsTopology_pointsTopology X)
      have hτY := isPointsTopology_unique hY (isPointsTopology_pointsTopology Y)
      subst τX
      subst τY
      exact hf
    · intro hf
      exact hf (Points.topology X) (Points.topology Y)
        (isPointsTopology_pointsTopology X) (isPointsTopology_pointsTopology Y)

/-- A morphism of algebraic stacks is submersive if the induced map on
underlying point spaces is a quotient map. This is distinct from a submersion
of differential manifolds. -/
@[mk_iff]
class Submersive {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- The map on points induced by `f` is a quotient map for the canonical
  topologies. -/
  isQuotientMap : pointsIsQuotientMap f

namespace Submersive

/-- The identity morphism of an algebraic stack is submersive. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    Submersive (𝟙 X) :=
  by
    constructor
    change @Topology.IsQuotientMap (Points X) (Points X)
      (Points.topology X) (Points.topology X) (Points.map (𝟙 X))
    have hmap : Points.map (𝟙 X) = (fun x ↦ x) := funext Points.map_id
    rw [hmap]
    exact Topology.IsQuotientMap.id

/-- A submersive morphism induces a quotient map on points for any pair of
canonical topologies. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y} [Submersive f]
    {τX : TopologicalSpace (Points X)} {τY : TopologicalSpace (Points Y)}
    (hX : IsPointsTopology X τX) (hY : IsPointsTopology Y τY) :
    isQuotientMapOnPoints τX τY f :=
  (pointsIsQuotientMap_iff f).mp (Submersive.isQuotientMap (f := f)) τX τY hX hY

/-- A morphism is submersive as soon as it induces a quotient map on canonical
point spaces. -/
theorem of {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y}
    (hf : pointsIsQuotientMap f) : Submersive f :=
  ⟨hf⟩

private theorem submersive_of_equivalence {S : Scheme.{u}}
    {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    (e : X ≌ Y) : Submersive e.hom := by
  apply Submersive.of
  change @Topology.IsQuotientMap (Points X) (Points Y)
    (Points.topology X) (Points.topology Y) (Points.map e.hom)
  have hleft : Function.LeftInverse (Points.map e.hom) (Points.map e.inv) := by
    intro y
    calc
      Points.map e.hom (Points.map e.inv y) = Points.map (e.inv ≫ e.hom) y :=
        (Points.map_comp e.inv e.hom y).symm
      _ = Points.map (𝟙 Y) y := congrFun (points_map_eq_of_iso e.counit) y
      _ = y := Points.map_id y
  exact Topology.IsQuotientMap.of_inverse (Points.continuous_map e.inv)
    (Points.continuous_map e.hom) hleft

private theorem submersive_of_iso_comp {S : Scheme.{u}}
    {A B C : GroupoidsOver S} [AlgebraicStack A] [AlgebraicStack B]
    [AlgebraicStack C] (e : A ≌ B) {t : B ⟶ C} {s : A ⟶ C}
    (i : e.hom ≫ t ≅ s) [Submersive t] : Submersive s := by
  apply Submersive.of
  change @Topology.IsQuotientMap (Points A) (Points C)
    (Points.topology A) (Points.topology C) (Points.map s)
  rw [← points_map_eq_of_iso i]
  have hcomp : Points.map (e.hom ≫ t) = Points.map t ∘ Points.map e.hom := by
    funext x
    exact Points.map_comp e.hom t x
  rw [hcomp]
  exact (Submersive.isQuotientMap (f := t)).comp
    (Submersive.submersive_of_equivalence e).isQuotientMap

end Submersive

/-- A morphism of algebraic stacks is universally submersive if every
2-fibre-product base change induces a quotient map on underlying point
spaces. -/
@[mk_iff]
class UniversallySubmersive {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] (f : X ⟶ Y) : Prop where
  /-- Every 2-fibre-product base change of `f` is a submersive morphism. -/
  submersive_baseChange {Z P : GroupoidsOver S}
      [AlgebraicStack Z] [AlgebraicStack P]
      {g : Z ⟶ Y} {fst : P ⟶ X} {snd : P ⟶ Z} (iso : fst ≫ f ≅ snd ≫ g) :
      (CategoryTheory.Bicategory.PseudoPullbackCone.mk f g P fst snd iso).IsBilimit → Submersive snd

namespace UniversallySubmersive

/-- The identity morphism of an algebraic stack is universally submersive. -/
instance id {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X] :
    UniversallySubmersive (𝟙 X) :=
  by
    constructor
    intro Z P _ _ g fst snd iso h
    letI := h
    let e := (CategoryTheory.Bicategory.PseudoPullbackCone.sndEquivalence
      (CategoryTheory.Bicategory.PseudoPullbackCone.mk (𝟙 X) g P fst snd iso)
      (CategoryTheory.Bicategory.Equivalence.OnHom.id X)).toEquivalence
    exact Submersive.submersive_of_equivalence (X := P) (Y := Z) e

/-- A universally submersive morphism has submersive 2-fibre-product base
changes. -/
theorem spec {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y} [UniversallySubmersive f]
    {Z P : GroupoidsOver S} [AlgebraicStack Z] [AlgebraicStack P]
    {g : Z ⟶ Y} {fst : P ⟶ X} {snd : P ⟶ Z} (iso : fst ≫ f ≅ snd ≫ g)
    (h : (CategoryTheory.Bicategory.PseudoPullbackCone.mk f g P fst snd iso).IsBilimit) : Submersive snd :=
  UniversallySubmersive.submersive_baseChange iso h

/-- The chosen 2-fibre-product projection `Z ×_Y X ⟶ Z` of a universally
submersive morphism `f : X ⟶ Y` is submersive. -/
instance twoFibreProduct_snd {S : Scheme.{u}} {X Y Z : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] [AlgebraicStack Z]
    {f : X ⟶ Y} (g : Z ⟶ Y) [UniversallySubmersive f] :
    Submersive (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g) :=
  UniversallySubmersive.spec (TwoFibreProduct.comparisonIso f g)
    (TwoFibreProduct.cone.isBilimit f g)

end UniversallySubmersive

/-- A universally submersive morphism of algebraic stacks is submersive. -/
instance instSubmersive_of_universallySubmersive {S : Scheme.{u}}
    {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    (f : X ⟶ Y) [UniversallySubmersive f] : Submersive f :=
  by
    let c := CategoryTheory.Bicategory.PseudoPullbackCone.ofRightEquivalence f
      (CategoryTheory.Bicategory.Equivalence.OnHom.id Y)
    have hc : c.IsBilimit :=
      CategoryTheory.Bicategory.PseudoPullbackCone.ofRightEquivalence.isBilimit f _
    have h : Submersive (f ≫ 𝟙 Y) :=
      UniversallySubmersive.spec c.iso hc
    apply Submersive.of
    change @Topology.IsQuotientMap (Points X) (Points Y)
      (Points.topology X) (Points.topology Y) (Points.map f)
    have hm : Points.map (f ≫ 𝟙 Y) = Points.map f := by
      funext x
      simp only [Points.map_comp, Points.map_id]
    rw [← hm]
    exact h.isQuotientMap

/-- A submersive morphism of algebraic stacks is surjective. -/
instance instSurjective_of_submersive {S : Scheme.{u}}
    {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    (f : X ⟶ Y) [Submersive f] : Surjective f :=
  Surjective.of ((Submersive.spec (f := f)
    (isPointsTopology_pointsTopology X) (isPointsTopology_pointsTopology Y)).surjective)

/-- A morphism of algebraic stacks is universally submersive if and only if
every chosen 2-fibre-product projection `Z ×_Y X ⟶ Z` is submersive. -/
theorem universallySubmersive_iff_twoFibreProduct_snd {S : Scheme.{u}}
    {X Y : GroupoidsOver S} [AlgebraicStack X] [AlgebraicStack Y]
    (f : X ⟶ Y) :
    UniversallySubmersive f ↔
      ∀ {Z : GroupoidsOver S} [AlgebraicStack Z] (g : Z ⟶ Y),
        Submersive (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g) :=
  by
    constructor
    · intro hf Z _ g
      letI := hf
      exact UniversallySubmersive.twoFibreProduct_snd g
    · intro hf
      constructor
      intro Z P instZ instP g fst snd iso h
      letI := instZ
      letI := instP
      let c := CategoryTheory.Bicategory.PseudoPullbackCone.mk f g P fst snd iso
      letI : c.IsBilimit := h
      letI : AlgebraicStack
          (TwoFibreProduct.apex.{u + 1, u, u + 1, u} f g) :=
        AlgebraicStack.instTwoFibreProduct
      letI : Submersive
          (TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g) := hf g
      exact Submersive.submersive_of_iso_comp (A := P) (B :=
          TwoFibreProduct.apex.{u + 1, u, u + 1, u} f g) (C := Z)
        (t := TwoFibreProduct.snd.{u + 1, u, u + 1, u} f g) (s := snd)
        (CategoryTheory.Bicategory.PseudoPullbackCone.apexEquivalence c
          (TwoFibreProduct.cone.{u + 1, u, u + 1, u} f g))
        (CategoryTheory.Bicategory.PseudoPullbackCone.apexEquivalence.homSndIso c
          (TwoFibreProduct.cone.{u + 1, u, u + 1, u} f g))

end AlgebraicGeometry.AlgebraicStack
