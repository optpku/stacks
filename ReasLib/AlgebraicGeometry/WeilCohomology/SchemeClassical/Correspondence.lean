module

public import Mathlib.CategoryTheory.Idempotents.Karoubi
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.Logic.Relation
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.WeilCohomology.MotivicRealization
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.IsWeil
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.MotivicRealization

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace WeilCohomology

namespace SchemeClassicalTheory

/-- A first-class presentation of data (D0)--(D3) satisfying axioms (A)--(C). -/
structure Object
    (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] where
  /-- The chosen one-dimensional Tate line. -/
  TateLine : ModuleCat.{max (u + 1) v} F
  /-- A presentation of the category of smooth projective schemes. -/
  V : Cat.{max (u + 1) v, max (u + 1) v}
  /-- The dimension of each represented scheme. -/
  dimension : V → ℕ
  /-- The chosen product of represented schemes. -/
  product : V → V → V
  /-- The first projection from the chosen product. -/
  fst : ∀ X Y, product X Y ⟶ X
  /-- The second projection from the chosen product. -/
  snd : ∀ X Y, product X Y ⟶ Y
  /-- The chosen point object. -/
  point : V
  /-- The total cohomology algebra of each represented scheme. -/
  H : V → AlgCat.{max (u + 1) v} F
  /-- A presentation of the integral Chow ring, identified with geometric Chow
  theory by `theory.chowComparison` and `theory.chow_compatible`. -/
  CH : V → CommRingCat.{max (u + 1) v}
  /-- The cohomological and Tate bigrading. -/
  Hgrade : ∀ X, ℤ → Submodule F (H X)
  /-- The codimension grading on Chow groups. -/
  CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)
  /-- The total cohomology algebra is the direct sum of its bigraded pieces. -/
  hHgrade : ∀ X, GradedAlgebra (Hgrade X)
  /-- The Chow ring is the direct sum of its graded pieces. -/
  hCHgrade : ∀ X, GradedAlgebra (CHgrade X)
  /-- Pullback on graded Chow groups. -/
  cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X
  /-- Pushforward on total Chow groups. -/
  cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y
  /-- The classical Weil theory carried by these data. -/
  theory : @SchemeClassicalTheory k _ F _ _ TateLine _ _ V _
    dimension product fst snd point (fun X ↦ H X) (fun X ↦ CH X) _ _ _
    Hgrade CHgrade hHgrade hCHgrade cyclePullback cyclePushforward

namespace Object

/-- Assemble a classical-theory object from its explicit carriers, operations,
gradings, and axioms. -/
def of
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (TateLine : ModuleCat.{max (u + 1) v} F)
    (V : Cat.{max (u + 1) v, max (u + 1) v})
    (dimension : V → ℕ) (product : V → V → V)
    (fst : ∀ X Y, product X Y ⟶ X) (snd : ∀ X Y, product X Y ⟶ Y)
    (point : V) (H : V → AlgCat.{max (u + 1) v} F)
    (CH : V → CommRingCat.{max (u + 1) v})
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    (CHgrade : ∀ X, ℤ → Submodule ℤ (CH X))
    (hHgrade : ∀ X, GradedAlgebra (Hgrade X))
    (hCHgrade : ∀ X, GradedAlgebra (CHgrade X))
    (cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X)
    (cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y)
    (theory : @SchemeClassicalTheory k _ F _ _ TateLine _ _ V _
      dimension product fst snd point (fun X ↦ H X) (fun X ↦ CH X) _ _ _
      Hgrade CHgrade hHgrade hCHgrade cyclePullback cyclePushforward) :
    Object k F where
  TateLine := TateLine
  V := V
  dimension := dimension
  product := product
  fst := fst
  snd := snd
  point := point
  H := H
  CH := CH
  Hgrade := Hgrade
  CHgrade := CHgrade
  hHgrade := hHgrade
  hCHgrade := hCHgrade
  cyclePullback := cyclePullback
  cyclePushforward := cyclePushforward
  theory := theory

/-- The theory projection of `Object.of` is the supplied classical Weil theory. -/
theorem of_theory
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (TateLine : ModuleCat.{max (u + 1) v} F)
    (V : Cat.{max (u + 1) v, max (u + 1) v})
    (dimension : V → ℕ) (product : V → V → V)
    (fst : ∀ X Y, product X Y ⟶ X) (snd : ∀ X Y, product X Y ⟶ Y)
    (point : V) (H : V → AlgCat.{max (u + 1) v} F)
    (CH : V → CommRingCat.{max (u + 1) v})
    (Hgrade : ∀ X, ℤ → Submodule F (H X))
    (CHgrade : ∀ X, ℤ → Submodule ℤ (CH X))
    (hHgrade : ∀ X, GradedAlgebra (Hgrade X))
    (hCHgrade : ∀ X, GradedAlgebra (CHgrade X))
    (cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X)
    (cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y)
    (theory : @SchemeClassicalTheory k _ F _ _ TateLine _ _ V _
      dimension product fst snd point (fun X ↦ H X) (fun X ↦ CH X) _ _ _
      Hgrade CHgrade hHgrade hCHgrade cyclePullback cyclePushforward) :
    (of TateLine V dimension product fst snd point H CH Hgrade CHgrade
      hHgrade hCHgrade cyclePullback cyclePushforward theory).theory = theory := rfl

/-- A bundled classical-theory object is Weil when its stored theory is Weil
with the grading laws carried by the bundle. -/
def IsWeil {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (T : Object k F) : Prop :=
  @SchemeClassicalTheory.IsWeil k _ F _ _ T.TateLine _ _ T.V _
    T.dimension T.product T.fst T.snd T.point (fun X ↦ T.H X) (fun X ↦ T.CH X)
    _ _ _ T.Hgrade T.CHgrade T.hHgrade T.hCHgrade T.cyclePullback
    T.cyclePushforward T.theory

/-- The bundled classical-theory Weil condition is the Weil condition on the
stored theory with the stored grading laws. -/
theorem isWeil_iff {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (T : Object k F) :
    T.IsWeil ↔
      @SchemeClassicalTheory.IsWeil k _ F _ _ T.TateLine _ _ T.V _
        T.dimension T.product T.fst T.snd T.point (fun X ↦ T.H X) (fun X ↦ T.CH X)
        _ _ _ T.Hgrade T.CHgrade T.hHgrade T.hCHgrade T.cyclePullback
        T.cyclePushforward T.theory := Iff.rfl

end Object

end SchemeClassicalTheory

namespace MotivicRealization

/-- A ℚ-linear strong monoidal realization of Chow motives, compatible with the
Koszul symmetry and concentrated on the Tate motive in degree `-2`. -/
structure Admissible
    (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] where
  /-- The underlying realization functor. -/
  functor : Idempotents.Karoubi (AlgebraicGeometry.Correspondence.GradedCategory k) ⥤
    GradedObject ℤ (ModuleCat F)
  /-- The chosen ℚ-linear structure. -/
  linear : functor.Linear ℚ
  /-- The chosen strong monoidal structure. -/
  monoidal : functor.Monoidal
  /-- The chosen monoidal structure carries motivic symmetry to Koszul symmetry. -/
  koszul : @IsKoszulBraided k _ F _ functor monoidal
  /-- The Tate motive has no component outside degree `-2`. -/
  tate : ∀ i : ℤ, i ≠ -2 →
    IsZero ((functor.obj (ChowMotive.tateTwist (SchemeOverField.point k) 1)) i)

namespace Admissible

/-- Assemble an admissible realization from its functor and chosen structures. -/
def of
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (G : Idempotents.Karoubi (AlgebraicGeometry.Correspondence.GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (linear : G.Linear ℚ) (monoidal : G.Monoidal)
    (koszul : @IsKoszulBraided k _ F _ G monoidal)
    (tate : ∀ i : ℤ, i ≠ -2 →
      IsZero ((G.obj (ChowMotive.tateTwist (SchemeOverField.point k) 1)) i)) :
    Admissible k F where
  functor := G
  linear := linear
  monoidal := monoidal
  koszul := koszul
  tate := tate

/-- The functor projection of `Admissible.of` is the supplied realization functor. -/
theorem of_functor
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (G : Idempotents.Karoubi (AlgebraicGeometry.Correspondence.GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (linear : G.Linear ℚ) (monoidal : G.Monoidal)
    (koszul : @IsKoszulBraided k _ F _ G monoidal)
    (tate : ∀ i : ℤ, i ≠ -2 →
      IsZero ((G.obj (ChowMotive.tateTwist (SchemeOverField.point k) 1)) i)) :
    (of G linear monoidal koszul tate).functor = G := rfl

/-- The Tate-vanishing projection of `Admissible.of` is the supplied condition. -/
theorem of_tate
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (G : Idempotents.Karoubi (AlgebraicGeometry.Correspondence.GradedCategory k) ⥤
      GradedObject ℤ (ModuleCat F))
    (linear : G.Linear ℚ) (monoidal : G.Monoidal)
    (koszul : @IsKoszulBraided k _ F _ G monoidal)
    (tate : ∀ i : ℤ, i ≠ -2 →
      IsZero ((G.obj (ChowMotive.tateTwist (SchemeOverField.point k) 1)) i)) :
    (of G linear monoidal koszul tate).tate = tate := rfl

/-- The canonical cohomology evaluation of an admissible realization on the
smooth-projective scheme category.  It is obtained from the graph functor
already present in `MotivicRealization.cohomology`; no representative or
inverse is selected by this definition. -/
def evaluation {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (G : Admissible k F) :
    (AlgebraicGeometry.Correspondence.Graded.SchemeCategory k)ᵒᵖ ⥤
      GradedObject ℤ (ModuleCat F) :=
  MotivicRealization.cohomology G.functor

/-- Evaluation at a scheme is the realization of its canonical Chow motive. -/
theorem evaluation_obj {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (G : Admissible k F)
    (X : (AlgebraicGeometry.Correspondence.Graded.SchemeCategory k)ᵒᵖ) :
    G.evaluation.obj X = G.functor.obj (ChowMotive.h X.unop.scheme) := rfl

/-- Evaluation on morphisms applies the canonical graph functor. -/
theorem evaluation_map {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (G : Admissible k F)
    {X Y : (AlgebraicGeometry.Correspondence.Graded.SchemeCategory k)ᵒᵖ}
    (f : X ⟶ Y) :
    G.evaluation.map f = G.functor.map ((ChowMotive.hFunctor k).map f) := rfl

/-- An admissible motivic realization is Weil when pullback from any smooth
projective representative of the spectrum of global sections is bijective in
degree zero. -/
def IsWeil {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (G : Admissible k F) : Prop :=
  ∀ (X K : Correspondence.Category k) (s : X.scheme ⟶ K.scheme)
    (eK : K.scheme ≅ Over.mk (Scheme.Hom.globalSectionsSpecMap X.scheme.hom)),
    (s ≫ eK.hom).left = Scheme.toSpecΓ X.scheme.left →
      Function.Bijective ((MotivicRealization.pullback G.functor s) 0)

/-- The quantified degree-zero global-sections characterization of a Weil
admissible motivic realization. -/
theorem isWeil_iff {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    (G : Admissible k F) :
    G.IsWeil ↔
      ∀ (X K : Correspondence.Category k) (s : X.scheme ⟶ K.scheme)
        (eK : K.scheme ≅ Over.mk (Scheme.Hom.globalSectionsSpecMap X.scheme.hom)),
        (s ≫ eK.hom).left = Scheme.toSpecΓ X.scheme.left →
          Function.Bijective ((MotivicRealization.pullback G.functor s) 0) := Iff.rfl

namespace IsWeil

/-- A Weil admissible realization has bijective degree-zero pullback from a
smooth projective representative of the spectrum of global sections. -/
theorem globalSectionsPullback_bijective
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {G : Admissible k F} (hG : G.IsWeil)
    {X K : Correspondence.Category k} (s : X.scheme ⟶ K.scheme)
    (eK : K.scheme ≅ Over.mk (Scheme.Hom.globalSectionsSpecMap X.scheme.hom))
    (hs : (s ≫ eK.hom).left = Scheme.toSpecΓ X.scheme.left) :
    Function.Bijective ((MotivicRealization.pullback G.functor s) 0) := hG X K s eK hs

end IsWeil

end Admissible

end MotivicRealization

section StructureComparison

open scoped TensorProduct
open CategoryTheory.MonoidalCategory CategoryTheory.GradedObject.Monoidal

variable {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]

attribute [local instance] SchemeClassicalTheory.Object.hHgrade
  SchemeClassicalTheory.Object.hCHgrade

local instance representedSmooth (T : SchemeClassicalTheory.Object k F) (X : T.V) :
    Smooth (T.theory.scheme.obj X).hom := T.theory.smooth X

local instance representedProjective (T : SchemeClassicalTheory.Object k F) (X : T.V) :
    Projective (T.theory.scheme.obj X).hom := T.theory.projective X

local instance identityBivariantAddCommGroup (X : SchemeOverField k)
    [LocallyOfFiniteType X.hom] (i : ℤ) :
    AddCommGroup (BivariantClass (fun _ ↦ 0) (𝟙 X) i) :=
  BivariantClass.pointwiseAddCommGroup (fun _ ↦ 0) (𝟙 X) i

local instance geometricPointSmooth :
    Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := by
  change Smooth (𝟙 (Spec (CommRingCat.of k)))
  infer_instance

local instance geometricPointProjective :
    Projective (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := by
  change Projective (𝟙 (Spec (CommRingCat.of k)))
  infer_instance

local instance representedProductSmooth (T : SchemeClassicalTheory.Object k F)
    (X Y : T.V) : Smooth (T.theory.scheme.obj X ⨯ T.theory.scheme.obj Y).hom :=
  (Correspondence.Category.product
    ⟨T.theory.scheme.obj X, T.theory.smooth X, T.theory.projective X⟩
    ⟨T.theory.scheme.obj Y, T.theory.smooth Y, T.theory.projective Y⟩).property.1

local instance representedProductProjective (T : SchemeClassicalTheory.Object k F)
    (X Y : T.V) : Projective (T.theory.scheme.obj X ⨯ T.theory.scheme.obj Y).hom :=
  (Correspondence.Category.product
    ⟨T.theory.scheme.obj X, T.theory.smooth X, T.theory.projective X⟩
    ⟨T.theory.scheme.obj Y, T.theory.smooth Y, T.theory.projective Y⟩).property.2

namespace SchemeClassicalTheory.Object

/-- The actual smooth projective scheme represented by `X`, bundled without
choosing an equivalent representative. -/
def geometricObject (T : Object k F) (X : T.V) : Correspondence.Category k :=
  T.theory.motivicGeometricObject X

/-- A Chow class is read through the theory's existing geometric comparison
and then through the canonical operational-Chow-to-correspondence map.
Only the explicitly defined forward map of `cohomologyEquiv` is used. -/
def geometricCycle (T : Object k F) (X : T.V) (i : ℤ) (a : T.CHgrade X i) :
    Correspondence.Rational (SchemeOverField.point k) (T.theory.scheme.obj X) i :=
  T.theory.motivicGeometricCycle X i a

/-- The defining formula makes the geometric Chow comparison visible in every
cycle-class comparison; it is not an independently supplied equivalence. -/
@[simp] theorem geometricCycle_def (T : Object k F) (X : T.V) (i : ℤ)
    (a : T.CHgrade X i) :
    T.geometricCycle X i a =
      Correspondence.cohomologyEquiv (T.theory.scheme.obj X) i
        (1 ⊗ₜ[ℤ] T.theory.chowComparison.operational X i a) := rfl

/-- Compatibility alias for `Tate.powerEquiv`, the tensor powers of a specified
Tate-line isomorphism. -/
abbrev tatePowerCongr {L L' : Type*} [AddCommGroup L] [Module F L]
    [AddCommGroup L'] [Module F L'] (e : L ≃ₗ[F] L') :
    (n : ℤ) → Tate.Power F L n ≃ₗ[F] Tate.Power F L' n :=
  Tate.powerEquiv e

/-- A change of presentation preserving the geometric functor, its product
projections and point, the graded cohomology algebra and pullbacks, and the
geometric Chow comparison. Cycle classes and traces are compared on genuine
external Tate twists, using tensor powers of the specified Tate-line map. -/
structure StructureIso (T S : Object k F) where
  /-- Equivalent presentations may have different object carriers. -/
  domain : T.V ≌ S.V
  /-- The scheme comparison is natural for all geometric morphisms. -/
  scheme : T.theory.scheme ≅ domain.functor ⋙ S.theory.scheme
  /-- The product isomorphism preserves both projections. -/
  products : ∀ X Y, domain.functor.obj (T.product X Y) ≅
    S.product (domain.functor.obj X) (domain.functor.obj Y)
  products_fst : ∀ X Y,
    (products X Y).hom ≫ S.fst _ _ = domain.functor.map (T.fst X Y)
  products_snd : ∀ X Y,
    (products X Y).hom ≫ S.snd _ _ = domain.functor.map (T.snd X Y)
  /-- The point comparison respects the actual map to Spec(k). -/
  point : domain.functor.obj T.point ≅ S.point
  point_scheme : S.theory.scheme.map point.hom ≫ S.theory.schemePoint.hom =
    (scheme.app T.point).inv ≫ T.theory.schemePoint.hom
  /-- The external Tate line is part of the isomorphism. -/
  tate : T.TateLine ≃ₗ[F] S.TateLine
  /-- Total-algebra isomorphisms preserve the unit and cup multiplication. -/
  cohomology : ∀ X, T.H X ≃ₐ[F] S.H (domain.functor.obj X)
  cohomology_grade : ∀ X i (a : T.H X),
    a ∈ T.Hgrade X i ↔ cohomology X a ∈ S.Hgrade (domain.functor.obj X) i
  pullback : ∀ {X Y} (f : X ⟶ Y) (a : T.H Y),
    cohomology X (T.theory.pullback f a) =
      S.theory.pullback (domain.functor.map f) (cohomology Y a)
  /-- The integral Chow rings and codimension gradings are preserved. -/
  chow : ∀ X, T.CH X ≃+* S.CH (domain.functor.obj X)
  chow_grade : ∀ X i (a : T.CH X),
    a ∈ T.CHgrade X i ↔ chow X a ∈ S.CHgrade (domain.functor.obj X) i
  chow_pullback : ∀ {X Y} (f : X ⟶ Y) (a : T.CH Y),
    chow X (T.cyclePullback f a) =
      S.cyclePullback (domain.functor.map f) (chow Y a)
  chow_pushforward : ∀ {X Y} (f : X ⟶ Y) (a : T.CH X),
    chow Y (T.cyclePushforward f a) =
      S.cyclePushforward (domain.functor.map f) (chow X a)
  /-- The Chow isomorphism is the geometric transport of the stored comparison. -/
  chow_comparison : ∀ X i (a : T.CHgrade X i),
    S.theory.chowComparison.operational (domain.functor.obj X) i
        ⟨chow X a, (chow_grade X i a).mp a.property⟩ =
      ChowCohomology.restrictDegree (fun _ ↦ 0) (scheme.app X).inv i
        (T.theory.chowComparison.operational X i a)
  /-- The cycle-class diagram uses the same Chow and Tate-line comparisons. -/
  cycleClass : ∀ X i (a : T.CHgrade X i),
    TensorProduct.map (cohomology X).toLinearMap (Tate.powerEquiv tate i).toLinearMap
        (twistedInclusion (T.Hgrade X) (2 * i) i
          (T.theory.twistedCycleClass X i a)) =
      twistedInclusion (S.Hgrade (domain.functor.obj X)) (2 * i) i
        (S.theory.twistedCycleClass (domain.functor.obj X) i
          ⟨chow X a, (chow_grade X i a).mp a.property⟩)
  /-- The trace diagram uses tensor powers of the same Tate-line comparison. -/
  trace : ∀ X d (hT : T.theory.IsNonemptyEquidimensional X d)
      (hS : S.theory.IsNonemptyEquidimensional (domain.functor.obj X) d)
      (a : T.theory.twistedCohomology X d),
    S.theory.twistedIntegral hS
        (TensorProduct.map (cohomology X).toLinearMap
          (Tate.powerEquiv tate d).toLinearMap a) = T.theory.twistedIntegral hT a

/-- Isomorphism classes, with the equivalence relation generated by actual
structure isomorphisms. This identifies changes of presentation, not arbitrary
bijections of the bundled carrier types. -/
def IsoClass (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] :=
  Quotient (Relation.EqvGen.setoid
    (fun T S : Object k F ↦ Nonempty (StructureIso T S)))

/-- The class of an explicitly supplied presentation. -/
def classOf (T : Object k F) : IsoClass k F := Quotient.mk _ T

/-- Every structure isomorphism gives equality of classes. -/
theorem classOf_eq {T S : Object k F} (e : StructureIso T S) :
    classOf T = classOf S :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e⟩)

/-- Weil theories modulo the same structure isomorphisms. Restricting before
quotienting keeps the Weil condition explicit, without selecting a representative. -/
def WeilIsoClass (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] :=
  Quotient (Relation.EqvGen.setoid
    (fun T S : { T : Object k F // T.IsWeil } ↦ Nonempty (StructureIso T.val S.val)))

/-- The class of a specified Weil theory. -/
def weilClassOf (T : { T : Object k F // T.IsWeil }) : WeilIsoClass k F :=
  Quotient.mk _ T

end SchemeClassicalTheory.Object

namespace MotivicRealization.Admissible

/-- An isomorphism of admissible realizations is a monoidal natural
isomorphism. Its components are already graded F-linear maps, and naturality
ranges over every rational motivic correspondence. -/
structure StructureIso (G H : Admissible k F) where
  iso : G.functor ≅ H.functor
  monoidal :
    letI := G.monoidal
    letI := H.monoidal
    iso.hom.IsMonoidal

/-- Admissible realizations modulo monoidal natural isomorphism. -/
def IsoClass (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] :=
  Quotient (Relation.EqvGen.setoid
    (fun G H : Admissible k F ↦ Nonempty (StructureIso G H)))

/-- The class of a specified realization. -/
def classOf (G : Admissible k F) : IsoClass k F := Quotient.mk _ G

/-- A monoidal natural isomorphism gives equality of realization classes. -/
theorem classOf_eq {G H : Admissible k F} (e : StructureIso G H) :
    classOf G = classOf H :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨e⟩)

/-- Weil admissible realizations modulo monoidal natural isomorphism. -/
def WeilIsoClass (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] :=
  Quotient (Relation.EqvGen.setoid
    (fun G H : { G : Admissible k F // G.IsWeil } ↦ Nonempty (StructureIso G.val H.val)))

/-- The class of a specified Weil realization. -/
def weilClassOf (G : { G : Admissible k F // G.IsWeil }) : WeilIsoClass k F :=
  Quotient.mk _ G

end MotivicRealization.Admissible

/-- The bundled facade of the motive-layer compatibility record. All diagrams
are defined in `SchemeClassical.MotivicRealization`, independently of this file. -/
abbrev ClassicalTheoryStructureIso
    (T : SchemeClassicalTheory.Object k F)
    (G : MotivicRealization.Admissible k F) :=
  T.theory.MotivicCompatibility G.functor G.linear G.monoidal

/-! ### Structure-preserving correspondences of classes

The class equivalences below are not arbitrary bijections: their values on
classes are required to agree with the supplied structure comparison.  The
record keeps the two directions of this evaluation visible to consumers. -/

structure ClassCorrespondence
    (A B X Y : Type*) (classA : X → A) (classB : Y → B)
    (R : X → Y → Prop) where
  /-- The induced equivalence on structure-isomorphism classes. -/
  equiv : A ≃ B
  /-- A class equality supplied by the correspondence yields a comparison. -/
  forward : ∀ x y, equiv (classA x) = classB y → R x y
  /-- Every comparison is represented by the corresponding class equality. -/
  backward : ∀ x y, R x y → equiv (classA x) = classB y

theorem ClassCorrespondence.evaluation_iff
    {A B X Y : Type*} {classA : X → A} {classB : Y → B}
    {R : X → Y → Prop} (c : ClassCorrespondence A B X Y classA classB R)
    (x : X) (y : Y) :
    c.equiv (classA x) = classB y ↔ R x y :=
  ⟨c.forward x y, c.backward x y⟩

abbrev ClassicalTheoryCorrespondence
    (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] :=
  ClassCorrespondence
    (SchemeClassicalTheory.Object.IsoClass k F)
    (MotivicRealization.Admissible.IsoClass k F)
    (SchemeClassicalTheory.Object k F)
    (MotivicRealization.Admissible k F)
    SchemeClassicalTheory.Object.classOf
    MotivicRealization.Admissible.classOf
    (fun T G => Nonempty (ClassicalTheoryStructureIso T G))

abbrev WeilTheoryCorrespondence
    (k : Type u) [Field k] (F : Type v) [Field F] [CharZero F] :=
  ClassCorrespondence
    (SchemeClassicalTheory.Object.WeilIsoClass k F)
    (MotivicRealization.Admissible.WeilIsoClass k F)
    { T : SchemeClassicalTheory.Object k F // T.IsWeil }
    { G : MotivicRealization.Admissible k F // G.IsWeil }
    SchemeClassicalTheory.Object.weilClassOf
    MotivicRealization.Admissible.weilClassOf
    (fun T G => Nonempty (ClassicalTheoryStructureIso T.val G.val))

theorem classicalTheoryCorrespondence_forward
    (c : ClassicalTheoryCorrespondence k F)
    (T : SchemeClassicalTheory.Object k F)
    (G : MotivicRealization.Admissible k F)
    (h : c.equiv (SchemeClassicalTheory.Object.classOf T) =
      MotivicRealization.Admissible.classOf G) :
    Nonempty (ClassicalTheoryStructureIso T G) :=
  c.forward T G h

theorem classicalTheoryCorrespondence_backward
    (c : ClassicalTheoryCorrespondence k F)
    (T : SchemeClassicalTheory.Object k F)
    (G : MotivicRealization.Admissible k F)
    (h : Nonempty (ClassicalTheoryStructureIso T G)) :
    c.equiv (SchemeClassicalTheory.Object.classOf T) =
      MotivicRealization.Admissible.classOf G :=
  c.backward T G h

theorem weilTheoryCorrespondence_forward
    (c : WeilTheoryCorrespondence k F)
    (T : { T : SchemeClassicalTheory.Object k F // T.IsWeil })
    (G : { G : MotivicRealization.Admissible k F // G.IsWeil })
    (h : c.equiv (SchemeClassicalTheory.Object.weilClassOf T) =
      MotivicRealization.Admissible.weilClassOf G) :
    Nonempty (ClassicalTheoryStructureIso T.val G.val) :=
  c.forward T G h

theorem weilTheoryCorrespondence_backward
    (c : WeilTheoryCorrespondence k F)
    (T : { T : SchemeClassicalTheory.Object k F // T.IsWeil })
    (G : { G : MotivicRealization.Admissible k F // G.IsWeil })
    (h : Nonempty (ClassicalTheoryStructureIso T.val G.val)) :
    c.equiv (SchemeClassicalTheory.Object.weilClassOf T) =
      MotivicRealization.Admissible.weilClassOf G :=
  c.backward T G h

namespace ClassicalTheoryStructureIso

/-- A comparison is determined by its coherent normalization and its
homogeneous maps; every remaining field is a proposition. -/
@[ext] theorem ext {T : SchemeClassicalTheory.Object k F}
    {G : MotivicRealization.Admissible k F} {e e' : ClassicalTheoryStructureIso T G}
    (hn : e.normalization = e'.normalization) (hc : e.comparison = e'.comparison) :
    e = e' := by
  cases e
  cases e'
  cases hn
  cases hc
  rfl

/-- The Tate-line comparison induced by the same coherent coordinates used
in the cycle and trace diagrams. Its inverse is explicitly supplied by those
coordinates; no invertibility proposition is used to choose it. -/
def tateComparison {T : SchemeClassicalTheory.Object k F}
    {G : MotivicRealization.Admissible k F} (e : ClassicalTheoryStructureIso T G) :
    T.TateLine ≃ₗ[F]
      (G.functor.obj (ChowMotive.tateTwist (SchemeOverField.point k) (-(-1)))) (2 * (-1)) :=
  (Tate.lineCoordinate T.theory.tateLine_rank).trans
    (e.normalization.degreeIso (-1)).toLinearEquiv

@[simp] theorem tateComparison_apply {T : SchemeClassicalTheory.Object k F}
    {G : MotivicRealization.Admissible k F} (e : ClassicalTheoryStructureIso T G)
    (t : T.TateLine) :
    e.tateComparison t =
      (e.normalization.degreeIso (-1)).hom (Tate.lineCoordinate T.theory.tateLine_rank t) := rfl

end ClassicalTheoryStructureIso

/-- Stacks 0FHM, on structure-isomorphism classes.  The correspondence record
bundles the bijection with both directions of the canonical
realization/evaluation comparison, rather than asserting an unspecified
bijection between two carrier types. -/
theorem classicalTheoryCorrespondence :
    Nonempty (ClassicalTheoryCorrespondence k F) := sorry

/-- Stacks 0GIJ: the same canonical correspondence restricted to Weil theories
and realizations, with the Weil hypotheses explicit before taking classes. -/
theorem weilTheoryCorrespondence :
    Nonempty (WeilTheoryCorrespondence k F) := sorry

end StructureComparison

end WeilCohomology
