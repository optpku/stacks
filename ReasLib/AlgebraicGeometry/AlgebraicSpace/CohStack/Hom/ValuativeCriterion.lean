module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ValuationRing
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.RingTheory.Valuation.Extension
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Existence part of the valuative criterion at CohStack size

A 1-morphism in `FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)`
satisfies the existence part of the valuative criterion when every solid
2-commutative valuative square admits a dominating extension of valuation rings
together with a dotted arrow of the induced outer rectangle.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open CategoryTheory.BasedFunctor
open CategoryTheory.FiberedCategoryOver.Groupoids
open scoped Bicategory
open scoped CategoryTheory.BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack.Hom

open Classifying

/-- A valuative commutative square over a 1-morphism `f : X ⟶ Y` of groupoid
fibrations over `Over S`, in the Hom-universe of `CohStack.toGroupoids`, is a
solid 2-commutative diagram `Spec(K) ⟶ X`, `Spec(R) ⟶ Y` with vertical arrow
`Spec(K) ⟶ Spec(R)`, where `R` is a valuation ring and `K` is a field of
fractions of `R`. -/
structure ValuativeCommSq {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) where
  /-- The underlying scheme-valued square over the identity of the base. -/
  baseSquare : AlgebraicGeometry.ValuativeCommSq (𝟙 S)
  /-- The top map `Spec(K) ⟶ X` of groupoid fibrations over `S`. -/
  i₁ :
    Classifying.slice
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap baseSquare.R baseSquare.K)) ≫ baseSquare.i₂)) ⟶
      X
  /-- The bottom map `Spec(R) ⟶ Y` of groupoid fibrations over `S`. -/
  i₂ : Classifying.slice (Over.mk baseSquare.i₂) ⟶ Y
  /-- The 2-cell `j ≫ y ≅ x ≫ f` witnessing 2-commutativity of the solid square. -/
  iso :
    Classifying.overMap
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap baseSquare.R baseSquare.K))) rfl) ≫
      i₂ ≅
      i₁ ≫ f

namespace ValuativeCommSq

variable {S : Scheme.{u}}
variable {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
variable {f : X ⟶ Y}

/-- The valuation domain of a valuative square. -/
abbrev R (sq : ValuativeCommSq f) : Type u := sq.baseSquare.R

/-- The commutative ring structure of the valuation domain. -/
abbrev commRing (sq : ValuativeCommSq f) : CommRing sq.R := sq.baseSquare.commRing

/-- The valuation ring is an integral domain. -/
abbrev domain (sq : ValuativeCommSq f) : IsDomain sq.R := sq.baseSquare.domain

/-- The valuation-ring structure of the domain. -/
abbrev valuationRing (sq : ValuativeCommSq f) : ValuationRing sq.R :=
  sq.baseSquare.valuationRing

/-- The fraction field of a valuative square. -/
abbrev K (sq : ValuativeCommSq f) : Type u := sq.baseSquare.K

/-- The field structure of the fraction field. -/
abbrev field (sq : ValuativeCommSq f) : Field sq.K := sq.baseSquare.field

/-- The algebra structure from the valuation domain to its fraction field. -/
abbrev algebra (sq : ValuativeCommSq f) : Algebra sq.R sq.K := sq.baseSquare.algebra

/-- The field is a fraction ring of the valuation domain. -/
abbrev isFractionRing (sq : ValuativeCommSq f) : IsFractionRing sq.R sq.K :=
  sq.baseSquare.isFractionRing

/-- The structure morphism of the valuation-ring spectrum over the base. -/
abbrev structureHom (sq : ValuativeCommSq f) : Spec (.of sq.R) ⟶ S :=
  sq.baseSquare.i₂

/-- Construct a valuative commutative square from a valuation ring, a field of
fractions, a structure morphism over `S`, the two solid arrows, and a 2-cell. -/
def of (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (structureHom : Spec (.of R) ⟶ S)
    (i₁ :
      Classifying.slice
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ structureHom)) ⟶
        X)
    (i₂ : Classifying.slice (Over.mk structureHom) ⟶ Y)
    (iso :
      Classifying.overMap
          (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl) ≫
        i₂ ≅
        i₁ ≫ f) :
    ValuativeCommSq f where
  baseSquare :=
    { R := R
      K := K
      i₁ := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ structureHom
      i₂ := structureHom
      commSq := ⟨Category.comp_id _⟩ }
  i₁ := i₁
  i₂ := i₂
  iso := iso

/-- The two solid arrows and their invertible comparison are those supplied to the constructor. -/
theorem of_spec (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (structureHom : Spec (.of R) ⟶ S)
    (i₁ :
      Classifying.slice
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ structureHom)) ⟶
        X)
    (i₂ : Classifying.slice (Over.mk structureHom) ⟶ Y)
    : ∀ iso,
    let sq : ValuativeCommSq f :=
      of (S := S) (X := X) (Y := Y) (f := f) R K structureHom i₁ i₂ iso
    HEq sq.i₁ i₁ ∧ HEq sq.i₂ i₂ ∧ HEq sq.iso iso := by
  intro iso
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- `Spec(R)` as a scheme over `S`. -/
abbrev specR (sq : ValuativeCommSq f) : Over S := Over.mk sq.structureHom

/-- `Spec(K)` as a scheme over `S`, via the algebra map `R → K`. -/
abbrev specK (sq : ValuativeCommSq f) : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom)

/-- The vertical morphism `Spec(K) ⟶ Spec(R)` of groupoid fibrations over `S`. -/
abbrev verticalMap (sq : ValuativeCommSq f) :
    Classifying.slice sq.specK ⟶ Classifying.slice sq.specR :=
  Classifying.overMap
    (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K))) rfl)

/-- The 2-cell `j ≫ y ≅ x ≫ f` of a solid valuative square. -/
def two_commute (sq : ValuativeCommSq f) :
    sq.verticalMap ≫ sq.i₂ ≅ sq.i₁ ≫ f :=
  sq.iso

/-- The solid valuative square, viewed as a 2-commutative cospan cone. -/
def toCone (sq : ValuativeCommSq f) : Bicategory.PseudoPullbackCone sq.i₂ f where
  pt := Classifying.slice sq.specK
  fst := sq.verticalMap
  snd := sq.i₁
  iso := sq.iso

/-- Reconstructing a valuative square from its fields recovers the valuation ring. -/
theorem of_R (sq : ValuativeCommSq f) :
    (of sq.R sq.K sq.structureHom sq.i₁ sq.i₂ sq.iso).R = sq.R := rfl

/-- `specR` is `Over.mk` of the structure morphism of `Spec(R)`. -/
theorem specR_eq (sq : ValuativeCommSq f) :
    sq.specR = Over.mk sq.structureHom := rfl

/-- `specK` is `Over.mk` of the structure morphism of `Spec(K)`. -/
theorem specK_eq (sq : ValuativeCommSq f) :
    sq.specK =
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom) := rfl

/-- The vertical arrow is `overMap` of `Over.homMk` of `Spec.map` of the algebra map. -/
theorem verticalMap_eq (sq : ValuativeCommSq f) :
    sq.verticalMap =
      Classifying.overMap
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K))) rfl) := rfl

/-- `two_commute` is the stored 2-cell of the valuative square. -/
theorem two_commute_eq (sq : ValuativeCommSq f) : two_commute sq = sq.iso := rfl

/-- The apex of `toCone` is the slice of `Spec(K)`. -/
theorem toCone_pt (sq : ValuativeCommSq f) :
    sq.toCone.pt = Classifying.slice sq.specK := rfl

/-- The two structure morphisms `Spec(K') ⟶ S` obtained via `K` and via `R'`
agree. -/
theorem specK_compat_of (sq : ValuativeCommSq f) (R' : Type u) [CommRing R']
    [IsDomain R'] [ValuationRing R'] (K' : Type u) [Field K'] [Algebra sq.R R']
    [Algebra sq.K K'] [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K'] :
    Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom := by
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  apply congrArg (fun g : CommRingCat.of sq.R ⟶ CommRingCat.of K' =>
    Spec.map g ≫ sq.structureHom)
  change CommRingCat.ofHom ((algebraMap sq.K K').comp (algebraMap sq.R sq.K)) =
    CommRingCat.ofHom ((algebraMap R' K').comp (algebraMap sq.R R'))
  rw [← IsScalarTower.algebraMap_eq sq.R sq.K K',
    ← IsScalarTower.algebraMap_eq sq.R R' K']

/-- The two paths `Spec(K') ⟶ Spec(R)` of an extended valuative square agree. -/
theorem verticalMap_comp_toSpecR_of (sq : ValuativeCommSq f) (R' : Type u)
    [CommRing R'] [IsDomain R'] [ValuationRing R'] (K' : Type u) [Field K']
    [Algebra sq.R R'] [Algebra sq.K K'] [Algebra R' K'] [Algebra sq.R K']
    [IsFractionRing R' K'] [IsExtensionOfValuationRings sq.R R']
    [IsScalarTower sq.R sq.K K'] [IsScalarTower sq.R R' K']
    (specK_compat :
      Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom =
        Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom) :
    Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) rfl ≫
        Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R R'))) rfl =
      Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.K K')))
          specK_compat ≫
        sq.verticalMap := by
  have based_ext {U V : BasedCategory.{u + 1, u + 1} (Over S)} {F G : U ⥤ᵇ V}
      (h : F.toFunctor = G.toFunctor) : F = G := by
    cases F
    cases G
    cases h
    rfl
  have overMap_comp {U V W : Over S} (a : U ⟶ V) (b : V ⟶ W) :
      Classifying.overMap a ≫ Classifying.overMap b =
        Classifying.overMap (a ≫ b) := by
    apply Bicategory.InducedBicategory.Hom.ext
    apply based_ext
    exact (congrArg
      (fun F : Over U ⥤ Over W =>
        (ULiftHom.down : ULiftHom.{u + 1} (Over U) ⥤ Over U) ⋙ F ⋙
          (ULiftHom.up : Over W ⥤ ULiftHom.{u + 1} (Over W)))
      (Over.mapComp_eq a b)).symm
  dsimp only [Classifying.sliceHomMk, verticalMap]
  rw [overMap_comp, overMap_comp]
  apply congrArg Classifying.overMap
  apply Over.OverMorphism.ext
  change
    Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) =
      Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  change CommRingCat.ofHom ((algebraMap R' K').comp (algebraMap sq.R R')) =
    CommRingCat.ofHom ((algebraMap sq.K K').comp (algebraMap sq.R sq.K))
  rw [← IsScalarTower.algebraMap_eq sq.R R' K',
    ← IsScalarTower.algebraMap_eq sq.R sq.K K']

/-- The induced outer 2-cell of an extended valuative rectangle, obtained by
whiskering the original 2-cell along `Spec(K') ⟶ Spec(K)` and reassociating
along the commuting Spec square. -/
def inducedOuterIso (sq : ValuativeCommSq f) (R' : Type u) [CommRing R']
    [IsDomain R'] [ValuationRing R'] (K' : Type u) [Field K'] [Algebra sq.R R']
    [Algebra sq.K K'] [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K']
    (specK_compat :
      Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom =
        Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom) :
    Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) rfl ≫
        (Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R R'))) rfl ≫
          sq.i₂) ≅
      (Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.K K')))
            specK_compat ≫
          sq.i₁) ≫
        f :=
  let j' := Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) rfl
  let toSpecR :=
    Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R R'))) rfl
  let toSpecK :=
    Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.K K')))
      specK_compat
  (α_ j' toSpecR sq.i₂).symm ≪≫
    eqToIso (verticalMap_comp_toSpecR_of sq R' K' specK_compat) ▷ᵢ sq.i₂ ≪≫
    α_ toSpecK sq.verticalMap sq.i₂ ≪≫
    toSpecK ◁ᵢ sq.iso ≪≫
    (α_ toSpecK sq.i₁ f).symm

/-- The solid outer rectangle of an extended valuative square, as a
2-commutative cospan cone whose 2-cell is the induced whiskering of the
original 2-cell. -/
def inducedOuterCone (sq : ValuativeCommSq f) (R' : Type u) [CommRing R']
    [IsDomain R'] [ValuationRing R'] (K' : Type u) [Field K'] [Algebra sq.R R']
    [Algebra sq.K K'] [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K']
    (specK_compat :
      Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom =
        Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom) :
    Bicategory.PseudoPullbackCone
      (Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R R'))) rfl ≫
        sq.i₂)
      f where
  pt :=
    Classifying.slice
      (Over.mk
        (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom))
  fst := Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) rfl
  snd :=
    Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.K K')))
        specK_compat ≫
      sq.i₁
  iso := inducedOuterIso sq R' K' specK_compat

/-- The 2-cell of `inducedOuterCone` is the induced whiskering `inducedOuterIso`. -/
theorem inducedOuterCone_iso (sq : ValuativeCommSq f) (R' : Type u) [CommRing R']
    [IsDomain R'] [ValuationRing R'] (K' : Type u) [Field K'] [Algebra sq.R R']
    [Algebra sq.K K'] [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K']
    (specK_compat :
      Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom =
        Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
          Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom) :
    (inducedOuterCone sq R' K' specK_compat).iso =
      inducedOuterIso sq R' K' specK_compat := rfl

/-- An extension of a valuative commutative square is a field extension `K'/K`,
a valuation ring `R'` of `K'` dominating `R`, and a dotted arrow filling the
induced outer rectangle. -/
structure Extension (sq : ValuativeCommSq f) where
  /-- The dominating valuation ring. -/
  R' : Type u
  [commRing : CommRing R']
  [domain : IsDomain R']
  [valuationRing : ValuationRing R']
  /-- The extended field of fractions. -/
  K' : Type u
  [field : Field K']
  [algebra_R : Algebra sq.R R']
  [algebra_K : Algebra sq.K K']
  [algebra : Algebra R' K']
  [algebra_base : Algebra sq.R K']
  [isFractionRing : IsFractionRing R' K']
  [isExtension : IsExtensionOfValuationRings sq.R R']
  [isScalarTower_K : IsScalarTower sq.R sq.K K']
  [isScalarTower_R' : IsScalarTower sq.R R' K']
  /-- The two structure morphisms of `Spec(K')` over `S` agree. -/
  specK_compat :
    Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom
  /-- A dotted arrow of the induced outer rectangle. -/
  lift : DottedArrow (inducedOuterCone sq R' K' specK_compat)

namespace Extension

/-- The dominating valuation ring as a bundled commutative ring. -/
def ringObj {sq : ValuativeCommSq f} (e : Extension sq) : CommRingCat.{u} :=
  @CommRingCat.of e.R' e.commRing

/-- The extended fraction field as a bundled commutative ring. -/
def fieldObj {sq : ValuativeCommSq f} (e : Extension sq) : CommRingCat.{u} :=
  @CommRingCat.of e.K' e.field.toCommRing

/-- The bundled algebra map from the original valuation ring to the dominating ring. -/
def ringMap {sq : ValuativeCommSq f} (e : Extension sq) :
    CommRingCat.of sq.R ⟶ e.ringObj :=
  CommRingCat.ofHom (R := CommRingCat.of sq.R) (S := e.ringObj)
    (@algebraMap (CommRingCat.of sq.R) e.ringObj _ _ e.algebra_R)

/-- The bundled algebra map from the original fraction field to the extended field. -/
def fieldMap {sq : ValuativeCommSq f} (e : Extension sq) :
    CommRingCat.of sq.K ⟶ e.fieldObj :=
  CommRingCat.ofHom (R := CommRingCat.of sq.K) (S := e.fieldObj)
    (@algebraMap (CommRingCat.of sq.K) e.fieldObj _ _ e.algebra_K)

/-- The bundled algebra map from the dominating valuation ring to its fraction field. -/
def fractionMap {sq : ValuativeCommSq f} (e : Extension sq) :
    e.ringObj ⟶ e.fieldObj :=
  CommRingCat.ofHom (R := e.ringObj) (S := e.fieldObj)
    (@algebraMap e.ringObj e.fieldObj _ _ e.algebra)

/-- `Spec(R')` as a scheme over `S`, via the algebra map `R → R'`. -/
abbrev specR' {sq : ValuativeCommSq f} (e : Extension sq) : Over S :=
  Over.mk (Spec.map e.ringMap ≫ sq.structureHom)

/-- `Spec(K')` as a scheme over `S`, via the algebra map `R' → K'`. -/
abbrev specK' {sq : ValuativeCommSq f} (e : Extension sq) : Over S :=
  Over.mk
    (Spec.map e.fractionMap ≫
      Spec.map e.ringMap ≫ sq.structureHom)

/-- The morphism `Spec(R') ⟶ Spec(R)` of groupoid fibrations over `S`. -/
abbrev toSpecR {sq : ValuativeCommSq f} (e : Extension sq) :
    Classifying.slice e.specR' ⟶ Classifying.slice sq.specR :=
  Classifying.overMap (Over.homMk (U := e.specR') (V := sq.specR) (Spec.map e.ringMap) rfl)

/-- The morphism `Spec(K') ⟶ Spec(K)` of groupoid fibrations over `S`. -/
abbrev toSpecK {sq : ValuativeCommSq f} (e : Extension sq) :
    Classifying.slice e.specK' ⟶ Classifying.slice sq.specK :=
  Classifying.overMap (Over.homMk (U := e.specK') (V := sq.specK) (Spec.map e.fieldMap) e.specK_compat)

/-- The vertical morphism `Spec(K') ⟶ Spec(R')` of groupoid fibrations over `S`. -/
abbrev verticalMap {sq : ValuativeCommSq f} (e : Extension sq) :
    Classifying.slice e.specK' ⟶ Classifying.slice e.specR' :=
  Classifying.overMap (Over.homMk (U := e.specK') (V := e.specR') (Spec.map e.fractionMap) rfl)

/-- The solid outer rectangle of an extended valuative square, as a
2-commutative cospan cone. -/
abbrev outerCone {sq : ValuativeCommSq f} (e : Extension sq) :
    Bicategory.PseudoPullbackCone (e.toSpecR ≫ sq.i₂) f :=
  @inducedOuterCone S X Y f sq e.R' e.commRing
    e.domain e.valuationRing e.K' e.field e.algebra_R e.algebra_K e.algebra
    e.algebra_base e.isFractionRing e.isExtension e.isScalarTower_K
    e.isScalarTower_R' e.specK_compat

/-- Construct an extension of a valuative square from dominating valuation-ring
data and a dotted arrow of the induced outer cone. -/
def of (sq : ValuativeCommSq f) (R' : Type u) [CommRing R'] [IsDomain R']
    [ValuationRing R'] (K' : Type u) [Field K'] [Algebra sq.R R'] [Algebra sq.K K']
    [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K']
    (lift : DottedArrow (inducedOuterCone sq R' K' (specK_compat_of sq R' K'))) :
    Extension sq where
  R' := R'
  K' := K'
  specK_compat := specK_compat_of sq R' K'
  lift := lift

/-- The dotted morphism `Spec(R') ⟶ X` filling the extended valuative diagram. -/
abbrev liftArrow {sq : ValuativeCommSq f} (e : Extension sq) :
    Classifying.slice e.specR' ⟶ X :=
  e.lift.arrow

/-- The upper-left triangle of an extended valuative square. -/
def fac_left {sq : ValuativeCommSq f} (e : Extension sq) :
    e.verticalMap ≫ e.liftArrow ≅ e.toSpecK ≫ sq.i₁ :=
  e.lift.left

/-- The lower-right triangle of an extended valuative square. -/
def fac_right {sq : ValuativeCommSq f} (e : Extension sq) :
    e.toSpecR ≫ sq.i₂ ≅ e.liftArrow ≫ f :=
  e.lift.right

/-- The dominating valuation ring of `Extension.of` is the given ring. -/
theorem of_R' (sq : ValuativeCommSq f) (R' : Type u) [CommRing R'] [IsDomain R']
    [ValuationRing R'] (K' : Type u) [Field K'] [Algebra sq.R R'] [Algebra sq.K K']
    [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K']
    (lift : DottedArrow (inducedOuterCone sq R' K' (specK_compat_of sq R' K'))) :
    (of sq R' K' lift).R' = R' := rfl

/-- The extension constructor preserves the supplied valuation ring, fraction field,
and dotted arrow of the induced outer rectangle. -/
theorem of_spec (sq : ValuativeCommSq f) (R' : Type u) [CommRing R'] [IsDomain R']
    [ValuationRing R'] (K' : Type u) [Field K'] [Algebra sq.R R'] [Algebra sq.K K']
    [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K']
    (lift : DottedArrow (inducedOuterCone sq R' K' (specK_compat_of sq R' K'))) :
    (of sq R' K' lift).R' = R' ∧ (of sq R' K' lift).K' = K' ∧
      HEq (of sq R' K' lift).lift lift := by
  exact ⟨rfl, rfl, HEq.rfl⟩

/-- `specR'` is `Over.mk` of the structure morphism of `Spec(R')`. -/
theorem specR'_eq {sq : ValuativeCommSq f} (e : Extension sq) :
    e.specR' =
      Over.mk (Spec.map (e.ringMap) ≫ sq.structureHom) := rfl

/-- `specK'` is `Over.mk` of the structure morphism of `Spec(K')` via `R'`. -/
theorem specK'_eq {sq : ValuativeCommSq f} (e : Extension sq) :
    e.specK' =
      Over.mk
        (Spec.map (e.fractionMap) ≫
          Spec.map (e.ringMap) ≫ sq.structureHom) := rfl

/-- `liftArrow` is the dotted 1-morphism of the stored dotted arrow. -/
theorem liftArrow_eq {sq : ValuativeCommSq f} (e : Extension sq) :
    e.liftArrow = e.lift.arrow := rfl

/-- The first projection of `fac_left` is the upper-left comparison of the dotted
arrow. -/
theorem fac_left_eq {sq : ValuativeCommSq f} (e : Extension sq) :
    fac_left e = e.lift.left := rfl

/-- The first projection of `fac_right` is the lower-right comparison of the
dotted arrow. -/
theorem fac_right_eq {sq : ValuativeCommSq f} (e : Extension sq) :
    fac_right e = e.lift.right := rfl

end Extension

end ValuativeCommSq

/-- A 1-morphism of groupoid fibrations over `Over S`, in the Hom-universe of
`CohStack.toGroupoids`, satisfies the existence part of the valuative criterion
if every valuative commutative square admits a dominating extension together
with a dotted arrow of the extended rectangle. -/
@[mk_iff]
class ValuativeCriterion.Existence {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) : Prop where
  /-- Every valuative square admits a dominating extension with a dotted arrow. -/
  nonempty_extension : ∀ sq : ValuativeCommSq f, Nonempty sq.Extension

namespace ValuativeCriterion.Existence

/-- The identity 1-morphism of a groupoid fibration satisfies the existence part
of the valuative criterion. -/
instance id {S : Scheme.{u}}
    {X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)} :
    Existence (𝟙 X) := by
  constructor
  intro sq
  refine ⟨ValuativeCommSq.Extension.of sq sq.R sq.K ?_⟩
  let cone := ValuativeCommSq.inducedOuterCone sq sq.R sq.K
    (ValuativeCommSq.specK_compat_of sq sq.R sq.K)
  exact
    { arrow :=
        Classifying.sliceHomMk
          (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.R))) rfl ≫ sq.i₂
      left := cone.iso ≪≫ ρ_ cone.snd
      right := (ρ_ _).symm
      comm := by
        apply Iso.ext
        simp [cone] }

/-- A 1-morphism satisfies existence if and only if every valuative square admits
a dominating extension with a dotted arrow. -/
theorem spec {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (f : X ⟶ Y) :
    Existence f ↔ ∀ sq : ValuativeCommSq f, Nonempty sq.Extension := by
  exact ⟨fun h => h.nonempty_extension, fun h => ⟨h⟩⟩

/- Universe-polymorphic transport uses the supplied quasi-inverses.  Full faithfulness
reflects the two triangular comparisons and their compatibility with the fixed outer cell. -/
namespace BasedTransport
set_option maxRecDepth 128
universe v uA vA uB vB uX vX uY vY uX₀ vX₀ uY₀ vY₀

variable {C : Type u} [Category.{v} C]

private def wl {A : BasedCategory.{vA, uA} C} {B : BasedCategory.{vB, uB} C}
    {X : BasedCategory.{vX, uX} C} (F : A ⥤ᵇ B) {G H : B ⥤ᵇ X}
    (e : G ≅ H) : F ⋙ G ≅ F ⋙ H :=
  BasedNatIso.mkNatIso
    (Functor.isoWhiskerLeft F.toFunctor (BasedNatIso.toNatIso e))
    (BasedCategory.whiskerLeft F e.hom).isHomLift'

private def wr {A : BasedCategory.{vA, uA} C} {B : BasedCategory.{vB, uB} C}
    {X : BasedCategory.{vX, uX} C} {F G : A ⥤ᵇ B} (e : F ≅ G)
    (H : B ⥤ᵇ X) : F ⋙ H ≅ G ⋙ H :=
  BasedNatIso.mkNatIso
    (Functor.isoWhiskerRight (BasedNatIso.toNatIso e) H.toFunctor)
    (BasedCategory.whiskerRight e.hom H).isHomLift'

private theorem wl_app {A : BasedCategory.{vA, uA} C} {B : BasedCategory.{vB, uB} C}
    {X : BasedCategory.{vX, uX} C} (F : A ⥤ᵇ B) {G H : B ⥤ᵇ X}
    (e : G ≅ H) (p : A.obj) :
    (wl F e).hom.toNatTrans.app p = e.hom.toNatTrans.app (F.obj p) := rfl

private theorem wr_app {A : BasedCategory.{vA, uA} C} {B : BasedCategory.{vB, uB} C}
    {X : BasedCategory.{vX, uX} C} {F G : A ⥤ᵇ B} (e : F ≅ G)
    (H : B ⥤ᵇ X) (p : A.obj) :
    (wr e H).hom.toNatTrans.app p = H.map (e.hom.toNatTrans.app p) := rfl

private theorem wl_trans_app {A : BasedCategory.{vA, uA} C}
    {B : BasedCategory.{vB, uB} C} {X : BasedCategory.{vX, uX} C}
    (F : A ⥤ᵇ B) {G H K : B ⥤ᵇ X} (e : G ≅ H) (d : H ≅ K) (p : A.obj) :
    (wl F (e ≪≫ d)).hom.toNatTrans.app p =
      e.hom.toNatTrans.app (F.obj p) ≫ d.hom.toNatTrans.app (F.obj p) := rfl

private def ff {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    (F : X ⥤ᵇ Y) (q : BasedFunctor.QuasiInverse F) : F.toFunctor.FullyFaithful :=
  (CategoryTheory.Equivalence.mk F.toFunctor q.inverse.toFunctor
    (BasedNatIso.toNatIso q.unitIso) (BasedNatIso.toNatIso q.counitIso)).fullyFaithfulFunctor

private def preimage {A : BasedCategory.{vA, uA} C} {X : BasedCategory.{vX, uX} C}
    {Y : BasedCategory.{vY, uY} C} (E : X ⥤ᵇ Y) (hE : E.toFunctor.FullyFaithful)
    {F G : A ⥤ᵇ X} (e : F ⋙ E ≅ G ⋙ E) : F ≅ G :=
  BasedNatIso.ofComponents
    (fun a => hE.preimageIso ((BasedNatIso.toNatIso e).app a))
    (fun {a b} g => hE.map_injective (by
      change E.map (F.map g ≫ hE.preimage (e.hom.toNatTrans.app b)) =
        E.map (hE.preimage (e.hom.toNatTrans.app a) ≫ G.map g)
      rw [E.toFunctor.map_comp, E.toFunctor.map_comp, hE.map_preimage, hE.map_preimage]
      exact e.hom.toNatTrans.naturality g))
    (fun a => by
      change X.p.IsHomLift (𝟙 (A.p.obj a)) (hE.preimage (e.hom.toNatTrans.app a))
      apply (E.isHomLift_iff (𝟙 (A.p.obj a)) _).mp
      rw [hE.map_preimage]
      exact e.hom.isHomLift' a)

private theorem preimage_map {A : BasedCategory.{vA, uA} C} {X : BasedCategory.{vX, uX} C}
    {Y : BasedCategory.{vY, uY} C} (E : X ⥤ᵇ Y) (hE : E.toFunctor.FullyFaithful)
    {F G : A ⥤ᵇ X} (e : F ⋙ E ≅ G ⋙ E) (a : A.obj) :
    E.map ((preimage E hE e).hom.toNatTrans.app a) = e.hom.toNatTrans.app a :=
  hE.map_preimage _

private theorem preimage_exists {A : BasedCategory.{vA, uA} C} {X : BasedCategory.{vX, uX} C}
    {Y : BasedCategory.{vY, uY} C} (E : X ⥤ᵇ Y) (hE : E.toFunctor.FullyFaithful)
    {F G : A ⥤ᵇ X} (e : F ⋙ E ≅ G ⋙ E) :
    ∃ e₀ : F ≅ G, ∀ a : A.obj,
      E.map (e₀.hom.toNatTrans.app a) = e.hom.toNatTrans.app a :=
  ⟨preimage E hE e, preimage_map E hE e⟩

private theorem triangle_eq
    {D₀ : Type uX₀} {E₀ : Type uY₀} {D : Type uX} {E : Type uY}
    [Category.{vX₀} D₀] [Category.{vY₀} E₀] [Category.{vX} D] [Category.{vY} E]
    (f₀ : D₀ ⥤ E₀) (f : D ⥤ E) (eX : D₀ ⥤ D) (eY : E₀ ⥤ E)
    {U V : D₀} {A : D} {B : E₀}
    (α₀ : U ⟶ V) (β₀ : B ⟶ f₀.obj U) (γ : B ⟶ f₀.obj V)
    (s : eX.obj U ⟶ A) (t : A ⟶ eX.obj U)
    (α : A ⟶ eX.obj V) (β : eY.obj B ⟶ f.obj A)
    (cU : f.obj (eX.obj U) ⟶ eY.obj (f₀.obj U))
    (cV : f.obj (eX.obj V) ⟶ eY.obj (f₀.obj V))
    (dV : eY.obj (f₀.obj V) ⟶ f.obj (eX.obj V))
    (hα : eX.map α₀ = s ≫ α)
    (hβ : eY.map β₀ = β ≫ f.map t ≫ cU)
    (hnat : f.map (eX.map α₀) ≫ cV = cU ≫ eY.map (f₀.map α₀))
    (hst : t ≫ s = 𝟙 A) (hcd : dV ≫ cV = 𝟙 _)
    (hcomm : β ≫ f.map α = eY.map γ ≫ dV) :
    eY.map (β₀ ≫ f₀.map α₀) = eY.map γ := by
  rw [eY.map_comp, hβ]
  simp only [Category.assoc]
  rw [← hnat, hα, f.map_comp]
  simp only [Category.assoc]
  rw [← f.map_comp_assoc, hst, f.map_id, Category.id_comp]
  rw [← Category.assoc, hcomm]
  simp only [Category.assoc, hcd, Category.comp_id]

set_option maxHeartbeats 200000 in
private theorem reflect_lift
    {A : BasedCategory.{vA, uA} C} {B : BasedCategory.{vB, uB} C}
    {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
    {X₀ : BasedCategory.{vX₀, uX₀} C} {Y₀ : BasedCategory.{vY₀, uY₀} C}
    (f : X ⥤ᵇ Y) (f₀ : X₀ ⥤ᵇ Y₀)
    (eX : X₀ ⥤ᵇ X) (eY : Y₀ ⥤ᵇ Y)
    (qX : BasedFunctor.QuasiInverse eX) (qY : BasedFunctor.QuasiInverse eY)
    (c : eX ⋙ f ≅ f₀ ⋙ eY)
    (j : A ⥤ᵇ B) (x : A ⥤ᵇ X₀) (y : B ⥤ᵇ Y₀)
    (γ : j ⋙ y ≅ x ⋙ f₀)
    (a : B ⥤ᵇ X) (α : j ⋙ a ≅ x ⋙ eX) (β : y ⋙ eY ≅ a ⋙ f)
    (comm : ∀ p : A.obj,
      β.hom.toNatTrans.app (j.obj p) ≫ f.map (α.hom.toNatTrans.app p) =
        eY.map (γ.hom.toNatTrans.app p) ≫ c.inv.toNatTrans.app (x.obj p)) :
    ∃ (a₀ : B ⥤ᵇ X₀) (α₀ : j ⋙ a₀ ≅ x) (β₀ : y ≅ a₀ ⋙ f₀),
      ∀ p : A.obj,
        β₀.hom.toNatTrans.app (j.obj p) ≫ f₀.map (α₀.hom.toNatTrans.app p) =
          γ.hom.toNatTrans.app p := by
  obtain ⟨a₀, ⟨θ⟩⟩ : ∃ a₀ : B ⥤ᵇ X₀, Nonempty (a₀ ⋙ eX ≅ a) :=
    ⟨a ⋙ qX.inverse, ⟨wl a qX.counitIso⟩⟩
  obtain ⟨α₀, hα₀⟩ := preimage_exists eX (ff eX qX)
    (F := j ⋙ a₀) (G := x) (wl j θ ≪≫ α)
  obtain ⟨β₀, hβ₀⟩ := preimage_exists eY (ff eY qY)
    (F := y) (G := a₀ ⋙ f₀) (β ≪≫ wr θ.symm f ≪≫ wl a₀ c)
  refine ⟨a₀, α₀, β₀, ?_⟩
  intro p
  have hα : eX.map (α₀.hom.toNatTrans.app p) =
      θ.hom.toNatTrans.app (j.obj p) ≫ α.hom.toNatTrans.app p :=
    hα₀ p
  have hβ : eY.map (β₀.hom.toNatTrans.app (j.obj p)) =
      β.hom.toNatTrans.app (j.obj p) ≫
        f.map (θ.inv.toNatTrans.app (j.obj p)) ≫ c.hom.toNatTrans.app (a₀.obj (j.obj p)) :=
    hβ₀ (j.obj p)
  have hc := c.hom.toNatTrans.naturality (α₀.hom.toNatTrans.app p)
  change f.map (eX.map (α₀.hom.toNatTrans.app p)) ≫ c.hom.toNatTrans.app (x.obj p) =
    c.hom.toNatTrans.app (a₀.obj (j.obj p)) ≫
      eY.map (f₀.map (α₀.hom.toNatTrans.app p)) at hc
  have hθ : θ.inv.toNatTrans.app (j.obj p) ≫ θ.hom.toNatTrans.app (j.obj p) = 𝟙 _ :=
    congrArg (fun η : a ⟶ a => η.toNatTrans.app (j.obj p)) θ.inv_hom_id
  have hcinv : c.inv.toNatTrans.app (x.obj p) ≫ c.hom.toNatTrans.app (x.obj p) = 𝟙 _ :=
    congrArg (fun η : f₀ ⋙ eY ⟶ f₀ ⋙ eY => η.toNatTrans.app (x.obj p)) c.inv_hom_id
  apply (ff eY qY).map_injective
  exact triangle_eq f₀.toFunctor f.toFunctor eX.toFunctor eY.toFunctor
    (α₀.hom.toNatTrans.app p) (β₀.hom.toNatTrans.app (j.obj p))
    (γ.hom.toNatTrans.app p)
    (θ.hom.toNatTrans.app (j.obj p)) (θ.inv.toNatTrans.app (j.obj p))
    (α.hom.toNatTrans.app p) (β.hom.toNatTrans.app (j.obj p))
    (c.hom.toNatTrans.app (a₀.obj (j.obj p)))
    (c.hom.toNatTrans.app (x.obj p)) (c.inv.toNatTrans.app (x.obj p))
    hα hβ hc hθ hcinv (comm p)

end BasedTransport

namespace BasedTransport
set_option maxRecDepth 128
universe v vT uT

private def bi {C : Type u} [Category.{v} C]
    {X Y : FiberedCategoryOver.Groupoids.{u, v, vT, uT} C}
    {f g : X ⟶ Y} (e : f ≅ g) : f.hom ≅ g.hom where
  hom := e.hom.hom
  inv := e.inv.hom
  hom_inv_id := congrArg (fun η : f ⟶ f => η.hom) e.hom_inv_id
  inv_hom_id := congrArg (fun η : g ⟶ g => η.hom) e.inv_hom_id

private def down {S : Scheme.{u}} (U : Over S) :
    (Classifying.slice U).toBasedCategory ⥤ᵇ (GroupoidsOver.slice U).toBasedCategory where
  toFunctor := (ULiftHom.down : ULiftHom.{u + 1} (Over U) ⥤ Over U)
  w := rfl

private def up {S : Scheme.{u}} (U : Over S) :
    (GroupoidsOver.slice U).toBasedCategory ⥤ᵇ (Classifying.slice U).toBasedCategory where
  toFunctor := (ULiftHom.up : Over U ⥤ ULiftHom.{u + 1} (Over U))
  w := rfl

private theorem obj_eq {C : Type u} [Category.{v} C]
    {X Y : FiberedCategoryOver.Groupoids.{u, v, vT, uT} C}
    {f g : X ⟶ Y} (h : f = g) (p : X.total) : f.hom.obj p = g.hom.obj p :=
  congrArg (fun F : X ⟶ Y => F.hom.obj p) h

private def objHom {C : Type u} [Category.{v} C]
    {X Y : FiberedCategoryOver.Groupoids.{u, v, vT, uT} C}
    {f g : X ⟶ Y} (h : f = g) (p : X.total) : f.hom.obj p ⟶ g.hom.obj p :=
  (eqToHom h).hom.toNatTrans.app p

private theorem objHom_eq {C : Type u} [Category.{v} C]
    {X Y : FiberedCategoryOver.Groupoids.{u, v, vT, uT} C}
    {f g : X ⟶ Y} (h : f = g) (p : X.total) :
    objHom h p = @eqToHom Y.total Y.toBasedCategory.category.toCategoryStruct _ _ (obj_eq h p) := by
  cases h
  rfl

private theorem eq_down {C : Type u} [Category.{v} C]
    {x y : ULiftHom.{vT} C} (h : x = y) :
    (eqToHom h).down = eqToHom (congrArg ULiftHom.objDown.{u, vT} h) := by
  cases h
  rfl

private theorem comm_app {C : Type u} [Category.{v} C]
    {T X Y : FiberedCategoryOver.Groupoids.{u, v, vT, uT} C}
    {y : T ⟶ Y} {f : X ⟶ Y} {sq : Bicategory.PseudoPullbackCone y f}
    (d : DottedArrow sq) (p : sq.pt.total) :
    d.right.hom.hom.toNatTrans.app (sq.fst.hom.obj p) ≫
        f.hom.map (d.left.hom.hom.toNatTrans.app p) = sq.iso.hom.hom.toNatTrans.app p := by
  have h := congrArg (fun e : sq.fst ≫ y ≅ sq.snd ≫ f => e.hom.hom.toNatTrans.app p) d.comm
  change d.right.hom.hom.toNatTrans.app (sq.fst.hom.obj p) ≫
    (𝟙 _ ≫ f.hom.map (d.left.hom.hom.toNatTrans.app p)) = _ at h
  simpa only [Category.id_comp, Category.comp_id] using h

private def dottedOfComponents {C : Type u} [Category.{v} C]
    {T X Y : FiberedCategoryOver.Groupoids.{u, v, vT, uT} C}
    {y : T ⟶ Y} {f : X ⟶ Y} (cone : Bicategory.PseudoPullbackCone y f)
    (a : T.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (α : cone.fst.hom ⋙ a ≅ cone.snd.hom) (β : y.hom ≅ a ⋙ f.hom)
    (comm : ∀ p : cone.pt.total,
      β.hom.toNatTrans.app (cone.fst.hom.obj p) ≫ f.hom.map (α.hom.toNatTrans.app p) =
        (bi cone.iso).hom.toNatTrans.app p) : DottedArrow cone where
  arrow := ofBasedFunctor a
  left := Bicategory.InducedBicategory.isoMk α
  right := Bicategory.InducedBicategory.isoMk β
  comm := by
    apply Iso.ext
    apply Bicategory.InducedBicategory.hom₂_ext
    apply BasedNatTrans.ext
    apply NatTrans.ext
    funext p
    change β.hom.toNatTrans.app (cone.fst.hom.obj p) ≫
      (𝟙 _ ≫ f.hom.map (α.hom.toNatTrans.app p)) = _
    simpa only [Category.comp_id, Category.id_comp, bi] using comm p

private theorem pasted_app {C : Type u} [Category.{v} C]
    {A B P T X Y : FiberedCategoryOver.Groupoids.{u, v, vT, uT} C}
    (j' : A ⟶ B) (r : B ⟶ T) (t : A ⟶ P) (j : P ⟶ T)
    (h : j' ≫ r = t ≫ j) (x : P ⟶ X) (y : T ⟶ Y) (f : X ⟶ Y)
    (γ : j ≫ y ≅ x ≫ f) (p : A.total) :
    ((α_ j' r y).symm ≪≫ eqToIso h ▷ᵢ y ≪≫ α_ t j y ≪≫
      t ◁ᵢ γ ≪≫ (α_ t x f).symm).hom.hom.toNatTrans.app p =
    y.hom.map (objHom h p) ≫
      γ.hom.hom.toNatTrans.app (t.hom.obj p) := by
  change (𝟙 _ ≫ (y.hom.map ((eqToHom h).hom.toNatTrans.app p) ≫
    (𝟙 _ ≫ (γ.hom.hom.toNatTrans.app (t.hom.obj p) ≫ 𝟙 _)))) = _
  simp only [objHom, Category.id_comp, Category.comp_id]

private theorem large_pasted {S : Scheme.{u}} {U V P T : Over S}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    (j' : Classifying.slice U ⟶ Classifying.slice V) (r : Classifying.slice V ⟶ Classifying.slice T)
    (t : Classifying.slice U ⟶ Classifying.slice P) (j : Classifying.slice P ⟶ Classifying.slice T)
    (h : j' ≫ r = t ≫ j) (x : Classifying.slice P ⟶ X) (y : Classifying.slice T ⟶ Y)
    (f : X ⟶ Y) (γ : j ≫ y ≅ x ≫ f) (p : ULiftHom.{u + 1} (Over U)) :
    ((α_ j' r y).symm ≪≫ eqToIso h ▷ᵢ y ≪≫ α_ t j y ≪≫
      t ◁ᵢ γ ≪≫ (α_ t x f).symm).hom.hom.toNatTrans.app p =
      y.hom.map (objHom h p) ≫ γ.hom.hom.toNatTrans.app (t.hom.obj p) :=
  pasted_app j' r t j h x y f γ p

private theorem small_pasted {S : Scheme.{u}} {U V P T : Over S}
    {X Y : GroupoidsOver S}
    (j' : GroupoidsOver.slice U ⟶ GroupoidsOver.slice V) (r : GroupoidsOver.slice V ⟶ GroupoidsOver.slice T)
    (t : GroupoidsOver.slice U ⟶ GroupoidsOver.slice P) (j : GroupoidsOver.slice P ⟶ GroupoidsOver.slice T)
    (h : j' ≫ r = t ≫ j) (x : GroupoidsOver.slice P ⟶ X) (y : GroupoidsOver.slice T ⟶ Y)
    (f : X ⟶ Y) (γ : j ≫ y ≅ x ≫ f) (p : Over U) :
    ((α_ j' r y).symm ≪≫ eqToIso h ▷ᵢ y ≪≫ α_ t j y ≪≫
      t ◁ᵢ γ ≪≫ (α_ t x f).symm).hom.hom.toNatTrans.app p =
      y.hom.map (objHom h p) ≫ γ.hom.hom.toNatTrans.app (t.hom.obj p) :=
  pasted_app j' r t j h x y f γ p

set_option maxHeartbeats 100000 in
set_option maxRecDepth 256 in
private theorem native_forward_rhs {S : Scheme.{u}} {U V P T : Over S}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {X₀ Y₀ : GroupoidsOver S}
    (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀)
    (eX : X₀.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (eY : Y₀.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (c : eX ⋙ f.hom ≅ f₀.hom ⋙ eY)
    (j' : U ⟶ V) (r : V ⟶ T) (t : U ⟶ P) (j : P ⟶ T)
    (hB : Classifying.overMap j' ≫ Classifying.overMap r =
      Classifying.overMap t ≫ Classifying.overMap j)
    (hS : FiberedCategoryOver.Groupoids.overMap j' ≫ FiberedCategoryOver.Groupoids.overMap r =
      FiberedCategoryOver.Groupoids.overMap t ≫ FiberedCategoryOver.Groupoids.overMap j)
    (x : GroupoidsOver.slice P ⟶ X₀) (y : GroupoidsOver.slice T ⟶ Y₀)
    (γ : FiberedCategoryOver.Groupoids.overMap j ≫ y ≅ x ≫ f₀) (p : Over U) :
    (down T ⋙ y.hom ⋙ eY).map (objHom hB (ULiftHom.objUp.{u + 1, u + 1} p)) ≫
      (wl (down P) (wr (bi γ) eY ≪≫ wl x.hom c.symm)).hom.toNatTrans.app
        ((Classifying.overMap t).hom.obj (ULiftHom.objUp.{u + 1, u + 1} p)) =
    eY.map (y.hom.map (objHom hS p) ≫
      γ.hom.hom.toNatTrans.app ((FiberedCategoryOver.Groupoids.overMap t).hom.obj p)) ≫
        c.inv.toNatTrans.app (x.hom.obj ((FiberedCategoryOver.Groupoids.overMap t).hom.obj p)) := by
  have heq : (objHom hB (ULiftHom.objUp.{u + 1, u + 1} p)).down = objHom hS p := by
    rw [objHom_eq, objHom_eq]
    exact eq_down (C := Over T) _
  rw [wl_trans_app, wr_app, wl_app]
  change
    eY.map (y.hom.map ((objHom hB (ULiftHom.objUp.{u + 1, u + 1} p)).down)) ≫
      (eY.map (γ.hom.hom.toNatTrans.app ((FiberedCategoryOver.Groupoids.overMap t).hom.obj p)) ≫
        c.inv.toNatTrans.app (x.hom.obj ((FiberedCategoryOver.Groupoids.overMap t).hom.obj p))) = _
  erw [heq, eY.toFunctor.map_comp, Category.assoc] <;> rfl

private def pastedCone {C : Type u} [Category.{v} C]
    {A B P T X Y : FiberedCategoryOver.Groupoids.{u, v, vT, uT} C}
    (j' : A ⟶ B) (r : B ⟶ T) (t : A ⟶ P) (j : P ⟶ T)
    (h : j' ≫ r = t ≫ j) (x : P ⟶ X) (y : T ⟶ Y) (f : X ⟶ Y)
    (γ : j ≫ y ≅ x ≫ f) : Bicategory.PseudoPullbackCone (r ≫ y) f where
  pt := A
  fst := j'
  snd := t ≫ x
  iso := (α_ j' r y).symm ≪≫ eqToIso h ▷ᵢ y ≪≫ α_ t j y ≪≫
    t ◁ᵢ γ ≪≫ (α_ t x f).symm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 256 in
private theorem native_forward_lift {S : Scheme.{u}} {U V P T : Over S}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {X₀ Y₀ : GroupoidsOver S}
    (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀)
    (eX : X₀.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (eY : Y₀.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (qX : BasedFunctor.QuasiInverse eX) (qY : BasedFunctor.QuasiInverse eY)
    (c : eX ⋙ f.hom ≅ f₀.hom ⋙ eY)
    (j' : U ⟶ V) (r : V ⟶ T) (t : U ⟶ P) (j : P ⟶ T)
    (hB : Classifying.overMap j' ≫ Classifying.overMap r =
      Classifying.overMap t ≫ Classifying.overMap j)
    (hS : FiberedCategoryOver.Groupoids.overMap j' ≫ FiberedCategoryOver.Groupoids.overMap r =
      FiberedCategoryOver.Groupoids.overMap t ≫ FiberedCategoryOver.Groupoids.overMap j)
    (x : GroupoidsOver.slice P ⟶ X₀) (y : GroupoidsOver.slice T ⟶ Y₀)
    (γ : FiberedCategoryOver.Groupoids.overMap j ≫ y ≅ x ≫ f₀)
    (d : DottedArrow (pastedCone
      (Classifying.overMap j') (Classifying.overMap r)
      (Classifying.overMap t) (Classifying.overMap j) hB
      (ofBasedFunctor (down P ⋙ x.hom ⋙ eX))
      (ofBasedFunctor (down T ⋙ y.hom ⋙ eY)) f
      (Bicategory.InducedBicategory.isoMk
        (wl (down P) (wr (bi γ) eY ≪≫ wl x.hom c.symm))))) :
    Nonempty (DottedArrow (pastedCone
      (FiberedCategoryOver.Groupoids.overMap j') (FiberedCategoryOver.Groupoids.overMap r)
      (FiberedCategoryOver.Groupoids.overMap t) (FiberedCategoryOver.Groupoids.overMap j) hS x y f₀ γ)) := by
  let xb : Classifying.slice P ⟶ X := ofBasedFunctor (down P ⋙ x.hom ⋙ eX)
  let yb : Classifying.slice T ⟶ Y := ofBasedFunctor (down T ⋙ y.hom ⋙ eY)
  let γb : Classifying.overMap j ≫ yb ≅ xb ≫ f :=
    Bicategory.InducedBicategory.isoMk (wl (down P) (wr (bi γ) eY ≪≫ wl x.hom c.symm))
  let cone := pastedCone
    (FiberedCategoryOver.Groupoids.overMap j') (FiberedCategoryOver.Groupoids.overMap r)
    (FiberedCategoryOver.Groupoids.overMap t) (FiberedCategoryOver.Groupoids.overMap j) hS x y f₀ γ
  let a := up V ⋙ d.arrow.hom
  let α : cone.fst.hom ⋙ a ≅ cone.snd.hom ⋙ eX := wl (up U) (bi d.left)
  let ye := (FiberedCategoryOver.Groupoids.overMap r ≫ y).hom
  let β : ye ⋙ eY ≅ a ⋙ f.hom := wl (up V) (bi d.right)
  have comm : ∀ p : cone.pt.total,
      β.hom.toNatTrans.app (cone.fst.hom.obj p) ≫ f.hom.map (α.hom.toNatTrans.app p) =
        eY.map ((bi cone.iso).hom.toNatTrans.app p) ≫ c.inv.toNatTrans.app (cone.snd.hom.obj p) := by
    intro p
    have hd := comm_app d (ULiftHom.objUp.{u + 1, u + 1} p)
    change β.hom.toNatTrans.app (cone.fst.hom.obj p) ≫ f.hom.map (α.hom.toNatTrans.app p) = _ at hd
    rw [hd]
    have hb := large_pasted (Classifying.overMap j') (Classifying.overMap r)
      (Classifying.overMap t) (Classifying.overMap j) hB xb yb f γb (ULiftHom.objUp.{u + 1, u + 1} p)
    have hs := small_pasted (FiberedCategoryOver.Groupoids.overMap j')
      (FiberedCategoryOver.Groupoids.overMap r) (FiberedCategoryOver.Groupoids.overMap t)
      (FiberedCategoryOver.Groupoids.overMap j) hS x y f₀ γ p
    dsimp only [bi]
    refine hb.trans (Eq.trans ?_ (congrArg
      (fun m => eY.map m ≫ c.inv.toNatTrans.app (cone.snd.hom.obj p)) hs).symm)
    exact native_forward_rhs f f₀ eX eY c j' r t j hB hS x y γ p
  obtain ⟨a₀, α₀, β₀, hcomm⟩ :=
    reflect_lift f.hom f₀.hom eX eY qX qY c cone.fst.hom cone.snd.hom ye
      (bi cone.iso) a α β comm
  exact ⟨dottedOfComponents cone a₀ α₀ β₀ hcomm⟩

set_option maxRecDepth 256 in
set_option maxHeartbeats 400000 in
private theorem large_outer_app {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {f : X ⟶ Y} (sq : AlgebraicSpace.CohStack.Hom.ValuativeCommSq f)
    (R' : Type u) [CommRing R'] [IsDomain R'] [ValuationRing R']
    (K' : Type u) [Field K'] [Algebra sq.R R'] [Algebra sq.K K']
    [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K']
    (h : Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom)
    (p : ULiftHom.{u + 1} (Over (Over.mk
      (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom)))) :
    (sq.inducedOuterCone R' K' h).iso.hom.hom.toNatTrans.app p =
      sq.i₂.hom.map (objHom
        (AlgebraicSpace.CohStack.Hom.ValuativeCommSq.verticalMap_comp_toSpecR_of sq R' K' h) p) ≫
        sq.iso.hom.hom.toNatTrans.app
          ((Classifying.sliceHomMk
            (σL := Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom)
            (Spec.map (CommRingCat.ofHom (algebraMap sq.K K'))) h).hom.obj p) := by
  let j' := Classifying.sliceHomMk
    (σL := Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom)
    (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) rfl
  let r := Classifying.sliceHomMk (σL := sq.structureHom)
    (Spec.map (CommRingCat.ofHom (algebraMap sq.R R'))) rfl
  let t := Classifying.sliceHomMk
    (σL := Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom)
    (Spec.map (CommRingCat.ofHom (algebraMap sq.K K'))) h
  let heq := AlgebraicSpace.CohStack.Hom.ValuativeCommSq.verticalMap_comp_toSpecR_of sq R' K' h
  have he : (sq.inducedOuterCone R' K' h).iso =
      (α_ j' r sq.i₂).symm ≪≫ eqToIso heq ▷ᵢ sq.i₂ ≪≫
        α_ t sq.verticalMap sq.i₂ ≪≫ t ◁ᵢ sq.iso ≪≫ (α_ t sq.i₁ f).symm := rfl
  exact (congrArg (fun η : j' ≫ (r ≫ sq.i₂) ≅ (t ≫ sq.i₁) ≫ f =>
    η.hom.hom.toNatTrans.app p) he).trans
      (large_pasted j' r t sq.verticalMap heq sq.i₁ sq.i₂ f sq.iso p)

set_option maxRecDepth 256 in
set_option maxHeartbeats 400000 in
private theorem small_outer_app {S : Scheme.{u}} {X Y : GroupoidsOver S}
    [AlgebraicStack X] [AlgebraicStack Y] {f : X ⟶ Y}
    (sq : AlgebraicStack.ValuativeCommSq f)
    (R' : Type u) [CommRing R'] [IsDomain R'] [ValuationRing R']
    (K' : Type u) [Field K'] [Algebra sq.R R'] [Algebra sq.K K']
    [Algebra R' K'] [Algebra sq.R K'] [IsFractionRing R' K']
    [IsExtensionOfValuationRings sq.R R'] [IsScalarTower sq.R sq.K K']
    [IsScalarTower sq.R R' K']
    (h : Spec.map (CommRingCat.ofHom (algebraMap sq.K K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom)
    (p : Over (Over.mk
      (Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap sq.R R')) ≫ sq.structureHom))) :
    (sq.inducedOuterCone R' K' h).iso.hom.hom.toNatTrans.app p =
      sq.i₂.hom.map (objHom
        (AlgebraicStack.ValuativeCommSq.verticalMap_comp_toSpecR_of sq R' K' h) p) ≫
        sq.iso.hom.hom.toNatTrans.app
          ((AlgebraicStack.ValuativeCommSq.ExtensionBase.toSpecK sq R' K' h).hom.obj p) := by
  let j' := AlgebraicStack.ValuativeCommSq.ExtensionBase.verticalMap sq R' K'
  let r := AlgebraicStack.ValuativeCommSq.ExtensionBase.toSpecR sq R'
  let t := AlgebraicStack.ValuativeCommSq.ExtensionBase.toSpecK sq R' K' h
  let heq := AlgebraicStack.ValuativeCommSq.verticalMap_comp_toSpecR_of sq R' K' h
  have he : (sq.inducedOuterCone R' K' h).iso =
      (α_ j' r sq.i₂).symm ≪≫ eqToIso heq ▷ᵢ sq.i₂ ≪≫
        α_ t sq.verticalMap sq.i₂ ≪≫ t ◁ᵢ sq.iso ≪≫ (α_ t sq.i₁ f).symm := rfl
  exact (congrArg (fun η : j' ≫ (r ≫ sq.i₂) ≅ (t ≫ sq.i₁) ≫ f =>
    η.hom.hom.toNatTrans.app p) he).trans
      (small_pasted j' r t sq.verticalMap heq sq.i₁ sq.i₂ f sq.iso p)


private abbrev forwardSquare {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {X₀ Y₀ : GroupoidsOver S} [AlgebraicStack X₀] [AlgebraicStack Y₀]
    (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀)
    (eX : X₀.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (eY : Y₀.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (comparison : eX ⋙ f.hom ≅ f₀.hom ⋙ eY)
    (sq₀ : AlgebraicStack.ValuativeCommSq f₀) :
    AlgebraicSpace.CohStack.Hom.ValuativeCommSq f :=
    { baseSquare := sq₀.baseSquare
      i₁ := ofBasedFunctor (down sq₀.specK ⋙ sq₀.i₁.hom ⋙ eX)
      i₂ := ofBasedFunctor (down sq₀.specR ⋙ sq₀.i₂.hom ⋙ eY)
      iso := Bicategory.InducedBicategory.isoMk
        (wl (down sq₀.specK) (wr (bi sq₀.iso) eY ≪≫ wl sq₀.i₁.hom comparison.symm)) }

set_option maxHeartbeats 200000 in
set_option maxRecDepth 256 in
private theorem forwardExtension {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {X₀ Y₀ : GroupoidsOver S} [AlgebraicStack X₀] [AlgebraicStack Y₀]
    (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀)
    (eX : X₀.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (eY : Y₀.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (qX : BasedFunctor.QuasiInverse eX) (qY : BasedFunctor.QuasiInverse eY)
    (comparison : eX ⋙ f.hom ≅ f₀.hom ⋙ eY)
    (sq₀ : AlgebraicStack.ValuativeCommSq f₀)
    (e : AlgebraicSpace.CohStack.Hom.ValuativeCommSq.Extension
      (forwardSquare f f₀ eX eY comparison sq₀)) :
    Nonempty (AlgebraicStack.ValuativeCommSq.Extension sq₀) := by
  let sq := forwardSquare f f₀ eX eY comparison sq₀
  letI : CommRing e.R' := e.commRing
  letI : IsDomain e.R' := e.domain
  letI : ValuationRing e.R' := e.valuationRing
  letI : Field e.K' := e.field
  letI : Algebra sq₀.R e.R' := e.algebra_R
  letI : Algebra sq₀.K e.K' := e.algebra_K
  letI : Algebra e.R' e.K' := e.algebra
  letI : Algebra sq₀.R e.K' := e.algebra_base
  letI : IsFractionRing e.R' e.K' := e.isFractionRing
  letI : IsExtensionOfValuationRings sq₀.R e.R' := e.isExtension
  letI : IsScalarTower sq₀.R sq₀.K e.K' := e.isScalarTower_K
  letI : IsScalarTower sq₀.R e.R' e.K' := e.isScalarTower_R'
  let j' : AlgebraicStack.ValuativeCommSq.ExtensionBase.specK sq₀ e.R' e.K' ⟶
      AlgebraicStack.ValuativeCommSq.ExtensionBase.specR sq₀ e.R' :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap e.R' e.K'))) rfl
  let r : AlgebraicStack.ValuativeCommSq.ExtensionBase.specR sq₀ e.R' ⟶ sq₀.specR :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap sq₀.R e.R'))) rfl
  let t : AlgebraicStack.ValuativeCommSq.ExtensionBase.specK sq₀ e.R' e.K' ⟶ sq₀.specK :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap sq₀.K e.K'))) e.specK_compat
  let j : sq₀.specK ⟶ sq₀.specR :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap sq₀.R sq₀.K))) rfl
  have hbig := AlgebraicSpace.CohStack.Hom.ValuativeCommSq.verticalMap_comp_toSpecR_of
    sq e.R' e.K' e.specK_compat
  have hsmall := AlgebraicStack.ValuativeCommSq.verticalMap_comp_toSpecR_of
    sq₀ e.R' e.K' e.specK_compat
  let cb := pastedCone (Classifying.overMap j') (Classifying.overMap r)
    (Classifying.overMap t) (Classifying.overMap j) hbig
    (ofBasedFunctor (down sq₀.specK ⋙ sq₀.i₁.hom ⋙ eX))
    (ofBasedFunctor (down sq₀.specR ⋙ sq₀.i₂.hom ⋙ eY)) f
    (Bicategory.InducedBicategory.isoMk
      (wl (down sq₀.specK) (wr (bi sq₀.iso) eY ≪≫ wl sq₀.i₁.hom comparison.symm)))
  let cs := pastedCone (FiberedCategoryOver.Groupoids.overMap j')
    (FiberedCategoryOver.Groupoids.overMap r) (FiberedCategoryOver.Groupoids.overMap t)
    (FiberedCategoryOver.Groupoids.overMap j) hsmall sq₀.i₁ sq₀.i₂ f₀ sq₀.iso
  have hb : cb = sq.inducedOuterCone e.R' e.K' e.specK_compat := rfl
  have hs : cs = sq₀.inducedOuterCone e.R' e.K' e.specK_compat := rfl
  have hn := native_forward_lift f f₀ eX eY qX qY comparison j' r t j hbig hsmall
    sq₀.i₁ sq₀.i₂ sq₀.iso (show DottedArrow cb from hb.symm ▸ e.lift)
  obtain ⟨d₀⟩ : Nonempty (DottedArrow (sq₀.inducedOuterCone e.R' e.K' e.specK_compat)) := hs ▸ hn
  exact ⟨{
    R' := e.R'
    commRing := e.commRing
    domain := e.domain
    valuationRing := e.valuationRing
    K' := e.K'
    field := e.field
    algebra_R := e.algebra_R
    algebra_K := e.algebra_K
    algebra := e.algebra
    algebra_base := e.algebra_base
    isFractionRing := e.isFractionRing
    isExtension := e.isExtension
    isScalarTower_K := e.isScalarTower_K
    isScalarTower_R' := e.isScalarTower_R'
    specK_compat := e.specK_compat
    lift := d₀ }⟩

set_option maxRecDepth 256 in
private theorem forward {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {X₀ Y₀ : GroupoidsOver S} [AlgebraicStack X₀] [AlgebraicStack Y₀]
    (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀)
    (eX : X₀.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (eY : Y₀.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (qX : BasedFunctor.QuasiInverse eX) (qY : BasedFunctor.QuasiInverse eY)
    (comparison : eX ⋙ f.hom ≅ f₀.hom ⋙ eY)
    (h : AlgebraicSpace.CohStack.Hom.ValuativeCriterion.Existence f) :
    AlgebraicStack.ValuativeCriterion.Existence f₀ := by
  constructor
  intro sq₀
  obtain ⟨e⟩ := h.nonempty_extension (forwardSquare f f₀ eX eY comparison sq₀)
  exact forwardExtension f f₀ eX eY qX qY comparison sq₀ e

set_option maxHeartbeats 200000 in
set_option maxRecDepth 256 in
private theorem backward {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {X₀ Y₀ : GroupoidsOver S} [AlgebraicStack X₀] [AlgebraicStack Y₀]
    (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀)
    (eX : X₀.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (eY : Y₀.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (qX : BasedFunctor.QuasiInverse eX) (qY : BasedFunctor.QuasiInverse eY)
    (comparison : eX ⋙ f.hom ≅ f₀.hom ⋙ eY)
    (h : AlgebraicStack.ValuativeCriterion.Existence f₀) :
    AlgebraicSpace.CohStack.Hom.ValuativeCriterion.Existence f := by
  let c : qX.inverse ⋙ f₀.hom ≅ f.hom ⋙ qY.inverse :=
    wl (qX.inverse ⋙ f₀.hom) qY.unitIso ≪≫
      wr (wl qX.inverse comparison.symm) qY.inverse ≪≫
        wr qX.counitIso (f.hom ⋙ qY.inverse)
  constructor
  intro sq
  let sq₀ : AlgebraicStack.ValuativeCommSq f₀ :=
    ⟨sq.baseSquare,
      ofBasedFunctor (up sq.specK ⋙ sq.i₁.hom ⋙ qX.inverse),
      ofBasedFunctor (up sq.specR ⋙ sq.i₂.hom ⋙ qY.inverse),
      Bicategory.InducedBicategory.isoMk
        (wl (up sq.specK) (wr (bi sq.iso) qY.inverse ≪≫ wl sq.i₁.hom c.symm))⟩
  obtain ⟨e⟩ := h.nonempty_extension sq₀
  letI : CommRing e.R' := e.commRing
  letI : IsDomain e.R' := e.domain
  letI : ValuationRing e.R' := e.valuationRing
  letI : Field e.K' := e.field
  letI : Algebra sq.R e.R' := e.algebra_R
  letI : Algebra sq.K e.K' := e.algebra_K
  letI : Algebra e.R' e.K' := e.algebra
  letI : Algebra sq.R e.K' := e.algebra_base
  letI : IsFractionRing e.R' e.K' := e.isFractionRing
  letI : IsExtensionOfValuationRings sq.R e.R' := e.isExtension
  letI : IsScalarTower sq.R sq.K e.K' := e.isScalarTower_K
  letI : IsScalarTower sq.R e.R' e.K' := e.isScalarTower_R'
  let cone := AlgebraicSpace.CohStack.Hom.ValuativeCommSq.inducedOuterCone sq e.R' e.K' e.specK_compat
  let a := down e.specR' ⋙ e.lift.arrow.hom
  let α : cone.fst.hom ⋙ a ≅ cone.snd.hom ⋙ qX.inverse :=
    wl (down e.specK') (bi e.lift.left)
  let y :=
    (Classifying.sliceHomMk (Spec.map (CommRingCat.ofHom (algebraMap sq.R e.R'))) rfl ≫ sq.i₂).hom
  let β : y ⋙ qY.inverse ≅ a ⋙ f₀.hom := wl (down e.specR') (bi e.lift.right)
  have comm : ∀ p : cone.pt.total,
      β.hom.toNatTrans.app (cone.fst.hom.obj p) ≫ f₀.hom.map (α.hom.toNatTrans.app p) =
        qY.inverse.map ((bi cone.iso).hom.toNatTrans.app p) ≫
          c.inv.toNatTrans.app (cone.snd.hom.obj p) := by
    intro p
    have hd := comm_app e.lift (ULiftHom.objDown.{u + 1, u + 1} p)
    change β.hom.toNatTrans.app (cone.fst.hom.obj p) ≫
      f₀.hom.map (α.hom.toNatTrans.app p) = _ at hd
    rw [hd]
    let r := Classifying.sliceHomMk (σL := sq.structureHom)
      (Spec.map (CommRingCat.ofHom (algebraMap sq.R e.R'))) rfl
    let t := Classifying.sliceHomMk
      (σL := Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom)
      (Spec.map (CommRingCat.ofHom (algebraMap sq.K e.K'))) e.specK_compat
    have hbig := AlgebraicSpace.CohStack.Hom.ValuativeCommSq.verticalMap_comp_toSpecR_of
      sq e.R' e.K' e.specK_compat
    have hsmall := AlgebraicStack.ValuativeCommSq.verticalMap_comp_toSpecR_of
      sq₀ e.R' e.K' e.specK_compat
    have hb := large_outer_app sq e.R' e.K' e.specK_compat p
    have hs := small_outer_app sq₀ e.R' e.K' e.specK_compat (ULiftHom.objDown.{u + 1, u + 1} p)
    dsimp only [bi]
    refine hs.trans (Eq.trans ?_ (congrArg
      (fun m => qY.inverse.map m ≫ c.inv.toNatTrans.app (cone.snd.hom.obj p)) hb).symm)
    have heq :
        ULift.up.{u + 1} (objHom hsmall (ULiftHom.objDown.{u + 1, u + 1} p)) =
          objHom hbig p := by
      apply ULift.ext
      rw [objHom_eq, objHom_eq]
      exact (eq_down (C := Over sq.specR) _).symm
    change
      qY.inverse.map (sq.i₂.hom.map
        (ULift.up.{u + 1} (objHom hsmall (ULiftHom.objDown.{u + 1, u + 1} p)))) ≫
          (qY.inverse.map (sq.iso.hom.hom.toNatTrans.app (t.hom.obj p)) ≫
            c.inv.toNatTrans.app (sq.i₁.hom.obj (t.hom.obj p))) =
      qY.inverse.map (sq.i₂.hom.map (objHom hbig p) ≫
        sq.iso.hom.hom.toNatTrans.app (t.hom.obj p)) ≫
          c.inv.toNatTrans.app (sq.i₁.hom.obj (t.hom.obj p))
    erw [heq, qY.inverse.toFunctor.map_comp, Category.assoc] <;> rfl
  obtain ⟨a₀, α₀, β₀, hcomm⟩ :=
    reflect_lift f₀.hom f.hom qX.inverse qY.inverse qX.symm qY.symm c
      cone.fst.hom cone.snd.hom y (bi cone.iso) a α β comm
  refine ⟨AlgebraicSpace.CohStack.Hom.ValuativeCommSq.Extension.of sq e.R' e.K' ?_⟩
  change DottedArrow cone
  refine { arrow := ofBasedFunctor a₀
           left := Bicategory.InducedBicategory.isoMk α₀
           right := Bicategory.InducedBicategory.isoMk β₀
           comm := ?_ }
  apply Iso.ext
  apply Bicategory.InducedBicategory.hom₂_ext
  apply BasedNatTrans.ext
  apply NatTrans.ext
  funext p
  change β₀.hom.toNatTrans.app (cone.fst.hom.obj p) ≫
    (𝟙 _ ≫ f.hom.map (α₀.hom.toNatTrans.app p)) = _
  simpa only [Category.comp_id, Category.id_comp, bi] using hcomm p

end BasedTransport

/-- Comparison with the shared algebraic-stack valuative criterion under
equivalence over the base. The explicit quasi-inverses allow the total-category
Hom universes to differ; an ordinary bicategorical equivalence would force them
to agree. The based isomorphism identifies the two morphisms, including their
2-cell data, rather than only their maps on isomorphism classes.

This applies in particular to a small algebraic-stack model of a CohStack-size
groupoid fibration. Both criteria quantify over all valuative squares and the
induced outer 2-cells, with the same dominating valuation-ring extensions.
No small model or inverse functor is selected by this theorem. -/
theorem iff_algebraicStack_of_basedEquivalence {S : Scheme.{u}}
    {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u + 1} (Over S)}
    {X₀ Y₀ : GroupoidsOver S} [AlgebraicStack X₀] [AlgebraicStack Y₀]
    (f : X ⟶ Y) (f₀ : X₀ ⟶ Y₀)
    (eX : X₀.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (eY : Y₀.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    (qX : BasedFunctor.QuasiInverse eX) (qY : BasedFunctor.QuasiInverse eY)
    (comparison :
      eX ⋙ FiberedCategoryOver.Groupoids.toBasedFunctor f ≅
        FiberedCategoryOver.Groupoids.toBasedFunctor f₀ ⋙ eY) :
    Existence f ↔ AlgebraicStack.ValuativeCriterion.Existence f₀ := by
  exact ⟨BasedTransport.forward f f₀ eX eY qX qY comparison,
    BasedTransport.backward f f₀ eX eY qX qY comparison⟩

end ValuativeCriterion.Existence

end AlgebraicGeometry.AlgebraicSpace.CohStack.Hom
