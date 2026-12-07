module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.PlusModel
public import ReasLib.CategoryTheory.Adjunction.BaseChange.HorizontalComposition
public import ReasLib.CategoryTheory.Adjunction.BaseChange.VerticalComposition

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open Scheme.Compactification
open Compactification.Of
open Scheme.DerivedQCoh

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme.Compactification.Of

/-- The ambient scheme of a fixed-interior compactification. -/
abbrev ambient {S : Scheme.{u}} {X : Over S} (P : Of S X) : Scheme.{u} :=
  P.obj.right.left

/-- The proper ambient morphism of a fixed-interior compactification. -/
abbrev ambientMorphism {S : Scheme.{u}} {X : Over S} (P : Of S X) : ambient P ⟶ S :=
  P.obj.right.hom

/-- The interior map of the compactification obtained by composing two compatible
compactifications is a morphism over the final base. -/
theorem compInterior_fac
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    ι P_bar ≫ (P_bar.obj.right.hom ≫ P_g.obj.right.hom) = (f ≫ g).hom.left := sorry

/-- The interior morphism over `Z` used to compose two compatible compactifications. -/
noncomputable def compInterior
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    Over.mk (f ≫ g).hom.left ⟶
      Over.mk (P_bar.obj.right.hom ≫ P_g.obj.right.hom) :=
  Over.homMk (ι P_bar) (compInterior_fac f g P_g P_bar)

/-- The underlying scheme map of `compInterior` is the chosen interior immersion. -/
theorem compInterior_left
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    (compInterior f g P_g P_bar).left = ι P_bar := sorry

/-- The composite compactification's interior map is an open immersion. -/
instance instCompInteriorIsOpenImmersion
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    IsOpenImmersion (compInterior f g P_g P_bar).left := sorry

/-- The composite compactification's interior map is quasi-compact. -/
instance instCompInteriorQuasiCompact
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    QuasiCompact (compInterior f g P_g P_bar).left := sorry

/-- The composite of the two proper ambient morphisms is proper over the final base. -/
theorem compAmbient_isProper
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    IsProper (P_bar.obj.right.hom ≫ P_g.obj.right.hom) := by
  letI : IsProper P_bar.obj.right.hom := P_bar.property.isProper
  letI : IsProper P_g.obj.right.hom := P_g.property.isProper
  infer_instance

/-- The compactification of `f ≫ g` obtained by composing the proper ambient morphisms of
`P_bar` and `P_g`. -/
@[reducible]
noncomputable def comp
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    Of Z.obj.left (Over.mk (f ≫ g).hom.left) :=
  @Of.mk Z.obj.left _ (Over.mk (P_bar.obj.right.hom ≫ P_g.obj.right.hom))
    (compInterior f g P_g P_bar) (instCompInteriorIsOpenImmersion f g P_g P_bar)
    (instCompInteriorQuasiCompact f g P_g P_bar) (compAmbient_isProper f g P_g P_bar)

/-- Expose properness of the composite compactification's ambient morphism to instance
search, hence also its quasi-compactness and quasi-separatedness. -/
instance instCompAmbientIsProper
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    IsProper (ambientMorphism (comp f g P_g P_bar)) :=
  compAmbient_isProper f g P_g P_bar

/-- The interior immersion of the composite compactification is the interior immersion of
`P_bar`. -/
theorem comp_ι
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of P_g.obj.right.left (Over.mk (f.hom.left ≫ ι P_g))) :
    ι (comp f g P_g P_bar) = (compInterior f g P_g P_bar).left := sorry

/-- A coherent family of upper-shriek comparisons between compactifications of one
finite-type separated morphism. -/
structure UpperShriekComparisonSystem
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} (f : X ⟶ Y) where
  /-- The chosen bounded-below right-adjoint model for every compactification. -/
  model : (P : Of Y.obj.left (Over.mk f.hom.left)) →
    DerivedQCoh.PlusRightAdjoint (ambientMorphism P)
  /-- The functorial comparison object used to relate compactifications. -/
  comparison : Of Y.obj.left (Over.mk f.hom.left) ⥤
    (DerivedQCoh.Plus Y.obj.left ⥤ DerivedQCoh.Plus X.obj.left)
  /-- Identification of the comparison object with the upper-shriek model. -/
  modelIso : ∀ P, comparison.obj P ≅ upperShriek f P (model P).plus
  /-- Comparison maps from dense interiors are invertible. -/
  comparisonIsIso : ∀ {P Q} (h : P ⟶ Q),
    IsDominant (ι P) → IsIso (comparison.map h)

namespace UpperShriekComparisonSystem

/-- Construct a coherent compactification-comparison system from its models,
comparison functor, identifications, and invertibility law. -/
def of
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} {f : X ⟶ Y}
    (model : (P : Of Y.obj.left (Over.mk f.hom.left)) →
      DerivedQCoh.PlusRightAdjoint (ambientMorphism P))
    (comparison : Of Y.obj.left (Over.mk f.hom.left) ⥤
      (DerivedQCoh.Plus Y.obj.left ⥤ DerivedQCoh.Plus X.obj.left))
    (modelIso : ∀ P, comparison.obj P ≅ upperShriek f P (model P).plus)
    (comparisonIsIso : ∀ {P Q} (h : P ⟶ Q),
      IsDominant (ι P) → IsIso (comparison.map h)) :
    UpperShriekComparisonSystem f where
  model := model
  comparison := comparison
  modelIso := modelIso
  comparisonIsIso := comparisonIsIso

/-- The canonical upper-shriek comparison between two compactifications and two chosen
bounded-below right-adjoint models. -/
noncomputable def iso
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : FiniteTypeSeparatedOver S} {f : X ⟶ Y}
    (H : UpperShriekComparisonSystem f)
    (P Q : Of Y.obj.left (Over.mk f.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P))
    (B : DerivedQCoh.PlusRightAdjoint (ambientMorphism Q)) :
    upperShriek f P A.plus ≅ upperShriek f Q B.plus :=
  Functor.isoWhiskerRight (A.iso (H.model P))
      (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ (ι P)
        P.property.isOpenImmersion) ≪≫
    upperShriekIso f (fun R ↦ (H.model R).right)
      (fun R ↦ (H.model R).adjunction) (fun R ↦ (H.model R).plus)
      (fun R ↦ (H.model R).compatibility) H.comparison H.modelIso
      H.comparisonIsIso P Q ≪≫
    Functor.isoWhiskerRight ((H.model Q).iso B)
      (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ (ι Q)
        Q.property.isOpenImmersion)

end UpperShriekComparisonSystem

/-- A compatible choice of compactifications and bounded-below right-adjoint models used
to represent upper shriek for a composable pair. -/
structure UpperShriekCompChoice
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z) where
  /-- A compactification of `f`. -/
  P_f : Of Y.obj.left (Over.mk f.hom.left)
  /-- A compactification of `g`. -/
  P_g : Of Z.obj.left (Over.mk g.hom.left)
  /-- A compactification of `f` after the open immersion of `P_g`. -/
  P_bar : Of (ambient P_g) (Over.mk (f.hom.left ≫ ι P_g))
  /-- The comparison map between the two ambient compactifications of `f`. -/
  k : ambient P_f ⟶ ambient P_bar
  /-- The comparison map gives the cartesian square used for open base change. -/
  isPullback : IsPullback k (ambientMorphism P_f) (ambientMorphism P_bar) (ι P_g)
  /-- The comparison map agrees with the two chosen open interiors. -/
  interior_fac : ι P_f ≫ k = ι P_bar
  /-- A bounded-below right-adjoint model for the proper part of `P_f`. -/
  A_f : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_f)
  /-- A bounded-below right-adjoint model for the proper part of `P_g`. -/
  A_g : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_g)
  /-- A bounded-below right-adjoint model for the proper part of `P_bar`. -/
  A_bar : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_bar)
  /-- A bounded-below right-adjoint model for the composed compactification. -/
  A_fg : DerivedQCoh.PlusRightAdjoint (ambientMorphism (comp f g P_g P_bar))

namespace UpperShriekCompChoice

/-- Construct a complete compatible choice from its compactifications, comparison square,
and bounded-below right-adjoint models. -/
def of
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (P_f : Of Y.obj.left (Over.mk f.hom.left))
    (P_g : Of Z.obj.left (Over.mk g.hom.left))
    (P_bar : Of (ambient P_g) (Over.mk (f.hom.left ≫ ι P_g)))
    (k : ambient P_f ⟶ ambient P_bar)
    (isPullback : IsPullback k (ambientMorphism P_f) (ambientMorphism P_bar) (ι P_g))
    (interior_fac : ι P_f ≫ k = ι P_bar)
    (A_f : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_f))
    (A_g : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_g))
    (A_bar : DerivedQCoh.PlusRightAdjoint (ambientMorphism P_bar))
    (A_fg : DerivedQCoh.PlusRightAdjoint (ambientMorphism (comp f g P_g P_bar))) :
    UpperShriekCompChoice f g where
  P_f := P_f
  P_g := P_g
  P_bar := P_bar
  k := k
  isPullback := isPullback
  interior_fac := interior_fac
  A_f := A_f
  A_g := A_g
  A_bar := A_bar
  A_fg := A_fg

/-- Pullback along a factored morphism agrees with iterated pullback. -/
noncomputable def pullbackCompIsoOfEq
    {W X Y : Scheme.{u}} (i : W ⟶ X) (k : X ⟶ Y) (j : W ⟶ Y)
    (h : i ≫ k = j) :
    DerivedQCoh.pullback k ⋙ DerivedQCoh.pullback i ≅ DerivedQCoh.pullback j :=
  DerivedQCoh.pullbackCompIso i k
      (RingedSpace.modulePullbackDerived.compComparison_isIso i.toShHom k.toShHom) ≪≫
    eqToIso (congrArg DerivedQCoh.pullback h)

/-- The ambient comparison from the open part of `P_bar` to the iterated pullback through
the cartesian comparison map. -/
noncomputable def sourceCompatibility
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    (C.A_bar.plus ⋙ DerivedQCoh.OpenImmersion.pullbackPlus (ι C.P_bar)) ⋙
        DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace) ≅
      (DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty (ambient C.P_g).toRingedSpace) ⋙
        C.A_bar.right) ⋙
          ((DerivedQCoh.pullback C.k ⋙ DerivedQCoh.pullback (ι C.P_f)) ⋙
            DerivedQCoh.inclusion X.obj.left) :=
  C.A_bar.openRestrictionAmbientIso (ι C.P_bar) ≪≫
    Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight
        (pullbackCompIsoOfEq (ι C.P_f) C.k (ι C.P_bar) C.interior_fac).symm
        (DerivedQCoh.inclusion X.obj.left))

/-- The ambient comparison from the iterated open restriction of `g ! ⋙ f !` to the
corresponding unbounded pullbacks and right adjoints. -/
noncomputable def targetCompatibility
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    (DerivedQCoh.OpenImmersion.pullbackPlus (ι C.P_g) ⋙
        upperShriek f C.P_f C.A_f.plus) ⋙
        DerivedCategory.Plus.CohomologyIn.ambient
          (RingedSpace.quasiCoherentModuleProperty X.obj.left.toRingedSpace) ≅
      (DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty (ambient C.P_g).toRingedSpace) ⋙
        DerivedQCoh.pullback (ι C.P_g)) ⋙
          (C.A_f.right ⋙
            (DerivedQCoh.pullback (ι C.P_f) ⋙ DerivedQCoh.inclusion X.obj.left)) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (DerivedQCoh.OpenImmersion.pullbackPlus (ι C.P_g))
      (C.A_f.openRestrictionAmbientIso (ι C.P_f)) ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DerivedQCoh.OpenImmersion.pullbackPlusRestrictionIso (ι C.P_g)) _

/-- The bounded-below exceptional base-change comparison, whiskered by the final open
restriction in the compactification of `f`. -/
noncomputable def baseChangeCompatibility
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    (DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty (ambient C.P_g).toRingedSpace) ⋙
        C.A_bar.right) ⋙
          ((DerivedQCoh.pullback C.k ⋙ DerivedQCoh.pullback (ι C.P_f)) ⋙
            DerivedQCoh.inclusion X.obj.left) ≅
      (DerivedCategory.Plus.CohomologyIn.toUnbounded
          (RingedSpace.quasiCoherentModuleProperty (ambient C.P_g).toRingedSpace) ⋙
        DerivedQCoh.pullback (ι C.P_g)) ⋙
          (C.A_f.right ⋙
            (DerivedQCoh.pullback (ι C.P_f) ⋙ DerivedQCoh.inclusion X.obj.left)) :=
  let kIsOpen : IsOpenImmersion C.k :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback C.isPullback.flip
      C.P_g.property.isOpenImmersion
  let rest := DerivedQCoh.pullback (ι C.P_f) ⋙ DerivedQCoh.inclusion X.obj.left
  let sourceReassoc :
      (DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty (ambient C.P_g).toRingedSpace) ⋙
          C.A_bar.right) ⋙ ((DerivedQCoh.pullback C.k ⋙
            DerivedQCoh.pullback (ι C.P_f)) ⋙ DerivedQCoh.inclusion X.obj.left) ≅
        (DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty (ambient C.P_g).toRingedSpace) ⋙
          (C.A_bar.right ⋙ DerivedQCoh.pullback C.k)) ⋙ rest :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _) _ ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm) _ ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm _ ≪≫
      Functor.associator _ _ _
  let targetReassoc :
      (DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty (ambient C.P_g).toRingedSpace) ⋙
          (DerivedQCoh.pullback (ι C.P_g) ⋙ C.A_f.right)) ⋙ rest ≅
        (DerivedCategory.Plus.CohomologyIn.toUnbounded
            (RingedSpace.quasiCoherentModuleProperty (ambient C.P_g).toRingedSpace) ⋙
          DerivedQCoh.pullback (ι C.P_g)) ⋙ (C.A_f.right ⋙ rest) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm
  sourceReassoc ≪≫
    Functor.isoWhiskerRight
      (@DerivedQCoh.PlusRightAdjoint.openBaseChangeIso
        _ _ _ _ _ _ _ _ _ _ _ _ C.k (ambientMorphism C.P_f)
        (ambientMorphism C.P_bar) (ι C.P_g) _ _ C.P_g.property.isOpenImmersion
        kIsOpen C.isPullback C.A_bar C.A_f) rest ≪≫
    targetReassoc

/-- The canonical bounded-below open-base-change comparison attached to a complete
compactification choice. -/
noncomputable def openComparison
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    C.A_bar.plus ⋙ DerivedQCoh.OpenImmersion.pullbackPlus (ι C.P_bar) ≅
      DerivedQCoh.OpenImmersion.pullbackPlus (ι C.P_g) ⋙
        upperShriek f C.P_f C.A_f.plus :=
  DerivedQCoh.Plus.isoOfAmbientIso _ _
    (C.sourceCompatibility ≪≫ C.baseChangeCompatibility ≪≫ C.targetCompatibility.symm)

/-- Assemble upper-shriek composition from the canonical proper-composition and
bounded-below open-base-change comparisons. -/
noncomputable def compIso
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C : UpperShriekCompChoice f g) :
    upperShriek (f ≫ g) (comp f g C.P_g C.P_bar) C.A_fg.plus ≅
      upperShriek g C.P_g C.A_g.plus ⋙ upperShriek f C.P_f C.A_f.plus :=
  let A_comp := DerivedQCoh.PlusRightAdjoint.comp
    (ambientMorphism C.P_bar) (ambientMorphism C.P_g) C.A_bar C.A_g
  Functor.isoWhiskerRight (DerivedQCoh.PlusRightAdjoint.iso C.A_fg A_comp)
      (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ (ι C.P_bar)
        C.P_bar.property.isOpenImmersion) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft C.A_g.plus C.openComparison ≪≫
    (Functor.associator _ _ _).symm

/-- The forward map of `UpperShriekCompChoice.compIso` is the composite of the
right-adjoint uniqueness, associativity, and open-base-change comparisons. -/
theorem compIso_hom
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C : UpperShriekCompChoice f g) :
    (C.compIso f g).hom =
      (Functor.isoWhiskerRight
        (DerivedQCoh.PlusRightAdjoint.iso C.A_fg
          (DerivedQCoh.PlusRightAdjoint.comp (ambientMorphism C.P_bar)
            (ambientMorphism C.P_g) C.A_bar C.A_g))
        (@DerivedQCoh.OpenImmersion.pullbackPlus _ _ (ι C.P_bar)
          C.P_bar.property.isOpenImmersion)).hom ≫
        (Functor.associator _ _ _).hom ≫
        (Functor.isoWhiskerLeft C.A_g.plus C.openComparison).hom ≫
        (Functor.associator _ _ _).inv := sorry

end UpperShriekCompChoice

/-- The middle functor in the compactification construction of the upper-shriek
compositor. -/
abbrev upperShriekCompMiddle
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) : Plus Z.obj.left ⥤ Plus X.obj.left :=
  C.A_g.plus ⋙ (C.A_bar.plus ⋙
    @OpenImmersion.pullbackPlus _ _ (ι C.P_bar)
      (instIsOpenImmersion _ _ C.P_bar))

/-- The displayed formula for the middle functor of the compositor. -/
theorem upperShriekCompMiddle_def
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    upperShriekCompMiddle C =
      C.A_g.plus ⋙ (C.A_bar.plus ⋙
        @OpenImmersion.pullbackPlus _ _ (ι C.P_bar)
          (instIsOpenImmersion _ _ C.P_bar)) := sorry

/-- The proper-composition part of the upper-shriek compositor. -/
noncomputable def upperShriekProperComparison
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C : UpperShriekCompChoice f g) :
    upperShriek (f ≫ g) (comp f g C.P_g C.P_bar) C.A_fg.plus ≅
      upperShriekCompMiddle C :=
  Functor.isoWhiskerRight
      (PlusRightAdjoint.iso C.A_fg
        (PlusRightAdjoint.comp (ambientMorphism C.P_bar)
          (ambientMorphism C.P_g) C.A_bar C.A_g))
      (@OpenImmersion.pullbackPlus _ _ (ι C.P_bar)
        (instIsOpenImmersion _ _ C.P_bar)) ≪≫
    Functor.associator C.A_g.plus C.A_bar.plus
      (@OpenImmersion.pullbackPlus _ _ (ι C.P_bar)
        (instIsOpenImmersion _ _ C.P_bar))

/-- The forward map of the proper-composition part is the right-adjoint uniqueness map
followed by reassociation. -/
theorem upperShriekProperComparison_hom
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (C : UpperShriekCompChoice f g) :
    (upperShriekProperComparison f g C).hom =
      (Functor.isoWhiskerRight
        (PlusRightAdjoint.iso C.A_fg
          (PlusRightAdjoint.comp (ambientMorphism C.P_bar)
            (ambientMorphism C.P_g) C.A_bar C.A_g))
        (@OpenImmersion.pullbackPlus _ _ (ι C.P_bar)
          (instIsOpenImmersion _ _ C.P_bar))).hom ≫
      (Functor.associator C.A_g.plus C.A_bar.plus
        (@OpenImmersion.pullbackPlus _ _ (ι C.P_bar)
          (instIsOpenImmersion _ _ C.P_bar))).hom := sorry

/-- The open-base-change part of the upper-shriek compositor. -/
noncomputable def upperShriekOpenComparison
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    upperShriekCompMiddle C ≅
      upperShriek g C.P_g C.A_g.plus ⋙ upperShriek f C.P_f C.A_f.plus :=
  Functor.isoWhiskerLeft C.A_g.plus C.openComparison ≪≫
    (Functor.associator C.A_g.plus
      (@OpenImmersion.pullbackPlus _ _ (ι C.P_g)
        (instIsOpenImmersion _ _ C.P_g))
      (upperShriek f C.P_f C.A_f.plus)).symm

/-- The forward map of the open part is the whiskered bounded open-base-change map
followed by reassociation. -/
theorem upperShriekOpenComparison_hom
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y Z : FiniteTypeSeparatedOver S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (C : UpperShriekCompChoice f g) :
    (upperShriekOpenComparison C).hom =
      (Functor.isoWhiskerLeft C.A_g.plus C.openComparison).hom ≫
        (Functor.associator C.A_g.plus
          (@OpenImmersion.pullbackPlus _ _ (ι C.P_g)
            (instIsOpenImmersion _ _ C.P_g))
          (upperShriek f C.P_f C.A_f.plus)).inv := sorry

end Scheme.Compactification.Of
end AlgebraicGeometry
