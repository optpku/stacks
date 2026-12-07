module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.BaseChange.BoundedBelow
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Underlying
public import ReasLib.Topology.Sheaf.Derived.BaseChange.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Composition.Plus
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below flat base change on ringed spaces

For a commutative square whose horizontal morphisms are flat, the underived module base-change
transformation induces a canonical natural transformation
`pullback g Rf_* ⟶ R(f')_* (g')^*` on bounded-below derived categories.  The construction is the
generic bounded-below right-derived square map; the geometric file only supplies its four
functors and the underived mate.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open CategoryTheory
open CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.BoundedBaseChange

-- Use the proved injective derivability structure for the module categories, including the
-- exact pullback functors, rather than the deferred generic exact-functor existence instance.
attribute [local instance 2000] Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor

variable {X X' S S' : RingedSpace.{u}}

/-- The source functor `pullback g Rf_*` of bounded-below flat base change. -/
@[stacks 02N7 "bounded-below flat base-change source"]
abbrev source (f : X ⟶ S) (g : S' ⟶ S) [RingedSpace.Hom.IsFlat g] :
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus S'.Modules :=
  Exact.source (pushforward f) (RingedSpace.Hom.IsFlat.exactPullback g)

/-- The target functor `R(f')_* (g')^*` of bounded-below flat base change. -/
@[stacks 02N7 "bounded-below flat base-change target"]
abbrev target (g' : X' ⟶ X) (f' : X' ⟶ S') [RingedSpace.Hom.IsFlat g'] :
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus S'.Modules :=
  Exact.target (RingedSpace.Hom.IsFlat.exactPullback g') (pushforward f')

/-- The one-stage/two-stage comparison whose inverse starts flat base change. -/
@[stacks 02N7 "bounded-below flat base-change source comparison"]
noncomputable abbrev sourceComparison
    (f : X ⟶ S) (g : S' ⟶ S) [RingedSpace.Hom.IsFlat g] :
    Functor.RightDerived.Bounded.functor (pushforward f ⋙ pullback g) ⟶ source f g :=
  Exact.sourceComparison
    (F := pushforward f) (G := RingedSpace.Hom.IsFlat.exactPullback g)

/-- The one-stage/two-stage comparison ending flat base change. -/
@[stacks 02N7 "bounded-below flat base-change target comparison"]
noncomputable abbrev targetComparison
    (g' : X' ⟶ X) (f' : X' ⟶ S') [RingedSpace.Hom.IsFlat g'] :
    Functor.RightDerived.Bounded.functor (pullback g' ⋙ pushforward f') ⟶ target g' f' :=
  Exact.targetComparison
    (I := RingedSpace.Hom.IsFlat.exactPullback g') (H := pushforward f')

/-- Flatness makes the canonical source comparison invertible. -/
@[stacks 02N7 "bounded-below flat base-change source comparison is invertible"]
noncomputable instance sourceComparison_isIso
    (f : X ⟶ S) (g : S' ⟶ S) [RingedSpace.Hom.IsFlat g] :
    IsIso (sourceComparison f g) :=
  Exact.sourceComparison_isIso
    (F := pushforward f) (G := RingedSpace.Hom.IsFlat.exactPullback g)

/-- The canonical isomorphism from the one-stage right-derived source to the two-stage flat
source.  Its construction is centralized in the generic exact-horizontal square API. -/
@[stacks 02N7 "bounded-below flat base-change source isomorphism"]
noncomputable def sourceIso
    (f : X ⟶ S) (g : S' ⟶ S) [RingedSpace.Hom.IsFlat g] :
    Functor.RightDerived.Bounded.functor (pushforward f ⋙ pullback g) ≅ source f g :=
  Exact.sourceIso
    (F := pushforward f) (G := RingedSpace.Hom.IsFlat.exactPullback g)

/-- The bounded-below flat base-change map built from an explicit source comparison
isomorphism. -/
@[stacks 02N7 "bounded-below flat base-change map from a source isomorphism"]
noncomputable def mapOfIso
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g)
    (e : Functor.RightDerived.Bounded.functor (pushforward f ⋙ pullback g) ≅ source f g) :
    source f g ⟶ target g' f' :=
  CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square.Exact.mapOfIso
    (F := pushforward f) (G := RingedSpace.Hom.IsFlat.exactPullback g)
    (I := RingedSpace.Hom.IsFlat.exactPullback g') (H := pushforward f')
    (BaseChange.map sq) e

/-- Lemma 20.17.1 (02N7): the canonical bounded-below flat base-change natural transformation
for a commutative square of ringed spaces. -/
@[stacks 02N7 "bounded-below flat base-change transformation"]
noncomputable def map
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g) :
    source f g ⟶ target g' f' :=
  mapOfIso sq (sourceIso f g)

/-- Lemma 20.17.1 (02N7): the component of the canonical base-change map
`pullback g Rf_* K ⟶ R(f')_* (g')^* K` for a bounded-below derived module object. -/
@[stacks 02N7 "bounded-below flat base-change component"]
noncomputable abbrev app
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g)
    (K : DerivedCategory.Plus X.Modules) :
    (source f g).obj K ⟶ (target g' f').obj K :=
  (map sq).app K

/-- A natural transformation is the bounded-below flat base-change map when it satisfies the
canonical comparison equation. -/
@[stacks 02N7 "bounded-below flat base-change specification"]
abbrev IsMap
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g) (η : source f g ⟶ target g' f') : Prop :=
  CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square.Exact.IsMap
    (F := pushforward f) (G := RingedSpace.Hom.IsFlat.exactPullback g)
    (I := RingedSpace.Hom.IsFlat.exactPullback g') (H := pushforward f')
    (BaseChange.map sq) η

/-- Specification relative to a concrete source comparison isomorphism. -/
@[stacks 02N7 "bounded-below flat base-change specification from a source isomorphism"]
abbrev IsMapOfIso
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g)
    (e : Functor.RightDerived.Bounded.functor (pushforward f ⋙ pullback g) ≅ source f g)
    (η : source f g ⟶ target g' f') : Prop :=
  CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square.Exact.IsMapOfIso
    (F := pushforward f) (G := RingedSpace.Hom.IsFlat.exactPullback g)
    (I := RingedSpace.Hom.IsFlat.exactPullback g') (H := pushforward f')
    (BaseChange.map sq) e η

/-- Objectwise form of the bounded-below flat base-change specification. -/
@[stacks 02N7 "bounded-below flat base-change component specification"]
abbrev IsMapAt
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g) (K : DerivedCategory.Plus X.Modules)
    (η : (source f g).obj K ⟶ (target g' f').obj K) : Prop :=
  CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square.Exact.IsMapAt
    (F := pushforward f) (G := RingedSpace.Hom.IsFlat.exactPullback g)
    (I := RingedSpace.Hom.IsFlat.exactPullback g') (H := pushforward f')
    (BaseChange.map sq) K η

/-- A flat base-change map built from a concrete source comparison satisfies the corresponding
comparison equation. -/
@[stacks 02N7 "bounded-below flat base-change map-from-iso specification"]
theorem mapOfIso_isMapOfIso
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g)
    (e : Functor.RightDerived.Bounded.functor (pushforward f ⋙ pullback g) ≅ source f g) :
    IsMapOfIso sq e (mapOfIso sq e) := sorry

/-- The canonical bounded-below flat base-change transformation satisfies its comparison
equation. -/
@[stacks 02N7 "bounded-below flat base-change map specification"]
theorem map_isMap
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g) : IsMap sq (map sq) := sorry

/-- Every component of the canonical bounded-below flat base-change transformation satisfies
the objectwise comparison equation. -/
@[stacks 02N7 "bounded-below flat base-change component specification"]
theorem map_isMapAt
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g) (K : DerivedCategory.Plus X.Modules) :
    IsMapAt sq K (app sq K) := sorry

/-- A transformation satisfying the bounded-below flat base-change equation is the canonical
transformation. -/
@[stacks 02N7 "uniqueness of bounded-below flat base-change maps"]
theorem IsMap.eq_map
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g) {η : source f g ⟶ target g' f'}
    (hη : IsMap sq η) : η = map sq := sorry

/-- The comparison equation relative to a concrete source isomorphism determines the associated
flat base-change map uniquely. -/
@[stacks 02N7 "uniqueness of flat base-change maps from a source isomorphism"]
theorem IsMapOfIso.eq_mapOfIso
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g)
    (e : Functor.RightDerived.Bounded.functor (pushforward f ⋙ pullback g) ≅ source f g)
    {η : source f g ⟶ target g' f'}
    (hη : IsMapOfIso sq e η) :
    η = mapOfIso sq e := sorry

/-- A component satisfying the bounded-below flat base-change equation is the component of the
canonical transformation. -/
@[stacks 02N7 "uniqueness of bounded-below flat base-change components"]
theorem IsMapAt.eq_app
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g) (K : DerivedCategory.Plus X.Modules)
    {η : (source f g).obj K ⟶ (target g' f').obj K}
    (hη : IsMapAt sq K η) : η = app sq K := sorry

/-- Naturality of the canonical bounded-below flat base-change components. -/
@[stacks 02N7 "naturality of bounded-below flat base change"]
theorem app_naturality
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g)
    {K L : DerivedCategory.Plus X.Modules} (φ : K ⟶ L) :
    (source f g).map φ ≫ app sq L =
      app sq K ≫ (target g' f').map φ := sorry

/-- Passing to the opens ringed sites identifies the underived base-change mates.  The square
is the geometric pullback-composition square, viewed in the identical module categories. -/
theorem underivedMap_eq_opensRingedSite
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq g' f' f g) :
    BaseChange.map sq =
      RingedSite.Hom.BaseChange.comparison
        (RingedSpace.opensRingedSiteHom g') (RingedSpace.opensRingedSiteHom f')
        (RingedSpace.opensRingedSiteHom f) (RingedSpace.opensRingedSiteHom g)
        (BaseChange.pullbackIso sq).hom := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The bounded-below base-change transformation for ringed spaces is the opens-site
transformation.  Both sides use the geometric square of pullbacks and the canonical source
comparison; the explicit invertibility proof on the site side contains no additional choice. -/
@[stacks 02N7 "compatibility with opens-site base change", stacks 0736
  "specialization to the opens site"]
theorem map_eq_opensRingedSite
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g) :
    map sq =
      RingedSite.Hom.DerivedBaseChange.BoundedBelow.map
        (g' := RingedSpace.opensRingedSiteHom g')
        (f' := RingedSpace.opensRingedSiteHom f')
        (f := RingedSpace.opensRingedSiteHom f)
        (g := RingedSpace.opensRingedSiteHom g)
        (BaseChange.pullbackIso sq).hom (sourceComparison_isIso f g) := by
  dsimp only [RingedSite.Hom.DerivedBaseChange.BoundedBelow.map]
  rw [← underivedMap_eq_opensRingedSite sq]
  simpa only [map, mapOfIso] using
    (CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square.Exact.mapOfIso_eq_map
      (F := pushforward f) (G := RingedSpace.Hom.IsFlat.exactPullback g)
      (I := RingedSpace.Hom.IsFlat.exactPullback g') (H := pushforward f')
      (BaseChange.map sq) (sourceIso f g) (sourceComparison_isIso f g) rfl)

namespace Underlying

/-- The canonical exact forgetful functor, specialized from the opens ringed site. -/
abbrev forgetExact (X : RingedSpace.{u}) :
    X.Modules ⥤ₑ X.carrier.Sheaf AddCommGrpCat.{u} :=
  RingedSite.Hom.underlyingAbelianSheafExactFunctor (RingedSpace.opensRingedSite X)

/-- Passage to the underlying additive sheaf on bounded-below derived categories. -/
abbrev forgetPlus (X : RingedSpace.{u}) :=
  ExactFunctor.Derived.Plus.functor (forgetExact X)

/-- The canonical map `f⁻¹ U(M) ⟶ U(f^* M)`. It is the mate of the identity compatibility
of pushforward with forgetting scalars; for general coefficient rings it need not be invertible. -/
def pullbackComparison {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    (forgetExact Y).obj ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{u} f.hom.base ⟶
      pullback f ⋙ (forgetExact X).obj :=
  ((mateEquiv (G := (forgetExact Y).obj) (H := (forgetExact X).obj)
    (pullbackPushforwardAdjunction f)
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f.hom.base)).symm
    (𝟙 (pushforward f ⋙ (forgetExact Y).obj))).natTrans

/-- The bounded-below comparison of flat module pullback with additive-sheaf inverse image.
It is obtained by deriving the displayed underived mate between exact composites. -/
def pullbackComparisonPlus {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    [RingedSpace.Hom.IsFlat f] :
    forgetPlus Y ⋙ ExactFunctor.Derived.Plus.functor (TopCat.Sheaf.exactPullback f.hom.base) ⟶
      RingedSpace.moduleDerivedPullbackPlus f ⋙ forgetPlus X :=
  (ExactFunctor.Derived.Plus.compFunctorIso (forgetExact Y)
    (TopCat.Sheaf.exactPullback f.hom.base)).inv ≫
      ExactFunctor.Derived.Plus.map
        (F := (forgetExact Y).comp (TopCat.Sheaf.exactPullback f.hom.base))
        (G := (RingedSpace.Hom.IsFlat.exactPullback f).comp (forgetExact X))
        (ObjectProperty.homMk (pullbackComparison f)) ≫
          (ExactFunctor.Derived.Plus.compFunctorIso
            (RingedSpace.Hom.IsFlat.exactPullback f) (forgetExact X)).hom

/-- The canonical bounded-below pushforward comparison after forgetting scalars. The generic
exact-horizontal square constructs its maps from the underived identity; no inverse of an
unproved forgetful comparison is selected. -/
def pushforwardComparisonPlus {X Y : RingedSpace.{u}} (f : X ⟶ Y) :
    RingedSpace.moduleDerivedPushforwardPlus f ⋙ forgetPlus Y ⟶
      forgetPlus X ⋙ Functor.RightDerived.Bounded.functor
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.hom.base) :=
  Exact.mapOfIso
    (F := pushforward f) (G := forgetExact Y) (I := forgetExact X)
    (H := TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.hom.base)
    (𝟙 (pushforward f ⋙ (forgetExact Y).obj)) Exact.sourceIso

/-- The commutative square of underlying continuous maps. -/
theorem commSq
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    (sq : CommSq g' f' f g) : CommSq g'.hom.base f'.hom.base f.hom.base g.hom.base :=
  ⟨congrArg (fun k : X' ⟶ S ↦ k.hom.base) sq.w⟩

/-- Flat module base change is compatible with additive-sheaf base change. The two paths
start at `g⁻¹ U(Rf_* K)` and end at `R(f')_* U((g')^* K)`. The pullback comparisons retain
extension of scalars, so the assertion also applies when the structure-sheaf pullback maps
are not isomorphisms. The equation on `e.hom` is essential: an arbitrary source isomorphism
could twist the additive-sheaf base-change transformation. -/
@[stacks 02N7 "compatibility with additive-sheaf base change", stacks 09V6
  "module-forgetting compatibility"]
theorem map_compatibility
    {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}
    [RingedSpace.Hom.IsFlat g] [RingedSpace.Hom.IsFlat g']
    (sq : CommSq g' f' f g)
    (e : Functor.RightDerived.Bounded.functor
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f.hom.base ⋙
        TopCat.Sheaf.pullback AddCommGrpCat.{u} g.hom.base) ≅
      TopCat.Sheaf.BoundedBaseChange.source f.hom.base g.hom.base)
    (he : e.hom = TopCat.Sheaf.BoundedBaseChange.sourceComparison f.hom.base g.hom.base)
    (K : DerivedCategory.Plus X.Modules) :
    (ExactFunctor.Derived.Plus.functor (TopCat.Sheaf.exactPullback g.hom.base)).map
        ((pushforwardComparisonPlus f).app K) ≫
      (TopCat.Sheaf.BoundedBaseChange.mapOfIso (commSq sq) e).app ((forgetPlus X).obj K) ≫
      (Functor.RightDerived.Bounded.functor
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f'.hom.base)).map
          ((pullbackComparisonPlus g').app K) =
    (pullbackComparisonPlus g).app ((RingedSpace.moduleDerivedPushforwardPlus f).obj K) ≫
      (forgetPlus S').map (app sq K) ≫
      (pushforwardComparisonPlus f').app ((RingedSpace.moduleDerivedPullbackPlus g').obj K) :=
  sorry

end Underlying

end AlgebraicGeometry.RingedSpace.Hom.BoundedBaseChange
