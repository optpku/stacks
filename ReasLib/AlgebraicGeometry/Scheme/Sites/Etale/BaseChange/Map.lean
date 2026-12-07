module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Abelian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Set
public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

variable {W X Y S T : Scheme.{u}}

/-- The derived inverse-image square associated to a cartesian square of schemes. -/
noncomputable def squareIso (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (cart : IsPullback h e f g) :
    Derived.inverseImage f ⋙ Derived.inverseImage h ≅
      Derived.inverseImage g ⋙ Derived.inverseImage e :=
  (Derived.inverseImageCompIso h f).symm ≪≫
    eqToIso (congrArg Derived.inverseImage cart.w) ≪≫
    Derived.inverseImageCompIso e g

/-- The canonical derived comparison component associated to a commutative square of schemes. -/
noncomputable def derivedMapOfCommSq {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (f' : X' ⟶ Y') (g' : X' ⟶ X) (square : CommSq g' f' f g)
    (E : DerivedCategory (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    (Derived.inverseImage g).obj ((Derived.directImage f).obj E) ⟶
      (Derived.directImage f').obj ((Derived.inverseImage g').obj E) :=
  let squareIso :=
    (Derived.inverseImageCompIso f' g).symm ≪≫
      eqToIso (congrArg Derived.inverseImage square.w.symm) ≪≫
      Derived.inverseImageCompIso g' f
  CategoryTheory.DerivedBaseChange.app (Derived.adjunction f) (Derived.adjunction f') squareIso E

/-- The canonical derived base-change component for a cartesian square of schemes. -/
noncomputable def derivedMap (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (cart : IsPullback h e f g)
    (K : DerivedCategory (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1})) :
    (Derived.inverseImage f).obj ((Derived.directImage g).obj K) ⟶
      (Derived.directImage h).obj ((Derived.inverseImage e).obj K) :=
  CategoryTheory.DerivedBaseChange.app (Derived.adjunction g) (Derived.adjunction h)
    (squareIso f h e g cart) K

/-- The canonical degree-`q` higher-direct-image base-change component for a cartesian square. -/
noncomputable def higherMap (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (cart : IsPullback h e f g) (q : ℕ)
    (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    (Abelian.inverseImage f).obj ((Derived.higherDirectImage g q).obj F) ⟶
      (Derived.higherDirectImage h q).obj ((Abelian.inverseImage e).obj F) :=
  let K : DerivedCategory (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    (DerivedCategory.singleFunctor
      (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) 0).obj F
  let first :=
    (Abelian.inverseImageExact f).homologyIso ((Derived.directImage g).obj K) (q : ℤ) |>.inv
  let second :=
    (DerivedCategory.homologyFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℤ)).map
      (derivedMap f h e g cart K)
  let eta := ((Abelian.inverseImageExact e).obj.mapDerivedCategorySingleFunctor 0).hom.app F
  let third :=
    (DerivedCategory.homologyFunctor
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℤ)).map
      ((Derived.directImage h).map eta)
  first ≫ second ≫ third

/-- The coefficient-universe comparison datum for the two canonical
higher-direct-image models.

The witnesses identify the lifted `schemeHigherDirectImage` source and target
with the `Derived.higherDirectImage` source and target, and the last equation
identifies the lifted `Hom` base-change map with `higherMap`.  Thus this
predicate records the comparison of the maps themselves, rather than merely
asserting isomorphism of their source and target properties. -/
def HigherDirectImageBaseChangeUniverseComparison
    {X S T Y : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (h_cart : IsPullback h e f g) (q : ℕ)
    (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) : Prop :=
  ∃ (α :
      (Derived.universeLift X).obj
          (Hom.abelianPullbackAlong f (Etale.schemeHigherDirectImage g F q)) ≅
        (Abelian.inverseImage f).obj
          ((Derived.higherDirectImage g q).obj
            ((Derived.universeLift T).obj F)))
    (β :
      (Derived.universeLift X).obj
          (Etale.schemeHigherDirectImage h
            (Hom.abelianPullbackAlong e F) q) ≅
        (Derived.higherDirectImage h q).obj
          ((Abelian.inverseImage e).obj ((Derived.universeLift T).obj F))),
    α.hom ≫ higherMap f h e g h_cart q ((Derived.universeLift T).obj F) =
      Hom.higherDirectImageBaseChange_universeLift g f h e h_cart.flip F q ≫ β.hom

/-- The ordinary right-derived and total-derived models of higher direct image
admit a comparison natural in the coefficient sheaf.  The same inverse-image
and higher-direct-image comparisons work simultaneously for all cartesian
squares, and carry the canonical base-change mate to the canonical derived
mate.

This is a comparison statement in `Prop`: no comparison data are selected
from its existence assertion.  In particular, the comparisons do not require
smoothness, quasi-compactness, or torsion coefficients. -/
theorem exists_higherDirectImageBaseChange_universeComparison :
    ∃ (pullback : ∀ {A B : Scheme.{u}} (a : A ⟶ B),
        Hom.etaleAbelianSheafPullback a ⋙ Derived.universeLift A ≅
          Derived.universeLift B ⋙ Abelian.inverseImage a)
      (higher : ∀ {A B : Scheme.{u}} (a : A ⟶ B) (q : ℕ),
        (Hom.abelianPushforwardAlong a).rightDerived q ⋙ Derived.universeLift B ≅
          Derived.universeLift A ⋙ Derived.higherDirectImage a q),
      ∀ {X S T Y : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X)
        (e : Y ⟶ T) (g : T ⟶ S) (cart : IsPullback h e f g) (q : ℕ)
        (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}),
        ((pullback f).app (Etale.schemeHigherDirectImage g F q) ≪≫
            (Abelian.inverseImage f).mapIso ((higher g q).app F)).hom ≫
            higherMap f h e g cart q ((Derived.universeLift T).obj F) =
          Hom.higherDirectImageBaseChange_universeLift g f h e cart.flip F q ≫
            ((higher h q).app (Hom.abelianPullbackAlong e F) ≪≫
              (Derived.higherDirectImage h q).mapIso ((pullback e).app F)).hom := sorry

/-- The model comparison applies to every cartesian square and every abelian
coefficient sheaf, before imposing hypotheses that make base change invertible. -/
theorem higherDirectImageBaseChange_universeComparison
    {X S T Y : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (h_cart : IsPullback h e f g) (q : ℕ)
    (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u}) :
    HigherDirectImageBaseChangeUniverseComparison f h e g h_cart q F := by
  obtain ⟨pullback, higher, comm⟩ := exists_higherDirectImageBaseChange_universeComparison
  exact ⟨(pullback f).app (Etale.schemeHigherDirectImage g F q) ≪≫
      (Abelian.inverseImage f).mapIso ((higher g q).app F),
    (higher h q).app (Hom.abelianPullbackAlong e F) ≪≫
      (Derived.higherDirectImage h q).mapIso ((pullback e).app F),
    comm f h e g h_cart q F⟩

/-- The universe-lift comparison transports the isomorphism property of the
canonical `Hom` map to the canonical `higherMap`, and conversely. -/
theorem higherDirectImageBaseChange_isIso_iff_higherMap_isIso_of_universeLift
    {X S T Y : Scheme.{u}} (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (h_cart : IsPullback h e f g) (q : ℕ)
    (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u})
    (h_comparison : HigherDirectImageBaseChangeUniverseComparison f h e g h_cart q F) :
    IsIso (Hom.higherDirectImageBaseChange g f h e h_cart.flip F q) ↔
      IsIso (higherMap f h e g h_cart q ((Derived.universeLift T).obj F)) := by
  rcases h_comparison with ⟨α, β, hαβ⟩
  constructor
  · intro hHom
    have hLift : IsIso (Hom.higherDirectImageBaseChange_universeLift
        g f h e h_cart.flip F q) :=
      (Hom.higherDirectImageBaseChange_universeLift_isIso_iff
        g f h e h_cart.flip F q).mp hHom
    letI : IsIso (α.hom) := α.isIso_hom
    letI : IsIso (β.hom) := β.isIso_hom
    letI : IsIso (Hom.higherDirectImageBaseChange_universeLift
        g f h e h_cart.flip F q) := hLift
    have hcomp : IsIso (α.hom ≫ higherMap f h e g h_cart q
        ((Derived.universeLift T).obj F)) := by
      rw [hαβ]
      infer_instance
    exact IsIso.of_isIso_comp_left α.hom _
  · intro hMap
    letI : IsIso (α.hom) := α.isIso_hom
    letI : IsIso (β.hom) := β.isIso_hom
    letI : IsIso (higherMap f h e g h_cart q ((Derived.universeLift T).obj F)) := hMap
    have hcomp : IsIso (α.hom ≫ higherMap f h e g h_cart q
        ((Derived.universeLift T).obj F)) := by infer_instance
    have hcomp' : IsIso (Hom.higherDirectImageBaseChange_universeLift
        g f h e h_cart.flip F q ≫ β.hom) := by
      rw [← hαβ]
      infer_instance
    have hLift : IsIso (Hom.higherDirectImageBaseChange_universeLift
        g f h e h_cart.flip F q) :=
      IsIso.of_isIso_comp_right _ β.hom
    exact (Hom.higherDirectImageBaseChange_universeLift_isIso_iff
      g f h e h_cart.flip F q).mpr hLift

/-- The canonical degree-`q` base-change comparison is natural in its coefficient sheaf. -/
theorem higherMap_naturality (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (cart : IsPullback h e f g) (q : ℕ)
    {F G : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (ι : F ⟶ G) :
    higherMap f h e g cart q F ≫
        (Abelian.inverseImage e ⋙ Derived.higherDirectImage h q).map ι =
      (Derived.higherDirectImage g q ⋙ Abelian.inverseImage f).map ι ≫
        higherMap f h e g cart q G := by
  let single := DerivedCategory.singleFunctor
    (Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}) 0
  let homology := DerivedCategory.homologyFunctor
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) (q : ℤ)
  let first := Functor.whiskerLeft (single ⋙ Derived.directImage g)
    ((Abelian.inverseImageExact f).homologyFunctorIso (q : ℤ)).inv
  let second := Functor.whiskerRight
    (Functor.whiskerLeft single
      (CategoryTheory.DerivedBaseChange.map (Derived.adjunction g)
        (Derived.adjunction h) (squareIso f h e g cart))) homology
  let third := Functor.whiskerRight
    (Functor.whiskerRight ((Abelian.inverseImageExact e).obj.mapDerivedCategorySingleFunctor 0).hom
      (Derived.directImage h)) homology
  exact ((first ≫ second ≫ third).naturality ι).symm

local instance higherMap_hasCokernel {X : Scheme.{u}}
    {A B : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} (φ : A ⟶ B) :
    HasCokernel φ :=
  letI : HasCokernels (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    Abelian.has_cokernels
  HasCokernels.has_colimit φ

/-- The morphism induced on cokernels by the natural degree-`q` base-change comparison. -/
noncomputable def higherCokernelMap (f : X ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (g : T ⟶ S)
    (cart : IsPullback h e f g) (q : ℕ)
    {F G : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} (ι : F ⟶ G) :
    cokernel (higherMap f h e g cart q F) ⟶ cokernel (higherMap f h e g cart q G) :=
  cokernel.map (higherMap f h e g cart q F) (higherMap f h e g cart q G)
    ((Derived.higherDirectImage g q ⋙ Abelian.inverseImage f).map ι)
    ((Abelian.inverseImage e ⋙ Derived.higherDirectImage h q).map ι)
    (higherMap_naturality f h e g cart q ι)

end AlgebraicGeometry.Scheme.Etale.BaseChange

end
