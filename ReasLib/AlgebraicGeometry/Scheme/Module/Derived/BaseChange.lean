module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

/-- The canonical comparison from derived pullback of a degree-zero scheme module to its
ordinary pullback placed in degree zero.  Its construction is the total-left-derived counit
followed by the canonical single-complex comparison. -/
noncomputable abbrev singlePullbackComparison {X' X : Scheme.{u}} (g' : X' ⟶ X)
    (G : X.Modules) :
    (RingedSpace.modulePullbackDerived g'.toShHom).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj G) ⟶
      (DerivedCategory.singleFunctor X'.Modules 0).obj
        ((Scheme.Modules.pullback g').obj G) :=
  RingedSpace.ModuleDerived.Cohomology.singlePullbackComparison g'.toShHom G 0

end AlgebraicGeometry.Scheme.ModuleDerived

namespace AlgebraicGeometry.Scheme.Hom.DerivedBaseChange

variable {X X' S S' : Scheme.{u}}
variable {g' : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {g : S' ⟶ S}

/-- The canonical unbounded derived base-change transformation associated to a commutative
square of schemes. -/
noncomputable def map (sq : CommSq g' f' f g) :
    RingedSpace.Hom.DerivedBaseChange.source f.toShHom g.toShHom ⟶
      RingedSpace.Hom.DerivedBaseChange.target g'.toShHom f'.toShHom :=
  RingedSpace.Hom.DerivedBaseChange.map
    (RingedSpace.moduleDerivedAdjunction f.toShHom)
    (RingedSpace.moduleDerivedAdjunction f'.toShHom)
    (@RingedSpace.Hom.DerivedBaseChange.pullbackIsoOfCompIso _ _ _ _
      g'.toShHom f'.toShHom f.toShHom g.toShHom
      ((sq.map (Scheme.forgetToLocallyRingedSpace ⋙
        LocallyRingedSpace.forgetToSheafedSpace)) :
          CommSq g'.toShHom f'.toShHom f.toShHom g.toShHom)
      (RingedSpace.modulePullbackDerived.canonicalCompIso f'.toShHom g.toShHom)
      (RingedSpace.modulePullbackDerived.canonicalCompIso g'.toShHom f.toShHom))

/-- The scheme-level derived base-change transformation satisfies the canonical mate
specification. -/
theorem map_isMap (sq : CommSq g' f' f g) :
    RingedSpace.Hom.DerivedBaseChange.IsMap
      (RingedSpace.moduleDerivedAdjunction f.toShHom)
      (RingedSpace.moduleDerivedAdjunction f'.toShHom)
      (@RingedSpace.Hom.DerivedBaseChange.pullbackIsoOfCompIso _ _ _ _
        g'.toShHom f'.toShHom f.toShHom g.toShHom
        ((sq.map (Scheme.forgetToLocallyRingedSpace ⋙
          LocallyRingedSpace.forgetToSheafedSpace)) :
            CommSq g'.toShHom f'.toShHom f.toShHom g.toShHom)
        (RingedSpace.modulePullbackDerived.canonicalCompIso f'.toShHom g.toShHom)
        (RingedSpace.modulePullbackDerived.canonicalCompIso g'.toShHom f.toShHom))
      (map sq) :=
  RingedSpace.Hom.DerivedBaseChange.map_isMap _ _ _

/-- The canonical mate is definitionally equal to the former compatibility-wrapper
construction, for every choice of its obsolete certificates. -/
theorem map_eq_legacy (sq : CommSq g' f' f g)
    [RingedSpace.DerivedAdjunction.HasPair f.toShHom]
    [RingedSpace.DerivedAdjunction.HasPair f'.toShHom]
    (hleft : IsIso
      (RingedSpace.modulePullbackDerived.compComparison f'.toShHom g.toShHom))
    (hright : IsIso
      (RingedSpace.modulePullbackDerived.compComparison g'.toShHom f.toShHom)) :
    map sq = RingedSpace.Hom.DerivedBaseChange.map
      (RingedSpace.modulePullbackDerivedPushforwardAdjunction f.toShHom)
      (RingedSpace.modulePullbackDerivedPushforwardAdjunction f'.toShHom)
      (RingedSpace.Hom.DerivedBaseChange.pullbackIsoOfIsIso
        ((sq.map (Scheme.forgetToLocallyRingedSpace ⋙
          LocallyRingedSpace.forgetToSheafedSpace)) :
            CommSq g'.toShHom f'.toShHom f.toShHom g.toShHom)
        hleft hright) := rfl

/-- The canonical base-change mate on a degree-zero coefficient, followed by the derived
pushforward of the comparison from derived pullback to ordinary pullback.  Thus its source is
`L(g)^* R(f)_*(G[0])` and its target is `R(f')_*((g')^*G)[0]`.  The comparison is used as a
map and is not assumed to be invertible. -/
noncomputable def mapToOrdinary (sq : CommSq g' f' f g) (G : X.Modules) :
    (RingedSpace.modulePullbackDerived g.toShHom).obj
        ((RingedSpace.moduleDerivedPushforward f.toShHom).obj
          ((DerivedCategory.singleFunctor X.Modules 0).obj G)) ⟶
      (RingedSpace.moduleDerivedPushforward f'.toShHom).obj
        ((DerivedCategory.singleFunctor X'.Modules 0).obj
          ((Scheme.Modules.pullback g').obj G)) :=
  (map sq).app ((DerivedCategory.singleFunctor X.Modules 0).obj G) ≫
    (RingedSpace.moduleDerivedPushforward f'.toShHom).map
      (AlgebraicGeometry.Scheme.ModuleDerived.singlePullbackComparison g' G)

/-- The ordinary-sheaf base-change component is the derived mate followed by the
pushforward of the canonical comparison to ordinary pullback. -/
theorem mapToOrdinary_eq (sq : CommSq g' f' f g) (G : X.Modules) :
    mapToOrdinary sq G =
      (map sq).app ((DerivedCategory.singleFunctor X.Modules 0).obj G) ≫
        (RingedSpace.moduleDerivedPushforward f'.toShHom).map
          (AlgebraicGeometry.Scheme.ModuleDerived.singlePullbackComparison g' G) := rfl

end AlgebraicGeometry.Scheme.Hom.DerivedBaseChange

namespace AlgebraicGeometry.Scheme.TorIndependentBaseChange

variable {Z' Z X' X : Scheme.{u}}

/-- For a Tor-independent cartesian square whose map `i : Z ⟶ X` is a closed immersion,
the canonical unbounded derived base-change transformation is invertible. -/
theorem map_isIso_of_isClosedImmersion
    (g : Z' ⟶ Z) (i' : Z' ⟶ X') (i : Z ⟶ X) (f : X' ⟶ X)
    [RingedSpace.DerivedAdjunction.HasPair i.toShHom]
    [RingedSpace.DerivedAdjunction.HasPair i'.toShHom]
    [IsIso (RingedSpace.modulePullbackDerived.compComparison i'.toShHom f.toShHom)]
    [IsIso (RingedSpace.modulePullbackDerived.compComparison g.toShHom i.toShHom)]
    (sq : IsPullback g i' i f) [IsClosedImmersion i]
    (hTor : Scheme.TorIndependentOver (Over.mk i) (Over.mk f)) :
    IsIso (Scheme.Hom.DerivedBaseChange.map sq.toCommSq) := sorry

end AlgebraicGeometry.Scheme.TorIndependentBaseChange
