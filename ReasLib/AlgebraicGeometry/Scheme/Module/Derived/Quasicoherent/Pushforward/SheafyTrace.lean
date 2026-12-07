module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.InternalHom.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Coherator
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ProjectionFormula
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [CompactSpace X] [QuasiSeparatedSpace X]
variable [CompactSpace Y] [QuasiSeparatedSpace Y]
variable [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends X.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.TensorDescends X.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.IsLocalization X.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.HomotopyTensorDescends Y.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.TensorDescends Y.toRingedSpace]
variable [RingedSpace.ModuleDerived.KFlat.IsLocalization Y.toRingedSpace]
variable [MonoidalClosed (RingedSpace.ModuleDerived X.toRingedSpace)]
variable [MonoidalClosed (RingedSpace.ModuleDerived Y.toRingedSpace)]
variable [RingedSite.Hom.DerivedAdjunction.HasPair
  (RingedSpace.opensRingedSiteHom f.toShHom)]
section Transport

variable [Functor.Monoidal (RingedSpace.modulePullbackDerived f.toShHom)]

/-- Generic transport interface for sheafy trace with an explicitly supplied monoidal
pullback. Source-facing constructions use `canonicalUncoheratedSheafyTraceMap`, which fixes
the opens-site monoidal structure. The counit here is always that of `adj`. -/
noncomputable def uncoheratedSheafyTraceMap
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    (RingedSpace.moduleDerivedPushforward f.toShHom).obj
        ((ihom L.obj).obj (a.obj K).obj) ⟶
      (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L.obj)).obj K.obj :=
  @InternalHom.comparison _ _ _ _ _ _
      (RingedSpace.moduleDerivedPushforward f.toShHom)
      (@CategoryTheory.Adjunction.rightAdjointLaxMonoidal _ _ _ _ _ _ _ _
        (RingedSpace.modulePullbackDerivedPushforwardAdjunction f.toShHom)
        (Functor.Monoidal.toOplaxMonoidal
          (F := RingedSpace.modulePullbackDerived f.toShHom))) L.obj (a.obj K).obj _ _ ≫
    (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L.obj)).map
      ((pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
        (inclusion Y).map (adj.counit.app K))

/-- The sheafy trace comparison after applying the quasicoherent coherator. -/
noncomputable def coheratedSheafyTraceMap
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    (inclusionCoherator Y).obj
        ((RingedSpace.moduleDerivedPushforward f.toShHom).obj
          ((ihom L.obj).obj (a.obj K).obj)) ⟶
      (inclusionCoherator Y).obj
        ((ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L.obj)).obj K.obj) :=
  (inclusionCoherator Y).map (uncoheratedSheafyTraceMap f a adj L K)

/-- The sheafy trace comparison is given by the internal-Hom comparison followed by the
included counit of the chosen derived pushforward adjunction. -/
theorem coheratedSheafyTraceMap_eq
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    coheratedSheafyTraceMap f a adj L K =
      (inclusionCoherator Y).map
        (@InternalHom.comparison _ _ _ _ _ _
          (RingedSpace.moduleDerivedPushforward f.toShHom)
          (@CategoryTheory.Adjunction.rightAdjointLaxMonoidal _ _ _ _ _ _ _ _
            (RingedSpace.modulePullbackDerivedPushforwardAdjunction f.toShHom)
            (Functor.Monoidal.toOplaxMonoidal
              (F := RingedSpace.modulePullbackDerived f.toShHom))) L.obj (a.obj K).obj _ _ ≫
          (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L.obj)).map
            ((pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
              (inclusion Y).map (adj.counit.app K))) := rfl

/-- Applying the quasicoherent coherator to the uncoherated sheafy trace comparison
gives the coherated sheafy trace comparison. -/
theorem coheratedSheafyTraceMap_eq_mapUncoherated
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    coheratedSheafyTraceMap f a adj L K =
      (inclusionCoherator Y).map (uncoheratedSheafyTraceMap f a adj L K) := rfl

/-- The actual sheafy trace map, with its legacy endpoints, transports to the map
of the specified Brown coherator through its right-adjoint uniqueness isomorphism. -/
theorem coheratedSheafyTraceMap_brown
    {I : Type u} (G : I → DerivedQCoh Y)
    (hcompact : ∀ i, IsCompactObject (G i)) (hgen : IsGeneratingFamily G)
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    coheratedSheafyTraceMap f a adj L K ≫
        (inclusionRightAdjointIsoOfGeneratingFamily Y G hcompact hgen).hom.app
          ((ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L.obj)).obj K.obj) =
      (inclusionRightAdjointIsoOfGeneratingFamily Y G hcompact hgen).hom.app
          ((RingedSpace.moduleDerivedPushforward f.toShHom).obj
            ((ihom L.obj).obj (a.obj K).obj)) ≫
        (inclusionCoheratorOfGeneratingFamily Y G hcompact hgen).map
          (uncoheratedSheafyTraceMap f a adj L K) :=
  inclusionRightAdjointIsoOfGeneratingFamily_naturality Y G hcompact hgen
    (uncoheratedSheafyTraceMap f a adj L K)

/-- The coherated sheafy trace comparison is invertible for quasicoherent derived modules. -/
instance coheratedSheafyTraceMapIsIso
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    IsIso (coheratedSheafyTraceMap f a adj L K) := sorry

end Transport

/-- The canonical sheafy trace on the actual K-injective RHom objects. The closed structures are
supplied by their explicit tensor adjunctions, so no `MonoidalClosed` input is needed.
The K-flat localization remains explicit; monoidal pullback is fixed to the opens-site construction. -/
noncomputable def concreteUncoheratedSheafyTraceMap
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    (RingedSpace.moduleDerivedPushforward f.toShHom).obj
        ((RingedSpace.ModuleDerived.InternalHom.targetFunctor X.toRingedSpace L.obj).obj
          (a.obj K).obj) ⟶
      (RingedSpace.ModuleDerived.InternalHom.targetFunctor Y.toRingedSpace
        ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L.obj)).obj K.obj := by
  -- Local concrete owners: both use the existing ambient K-flat tensor.
  letI := RingedSpace.ModuleDerived.InternalHom.monoidalClosed X.toRingedSpace
  letI := RingedSpace.ModuleDerived.InternalHom.monoidalClosed Y.toRingedSpace
  letI := RingedSpace.modulePullbackDerived.opensSiteMonoidal f.toShHom
  exact uncoheratedSheafyTraceMap f a adj L K

/-- The canonical pushforward comparison on internal Hom, using the opens-site monoidal
structure on derived pullback and its actual derived adjunction. -/
noncomputable def canonicalSheafyTraceComparison
    (L V : RingedSpace.ModuleDerived X.toRingedSpace) :
    (RingedSpace.moduleDerivedPushforward f.toShHom).obj ((ihom L).obj V) ⟶
      (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L)).obj
        ((RingedSpace.moduleDerivedPushforward f.toShHom).obj V) := by
  letI := RingedSpace.modulePullbackDerived.opensSiteMonoidal f.toShHom
  exact @InternalHom.comparison _ _ _ _ _ _
    (RingedSpace.moduleDerivedPushforward f.toShHom)
    (@CategoryTheory.Adjunction.rightAdjointLaxMonoidal _ _ _ _ _ _ _ _
      (RingedSpace.modulePullbackDerivedPushforwardAdjunction f.toShHom)
      (Functor.Monoidal.toOplaxMonoidal
        (F := RingedSpace.modulePullbackDerived f.toShHom))) L V _ _

omit [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y] in
/-- Naturality in the target of the canonical internal-Hom comparison. -/
theorem canonicalSheafyTraceComparison_naturality
    (L : RingedSpace.ModuleDerived X.toRingedSpace)
    {V V' : RingedSpace.ModuleDerived X.toRingedSpace} (g : V ⟶ V') :
    (RingedSpace.moduleDerivedPushforward f.toShHom).map ((ihom L).map g) ≫
        canonicalSheafyTraceComparison f L V' =
      canonicalSheafyTraceComparison f L V ≫
        (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L)).map
          ((RingedSpace.moduleDerivedPushforward f.toShHom).map g) := by
  letI := RingedSpace.modulePullbackDerived.opensSiteMonoidal f.toShHom
  letI := @CategoryTheory.Adjunction.rightAdjointLaxMonoidal _ _ _ _ _ _ _ _
    (RingedSpace.modulePullbackDerivedPushforwardAdjunction f.toShHom)
    (Functor.Monoidal.toOplaxMonoidal
      (F := RingedSpace.modulePullbackDerived f.toShHom))
  exact InternalHom.naturality (RingedSpace.moduleDerivedPushforward f.toShHom) L g

omit [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y] in
/-- Transport in the second internal-Hom variable is postcomposition after the canonical
comparison. This is the reusable counit computation for sheafy trace. -/
theorem canonicalSheafyTraceComparison_postcomp
    (L : RingedSpace.ModuleDerived X.toRingedSpace)
    {V V' : RingedSpace.ModuleDerived X.toRingedSpace} (g : V ⟶ V')
    {W : RingedSpace.ModuleDerived Y.toRingedSpace}
    (b : (RingedSpace.moduleDerivedPushforward f.toShHom).obj V' ⟶ W) :
    (RingedSpace.moduleDerivedPushforward f.toShHom).map ((ihom L).map g) ≫
        (canonicalSheafyTraceComparison f L V' ≫
          (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L)).map b) =
      canonicalSheafyTraceComparison f L V ≫
        (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L)).map
          ((RingedSpace.moduleDerivedPushforward f.toShHom).map g ≫ b) := by
  rw [← Category.assoc, canonicalSheafyTraceComparison_naturality,
    Category.assoc, ← Functor.map_comp]

/-- The source-facing sheafy trace: the fixed opens-site internal-Hom comparison followed
by the included counit of the specified right adjoint. There is no monoidal data parameter. -/
noncomputable def canonicalUncoheratedSheafyTraceMap
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    (RingedSpace.moduleDerivedPushforward f.toShHom).obj
        ((ihom L.obj).obj (a.obj K).obj) ⟶
      (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L.obj)).obj K.obj :=
  canonicalSheafyTraceComparison f L.obj (a.obj K).obj ≫
    (ihom ((RingedSpace.moduleDerivedPushforward f.toShHom).obj L.obj)).map
      ((pushforwardCohomologyIn.inclusionIso f).inv.app (a.obj K) ≫
        (inclusion Y).map (adj.counit.app K))

omit [CompactSpace Y] in
/-- The canonical map is the generic transport interface specialized to the fixed
opens-site monoidal implementation. -/
theorem canonicalUncoheratedSheafyTraceMap_eq
    (a : DerivedQCoh Y ⥤ DerivedQCoh X)
    (adj : pushforwardCohomologyIn f ⊣ a)
    (L : DerivedQCoh X) (K : DerivedQCoh Y) :
    canonicalUncoheratedSheafyTraceMap f a adj L K =
      @uncoheratedSheafyTraceMap X Y f inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance
        (RingedSpace.modulePullbackDerived.opensSiteMonoidal f.toShHom) a adj L K := rfl

end AlgebraicGeometry.Scheme.DerivedQCoh
