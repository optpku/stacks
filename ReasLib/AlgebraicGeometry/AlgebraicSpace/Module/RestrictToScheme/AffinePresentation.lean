module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.AffinePullbackComparison

import all ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.LocalComparison

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.BaseChange

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.AffineEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.LocalComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Tensor.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Associated.Affine
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

/-!
# Transport of a specified local presentation to a chart

The cover member in `QuasicoherentData` need not be affine.  We first restrict
its specified presentation along the supplied arrow `f : V ⟶ D.X i`.  The
result is a presentation of the actual input over `V`, with the original
indices of generators and relations.

We distinguish the module cokernel obtained by evaluation on `V` from the
sheaf cokernel of the transported relation map.  The latter is identified with
the original input by the presentation's cokernel universal property.  No
exactness of evaluation is used to identify these two different cokernels.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped TensorProduct ChangeOfRings

noncomputable section
universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}

/-- All affine charts equipped with arrows to members of both specified
quasi-coherent covers. No cover member or factorization is selected. -/
structure affinePresentationCommonChart {N : X.Modules}
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) where
  chart : affineEtaleSite X
  leftIndex : D.I
  rightIndex : E.I
  leftMap : chart.obj ⟶ D.X leftIndex
  rightMap : chart.obj ⟶ E.X rightIndex

/-- Further affine refinement retains the specified cover members and
composes their actual chart arrows. No new cover member is selected. -/
def affinePresentationCommonChart.refine {N : X.Modules}
    {D : M.QuasicoherentData} {E : N.QuasicoherentData}
    (c : affinePresentationCommonChart D E) (W : affineEtaleSite X)
    (a : W.obj ⟶ c.chart.obj) : affinePresentationCommonChart D E where
  chart := W
  leftIndex := c.leftIndex
  rightIndex := c.rightIndex
  leftMap := a ≫ c.leftMap
  rightMap := a ≫ c.rightMap

@[simp]
theorem affinePresentationCommonChart.refine_leftMap {N : X.Modules}
    {D : M.QuasicoherentData} {E : N.QuasicoherentData}
    (c : affinePresentationCommonChart D E) (W : affineEtaleSite X)
    (a : W.obj ⟶ c.chart.obj) : (c.refine W a).leftMap = a ≫ c.leftMap := rfl

@[simp]
theorem affinePresentationCommonChart.refine_rightMap {N : X.Modules}
    {D : M.QuasicoherentData} {E : N.QuasicoherentData}
    (c : affinePresentationCommonChart D E) (W : affineEtaleSite X)
    (a : W.obj ⟶ c.chart.obj) : (c.refine W a).rightMap = a ≫ c.rightMap := rfl

/-- The common affine refinement covers in the small étale topology.
The original covers need not consist of open immersions. -/
theorem affinePresentationCommonChart_coversTop {N : X.Modules}
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) :
    (smallEtaleTopology X).CoversTop
      (fun c : affinePresentationCommonChart D E ↦ c.chart.obj) := by
  intro U
  apply (smallEtaleTopology X).transitive
    ((smallEtaleTopology X).intersection_covering (D.coversTop U) (E.coversTop U))
  intro V h hh
  obtain ⟨⟨i, ⟨f⟩⟩, ⟨j, ⟨g⟩⟩⟩ := hh
  apply (smallEtaleTopology X).superset_covering _
    ((affineEtaleInclusion X).is_cover_of_isCoverDense (smallEtaleTopology X) V)
  rintro W a ⟨T, b, c, rfl⟩
  exact ⟨⟨T, i, j, c ≫ f, c ≫ g⟩, ⟨b⟩⟩

/-- Restrict the specified presentation along the supplied chart arrow. -/
def affinePresentationSlice (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) : (M.over V).Presentation := by
  letI : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.overMap.{u} (structureSheaf X) f) := by
    change PreservesColimitsOfSize.{u, u}
      (SheafOfModules.pushforward.{u} (F := Over.map f)
        (Sheaf.pushforwardOverMapIso (structureSheaf X) f).inv)
    apply SheafOfModules.ContinuousColimits.preservesColimitsOfSize_of_locallyBijective
  exact ((D.presentation i).map (SheafOfModules.overMap.{u} (structureSheaf X) f)
    (SheafOfModules.overMapUnitIso (R := structureSheaf X) f).symm).ofIsIso
      ((SheafOfModules.overFunctorMap (structureSheaf X) f).hom.app M)

@[simp]
theorem affinePresentationSlice_generators_I (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    (affinePresentationSlice D i f).generators.I = (D.presentation i).generators.I := rfl

@[simp]
theorem affinePresentationSlice_relations_I (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    (affinePresentationSlice D i f).relations.I = (D.presentation i).relations.I := rfl

/-- The transported presentation on the represented chart, using the existing
slice-to-chart comparison with the actual restriction of `M`. -/
def affinePresentationChart (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).Presentation :=
  chartPresentation M V (affinePresentationSlice D i f)

/-- The coefficient ring is the ring of the refining chart, not that of the
possibly nonaffine original cover member. -/
abbrev affinePresentationRing (V : smallEtaleSite X) : CommRingCat.{u} :=
  (commStructurePresheaf X).obj (op V)

/-- Scheme restriction followed by evaluation on the top open of the refining chart. -/
abbrev affinePresentationEvaluation (V : smallEtaleSite X) :=
  Modules.restrictToScheme V.left ⋙
    SheafOfModules.evaluation V.left.left.ringCatSheaf (op ⊤)

/-- The actual top-open chart at which scheme restriction evaluates. -/
abbrev affinePresentationTopChart (V : smallEtaleSite X) :=
  (DerivedQCoh.SchemeRestriction.ordinarySite V.left).obj ⊤

/-- Only the refining scheme, rather than the original cover member, needs
an affineness hypothesis. -/
theorem affinePresentationTopChart_isAffine (V : smallEtaleSite X)
    [IsAffine V.left.left] : IsAffine (affinePresentationTopChart V).left.left := by
  exact isAffineOpen_top V.left.left

attribute [local instance] affinePresentationTopChart_isAffine

/-- Coordinates before the canonical transport from the top-open subscheme's
ring to the ring of the whole scheme. -/
def affinePresentationFreeRawCoordinates (V : smallEtaleSite X)
    [IsAffine V.left.left] (I : Type u) :
    (affinePresentationEvaluation V).obj
        (SheafOfModules.free (R := structureSheaf (ofOver V.left)) I) ≃
      (I →₀ Γ((affinePresentationTopChart V).left.left, ⊤)) := by
  let A : affineEtaleSite (ofOver V.left) :=
    ⟨affinePresentationTopChart V, (show IsAffine (affinePresentationTopChart V).left.left from inferInstance)⟩
  exact (AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) I A).toEquiv

/-- Canonical coordinates on top-open evaluation, including the coefficient
transport from the top-open subscheme. -/
def affinePresentationFreeCoordinates (V : smallEtaleSite X)
    [IsAffine V.left.left] (I : Type u) :
    (affinePresentationEvaluation V).obj
        (SheafOfModules.free (R := structureSheaf (ofOver V.left)) I) ≃ₗ[affinePresentationRing V]
      (I →₀ affinePresentationRing V) := by
  let e := (Scheme.restrictFunctorΓ (X := V.left.left)).app (op ⊤)
  let c : Γ((affinePresentationTopChart V).left.left, ⊤) ≃ Γ(V.left.left, ⊤) :=
    { toFun := e.hom.hom
      invFun := e.inv.hom
      left_inv := fun x ↦ ConcreteCategory.congr_hom e.hom_inv_id x
      right_inv := fun x ↦ ConcreteCategory.congr_hom e.inv_hom_id x }
  let q := (affinePresentationFreeRawCoordinates V I).trans
    (Finsupp.mapRange.equiv c (map_zero e.hom.hom))
  refine { q with map_add' := ?_, map_smul' := ?_ }
  · intro x y
    apply Finsupp.ext
    intro j
    change e.hom.hom
      (AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) I
        ⟨affinePresentationTopChart V, (show IsAffine (affinePresentationTopChart V).left.left from inferInstance)⟩ (x + y) j) = _
    rw [map_add]
    change e.hom.hom (_ + _) = _
    exact map_add e.hom.hom _ _
  · intro r x
    apply Finsupp.ext
    intro j
    let A : affineEtaleSite (ofOver V.left) :=
      ⟨affinePresentationTopChart V, (show IsAffine (affinePresentationTopChart V).left.left from inferInstance)⟩
    let x' : (SheafOfModules.free (R := structureSheaf (ofOver V.left)) I).val.obj
      (op ((affineEtaleInclusion (ofOver V.left)).obj A)) := x
    let s : Γ(A.obj.left.left, ⊤) := e.inv.hom r
    let r' : Γ(V.left.left, ⊤) := r
    let n := AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) I A
    have hn := congrArg (fun z : I →₀ Γ(A.obj.left.left, ⊤) ↦ z j) (n.map_smul s x')
    change e.hom.hom (n (s • x') j) = r' * e.hom.hom (n x' j)
    calc
      _ = e.hom.hom (s * n x' j) := congrArg e.hom.hom hn
      _ = e.hom.hom s * e.hom.hom (n x' j) := map_mul e.hom.hom _ _
      _ = _ := congrArg (fun t : Γ(V.left.left, ⊤) ↦ t * e.hom.hom (n x' j))
        (ConcreteCategory.congr_hom e.inv_hom_id r')

/-- The actual native basis section has the same basis coordinate after
transporting coefficients back from the top-open subscheme. -/
theorem affinePresentationFreeCoordinates_basis (V : smallEtaleSite X)
    [IsAffine V.left.left] (I : Type u) (j : I) :
    affinePresentationFreeCoordinates V I
      ((SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) j).val
        (op (affinePresentationTopChart V))) = Finsupp.single j 1 := by
  change Finsupp.mapRange
    ((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom
    (map_zero ((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom)
    (AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) I
      ⟨affinePresentationTopChart V, (show IsAffine (affinePresentationTopChart V).left.left from inferInstance)⟩
      ((SheafOfModules.freeSection j).val (op (affinePresentationTopChart V)))) = _
  have h := AffineEtale.nativeFreeSectionsEquiv_basis (ofOver V.left) I
    ⟨affinePresentationTopChart V,
      (show IsAffine (affinePresentationTopChart V).left.left from inferInstance)⟩ j
  exact (congrArg (Finsupp.mapRange
    ((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom
    (map_zero ((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom)) h).trans
      (by simp only [Finsupp.mapRange_single, map_one])

/-- Restriction from top-open coordinates to any further affine chart uses
the actual structure-ring map, after undoing the top-open coefficient transport. -/
theorem affinePresentationFreeCoordinates_restriction (V : smallEtaleSite X)
    [IsAffine V.left.left] (I : Type u) (W : affineEtaleSite (ofOver V.left))
    (g : W.obj ⟶ affinePresentationTopChart V)
    (m : (affinePresentationEvaluation V).obj
      (SheafOfModules.free (R := structureSheaf (ofOver V.left)) I)) (j : I) :
    AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) I W
      ((SheafOfModules.free (R := structureSheaf (ofOver V.left)) I).val.map g.op m) j =
    ((structureSheaf (ofOver V.left)).obj.map g.op).hom
      (((Scheme.restrictFunctorΓ (X := V.left.left)).inv.app (op ⊤)).hom
        (affinePresentationFreeCoordinates V I m j)) := by
  let A : affineEtaleSite (ofOver V.left) :=
    ⟨affinePresentationTopChart V,
      (show IsAffine (affinePresentationTopChart V).left.left from inferInstance)⟩
  let a : W ⟶ A := ObjectProperty.homMk g
  have h := AffineEtale.nativeFreeSectionsEquiv_restriction (ofOver V.left) I a m j
  refine h.trans ?_
  apply congrArg ((structureSheaf (ofOver V.left)).obj.map g.op).hom
  exact (ConcreteCategory.congr_hom
    ((Scheme.restrictFunctorΓ (X := V.left.left)).app (op ⊤)).hom_inv_id
      (AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) I A m j)).symm

/-- The old free restriction comparison evaluates to the native basis section.
This identification does not require the refining scheme to be affine. -/
theorem affinePresentationFreeRestriction_basis (V : smallEtaleSite X)
    (I : Type u) (j : I) :
    ((freeRestrictionComparison V.left I).val.app (op ⊤)).hom
        ((SheafOfModules.freeSection j).val (op ⊤)) =
      (SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) j).val
        (op (affinePresentationTopChart V)) := by
  have h := congrArg (fun a ↦ (a.val.app (op ⊤)).hom (1 : Γ(V.left.left, ⊤)))
    (ιFree_freeRestrictionComparison V.left I j)
  change ((freeRestrictionComparison V.left I).val.app (op ⊤)).hom
      (((SheafOfModules.ιFree (R := V.left.left.ringCatSheaf) j).val.app (op ⊤)).hom
        (1 : Γ(V.left.left, ⊤))) =
    ((SheafOfModules.ιFree (R := structureSheaf (ofOver V.left)) j).val.app
      (op (affinePresentationTopChart V))).hom
        (((unitMap V.left).val.app (op ⊤)).hom (1 : Γ(V.left.left, ⊤))) at h
  change ((freeRestrictionComparison V.left I).val.app (op ⊤)).hom
      (((SheafOfModules.ιFree (R := V.left.left.ringCatSheaf) j).val.app (op ⊤)).hom
        (1 : Γ(V.left.left, ⊤))) =
    ((SheafOfModules.ιFree (R := structureSheaf (ofOver V.left)) j).val.app
      (op (affinePresentationTopChart V))).hom
      (1 : Γ((affinePresentationTopChart V).left.left, ⊤))
  rw [h]
  apply congrArg ((SheafOfModules.ιFree (R := structureSheaf (ofOver V.left)) j).val.app
    (op (affinePresentationTopChart V))).hom
  change ((toPresentationStructureMap (ofOver V.left)).hom.app _).hom
    (((SmallEtale.openChartStructureMap (tautologicalChart V.left)).hom.app (op ⊤)).hom
      (1 : Γ(V.left.left, ⊤))) = 1
  simp only [map_one]

/-- The generator used by the original module cokernel has the same standard
basis coordinates as the native generator. -/
theorem affinePresentationFreeRestriction_coordinates (V : smallEtaleSite X)
    [IsAffine V.left.left] (I : Type u) (j : I) :
    affinePresentationFreeCoordinates V I
      (((freeRestrictionComparison V.left I).val.app (op ⊤)).hom
        ((SheafOfModules.freeSection j).val (op ⊤))) = Finsupp.single j 1 := by
  rw [affinePresentationFreeRestriction_basis]
  exact affinePresentationFreeCoordinates_basis V I j

/-- The relation module map of the presentation after its actual transport to `V`. -/
def affinePresentationRelation (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :=
  (affinePresentationEvaluation V).map (affinePresentationChart D i f).relationMap

/-- The coordinates of the relation map are its actual columns, indexed by
the relations of the supplied presentation. -/
theorem affinePresentationRelation_rawCoordinates (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i)
    (m : (affinePresentationEvaluation V).obj
      (SheafOfModules.free (R := structureSheaf (ofOver V.left))
        (affinePresentationChart D i f).relations.I)) :
    affinePresentationFreeRawCoordinates V _ (affinePresentationRelation D i f m) =
      (affinePresentationFreeRawCoordinates V _ m).sum (fun k r ↦ r •
        affinePresentationFreeRawCoordinates V _
          ((affinePresentationRelation D i f)
            ((SheafOfModules.freeSection
              (R := structureSheaf (ofOver V.left)) k).val
                (op (affinePresentationTopChart V))))) := by
  exact AffineEtale.nativeFreeSectionsEquiv_relation (ofOver V.left)
    (affinePresentationChart D i f).relationMap
    ⟨affinePresentationTopChart V, (show IsAffine (affinePresentationTopChart V).left.left from inferInstance)⟩ m

set_option maxHeartbeats 800000 in
/-- In top-open coordinates the evaluated relation is exactly the matrix
whose columns are the values of the transported relation map on the native
basis. In particular no replacement presentation or relation map is chosen. -/
theorem affinePresentationRelation_coordinates (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i)
    (m : (affinePresentationEvaluation V).obj
      (SheafOfModules.free (R := structureSheaf (ofOver V.left))
        (affinePresentationChart D i f).relations.I)) :
    affinePresentationFreeCoordinates V _ (affinePresentationRelation D i f m) =
      (affinePresentationFreeCoordinates V _ m).sum (fun k r ↦ r •
        affinePresentationFreeCoordinates V _
          ((affinePresentationRelation D i f)
            ((SheafOfModules.freeSection
              (R := structureSheaf (ofOver V.left)) k).val
                (op (affinePresentationTopChart V))))) := by
  let eK := affinePresentationFreeCoordinates V (affinePresentationChart D i f).relations.I
  let eI := affinePresentationFreeCoordinates V (affinePresentationChart D i f).generators.I
  let L := (eI.toLinearMap.comp (affinePresentationRelation D i f).hom).comp
    eK.symm.toLinearMap
  have hb (k : (affinePresentationChart D i f).relations.I) :
      eK.symm (Finsupp.single k 1) =
        (SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) k).val
          (op (affinePresentationTopChart V)) := by
    apply eK.injective
    exact (eK.apply_symm_apply _).trans
      (affinePresentationFreeCoordinates_basis V _ k).symm
  have h := congrArg (fun l ↦ l (eK m))
    ((Finsupp.lift _ (affinePresentationRing V) _).apply_symm_apply L)
  have hL (k : (affinePresentationChart D i f).relations.I) :
      L (Finsupp.single k 1) = eI ((affinePresentationRelation D i f)
        ((SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) k).val
          (op (affinePresentationTopChart V)))) := by
    change eI ((affinePresentationRelation D i f) (eK.symm (Finsupp.single k 1))) = _
    rw [hb]
  calc
    _ = L (eK m) := by
      change eI ((affinePresentationRelation D i f).hom m) =
        eI ((affinePresentationRelation D i f).hom (eK.symm (eK m)))
      rw [eK.symm_apply_apply]
    _ = (eK m).sum (fun k r ↦ r • L (Finsupp.single k 1)) := by
      simpa only [Finsupp.lift_apply, Finsupp.lift_symm_apply] using h.symm
    _ = _ := by
      simp only [hL]
      rfl

/-- Reconstruct an ordinary module on an affine refining chart, using exactly
tilde, pullback by that chart's `isoSpec`, and the existing extension. -/
def affinePresentationReconstruction (V : smallEtaleSite X) [IsAffine V.left.left] :
    ModuleCat (affinePresentationRing V) ⥤ (ofOver V.left).Modules :=
  tilde.functor (affinePresentationRing V) ⋙
    Scheme.Modules.pullback V.left.left.isoSpec.hom ⋙ extension V.left

/-- The free ordinary module reconstructs to the native free sheaf. All
comparisons here are the existing canonical coproduct comparisons. -/
def affinePresentationReconstructionFreeIso (V : smallEtaleSite X)
    [IsAffine V.left.left] (I : Type u) :
    (affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V)) ≅
      SheafOfModules.free (R := structureSheaf (ofOver V.left)) I := by
  let R := affinePresentationRing V
  let F := Scheme.Modules.restrictFunctor V.left.left.isoSpec.hom
  letI : F.IsLeftAdjoint :=
    (Scheme.Modules.restrictEquivalence V.left.left.isoSpec).symm.toAdjunction.isLeftAdjoint
  let a := ((Scheme.Modules.restrictFunctorIsoPullback V.left.left.isoSpec.hom).app
    ((tilde.functor R).obj (ModuleCat.of R (I →₀ R)))).symm
  let b := F.mapIso (tildeFinsupp (R := R) I)
  let c := (SheafOfModules.mapFreeIso F I
    (Scheme.Modules.restrictUnitIso V.left.left.isoSpec.hom).symm).symm
  exact (extension V.left).mapIso (a ≪≫ b ≪≫ c) ≪≫ extensionFreeIso V.left I

/-- Reconstruct the actual evaluated free object, using its top-open
coordinates rather than choosing a free module of an unrelated rank. -/
def affinePresentationFreeIso (V : smallEtaleSite X) [IsAffine V.left.left] (I : Type u) :
    (affinePresentationReconstruction V).obj ((affinePresentationEvaluation V).obj
        (SheafOfModules.free (R := structureSheaf (ofOver V.left)) I)) ≅
      SheafOfModules.free (R := structureSheaf (ofOver V.left)) I :=
  (affinePresentationReconstruction V).mapIso
    (affinePresentationFreeCoordinates V I).toModuleIso ≪≫
      affinePresentationReconstructionFreeIso V I

section ReconstructionCoordinates

open DerivedQCoh.SchemeRestriction

/-- Tilde carries the standard inclusion of a summand to the same free-sheaf inclusion. -/
theorem affinePresentationTilde_lsingle (R : CommRingCat.{u}) (I : Type u) (j : I) :
    (tilde.functor R).map (ModuleCat.ofHom (Finsupp.lsingle j)) ≫
      (tildeFinsupp (R := R) I).hom =
    (tildeSelf (R := R)).hom ≫ SheafOfModules.ιFree j := by
  let H := isColimitOfPreserves (tilde.functor R)
    (ModuleCat.finsuppCoconeIsColimit R R I)
  let e : (Discrete.functor fun (_ : I) ↦ ModuleCat.of R R) ⋙ tilde.functor R ≅
      Discrete.functor fun _ ↦ SheafOfModules.unit (Spec R).ringCatSheaf :=
    Discrete.natIso (fun _ ↦ tildeSelf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeHomEquiv e.symm _).symm H)
    (coproductIsCoproduct _) (Discrete.mk j)
  change (tildeSelf (R := R)).inv ≫
    (tilde.functor R).map (ModuleCat.ofHom (Finsupp.lsingle j)) ≫
      (tildeFinsupp (R := R) I).hom = SheafOfModules.ιFree j at h
  apply (cancel_epi (tildeSelf (R := R)).inv).mp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

/-- The regular coefficient module, reconstructed by the same tilde, pullback and extension. -/
def affinePresentationCoefficientIso (V : smallEtaleSite X) [IsAffine V.left.left] :
    (affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (affinePresentationRing V)) ≅
      SheafOfModules.unit (structureSheaf (ofOver V.left)) :=
  (extension V.left).mapIso
    (((Scheme.Modules.restrictFunctorIsoPullback V.left.left.isoSpec.hom).app
      (tilde (ModuleCat.of (affinePresentationRing V) (affinePresentationRing V)))).symm ≪≫
      (Scheme.Modules.restrictFunctor V.left.left.isoSpec.hom).mapIso tildeSelf ≪≫
      Scheme.Modules.restrictUnitIso V.left.left.isoSpec.hom) ≪≫
    epsilonStarUnitIso V.left

/-- Normalize the specified reconstruction comparison on actual tilde basis maps. -/
theorem affinePresentationReconstructionFreeIso_lsingle (V : smallEtaleSite X) [IsAffine V.left.left] (I : Type u) (j : I) :
    (affinePresentationReconstruction V).map
        (ModuleCat.ofHom (Finsupp.lsingle j)) ≫
      (affinePresentationReconstructionFreeIso V I).hom =
    (affinePresentationCoefficientIso V).hom ≫ SheafOfModules.ιFree j := by
  let R := affinePresentationRing V
  let F := Scheme.Modules.restrictFunctor V.left.left.isoSpec.hom
  let P := Scheme.Modules.pullback V.left.left.isoSpec.hom
  let E := extension V.left
  letI : F.IsLeftAdjoint :=
    (Scheme.Modules.restrictEquivalence V.left.left.isoSpec).symm.toAdjunction.isLeftAdjoint
  let a := (Scheme.Modules.restrictFunctorIsoPullback V.left.left.isoSpec.hom).symm
  let t := (tilde.functor R).map
    (ModuleCat.ofHom (Finsupp.lsingle j : R →ₗ[R] (I →₀ R)))
  have ht : t ≫ (tildeFinsupp (R := R) I).hom =
      (tildeSelf (R := R)).hom ≫ SheafOfModules.ιFree j := by
    exact affinePresentationTilde_lsingle R I j
  have h : P.map t ≫ a.hom.app _ ≫ F.map (tildeFinsupp (R := R) I).hom ≫
        (SheafOfModules.mapFreeIso F I
          (Scheme.Modules.restrictUnitIso V.left.left.isoSpec.hom).symm).inv =
      (a.hom.app _ ≫ F.map (tildeSelf (R := R)).hom ≫
        (Scheme.Modules.restrictUnitIso V.left.left.isoSpec.hom).hom) ≫
          SheafOfModules.ιFree j := by
    rw [a.hom.naturality_assoc, ← F.map_comp_assoc, ht]
    simp only [Functor.map_comp, Category.assoc]
    exact congrArg (fun q ↦ a.hom.app _ ≫ F.map (tildeSelf (R := R)).hom ≫ q)
      (SheafOfModules.map_ιFree_mapFreeIso_inv F I
        (Scheme.Modules.restrictUnitIso V.left.left.isoSpec.hom).symm j)
  change E.map (P.map t) ≫
    E.map (a.hom.app _ ≫ F.map (tildeFinsupp (R := R) I).hom ≫
      (SheafOfModules.mapFreeIso F I
        (Scheme.Modules.restrictUnitIso V.left.left.isoSpec.hom).symm).inv) ≫
      (extensionFreeIso V.left I).hom = _
  rw [← E.map_comp_assoc, h]
  simp only [Functor.map_comp, Category.assoc]
  erw [extension_map_ιFree_extensionFreeIso_hom V.left j]
  simp only [affinePresentationCoefficientIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.map_comp, Category.assoc, epsilonStarUnitIso_hom]
  rfl



/-- The standard basis map into the actual evaluated free object, in its fixed coordinates. -/
def affinePresentationFreeBasisMap (V : smallEtaleSite X) [IsAffine V.left.left]
    (I : Type u) (j : I) :
    ModuleCat.of (affinePresentationRing V) (affinePresentationRing V) ⟶
      (affinePresentationEvaluation V).obj
        (SheafOfModules.free (R := structureSheaf (ofOver V.left)) I) :=
  ModuleCat.ofHom (Finsupp.lsingle j) ≫
    (affinePresentationFreeCoordinates V I).toModuleIso.inv

/-- The evaluated basis map is the usual single-summand inclusion in coordinates. -/
theorem affinePresentationFreeBasisMap_coordinates (V : smallEtaleSite X) [IsAffine V.left.left]
    (I : Type u) (j : I) :
    affinePresentationFreeBasisMap V I j ≫ (affinePresentationFreeCoordinates V I).toModuleIso.hom =
      ModuleCat.ofHom (Finsupp.lsingle j) := by
  rw [affinePresentationFreeBasisMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The specified free comparison carries each reconstructed basis map to its native inclusion. -/
theorem affinePresentationFreeIso_lsingle (V : smallEtaleSite X) [IsAffine V.left.left]
    (I : Type u) (j : I) :
    (affinePresentationReconstruction V).map (affinePresentationFreeBasisMap V I j) ≫
        (affinePresentationFreeIso V I).hom =
      (affinePresentationCoefficientIso V).hom ≫ SheafOfModules.ιFree j := by
  change (affinePresentationReconstruction V).map (affinePresentationFreeBasisMap V I j) ≫
    (affinePresentationReconstruction V).map
      (affinePresentationFreeCoordinates V I).toModuleIso.hom ≫
        (affinePresentationReconstructionFreeIso V I).hom = _
  rw [← Functor.map_comp_assoc, affinePresentationFreeBasisMap_coordinates]
  exact affinePresentationReconstructionFreeIso_lsingle V I j

/-- The reconstructed standard basis section, using the coefficient comparison and the basis map. -/
def affinePresentationFreeBasisSection (V : smallEtaleSite X) [IsAffine V.left.left]
    (I : Type u) (j : I) :
    ((affinePresentationReconstruction V).obj ((affinePresentationEvaluation V).obj
      (SheafOfModules.free (R := structureSheaf (ofOver V.left)) I))).sections :=
  SheafOfModules.unitHomEquiv _
    ((affinePresentationCoefficientIso V).inv ≫ (affinePresentationReconstruction V).map (affinePresentationFreeBasisMap V I j))

/-- The specified comparison sends the reconstructed standard basis to the native free basis. -/
theorem affinePresentationFreeIso_basis (V : smallEtaleSite X) [IsAffine V.left.left]
    (I : Type u) (j : I) :
    SheafOfModules.sectionsMap (affinePresentationFreeIso V I).hom
        (affinePresentationFreeBasisSection V I j) =
      SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) j := by
  change SheafOfModules.unitHomEquiv _
    (((affinePresentationCoefficientIso V).inv ≫
      (affinePresentationReconstruction V).map (affinePresentationFreeBasisMap V I j)) ≫
        (affinePresentationFreeIso V I).hom) = _
  rw [Category.assoc, affinePresentationFreeIso_lsingle, Iso.inv_hom_id_assoc]
  rfl


/-- Tilde transported along the affine chart is left adjoint to its actual global sections. -/
def affinePresentationSchemeReconstructionAdjunction (T : Scheme.{u}) [IsAffine T] :
    (tilde.functor (Γ(T, ⊤)) ⋙
      Scheme.Modules.pullback T.isoSpec.hom) ⊣
        Scheme.Modules.toRingedSpace T ⋙
          T.toRingedSpace.moduleGlobalSectionsFunctor :=
  ((((tilde.adjunction (R := Γ(T, ⊤))).comp
    (Scheme.Modules.restrictEquivalence T.isoSpec).symm.toAdjunction).ofNatIsoRight
      (Scheme.Modules.affineGlobalSectionsIso T)).ofNatIsoLeft
        (Functor.isoWhiskerLeft (tilde.functor (Γ(T, ⊤)))
          (Scheme.Modules.restrictFunctorIsoPullback T.isoSpec.hom)))

/-- The specified reconstruction is left adjoint to top-open evaluation on the native site. -/
def affinePresentationReconstructionAdjunction (V : smallEtaleSite X) [IsAffine V.left.left] :
    affinePresentationReconstruction V ⊣ affinePresentationEvaluation V :=
  (affinePresentationSchemeReconstructionAdjunction V.left.left).comp (extensionAdjunction V.left)

/-! ### The forward tensor comparison

The comparison below is deliberately defined from the unit of the already specified
reconstruction adjunction.  Thus its source is the ordinary module tensor product over the
chart ring, while its target is the evaluated sheaf tensor product.  In particular, no inverse
or tensor-preservation assertion is hidden in this interface.
-/

/-- The sectionwise pairing induced by the reconstruction units and the pure-tensor section map. -/
def affinePresentationReconstructionTensorPairing
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat.{u} (affinePresentationRing V)) :
    P →ₗ[affinePresentationRing V] Q →ₗ[affinePresentationRing V]
      ((affinePresentationEvaluation V).obj
        ((affinePresentationReconstruction V).obj P ⊗
          (affinePresentationReconstruction V).obj Q)) := by
  let EP := (restrictToScheme V.left).obj ((affinePresentationReconstruction V).obj P)
  let EQ := (restrictToScheme V.left).obj ((affinePresentationReconstruction V).obj Q)
  let ET := (restrictToScheme V.left).obj
    ((affinePresentationReconstruction V).obj P ⊗
      (affinePresentationReconstruction V).obj Q)
  let U := (op ⊤ : V.left.left.Opensᵒᵖ)
  let b : EP.val.obj U →ₗ[affinePresentationRing V]
      EQ.val.obj U →ₗ[affinePresentationRing V] ET.val.obj U :=
    (restrictTensorBilinear
    ((affinePresentationReconstruction V).obj P)
    ((affinePresentationReconstruction V).obj Q)).app U
  let ηP : P →ₗ[affinePresentationRing V] EP.val.obj U :=
    ((affinePresentationReconstructionAdjunction V).unit.app P).hom
  let ηQ : Q →ₗ[affinePresentationRing V] EQ.val.obj U :=
    ((affinePresentationReconstructionAdjunction V).unit.app Q).hom
  exact {
    toFun := fun p ↦ (b (ηP p)).comp ηQ
    map_add' := by
      intro p p'
      ext q
      simp [b, map_add]
    map_smul' := by
      intro r p
      ext q
      simp [b, map_smul] }

/-- The ordinary module morphism represented by the forward tensor pairing.

The source is written with the underlying `TensorProduct` explicitly.  This prevents Lean from
confusing the ordinary module tensor with the sheaf tensor object when elaborating `ofHom`. -/
noncomputable def affinePresentationReconstructionTensorSections
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat.{u} (affinePresentationRing V)) :
    ModuleCat.of (affinePresentationRing V)
        (TensorProduct (affinePresentationRing V) P Q) ⟶
      (affinePresentationEvaluation V).obj
        ((affinePresentationReconstruction V).obj P ⊗
          (affinePresentationReconstruction V).obj Q) := by
  let b := affinePresentationReconstructionTensorPairing V P Q
  let f : TensorProduct (affinePresentationRing V) P Q →ₗ[affinePresentationRing V]
      ((affinePresentationEvaluation V).obj
        ((affinePresentationReconstruction V).obj P ⊗
          (affinePresentationReconstruction V).obj Q)) :=
    TensorProduct.lift b
  exact ModuleCat.ofHom (R := affinePresentationRing V)
    (X := ModuleCat.of (affinePresentationRing V)
      (TensorProduct (affinePresentationRing V) P Q))
    (Y := (affinePresentationEvaluation V).obj
      ((affinePresentationReconstruction V).obj P ⊗
        (affinePresentationReconstruction V).obj Q)) f

/-- The forward reconstruction tensor map, transposed from the explicit section map. -/
noncomputable def affinePresentationReconstructionTensorMap
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat.{u} (affinePresentationRing V)) :
    (affinePresentationReconstruction V).obj (P ⊗ Q) ⟶
      (affinePresentationReconstruction V).obj P ⊗
        (affinePresentationReconstruction V).obj Q :=
  ((affinePresentationReconstructionAdjunction V).homEquiv _ _).symm
    (affinePresentationReconstructionTensorSections V P Q)

@[simp]
theorem affinePresentationReconstructionTensorMap_transpose
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat.{u} (affinePresentationRing V)) :
    (affinePresentationReconstructionAdjunction V).homEquiv _ _
        (affinePresentationReconstructionTensorMap V P Q) =
      affinePresentationReconstructionTensorSections V P Q := by
  exact ((affinePresentationReconstructionAdjunction V).homEquiv _ _).apply_symm_apply _

@[simp]
theorem affinePresentationReconstructionTensorSections_tmul
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat.{u} (affinePresentationRing V))
    (p : P) (q : Q) :
    (affinePresentationReconstructionTensorSections V P Q).hom
        (p ⊗ₜ[affinePresentationRing V] q) =
      affinePresentationReconstructionTensorPairing V P Q p q := by
  simp [affinePresentationReconstructionTensorSections]

@[simp]
theorem affinePresentationReconstructionTensorMap_relation_left
    (V : smallEtaleSite X) [IsAffine V.left.left]
    {K P Q : ModuleCat.{u} (affinePresentationRing V)}
    (r : K ⟶ P) (k : K) (q : Q) :
    affinePresentationReconstructionTensorSections V (cokernel r) Q
        ((cokernel.π r).hom (r.hom k) ⊗ₜ[affinePresentationRing V] q) = 0 := by
  simp

@[simp]
theorem affinePresentationReconstructionTensorMap_relation_right
    (V : smallEtaleSite X) [IsAffine V.left.left]
    {P K Q : ModuleCat.{u} (affinePresentationRing V)}
    (r : K ⟶ Q) (p : P) (k : K) :
    affinePresentationReconstructionTensorSections V P (cokernel r)
        (p ⊗ₜ[affinePresentationRing V] (cokernel.π r).hom (r.hom k)) = 0 := by
  simp


/-- The tilde unit on the regular module preserves the coefficient one. -/
theorem affinePresentationTilde_one (R : CommRingCat.{u}) (U : (Spec R).Opens) :
    (tilde.toOpen (ModuleCat.of R R) U).hom 1 = (1 : Γ(Spec R, U)) := by
  change StructureSheaf.const (1 : R) (1 : R) U (by simp) = 1
  exact StructureSheaf.const_one U


private theorem affinePresentationSpecMap_apply {R : CommRingCat.{u}}
    {F G : (Spec R).Modules} (g : F ⟶ G) (x : (moduleSpecΓFunctor (R := R)).obj F) :
    (moduleSpecΓFunctor.map g) x = (g.app ⊤) x := rfl

private theorem affinePresentationRestrictMap_app {Y Z : Scheme.{u}}
    (f : Y ⟶ Z) [AlgebraicGeometry.IsOpenImmersion f]
    {F G : Z.Modules} (g : F ⟶ G) (U : Y.Opens) :
    ((Scheme.Modules.restrictFunctor f).map g).app U = g.app (f ''ᵁ U) := rfl

private theorem affinePresentationRestrictUnit_one {Y Z : Scheme.{u}}
    (f : Y ⟶ Z) [AlgebraicGeometry.IsOpenImmersion f] (U : Y.Opens) :
    ((Scheme.Modules.restrictUnitIso f).hom.app U) (1 : Γ(Z, f ''ᵁ U)) =
      (1 : Γ(Y, U)) := by
  change (f.appIso U).hom.hom 1 = 1
  exact map_one _

set_option maxHeartbeats 800000 in
/-- The coefficient comparison is normalized by the transported tilde adjunction. -/
theorem affinePresentationSchemeCoefficient_transpose (T : Scheme.{u}) [IsAffine T] :
    (affinePresentationSchemeReconstructionAdjunction T).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback T.isoSpec.hom).inv.app
          (tilde (ModuleCat.of (Γ(T, ⊤)) (Γ(T, ⊤)))) ≫
        (Scheme.Modules.restrictFunctor T.isoSpec.hom).map
          (tildeSelf (R := Γ(T, ⊤))).hom ≫
        (Scheme.Modules.restrictUnitIso T.isoSpec.hom).hom) =
      𝟙 (ModuleCat.of (Γ(T, ⊤)) (Γ(T, ⊤))) := by
  rw [affinePresentationSchemeReconstructionAdjunction, Adjunction.homEquiv_ofNatIsoLeft_apply]
  simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  erw [Iso.hom_inv_id_app_assoc]
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  change (tilde.adjunction (R := Γ(T, ⊤))).homEquiv _ _
      (((Scheme.Modules.restrictEquivalence T.isoSpec).symm.toAdjunction).homEquiv _ _
        ((Scheme.Modules.restrictFunctor T.isoSpec.hom).map
          (tildeSelf (R := Γ(T, ⊤))).hom ≫
          (Scheme.Modules.restrictUnitIso T.isoSpec.hom).hom)) ≫
        (Scheme.Modules.affineGlobalSectionsIso T).hom.app
          (SheafOfModules.unit T.ringCatSheaf) = _
  rw [Adjunction.homEquiv_unit]
  rw [Adjunction.homEquiv_unit]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [tilde.adjunction, tilde.toTildeΓNatIso, CategoryTheory.Equivalence.toAdjunction,
    Scheme.Modules.restrictEquivalence, Scheme.Modules.affineGlobalSectionsIso,
    tildeSelf, tilde.isoTop]
  erw [affinePresentationTilde_one (Γ(T, ⊤)) ⊤]
  dsimp only [CategoryTheory.Equivalence.symm, CategoryTheory.Equivalence.mk,
    CategoryTheory.Equivalence.counitInv]
  simp [affinePresentationSpecMap_apply, affinePresentationRestrictMap_app,
    Scheme.Modules.restrictAppIso]
  have hid :
      (moduleSpecΓFunctor.map
        (Scheme.Modules.restrictFunctorId.inv.app
          ((tilde.functor Γ(T, ⊤)).obj (ModuleCat.of Γ(T, ⊤) Γ(T, ⊤)))))
          (1 : Γ(Spec Γ(T, ⊤), ⊤)) =
        (1 : Γ(Spec Γ(T, ⊤), (𝟙 (Spec Γ(T, ⊤))) ''ᵁ ⊤)) := by
    calc
      _ = ((Scheme.Modules.restrictFunctorId.inv.app
          ((tilde.functor Γ(T, ⊤)).obj (ModuleCat.of Γ(T, ⊤) Γ(T, ⊤)))).app ⊤)
            (1 : Γ(Spec Γ(T, ⊤), ⊤)) := affinePresentationSpecMap_apply _ _
      _ = _ := by
        rw [Scheme.Modules.restrictFunctorId_inv_app_app]
        change ((Spec Γ(T, ⊤)).presheaf.map _).hom 1 = 1
        exact map_one _
  erw [hid]
  have hm {U W : (Spec Γ(T, ⊤)).Opensᵒᵖ} (g : U ⟶ W) :
      (((tilde.functor Γ(T, ⊤)).obj (ModuleCat.of Γ(T, ⊤) Γ(T, ⊤))).presheaf.map g)
          (1 : Γ(Spec Γ(T, ⊤), U.unop)) = (1 : Γ(Spec Γ(T, ⊤), W.unop)) := by
    change ((Spec Γ(T, ⊤)).presheaf.map g).hom 1 = 1
    exact map_one _
  erw [hm]
  erw [affinePresentationRestrictUnit_one T.isoSpec.hom (T.isoSpec.inv ''ᵁ ⊤)]
  change (T.presheaf.map _).hom 1 = 1
  exact map_one _
  exact 𝟙 _



/-- The extended coefficient comparison transposes to the original coefficient restriction map. -/
theorem affinePresentationCoefficientIso_transpose (V : smallEtaleSite X) [IsAffine V.left.left] :
    (affinePresentationReconstructionAdjunction V).homEquiv _ _ (affinePresentationCoefficientIso V).hom =
      (SheafOfModules.evaluation V.left.left.ringCatSheaf (op ⊤)).map (unitMap V.left) := by
  have he : (extensionAdjunction V.left).homEquiv _ _ (epsilonStarUnitHom V.left) =
      unitMap V.left := by
    have ht := epsilonStarUnitHom_transpose V.left
    rw [adjunction, Adjunction.comp_homEquiv] at ht
    change (𝟙 _) ≫ (extensionAdjunction V.left).homEquiv _ _
      (epsilonStarUnitHom V.left) = _ at ht
    simpa only [Category.id_comp, Scheme.Modules.toRingedSpace_map] using ht
  rw [affinePresentationReconstructionAdjunction, Adjunction.comp_homEquiv]
  change (affinePresentationSchemeReconstructionAdjunction V.left.left).homEquiv _ _
    ((extensionAdjunction V.left).homEquiv _ _
      ((extension V.left).map _ ≫ epsilonStarUnitHom V.left)) = _
  rw [Adjunction.homEquiv_naturality_left, he, Adjunction.homEquiv_naturality_right]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  erw [affinePresentationSchemeCoefficient_transpose V.left.left, Category.id_comp]
  rfl


/-- The reconstructed free comparison transposes to the inverse of the actual top-open coordinates. -/
theorem affinePresentationReconstructionFreeIso_transpose (V : smallEtaleSite X) [IsAffine V.left.left]
    (I : Type u) :
    (affinePresentationReconstructionAdjunction V).homEquiv _ _ (affinePresentationReconstructionFreeIso V I).hom =
      (affinePresentationFreeCoordinates V I).toModuleIso.inv := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  let e := affinePresentationFreeCoordinates V I
  have hb : e.symm (Finsupp.single j 1) =
      (SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) j).val
        (op (affinePresentationTopChart V)) := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (affinePresentationFreeCoordinates_basis V I j).symm
  change ((affinePresentationReconstructionAdjunction V).homEquiv _ _
    (affinePresentationReconstructionFreeIso V I).hom) (Finsupp.single j 1) =
      e.symm (Finsupp.single j 1)
  rw [hb]
  have h := congrArg (fun g ↦ ((affinePresentationReconstructionAdjunction V).homEquiv _ _ g)
      (1 : affinePresentationRing V)) (affinePresentationReconstructionFreeIso_lsingle V I j)
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    affinePresentationCoefficientIso_transpose] at h
  change ((affinePresentationReconstructionAdjunction V).homEquiv _ _
      (affinePresentationReconstructionFreeIso V I).hom) (Finsupp.single j 1) =
    ((SheafOfModules.ιFree (R := structureSheaf (ofOver V.left)) j).val.app
      (op (affinePresentationTopChart V))).hom
        (((unitMap V.left).val.app (op ⊤)).hom (1 : affinePresentationRing V)) at h
  have h1 : ((unitMap V.left).val.app (op ⊤)).hom (1 : affinePresentationRing V) =
      (1 : Γ((affinePresentationTopChart V).left.left, ⊤)) := by
    change ((toPresentationStructureMap (ofOver V.left)).hom.app _).hom
      (((SmallEtale.openChartStructureMap (tautologicalChart V.left)).hom.app (op ⊤)).hom
        (1 : Γ(V.left.left, ⊤))) = 1
    simp only [map_one]
  rw [h1] at h
  exact h

/-- The specified evaluated-free comparison is the counit of the reconstruction adjunction. -/
theorem affinePresentationFreeIso_transpose (V : smallEtaleSite X) [IsAffine V.left.left]
    (I : Type u) :
    (affinePresentationReconstructionAdjunction V).homEquiv _ _ (affinePresentationFreeIso V I).hom = 𝟙 _ := by
  change (affinePresentationReconstructionAdjunction V).homEquiv _ _
    ((affinePresentationReconstruction V).map
      (affinePresentationFreeCoordinates V I).toModuleIso.hom ≫
        (affinePresentationReconstructionFreeIso V I).hom) = _
  rw [Adjunction.homEquiv_naturality_left, affinePresentationReconstructionFreeIso_transpose]
  exact (affinePresentationFreeCoordinates V I).toModuleIso.hom_inv_id

/-- The specified free comparisons commute with every actual morphism between the native free objects. -/
theorem affinePresentationFreeIso_naturality (V : smallEtaleSite X) [IsAffine V.left.left]
    {I K : Type u}
    (a : SheafOfModules.free (R := structureSheaf (ofOver V.left)) K ⟶
      SheafOfModules.free (R := structureSheaf (ofOver V.left)) I) :
    (affinePresentationReconstruction V).map ((affinePresentationEvaluation V).map a) ≫
        (affinePresentationFreeIso V I).hom =
      (affinePresentationFreeIso V K).hom ≫ a := by
  apply ((affinePresentationReconstructionAdjunction V).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    affinePresentationFreeIso_transpose, affinePresentationFreeIso_transpose, Category.comp_id, Category.id_comp]


/-- The square uses the original transported relation map on the native site. -/
@[reassoc]
theorem affinePresentationFreeIso_relation (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    (affinePresentationReconstruction V).map (affinePresentationRelation D i f) ≫
        (affinePresentationFreeIso V (affinePresentationChart D i f).generators.I).hom =
      (affinePresentationFreeIso V (affinePresentationChart D i f).relations.I).hom ≫
        (affinePresentationChart D i f).relationMap :=
  affinePresentationFreeIso_naturality V (affinePresentationChart D i f).relationMap

end ReconstructionCoordinates

/-- Generator coordinates keep the indices of the supplied presentation. -/
abbrev affinePresentationGeneratorsEquiv (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :=
  affinePresentationFreeCoordinates V (affinePresentationChart D i f).generators.I

/-- Relation coordinates keep the indices of the supplied presentation. -/
abbrev affinePresentationRelationsEquiv (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :=
  affinePresentationFreeCoordinates V (affinePresentationChart D i f).relations.I

/-- The actual evaluated relation in the two specified free coordinates. -/
def affinePresentationMatrix (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    ((D.presentation i).relations.I →₀ affinePresentationRing V) →ₗ[affinePresentationRing V]
      ((D.presentation i).generators.I →₀ affinePresentationRing V) :=
  ((affinePresentationGeneratorsEquiv D i f).toLinearMap.comp
    (affinePresentationRelation D i f).hom).comp
      (affinePresentationRelationsEquiv D i f).symm.toLinearMap

set_option maxHeartbeats 800000 in
/-- Coordinate conjugation identifies the matrix with the actual relation. -/
@[simp]
theorem affinePresentationMatrix_apply_coordinates (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    (m : (affinePresentationEvaluation V).obj
      (SheafOfModules.free (R := structureSheaf (ofOver V.left))
        (affinePresentationChart D i f).relations.I)) :
    affinePresentationMatrix D i f (affinePresentationRelationsEquiv D i f m) =
      affinePresentationGeneratorsEquiv D i f (affinePresentationRelation D i f m) := by
  change affinePresentationGeneratorsEquiv D i f
    ((affinePresentationRelation D i f).hom
      ((affinePresentationRelationsEquiv D i f).symm
        (affinePresentationRelationsEquiv D i f m))) =
    affinePresentationGeneratorsEquiv D i f ((affinePresentationRelation D i f).hom m)
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 800000 in
/-- Every matrix column is the evaluated transported relation on the
corresponding native basis section. -/
theorem affinePresentationMatrix_single (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    (k : (D.presentation i).relations.I) :
    affinePresentationMatrix D i f (Finsupp.single k 1) =
      affinePresentationGeneratorsEquiv D i f
        ((affinePresentationRelation D i f)
          ((SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) k).val
            (op (affinePresentationTopChart V)))) := by
  rw [← affinePresentationFreeCoordinates_basis V _ k]
  exact affinePresentationMatrix_apply_coordinates D i f _

/-- The module cokernel of the relations on `V`.  This construction does not
assert right exactness of the evaluation functor. -/
def affinePresentationModule (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) : ModuleCat (affinePresentationRing V) :=
  cokernel (affinePresentationRelation D i f)

/-- The transported presentation gives the canonical map to actual input sections. -/
def affinePresentationToSections (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    affinePresentationModule D i f ⟶ (affinePresentationEvaluation V).obj
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) :=
  cokernel.desc (affinePresentationRelation D i f)
    ((affinePresentationEvaluation V).map (affinePresentationChart D i f).generators.π)
    (by
      rw [affinePresentationRelation, ← Functor.map_comp,
        SheafOfModules.Presentation.relationMap_comp_generators]
      rfl)

@[reassoc (attr := simp)]
theorem affinePresentationToSections_π (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    cokernel.π (affinePresentationRelation D i f) ≫ affinePresentationToSections D i f =
      (affinePresentationEvaluation V).map (affinePresentationChart D i f).generators.π :=
  cokernel.π_desc _ _ _

/-- The module comparison is determined by the transported generator map. -/
theorem affinePresentationToSections_unique (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i)
    (g : affinePresentationModule D i f ⟶ (affinePresentationEvaluation V).obj
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M))
    (hg : cokernel.π (affinePresentationRelation D i f) ≫ g =
      (affinePresentationEvaluation V).map (affinePresentationChart D i f).generators.π) :
    g = affinePresentationToSections D i f := by
  apply (cancel_epi (cokernel.π (affinePresentationRelation D i f))).mp
  exact hg.trans (affinePresentationToSections_π D i f).symm

/-- The class of the original generator, in the module cokernel on `V`. -/
def affinePresentationGenerator (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i)
    (j : (D.presentation i).generators.I) : affinePresentationModule D i f :=
  cokernel.π (affinePresentationRelation D i f)
    (((freeRestrictionComparison V.left (D.presentation i).generators.I).val.app (op ⊤)).hom
      ((SheafOfModules.freeSection j).val (op ⊤)))

/-- The existing cokernel generator is the class of the same standard basis
vector in the evaluated free module, with no change to its definition. -/
theorem affinePresentationGenerator_eq_single (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    (j : (D.presentation i).generators.I) :
    affinePresentationGenerator D i f j =
      cokernel.π (affinePresentationRelation D i f)
        ((affinePresentationFreeCoordinates V _).symm (Finsupp.single j 1)) := by
  let e := affinePresentationFreeCoordinates V (D.presentation i).generators.I
  have h : ((freeRestrictionComparison V.left (D.presentation i).generators.I).val.app
      (op ⊤)).hom ((SheafOfModules.freeSection j).val (op ⊤)) =
      e.symm (Finsupp.single j 1) := by
    apply e.injective
    exact (affinePresentationFreeRestriction_coordinates V _ j).trans
      (e.apply_symm_apply _).symm
  exact congrArg (fun m ↦ cokernel.π (affinePresentationRelation D i f) m) h

@[simp]
theorem affinePresentationToSections_generator (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i)
    (j : (D.presentation i).generators.I) :
    affinePresentationToSections D i f (affinePresentationGenerator D i f j) =
      ((affinePresentationEvaluation V).map
        (affinePresentationChart D i f).generators.π)
          (((freeRestrictionComparison V.left (D.presentation i).generators.I).val.app (op ⊤)).hom
            ((SheafOfModules.freeSection j).val (op ⊤))) :=
  CategoryTheory.congr_fun (affinePresentationToSections_π D i f) _

/-- The sheaf cokernel of the same transported presentation on the represented chart. -/
def affinePresentationSheafCokernel (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) : (ofOver V.left).Modules :=
  cokernel (affinePresentationChart D i f).relationMap

/-- Forward identification of the sheaf relation cokernel with the actual input. -/
def affinePresentationSheafHom (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    affinePresentationSheafCokernel D i f ⟶
      (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M :=
  cokernel.desc (affinePresentationChart D i f).relationMap
    (affinePresentationChart D i f).generators.π
    (affinePresentationChart D i f).relationMap_comp_generators

/-- Reverse identification, descended through the input presentation itself. -/
def affinePresentationSheafInv (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M ⟶
      affinePresentationSheafCokernel D i f :=
  (affinePresentationChart D i f).isColimit.desc
    (CokernelCofork.ofπ (cokernel.π (affinePresentationChart D i f).relationMap)
      (cokernel.condition _))

@[reassoc (attr := simp)]
theorem affinePresentationSheafHom_π (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    cokernel.π (affinePresentationChart D i f).relationMap ≫
        affinePresentationSheafHom D i f =
      (affinePresentationChart D i f).generators.π :=
  cokernel.π_desc _ _ _

@[reassoc (attr := simp)]
theorem affinePresentationSheafInv_generators (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    (affinePresentationChart D i f).generators.π ≫ affinePresentationSheafInv D i f =
      cokernel.π (affinePresentationChart D i f).relationMap :=
  (affinePresentationChart D i f).isColimit.fac _ WalkingParallelPair.one

/-- Both inverse laws use the cokernel of this particular transported presentation. -/
@[reassoc (attr := simp)]
theorem affinePresentationSheafHom_inv (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    affinePresentationSheafHom D i f ≫ affinePresentationSheafInv D i f = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (affinePresentationChart D i f).relationMap)).mp
  rw [← Category.assoc, affinePresentationSheafHom_π,
    affinePresentationSheafInv_generators]
  exact (Category.comp_id _).symm

@[reassoc (attr := simp)]
theorem affinePresentationSheafInv_hom (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    affinePresentationSheafInv D i f ≫ affinePresentationSheafHom D i f = 𝟙 _ := by
  apply (cancel_epi (affinePresentationChart D i f).generators.π).mp
  rw [← Category.assoc, affinePresentationSheafInv_generators,
    affinePresentationSheafHom_π]
  exact (Category.comp_id _).symm

/-- The actual input and the sheaf cokernel of its specified chart presentation. -/
def affinePresentationSheafIso (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    affinePresentationSheafCokernel D i f ≅
      (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M where
  hom := affinePresentationSheafHom D i f
  inv := affinePresentationSheafInv D i f
  hom_inv_id := affinePresentationSheafHom_inv D i f
  inv_hom_id := affinePresentationSheafInv_hom D i f

/-- The reverse sheaf comparison sends each specified input generator to its
class in the sheaf relation cokernel. -/
theorem affinePresentationSheafInv_generator (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i)
    (j : (affinePresentationChart D i f).generators.I) :
    SheafOfModules.sectionsMap (affinePresentationSheafInv D i f)
        ((affinePresentationChart D i f).generators.s j) =
      (affinePresentationSheafCokernel D i f).freeHomEquiv
        (cokernel.π (affinePresentationChart D i f).relationMap) j := by
  have h := congrArg
    (fun g ↦ (affinePresentationSheafCokernel D i f).freeHomEquiv g j)
    (affinePresentationSheafInv_generators D i f)
  rw [SheafOfModules.freeHomEquiv_comp_apply] at h
  simpa only [SheafOfModules.GeneratingSections.π, Equiv.apply_symm_apply] using h

/-- Equal representatives of an input section give the same relation-cokernel
section; the reverse comparison makes no choice of representative. -/
theorem affinePresentationSheafInv_independent (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i)
    (A : (smallEtaleSite (ofOver V.left))ᵒᵖ)
    (x y : (SheafOfModules.free (R := structureSheaf (ofOver V.left))
      (affinePresentationChart D i f).generators.I).val.obj A)
    (h : (((affinePresentationChart D i f).generators.π).val.app A).hom x =
      (((affinePresentationChart D i f).generators.π).val.app A).hom y) :
    ((cokernel.π (affinePresentationChart D i f).relationMap).val.app A).hom x =
      ((cokernel.π (affinePresentationChart D i f).relationMap).val.app A).hom y := by
  have hx := congrArg (fun g ↦ (g.val.app A).hom x)
    (affinePresentationSheafInv_generators D i f)
  have hy := congrArg (fun g ↦ (g.val.app A).hom y)
    (affinePresentationSheafInv_generators D i f)
  exact hx.symm.trans
    ((congrArg ((affinePresentationSheafInv D i f).val.app A).hom h).trans hy)

/-- The inverse is natural on actual chart sections, in particular on further
restrictions to affine open charts. -/
theorem affinePresentationSheafInv_restrict (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i)
    {A B : (smallEtaleSite (ofOver V.left))ᵒᵖ} (g : A ⟶ B)
    (m : ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.obj A) :
    ((affinePresentationSheafInv D i f).val.app B).hom
        ((((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.map g).hom m) =
      ((affinePresentationSheafCokernel D i f).val.map g).hom
        (((affinePresentationSheafInv D i f).val.app A).hom m) :=
  PresheafOfModules.naturality_apply (affinePresentationSheafInv D i f).val g m

/-- Tilde of the actual module cokernel on the refining chart. -/
def affinePresentationTilde (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    (Spec (affinePresentationRing V)).Modules :=
  (tilde.functor (affinePresentationRing V)).obj (affinePresentationModule D i f)

/-- Pull the module cokernel's tilde back along the refining chart's own `isoSpec`. -/
def affinePresentationTildeOnChart (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) : V.left.left.Modules :=
  (Scheme.Modules.pullback V.left.left.isoSpec.hom).obj (affinePresentationTilde D i f)

/-- Scheme-to-etale extension of the tilde made from the transported module relations.
A comparison with `affinePresentationSheafCokernel` is still required. -/
def affinePresentationExtension (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) : (ofOver V.left).Modules :=
  (extension V.left).obj (affinePresentationTildeOnChart D i f)

/-- The map to the original scheme restriction, adjoint to the specified module
cokernel map.  The source is transported along the chart's canonical `isoSpec`. -/
def affinePresentationToScheme (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationTildeOnChart D i f ⟶
      (Modules.restrictToScheme V.left).obj
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) :=
  (Scheme.Modules.restrictFunctorIsoPullback V.left.left.isoSpec.hom).inv.app
      (affinePresentationTilde D i f) ≫
    (Scheme.Modules.associatedFunctorIso V.left.left).inv.app
      (affinePresentationModule D i f) ≫
    ((RingedSpace.Module.Associated.idAdjunction V.left.left.toRingedSpace).homEquiv _ _).symm
      (affinePresentationToSections D i f)

/-- The canonical forward comparison to the actual original input on `V`.
It uses the extension adjunction as a Hom equivalence, without taking an inverse
of its counit. -/
def affinePresentationComparison (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtension D i f ⟶
      (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M :=
  ((extensionAdjunction V.left).homEquiv _ _).symm
    (affinePresentationToScheme D i f)

/-- The forward comparison is anchored to the canonical map from the module
relations to the original input sections. -/
@[simp]
theorem affinePresentationComparison_transpose (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    (extensionAdjunction V.left).homEquiv _ _ (affinePresentationComparison D i f) =
      affinePresentationToScheme D i f :=
  Equiv.apply_symm_apply _ _

/-- The forward comparison commutes with restriction of actual chart sections.
This also applies when both charts are further affine open subschemes of `V`. -/
theorem affinePresentationComparison_restrict (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    {A B : (smallEtaleSite (ofOver V.left))ᵒᵖ} (g : A ⟶ B)
    (m : (affinePresentationExtension D i f).val.obj A) :
    ((affinePresentationComparison D i f).val.app B).hom
        (((affinePresentationExtension D i f).val.map g).hom m) =
      (((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.map g).hom
        (((affinePresentationComparison D i f).val.app A).hom m) :=
  PresheafOfModules.naturality_apply (affinePresentationComparison D i f).val g m

/-! The already identified sheaf cokernel gives a concrete comparison target for
the extension.  This is the direction that is available without asserting that
the extension counit is invertible. -/

def affinePresentationExtensionToSheafCokernel (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtension D i f ⟶ affinePresentationSheafCokernel D i f :=
  affinePresentationComparison D i f ≫ affinePresentationSheafInv D i f

@[reassoc (attr := simp)]
theorem affinePresentationExtensionToSheafCokernel_comp_hom
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtensionToSheafCokernel D i f ≫
        affinePresentationSheafHom D i f =
      affinePresentationComparison D i f := by
  simp [affinePresentationExtensionToSheafCokernel]

theorem affinePresentationExtensionToSheafCokernel_restrict
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    {A B : (smallEtaleSite (ofOver V.left))ᵒᵖ} (g : A ⟶ B)
    (m : (affinePresentationExtension D i f).val.obj A) :
    ((affinePresentationExtensionToSheafCokernel D i f).val.app B).hom
        (((affinePresentationExtension D i f).val.map g).hom m) =
      ((affinePresentationSheafCokernel D i f).val.map g).hom
        (((affinePresentationExtensionToSheafCokernel D i f).val.app A).hom m) := by
  change ((affinePresentationSheafInv D i f).val.app B).hom
      (((affinePresentationComparison D i f).val.app B).hom
        (((affinePresentationExtension D i f).val.map g).hom m)) = _
  rw [PresheafOfModules.naturality_apply (affinePresentationComparison D i f).val]
  exact PresheafOfModules.naturality_apply (affinePresentationSheafInv D i f).val g _

/-! ## The reconstructed relation cokernel

The specified free comparisons identify the reconstructed module relation
with the original chart relation. Both quotient comparisons below descend
from these two particular cokernel coforks.
-/

universe v w

/-- Tilde, isoSpec pullback and extension preserve colimits as left adjoints. -/
theorem affinePresentationReconstruction_preservesColimits (V : smallEtaleSite X)
    [IsAffine V.left.left] :
    PreservesColimitsOfSize.{v, w} (affinePresentationReconstruction V) := by
  letI : (extension V.left).IsLeftAdjoint := (extensionAdjunction V.left).isLeftAdjoint
  dsimp only [affinePresentationReconstruction]
  infer_instance

/-- Reconstruction preserves the zero morphism of the relation cofork. -/
theorem affinePresentationReconstruction_preservesZeroMorphisms (V : smallEtaleSite X)
    [IsAffine V.left.left] :
    (affinePresentationReconstruction V).PreservesZeroMorphisms := by
  letI : (extension V.left).IsLeftAdjoint := (extensionAdjunction V.left).isLeftAdjoint
  dsimp only [affinePresentationReconstruction]
  infer_instance

/-- The actual module cokernel cofork after reconstruction. -/
def affinePresentationReconstructionCokernelCofork (V : smallEtaleSite X)
    [IsAffine V.left.left] {A B : ModuleCat.{u} (affinePresentationRing V)}
    (r : A ⟶ B) : CokernelCofork ((affinePresentationReconstruction V).map r) := by
  letI := affinePresentationReconstruction_preservesZeroMorphisms V
  exact (CokernelCofork.ofπ (cokernel.π r) (cokernel.condition r)).map
    (affinePresentationReconstruction V)

/-- Preservation transports the full descent data of the module cokernel. -/
def affinePresentationReconstructionCokernelIsColimit (V : smallEtaleSite X)
    [IsAffine V.left.left] {A B : ModuleCat.{u} (affinePresentationRing V)}
    (r : A ⟶ B) : IsColimit (affinePresentationReconstructionCokernelCofork V r) := by
  letI : PreservesColimitsOfSize.{0, 0} (affinePresentationReconstruction V) :=
    affinePresentationReconstruction_preservesColimits V
  letI := affinePresentationReconstruction_preservesZeroMorphisms V
  exact CokernelCofork.mapIsColimit
    (CokernelCofork.ofπ (cokernel.π r) (cokernel.condition r))
    (cokernelIsCokernel r) (affinePresentationReconstruction V)

/-- The reconstructed relation in the specified native free coordinates. -/
def affinePresentationExtensionRelationMap (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    SheafOfModules.free (R := structureSheaf (ofOver V.left))
        (affinePresentationChart D i f).relations.I ⟶
      SheafOfModules.free (R := structureSheaf (ofOver V.left))
        (affinePresentationChart D i f).generators.I :=
  (affinePresentationFreeIso V (affinePresentationChart D i f).relations.I).inv ≫
    (affinePresentationReconstruction V).map (affinePresentationRelation D i f) ≫
      (affinePresentationFreeIso V (affinePresentationChart D i f).generators.I).hom

/-- The quotient projection transported from the actual module relation quotient. -/
def affinePresentationExtensionGeneratorProjection (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    SheafOfModules.free (R := structureSheaf (ofOver V.left))
        (affinePresentationChart D i f).generators.I ⟶
      affinePresentationExtension D i f :=
  (affinePresentationFreeIso V (affinePresentationChart D i f).generators.I).inv ≫
    (affinePresentationReconstruction V).map
      (cokernel.π (affinePresentationRelation D i f))

@[reassoc (attr := simp)]
theorem affinePresentationExtensionRelationMap_comp_generatorProjection
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtensionRelationMap D i f ≫
        affinePresentationExtensionGeneratorProjection D i f = 0 := by
  letI := affinePresentationReconstruction_preservesZeroMorphisms V
  simp only [affinePresentationExtensionRelationMap,
    affinePresentationExtensionGeneratorProjection, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero]

/-- The relation cofork on the already specified extension object. -/
def affinePresentationExtensionCofork (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    CokernelCofork (affinePresentationExtensionRelationMap D i f) :=
  CokernelCofork.ofπ (affinePresentationExtensionGeneratorProjection D i f)
    (affinePresentationExtensionRelationMap_comp_generatorProjection D i f)

/-- The full cokernel universal property, transported through the specified
free comparisons. In particular its descent map is constructed. -/
def affinePresentationExtensionCofork_isColimit
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    IsColimit (affinePresentationExtensionCofork D i f) := by
  refine IsCokernel.ofIso _
    (affinePresentationReconstructionCokernelIsColimit V (affinePresentationRelation D i f))
    (affinePresentationExtensionCofork D i f)
    (affinePresentationFreeIso V (affinePresentationChart D i f).relations.I)
    (affinePresentationFreeIso V (affinePresentationChart D i f).generators.I)
    (Iso.refl _) ?_ ?_
  · simp [affinePresentationExtensionRelationMap]
  · simp [affinePresentationExtensionGeneratorProjection,
      affinePresentationExtensionCofork, affinePresentationReconstructionCokernelCofork]

/-- The relation is the original transported chart relation, by its proved
free-object square. -/
theorem affinePresentationExtensionRelationMap_eq_chartRelationMap
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtensionRelationMap D i f =
      (affinePresentationChart D i f).relationMap := by
  rw [affinePresentationExtensionRelationMap, affinePresentationFreeIso_relation,
    Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem affinePresentationChartRelation_comp_extensionGeneratorProjection
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    (affinePresentationChart D i f).relationMap ≫
      affinePresentationExtensionGeneratorProjection D i f = 0 := by
  rw [← affinePresentationExtensionRelationMap_eq_chartRelationMap]
  exact affinePresentationExtensionRelationMap_comp_generatorProjection D i f

/-- The extension cofork over the very same relation as the native sheaf cokernel. -/
def affinePresentationExtensionChartCofork (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    CokernelCofork (affinePresentationChart D i f).relationMap :=
  CokernelCofork.ofπ (affinePresentationExtensionGeneratorProjection D i f)
    (affinePresentationChartRelation_comp_extensionGeneratorProjection D i f)

/-- Both coforks are now cokernels of the same original chart relation. -/
def affinePresentationExtensionChartCoforkIsColimit
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    IsColimit (affinePresentationExtensionChartCofork D i f) := by
  refine IsCokernel.ofIso _ (affinePresentationExtensionCofork_isColimit D i f)
    (affinePresentationExtensionChartCofork D i f)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simpa using (affinePresentationExtensionRelationMap_eq_chartRelationMap D i f).symm
  · simp [affinePresentationExtensionChartCofork, affinePresentationExtensionCofork]

/-- Reverse comparison defined by the native sheaf cokernel's descent map. -/
def affinePresentationSheafCokernelToExtension (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationSheafCokernel D i f ⟶ affinePresentationExtension D i f :=
  cokernel.desc (affinePresentationChart D i f).relationMap
    (affinePresentationExtensionGeneratorProjection D i f)
    (affinePresentationChartRelation_comp_extensionGeneratorProjection D i f)

@[reassoc (attr := simp)]
theorem affinePresentationSheafCokernelToExtension_π
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    cokernel.π (affinePresentationChart D i f).relationMap ≫
      affinePresentationSheafCokernelToExtension D i f =
        affinePresentationExtensionGeneratorProjection D i f :=
  cokernel.π_desc _ _ _

/-- The inverse left-adjoint comparison agrees with the given associated
module adjunction on every specified module map. -/
theorem affinePresentationSchemeReconstruction_transpose
    (T : Scheme.{u}) [IsAffine T]
    (A : ModuleCat.{u} (Γ(T, ⊤))) (N : T.Modules)
    (m : A ⟶ (Scheme.Modules.toRingedSpace T ⋙
      T.toRingedSpace.moduleGlobalSectionsFunctor).obj N) :
    (affinePresentationSchemeReconstructionAdjunction T).homEquiv _ _
      ((Scheme.Modules.restrictFunctorIsoPullback T.isoSpec.hom).inv.app
          ((tilde.functor (Γ(T, ⊤))).obj A) ≫
        (Scheme.Modules.associatedFunctorIso T).inv.app A ≫
        ((RingedSpace.Module.Associated.idAdjunction T.toRingedSpace).homEquiv _ _).symm m) =
      m := by
  rw [affinePresentationSchemeReconstructionAdjunction, Adjunction.homEquiv_ofNatIsoLeft_apply]
  simp only [Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app]
  erw [Iso.hom_inv_id_app_assoc]
  rw [Scheme.Modules.associatedFunctorIso, Adjunction.leftAdjointUniq_inv_app,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    ← Adjunction.homEquiv_unit]
  exact Equiv.apply_symm_apply _ _

/-- The existing forward comparison is the transpose of the actual module
quotient map under the reconstructed tilde/isoSpec/extension adjunction. -/
theorem affinePresentationComparison_reconstructionTranspose
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    (affinePresentationReconstructionAdjunction V).homEquiv _ _
      (affinePresentationComparison D i f) = affinePresentationToSections D i f := by
  rw [affinePresentationReconstructionAdjunction, Adjunction.comp_homEquiv]
  change (affinePresentationSchemeReconstructionAdjunction V.left.left).homEquiv _ _
    ((extensionAdjunction V.left).homEquiv _ _ (affinePresentationComparison D i f)) = _
  exact (congrArg
    ((affinePresentationSchemeReconstructionAdjunction V.left.left).homEquiv _ _)
    (affinePresentationComparison_transpose D i f)).trans
      (affinePresentationSchemeReconstruction_transpose V.left.left _ _ _)

@[reassoc (attr := simp)]
theorem affinePresentationExtensionGeneratorProjection_comp_comparison
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtensionGeneratorProjection D i f ≫
      affinePresentationComparison D i f = (affinePresentationChart D i f).generators.π := by
  apply (cancel_epi
    (affinePresentationFreeIso V (affinePresentationChart D i f).generators.I).hom).mp
  simp only [affinePresentationExtensionGeneratorProjection, Category.assoc,
    Iso.hom_inv_id_assoc]
  apply ((affinePresentationReconstructionAdjunction V).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    affinePresentationComparison_reconstructionTranspose, affinePresentationFreeIso_transpose,
    Category.id_comp]
  exact affinePresentationToSections_π D i f

@[reassoc (attr := simp)]
theorem affinePresentationExtensionGeneratorProjection_comp_extensionToSheafCokernel
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtensionGeneratorProjection D i f ≫
        affinePresentationExtensionToSheafCokernel D i f =
      cokernel.π (affinePresentationChart D i f).relationMap := by
  rw [affinePresentationExtensionToSheafCokernel, ← Category.assoc,
    affinePresentationExtensionGeneratorProjection_comp_comparison,
    affinePresentationSheafInv_generators]

/-- Forward descent supplied by the extension cofork universal property. -/
def affinePresentationExtensionCokernelDesc (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtension D i f ⟶ affinePresentationSheafCokernel D i f :=
  (affinePresentationExtensionChartCoforkIsColimit D i f).desc
    (CokernelCofork.ofπ (cokernel.π (affinePresentationChart D i f).relationMap)
      (cokernel.condition _))

/-- Forward descent is exactly the previously defined adjoint comparison. -/
theorem affinePresentationExtensionCokernelDesc_eq
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtensionCokernelDesc D i f =
      affinePresentationExtensionToSheafCokernel D i f := by
  apply Cofork.IsColimit.hom_ext (affinePresentationExtensionChartCoforkIsColimit D i f)
  exact ((affinePresentationExtensionChartCoforkIsColimit D i f).fac _
    WalkingParallelPair.one).trans
      (affinePresentationExtensionGeneratorProjection_comp_extensionToSheafCokernel D i f).symm

@[reassoc (attr := simp)]
theorem affinePresentationSheafCokernelToExtension_comp_extensionToSheafCokernel
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationSheafCokernelToExtension D i f ≫
        affinePresentationExtensionToSheafCokernel D i f = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (affinePresentationChart D i f).relationMap)).mp
  rw [← Category.assoc, affinePresentationSheafCokernelToExtension_π,
    affinePresentationExtensionGeneratorProjection_comp_extensionToSheafCokernel]
  exact (Category.comp_id _).symm

@[reassoc (attr := simp)]
theorem affinePresentationExtensionToSheafCokernel_comp_sheafCokernelToExtension
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtensionToSheafCokernel D i f ≫
        affinePresentationSheafCokernelToExtension D i f = 𝟙 _ := by
  apply Cofork.IsColimit.hom_ext (affinePresentationExtensionChartCoforkIsColimit D i f)
  calc
    affinePresentationExtensionGeneratorProjection D i f ≫
        (affinePresentationExtensionToSheafCokernel D i f ≫
          affinePresentationSheafCokernelToExtension D i f) =
        (affinePresentationExtensionGeneratorProjection D i f ≫
          affinePresentationExtensionToSheafCokernel D i f) ≫
            affinePresentationSheafCokernelToExtension D i f := (Category.assoc _ _ _).symm
    _ = cokernel.π (affinePresentationChart D i f).relationMap ≫
        affinePresentationSheafCokernelToExtension D i f :=
      congrArg (fun g ↦ g ≫ affinePresentationSheafCokernelToExtension D i f)
        (affinePresentationExtensionGeneratorProjection_comp_extensionToSheafCokernel D i f)
    _ = affinePresentationExtensionGeneratorProjection D i f :=
      affinePresentationSheafCokernelToExtension_π D i f
    _ = affinePresentationExtensionGeneratorProjection D i f ≫ 𝟙 _ :=
      (Category.comp_id _).symm

/-- Two-sided identification of the specified module and sheaf relation cokernels. -/
def affinePresentationCokernelIso (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationSheafCokernel D i f ≅ affinePresentationExtension D i f where
  hom := affinePresentationSheafCokernelToExtension D i f
  inv := affinePresentationExtensionToSheafCokernel D i f
  hom_inv_id := affinePresentationSheafCokernelToExtension_comp_extensionToSheafCokernel D i f
  inv_hom_id := affinePresentationExtensionToSheafCokernel_comp_sheafCokernelToExtension D i f

/-- The actual input maps back to the extension by the two cokernel descents. -/
def affinePresentationInputToExtension (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M ⟶
      affinePresentationExtension D i f :=
  (affinePresentationSheafIso D i f).inv ≫ affinePresentationSheafCokernelToExtension D i f

@[reassoc (attr := simp)]
theorem affinePresentationComparison_comp_inputToExtension
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationComparison D i f ≫ affinePresentationInputToExtension D i f = 𝟙 _ := by
  change (affinePresentationComparison D i f ≫ affinePresentationSheafInv D i f) ≫ _ = _
  exact affinePresentationExtensionToSheafCokernel_comp_sheafCokernelToExtension D i f

@[reassoc (attr := simp)]
theorem affinePresentationInputToExtension_comp_affinePresentationComparison
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationInputToExtension D i f ≫ affinePresentationComparison D i f = 𝟙 _ := by
  change (affinePresentationSheafInv D i f ≫
    affinePresentationSheafCokernelToExtension D i f) ≫ affinePresentationComparison D i f = _
  rw [← affinePresentationExtensionToSheafCokernel_comp_hom D i f, Category.assoc,
    ← Category.assoc (affinePresentationSheafCokernelToExtension D i f),
    affinePresentationSheafCokernelToExtension_comp_extensionToSheafCokernel,
    Category.id_comp, affinePresentationSheafInv_hom]

/-- The original input and the reconstruction of its specified module relations. -/
def affinePresentationComparisonIso (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationExtension D i f ≅
      (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M where
  hom := affinePresentationComparison D i f
  inv := affinePresentationInputToExtension D i f
  hom_inv_id := affinePresentationComparison_comp_inputToExtension D i f
  inv_hom_id := affinePresentationInputToExtension_comp_affinePresentationComparison D i f

@[reassoc (attr := simp)]
theorem affinePresentationInputToExtension_generators
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    (affinePresentationChart D i f).generators.π ≫ affinePresentationInputToExtension D i f =
      affinePresentationExtensionGeneratorProjection D i f := by
  change (affinePresentationChart D i f).generators.π ≫
    affinePresentationSheafInv D i f ≫ affinePresentationSheafCokernelToExtension D i f = _
  rw [← Category.assoc, affinePresentationSheafInv_generators,
    affinePresentationSheafCokernelToExtension_π]

/-- Each input generator maps to its prescribed reconstructed quotient class. -/
theorem affinePresentationInputToExtension_generator
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    (j : (affinePresentationChart D i f).generators.I) :
    SheafOfModules.sectionsMap (affinePresentationInputToExtension D i f)
        ((affinePresentationChart D i f).generators.s j) =
      (affinePresentationExtension D i f).freeHomEquiv
        (affinePresentationExtensionGeneratorProjection D i f) j := by
  have h := congrArg (fun g ↦ (affinePresentationExtension D i f).freeHomEquiv g j)
    (affinePresentationInputToExtension_generators D i f)
  rw [SheafOfModules.freeHomEquiv_comp_apply] at h
  simpa only [SheafOfModules.GeneratingSections.π, Equiv.apply_symm_apply] using h

/-- Equal representatives of an input section yield the same extension section. -/
theorem affinePresentationInputToExtension_independent
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    (A : (smallEtaleSite (ofOver V.left))ᵒᵖ)
    (x y : (SheafOfModules.free (R := structureSheaf (ofOver V.left))
      (affinePresentationChart D i f).generators.I).val.obj A)
    (h : (((affinePresentationChart D i f).generators.π).val.app A).hom x =
      (((affinePresentationChart D i f).generators.π).val.app A).hom y) :
    ((affinePresentationExtensionGeneratorProjection D i f).val.app A).hom x =
      ((affinePresentationExtensionGeneratorProjection D i f).val.app A).hom y := by
  have hx := congrArg (fun g ↦ (g.val.app A).hom x)
    (affinePresentationInputToExtension_generators D i f)
  have hy := congrArg (fun g ↦ (g.val.app A).hom y)
    (affinePresentationInputToExtension_generators D i f)
  exact hx.symm.trans
    ((congrArg ((affinePresentationInputToExtension D i f).val.app A).hom h).trans hy)

/-- The explicit reverse comparison commutes with restriction of actual sections. -/
theorem affinePresentationInputToExtension_restrict
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    {A B : (smallEtaleSite (ofOver V.left))ᵒᵖ} (g : A ⟶ B)
    (m : ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.obj A) :
    ((affinePresentationInputToExtension D i f).val.app B).hom
        ((((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.map g).hom m) =
      ((affinePresentationExtension D i f).val.map g).hom
        (((affinePresentationInputToExtension D i f).val.app A).hom m) :=
  PresheafOfModules.naturality_apply (affinePresentationInputToExtension D i f).val g m

/-- The reconstruction unit is invertible for every ordinary module.  This
uses the tilde unit, restriction along `isoSpec`, and the proved extension
unit on quasi-coherent scheme modules; it does not assert that evaluation
preserves cokernels. -/
theorem affinePresentationReconstructionUnit_isIso (V : smallEtaleSite X)
    [IsAffine V.left.left] (N : ModuleCat (affinePresentationRing V)) :
    IsIso ((affinePresentationReconstructionAdjunction V).unit.app N) := by
  let A := affinePresentationSchemeReconstructionAdjunction V.left.left
  haveI : IsIso (A.unit.app N) := by
    dsimp only [A, affinePresentationSchemeReconstructionAdjunction,
      Adjunction.ofNatIsoLeft, Adjunction.ofNatIsoRight,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [Adjunction.comp_unit_app]
    infer_instance
  let P := (tilde.functor (affinePresentationRing V) ⋙
    Scheme.Modules.pullback V.left.left.isoSpec.hom).obj N
  haveI : ((tilde.functor (affinePresentationRing V)).obj N).IsQuasicoherent :=
    (presentationTilde N Set.univ (by simp) _ (Submodule.span_eq _)).isQuasicoherent
  have hP : P.IsQuasicoherent := by
    exact (SheafOfModules.isQuasicoherent V.left.left.ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback V.left.left.isoSpec.hom).app
        ((tilde.functor (affinePresentationRing V)).obj N))
      (Scheme.Modules.isQuasicoherent_restrictFunctor V.left.left.isoSpec.hom
        ((tilde.functor (affinePresentationRing V)).obj N))
  change IsIso ((A.comp (extensionAdjunction V.left)).unit.app N)
  rw [Adjunction.comp_unit_app]
  exact IsIso.comp_isIso' (show IsIso (A.unit.app N) from inferInstance)
    ((Scheme.Modules.toRingedSpace V.left.left ⋙
      V.left.left.toRingedSpace.moduleGlobalSectionsFunctor).mapIso
        (@asIso _ _ _ _ ((extensionAdjunction V.left).unit.app P)
          (extension_unit_isIso V.left P hP))).isIso_hom

/-- The original map from the specified module relation cokernel to actual
input sections is invertible on an affine refining chart.  Its transpose is
the already proved sheaf comparison, so no right exactness of sections is
assumed. -/
theorem affinePresentationToSections_isIso (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    IsIso (affinePresentationToSections D i f) := by
  rw [← affinePresentationComparison_reconstructionTranspose D i f,
    Adjunction.homEquiv_unit]
  exact IsIso.comp_isIso'
    (affinePresentationReconstructionUnit_isIso V (affinePresentationModule D i f))
    ((affinePresentationEvaluation V).mapIso (affinePresentationComparisonIso D i f)).isIso_hom

/-- Canonical module coordinates on the actual input, with the originally
specified quotient-to-sections map as forward map. -/
def affinePresentationSectionsIso (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    affinePresentationModule D i f ≅ (affinePresentationEvaluation V).obj
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) :=
  @asIso _ _ _ _ (affinePresentationToSections D i f)
    (affinePresentationToSections_isIso D i f)

/-- Returning a specified input generator to its coordinates gives precisely
its original quotient class. -/
@[simp]
theorem affinePresentationSectionsIso_inv_generator (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    (j : (D.presentation i).generators.I) :
    (affinePresentationSectionsIso D i f).inv
        (((affinePresentationEvaluation V).map
          (affinePresentationChart D i f).generators.π)
            (((freeRestrictionComparison V.left (D.presentation i).generators.I).val.app
              (op ⊤)).hom ((SheafOfModules.freeSection j).val (op ⊤)))) =
      affinePresentationGenerator D i f j := by
  rw [← affinePresentationToSections_generator D i f j]
  exact ConcreteCategory.congr_hom (affinePresentationSectionsIso D i f).hom_inv_id _

/-- Transport of the specified reconstruction along a further étale chart.
Both ends use the supplied presentation, restricted along the indicated
arrows.  The middle map is the existing composition comparison. -/
def affinePresentationRefinementIso (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (Modules.restrictFunctor (ofOverMap g.left)).obj (affinePresentationExtension D i f) ≅
      affinePresentationExtension D i (g ≫ f) :=
  (Modules.restrictFunctor (ofOverMap g.left)).mapIso (affinePresentationComparisonIso D i f) ≪≫
    (chartRestrictionIso g).app M ≪≫ (affinePresentationComparisonIso D i (g ≫ f)).symm

/-- Refinement commutes with the original forward comparison, including
the actual chart-composition isomorphism. -/
@[reassoc (attr := simp)]
theorem affinePresentationRefinementIso_hom_comparison (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (affinePresentationRefinementIso D i f g).hom ≫
        affinePresentationComparison D i (g ≫ f) =
      (Modules.restrictFunctor (ofOverMap g.left)).map (affinePresentationComparison D i f) ≫
        (chartRestrictionIso g).hom.app M := by
  simp only [affinePresentationRefinementIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, affinePresentationComparisonIso, Iso.app_hom, Category.assoc,
    affinePresentationInputToExtension_comp_affinePresentationComparison, Category.comp_id]

/-- The two designated presentation comparisons commute jointly with
arbitrary affine étale refinement, with the actual chart-composition maps on
the two inputs. -/
theorem affinePresentationTensorComparison_refinement
    {N : X.Modules} (D : M.QuasicoherentData) (E : N.QuasicoherentData)
    (i : D.I) (j : E.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (a : W ⟶ V) :
    ((affinePresentationRefinementIso D i f a).hom ⊗ₘ
      (affinePresentationRefinementIso E j g a).hom) ≫
        (affinePresentationComparison D i (a ≫ f) ⊗ₘ
          affinePresentationComparison E j (a ≫ g)) =
      (((Modules.restrictFunctor (ofOverMap a.left)).map (affinePresentationComparison D i f)) ⊗ₘ
        ((Modules.restrictFunctor (ofOverMap a.left)).map (affinePresentationComparison E j g))) ≫
          ((chartRestrictionIso a).hom.app M ⊗ₘ (chartRestrictionIso a).hom.app N) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    affinePresentationRefinementIso_hom_comparison,
    affinePresentationRefinementIso_hom_comparison]

/-- The explicit inverse input comparison also commutes with refinement. -/
@[reassoc]
theorem affinePresentationInputToExtension_refinement (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (Modules.restrictFunctor (ofOverMap g.left)).map (affinePresentationInputToExtension D i f) ≫
        (affinePresentationRefinementIso D i f g).hom =
      (chartRestrictionIso g).hom.app M ≫ affinePresentationInputToExtension D i (g ≫ f) := by
  simp only [affinePresentationRefinementIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, affinePresentationComparisonIso, Iso.app_hom, ← Category.assoc,
    ← Functor.map_comp, affinePresentationInputToExtension_comp_affinePresentationComparison]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

/-! ### Scalar extension of the presentation cokernel

The following four declarations are the small change-of-rings interface used by
the chart comparison.  The target of the mapped cofork is the extension of the
*specified* cokernel; it is therefore independent of any choice of a quotient
model for the extended relation map.
-/

/-- The coefficient map induced by a refinement of affine charts. -/
def affinePresentationRingMap {V W : smallEtaleSite X} (g : W ⟶ V) :
    affinePresentationRing V ⟶ affinePresentationRing W :=
  (commStructurePresheaf X).map g.op

/-! The restriction-facing name is retained as a public alias for the
coefficient map above.  Both names denote the same canonical presheaf map. -/
def affinePresentationRestrictionRingMap {V W : smallEtaleSite X} (g : W ⟶ V) :
    affinePresentationRing V ⟶ affinePresentationRing W :=
  affinePresentationRingMap g

universe u₁

variable {R₀ S₀ : CommRingCat.{u₁}}

/-- The cokernel cofork obtained by applying the actual scalar-extension
functor to the original cokernel cofork. -/
def ScalarExtensionCofork (φ : R₀ ⟶ S₀)
    {A B : ModuleCat.{u₁} R₀} (r : A ⟶ B) :
    CokernelCofork ((ModuleCat.extendScalars φ.hom).map r) :=
  (CokernelCofork.ofπ (cokernel.π r) (cokernel.condition r)).map
    (ModuleCat.extendScalars φ.hom)

/-- Scalar extension carries the original cokernel cofork to a colimit. -/
def ScalarExtensionCoforkIsColimit (φ : R₀ ⟶ S₀)
    {A B : ModuleCat.{u₁} R₀} (r : A ⟶ B) :
    IsColimit (ScalarExtensionCofork φ r) := by
  exact CokernelCofork.mapIsColimit
    (CokernelCofork.ofπ (cokernel.π r) (cokernel.condition r))
    (cokernelIsCokernel r) (ModuleCat.extendScalars φ.hom)

/-- The canonical comparison from the cokernel after scalar extension to the
scalar extension of the original cokernel. -/
def ScalarExtensionCokernelIso (φ : R₀ ⟶ S₀)
    {A B : ModuleCat.{u₁} R₀} (r : A ⟶ B) :
    cokernel ((ModuleCat.extendScalars φ.hom).map r) ≅
      (ModuleCat.extendScalars φ.hom).obj (cokernel r) := by
  letI : PreservesColimit (parallelPair r 0) (ModuleCat.extendScalars φ.hom) := by infer_instance
  exact (PreservesCokernel.iso (ModuleCat.extendScalars φ.hom) r).symm

/-! ### The refinement square in affine coordinates

The following declarations keep the coefficient transport and the two quotient
coforks explicit.  The matrix statement is deliberately pointwise: it is the
coordinate form of the square, and does not hide a second presentation behind
an equality of bundled free modules.
-/

/-! Coordinate transport for the specified free presentation. -/

section
set_option backward.privateInPublic true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace AffinePresentation
section
open SheafOfModules
variable {C : Type u} [Category C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{v}}
    [HasSheafify J AddCommGrpCat.{v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
private theorem relationMap_ofIsIso {M N : SheafOfModules.{v} R} (P : M.Presentation) (h : M ⟶ N) [IsIso h] :
    (P.ofIsIso h).relationMap = P.relationMap := by
  have cast_ι {a b : free P.generators.I ⟶ N} (e : a = b) :
      eqToHom (congrArg (fun t ↦ kernel t) e) ≫ kernel.ι b = kernel.ι a := by
    subst e
    simp
  simp only [Presentation.relationMap, Presentation.ofIsIso,
    GeneratingSections.ofEpi_π, Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [cast_ι (GeneratingSections.ofEpi_π P.generators h).symm]
  simp

private theorem relationMap_ofCokernel {M : SheafOfModules.{v} R} {I K : Type v}
    (r : free K ⟶ free I) (q : free I ⟶ M)
    (h : r ≫ q = 0) (hc : IsColimit (CokernelCofork.ofπ q h)) :
    (presentationOfIsCokernelFree r q h hc).relationMap = r := by
  dsimp only [Presentation.relationMap, presentationOfIsCokernelFree,
    relationsOfIsCokernelFree, GeneratingSections.π]
  rw [Equiv.symm_apply_apply, kernel.lift_ι]
variable {C' : Type*} [Category C'] {J' : GrothendieckTopology C'}
    {R' : Sheaf J' RingCat.{v}}
    [HasSheafify J' AddCommGrpCat.{v}]
    [J'.WEqualsLocallyBijective AddCommGrpCat.{v}]
private theorem relationMap_map {M : SheafOfModules.{v} R} (P : M.Presentation)
    (F : SheafOfModules.{v} R ⥤ SheafOfModules.{v} R')
    [PreservesColimitsOfSize.{v, v} F]
    (η : unit R' ≅ F.obj (unit R)) :
    (P.map F η).relationMap =
      (mapFreeIso F P.relations.I η).hom ≫ F.map P.relationMap ≫
        (mapFreeIso F P.generators.I η).inv := by
  dsimp only [Presentation.map]
  rw [relationMap_ofCokernel]
  simp only [Presentation.mapRelations, Presentation.relationMap, Functor.map_comp,
    Category.assoc]
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
/-- The two canonical free-module comparisons for restriction to a chart. -/
private def sourceFreeIso {U V : smallEtaleSite X} (f : V ⟶ U) (I : Type u) :
    SheafOfModules.free (R := structureSheaf (ofOver V.left)) I ≅
      (sliceModules V).obj ((SheafOfModules.overMap (structureSheaf X) f).obj
        (SheafOfModules.free (R := (structureSheaf X).over U) I)) := by
  let F := SheafOfModules.overMap.{u} (structureSheaf X) f
  letI : PreservesColimitsOfSize.{u, u} F := by
    change PreservesColimitsOfSize.{u, u}
      (SheafOfModules.pushforward.{u} (F := Over.map f)
        (Sheaf.pushforwardOverMapIso (structureSheaf X) f).inv)
    apply SheafOfModules.ContinuousColimits.preservesColimitsOfSize_of_locallyBijective
  exact SheafOfModules.mapFreeIso (sliceModules V) I (sliceModulesUnitIso V) ≪≫
    (sliceModules V).mapIso
      (SheafOfModules.mapFreeIso F I (SheafOfModules.overMapUnitIso (R := structureSheaf X) f).symm)
private theorem sourceFreeIso_ι {U V : smallEtaleSite X} (f : V ⟶ U) (I : Type u) (j : I) :
    SheafOfModules.ιFree j ≫ (sourceFreeIso f I).hom =
      (sliceModules V).map ((SheafOfModules.overMap (structureSheaf X) f).map
        (SheafOfModules.ιFree j)) := by
  simp only [sourceFreeIso, Iso.trans_hom, Category.assoc,
    SheafOfModules.ιFree_mapFreeIso_hom_assoc, Functor.mapIso_hom,
    ← Functor.map_comp, SheafOfModules.ιFree_mapFreeIso_hom]
  change (𝟙 _) ≫ (sliceModules V).map ((𝟙 _) ≫ _) = _
  rw [Category.id_comp, Category.id_comp]
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
/-- The original free sheaf evaluated at the specified top-open object over `U`. -/
private abbrev sourceFreeModule {U V : smallEtaleSite X} (f : V ⟶ U) (I : Type u) :
    ModuleCat Γ((affinePresentationTopChart V).left.left, ⊤) :=
  (SheafOfModules.free (R := (structureSheaf X).over U) I).val.obj
    (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V))))
/-- Coordinates of the original free sheaf, transported through the specified chart. -/
private def sourceFreeCoordinates {U V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ U) (I : Type u) :
    sourceFreeModule f I ≃ₗ[
        Γ((affinePresentationTopChart V).left.left, ⊤)]
      (I →₀ Γ((affinePresentationTopChart V).left.left, ⊤)) :=
  (((SheafOfModules.evaluation (structureSheaf (ofOver V.left))
      (op (affinePresentationTopChart V))).mapIso (sourceFreeIso f I)).symm.toLinearEquiv) ≪≫ₗ
    (AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) I
      ⟨affinePresentationTopChart V, (show IsAffine (affinePresentationTopChart V).left.left from affinePresentationTopChart_isAffine V)⟩)
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
/-- The actual top-open chart is canonically isomorphic to the ambient chart. -/
private def topIso (V : smallEtaleSite X) :
    ((chartToSlice V).obj (affinePresentationTopChart V)).left ≅ V := by
  let e : (affinePresentationTopChart V).left ≅ V.left :=
    Over.isoMk V.left.left.topIso (by rfl)
  exact MorphismProperty.CostructuredArrow.isoMk e trivial trivial (by
    change ofOverMap e.hom ≫ V.hom = _
    rfl)
private theorem topIso_hom (V : smallEtaleSite X) :
    (topIso V).hom = ((chartToSlice V).obj (affinePresentationTopChart V)).hom := by
  rfl

end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
private theorem sourceFreeCoordinates_basis {U V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ U) (I : Type u) (j : I) :
    sourceFreeCoordinates f I
      ((SheafOfModules.freeSection (R := (structureSheaf X).over U) j).val
        (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V))))) =
      Finsupp.single j 1 := by
  have h : SheafOfModules.ιFree j ≫ (sourceFreeIso f I).hom =
      (sliceModules V).map ((SheafOfModules.overMap (structureSheaf X) f).map
        (SheafOfModules.ιFree j)) := by
    simp only [sourceFreeIso, Iso.trans_hom, Category.assoc,
    SheafOfModules.ιFree_mapFreeIso_hom_assoc, Functor.mapIso_hom,
    ← Functor.map_comp, SheafOfModules.ιFree_mapFreeIso_hom]
    change (𝟙 _) ≫ (sliceModules V).map ((𝟙 _) ≫ _) = _
    rw [Category.id_comp, Category.id_comp]
  have hb := congrArg (fun t ↦ (t.val.app (op (affinePresentationTopChart V))).hom
    (1 : Γ((affinePresentationTopChart V).left.left, ⊤))) h
  change ((sourceFreeIso f I).hom.val.app _).hom
    ((SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) j).val
      (op (affinePresentationTopChart V))) =
    (SheafOfModules.freeSection (R := (structureSheaf X).over U) j).val
      (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))) at hb
  rw [← hb]
  change AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) I
    ⟨affinePresentationTopChart V, (show IsAffine (affinePresentationTopChart V).left.left from affinePresentationTopChart_isAffine V)⟩
      (((sourceFreeIso f I).inv.val.app _).hom
        (((sourceFreeIso f I).hom.val.app _).hom _)) = _
  rw [← ModuleCat.comp_apply]
  have hi := congrArg (fun t ↦ t.val.app (op (affinePresentationTopChart V)))
    (sourceFreeIso f I).hom_inv_id
  change ((sourceFreeIso f I).hom.val.app (op (affinePresentationTopChart V))) ≫
    ((sourceFreeIso f I).inv.val.app (op (affinePresentationTopChart V))) = 𝟙 _ at hi
  erw [hi]
  exact AffineEtale.nativeFreeSectionsEquiv_basis (ofOver V.left) I
    ⟨affinePresentationTopChart V, (show IsAffine (affinePresentationTopChart V).left.left from affinePresentationTopChart_isAffine V)⟩ j
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
private theorem sourceFreeCoordinates_restriction {U V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ U) (h : W ⟶ U) (I : Type u)
    (a : (Over.map h).obj ((chartToSlice W).obj (affinePresentationTopChart W)) ⟶
      (Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))
    (x : (SheafOfModules.free (R := (structureSheaf X).over U) I).val.obj
      (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V))))) :
    sourceFreeCoordinates h I
      ((SheafOfModules.free (R := (structureSheaf X).over U) I).val.map a.op x) =
      Finsupp.mapRange (((structureSheaf X).over U).obj.map a.op).hom (map_zero _)
        (sourceFreeCoordinates f I x) := by
  have hbV := sourceFreeCoordinates_basis f I
  have hbW := sourceFreeCoordinates_basis h I
  let F := SheafOfModules.free (R := (structureSheaf X).over U) I
  let eV := sourceFreeCoordinates f I
  let eW := sourceFreeCoordinates h I
  have hb (j : I) : eV.symm (Finsupp.single j 1) =
      (SheafOfModules.freeSection (R := (structureSheaf X).over U) j).val
        (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))) :=
    eV.injective ((eV.apply_symm_apply _).trans (hbV j).symm)
  obtain ⟨y, rfl⟩ := eV.symm.surjective x
  rw [eV.apply_symm_apply]
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simpa only [map_add, Finsupp.mapRange_add'] using congrArg₂ (· + ·) hy hz
  | single j r =>
    rw [← Finsupp.smul_single_one j r, eV.symm.map_smul, hb]
    erw [F.val.map_smul a.op]
    have hs : F.val.map a.op
        ((SheafOfModules.freeSection (R := (structureSheaf X).over U) j).val
          (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V))))) =
      (SheafOfModules.freeSection (R := (structureSheaf X).over U) j).val
        (op ((Over.map h).obj ((chartToSlice W).obj (affinePresentationTopChart W)))) :=
      (SheafOfModules.freeSection (R := (structureSheaf X).over U) j).property a.op
    rw [hs]
    rw [eW.map_smul]
    change _ • sourceFreeCoordinates h I _ = _
    rw [hbW]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.mapRange_single]
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S}
private theorem topRingHom (V : smallEtaleSite X) :
    ((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)) =
      Scheme.Γ.map V.left.left.topIso.inv.op := by
  apply (cancel_mono (Scheme.Γ.map V.left.left.topIso.hom.op)).mp
  calc
    _ = 𝟙 _ := ((Scheme.restrictFunctorΓ (X := V.left.left)).app (op ⊤)).hom_inv_id
    _ = _ := by
      rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
      rfl

end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S}
-- The arrows below compare the two genuine top-open objects in the ambient slice.
/-- Restriction between the two top-open objects, retaining their maps to `U`. -/
private def topMap {U V W : smallEtaleSite X} (f : V ⟶ U) (g : W ⟶ V) :
    (Over.map (g ≫ f)).obj ((chartToSlice W).obj (affinePresentationTopChart W)) ⟶
      (Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)) :=
  Over.homMk ((topIso W).hom ≫ g ≫ (topIso V).inv) (by
    change ((topIso W).hom ≫ g ≫ (topIso V).inv) ≫
        (((chartToSlice V).obj (affinePresentationTopChart V)).hom ≫ f) =
      ((chartToSlice W).obj (affinePresentationTopChart W)).hom ≫ (g ≫ f)
    rw [← topIso_hom V, ← topIso_hom W]
    simp [Category.assoc])
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S}
private theorem topRingSquare {U V W : smallEtaleSite X} (f : V ⟶ U) (g : W ⟶ V)
    (r : Γ((affinePresentationTopChart V).left.left, ⊤)) :
    (affinePresentationRingMap g).hom
        (((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom r) =
      ((Scheme.restrictFunctorΓ (X := W.left.left)).hom.app (op ⊤)).hom
        ((((structureSheaf X).over U).obj.map (topMap f g).op).hom r) := by
  rw [topRingHom V, topRingHom W]
  change (Scheme.Γ.map g.left.left.op).hom
      ((Scheme.Γ.map V.left.left.topIso.inv.op).hom r) =
    (Scheme.Γ.map W.left.left.topIso.inv.op).hom
      ((Scheme.Γ.map
        (W.left.left.topIso.hom ≫ g.left.left ≫ V.left.left.topIso.inv).op).hom r)
  have h : W.left.left.topIso.inv ≫
      (W.left.left.topIso.hom ≫ g.left.left ≫ V.left.left.topIso.inv) =
      g.left.left ≫ V.left.left.topIso.inv := by simp
  have hh := (congrArg (fun q : W.left.left ⟶ (affinePresentationTopChart V).left.left ↦
    (Scheme.Γ.map q.op).hom r) h).symm
  simp only [op_comp, Functor.map_comp, CommRingCat.hom_comp, RingHom.coe_comp,
    Function.comp_apply] at hh
  convert hh using 1 <;> rfl

end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
private theorem chartRelationMap (D : M.QuasicoherentData) (i : D.I) {V : smallEtaleSite X}
    (f : V ⟶ D.X i) :
    (affinePresentationChart D i f).relationMap =
      (sourceFreeIso f (D.presentation i).relations.I).hom ≫
        (sliceModules V).map ((SheafOfModules.overMap (structureSheaf X) f).map
          (D.presentation i).relationMap) ≫
      (sourceFreeIso f (D.presentation i).generators.I).inv := by
  letI : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.overMap.{u} (structureSheaf X) f) := by
    change PreservesColimitsOfSize.{u, u}
      (SheafOfModules.pushforward.{u} (F := Over.map f)
        (Sheaf.pushforwardOverMapIso (structureSheaf X) f).inv)
    apply SheafOfModules.ContinuousColimits.preservesColimitsOfSize_of_locallyBijective
  dsimp only [affinePresentationChart, chartPresentation]
  rw [relationMap_ofIsIso, relationMap_map]
  dsimp only [affinePresentationSlice]
  rw [relationMap_ofIsIso, relationMap_map]
  simp only [sourceFreeIso, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  rfl
end

section
variable {S : Scheme.{u}} {X Y Z : AlgebraicSpace S}
private theorem restrictionComp_hom (f : X ⟶ Y) [Etale f] (g : Y ⟶ Z) [Etale g] (M : Z.Modules) :
    (Modules.restrictFunctorCompIso f g).hom.app M =
      (SmallEtaleModuleGlueing.restrictFunctorComp f g).hom.app M := by
  let A := (Modules.restrictAdjunction g).comp (Modules.restrictAdjunction f)
  have hc : A.homEquiv M _ ((Modules.restrictFunctorCompIso f g).hom.app M) =
      (Modules.restrictAdjunction (f ≫ g)).unit.app M ≫
        (Modules.pushforwardComp f g).inv.app ((Modules.restrictFunctor (f ≫ g)).obj M) := by
    rw [Adjunction.homEquiv_unit]
    exact (CategoryTheory.unit_conjugateEquiv_symm
      (Modules.restrictAdjunction (f ≫ g)) A (Modules.pushforwardComp f g).inv M).symm
  apply (A.homEquiv M _).injective
  rw [hc, Adjunction.homEquiv_unit]
  apply (cancel_mono ((Modules.pushforwardComp f g).hom.app
    ((Modules.restrictFunctor (f ≫ g)).obj M))).mp
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  exact (SmallEtaleModuleGlueing.restrictAdjunctionComp_unit f g M).symm
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
private theorem matrix_single_source (D : M.QuasicoherentData) (i : D.I) {V : smallEtaleSite X}
    [IsAffine V.left.left] (f : V ⟶ D.X i) (k : (D.presentation i).relations.I) :
    affinePresentationMatrix D i f (Finsupp.single k 1) =
      Finsupp.mapRange
        (((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom) (map_zero _)
        (sourceFreeCoordinates f (D.presentation i).generators.I
          ((SheafOfModules.sectionsMap (D.presentation i).relationMap
            (SheafOfModules.freeSection k)).val
              (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))))) := by
  rw [affinePresentationMatrix_single]
  change Finsupp.mapRange
    (((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom) (map_zero _)
    (AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) _
      ⟨affinePresentationTopChart V,
        (show IsAffine (affinePresentationTopChart V).left.left from affinePresentationTopChart_isAffine V)⟩
      ((((affinePresentationChart D i f).relationMap).val.app
        (op (affinePresentationTopChart V))).hom
        ((SheafOfModules.freeSection k).val (op (affinePresentationTopChart V))))) = _
  rw [chartRelationMap]
  have hb := congrArg (fun t ↦ (t.val.app (op (affinePresentationTopChart V))).hom
    (1 : Γ((affinePresentationTopChart V).left.left, ⊤)))
    (sourceFreeIso_ι f (D.presentation i).relations.I k)
  change ((sourceFreeIso f _).hom.val.app _).hom
      ((SheafOfModules.freeSection k).val (op (affinePresentationTopChart V))) =
    (SheafOfModules.freeSection (R := (structureSheaf X).over (D.X i)) k).val
      (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))) at hb
  change Finsupp.mapRange
    (((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom) (map_zero _)
    (AffineEtale.nativeFreeSectionsEquiv (ofOver V.left) (D.presentation i).generators.I
      ⟨affinePresentationTopChart V,
        (show IsAffine (affinePresentationTopChart V).left.left from affinePresentationTopChart_isAffine V)⟩
      (((sourceFreeIso f (D.presentation i).generators.I).inv.val.app
        (op (affinePresentationTopChart V))).hom
        ((((sliceModules V).map ((SheafOfModules.overMap (structureSheaf X) f).map
          (D.presentation i).relationMap)).val.app (op (affinePresentationTopChart V))).hom
            (((sourceFreeIso f (D.presentation i).relations.I).hom.val.app
              (op (affinePresentationTopChart V))).hom
              ((SheafOfModules.freeSection k).val (op (affinePresentationTopChart V))))))) = _
  rw [hb]
  rfl
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S}
private theorem chartRestriction_apply {V W : smallEtaleSite X} (g : W ⟶ V) (M : X.Modules)
    (A : (smallEtaleSite (ofOver W.left))ᵒᵖ)
    (x : ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop ⋙
      Modules.restrictFunctor (ofOverMap g.left)).obj M).val.obj A) :
    (((chartRestrictionIso g).hom.app M).val.app A).hom x =
      M.val.map (eqToHom
        (SmallEtaleModuleGlueing.restrictPostcompose_triangle_obj g A.unop).symm).op x := by
  letI : AlgebraicSpace.Etale (ofOverMap g.left) := SmallEtaleGlueing.etale_siteHom g
  letI : AlgebraicSpace.Etale V.hom := V.prop
  rcases W with ⟨⟨T, R, v⟩, hv⟩
  rcases g with ⟨⟨a, b, h⟩, ha, hb⟩
  change T ⟶ V.left at a
  have hw : ofOverMap a ≫ V.hom = v := h.trans (Category.comp_id v)
  subst v
  have hc := congrArg (fun k ↦ (k.val.app A).hom x)
    (restrictionComp_hom (ofOverMap a) V.hom M)
  rw [SmallEtaleModuleGlueing.restrictFunctorComp_hom_app] at hc
  simpa [chartRestrictionIso] using hc

end

section
open scoped TensorProduct ChangeOfRings
variable {S : Scheme.{u}} {T Z : Over S}
private theorem pullbackTensor_restriction (t : T ⟶ Z) [AlgebraicSpace.Etale (ofOverMap t)] (Q : (ofOver Z).Modules)
    (m : ((Modules.restrictToScheme Z).obj Q).val.obj (op ⊤)) :
    (((Modules.restrictToScheme T).map
        ((Modules.restrictFunctorIsoPullback (ofOverMap t)).inv.app Q)).val.app (op ⊤)).hom
      ((Modules.SchemeRestriction.pullbackTensorComparison t Q).hom
        ((1 : Γ(T.left, ⊤)) ⊗ₜ[Γ(Z.left, ⊤), t.left.appTop.hom] m)) =
    pushforwardSection t ((Modules.restrictFunctor (ofOverMap t)).obj Q) ⊤
      ((((Modules.restrictToScheme Z).map
        ((Modules.restrictAdjunction (ofOverMap t)).unit.app Q)).val.app (op ⊤)).hom m) := by
  let e := (Modules.restrictFunctorIsoPullback (ofOverMap t)).inv.app Q
  let η := (Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app Q
  let ηr := (Modules.restrictAdjunction (ofOverMap t)).unit.app Q
  let P := (Modules.pullback (ofOverMap t)).obj Q
  let R := (Modules.restrictFunctor (ofOverMap t)).obj Q
  have hn := congrArg (fun k ↦ (k.val.app (op ⊤)).hom
    ((((Modules.restrictToScheme Z).map η).val.app (op ⊤)).hom m))
      ((pushforwardComparison t).naturality e)
  change pushforwardSection t R ⊤
      ((((Modules.restrictToScheme Z).map ((Modules.pushforward (ofOverMap t)).map e)).val.app
        (op ⊤)).hom ((((Modules.restrictToScheme Z).map η).val.app (op ⊤)).hom m)) =
    (((Modules.restrictToScheme T).map e).val.app (op ⊤)).hom
      (pushforwardSection t P ⊤
        ((((Modules.restrictToScheme Z).map η).val.app (op ⊤)).hom m)) at hn
  have hη : η ≫ (Modules.pushforward (ofOverMap t)).map e = ηr := by
    simpa only [Adjunction.homEquiv_unit] using
      Modules.restrictFunctorIsoPullback_inv_homEquiv (ofOverMap t) Q
  have hm := congrArg (fun k ↦ (((Modules.restrictToScheme Z).map k).val.app (op ⊤)).hom m) hη
  change ((((Modules.restrictToScheme Z).map ((Modules.pushforward (ofOverMap t)).map e)).val.app
      (op ⊤)).hom ((((Modules.restrictToScheme Z).map η).val.app (op ⊤)).hom m)) =
    (((Modules.restrictToScheme Z).map ηr).val.app (op ⊤)).hom m at hm
  rw [Modules.SchemeRestriction.pullbackTensorComparison_tmul, one_smul]
  exact hn.symm.trans (congrArg (pushforwardSection t R ⊤) hm)
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
private theorem sourceMap_apply {U V : smallEtaleSite X} (f : V ⟶ U)
    {P Q : SheafOfModules.{u} ((structureSheaf X).over U)} (a : P ⟶ Q)
    (m : P.val.obj
      (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V))))) :
    ((((sliceModules V).map ((SheafOfModules.overMap (structureSheaf X) f).map a)).val.app
      (op (affinePresentationTopChart V))).hom m) =
        (a.val.app
          (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V))))).hom m := rfl

private theorem sliceOverFunctor_apply {U V : smallEtaleSite X} (f : V ⟶ U)
    (m : (M.over U).val.obj
      (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V))))) :
    ((((sliceModules V).map ((SheafOfModules.overFunctorMap (structureSheaf X) f).hom.app M)).val.app
      (op (affinePresentationTopChart V))).hom m) = m := rfl

private theorem sliceRestriction_apply (V : smallEtaleSite X)
    (m : ((sliceModules V).obj (M.over V)).val.obj (op (affinePresentationTopChart V))) :
    (((sliceRestrictionIso V).hom.app M).val.app
      (op (affinePresentationTopChart V))).hom m = m := rfl

private theorem toSections_generator (D : M.QuasicoherentData) (i : D.I) {V : smallEtaleSite X}
    (f : V ⟶ D.X i) (j : (D.presentation i).generators.I) :
    affinePresentationToSections D i f (affinePresentationGenerator D i f j) =
      ((D.presentation i).generators.s j).val
        (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))) := by
  letI : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.overMap.{u} (structureSheaf X) f) := by
    change PreservesColimitsOfSize.{u, u}
      (SheafOfModules.pushforward.{u} (F := Over.map f)
        (Sheaf.pushforwardOverMapIso (structureSheaf X) f).inv)
    apply SheafOfModules.ContinuousColimits.preservesColimitsOfSize_of_locallyBijective
  rw [affinePresentationToSections_generator, affinePresentationFreeRestriction_basis]
  have hp : (affinePresentationChart D i f).generators.π =
      (sourceFreeIso f (D.presentation i).generators.I).hom ≫
        (sliceModules V).map ((SheafOfModules.overMap (structureSheaf X) f).map
          (D.presentation i).generators.π) ≫
        (sliceModules V).map ((SheafOfModules.overFunctorMap (structureSheaf X) f).hom.app M) ≫
        (sliceRestrictionIso V).hom.app M := by
    simp only [affinePresentationChart, chartPresentation, affinePresentationSlice,
      SheafOfModules.Presentation.ofIsIso,
      SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.Presentation.map_π_eq,
      sourceFreeIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc] <;> rfl
  have hb := congrArg (fun t ↦ (t.val.app (op (affinePresentationTopChart V))).hom
    (1 : Γ((affinePresentationTopChart V).left.left, ⊤)))
    (sourceFreeIso_ι f (D.presentation i).generators.I j)
  change ((sourceFreeIso f _).hom.val.app _).hom
      ((SheafOfModules.freeSection j).val (op (affinePresentationTopChart V))) =
    (SheafOfModules.freeSection (R := (structureSheaf X).over (D.X i)) j).val
      (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))) at hb
  change (((affinePresentationChart D i f).generators.π).val.app _).hom _ = _
  rw [hp]
  simp only [SmallEtaleModuleGlueing.moduleHom_comp_apply]
  erw [sliceRestriction_apply, sliceOverFunctor_apply, sourceMap_apply, hb]
  exact congrArg (fun t ↦ t.val
    (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))))
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection (D.presentation i).generators.s j)
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
private theorem matrix_single_baseChange (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) (k : (D.presentation i).relations.I) :
    Finsupp.mapRange (affinePresentationRingMap g).hom (map_zero _)
      (affinePresentationMatrix D i f (Finsupp.single k 1)) =
    affinePresentationMatrix D i (g ≫ f)
      (Finsupp.mapRange (affinePresentationRingMap g).hom (map_zero _)
        (Finsupp.single k 1)) := by
  rw [Finsupp.mapRange_single, map_one, matrix_single_source, matrix_single_source]
  let a := topMap f g
  let s := SheafOfModules.sectionsMap (D.presentation i).relationMap
    (SheafOfModules.freeSection k)
  have h := sourceFreeCoordinates_restriction f (g ≫ f) (D.presentation i).generators.I a
    (s.val (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))))
  have hs : (SheafOfModules.free (R := (structureSheaf X).over (D.X i))
        (D.presentation i).generators.I).val.map a.op
      (s.val (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V))))) =
    s.val (op ((Over.map (g ≫ f)).obj ((chartToSlice W).obj (affinePresentationTopChart W)))) :=
      s.property a.op
  rw [hs] at h
  ext j
  change (affinePresentationRingMap g).hom
      ((((Scheme.restrictFunctorΓ (X := V.left.left)).hom.app (op ⊤)).hom)
        (sourceFreeCoordinates f _ (s.val _) j)) =
    (((Scheme.restrictFunctorΓ (X := W.left.left)).hom.app (op ⊤)).hom)
      (sourceFreeCoordinates (g ≫ f) _ (s.val _) j)
  rw [topRingSquare f g]
  exact congrArg (((Scheme.restrictFunctorΓ (X := W.left.left)).hom.app (op ⊤)).hom)
    (congrArg (fun z ↦ z j) h).symm
end

section
variable {S : Scheme.{u}} {X : AlgebraicSpace S}
/-- The restriction-site arrow specified by the inverse-image-open graph. -/
private def nativeTopMap {V W : smallEtaleSite X} (g : W ⟶ V) :
    (Modules.restrictPostcompose (ofOverMap g.left)).obj (siteObject W.left ⊤) ⟶
      siteObject V.left ⊤ :=
  Modules.restrictPostcomposeHomOfSquare (ofOverMap g.left)
    (etaleSquareOfArrow (ofOverMap g.left) (siteObject V.left ⊤)
      (preimageGraphArrow g.left ⊤))
private theorem nativeTopMap_left {V W : smallEtaleSite X} (g : W ⟶ V) :
    (nativeTopMap g).left = preimageOpenMap g.left ⊤ := by
  change yonedaEquiv
    (preimageGraph g.left ⊤ ≫ etaleBaseChangeSnd (ofOverMap g.left) (siteObject V.left ⊤)) = _
  rw [preimageGraph]
  change yonedaEquiv (pullback.lift _ _ _ ≫ pullback.snd _ _) = _
  rw [pullback.lift_snd]
  exact yonedaEquiv_yoneda_map _
private theorem preimageOpenMap_top {V W : smallEtaleSite X} (g : W ⟶ V) :
    (preimageOpenMap g.left ⊤).left =
      W.left.left.topIso.hom ≫ g.left.left ≫ V.left.left.topIso.inv := by
  apply (cancel_mono V.left.left.topIso.hom).mp
  change (g.left.left.resLE ⊤ (g.left.left ⁻¹ᵁ ⊤) le_rfl) ≫
      V.left.left.topIso.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Scheme.Hom.resLE_comp_ι g.left.left le_rfl
end

end AffinePresentation
end


set_option backward.privateInPublic true in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
/-- The relation matrix commutes with restriction from `V` to `W`.

The map on coefficients is the presheaf map `Γ(V) ⟶ Γ(W)`, while the
indices of both matrices are the originally supplied generators and relations.
In particular, the right hand matrix is the one attached to `g ≫ f`.
-/
theorem affinePresentationMatrix_baseChange_apply
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V)
    (m : (D.presentation i).relations.I →₀ affinePresentationRing V) :
    Finsupp.mapRange (affinePresentationRingMap g).hom (map_zero _)
        (affinePresentationMatrix D i f m) =
      affinePresentationMatrix D i (g ≫ f)
        (Finsupp.mapRange (affinePresentationRingMap g).hom (map_zero _) m) := by
  let φ := (affinePresentationRingMap g).hom
  have hs (r : affinePresentationRing V)
      (n : (D.presentation i).generators.I →₀ affinePresentationRing V) :
      Finsupp.mapRange φ (map_zero φ) (r • n) =
        φ r • Finsupp.mapRange φ (map_zero φ) n := by
    ext j
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, map_mul]
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add m n hm hn =>
    simpa only [map_add, Finsupp.mapRange_add'] using congrArg₂ (· + ·) hm hn
  | single k r =>
    have hc : Finsupp.mapRange φ (map_zero φ)
        (affinePresentationMatrix D i f (Finsupp.single k 1)) =
        affinePresentationMatrix D i (g ≫ f) (Finsupp.single k 1) := by
      simpa only [Finsupp.mapRange_single, map_one] using AffinePresentation.matrix_single_baseChange D i f g k
    rw [Finsupp.mapRange_single]
    calc
      _ = Finsupp.mapRange φ (map_zero φ)
          (r • affinePresentationMatrix D i f (Finsupp.single k 1)) := by
        congr 1
        rw [← (affinePresentationMatrix D i f).map_smul, Finsupp.smul_single_one]
      _ = φ r • Finsupp.mapRange φ (map_zero φ)
          (affinePresentationMatrix D i f (Finsupp.single k 1)) := hs r _
      _ = φ r • affinePresentationMatrix D i (g ≫ f) (Finsupp.single k 1) :=
        congrArg (fun n ↦ φ r • n) hc
      _ = _ := by
        rw [← (affinePresentationMatrix D i (g ≫ f)).map_smul, Finsupp.smul_single_one]


/-! The native cokernel cofork is named here so that both endpoints of a
refinement use the same universal property. -/

/-- The specified relation map and its canonical cokernel cofork. -/
def affinePresentationRelationCofork (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    CokernelCofork (affinePresentationRelation D i f) :=
  CokernelCofork.ofπ (cokernel.π (affinePresentationRelation D i f))
    (cokernel.condition (affinePresentationRelation D i f))

/-- The colimit certificate for the specified relation cofork. -/
def affinePresentationRelationCoforkIsColimit
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) :
    IsColimit (affinePresentationRelationCofork D i f) :=
  cokernelIsCokernel (affinePresentationRelation D i f)

/-- The scalar-extension cofork at the source endpoint. -/
def affinePresentationRelationScalarExtensionCofork
    {V W : smallEtaleSite X} (g : W ⟶ V)
    (D : M.QuasicoherentData) (i : D.I) (f : V ⟶ D.X i) :
    CokernelCofork
      ((ModuleCat.extendScalars (affinePresentationRingMap g).hom).map
        (affinePresentationRelation D i f)) :=
  ScalarExtensionCofork (affinePresentationRingMap g)
    (affinePresentationRelation D i f)

/-- Its colimit certificate, obtained by applying scalar extension to the
specified source cofork. -/
def affinePresentationRelationScalarExtensionCoforkIsColimit
    {V W : smallEtaleSite X} (g : W ⟶ V)
    (D : M.QuasicoherentData) (i : D.I) (f : V ⟶ D.X i) :
    IsColimit (affinePresentationRelationScalarExtensionCofork g D i f) :=
  ScalarExtensionCoforkIsColimit (affinePresentationRingMap g)
    (affinePresentationRelation D i f)

/-- Both relation maps in a chart refinement are presented by their native
cokernel coforks. -/
def affinePresentationRelation_refinement_coforks
    {V W : smallEtaleSite X} (g : W ⟶ V)
    (D : M.QuasicoherentData) (i : D.I) (f : V ⟶ D.X i) :
    IsColimit (affinePresentationRelationCofork D i f) ×
      IsColimit (affinePresentationRelationCofork D i (g ≫ f)) := by
  exact ⟨affinePresentationRelationCoforkIsColimit D i f,
    affinePresentationRelationCoforkIsColimit D i (g ≫ f)⟩

/-! The actual module comparison is obtained from the canonical tensor map on
sections and the two already specified quotient-to-sections isomorphisms.  No
quotient model is selected: the only deferred fact is invertibility of this
fixed map. -/

open Scheme.Modules.PullbackSections

/-- The canonical scalar-extension map on the evaluated chart module. -/
def affinePresentationTensorComparison
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (ModuleCat.extendScalars (affinePresentationRingMap g).hom).obj
        ((affinePresentationEvaluation V).obj
          ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)) ⟶
      (affinePresentationEvaluation W).obj
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) := by
  let MV := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M
  let e := Modules.restrictFunctorIsoPullback (ofOverMap g.left)
  let c := (chartRestrictionIso g).hom.app M
  exact
    AlgebraicGeometry.AlgebraicSpace.Modules.SchemeRestriction.pullbackTensorComparison
        g.left MV ≫
      (affinePresentationEvaluation W).map
        (e.inv.app MV ≫ c)

section
set_option backward.privateInPublic true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
namespace AffinePresentation
open scoped TensorProduct ChangeOfRings
variable {S : Scheme.{u}} {X : AlgebraicSpace S} {M : X.Modules}
private theorem tensorComparison_restriction (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V)
    (m : (affinePresentationEvaluation V).obj
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)) :
    affinePresentationTensorComparison D i f g
      ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
        (affinePresentationRingMap g).hom] m) =
      (((chartRestrictionIso g).hom.app M).val.app
        (op (affinePresentationTopChart W))).hom
        (((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.map
          (nativeTopMap g).op m) := by
  let Q := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M
  change (((chartRestrictionIso g).hom.app M).val.app
      (op (affinePresentationTopChart W))).hom
    (((((Modules.restrictToScheme W.left).map
      ((Modules.restrictFunctorIsoPullback (ofOverMap g.left)).inv.app Q)).val.app (op ⊤)).hom
      ((Modules.SchemeRestriction.pullbackTensorComparison g.left Q).hom
        ((1 : Γ(W.left.left, ⊤)) ⊗ₜ[Γ(V.left.left, ⊤), g.left.left.appTop.hom] m)))) = _
  rw [pullbackTensor_restriction, pushforwardSection_restrictUnit]
  rfl

/-- On section values, chart restriction acts by the original presheaf map. -/
private theorem chartModule_map_apply (V : smallEtaleSite X)
    {A B : smallEtaleSite (ofOver V.left)} (a : A ⟶ B)
    (m : ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.obj
      (op B)) :
    (((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.map a.op) m =
      M.val.map ((@Modules.restrictPostcompose S (ofOver V.left) X V.hom V.prop).map a).op m :=
  rfl

private theorem toSections_native_generator (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} (f : V ⟶ D.X i) (j : (D.presentation i).generators.I) :
    sectionEquiv V.left
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊤
      (affinePresentationToSections D i f (affinePresentationGenerator D i f j)) =
      ((D.presentation i).generators.s j).val
        (op ((Over.map f).obj ((chartToSlice V).obj (affinePresentationTopChart V)))) := by
  rw [toSections_generator]
  rfl

private theorem tensorComparison_source (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V)
    (m : ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M).val.obj
      (op (siteObject V.left ⊤))) :
    sectionEquiv W.left
      ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) ⊤
      (affinePresentationTensorComparison D i f g
        ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
          (affinePresentationRingMap g).hom]
          (sectionEquiv V.left
            ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊤).symm m)) =
      M.val.map (topMap f g).left.op m := by
  let Q := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M
  let QW := (@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M
  have h0 := congrArg (sectionEquiv W.left QW ⊤)
    (tensorComparison_restriction D i f g ((sectionEquiv V.left Q ⊤).symm m))
  have hstep : sectionEquiv W.left QW ⊤
      (affinePresentationTensorComparison D i f g
        ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
          (affinePresentationRingMap g).hom] (sectionEquiv V.left Q ⊤).symm m)) =
      (((chartRestrictionIso g).hom.app M).val.app
        (op (affinePresentationTopChart W))).hom (Q.val.map (nativeTopMap g).op m) := h0
  refine hstep.trans ?_
  rw [chartRestriction_apply]
  have hmap := chartModule_map_apply (M := M) V (nativeTopMap g) m
  let a := eqToHom (SmallEtaleModuleGlueing.restrictPostcompose_triangle_obj g
    (affinePresentationTopChart W)).symm
  let b := (Modules.restrictPostcompose V.hom).map (nativeTopMap g)
  have ha : a ≫ b = (topMap f g).left := by
    dsimp only [a, b]
    apply MorphismProperty.CostructuredArrow.Hom.ext
    simp only [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.eqToHom_left]
    change (𝟙 _) ≫ (nativeTopMap g).left = _
    rw [Category.id_comp, nativeTopMap_left]
    apply Over.OverMorphism.ext
    exact preimageOpenMap_top g
  have hop : b.op ≫ a.op = (topMap f g).left.op := by
    simpa only [op_comp] using congrArg Quiver.Hom.op ha
  exact (congrArg (fun x ↦ M.val.map a.op x) hmap).trans
    ((M.val.map_comp_apply b.op a.op m).symm.trans (M.val.congr_map_apply hop m))

private theorem tensorComparison_generator (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) (j : (D.presentation i).generators.I) :
    affinePresentationTensorComparison D i f g
      ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
        (affinePresentationRingMap g).hom]
        affinePresentationToSections D i f (affinePresentationGenerator D i f j)) =
      affinePresentationToSections D i (g ≫ f) (affinePresentationGenerator D i (g ≫ f) j) := by
  let Q := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M
  let QW := (@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M
  let v := affinePresentationToSections D i f (affinePresentationGenerator D i f j)
  apply (sectionEquiv W.left QW ⊤).injective
  have h := tensorComparison_source D i f g (sectionEquiv V.left Q ⊤ v)
  have hc := congrArg (fun x : (affinePresentationEvaluation V).obj Q ↦
    sectionEquiv W.left QW ⊤ (affinePresentationTensorComparison D i f g
      ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
        (affinePresentationRingMap g).hom] x)))
    ((sectionEquiv V.left Q ⊤).symm_apply_apply v)
  have hmid := congrArg (fun x ↦ M.val.map (topMap f g).left.op x)
    (toSections_native_generator D i f j)
  have hn := ((D.presentation i).generators.s j).property (topMap f g).op
  exact hc.symm.trans (h.trans (hmid.trans
    (hn.trans (toSections_native_generator D i (g ≫ f) j).symm)))

end AffinePresentation
end

/-- Invertibility of the fixed evaluated tensor map.  The proof is left as a
named propositional certificate; the map itself is the explicit pullback
comparison followed by the specified chart restriction isomorphism. -/
theorem affinePresentationTensorComparison_isIso
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    IsIso (affinePresentationTensorComparison D i f g) := by
  letI : M.IsQuasicoherent := D.isQuasicoherent
  let MV := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M
  letI : MV.IsQuasicoherent := chartModule_isQuasicoherent M V
  letI : IsIso
      (AlgebraicGeometry.AlgebraicSpace.Modules.SchemeRestriction.pullbackTensorComparison
        g.left MV) :=
    AlgebraicGeometry.AlgebraicSpace.Modules.SchemeRestriction.pullbackTensorComparison_isIso_affine
      g.left MV inferInstance
  dsimp only [affinePresentationTensorComparison]
  infer_instance

/-- The tensor comparison with its inverse tied to the named certificate. -/
noncomputable def affinePresentationTensorComparisonIso
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (ModuleCat.extendScalars (affinePresentationRingMap g).hom).obj
        ((affinePresentationEvaluation V).obj
          ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)) ≅
      (affinePresentationEvaluation W).obj
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M) :=
  @asIso _ _ _ _ (affinePresentationTensorComparison D i f g)
    (affinePresentationTensorComparison_isIso D i f g)

/-- The module map induced by the section comparison and the two specified
quotient-to-sections isomorphisms. -/
def affinePresentationModuleBaseChangeMap
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (ModuleCat.extendScalars (affinePresentationRingMap g).hom).obj
        (affinePresentationModule D i f) ⟶
      affinePresentationModule D i (g ≫ f) :=
  (ModuleCat.extendScalars (affinePresentationRingMap g).hom).map
      (affinePresentationSectionsIso D i f).hom ≫
    affinePresentationTensorComparison D i f g ≫
    (affinePresentationSectionsIso D i (g ≫ f)).inv

/-- The actual cokernel base-change map commutes with its designated
quotient-to-sections comparison. The scalar extension and the chart section
comparison are both visible in this square. -/
@[reassoc]
theorem affinePresentationModuleBaseChangeMap_toSections
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (a : W ⟶ V) :
    affinePresentationModuleBaseChangeMap D i f a ≫
        affinePresentationToSections D i (a ≫ f) =
      (ModuleCat.extendScalars (affinePresentationRingMap a).hom).map
        (affinePresentationToSections D i f) ≫ affinePresentationTensorComparison D i f a := by
  change affinePresentationModuleBaseChangeMap D i f a ≫
    (affinePresentationSectionsIso D i (a ≫ f)).hom = _
  simp only [affinePresentationModuleBaseChangeMap, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The fixed module map is invertible once the named tensor certificate is
installed. -/
theorem affinePresentationModuleBaseChangeMap_isIso
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    IsIso (affinePresentationModuleBaseChangeMap D i f g) := by
  letI : M.IsQuasicoherent := D.isQuasicoherent
  letI := affinePresentationTensorComparison_isIso D i f g
  dsimp only [affinePresentationModuleBaseChangeMap]
  infer_instance

/-- The canonical scalar-extension isomorphism for the specified affine
presentation module. -/
noncomputable def affinePresentationModuleBaseChangeIso
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (ModuleCat.extendScalars (affinePresentationRingMap g).hom).obj
        (affinePresentationModule D i f) ≅
      affinePresentationModule D i (g ≫ f) :=
  @asIso _ _ _ _ (affinePresentationModuleBaseChangeMap D i f g)
    (affinePresentationModuleBaseChangeMap_isIso D i f g)

@[simp]
theorem affinePresentationModuleBaseChangeIso_hom
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (affinePresentationModuleBaseChangeIso D i f g).hom =
      affinePresentationModuleBaseChangeMap D i f g := rfl

set_option backward.privateInPublic true in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
/-- The requested `1 ⊗` formula for every designated generator. -/
theorem affinePresentationModuleBaseChangeIso_hom_generator
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V)
    (j : (D.presentation i).generators.I) :
    (affinePresentationModuleBaseChangeIso D i f g).hom
        ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
          (affinePresentationRingMap g).hom]
          affinePresentationGenerator D i f j) =
      affinePresentationGenerator D i (g ≫ f) j := by
  change (affinePresentationSectionsIso D i (g ≫ f)).inv
    (affinePresentationTensorComparison D i f g
      (((ModuleCat.extendScalars (affinePresentationRingMap g).hom).map
        (affinePresentationSectionsIso D i f).hom)
        ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
          (affinePresentationRingMap g).hom] affinePresentationGenerator D i f j))) = _
  rw [ModuleCat.ExtendScalars.map_tmul]
  change (affinePresentationSectionsIso D i (g ≫ f)).inv
    (affinePresentationTensorComparison D i f g
      ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
        (affinePresentationRingMap g).hom]
        affinePresentationToSections D i f (affinePresentationGenerator D i f j))) = _
  rw [AffinePresentation.tensorComparison_generator]
  exact ConcreteCategory.congr_hom (affinePresentationSectionsIso D i (g ≫ f)).hom_inv_id _


@[reassoc (attr := simp)]
theorem affinePresentationModuleBaseChangeIso_hom_inv_id
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (affinePresentationModuleBaseChangeIso D i f g).hom ≫
        (affinePresentationModuleBaseChangeIso D i f g).inv = 𝟙 _ :=
  (affinePresentationModuleBaseChangeIso D i f g).hom_inv_id

@[reassoc (attr := simp)]
theorem affinePresentationModuleBaseChangeIso_inv_hom_id
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : W ⟶ V) :
    (affinePresentationModuleBaseChangeIso D i f g).inv ≫
        (affinePresentationModuleBaseChangeIso D i f g).hom = 𝟙 _ :=
  (affinePresentationModuleBaseChangeIso D i f g).inv_hom_id




variable {N : X.Modules}

/-! ### Explicit tensor reconstruction on free modules -/

section FreeTensorReconstruction

set_option maxRecDepth 4096

theorem affinePresentationTensorRightPreserves (Y : AlgebraicSpace S)
    (N : Y.Modules) : PreservesColimitsOfSize.{u, u} (tensorRight N) := by
  let F := toCommModules Y
  let G := ofCommModules Y
  letI : PreservesColimitsOfSize.{u, u} (tensorRight (F.obj N)) :=
    SheafOfModules.RingedSite.tensorRightPreservesColimitsOfSize (F.obj N)
  let e : tensorRight N ≅ F ⋙ tensorRight (F.obj N) ⋙ G :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
  exact preservesColimits_of_natIso e.symm

theorem affinePresentationTensorLeftPreserves (Y : AlgebraicSpace S)
    (N : Y.Modules) : PreservesColimitsOfSize.{u, u} (tensorLeft N) := by
  let F := toCommModules Y
  let G := ofCommModules Y
  letI : PreservesColimitsOfSize.{u, u} (tensorLeft (F.obj N)) :=
    SheafOfModules.RingedSite.tensorLeftPreservesColimitsOfSize (F.obj N)
  let e : tensorLeft N ≅ F ⋙ tensorLeft (F.obj N) ⋙ G :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)
  exact preservesColimits_of_natIso e.symm

/-- The comparison for the standard free module is the comparison for the
actual evaluated free object, transported through its fixed coordinates. -/
@[reassoc]
theorem affinePresentationFreeIso_coordinates (V : smallEtaleSite X)
    [IsAffine V.left.left] (I : Type u) :
    (affinePresentationReconstruction V).map
        (affinePresentationFreeCoordinates V I).toModuleIso.inv ≫
      (affinePresentationFreeIso V I).hom =
        (affinePresentationReconstructionFreeIso V I).hom := by
  change (affinePresentationReconstruction V).map
      (affinePresentationFreeCoordinates V I).toModuleIso.inv ≫
    (affinePresentationReconstruction V).map
      (affinePresentationFreeCoordinates V I).toModuleIso.hom ≫
    (affinePresentationReconstructionFreeIso V I).hom = _
  erw [← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- Extend a family of maps on pairs of free summands, using the two coproduct
universal properties. No assertion about evaluation preserving colimits is used. -/
def affinePresentationFreeTensorDesc (Y : AlgebraicSpace S) (I J : Type u)
    (H : Y.Modules)
    (b : I → J → (SheafOfModules.unit (structureSheaf Y) ⊗
      SheafOfModules.unit (structureSheaf Y) ⟶ H)) :
    SheafOfModules.free (R := structureSheaf Y) I ⊗
      SheafOfModules.free (R := structureSheaf Y) J ⟶ H := by
  let U := SheafOfModules.unit (structureSheaf Y)
  let FJ := SheafOfModules.free (R := structureSheaf Y) J
  letI := affinePresentationTensorRightPreserves Y FJ
  letI := affinePresentationTensorLeftPreserves Y U
  let hI := isColimitCofanMkObjOfIsColimit (tensorRight FJ) _ _
    (SheafOfModules.isColimitFreeCofan (R := structureSheaf Y) I)
  let hJ := isColimitCofanMkObjOfIsColimit (tensorLeft U) _ _
    (SheafOfModules.isColimitFreeCofan (R := structureSheaf Y) J)
  exact hI.desc (Cofan.mk H (fun i ↦ hJ.desc (Cofan.mk H (b i))))

/-- The extension has the prescribed value on each pair of summands. -/
@[reassoc]
theorem affinePresentationFreeTensorDesc_ι (Y : AlgebraicSpace S) (I J : Type u)
    (H : Y.Modules)
    (b : I → J → (SheafOfModules.unit (structureSheaf Y) ⊗
      SheafOfModules.unit (structureSheaf Y) ⟶ H)) (i : I) (j : J) :
    (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j) ≫
      affinePresentationFreeTensorDesc Y I J H b = b i j := by
  let U := SheafOfModules.unit (structureSheaf Y)
  let FJ := SheafOfModules.free (R := structureSheaf Y) J
  letI := affinePresentationTensorRightPreserves Y FJ
  letI := affinePresentationTensorLeftPreserves Y U
  let hI := isColimitCofanMkObjOfIsColimit (tensorRight FJ) _ _
    (SheafOfModules.isColimitFreeCofan (R := structureSheaf Y) I)
  let hJ := isColimitCofanMkObjOfIsColimit (tensorLeft U) _ _
    (SheafOfModules.isColimitFreeCofan (R := structureSheaf Y) J)
  change (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j) ≫
    hI.desc (Cofan.mk H (fun i ↦ hJ.desc (Cofan.mk H (b i)))) = _
  rw [tensorHom_def', Category.assoc]
  erw [hI.fac (Cofan.mk H (fun i ↦ hJ.desc (Cofan.mk H (b i)))) (Discrete.mk i)]
  exact hJ.fac (Cofan.mk H (b i)) (Discrete.mk j)

/-- Maps from a tensor of native free sheaves are determined on pairs of summands. -/
theorem affinePresentationFreeTensor_hom_ext (Y : AlgebraicSpace S) (I J : Type u)
    {H : Y.Modules}
    {f g : SheafOfModules.free (R := structureSheaf Y) I ⊗
      SheafOfModules.free (R := structureSheaf Y) J ⟶ H}
    (h : ∀ (i : I) (j : J),
      (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j) ≫ f =
        (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j) ≫ g) : f = g := by
  let U := SheafOfModules.unit (structureSheaf Y)
  let FJ := SheafOfModules.free (R := structureSheaf Y) J
  letI := affinePresentationTensorRightPreserves Y FJ
  letI := affinePresentationTensorLeftPreserves Y U
  let hI := isColimitCofanMkObjOfIsColimit (tensorRight FJ) _ _
    (SheafOfModules.isColimitFreeCofan (R := structureSheaf Y) I)
  let hJ := isColimitCofanMkObjOfIsColimit (tensorLeft U) _ _
    (SheafOfModules.isColimitFreeCofan (R := structureSheaf Y) J)
  apply hI.hom_ext
  rintro ⟨i⟩
  apply hJ.hom_ext
  rintro ⟨j⟩
  change (U ◁ SheafOfModules.ιFree j) ≫ ((SheafOfModules.ιFree i ▷ FJ) ≫ f) =
    (U ◁ SheafOfModules.ιFree j) ≫ ((SheafOfModules.ιFree i ▷ FJ) ≫ g)
  simpa only [tensorHom_def', Category.assoc] using h i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- The explicitly transposed comparison is natural for arbitrary ordinary module maps.
This proof uses only the adjunction unit and the sectionwise tensor pairing. -/
@[reassoc]
theorem affinePresentationReconstructionTensorMap_naturality
    (V : smallEtaleSite X) [IsAffine V.left.left]
    {P P' Q Q' : ModuleCat (affinePresentationRing V)}
    (a : P ⟶ P') (b : Q ⟶ Q') :
    (affinePresentationReconstruction V).map (a ⊗ₘ b) ≫
        affinePresentationReconstructionTensorMap V P' Q' =
      affinePresentationReconstructionTensorMap V P Q ≫
        ((affinePresentationReconstruction V).map a ⊗ₘ
          (affinePresentationReconstruction V).map b) := by
  apply ((affinePresentationReconstructionAdjunction V).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    affinePresentationReconstructionTensorMap_transpose,
    affinePresentationReconstructionTensorMap_transpose]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p q
  change affinePresentationReconstructionTensorPairing V P' Q' (a.hom p) (b.hom q) =
    ((affinePresentationEvaluation V).map
      ((affinePresentationReconstruction V).map a ⊗ₘ
        (affinePresentationReconstruction V).map b)).hom
      (affinePresentationReconstructionTensorPairing V P Q p q)
  have ha := CategoryTheory.congr_fun
    ((affinePresentationReconstructionAdjunction V).unit.naturality a) p
  have hb := CategoryTheory.congr_fun
    ((affinePresentationReconstructionAdjunction V).unit.naturality b) q
  change ((affinePresentationReconstructionAdjunction V).unit.app P').hom (a.hom p) =
    ((affinePresentationEvaluation V).map ((affinePresentationReconstruction V).map a)).hom
      (((affinePresentationReconstructionAdjunction V).unit.app P).hom p) at ha
  change ((affinePresentationReconstructionAdjunction V).unit.app Q').hom (b.hom q) =
    ((affinePresentationEvaluation V).map ((affinePresentationReconstruction V).map b)).hom
      (((affinePresentationReconstructionAdjunction V).unit.app Q).hom q) at hb
  change (restrictTensorBilinear ((affinePresentationReconstruction V).obj P')
      ((affinePresentationReconstruction V).obj Q')).app (op ⊤)
      (((affinePresentationReconstructionAdjunction V).unit.app P').hom (a.hom p))
      (((affinePresentationReconstructionAdjunction V).unit.app Q').hom (b.hom q)) =
    ((affinePresentationEvaluation V).map
      ((affinePresentationReconstruction V).map a ⊗ₘ
        (affinePresentationReconstruction V).map b)).hom
      ((restrictTensorBilinear ((affinePresentationReconstruction V).obj P)
        ((affinePresentationReconstruction V).obj Q)).app (op ⊤)
        (((affinePresentationReconstructionAdjunction V).unit.app P).hom p)
        (((affinePresentationReconstructionAdjunction V).unit.app Q).hom q))
  erw [ha, hb]
  exact (Modules.restrictTensorBilinear_naturality
    ((affinePresentationReconstruction V).map a)
    ((affinePresentationReconstruction V).map b) (op ⊤) _ _).symm

/-- The basis tensor inclusion sends `1` to `eᵢ ⊗ eⱼ`. -/
def affinePresentationFreeTensorBasisMap (V : smallEtaleSite X)
    (I J : Type u) (i : I) (j : J) :
    ModuleCat.of (affinePresentationRing V) (affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V)
        (TensorProduct (affinePresentationRing V) (I →₀ affinePresentationRing V)
          (J →₀ affinePresentationRing V)) :=
  ModuleCat.ofHom ((TensorProduct.mk (affinePresentationRing V) _ _
    (Finsupp.single i 1)).comp (Finsupp.lsingle j))

@[simp]
theorem affinePresentationFreeTensorBasisMap_one (V : smallEtaleSite X)
    (I J : Type u) (i : I) (j : J) :
    affinePresentationFreeTensorBasisMap V I J i j (1 : affinePresentationRing V) =
      Finsupp.single i 1 ⊗ₜ[affinePresentationRing V] Finsupp.single j 1 := rfl

/-- Reconstructed tensors of free modules are determined by the reconstructed
basis tensors. This uses the reconstruction adjunction, not tensor invertibility. -/
theorem affinePresentationReconstructionFreeTensor_hom_ext
    (V : smallEtaleSite X) [IsAffine V.left.left] (I J : Type u)
    {H : (ofOver V.left).Modules}
    {f g : (affinePresentationReconstruction V).obj
      (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V) ⊗
        ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) ⟶ H}
    (h : ∀ (i : I) (j : J),
      (affinePresentationReconstruction V).map
          (affinePresentationFreeTensorBasisMap V I J i j) ≫ f =
        (affinePresentationReconstruction V).map
          (affinePresentationFreeTensorBasisMap V I J i j) ≫ g) : f = g := by
  apply ((affinePresentationReconstructionAdjunction V).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  have hh := congrArg (fun k ↦
    ((affinePresentationReconstructionAdjunction V).homEquiv _ _ k).hom
      (1 : affinePresentationRing V)) (h i j)
  rw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_left] at hh
  exact hh

/-- The structure-module tensor comparison uses the existing canonical unit
comparison and the monoidal left unitor, in both directions. -/
def affinePresentationCoefficientTensorIso (Y : AlgebraicSpace S) :
    SheafOfModules.unit (structureSheaf Y) ⊗
      SheafOfModules.unit (structureSheaf Y) ≅
        SheafOfModules.unit (structureSheaf Y) :=
  let U := SheafOfModules.unit (commRingSheaf Y)
  (ofCommModules Y).mapIso
    (whiskerRightIso (SheafOfModules.RingedSite.unitIsoTensorUnit
      (J := smallEtaleTopology Y) (𝒪 := commStructureSheaf Y)) U ≪≫ λ_ U) ≪≫
    (structureModuleIsoRestrictCommUnit Y).symm

/-- Multiplication on the structure module, through its canonical tensor-unit comparison. -/
def affinePresentationCoefficientTensorMul (Y : AlgebraicSpace S) :
    SheafOfModules.unit (structureSheaf Y) ⊗
      SheafOfModules.unit (structureSheaf Y) ⟶
        SheafOfModules.unit (structureSheaf Y) :=
  (affinePresentationCoefficientTensorIso Y).hom

set_option maxHeartbeats 1600000 in
/-- On every étale chart, the coefficient tensor comparison is multiplication. -/
theorem affinePresentationCoefficientTensorMul_tensorSection (Y : AlgebraicSpace S)
    (W : (smallEtaleSite Y)ᵒᵖ)
    (r s : (structureSheaf Y).obj.obj W) :
    ((affinePresentationCoefficientTensorMul Y).val.app W).hom
      (RelativeProj.moduleTensorSection
        (SheafOfModules.unit (structureSheaf Y))
        (SheafOfModules.unit (structureSheaf Y)) r s) = r * s := by
  unfold affinePresentationCoefficientTensorMul affinePresentationCoefficientTensorIso
    RelativeProj.moduleTensorSection
  rw [Modules.commTensorSection_eq_unit_tensorSection]
  let U := SheafOfModules.unit (commRingSheaf Y)
  let e := SheafOfModules.RingedSite.unitIsoTensorUnit
    (J := smallEtaleTopology Y) (𝒪 := commStructureSheaf Y)
  change ((λ_ U).hom.val.app W).hom
    (((e.hom ▷ U).val.app W).hom
      (SheafOfModules.RingedSite.tensorSection (commStructureSheaf Y) W r s)) = _
  have h := SheafOfModules.RingedSite.tensorSection_naturality
    (commStructureSheaf Y) e.hom (𝟙 U) W r s
  rw [tensorHom_id] at h
  rw [h]
  exact SheafOfModules.RingedSite.tensorSection_leftUnitor
    (F := U) (commStructureSheaf Y) W r s

/-- The inverse coefficient comparison sends one to the tensor of the two unit sections. -/
theorem affinePresentationCoefficientTensorIso_inv_one (Y : AlgebraicSpace S)
    (W : (smallEtaleSite Y)ᵒᵖ) :
    ((affinePresentationCoefficientTensorIso Y).inv.val.app W).hom
        (1 : (structureSheaf Y).obj.obj W) =
      RelativeProj.moduleTensorSection
        (SheafOfModules.unit (structureSheaf Y))
        (SheafOfModules.unit (structureSheaf Y))
        (1 : (structureSheaf Y).obj.obj W) (1 : (structureSheaf Y).obj.obj W) := by
  let e := affinePresentationCoefficientTensorIso Y
  letI : IsIso (e.hom.val.app W) :=
    ((SheafOfModules.evaluation (structureSheaf Y) W).mapIso e).isIso_hom
  apply (ModuleCat.mono_iff_injective (e.hom.val.app W)).mp (inferInstance)
  have hh := congrArg
    (fun k ↦ (k.val.app W).hom (1 : (structureSheaf Y).obj.obj W)) e.inv_hom_id
  have hm := affinePresentationCoefficientTensorMul_tensorSection Y W
    (1 : (structureSheaf Y).obj.obj W) (1 : (structureSheaf Y).obj.obj W)
  exact hh.trans (hm.trans (one_mul (1 : (structureSheaf Y).obj.obj W))).symm

/-- Explicit reverse tensor map on free ordinary modules. Each pair of summands
is sent to the reconstruction of its basis tensor. -/
def affinePresentationReconstructionFreeTensorInv
    (V : smallEtaleSite X) [IsAffine V.left.left] (I J : Type u) :
    (affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V)) ⊗
      (affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) ⟶
      (affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V) ⊗
          ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :=
  ((affinePresentationReconstructionFreeIso V I).hom ⊗ₘ
    (affinePresentationReconstructionFreeIso V J).hom) ≫
      affinePresentationFreeTensorDesc (ofOver V.left) I J _ (fun i j ↦
        affinePresentationCoefficientTensorMul (ofOver V.left) ≫
          (affinePresentationCoefficientIso V).inv ≫
            (affinePresentationReconstruction V).map
              (affinePresentationFreeTensorBasisMap V I J i j))

/-- Generator computation for the explicit free reverse, with both basis
sections identified by the canonical free reconstruction comparisons. -/
@[reassoc]
theorem affinePresentationReconstructionFreeTensorInv_ι
    (V : smallEtaleSite X) [IsAffine V.left.left] (I J : Type u) (i : I) (j : J) :
    ((SheafOfModules.ιFree i ≫ (affinePresentationReconstructionFreeIso V I).inv) ⊗ₘ
      (SheafOfModules.ιFree j ≫ (affinePresentationReconstructionFreeIso V J).inv)) ≫
        affinePresentationReconstructionFreeTensorInv V I J =
      affinePresentationCoefficientTensorMul (ofOver V.left) ≫
        (affinePresentationCoefficientIso V).inv ≫
          (affinePresentationReconstruction V).map
            (affinePresentationFreeTensorBasisMap V I J i j) := by
  rw [affinePresentationReconstructionFreeTensorInv, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact affinePresentationFreeTensorDesc_ι (ofOver V.left) I J _ _ i j

/-- The tensor of the two reconstructed basis sections is sent to the
reconstructed section of `eᵢ ⊗ eⱼ`. The tensor of sections is written using
the canonical inverse structure-module multiplication. -/
theorem affinePresentationReconstructionFreeTensorInv_basis
    (V : smallEtaleSite X) [IsAffine V.left.left] (I J : Type u) (i : I) (j : J) :
    SheafOfModules.sectionsMap (affinePresentationReconstructionFreeTensorInv V I J)
      (SheafOfModules.unitHomEquiv _
        ((affinePresentationCoefficientTensorIso (ofOver V.left)).inv ≫
          ((SheafOfModules.ιFree i ≫ (affinePresentationReconstructionFreeIso V I).inv) ⊗ₘ
            (SheafOfModules.ιFree j ≫ (affinePresentationReconstructionFreeIso V J).inv)))) =
      SheafOfModules.unitHomEquiv _
        ((affinePresentationCoefficientIso V).inv ≫
          (affinePresentationReconstruction V).map
            (affinePresentationFreeTensorBasisMap V I J i j)) := by
  change SheafOfModules.unitHomEquiv _
    (((affinePresentationCoefficientTensorIso (ofOver V.left)).inv ≫ _) ≫
      affinePresentationReconstructionFreeTensorInv V I J) = _
  rw [Category.assoc, affinePresentationReconstructionFreeTensorInv_ι]
  simp only [affinePresentationCoefficientTensorMul, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]
  rfl

set_option maxHeartbeats 2400000 in
/-- The original comparison sends each reconstructed basis tensor to the tensor
of the two native free basis sections. -/
@[reassoc]
theorem affinePresentationReconstructionFreeTensorMap_basis {S : Scheme.{u}} {X : AlgebraicSpace S}
    (V : smallEtaleSite X) [IsAffine V.left.left] (I J : Type u) (i : I) (j : J) :
    (affinePresentationReconstruction V).map
        (affinePresentationFreeTensorBasisMap V I J i j) ≫
      affinePresentationReconstructionTensorMap V
        (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
        (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) ≫
      ((affinePresentationReconstructionFreeIso V I).hom ⊗ₘ
        (affinePresentationReconstructionFreeIso V J).hom) =
    (affinePresentationCoefficientIso V).hom ≫
      (affinePresentationCoefficientTensorIso (ofOver V.left)).inv ≫
        (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j) := by
  let A := affinePresentationReconstructionAdjunction V
  let E := affinePresentationReconstruction V
  let R := affinePresentationRing V
  let FI := ModuleCat.of R (I →₀ R)
  let FJ := ModuleCat.of R (J →₀ R)
  let eI := affinePresentationReconstructionFreeIso V I
  let eJ := affinePresentationReconstructionFreeIso V J
  have hi := CategoryTheory.congr_fun
    (affinePresentationReconstructionFreeIso_transpose V I) (Finsupp.single i 1)
  have hj := CategoryTheory.congr_fun
    (affinePresentationReconstructionFreeIso_transpose V J) (Finsupp.single j 1)
  rw [Adjunction.homEquiv_unit] at hi hj
  have hbi : (affinePresentationFreeCoordinates V I).symm (Finsupp.single i 1) =
      (SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) i).val
        (op (affinePresentationTopChart V)) := by
    apply (affinePresentationFreeCoordinates V I).injective
    rw [LinearEquiv.apply_symm_apply, affinePresentationFreeCoordinates_basis]
  have hbj : (affinePresentationFreeCoordinates V J).symm (Finsupp.single j 1) =
      (SheafOfModules.freeSection (R := structureSheaf (ofOver V.left)) j).val
        (op (affinePresentationTopChart V)) := by
    apply (affinePresentationFreeCoordinates V J).injective
    rw [LinearEquiv.apply_symm_apply, affinePresentationFreeCoordinates_basis]
  change ((affinePresentationEvaluation V).map eI.hom).hom
      ((A.unit.app FI).hom (Finsupp.single i 1)) =
    (affinePresentationFreeCoordinates V I).symm (Finsupp.single i 1) at hi
  change ((affinePresentationEvaluation V).map eJ.hom).hom
      ((A.unit.app FJ).hom (Finsupp.single j 1)) =
    (affinePresentationFreeCoordinates V J).symm (Finsupp.single j 1) at hj
  rw [hbi] at hi
  rw [hbj] at hj
  apply (A.homEquiv _ _).injective
  dsimp only [A]
  erw [Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right,
    affinePresentationReconstructionTensorMap_transpose V FI FJ,
    Adjunction.homEquiv_naturality_right,
    affinePresentationCoefficientIso_transpose V]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change ((affinePresentationEvaluation V).map (eI.hom ⊗ₘ eJ.hom)).hom
    (affinePresentationReconstructionTensorPairing V FI FJ
      (Finsupp.single i 1) (Finsupp.single j 1)) =
    ((affinePresentationEvaluation V).map
      ((affinePresentationCoefficientTensorIso (ofOver V.left)).inv ≫
        (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j))).hom
      (((unitMap V.left).val.app (op ⊤)).hom (1 : R))
  change ((affinePresentationEvaluation V).map (eI.hom ⊗ₘ eJ.hom)).hom
    ((restrictTensorBilinear (E.obj FI) (E.obj FJ)).app (op ⊤)
      ((A.unit.app FI).hom (Finsupp.single i 1))
      ((A.unit.app FJ).hom (Finsupp.single j 1))) = _
  erw [Modules.restrictTensorBilinear_naturality eI.hom eJ.hom (op ⊤), hi, hj]
  have hone : ((unitMap V.left).val.app (op ⊤)).hom (1 : R) =
      (1 : Γ((affinePresentationTopChart V).left.left, ⊤)) := by
    change ((toPresentationStructureMap (ofOver V.left)).hom.app _).hom
      (((SmallEtale.openChartStructureMap (tautologicalChart V.left)).hom.app (op ⊤)).hom
        (1 : R)) = 1
    simp only [map_one]
  erw [hone]
  change RelativeProj.moduleTensorSection
    (SheafOfModules.free (R := structureSheaf (ofOver V.left)) I)
    (SheafOfModules.free (R := structureSheaf (ofOver V.left)) J)
    ((SheafOfModules.freeSection i).val (op (affinePresentationTopChart V)))
    ((SheafOfModules.freeSection j).val (op (affinePresentationTopChart V))) =
    (((SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j).val.app
      (op (affinePresentationTopChart V))).hom
      (((affinePresentationCoefficientTensorIso (ofOver V.left)).inv.val.app
        (op (affinePresentationTopChart V))).hom
          (1 : Γ((affinePresentationTopChart V).left.left, ⊤))))
  erw [affinePresentationCoefficientTensorIso_inv_one]
  have h := Modules.commTensorSection_naturality
    (SheafOfModules.ιFree (R := structureSheaf (ofOver V.left)) i)
    (SheafOfModules.ιFree (R := structureSheaf (ofOver V.left)) j)
    (op (affinePresentationTopChart V))
    (1 : Γ((affinePresentationTopChart V).left.left, ⊤))
    (1 : Γ((affinePresentationTopChart V).left.left, ⊤))
  exact h.symm

set_option maxHeartbeats 1600000 in
/-- The free reverse followed by the original comparison is the identity, by native free generators. -/
@[reassoc]
theorem affinePresentationReconstructionFreeTensorInv_hom {S : Scheme.{u}} {X : AlgebraicSpace S}
    (V : smallEtaleSite X) [IsAffine V.left.left] (I J : Type u) :
    affinePresentationReconstructionFreeTensorInv V I J ≫
      affinePresentationReconstructionTensorMap V
        (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
        (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) = 𝟙 _ := by
  let eI := affinePresentationReconstructionFreeIso V I
  let eJ := affinePresentationReconstructionFreeIso V J
  let e := tensorIso eI eJ
  apply (cancel_epi e.inv).mp
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc, Category.comp_id, Iso.inv_hom_id]
  apply affinePresentationFreeTensor_hom_ext (ofOver V.left) I J
  intro i j
  change (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j) ≫
      (eI.inv ⊗ₘ eJ.inv) ≫ affinePresentationReconstructionFreeTensorInv V I J ≫
      affinePresentationReconstructionTensorMap V _ _ ≫ (eI.hom ⊗ₘ eJ.hom) =
    (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree j)
  rw [tensorHom_comp_tensorHom_assoc,
    affinePresentationReconstructionFreeTensorInv_ι_assoc, affinePresentationReconstructionFreeTensorMap_basis]
  simp only [affinePresentationCoefficientTensorMul, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

set_option maxHeartbeats 1600000 in
/-- The original comparison followed by the free reverse is the identity, by reconstructed basis tensors. -/
@[reassoc]
theorem affinePresentationReconstructionFreeTensorMap_inv {S : Scheme.{u}} {X : AlgebraicSpace S}
    (V : smallEtaleSite X) [IsAffine V.left.left] (I J : Type u) :
    affinePresentationReconstructionTensorMap V
        (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
        (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) ≫
      affinePresentationReconstructionFreeTensorInv V I J = 𝟙 _ := by
  let E := affinePresentationReconstruction V
  let eI := affinePresentationReconstructionFreeIso V I
  let eJ := affinePresentationReconstructionFreeIso V J
  let T := affinePresentationReconstructionTensorMap V
    (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V))
  apply affinePresentationReconstructionFreeTensor_hom_ext V I J
  intro i j
  let t := affinePresentationFreeTensorBasisMap V I J i j
  let g := ((SheafOfModules.ιFree i ≫ eI.inv) ⊗ₘ
    (SheafOfModules.ιFree j ≫ eJ.inv))
  have hf : E.map t ≫ T = (affinePresentationCoefficientIso V).hom ≫
      (affinePresentationCoefficientTensorIso (ofOver V.left)).inv ≫ g := by
    apply (cancel_mono (tensorIso eI eJ).hom).mp
    change (E.map t ≫ T) ≫ (eI.hom ⊗ₘ eJ.hom) =
      ((affinePresentationCoefficientIso V).hom ≫
        (affinePresentationCoefficientTensorIso (ofOver V.left)).inv ≫ g) ≫
          (eI.hom ⊗ₘ eJ.hom)
    rw [Category.assoc, affinePresentationReconstructionFreeTensorMap_basis V I J i j]
    simp only [g, Category.assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id, Category.comp_id]
  change E.map t ≫ (T ≫ affinePresentationReconstructionFreeTensorInv V I J) =
    E.map t ≫ 𝟙 _
  erw [← Category.assoc, hf]
  simp only [Category.assoc]
  rw [affinePresentationReconstructionFreeTensorInv_ι V I J i j]
  simp only [affinePresentationCoefficientTensorMul, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Category.comp_id]
  rfl

/-- The free reconstruction tensor isomorphism retains the original forward map
and the independently constructed reverse. -/
def affinePresentationReconstructionFreeTensorIso {S : Scheme.{u}} {X : AlgebraicSpace S}
    (V : smallEtaleSite X) [IsAffine V.left.left] (I J : Type u) :
    (affinePresentationReconstruction V).obj
      (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V) ⊗
        ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) ≅
    (affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V)) ⊗
      (affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) where
  hom := affinePresentationReconstructionTensorMap V _ _
  inv := affinePresentationReconstructionFreeTensorInv V I J
  hom_inv_id := affinePresentationReconstructionFreeTensorMap_inv V I J
  inv_hom_id := affinePresentationReconstructionFreeTensorInv_hom V I J

/-- Naturality of the explicit free reverse for arbitrary linear maps between
standard free modules, including maps with nontrivial linear-combination columns. -/
@[reassoc]
theorem affinePresentationReconstructionFreeTensorInv_naturality {S : Scheme.{u}} {X : AlgebraicSpace S}
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (a : ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V))
    (b : ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V)) :
    affinePresentationReconstructionFreeTensorInv V I J ≫
        (affinePresentationReconstruction V).map (a ⊗ₘ b) =
      ((affinePresentationReconstruction V).map a ⊗ₘ
        (affinePresentationReconstruction V).map b) ≫
          affinePresentationReconstructionFreeTensorInv V K L := by
  apply (cancel_mono (affinePresentationReconstructionFreeTensorIso V K L).hom).mp
  change (affinePresentationReconstructionFreeTensorInv V I J ≫
      (affinePresentationReconstruction V).map (a ⊗ₘ b)) ≫
        affinePresentationReconstructionTensorMap V _ _ =
    (((affinePresentationReconstruction V).map a ⊗ₘ
      (affinePresentationReconstruction V).map b) ≫
        affinePresentationReconstructionFreeTensorInv V K L) ≫
          affinePresentationReconstructionTensorMap V _ _
  rw [Category.assoc, affinePresentationReconstructionTensorMap_naturality]
  simp only [← Category.assoc, affinePresentationReconstructionFreeTensorInv_hom, Category.id_comp]
  simp only [Category.assoc, affinePresentationReconstructionFreeTensorInv_hom, Category.comp_id]

/-! ## Descent of the free reverse through both relation cokernels

The tensor cokernel cofork performs the two successive cokernel descents.
Its universal property uses preservation by tensor in each variable; it does
not use exactness of evaluation or invertibility of the general comparison.
-/
section CokernelTensorDescent

/-- The pairing before imposing either family of relations. -/
def affinePresentationCokernelTensorFreePairing
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    (affinePresentationReconstruction V).obj (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V)) ⊗ (affinePresentationReconstruction V).obj (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) ⟶ (affinePresentationReconstruction V).obj (cokernel rP ⊗ cokernel rQ) :=
  affinePresentationReconstructionFreeTensorInv V I J ≫
    (affinePresentationReconstruction V).map (cokernel.π rP ⊗ₘ cokernel.π rQ)

@[reassoc]
theorem affinePresentationCokernelTensorFreePairing_relation_left
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    ((affinePresentationReconstruction V).map rP ▷ (affinePresentationReconstruction V).obj (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V))) ≫
      affinePresentationCokernelTensorFreePairing V rP rQ = 0 := by
  letI := affinePresentationReconstruction_preservesZeroMorphisms V
  unfold affinePresentationCokernelTensorFreePairing
  have h := affinePresentationReconstructionFreeTensorInv_naturality V rP (𝟙 (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)))
  erw [CategoryTheory.Functor.map_id] at h
  rw [← tensorHom_id, ← Category.assoc, ← h, Category.assoc, ← Functor.map_comp]
  rw [tensorHom_comp_tensorHom, cokernel.condition, Category.id_comp,
    CategoryTheory.MonoidalPreadditive.zero_tensor,
    CategoryTheory.Functor.map_zero, comp_zero]

@[reassoc]
theorem affinePresentationCokernelTensorFreePairing_relation_right
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    ((affinePresentationReconstruction V).obj (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V)) ◁ (affinePresentationReconstruction V).map rQ) ≫
      affinePresentationCokernelTensorFreePairing V rP rQ = 0 := by
  letI := affinePresentationReconstruction_preservesZeroMorphisms V
  unfold affinePresentationCokernelTensorFreePairing
  have h := affinePresentationReconstructionFreeTensorInv_naturality V (𝟙 (ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))) rQ
  erw [CategoryTheory.Functor.map_id] at h
  rw [← id_tensorHom, ← Category.assoc, ← h, Category.assoc, ← Functor.map_comp]
  rw [tensorHom_comp_tensorHom, cokernel.condition, Category.id_comp,
    CategoryTheory.MonoidalPreadditive.tensor_zero,
    CategoryTheory.Functor.map_zero, comp_zero]

/-- The tensor of the two reconstructed module cokernels is the cokernel
of the two relation families. `isColimitTensor` descends one variable at a time. -/
def affinePresentationCokernelTensorIsColimit
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    IsColimit ((affinePresentationReconstructionCokernelCofork V rP).tensor
      (affinePresentationReconstructionCokernelCofork V rQ)) := by
  letI := affinePresentationTensorRightPreserves (ofOver V.left) ((affinePresentationReconstruction V).obj (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)))
  letI := affinePresentationTensorRightPreserves (ofOver V.left) ((affinePresentationReconstruction V).obj (ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V)))
  letI := affinePresentationTensorLeftPreserves (ofOver V.left)
    (affinePresentationReconstructionCokernelCofork V rP).pt
  letI : PreservesColimitsOfSize.{0, 0}
      (tensorRight ((affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)))) :=
    preservesSmallestColimits_of_preservesColimits _
  letI : PreservesColimitsOfSize.{0, 0}
      (tensorRight ((affinePresentationReconstruction V).obj
        (ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V)))) :=
    preservesSmallestColimits_of_preservesColimits _
  letI : PreservesColimitsOfSize.{0, 0}
      (tensorLeft (affinePresentationReconstructionCokernelCofork V rP).pt) :=
    preservesSmallestColimits_of_preservesColimits _
  exact CokernelCofork.isColimitTensor
    (affinePresentationReconstructionCokernelIsColimit V rP)
    (affinePresentationReconstructionCokernelIsColimit V rQ)

/-- The actual double cokernel reverse, obtained by the two cokernel universal
properties, with no general tensor invertibility certificate as input. -/
def affinePresentationCokernelTensorInv
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    (affinePresentationReconstruction V).obj (cokernel rP) ⊗ (affinePresentationReconstruction V).obj (cokernel rQ) ⟶
      (affinePresentationReconstruction V).obj (cokernel rP ⊗ cokernel rQ) :=
  (affinePresentationCokernelTensorIsColimit V rP rQ).desc
    (CokernelCofork.ofπ (affinePresentationCokernelTensorFreePairing V rP rQ) (by
      apply coprod.hom_ext <;> simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, comp_zero]
      · exact affinePresentationCokernelTensorFreePairing_relation_left V rP rQ
      · exact affinePresentationCokernelTensorFreePairing_relation_right V rP rQ))

/-- Double quotient computation: the descended reverse is the free reverse
followed by reconstruction of the two actual quotient projections. -/
@[reassoc]
theorem affinePresentationCokernelTensorInv_π
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    ((affinePresentationReconstruction V).map (cokernel.π rP) ⊗ₘ (affinePresentationReconstruction V).map (cokernel.π rQ)) ≫
      affinePresentationCokernelTensorInv V rP rQ =
        affinePresentationCokernelTensorFreePairing V rP rQ :=
  (affinePresentationCokernelTensorIsColimit V rP rQ).fac _ WalkingParallelPair.one

/-- The descended inverse followed by the original comparison is the identity.
The proof uses the double cokernel universal property and the free inverse law. -/
@[reassoc]
theorem affinePresentationCokernelTensorInv_hom
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    affinePresentationCokernelTensorInv V rP rQ ≫
      affinePresentationReconstructionTensorMap V (cokernel rP) (cokernel rQ) = 𝟙 _ := by
  apply Cofork.IsColimit.hom_ext (affinePresentationCokernelTensorIsColimit V rP rQ)
  change ((affinePresentationReconstruction V).map (cokernel.π rP) ⊗ₘ (affinePresentationReconstruction V).map (cokernel.π rQ)) ≫ _ =
    ((affinePresentationReconstruction V).map (cokernel.π rP) ⊗ₘ (affinePresentationReconstruction V).map (cokernel.π rQ)) ≫ 𝟙 _
  rw [← Category.assoc, affinePresentationCokernelTensorInv_π]
  unfold affinePresentationCokernelTensorFreePairing
  rw [Category.assoc, affinePresentationReconstructionTensorMap_naturality]
  simp only [← Category.assoc, affinePresentationReconstructionFreeTensorInv_hom,
    Category.id_comp, Category.comp_id]

/-- The original comparison followed by the descended reverse is the identity.
Here the ordinary tensor cokernel is mapped by reconstruction. -/
@[reassoc]
theorem affinePresentationCokernelTensorMap_inv
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    affinePresentationReconstructionTensorMap V (cokernel rP) (cokernel rQ) ≫
      affinePresentationCokernelTensorInv V rP rQ = 𝟙 _ := by
  letI := affinePresentationReconstruction_preservesZeroMorphisms V
  letI : PreservesColimitsOfSize.{0, 0} (affinePresentationReconstruction V) :=
    affinePresentationReconstruction_preservesColimits V
  let cP := CokernelCofork.ofπ (cokernel.π rP) (cokernel.condition rP)
  let cQ := CokernelCofork.ofπ (cokernel.π rQ) (cokernel.condition rQ)
  let h := CokernelCofork.isColimitTensor (cokernelIsCokernel rP) (cokernelIsCokernel rQ)
  apply Cofork.IsColimit.hom_ext ((cP.tensor cQ).mapIsColimit h (affinePresentationReconstruction V))
  change (affinePresentationReconstruction V).map (cokernel.π rP ⊗ₘ cokernel.π rQ) ≫ _ =
    (affinePresentationReconstruction V).map (cokernel.π rP ⊗ₘ cokernel.π rQ) ≫ 𝟙 _
  rw [← Category.assoc, affinePresentationReconstructionTensorMap_naturality,
    Category.assoc, affinePresentationCokernelTensorInv_π]
  unfold affinePresentationCokernelTensorFreePairing
  simp only [← Category.assoc, affinePresentationReconstructionFreeTensorMap_inv,
    Category.id_comp, Category.comp_id]

/-- Double cokernel reconstruction tensor comparison with a constructed reverse. -/
def affinePresentationCokernelTensorIso
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) :
    (affinePresentationReconstruction V).obj (cokernel rP ⊗ cokernel rQ) ≅
      (affinePresentationReconstruction V).obj (cokernel rP) ⊗ (affinePresentationReconstruction V).obj (cokernel rQ) where
  hom := affinePresentationReconstructionTensorMap V _ _
  inv := affinePresentationCokernelTensorInv V rP rQ
  hom_inv_id := affinePresentationCokernelTensorMap_inv V rP rQ
  inv_hom_id := affinePresentationCokernelTensorInv_hom V rP rQ

/-- Generator pair computation before passing to the two quotients. -/
@[reassoc]
theorem affinePresentationCokernelTensorInv_ι
    (V : smallEtaleSite X) [IsAffine V.left.left] {I J K L : Type u}
    (rP : ModuleCat.of (affinePresentationRing V) (K →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (I →₀ affinePresentationRing V))
    (rQ : ModuleCat.of (affinePresentationRing V) (L →₀ affinePresentationRing V) ⟶
      ModuleCat.of (affinePresentationRing V) (J →₀ affinePresentationRing V)) (i : I) (j : J) :
    ((SheafOfModules.ιFree i ≫ (affinePresentationReconstructionFreeIso V I).inv ≫
        (affinePresentationReconstruction V).map (cokernel.π rP)) ⊗ₘ
      (SheafOfModules.ιFree j ≫ (affinePresentationReconstructionFreeIso V J).inv ≫
        (affinePresentationReconstruction V).map (cokernel.π rQ))) ≫ affinePresentationCokernelTensorInv V rP rQ =
    affinePresentationCoefficientTensorMul (ofOver V.left) ≫
      (affinePresentationCoefficientIso V).inv ≫
        (affinePresentationReconstruction V).map (affinePresentationFreeTensorBasisMap V I J i j) ≫
          (affinePresentationReconstruction V).map (cokernel.π rP ⊗ₘ cokernel.π rQ) := by
  rw [← Category.assoc, ← Category.assoc, ← tensorHom_comp_tensorHom,
    Category.assoc, affinePresentationCokernelTensorInv_π]
  unfold affinePresentationCokernelTensorFreePairing
  rw [← Category.assoc, affinePresentationReconstructionFreeTensorInv_ι]
  simp only [Category.assoc]

end CokernelTensorDescent

end FreeTensorReconstruction

/-! ## The canonical free presentation of an arbitrary module -/
section StandardTensorPresentation
variable (V : smallEtaleSite X)
local notation "R" => affinePresentationRing V
local notation "E" => affinePresentationReconstruction V

/-- The augmentation of the free module indexed by all elements of `P`. -/
def affinePresentationStandardAugmentation (P : ModuleCat R) :
    ModuleCat.of R (P →₀ R) ⟶ P :=
  ModuleCat.ofHom (Finsupp.linearCombination R (fun p : P ↦ p))

/-- The free relation module is indexed by elements of the augmentation kernel. -/
def affinePresentationStandardRelation (P : ModuleCat R) :
    ModuleCat.of R ((LinearMap.ker (affinePresentationStandardAugmentation V P).hom) →₀ R) ⟶
      ModuleCat.of R (P →₀ R) :=
  ModuleCat.ofHom ((LinearMap.ker (affinePresentationStandardAugmentation V P).hom).subtype.comp
    (Finsupp.linearCombination R (fun k ↦ k)))

theorem affinePresentationStandardAugmentation_surjective (P : ModuleCat R) :
    Function.Surjective (affinePresentationStandardAugmentation V P).hom := by
  intro p
  exact ⟨Finsupp.single p 1, by simp [affinePresentationStandardAugmentation]⟩

theorem affinePresentationStandardRelation_exact (P : ModuleCat R) :
    Function.Exact (affinePresentationStandardRelation V P).hom
      (affinePresentationStandardAugmentation V P).hom := by
  rw [LinearMap.exact_iff]
  ext x
  constructor
  · intro hx
    refine ⟨Finsupp.single ⟨x, hx⟩ 1, ?_⟩
    simp [affinePresentationStandardRelation]
  · rintro ⟨y, rfl⟩
    exact (Finsupp.linearCombination R (fun k :
      LinearMap.ker (affinePresentationStandardAugmentation V P).hom ↦ k) y).property

/-- The standard cokernel is identified with the given module by its actual
augmentation. Both directions come from cokernel universal properties. -/
def affinePresentationStandardCokernelIso (P : ModuleCat R) :
    cokernel (affinePresentationStandardRelation V P) ≅ P :=
  (cokernelIsCokernel (affinePresentationStandardRelation V P)).coconePointUniqueUpToIso
    (ModuleCat.isColimitCokernelCofork _ _
      (affinePresentationStandardRelation_exact V P)
      (affinePresentationStandardAugmentation_surjective V P))

variable [IsAffine V.left.left]

/-- Transport of the double cokernel construction to arbitrary modules. -/
def affinePresentationExplicitReconstructionTensorIso (P Q : ModuleCat R) :
    (affinePresentationReconstruction V).obj (P ⊗ Q) ≅ (affinePresentationReconstruction V).obj P ⊗ (affinePresentationReconstruction V).obj Q :=
  (affinePresentationReconstruction V).mapIso (tensorIso (affinePresentationStandardCokernelIso V P).symm
    (affinePresentationStandardCokernelIso V Q).symm) ≪≫
  affinePresentationCokernelTensorIso V
    (affinePresentationStandardRelation V P) (affinePresentationStandardRelation V Q) ≪≫
  tensorIso ((affinePresentationReconstruction V).mapIso (affinePresentationStandardCokernelIso V P))
    ((affinePresentationReconstruction V).mapIso (affinePresentationStandardCokernelIso V Q))

/-- The transported forward comparison is the original comparison by naturality. -/
theorem affinePresentationExplicitReconstructionTensorIso_hom (P Q : ModuleCat R) :
    (affinePresentationExplicitReconstructionTensorIso V P Q).hom =
      affinePresentationReconstructionTensorMap V P Q := by
  change (affinePresentationReconstruction V).map (_ ⊗ₘ _) ≫ affinePresentationReconstructionTensorMap V _ _ ≫
    ((affinePresentationReconstruction V).map _ ⊗ₘ (affinePresentationReconstruction V).map _) = _
  rw [affinePresentationReconstructionTensorMap_naturality_assoc]
  simp only [Category.assoc, tensorHom_comp_tensorHom, ← Functor.map_comp,
    Iso.symm_hom, Iso.inv_hom_id]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id, Category.comp_id]

/-- The general reverse retains the double cokernel descent as its data source. -/
def affinePresentationReconstructionTensorInv (P Q : ModuleCat R) :
    (affinePresentationReconstruction V).obj P ⊗ (affinePresentationReconstruction V).obj Q ⟶ (affinePresentationReconstruction V).obj (P ⊗ Q) :=
  (affinePresentationExplicitReconstructionTensorIso V P Q).inv

@[reassoc]
theorem affinePresentationReconstructionTensorInv_hom (P Q : ModuleCat R) :
    affinePresentationReconstructionTensorInv V P Q ≫
      affinePresentationReconstructionTensorMap V P Q = 𝟙 _ := by
  rw [← affinePresentationExplicitReconstructionTensorIso_hom]
  exact (affinePresentationExplicitReconstructionTensorIso V P Q).inv_hom_id

@[reassoc]
theorem affinePresentationReconstructionTensorMap_inv (P Q : ModuleCat R) :
    affinePresentationReconstructionTensorMap V P Q ≫
      affinePresentationReconstructionTensorInv V P Q = 𝟙 _ := by
  rw [← affinePresentationExplicitReconstructionTensorIso_hom]
  exact (affinePresentationExplicitReconstructionTensorIso V P Q).hom_inv_id

/-- Computation on arbitrary free generators, including the two specified
presentation quotient maps after their free-coordinate identifications. -/
@[reassoc]
theorem affinePresentationReconstructionTensorInv_free
    {I J : Type u} {P Q : ModuleCat R}
    (a : ModuleCat.of R (I →₀ R) ⟶ P) (b : ModuleCat.of R (J →₀ R) ⟶ Q) :
    ((affinePresentationReconstruction V).map a ⊗ₘ (affinePresentationReconstruction V).map b) ≫ affinePresentationReconstructionTensorInv V P Q =
      affinePresentationReconstructionFreeTensorInv V I J ≫ (affinePresentationReconstruction V).map (a ⊗ₘ b) := by
  apply (cancel_mono (affinePresentationExplicitReconstructionTensorIso V P Q).hom).mp
  rw [affinePresentationExplicitReconstructionTensorIso_hom]
  rw [Category.assoc, affinePresentationReconstructionTensorInv_hom,
    Category.comp_id, Category.assoc, affinePresentationReconstructionTensorMap_naturality]
  simp only [← Category.assoc, affinePresentationReconstructionFreeTensorInv_hom,
    Category.id_comp]

end StandardTensorPresentation

/- The comparison is the fixed map above; its invertibility is a separate
propositional certificate. -/
theorem affinePresentationReconstructionTensorMap_isIso
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat (affinePresentationRing V)) :
    IsIso (affinePresentationReconstructionTensorMap V P Q) := by
  rw [← affinePresentationExplicitReconstructionTensorIso_hom V P Q]
  infer_instance

/-- The canonical reconstruction tensor isomorphism, with the forward map
the transpose of the explicit section pairing. -/
noncomputable def affinePresentationReconstructionTensorIso
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat (affinePresentationRing V)) :
    (affinePresentationReconstruction V).obj (P ⊗ Q) ≅
      (affinePresentationReconstruction V).obj P ⊗
        (affinePresentationReconstruction V).obj Q :=
  @asIso _ _ _ _ (affinePresentationReconstructionTensorMap V P Q)
    (affinePresentationReconstructionTensorMap_isIso V P Q)

/-- The legacy isomorphism agrees with the constructed double cokernel isomorphism. -/
theorem affinePresentationReconstructionTensorIso_eq_explicit
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat (affinePresentationRing V)) :
    affinePresentationReconstructionTensorIso V P Q =
      affinePresentationExplicitReconstructionTensorIso V P Q := by
  apply Iso.ext
  exact (affinePresentationExplicitReconstructionTensorIso_hom V P Q).symm

@[simp]
theorem affinePresentationReconstructionTensorIso_hom
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat (affinePresentationRing V)) :
    (affinePresentationReconstructionTensorIso V P Q).hom =
      affinePresentationReconstructionTensorMap V P Q := rfl

@[reassoc (attr := simp)]
theorem affinePresentationReconstructionTensorIso_hom_inv
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat (affinePresentationRing V)) :
    affinePresentationReconstructionTensorMap V P Q ≫
        (affinePresentationReconstructionTensorIso V P Q).inv = 𝟙 _ :=
  (affinePresentationReconstructionTensorIso V P Q).hom_inv_id

@[reassoc (attr := simp)]
theorem affinePresentationReconstructionTensorIso_inv_hom
    (V : smallEtaleSite X) [IsAffine V.left.left]
    (P Q : ModuleCat (affinePresentationRing V)) :
    (affinePresentationReconstructionTensorIso V P Q).inv ≫
        affinePresentationReconstructionTensorMap V P Q = 𝟙 _ :=
  (affinePresentationReconstructionTensorIso V P Q).inv_hom_id

/-! The same comparison with the two designated module cokernels explicit in
the public type. -/
noncomputable def affinePresentationCokernelReconstructionTensorIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    (affinePresentationReconstruction V).obj
        (affinePresentationModule D i f ⊗ affinePresentationModule E j g) ≅
      (affinePresentationReconstruction V).obj (affinePresentationModule D i f) ⊗
        (affinePresentationReconstruction V).obj (affinePresentationModule E j g) :=
  affinePresentationReconstructionTensorIso V (affinePresentationModule D i f)
    (affinePresentationModule E j g)

theorem affinePresentationCokernelReconstructionTensorIso_hom
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    (affinePresentationCokernelReconstructionTensorIso D E i j f g).hom =
      affinePresentationReconstructionTensorMap V
        (affinePresentationModule D i f) (affinePresentationModule E j g) := rfl

/-- The quotient projection of the specified presentation in native free coordinates. -/
def affinePresentationCoordinateQuotient (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    ModuleCat.of (affinePresentationRing V)
      ((affinePresentationChart D i f).generators.I →₀ affinePresentationRing V) ⟶
        affinePresentationModule D i f :=
  (affinePresentationFreeCoordinates V _).toModuleIso.inv ≫
    cokernel.π (affinePresentationRelation D i f)

/-- The coordinate quotient retains the original designated generator classes. -/
@[simp]
theorem affinePresentationCoordinateQuotient_single (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    (a : (D.presentation i).generators.I) :
    affinePresentationCoordinateQuotient D i f (Finsupp.single a 1) =
      affinePresentationGenerator D i f a :=
  (affinePresentationGenerator_eq_single D i f a).symm

/-- The actual relations vanish after the coordinate quotient. -/
@[reassoc]
theorem affinePresentationCoordinateQuotient_relation (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i) :
    ((affinePresentationFreeCoordinates V _).toModuleIso.inv ≫
      affinePresentationRelation D i f ≫
        (affinePresentationFreeCoordinates V _).toModuleIso.hom) ≫
          affinePresentationCoordinateQuotient D i f = 0 := by
  simp only [affinePresentationCoordinateQuotient, Category.assoc,
    Iso.hom_inv_id_assoc, cokernel.condition, comp_zero]

/-- The explicit reverse for the two designated module cokernels. -/
def affinePresentationSpecifiedCokernelTensorInv
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :=
  affinePresentationReconstructionTensorInv V
    (affinePresentationModule D i f) (affinePresentationModule E j g)

/-- Identification with the inverse in the original public API. -/
theorem affinePresentationSpecifiedCokernelTensorInv_eq_inv
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    affinePresentationSpecifiedCokernelTensorInv D E i j f g =
      (affinePresentationCokernelReconstructionTensorIso D E i j f g).inv := by
  change (affinePresentationExplicitReconstructionTensorIso V _ _).inv =
    (affinePresentationReconstructionTensorIso V _ _).inv
  rw [affinePresentationReconstructionTensorIso_eq_explicit]

/-- Double quotient computation for the specified input presentations. -/
@[reassoc]
theorem affinePresentationSpecifiedCokernelTensorInv_π
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    ((affinePresentationReconstruction V).map (affinePresentationCoordinateQuotient D i f) ⊗ₘ
      (affinePresentationReconstruction V).map (affinePresentationCoordinateQuotient E j g)) ≫
        affinePresentationSpecifiedCokernelTensorInv D E i j f g =
      affinePresentationReconstructionFreeTensorInv V _ _ ≫
        (affinePresentationReconstruction V).map
          (affinePresentationCoordinateQuotient D i f ⊗ₘ
            affinePresentationCoordinateQuotient E j g) :=
  affinePresentationReconstructionTensorInv_free V _ _

/-- Reverse generator computation for the two specified cokernels. -/
@[reassoc]
theorem affinePresentationSpecifiedCokernelTensorInv_ι
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j)
    (a : (affinePresentationChart D i f).generators.I)
    (b : (affinePresentationChart E j g).generators.I) :
    ((SheafOfModules.ιFree a ≫ (affinePresentationReconstructionFreeIso V _).inv ≫
        (affinePresentationReconstruction V).map (affinePresentationCoordinateQuotient D i f)) ⊗ₘ
      (SheafOfModules.ιFree b ≫ (affinePresentationReconstructionFreeIso V _).inv ≫
        (affinePresentationReconstruction V).map (affinePresentationCoordinateQuotient E j g))) ≫
      affinePresentationSpecifiedCokernelTensorInv D E i j f g =
    affinePresentationCoefficientTensorMul (ofOver V.left) ≫
      (affinePresentationCoefficientIso V).inv ≫
        (affinePresentationReconstruction V).map (affinePresentationFreeTensorBasisMap V _ _ a b) ≫
          (affinePresentationReconstruction V).map
            (affinePresentationCoordinateQuotient D i f ⊗ₘ
              affinePresentationCoordinateQuotient E j g) := by
  rw [← Category.assoc, ← Category.assoc, ← tensorHom_comp_tensorHom,
    Category.assoc, affinePresentationSpecifiedCokernelTensorInv_π]
  rw [← Category.assoc, affinePresentationReconstructionFreeTensorInv_ι]
  simp only [Category.assoc]

/-- The constructed comparison with the tensor of the actual two input modules. -/
def affinePresentationInputTensorIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    (affinePresentationReconstruction V).obj
        (affinePresentationModule D i f ⊗ affinePresentationModule E j g) ≅
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊗
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N) :=
  affinePresentationExplicitReconstructionTensorIso V _ _ ≪≫
    tensorIso (affinePresentationComparisonIso D i f) (affinePresentationComparisonIso E j g)

/-- The actual input comparison retains the original forward tensor map. -/
theorem affinePresentationInputTensorIso_hom
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    (affinePresentationInputTensorIso D E i j f g).hom =
      affinePresentationReconstructionTensorMap V _ _ ≫
        (affinePresentationComparison D i f ⊗ₘ affinePresentationComparison E j g) := by
  change (affinePresentationExplicitReconstructionTensorIso V _ _).hom ≫ _ = _
  rw [affinePresentationExplicitReconstructionTensorIso_hom]
  rfl

/-- On the two designated free generators, the transpose of the comparison
is the original reconstruction-unit pairing. -/
@[simp]
theorem affinePresentationCokernelReconstructionTensorIso_generator
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j)
    (a : (D.presentation i).generators.I) (b : (E.presentation j).generators.I) :
    ((affinePresentationReconstructionAdjunction V).homEquiv _ _
      (affinePresentationCokernelReconstructionTensorIso D E i j f g).hom).hom
        (affinePresentationGenerator D i f a ⊗ₜ[affinePresentationRing V]
          affinePresentationGenerator E j g b) =
      affinePresentationReconstructionTensorPairing V
        (affinePresentationModule D i f) (affinePresentationModule E j g)
        (affinePresentationGenerator D i f a) (affinePresentationGenerator E j g b) := by
  rw [affinePresentationCokernelReconstructionTensorIso_hom,
    affinePresentationReconstructionTensorMap_transpose]
  exact affinePresentationReconstructionTensorSections_tmul V
    (affinePresentationModule D i f) (affinePresentationModule E j g)
    (affinePresentationGenerator D i f a) (affinePresentationGenerator E j g b)


/-- The local tensor comparison is induced by the original section pairing,
precomposed with the two specified quotient-to-sections maps. -/
def affinePresentationTensorToSections
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    affinePresentationModule D i f ⊗ affinePresentationModule E j g ⟶
      (affinePresentationEvaluation V).obj
        (((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊗
          ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)) :=
  ModuleCat.ofHom (R := affinePresentationRing V)
    (X := ModuleCat.of (affinePresentationRing V)
      (TensorProduct (affinePresentationRing V)
        (affinePresentationModule D i f) (affinePresentationModule E j g)))
    (Y := (affinePresentationEvaluation V).obj
      (((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊗
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)))
    (TensorProduct.lift
    (((restrictTensorBilinear
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).app
        (op ⊤)).compl₁₂
          (affinePresentationToSections D i f).hom
          (affinePresentationToSections E j g).hom))

/-- Identification with the original bilinear pairing on every pure tensor. -/
@[simp]
theorem affinePresentationTensorToSections_tmul
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j)
    (p : affinePresentationModule D i f) (q : affinePresentationModule E j g) :
    affinePresentationTensorToSections D E i j f g
        (p ⊗ₜ[affinePresentationRing V] q) =
      (restrictTensorBilinear
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).app
          (op ⊤) (affinePresentationToSections D i f p)
            (affinePresentationToSections E j g q) := by
  rfl

/-- The local section comparison factors through the original, specified
restriction comparison. This identifies the forward map before using any
invertibility certificate. -/
theorem affinePresentationTensorToSections_factor
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    (affinePresentationToSections D i f ⊗ₘ affinePresentationToSections E j g) ≫
      (SheafOfModules.RingedSite.tensorSectionComparison V.left.left.sheaf
        ((restrictToScheme V.left).obj
          ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M))
        ((restrictToScheme V.left).obj
          ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N))).app
            (op ⊤) ≫
      (SheafOfModules.evaluation V.left.left.ringCatSheaf (op ⊤)).map
        (restrictTensorLax
          ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
          ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)) =
      affinePresentationTensorToSections D E i j f g := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p q
  exact restrictTensorLax_tensorSection
    ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
    ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)
    (op ⊤) (affinePresentationToSections D i f p)
      (affinePresentationToSections E j g q)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
/-- The specified tensor comparison after affine étale refinement uses
the actual scalar extensions of the two designated cokernels. This formula
holds for arbitrary elements of those scalar extensions. -/
theorem affinePresentationTensorToSections_baseChange
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (a : W ⟶ V)
    (p : (ModuleCat.extendScalars (affinePresentationRingMap a).hom).obj
      (affinePresentationModule D i f))
    (q : (ModuleCat.extendScalars (affinePresentationRingMap a).hom).obj
      (affinePresentationModule E j g)) :
    affinePresentationTensorToSections D E i j (a ≫ f) (a ≫ g)
      (affinePresentationModuleBaseChangeMap D i f a p ⊗ₜ[affinePresentationRing W]
        affinePresentationModuleBaseChangeMap E j g a q) =
      (restrictTensorBilinear
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj N)).app (op ⊤)
          (affinePresentationTensorComparison D i f a
            ((ModuleCat.extendScalars (affinePresentationRingMap a).hom).map
              (affinePresentationToSections D i f) p))
          (affinePresentationTensorComparison E j g a
            ((ModuleCat.extendScalars (affinePresentationRingMap a).hom).map
              (affinePresentationToSections E j g) q)) := by
  refine (affinePresentationTensorToSections_tmul D E i j (a ≫ f) (a ≫ g)
    (affinePresentationModuleBaseChangeMap D i f a p)
    (affinePresentationModuleBaseChangeMap E j g a q)).trans ?_
  exact congrArg₂
    (fun x y ↦ (restrictTensorBilinear
      ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)
      ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj N)).app (op ⊤) x y)
    (CategoryTheory.congr_fun (affinePresentationModuleBaseChangeMap_toSections D i f a) p)
    (CategoryTheory.congr_fun (affinePresentationModuleBaseChangeMap_toSections E j g a) q)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
/-- The local section map is the transpose of the specified reconstruction
comparison followed by the two input comparisons. -/
theorem affinePresentationTensorToSections_transpose
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    (affinePresentationReconstructionAdjunction V).homEquiv _ _
      (affinePresentationReconstructionTensorMap V
        (affinePresentationModule D i f) (affinePresentationModule E j g) ≫
        (affinePresentationComparison D i f ⊗ₘ affinePresentationComparison E j g)) =
      affinePresentationTensorToSections D E i j f g := by
  rw [Adjunction.homEquiv_naturality_right,
    affinePresentationReconstructionTensorMap_transpose]
  have hD := affinePresentationComparison_reconstructionTranspose D i f
  have hE := affinePresentationComparison_reconstructionTranspose E j g
  rw [Adjunction.homEquiv_unit] at hD hE
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro p q
  change ((affinePresentationEvaluation V).map
      (affinePresentationComparison D i f ⊗ₘ affinePresentationComparison E j g))
      ((restrictTensorBilinear
        ((affinePresentationReconstruction V).obj (affinePresentationModule D i f))
        ((affinePresentationReconstruction V).obj (affinePresentationModule E j g))).app
          (op ⊤)
        (((affinePresentationReconstructionAdjunction V).unit.app (affinePresentationModule D i f)).hom p)
        (((affinePresentationReconstructionAdjunction V).unit.app (affinePresentationModule E j g)).hom q)) =
    (restrictTensorBilinear
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).app (op ⊤)
      (affinePresentationToSections D i f p) (affinePresentationToSections E j g q)
  calc
    _ = (restrictTensorBilinear
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).app (op ⊤)
        (((affinePresentationEvaluation V).map (affinePresentationComparison D i f))
          (((affinePresentationReconstructionAdjunction V).unit.app (affinePresentationModule D i f)).hom p))
        (((affinePresentationEvaluation V).map (affinePresentationComparison E j g))
          (((affinePresentationReconstructionAdjunction V).unit.app (affinePresentationModule E j g)).hom q)) :=
      Modules.restrictTensorBilinear_naturality (affinePresentationComparison D i f)
        (affinePresentationComparison E j g) (op ⊤) _ _
    _ = _ := congrArg₂
      (fun x y ↦ (restrictTensorBilinear
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).app
          (op ⊤) x y)
      (CategoryTheory.congr_fun hD p) (CategoryTheory.congr_fun hE q)

/-- Local invertibility needs only the refining chart to be affine.
This certificate concerns the specified section pairing, not an arbitrary
isomorphism between the source and target. -/
theorem affinePresentationTensorToSections_isIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    IsIso (affinePresentationTensorToSections D E i j f g) := by
  rw [← affinePresentationTensorToSections_transpose D E i j f g,
    Adjunction.homEquiv_unit]
  letI := affinePresentationReconstructionTensorMap_isIso V
    (affinePresentationModule D i f) (affinePresentationModule E j g)
  letI : IsIso (affinePresentationComparison D i f) :=
    (affinePresentationComparisonIso D i f).isIso_hom
  letI : IsIso (affinePresentationComparison E j g) :=
    (affinePresentationComparisonIso E j g).isIso_hom
  letI := affinePresentationReconstructionUnit_isIso V
    (affinePresentationModule D i f ⊗ affinePresentationModule E j g)
  infer_instance

/-- Local certification already detects epimorphy of the specified restriction
comparison on the common affine chart. This does not use the global
`restrictTensorLax_isIso` instance. -/
theorem affinePresentationRestrictTensorLax_epi
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    Epi ((SheafOfModules.evaluation V.left.left.ringCatSheaf (op ⊤)).map
      (restrictTensorLax
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N))) := by
  letI := affinePresentationTensorToSections_isIso D E i j f g
  exact epi_of_epi_fac (by
    simpa only [← Category.assoc] using
      affinePresentationTensorToSections_factor D E i j f g)

/-- The scheme tensor-section comparison on the actual affine chart is
invertible. Quasi-coherence is supplied by the two input presentations. -/
theorem affinePresentationTensorSectionComparison_isIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData)
    (V : smallEtaleSite X) [IsAffine V.left.left] :
    IsIso ((SheafOfModules.RingedSite.tensorSectionComparison V.left.left.sheaf
      ((restrictToScheme V.left).obj
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M))
      ((restrictToScheme V.left).obj
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N))).app (op ⊤)) := by
  letI : M.IsQuasicoherent := D.isQuasicoherent
  letI : N.IsQuasicoherent := E.isQuasicoherent
  let A := (restrictToScheme V.left).obj
    ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
  let B := (restrictToScheme V.left).obj
    ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective
    ((SheafOfModules.RingedSite.tensorSectionComparison V.left.left.sheaf A B).app (op ⊤)).hom
  rw [← Scheme.Modules.Affine.tensorMap_eq_tensorSectionComparison
    ⟨⊤, isAffineOpen_top V.left.left⟩ A B]
  exact Scheme.Modules.Affine.tensorMap_bijective
    ⟨⊤, isAffineOpen_top V.left.left⟩ A B

/-- Local invertibility of the original restriction comparison, obtained from
its factorization through the two actual affine presentations and the scheme
 tensor-section comparison. No global tensor invertibility is used. -/
theorem affinePresentationRestrictTensorLax_isIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    IsIso ((SheafOfModules.evaluation V.left.left.ringCatSheaf (op ⊤)).map
      (restrictTensorLax
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N))) := by
  letI := affinePresentationToSections_isIso D i f
  letI := affinePresentationToSections_isIso E j g
  letI := affinePresentationTensorSectionComparison_isIso D E V
  letI := affinePresentationTensorToSections_isIso D E i j f g
  exact IsIso.of_isIso_fac_left (by
    simpa only [← Category.assoc] using
      affinePresentationTensorToSections_factor D E i j f g)

/-- In particular, the original comparison is a monomorphism on each common
 affine chart, and also on every further affine étale refinement. -/
theorem affinePresentationRestrictTensorLax_mono
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    Mono ((SheafOfModules.evaluation V.left.left.ringCatSheaf (op ⊤)).map
      (restrictTensorLax
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N))) := by
  letI := affinePresentationRestrictTensorLax_isIso D E i j f g
  infer_instance

/-- The local restriction comparison is invertible as a morphism of scheme
module sheaves, not only on the top open. Affine quasi-coherent reconstruction
reflects the top-section isomorphism. -/
theorem affinePresentationRestrictTensorLax_sheaf_isIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    IsIso (restrictTensorLax
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)) := by
  letI : M.IsQuasicoherent := D.isQuasicoherent
  letI : N.IsQuasicoherent := E.isQuasicoherent
  let A := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M
  let B := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N
  letI : A.IsQuasicoherent := chartModule_isQuasicoherent M V
  letI : B.IsQuasicoherent := chartModule_isQuasicoherent N V
  let hAB : (A ⊗ B).IsQuasicoherent := Modules.isQuasicoherent_tensorObj A B
  let hTarget := Modules.restrictToScheme_isQuasicoherent V.left (A ⊗ B) hAB
  let h := restrictTensorLax A B
  let L := RingedSpace.Module.Associated.functor
    (RingHom.id V.left.left.toRingedSpace.globalSectionsRing)
  let R := V.left.left.toRingedSpace.moduleGlobalSectionsFunctor
  let adj := RingedSpace.Module.Associated.idAdjunction V.left.left.toRingedSpace
  letI : IsIso (R.map h) := affinePresentationRestrictTensorLax_isIso D E i j f g
  letI : IsIso (L.map (R.map h)) := inferInstance
  let P : V.left.left.Modules :=
    (restrictToScheme V.left).obj A ⊗ (restrictToScheme V.left).obj B
  let Q : V.left.left.Modules := (restrictToScheme V.left).obj (A ⊗ B)
  letI : IsIso (adj.counit.app P) :=
    Scheme.Modules.associatedCounit_isIso V.left.left P inferInstance
  have hcQ : IsIso (adj.counit.app Q) :=
    Scheme.Modules.associatedCounit_isIso V.left.left Q hTarget
  letI : IsIso (L.map (R.map h) ≫ adj.counit.app Q) :=
    IsIso.comp_isIso' (inferInstance : IsIso (L.map (R.map h))) hcQ
  have w : adj.counit.app P ≫ h = L.map (R.map h) ≫ adj.counit.app Q :=
    (adj.counit.naturality h).symm
  exact IsIso.of_isIso_fac_left w

/-- On every open of the common affine chart the specified comparison is
bijective on actual sheaf sections. The open itself need not be affine. -/
theorem affinePresentationRestrictTensorLax_bijective
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (U : V.left.left.Opensᵒᵖ) :
    Function.Bijective ((restrictTensorLax
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
      ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).val.app U).hom := by
  letI := affinePresentationRestrictTensorLax_sheaf_isIso D E i j f g
  exact ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation V.left.left.ringCatSheaf U).map
      (restrictTensorLax
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)))

/-- Every further affine étale chart retains local invertibility, with the
same presentations restricted along the actual composite arrows. -/
theorem affinePresentationRestrictTensorLax_refinement_isIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V W : smallEtaleSite X} [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (a : W ⟶ V) :
    IsIso (restrictTensorLax
      ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)
      ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj N)) :=
  affinePresentationRestrictTensorLax_sheaf_isIso D E i j (a ≫ f) (a ≫ g)

/-- Certification on every member of the actual common covering family.
The same statement applied to `c.refine W a` certifies every supplied affine
étale refinement with its unchanged presentation indices. -/
theorem affinePresentationCommonChart.restrictTensorLax_isIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData)
    (c : affinePresentationCommonChart D E) :
    IsIso (restrictTensorLax
      ((@Modules.restrictFunctor S (ofOver c.chart.obj.left) X
        c.chart.obj.hom c.chart.obj.prop).obj M)
      ((@Modules.restrictFunctor S (ofOver c.chart.obj.left) X
        c.chart.obj.hom c.chart.obj.prop).obj N)) := by
  letI : IsAffine c.chart.obj.left.left := c.chart.property
  exact affinePresentationRestrictTensorLax_sheaf_isIso D E c.leftIndex c.rightIndex
    c.leftMap c.rightMap

set_option maxHeartbeats 800000 in
/-- Restriction of the specified local cokernel pairing along any further
étale chart is the original native pairing of the restricted sections. The
refinement is not assumed to be a Zariski open. -/
theorem affinePresentationTensorToSections_etale_refinement
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j)
    (W : smallEtaleSite (ofOver V.left))
    (a : W ⟶ siteObject V.left ⊤)
    (p : affinePresentationModule D i f) (q : affinePresentationModule E j g) :
    let A := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M
    let B := (@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N
    ((A ⊗ B).val.map a.op).hom
      (ofRestrictSection (A ⊗ B)
        (affinePresentationTensorToSections D E i j f g
          (p ⊗ₜ[affinePresentationRing V] q))) =
      RelativeProj.moduleTensorSection A B (U := op W)
        ((A.val.map a.op).hom (ofRestrictSection A (affinePresentationToSections D i f p)))
        ((B.val.map a.op).hom (ofRestrictSection B (affinePresentationToSections E j g q))) := by
  rw [affinePresentationTensorToSections_tmul]
  exact moduleTensorSection_map _ _ a.op _ _

/-- The unique inverse of the fixed local tensor comparison (D1).
Its proof debt is inherited from the reconstruction tensor certificate. -/
def affinePresentationTensorSectionsIso
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    affinePresentationModule D i f ⊗ affinePresentationModule E j g ≅
      (affinePresentationEvaluation V).obj
        (((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⊗
          ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)) :=
  @asIso _ _ _ _ (affinePresentationTensorToSections D E i j f g)
    (affinePresentationTensorToSections_isIso D E i j f g)

/-- Reverse map from actual tensor sections to the specified tensor of cokernels. -/
def affinePresentationTensorFromSections
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :=
  (affinePresentationTensorSectionsIso D E i j f g).inv

@[reassoc (attr := simp)]
theorem affinePresentationTensorToSections_fromSections
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    affinePresentationTensorToSections D E i j f g ≫
        affinePresentationTensorFromSections D E i j f g = 𝟙 _ :=
  (affinePresentationTensorSectionsIso D E i j f g).hom_inv_id

@[reassoc (attr := simp)]
theorem affinePresentationTensorFromSections_toSections
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) :
    affinePresentationTensorFromSections D E i j f g ≫
        affinePresentationTensorToSections D E i j f g = 𝟙 _ :=
  (affinePresentationTensorSectionsIso D E i j f g).inv_hom_id

/-- The inverse recovers a pure tensor from the original section pairing. -/
@[simp]
theorem affinePresentationTensorFromSections_pairing
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j)
    (p : affinePresentationModule D i f) (q : affinePresentationModule E j g) :
    affinePresentationTensorFromSections D E i j f g
      ((restrictTensorBilinear
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj N)).app
          (op ⊤) (affinePresentationToSections D i f p)
            (affinePresentationToSections E j g q)) =
      p ⊗ₜ[affinePresentationRing V] q := by
  rw [← affinePresentationTensorToSections_tmul]
  exact ConcreteCategory.congr_hom
    (affinePresentationTensorToSections_fromSections D E i j f g) _


/-! ### Canonical cross-chart refinement of tensor coordinates -/

set_option maxRecDepth 4096

/-- The actual section restriction, with its coefficient change exposed. -/
def affinePresentationSectionRestriction (M : X.Modules)
    {V W : smallEtaleSite X} (h : W ⟶ V) :
    (affinePresentationEvaluation V).obj
        ((@Modules.restrictFunctor S (ofOver V.left) X V.hom V.prop).obj M) ⟶
      (ModuleCat.restrictScalars (affinePresentationRestrictionRingMap h).hom).obj
        ((affinePresentationEvaluation W).obj
          ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)) :=
  Modules.chartSectionRestriction M h

@[simp]
theorem affinePresentationSectionRestriction_id (M : X.Modules)
    (V : smallEtaleSite X) (x : Modules.chartSectionModule M V) :
    affinePresentationSectionRestriction M (𝟙 V) x = x :=
  Modules.chartSectionRestriction_id M V x

theorem affinePresentationSectionRestriction_comp (M : X.Modules)
    {V W Z : smallEtaleSite X} (h : W ⟶ V) (k : Z ⟶ W)
    (x : Modules.chartSectionModule M V) :
    affinePresentationSectionRestriction M (k ≫ h) x =
      affinePresentationSectionRestriction M k (affinePresentationSectionRestriction M h x) :=
  Modules.chartSectionRestriction_comp M h k x

/-- Presentation coordinates restrict by `e_W.inv ∘ r_M ∘ e_V.hom`. -/
def affinePresentationModuleRestriction (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (h : W ⟶ V) :
    affinePresentationModule D i f ⟶
      (ModuleCat.restrictScalars (affinePresentationRestrictionRingMap h).hom).obj
        (affinePresentationModule D i (h ≫ f)) :=
  (affinePresentationSectionsIso D i f).hom ≫
    affinePresentationSectionRestriction M h ≫
      (ModuleCat.restrictScalars (affinePresentationRestrictionRingMap h).hom).map
        (affinePresentationSectionsIso D i (h ≫ f)).inv

/-- Restriction in presentation coordinates retains the actual restricted section. -/
@[simp]
theorem affinePresentationModuleRestriction_toSections (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (h : W ⟶ V) (p : affinePresentationModule D i f) :
    affinePresentationToSections D i (h ≫ f)
        (affinePresentationModuleRestriction D i f h p) =
      affinePresentationSectionRestriction M h (affinePresentationToSections D i f p) :=
  ConcreteCategory.congr_hom (affinePresentationSectionsIso D i (h ≫ f)).inv_hom_id _

/-- The coordinate restriction agrees with the existing sheaf refinement iso.
The other arrow is evaluated restriction of the reconstructed module, defined
using the restriction adjunction unit on represented schemes. -/
theorem affinePresentationModuleRestriction_refinementIso
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (h : W ⟶ V) (p : affinePresentationModule D i f) :
    affinePresentationModuleRestriction D i f h p =
      (affinePresentationSectionsIso D i (h ≫ f)).inv
        ((affinePresentationEvaluation W).map (affinePresentationComparison D i (h ≫ f))
          ((affinePresentationEvaluation W).map (affinePresentationRefinementIso D i f h).hom
            (Modules.representedSectionRestriction h.left (affinePresentationExtension D i f)
              (((affinePresentationReconstructionAdjunction V).unit.app
                (affinePresentationModule D i f)).hom p)))) := by
  sorry

/-- Each specified generator restricts to the same generator on the refined chart. -/
@[simp]
theorem affinePresentationModuleRestriction_generator
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (h : W ⟶ V) (a : (D.presentation i).generators.I) :
    affinePresentationModuleRestriction D i f h (affinePresentationGenerator D i f a) =
      affinePresentationGenerator D i (h ≫ f) a := by
  sorry

/-- Section coordinates respect equality transport of the presentation arrow. -/
theorem affinePresentationToSections_transport (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    {f g : V ⟶ D.X i} (e : f = g) (p : affinePresentationModule D i f) :
    affinePresentationToSections D i g
        ((eqToHom (congrArg (fun t ↦ affinePresentationModule D i t) e)) p) =
      affinePresentationToSections D i f p := by
  cases e
  rfl

set_option maxHeartbeats 800000 in
/-- Identity refinement, with the chart-arrow identity transport displayed. -/
theorem affinePresentationModuleRestriction_id
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (p : affinePresentationModule D i f) :
    affinePresentationModuleRestriction D i f (𝟙 V) p =
      (eqToHom (by rw [Category.id_comp]) : affinePresentationModule D i f ⟶
        affinePresentationModule D i (𝟙 V ≫ f)) p := by
  let e := affinePresentationSectionsIso D i (𝟙 V ≫ f)
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  change affinePresentationToSections D i (𝟙 V ≫ f)
      (affinePresentationModuleRestriction D i f (𝟙 V) p) =
    affinePresentationToSections D i (𝟙 V ≫ f)
      ((eqToHom (by rw [Category.id_comp]) : affinePresentationModule D i f ⟶
        affinePresentationModule D i (𝟙 V ≫ f)) p)
  rw [affinePresentationModuleRestriction_toSections]
  exact (affinePresentationSectionRestriction_id M V (affinePresentationToSections D i f p)).trans
    (affinePresentationToSections_transport D i (Category.id_comp f).symm p).symm

set_option maxHeartbeats 800000 in
/-- Consecutive refinements, including the associativity transport of chart arrows. -/
theorem affinePresentationModuleRestriction_comp
    (D : M.QuasicoherentData) (i : D.I)
    {V W Z : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left] [IsAffine Z.left.left]
    (f : V ⟶ D.X i) (h : W ⟶ V) (k : Z ⟶ W) (p : affinePresentationModule D i f) :
    (eqToHom (by rw [Category.assoc]) :
      affinePresentationModule D i ((k ≫ h) ≫ f) ⟶
        affinePresentationModule D i (k ≫ (h ≫ f)))
      (affinePresentationModuleRestriction D i f (k ≫ h) p) =
      affinePresentationModuleRestriction D i (h ≫ f) k
        (affinePresentationModuleRestriction D i f h p) := by
  simp only [affinePresentationModuleRestriction, Category.assoc]
  change (affinePresentationSectionsIso D i (k ≫ h ≫ f)).inv
      (Modules.chartSectionRestriction M (k ≫ h) ((affinePresentationSectionsIso D i f).hom p)) =
    (affinePresentationSectionsIso D i (k ≫ h ≫ f)).inv
      (Modules.chartSectionRestriction M k
        ((affinePresentationSectionsIso D i (h ≫ f)).hom
          ((affinePresentationSectionsIso D i (h ≫ f)).inv
            (Modules.chartSectionRestriction M h ((affinePresentationSectionsIso D i f).hom p)))))
  exact (congrArg (affinePresentationSectionsIso D i (k ≫ h ≫ f)).inv
    (Modules.chartSectionRestriction_comp M h k ((affinePresentationSectionsIso D i f).hom p))).trans
      (congrArg (fun y ↦ (affinePresentationSectionsIso D i (k ≫ h ≫ f)).inv
        (Modules.chartSectionRestriction M k y))
        (ConcreteCategory.congr_hom (affinePresentationSectionsIso D i (h ≫ f)).inv_hom_id
          (Modules.chartSectionRestriction M h ((affinePresentationSectionsIso D i f).hom p))).symm)

/-- Maps out of the specified quotient are determined by its original generators. -/
theorem affinePresentationModule_hom_ext (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left] (f : V ⟶ D.X i)
    {Q : ModuleCat (affinePresentationRing V)}
    {a b : affinePresentationModule D i f ⟶ Q}
    (h : ∀ j, a (affinePresentationGenerator D i f j) =
      b (affinePresentationGenerator D i f j)) : a = b := by
  apply (cancel_epi (cokernel.π (affinePresentationRelation D i f))).mp
  apply (cancel_epi (affinePresentationFreeCoordinates V
    (D.presentation i).generators.I).toModuleIso.inv).mp
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  change a (cokernel.π (affinePresentationRelation D i f)
      ((affinePresentationFreeCoordinates V _).symm (Finsupp.single j 1))) =
    b (cokernel.π (affinePresentationRelation D i f)
      ((affinePresentationFreeCoordinates V _).symm (Finsupp.single j 1)))
  exact (congrArg a (affinePresentationGenerator_eq_single D i f j).symm).trans
    ((h j).trans (congrArg b (affinePresentationGenerator_eq_single D i f j)))

/-- The scalar-extension comparison and semilinear restriction are adjoint maps.
This also identifies the base-change map on every quotient element, rather than
only on the designated generators. -/
theorem affinePresentationModuleBaseChangeIso_one_tmul
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (h : W ⟶ V) (p : affinePresentationModule D i f) :
    (affinePresentationModuleBaseChangeIso D i f h).hom
      ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
        (affinePresentationRingMap h).hom] p) =
      affinePresentationModuleRestriction D i f h p := by
  have e : (ModuleCat.extendRestrictScalarsAdj (affinePresentationRingMap h).hom).homEquiv _ _
      (affinePresentationModuleBaseChangeIso D i f h).hom =
        affinePresentationModuleRestriction D i f h := by
    apply affinePresentationModule_hom_ext D i f
    intro j
    rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply,
      affinePresentationModuleBaseChangeIso_hom_generator]
    exact (affinePresentationModuleRestriction_generator D i f h j).symm
  exact ConcreteCategory.congr_hom e p

/-- Identity law for the dedicated base-change isomorphism on `1 ⊗ p`.
The equality transport records the original presentation arrow. -/
theorem affinePresentationModuleBaseChangeIso_id
    (D : M.QuasicoherentData) (i : D.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (p : affinePresentationModule D i f) :
    (affinePresentationModuleBaseChangeIso D i f (𝟙 V)).hom
      ((1 : (affinePresentationRing V : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
        (affinePresentationRingMap (𝟙 V)).hom] p) =
      (eqToHom (by rw [Category.id_comp]) : affinePresentationModule D i f ⟶
        affinePresentationModule D i (𝟙 V ≫ f)) p := by
  rw [affinePresentationModuleBaseChangeIso_one_tmul]
  exact affinePresentationModuleRestriction_id D i f p

/-- Composition law for the dedicated base-change isomorphisms.  The nested
`1 ⊗ (1 ⊗ p)` is the canonical scalar-extension associativity comparison. -/
theorem affinePresentationModuleBaseChangeIso_comp
    (D : M.QuasicoherentData) (i : D.I)
    {V W Z : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left] [IsAffine Z.left.left]
    (f : V ⟶ D.X i) (h : W ⟶ V) (k : Z ⟶ W) (p : affinePresentationModule D i f) :
    (eqToHom (by rw [Category.assoc]) :
      affinePresentationModule D i ((k ≫ h) ≫ f) ⟶
        affinePresentationModule D i (k ≫ (h ≫ f)))
      ((affinePresentationModuleBaseChangeIso D i f (k ≫ h)).hom
        ((1 : (affinePresentationRing Z : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
          (affinePresentationRingMap (k ≫ h)).hom] p)) =
      (affinePresentationModuleBaseChangeIso D i (h ≫ f) k).hom
        ((1 : (affinePresentationRing Z : Type u)) ⊗ₜ[(affinePresentationRing W : Type u),
          (affinePresentationRingMap k).hom]
          ((affinePresentationModuleBaseChangeIso D i f h).hom
            ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
              (affinePresentationRingMap h).hom] p))) := by
  simp only [affinePresentationModuleBaseChangeIso_one_tmul]
  exact affinePresentationModuleRestriction_comp D i f h k p

/-- The dedicated scalar-extension isomorphism commutes with the existing
sheaf refinement comparison on every `1 ⊗ p`. -/
theorem affinePresentationModuleBaseChangeIso_refinementIso
    (D : M.QuasicoherentData) (i : D.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (h : W ⟶ V) (p : affinePresentationModule D i f) :
    (affinePresentationModuleBaseChangeIso D i f h).hom
      ((1 : (affinePresentationRing W : Type u)) ⊗ₜ[(affinePresentationRing V : Type u),
        (affinePresentationRingMap h).hom] p) =
      (affinePresentationSectionsIso D i (h ≫ f)).inv
        ((affinePresentationEvaluation W).map (affinePresentationComparison D i (h ≫ f))
          ((affinePresentationEvaluation W).map (affinePresentationRefinementIso D i f h).hom
            (Modules.representedSectionRestriction h.left (affinePresentationExtension D i f)
              (((affinePresentationReconstructionAdjunction V).unit.app
                (affinePresentationModule D i f)).hom p)))) := by
  rw [affinePresentationModuleBaseChangeIso_one_tmul]
  exact affinePresentationModuleRestriction_refinementIso D i f h p

/-- The tensor refinement is induced by the two canonical semilinear restrictions.
Its target tensor is over the ring of `W`, then restricted to the ring of `V`. -/
def affinePresentationTensorRestriction
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (h : W ⟶ V) :
    affinePresentationModule D i f ⊗ affinePresentationModule E j g ⟶
      (ModuleCat.restrictScalars (affinePresentationRestrictionRingMap h).hom).obj
        (affinePresentationModule D i (h ≫ f) ⊗ affinePresentationModule E j (h ≫ g)) :=
  ModuleCat.ofHom (R := affinePresentationRing V)
    (X := ModuleCat.of (affinePresentationRing V)
      (TensorProduct (affinePresentationRing V)
        (affinePresentationModule D i f) (affinePresentationModule E j g)))
    (Y := (ModuleCat.restrictScalars (affinePresentationRestrictionRingMap h).hom).obj
      (affinePresentationModule D i (h ≫ f) ⊗ affinePresentationModule E j (h ≫ g)))
    (TensorProduct.lift
    (Modules.restrictionTensorBilinear (affinePresentationRestrictionRingMap h)
      (affinePresentationModuleRestriction D i f h)
      (affinePresentationModuleRestriction E j g h)))

@[simp]
theorem affinePresentationTensorRestriction_tmul
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (h : W ⟶ V)
    (p : affinePresentationModule D i f) (q : affinePresentationModule E j g) :
    affinePresentationTensorRestriction D E i j f g h
        (p ⊗ₜ[affinePresentationRing V] q) =
      affinePresentationModuleRestriction D i f h p ⊗ₜ[affinePresentationRing W]
        affinePresentationModuleRestriction E j g h q := rfl

@[simp]
theorem affinePresentationTensorRestriction_generator
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (h : W ⟶ V)
    (a : (D.presentation i).generators.I) (b : (E.presentation j).generators.I) :
    affinePresentationTensorRestriction D E i j f g h
        (affinePresentationGenerator D i f a ⊗ₜ[affinePresentationRing V]
          affinePresentationGenerator E j g b) =
      affinePresentationGenerator D i (h ≫ f) a ⊗ₜ[affinePresentationRing W]
        affinePresentationGenerator E j (h ≫ g) b := by
  rw [affinePresentationTensorRestriction_tmul, affinePresentationModuleRestriction_generator,
    affinePresentationModuleRestriction_generator]

set_option maxHeartbeats 800000 in
/-- Identity refinement of tensor coordinates. -/
theorem affinePresentationTensorRestriction_id
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V : smallEtaleSite X} [IsAffine V.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j)
    (z : TensorProduct (affinePresentationRing V)
      (affinePresentationModule D i f) (affinePresentationModule E j g)) :
    affinePresentationTensorRestriction D E i j f g (𝟙 V) z =
      (eqToHom (by simp only [Category.id_comp]) :
        (affinePresentationModule D i f ⊗ affinePresentationModule E j g :
          ModuleCat (affinePresentationRing V)) ⟶
          (affinePresentationModule D i (𝟙 V ≫ f) ⊗ affinePresentationModule E j (𝟙 V ≫ g) :
            ModuleCat (affinePresentationRing V))) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p q =>
      rw [affinePresentationTensorRestriction_tmul, affinePresentationModuleRestriction_id,
        affinePresentationModuleRestriction_id]
      exact Modules.restrictionTensorTransport_tmul (R := affinePresentationRing V)
        (congrArg (fun t ↦ affinePresentationModule D i t) (Category.id_comp f).symm)
        (congrArg (fun t ↦ affinePresentationModule E j t) (Category.id_comp g).symm) p q
  | add z z' hz hz' => simp only [map_add, hz, hz']

set_option maxHeartbeats 800000 in
/-- Consecutive refinements of tensor coordinates. -/
theorem affinePresentationTensorRestriction_comp
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V W Z : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left] [IsAffine Z.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (h : W ⟶ V) (k : Z ⟶ W)
    (z : TensorProduct (affinePresentationRing V)
      (affinePresentationModule D i f) (affinePresentationModule E j g)) :
    (eqToHom (by simp only [Category.assoc]) :
      (affinePresentationModule D i ((k ≫ h) ≫ f) ⊗ affinePresentationModule E j ((k ≫ h) ≫ g) :
        ModuleCat (affinePresentationRing Z)) ⟶
        (affinePresentationModule D i (k ≫ (h ≫ f)) ⊗ affinePresentationModule E j (k ≫ (h ≫ g)) :
          ModuleCat (affinePresentationRing Z)))
      (affinePresentationTensorRestriction D E i j f g (k ≫ h) z) =
      affinePresentationTensorRestriction D E i j (h ≫ f) (h ≫ g) k
        (affinePresentationTensorRestriction D E i j f g h z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p q =>
      simp only [affinePresentationTensorRestriction_tmul]
      have hD := affinePresentationModuleRestriction_comp D i f h k p
      have hE := affinePresentationModuleRestriction_comp E j g h k q
      simp only [Category.assoc, eqToHom_refl] at hD hE ⊢
      change affinePresentationModuleRestriction D i f (k ≫ h) p =
        affinePresentationModuleRestriction D i (h ≫ f) k
          (affinePresentationModuleRestriction D i f h p) at hD
      change affinePresentationModuleRestriction E j g (k ≫ h) q =
        affinePresentationModuleRestriction E j (h ≫ g) k
          (affinePresentationModuleRestriction E j g h q) at hE
      exact (congrArg₂ (fun p q ↦ TensorProduct.tmul (affinePresentationRing Z) p q) hD hE).trans
        (affinePresentationTensorRestriction_tmul D E i j (h ≫ f) (h ≫ g) k _ _).symm
  | add z z' hz hz' => simp only [map_add, hz, hz']

set_option maxHeartbeats 800000 in
/-- The complete forward refinement square, for the canonical arrows only. -/
theorem affinePresentationTensorToSections_refinement
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (h : W ⟶ V)
    (z : TensorProduct (affinePresentationRing V)
      (affinePresentationModule D i f) (affinePresentationModule E j g)) :
    Modules.chartTensorSectionRestriction M N h (affinePresentationTensorToSections D E i j f g z) =
      affinePresentationTensorToSections D E i j (h ≫ f) (h ≫ g)
        (affinePresentationTensorRestriction D E i j f g h z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p q =>
      let B := (Modules.restrictTensorBilinear
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj M)
        ((@Modules.restrictFunctor S (ofOver W.left) X W.hom W.prop).obj N)).app (op ⊤)
      have hD := affinePresentationModuleRestriction_toSections D i f h p
      have hE := affinePresentationModuleRestriction_toSections E j g h q
      have hin := congrArg (Modules.chartTensorSectionRestriction M N h)
        (affinePresentationTensorToSections_tmul D E i j f g p q)
      have hpair := Modules.chartTensorSectionRestriction_pairing M N h
        (affinePresentationToSections D i f p) (affinePresentationToSections E j g q)
      have hmid := congrArg₂ (fun x y ↦ B x y) hD.symm hE.symm
      have hout := affinePresentationTensorToSections_tmul D E i j (h ≫ f) (h ≫ g)
        (affinePresentationModuleRestriction D i f h p)
        (affinePresentationModuleRestriction E j g h q)
      have ht := congrArg (affinePresentationTensorToSections D E i j (h ≫ f) (h ≫ g))
        (affinePresentationTensorRestriction_tmul D E i j f g h p q).symm
      exact hin.trans (hpair.trans (hmid.trans (hout.symm.trans ht)))
  | add z z' hz hz' => simp only [map_add, hz, hz']

set_option maxHeartbeats 800000 in
/-- The inverse square follows from the forward square and the two existing inverse laws. -/
theorem affinePresentationTensorFromSections_refinement
    (D : M.QuasicoherentData) (E : N.QuasicoherentData) (i : D.I) (j : E.I)
    {V W : smallEtaleSite X} [IsAffine V.left.left] [IsAffine W.left.left]
    (f : V ⟶ D.X i) (g : V ⟶ E.X j) (h : W ⟶ V)
    (x : Modules.chartTensorSectionModule M N V) :
    affinePresentationTensorRestriction D E i j f g h
        (affinePresentationTensorFromSections D E i j f g x) =
      affinePresentationTensorFromSections D E i j (h ≫ f) (h ≫ g)
        (Modules.chartTensorSectionRestriction M N h x) := by
  let y := affinePresentationTensorFromSections D E i j f g x
  calc
    _ = affinePresentationTensorFromSections D E i j (h ≫ f) (h ≫ g)
        (affinePresentationTensorToSections D E i j (h ≫ f) (h ≫ g)
          (affinePresentationTensorRestriction D E i j f g h y)) :=
      (ConcreteCategory.congr_hom
        (affinePresentationTensorToSections_fromSections D E i j (h ≫ f) (h ≫ g)) _).symm
    _ = affinePresentationTensorFromSections D E i j (h ≫ f) (h ≫ g)
        (Modules.chartTensorSectionRestriction M N h (affinePresentationTensorToSections D E i j f g y)) :=
      congrArg (affinePresentationTensorFromSections D E i j (h ≫ f) (h ≫ g))
        (affinePresentationTensorToSections_refinement D E i j f g h y).symm
    _ = _ := congrArg (fun t ↦ affinePresentationTensorFromSections D E i j (h ≫ f) (h ≫ g)
        (Modules.chartTensorSectionRestriction M N h t))
      (ConcreteCategory.congr_hom (affinePresentationTensorFromSections_toSections D E i j f g) x)

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
