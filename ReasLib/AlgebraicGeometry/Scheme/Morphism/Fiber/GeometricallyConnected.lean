module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Submersive
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Fiber
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Geometrically connected fibre loci

This module defines the locus where the geometric fibres of a scheme morphism
are connected and records its invariance under arbitrary base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.Hom

/-- The locus in the target of a scheme morphism where its fibres are geometrically connected. -/
def geometricallyConnectedFiberLocus {X Y : Scheme.{u}} (f : X ⟶ Y) : Set Y :=
  {y | GeometricallyConnected (f.fiberToSpecResidueField y)}

/-- Membership in the geometrically connected fibre locus is geometric connectedness of the
corresponding fibre over the residue field. -/
theorem mem_geometricallyConnectedFiberLocus {X Y : Scheme.{u}} (f : X ⟶ Y) (y : Y) :
    y ∈ f.geometricallyConnectedFiberLocus ↔
      GeometricallyConnected (f.fiberToSpecResidueField y) := Iff.rfl

/-- Geometric connectedness of a fibre is preserved and reflected by a pullback square of
scheme morphisms. -/
theorem geometricallyConnectedFiber_iff_of_isPullback {Y X Y' X' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (sq : IsPullback g' f' f g) (y' : Y') :
    GeometricallyConnected (f'.fiberToSpecResidueField y') ↔
      GeometricallyConnected (f.fiberToSpecResidueField (g y')) := sorry

/-- The geometrically connected fibre locus of a base-changed scheme morphism is the inverse
image of the original locus. -/
theorem geometricallyConnectedFiberLocus_baseChange {Y X Y' X' : Scheme.{u}}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (g' : X' ⟶ X) (f' : X' ⟶ Y')
    (sq : IsPullback g' f' f g) :
    f'.geometricallyConnectedFiberLocus = g ⁻¹' f.geometricallyConnectedFiberLocus := by
  ext y'
  exact geometricallyConnectedFiber_iff_of_isPullback f g g' f' sq y'

/-- A locally constant function on a geometrically connected fibre has a unique value.
This is the topological form of constancy for sections of a constant sheaf. -/
theorem fiber_locallyConstant_existsUnique_value {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (hgeom : GeometricallyConnected (f.fiberToSpecResidueField y))
    {A : Type v} (s : LocallyConstant (f.fiber y) A) :
    ∃! a : A, ∀ z, s z = a := by
  letI : GeometricallyConnected (f.fiberToSpecResidueField y) := hgeom
  letI : ConnectedSpace (f.fiber y) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := f.fiberToSpecResidueField y)
  obtain ⟨z⟩ := (inferInstance : Nonempty (f.fiber y))
  exact ⟨s z, fun x => s.apply_eq_of_preconnectedSpace x z,
    fun a ha => (ha z).symm⟩

/-- Two locally constant functions on a geometrically connected fibre are determined by
their values at one point. -/
theorem fiber_locallyConstant_ext {X Y : Scheme.{u}} (f : X ⟶ Y)
    (y : Y) (hgeom : GeometricallyConnected (f.fiberToSpecResidueField y))
    {A : Type v} (s t : LocallyConstant (f.fiber y) A)
    (z : f.fiber y) (hz : s z = t z) : s = t := by
  letI : GeometricallyConnected (f.fiberToSpecResidueField y) := hgeom
  letI : ConnectedSpace (f.fiber y) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := f.fiberToSpecResidueField y)
  ext x
  exact (s.apply_eq_of_preconnectedSpace x z).trans
    (hz.trans (t.apply_eq_of_preconnectedSpace z x))

/-- The value on a connected fibre is unchanged by the canonical map of fibres.
Only a commutative square is needed; this includes arbitrary pullback squares. -/
theorem fiber_locallyConstant_comap_eq_const {X' Y' X Y : Scheme.{u}}
    (f' : X' ⟶ Y') (i : X' ⟶ X) (g : Y' ⟶ Y) (f : X ⟶ Y)
    (sq : CommSq i f' f g)
    (y' : Y') (hgeom : GeometricallyConnected (f.fiberToSpecResidueField (g y')))
    {A : Type v} (s : LocallyConstant (f.fiber (g y')) A)
    (z : f.fiber (g y')) :
    LocallyConstant.comap
        ⟨fiberMap f' i g f sq y', (fiberMap f' i g f sq y').continuous⟩ s =
      LocallyConstant.const (f'.fiber y') (s z) := by
  letI : GeometricallyConnected (f.fiberToSpecResidueField (g y')) := hgeom
  letI : ConnectedSpace (f.fiber (g y')) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := f.fiberToSpecResidueField (g y'))
  ext x
  exact s.apply_eq_of_preconnectedSpace _ z

/-- A fibrewise equality locus of locally constant functions is saturated. The value
type may vary with the base point, as it does for the stalks of an étale sheaf. -/
theorem isFiberSaturated_of_fiberwise_locallyConstant_eq {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    (hgeom : ∀ y : Y, GeometricallyConnected (f.fiberToSpecResidueField y))
    {A : Y → Type v} (s t : ∀ y, LocallyConstant (f.fiber y) (A y))
    (W : Set X) (hW : ∀ y z, f.fiberι y z ∈ W ↔ s y z = t y z) :
    f.IsFiberSaturated W := by
  intro x x' h hx
  let z := (f.fiberHomeo (f x)).symm ⟨x', h.symm⟩
  have heq : s (f x) = t (f x) :=
    f.fiber_locallyConstant_ext (f x) (hgeom (f x)) _ _ (f.asFiber x)
      ((hW _ _).mp (by simpa using hx))
  have hz : f.fiberι (f x) z ∈ W :=
    (hW _ z).mpr (congrArg (fun q : LocallyConstant (f.fiber (f x)) (A (f x)) => q z) heq)
  simpa [z] using hz

/-- An open described fibrewise as the equality locus of locally constant functions
descends uniquely. The étale-sheaf comparison supplying this description belongs to
the small étale site interface. -/
theorem existsUnique_open_of_fiberwise_locallyConstant_eq {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Submersive f]
    (hgeom : ∀ y : Y, GeometricallyConnected (f.fiberToSpecResidueField y))
    {A : Y → Type v} (s t : ∀ y, LocallyConstant (f.fiber y) (A y))
    (W : X.Opens) (hW : ∀ y z, f.fiberι y z ∈ W ↔ s y z = t y z) :
    ∃! V : Y.Opens, f ⁻¹ᵁ V = W :=
  f.existsUnique_open_of_isFiberSaturated W
    (f.isFiberSaturated_of_fiberwise_locallyConstant_eq hgeom s t W hW)

/-- A subset which is clopen on every geometrically connected fibre contains each
fibre which it meets. In particular this applies to fibrewise equality loci of
locally constant functions. -/
theorem isFiberSaturated_of_isClopen_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hgeom : ∀ y : Y, GeometricallyConnected (f.fiberToSpecResidueField y))
    (W : Set X) (hW : ∀ y, IsClopen (f.fiberι y ⁻¹' W)) :
    f.IsFiberSaturated W := by
  letI : GeometricallyConnected f :=
    (GeometricallyConnected.iff_geometricallyConnected_fiber f).mpr hgeom
  intro x x' h hx
  let z := (f.fiberHomeo (f x)).symm ⟨x', h.symm⟩
  have hu : f.fiberι (f x) ⁻¹' W = Set.univ :=
    (hW (f x)).eq_univ ⟨f.asFiber x, by simpa using hx⟩
  have hz : f.fiberι (f x) z ∈ W := by
    change z ∈ f.fiberι (f x) ⁻¹' W
    rw [hu]
    trivial
  simpa [z] using hz

/-- A fibrewise clopen open descends uniquely along a submersive morphism with
geometrically connected fibres. The descended open is `f.descentOpen W ...`. -/
theorem existsUnique_open_of_isClopen_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Submersive f]
    (hgeom : ∀ y : Y, GeometricallyConnected (f.fiberToSpecResidueField y))
    (W : X.Opens) (hW : ∀ y, IsClopen (f.fiberι y ⁻¹' (W : Set X))) :
    ∃! V : Y.Opens, f ⁻¹ᵁ V = W :=
  f.existsUnique_open_of_isFiberSaturated W (f.isFiberSaturated_of_isClopen_fiber hgeom W hW)

/-- A locally constant function on a geometric fibre has a unique value.
This uses the existing geometric fibre, without identifying an étale sheaf on an
ordinary residue-field fibre with a constant sheaf. -/
theorem geometricFiber_locallyConstant_existsUnique_value {X Y : Scheme.{u}}
    (f : X ⟶ Y) [GeometricallyConnected f] (ybar : GeometricPoint Y)
    {A : Type v} (s : LocallyConstant (f.geometricFiber ybar) A) :
    ∃! a : A, ∀ z, s z = a := by
  letI : ConnectedSpace (f.geometricFiber ybar) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f)
      ybar.hom _ _ (f.geometricFiber_isPullback ybar)
  obtain ⟨z⟩ := (inferInstance : Nonempty (f.geometricFiber ybar))
  exact ⟨s z, fun x => s.apply_eq_of_preconnectedSpace x z,
    fun a ha => (ha z).symm⟩

/-- Equality at one point determines two locally constant functions on a geometric fibre. -/
theorem geometricFiber_locallyConstant_ext {X Y : Scheme.{u}}
    (f : X ⟶ Y) [GeometricallyConnected f] (ybar : GeometricPoint Y)
    {A : Type v} (s t : LocallyConstant (f.geometricFiber ybar) A)
    (z : f.geometricFiber ybar) (hz : s z = t z) : s = t := by
  obtain ⟨a, ha, _⟩ := f.geometricFiber_locallyConstant_existsUnique_value ybar s
  obtain ⟨b, hb, _⟩ := f.geometricFiber_locallyConstant_existsUnique_value ybar t
  ext x
  exact (ha x).trans ((ha z).symm.trans (hz.trans ((hb z).trans (hb x).symm)))

/-- Pullback along any morphism to a connected geometric fibre preserves its value.
In particular this applies to the comparison morphisms induced by base change. -/
theorem geometricFiber_locallyConstant_comap_eq_const {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) [GeometricallyConnected f] (ybar : GeometricPoint Y)
    (i : Z ⟶ f.geometricFiber ybar) {A : Type v}
    (s : LocallyConstant (f.geometricFiber ybar) A) (z : f.geometricFiber ybar) :
    LocallyConstant.comap ⟨i, i.continuous⟩ s = LocallyConstant.const Z (s z) := by
  obtain ⟨a, ha, _⟩ := f.geometricFiber_locallyConstant_existsUnique_value ybar s
  ext x
  exact (ha (i x)).trans (ha z).symm

/-- A subset which is clopen on every geometric fibre is fibre-saturated.
The geometric fibre over an algebraic closure of the residue field covers the
entire ordinary fibre, so no constancy assertion on that ordinary fibre is needed. -/
theorem isFiberSaturated_of_isClopen_geometricFiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) [GeometricallyConnected f] (W : Set X)
    (hW : ∀ ybar : GeometricPoint Y, IsClopen (f.geometricFiberToX ybar ⁻¹' W)) :
    f.IsFiberSaturated W := by
  intro x x' h hx
  let ybar : GeometricPoint Y := GeometricPoint.of (AlgebraicClosure (Y.residueField (f x)))
    (Spec.map (CommRingCat.ofHom
      (algebraMap (Y.residueField (f x)) (AlgebraicClosure (Y.residueField (f x))))) ≫
      Y.fromSpecResidueField (f x))
  have hy : ybar.hom default = f x := by
    change (Spec.map (CommRingCat.ofHom
      (algebraMap (Y.residueField (f x)) (AlgebraicClosure (Y.residueField (f x))))) ≫
      Y.fromSpecResidueField (f x)) default = f x
    rw [Scheme.Hom.comp_apply]
    exact Y.fromSpecResidueField_apply (f x) _
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ybar.hom) (g := f) default x hy
  obtain ⟨z', _, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ybar.hom) (g := f) default x' (hy.trans h)
  letI : ConnectedSpace (f.geometricFiber ybar) :=
    GeometricallyConnected.geometrically_connectedSpace (f := f)
      ybar.hom _ _ (f.geometricFiber_isPullback ybar)
  have hu : f.geometricFiberToX ybar ⁻¹' W = Set.univ :=
    (hW ybar).eq_univ ⟨z, by simpa only [geometricFiberToX, Set.mem_preimage, hz] using hx⟩
  have hzW : f.geometricFiberToX ybar z' ∈ W := by
    change z' ∈ f.geometricFiberToX ybar ⁻¹' W
    rw [hu]
    trivial
  simpa only [geometricFiberToX, hz'] using hzW

/-- Equality loci described by locally constant functions on geometric fibres are
saturated. The value type may depend on the geometric point, as stalks do.
Supplying these functions from actual étale sections belongs to the étale site owner. -/
theorem isFiberSaturated_of_geometricFiber_locallyConstant_eq {X Y : Scheme.{u}}
    (f : X ⟶ Y) [GeometricallyConnected f]
    {A : GeometricPoint Y → Type v}
    (s t : ∀ ybar, LocallyConstant (f.geometricFiber ybar) (A ybar))
    (W : Set X) (hW : ∀ ybar z, f.geometricFiberToX ybar z ∈ W ↔ s ybar z = t ybar z) :
    f.IsFiberSaturated W := by
  apply f.isFiberSaturated_of_isClopen_geometricFiber W
  intro ybar
  have hset : f.geometricFiberToX ybar ⁻¹' W = {z | s ybar z = t ybar z} :=
    Set.ext (hW ybar)
  rw [hset]
  have h := (s ybar).isLocallyConstant.prodMk (t ybar).isLocallyConstant
  exact ⟨⟨h {p | p.1 ≠ p.2}⟩, h {p | p.1 = p.2}⟩

/-- An open with a locally constant equality description on geometric fibres
descends to its actual image under a submersive morphism. -/
theorem existsUnique_open_of_geometricFiber_locallyConstant_eq {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Submersive f] [GeometricallyConnected f]
    {A : GeometricPoint Y → Type v}
    (s t : ∀ ybar, LocallyConstant (f.geometricFiber ybar) (A ybar))
    (W : X.Opens) (hW : ∀ ybar z, f.geometricFiberToX ybar z ∈ W ↔ s ybar z = t ybar z) :
    ∃! V : Y.Opens, f ⁻¹ᵁ V = W :=
  f.existsUnique_open_of_isFiberSaturated W
    (f.isFiberSaturated_of_geometricFiber_locallyConstant_eq s t W hW)

end AlgebraicGeometry.Scheme.Hom
