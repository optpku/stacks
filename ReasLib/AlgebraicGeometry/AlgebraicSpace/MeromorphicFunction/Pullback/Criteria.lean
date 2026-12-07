module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.WeaklyAssociatedPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.CodimensionZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.Pullback

/-!
# Criteria for pullbacks of meromorphic functions on algebraic spaces

Pullbacks of meromorphic sections are defined when weakly associated points map to
codimension-zero points, or when the morphism is flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pullbacks of meromorphic sections are defined for a morphism of algebraic spaces
whose weakly associated source points map to codimension-zero target points. -/
@[stacks 0EN9]
theorem pullbacksMeromorphicFunctionsDefined_of_weakAss_mapsTo_codimZero
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (hweak : Set.MapsTo (Points.map f) X.weakAss (codimZeroPoints Y)) :
    PullbacksMeromorphicFunctionsDefined f := by
  constructor
  intro sq s hs
  have hright := sq.right.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale sq.right.left)
  have hg : Set.MapsTo sq.map.left.base sq.left.left.left.weakAss
      (genericPoints sq.right.left.left) := by
    intro x hx
    have hxweak : Points.map sq.left.hom (ofOver.pointsEquiv sq.left.left x) ∈ X.weakAss :=
      ⟨sq.left.left, sq.left.hom, x, sq.left.prop, rfl, hx⟩
    have hz := hweak hxweak
    have heq : Points.map sq.right.hom
          (ofOver.pointsEquiv sq.right.left (sq.map.left x)) =
        Points.map f (Points.map sq.left.hom (ofOver.pointsEquiv sq.left.left x)) := by
      calc
        _ = Points.map (ofOverMap sq.map ≫ sq.right.hom)
            (ofOver.pointsEquiv sq.left.left x) := by
          rw [Points.map_comp, ofOver.pointsEquiv_naturality]
        _ = _ := by rw [← sq.w, Points.map_comp]
    have hdim := localRingDimAt_eq_ringKrullDim_stalk sq.right.hom (by simpa using hright)
      (sq.map.left x) heq
    exact (Scheme.mem_genericPoints_iff_ringKrullDim_stalk_eq_zero _).mpr
      (hdim.symm.trans hz)
  have hp := Scheme.Hom.MeromorphicFunction.pullbackDefined_of_weakAss_mapsTo_genericPoints
    sq.map.left hg
  change Scheme.IsRegularStructureSection (X := sq.right.left.left) s.down at hs
  change Scheme.IsRegularStructureSection (X := sq.left.left.left) (sq.map.left.appTop s.down)
  apply (RingedSpace.isRegularStructureSection_iff_stalkwise _).mpr
  intro x
  have hs' : s.down ∈
      sq.right.left.left.toLocallyRingedSpace.meromorphicFunctionDenominators.obj
        (Opposite.op ⊤) := by
    apply (LocallyRingedSpace.mem_meromorphicFunctionDenominators_iff _ _).mpr
    intro y
    have hr := (RingedSpace.isRegularStructureSection_iff_stalkwise
      (X := sq.right.left.left.toRingedSpace) s.down).mp hs y.1
    exact mem_nonZeroDivisors_iff_left.mpr fun a ha ↦ hr.right_eq_zero_of_smul ha
  have h := hp (U := ⊤) (V := ⊤) (by intro x hx; trivial) hs'
  have hx := (LocallyRingedSpace.mem_meromorphicFunctionDenominators_iff _ _).mp h
    ⟨x, trivial⟩
  have hx' : IsSMulRegular (sq.left.left.left.presheaf.stalk x)
      (sq.left.left.left.presheaf.germ ⊤ x trivial
        (LocallyRingedSpace.Hom.pullbackSection sq.map.left.toLRSHom
          (U := ⊤) (V := ⊤) (by intro x hx; trivial) s.down)) :=
    (isRegular_iff_mem_nonZeroDivisors.mpr hx).left
  change IsSMulRegular (sq.left.left.left.presheaf.stalk x)
    (sq.left.left.left.presheaf.germ ⊤ x trivial
      (sq.left.left.left.presheaf.map (𝟙 (Opposite.op ⊤))
        (sq.map.left.appTop s.down))) at hx'
  rw [sq.left.left.left.presheaf.map_id] at hx'
  exact hx'

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pullbacks of meromorphic sections are defined for a flat morphism of algebraic
spaces. -/
@[stacks 0EN9]
instance instPullbacksMeromorphicFunctionsDefined_of_flat
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y} [AlgebraicGeometry.AlgebraicSpace.Flat f] :
    PullbacksMeromorphicFunctionsDefined f := by
  constructor
  intro sq s hs
  letI : AlgebraicGeometry.Flat sq.map.left :=
    AlgebraicGeometry.AlgebraicSpace.Flat.of_etale sq.left.hom sq.right.hom sq.map
    (sq.left.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale sq.left.left))
    (sq.right.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale sq.right.left)) sq.w
  change Scheme.IsRegularStructureSection (X := sq.right.left.left) s.down at hs
  change Scheme.IsRegularStructureSection (X := sq.left.left.left) (sq.map.left.appTop s.down)
  apply (RingedSpace.isRegularStructureSection_iff_stalkwise _).mpr
  intro x
  letI := (sq.map.left.stalkMap x).hom.toAlgebra
  letI : Module.Flat (sq.right.left.left.presheaf.stalk (sq.map.left x))
      (sq.left.left.left.presheaf.stalk x) := AlgebraicGeometry.Flat.stalkMap sq.map.left x
  have hr := (RingedSpace.isRegularStructureSection_iff_stalkwise
    (X := sq.right.left.left.toRingedSpace) s.down).mp hs (sq.map.left x)
  have h := hr.of_flat (S := sq.left.left.left.presheaf.stalk x)
  simpa only [RingHom.algebraMap_toAlgebra, Scheme.Hom.germ_stalkMap_apply,
    Scheme.Hom.preimage_top] using h

end AlgebraicGeometry.AlgebraicSpace
