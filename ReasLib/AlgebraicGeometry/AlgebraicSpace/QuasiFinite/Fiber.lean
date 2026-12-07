module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber.QuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Noetherian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Quasi-finite points in fibers of algebraic spaces

For a finite-type morphism of algebraic spaces, the points in a fixed fiber
at which the morphism is quasi-finite form a finite set.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- For a finite-type morphism of algebraic spaces over a scheme, the points
lying over any fixed target point at which the morphism is quasi-finite form
a finite set. -/
@[stacks 0ABN]
theorem FiniteType.finiteQuasiFiniteAtPointsOver {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [FiniteType f] (y : Points Y) :
    (setOf fun x : Points X ↦ Points.map f x = y ∧ QuasiFiniteAt f x).Finite := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep y
  letI : FiniteType (fieldFiberToSpec f p) :=
    FiniteType.of_isPullback (fieldFiber_isPullback f p) inferInstance
  letI : LocallyOfFiniteType (fieldFiberToSpec f p) :=
    LocallyOfFiniteType.of_isPullback (fieldFiber_isPullback f p) inferInstance
  letI : CompactSpace p.overObj.left := by
    change CompactSpace (Spec (.of p.K))
    infer_instance
  letI : AlgebraicGeometry.IsLocallyNoetherian p.overObj.left := by
    change AlgebraicGeometry.IsLocallyNoetherian (Spec (.of p.K))
    infer_instance
  letI : IsQuasiCompact (fieldFiber f p) :=
    QuasiCompact.isQuasiCompact (fieldFiberToSpec f p)
  letI : IsLocallyNoetherian (fieldFiber f p) :=
    LocallyOfFiniteType.isLocallyNoetherian (fieldFiberToSpec f p)
  let A : Set (Points (fieldFiber f p)) :=
    {t | IsOpen ({t} : Set (Points (fieldFiber f p)))}
  letI : DiscreteTopology A := discreteTopology_iff_isOpen_singleton.mpr fun t ↦ by
    have heq : (Subtype.val : A → Points (fieldFiber f p)) ⁻¹' {t.val} = {t} := by
      ext z
      exact Subtype.val_inj
    rw [← heq]
    have ht : IsOpen ({(t : Points (fieldFiber f p))} : Set (Points (fieldFiber f p))) := t.2
    exact ht.preimage continuous_subtype_val
  letI : Finite A := TopologicalSpace.NoetherianSpace.finite
  have hA : A.Finite := Set.toFinite A
  apply (hA.image (Points.map (fieldFiberι f p))).subset
  rintro x ⟨hx, hq⟩
  obtain ⟨t, ht, htx⟩ :=
    (surjOn_pointsMap_fieldFiberι f p) ((mem_fiberOver_iff f).mpr hx)
  have htA : IsOpen ({t} : Set (Points (fieldFiber f p))) :=
    ((tfae_fieldFiber_isOpen_dimensionAt_quasiFiniteAt f p x t htx).out 0 3).mpr hq
  exact ⟨t, htA, htx⟩

end AlgebraicGeometry.AlgebraicSpace
