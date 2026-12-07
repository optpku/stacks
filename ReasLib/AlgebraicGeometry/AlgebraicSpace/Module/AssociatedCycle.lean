module

public import Mathlib.Topology.LocallyFinsupp
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length.Point
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Length.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.DeltaDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Basic

/-!
# Associated cycles of coherent modules

Component multiplicities are finite lengths at generic points of coherent support.
Associated cycles retain the multiplicity coefficients in a prescribed dimension.
For a good morphism, the support-dimension bound specifies the associated cycle's degree.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Function Set Topology TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Modules

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The chartwise length of a coherent module agrees with its numerical point length. -/
private theorem lengthAt_eq_of_hasLengthAt [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (x : Points X) {d : ℕ∞}
    (hd : hasLengthAt F x d) : lengthAt F x = d := by
  obtain ⟨xbar, hxbar, hlength⟩ :=
    (exists_lengthAtGeometricPoint_iff F x d).mpr hd
  exact (lengthAt_eq_lengthAtGeometricPoint F x xbar hxbar).trans hlength

/-- The numerical length vanishes outside the support, since all geometric stalks vanish. -/
private theorem lengthAt_eq_zero_of_not_mem_support
    (F : X.Modules) (x : Points X) (hx : x ∉ moduleSupport F) : lengthAt F x = 0 := by
  unfold lengthAt
  apply le_antisymm
  · apply iSup_le
    intro p
    have hz : CategoryTheory.Limits.IsZero (stalkModuleCat p.1 F) := by
      by_contra hn
      exact hx ((mem_moduleSupport_iff_moduleStalk F x).mpr ⟨p.1, p.2, hn⟩)
    letI := ModuleCat.subsingleton_of_isZero hz
    exact le_of_eq Module.length_eq_zero
  · exact zero_le

/-- The multiplicity of an irreducible component of `moduleSupport F` is the length of
`F` at the generic point of that component. -/
noncomputable def componentMultiplicity [IsLocallyNoetherian X] [IsDecent X]
    (F : X.Modules) [F.IsCoherent] (x : Points X)
    (hx : IsGenericPoint.ofIrreducibleComponent x (moduleSupport F)) : ℕ :=
  (lengthAt F x).toNat

/-- The component multiplicity is the finite value of `lengthAt` at the generic point. -/
theorem componentMultiplicity_eq_lengthAt [IsLocallyNoetherian X] [IsDecent X]
    (F : X.Modules) [F.IsCoherent] (x : Points X)
    (hx : IsGenericPoint.ofIrreducibleComponent x (moduleSupport F)) :
    (componentMultiplicity F x hx : ℕ∞) = lengthAt F x := by
  have hfinite : hasFiniteNonzeroLengthAt F x :=
    ((hasFiniteNonzeroLengthAt_tfae_of_isDecent F x).out 3 2).mp hx
  obtain ⟨d, _, hdtop, hd⟩ :=
    (hasFiniteNonzeroLengthAt_iff_hasLengthAt F x).mp hfinite
  have hlength : lengthAt F x = d := lengthAt_eq_of_hasLengthAt F x hd
  exact ENat.coe_toNat (hlength ▸ ne_of_lt hdtop)

/-- The component multiplicity witnesses `hasLengthAt` at the generic point. -/
theorem hasLengthAt_componentMultiplicity [IsLocallyNoetherian X] [IsDecent X]
    (F : X.Modules) [F.IsCoherent] (x : Points X)
    (hx : IsGenericPoint.ofIrreducibleComponent x (moduleSupport F)) :
    hasLengthAt F x (componentMultiplicity F x hx) := by
  rw [componentMultiplicity_eq_lengthAt F x hx]
  exact hasLengthAt_lengthAt F x

/-- The multiplicity of an irreducible component of the support of a coherent module is a
positive integer. -/
theorem componentMultiplicity_pos [IsLocallyNoetherian X] [IsDecent X]
    (F : X.Modules) [F.IsCoherent] (x : Points X)
    (hx : IsGenericPoint.ofIrreducibleComponent x (moduleSupport F)) :
    0 < componentMultiplicity F x hx := by
  have hfinite : hasFiniteNonzeroLengthAt F x :=
    ((hasFiniteNonzeroLengthAt_tfae_of_isDecent F x).out 3 2).mp hx
  obtain ⟨d, hdpos, hdtop, hd⟩ :=
    (hasFiniteNonzeroLengthAt_iff_hasLengthAt F x).mp hfinite
  have hlength : lengthAt F x = d := lengthAt_eq_of_hasLengthAt F x hd
  exact ENat.toNat_pos (hlength ▸ ne_of_gt hdpos) (hlength ▸ ne_of_lt hdtop)

open Classical in
/-- The multiplicity-weighted coefficient function of a coherent module, restricted to its
dimension-`k` support generic points, has locally finite support. -/
theorem associatedCycle_locallyFiniteSupport [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (d : Points X → ℤ) (k : ℤ) :
    LocallyFiniteSupport fun x : Points X ↦
      if IsGenericPoint.ofIrreducibleComponent x (moduleSupport F) ∧ d x = k then
        ((lengthAt F x).toNat : ℤ) else 0 :=
  sorry

open Classical in
/-- The multiplicity-weighted degree-`k` cycle associated to a coherent `𝒪_X`-module. -/
noncomputable def associatedCycle [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (d : Points X → ℤ) (k : ℤ) :
    Function.locallyFinsupp (Points X) ℤ where
  toFun := fun x ↦
    if IsGenericPoint.ofIrreducibleComponent x (moduleSupport F) ∧ d x = k then
      ((lengthAt F x).toNat : ℤ) else 0
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' := fun x _ ↦
    associatedCycle_locallyFiniteSupport F d k x

open Classical in
/-- Coefficients of the associated cycle are the length at a dimension-`k` generic point of
the support, and vanish otherwise. -/
theorem associatedCycle_apply [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (d : Points X → ℤ) (k : ℤ) (x : Points X) :
    associatedCycle F d k x =
      if IsGenericPoint.ofIrreducibleComponent x (moduleSupport F) ∧ d x = k then
        ((lengthAt F x).toNat : ℤ) else 0 :=
  rfl

/-- Off the dimension-`k` locus, the associated cycle coefficient vanishes. -/
theorem associatedCycle_eq_zero_of_dimension_ne [IsLocallyNoetherian X]
    (F : X.Modules) [F.IsCoherent] (d : Points X → ℤ) (k : ℤ) {x : Points X}
    (hx : d x ≠ k) : associatedCycle F d k x = 0 := by
  classical
  simp [associatedCycle_apply, hx]

end Modules

namespace Hom

/-- The `δ`-dimension of the support of a coherent `𝒪_X`-module. -/
noncomputable def moduleSupportDeltaDimension {S : Scheme.{u}}
    {B X : AlgebraicSpace S} [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (F : X.Modules) [F.IsCoherent] : EInt :=
  (closedSetDeltaDimension f) δ
    ⟨Modules.moduleSupport F,
      Modules.isClosed_moduleSupport F⟩

/-- The dimension of coherent support is its closed-set dimension. -/
theorem moduleSupportDeltaDimension_def {S : Scheme.{u}} {B X : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (F : X.Modules) [F.IsCoherent] :
    (moduleSupportDeltaDimension f) δ F =
      (closedSetDeltaDimension f) δ
        ⟨Modules.moduleSupport F,
          Modules.isClosed_moduleSupport F⟩ :=
  rfl

/-- The degree-`k` cycle associated to a coherent `𝒪_X`-module, measured using the
relative dimension function of a good morphism. -/
noncomputable def moduleCycle {S : Scheme.{u}} {B X : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (F : X.Modules) [F.IsCoherent] (k : ℤ)
    (hF : (moduleSupportDeltaDimension f) δ F ≤ (k : EInt)) :
    Function.locallyFinsupp (Points X) ℤ :=
  @Modules.associatedCycle S X (LocallyOfFiniteType.isLocallyNoetherian f) F _
    ((relativeDimensionFunction f) δ) k

open Classical in
/-- Coefficients of the module cycle are the length at a `δ`-dimension-`k` generic point of
the support, and vanish otherwise. -/
theorem moduleCycle_apply {S : Scheme.{u}} {B X : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (F : X.Modules) [F.IsCoherent] (k : ℤ)
    (hF : (moduleSupportDeltaDimension f) δ F ≤ (k : EInt)) (x : Points X) :
    moduleCycle f δ F k hF x =
      if IsGenericPoint.ofIrreducibleComponent x (Modules.moduleSupport F) ∧
          (relativeDimensionFunction f) δ x = k then
        ((Modules.lengthAt F x).toNat : ℤ) else 0 :=
  rfl

/-- The cycle of a coherent module whose support has dimension at most `k` belongs to
the group of cycles supported in relative dimension `k`. -/
theorem moduleCycle_mem {S : Scheme.{u}} {B X : AlgebraicSpace S}
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (F : X.Modules) [F.IsCoherent] (k : ℤ)
    (hF : (moduleSupportDeltaDimension f) δ F ≤ (k : EInt)) :
    moduleCycle f δ F k hF ∈ cycleGroup f δ k := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  apply (mem_cycleGroup f δ k _).mpr
  intro x hx
  by_contra hdim
  exact hx (Modules.associatedCycle_eq_zero_of_dimension_ne F
    ((relativeDimensionFunction f) δ) k hdim)

/-- For a coherent module whose support has `δ`-dimension at most `k`, the coefficient
of an integral closed subspace of `δ`-dimension `k` in its associated cycle is the
length of the module at the generic point of that subspace. -/
@[stacks 0EEC]
theorem moduleCycle_eq_lengthAt
    {S : Scheme.{u}} {B X : AlgebraicSpace S} [UniversallyCatenary B]
    [IsQuasiSeparated B] (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ] (F : X.Modules) [F.IsCoherent]
    (k : ℤ) (hF : (moduleSupportDeltaDimension f) δ F ≤ (k : EInt))
    (Z : ClosedSubspace X) [IsIntegral Z.X]
    (hZ : (closedSubspaceDeltaDimension f) δ Z = (k : EInt))
    (ξ : Points X) (hξ : IsGenericPoint ξ Z.pointsSet) :
    moduleCycle f δ F k hF ξ = (Modules.lengthAt F ξ).toNat := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let T : IrreducibleCloseds (Points X) :=
    ⟨Z.pointsSet, hξ.isIrreducible, Z.isClosed_pointsSet⟩
  have heq : ((relativeDimensionFunction f) δ ξ : EInt) = (k : EInt) := by
    calc
      ((relativeDimensionFunction f) δ ξ : EInt) = ((deltaDimension f) δ T : EInt) :=
        congrArg (fun n : ℤ ↦ (n : EInt))
          (deltaDimension_eq_of_isGenericPoint f δ T ξ hξ).symm
      _ = (closedSubspaceDeltaDimension f) δ Z :=
        (closedSetDeltaDimension_irreducibleCloseds f δ T).symm
      _ = (k : EInt) := hZ
  have hdim : (relativeDimensionFunction f) δ ξ = k :=
    le_antisymm (WithBotTop.coe_le_coe.mp heq.le) (WithBotTop.coe_le_coe.mp heq.ge)
  rw [moduleCycle_apply]
  by_cases hs : ξ ∈ Modules.moduleSupport F
  · have hgen := ofIrreducibleComponent_of_closedSetDeltaDimension_le
      f δ ⟨Modules.moduleSupport F, Modules.isClosed_moduleSupport F⟩ ξ hs k hF hdim
    simp [hgen, hdim]
  · have hzero := Modules.lengthAt_eq_zero_of_not_mem_support F ξ hs
    have hgen : ¬ IsGenericPoint.ofIrreducibleComponent ξ (Modules.moduleSupport F) := by
      rintro ⟨hm, _⟩
      exact hs hm
    simp [hgen, hzero]

end Hom

end AlgebraicGeometry.AlgebraicSpace
