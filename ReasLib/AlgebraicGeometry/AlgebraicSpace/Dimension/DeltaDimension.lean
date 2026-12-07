module

public import Mathlib.Data.Int.ConditionallyCompleteOrder
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.WithBotTop
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sober
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Sober
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Immersion
public import ReasLib.Topology.Sober.IrreducibleComponent

/-!
# Dimensions of closed subsets of algebraic spaces

The dimension of an irreducible closed subset is the relative dimension function
at its generic point. Dimensions extend to arbitrary closed subsets by taking
suprema over irreducible components, and to closed subspaces through their supports.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Irreducible components of a closed set of `|X|`, as irreducible closed subsets of `|X|`. -/
def closedSetIrreducibleComponents {S : Scheme.{u}} {X : AlgebraicSpace S}
    (T : Closeds (Points X)) : Set (IrreducibleCloseds (Points X)) :=
  {C | Maximal (fun s : Set (Points X) ↦ IsIrreducible s ∧ s ⊆ T.carrier) C.carrier}

/-- Membership in `closedSetIrreducibleComponents T` is maximality among irreducible
subsets of `T`. -/
theorem mem_closedSetIrreducibleComponents {S : Scheme.{u}} {X : AlgebraicSpace S}
    {T : Closeds (Points X)} {C : IrreducibleCloseds (Points X)} :
    C ∈ closedSetIrreducibleComponents T ↔
      Maximal (fun s : Set (Points X) ↦ IsIrreducible s ∧ s ⊆ T.carrier) C.carrier :=
  Iff.rfl

private theorem isIrreducible_subtype_preimage_of_subset
    {A : Type*} [TopologicalSpace A] {T s : Set A}
    (hs : IsIrreducible s) (hst : s ⊆ T) :
    IsIrreducible ((Subtype.val : T → A) ⁻¹' s) := by
  let i : s → T := fun x ↦ ⟨x.1, hst x.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  letI : IrreducibleSpace s := Subtype.irreducibleSpace hs
  have himage := (IrreducibleSpace.isIrreducible_univ s).image i hi.continuousOn
  have heq : i '' Set.univ = (Subtype.val : T → A) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x.1, hx⟩, Set.mem_univ _, Subtype.ext rfl⟩
  exact heq ▸ himage

/-- A component of a closed subspace is a component of the ambient closed set. -/
private theorem closedSetComponent_image_subtype
    {S : Scheme.{u}} {X : AlgebraicSpace S} (T : Closeds (Points X))
    {D : Set T} (hD : D ∈ irreducibleComponents T) :
    ∃ C : closedSetIrreducibleComponents T,
      C.1.carrier = (Subtype.val : T → Points X) '' D := by
  let C : IrreducibleCloseds (Points X) :=
    ⟨Subtype.val '' D, hD.1.image _ continuous_subtype_val.continuousOn,
      T.isClosed.isClosedEmbedding_subtypeVal.isClosedMap D
        (isClosed_of_mem_irreducibleComponents D hD)⟩
  refine ⟨⟨C, ?_⟩, rfl⟩
  refine ⟨⟨C.isIrreducible, ?_⟩, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.2
  · intro s hs hCs
    rintro x hx
    have hpre : IsIrreducible ((Subtype.val : T → Points X) ⁻¹' s) :=
      isIrreducible_subtype_preimage_of_subset hs.1 hs.2
    have hDpre : D ⊆ (Subtype.val : T → Points X) ⁻¹' s :=
      fun y hy ↦ hCs ⟨y, hy, rfl⟩
    exact ⟨⟨x, hs.2 hx⟩, hD.2 hpre hDpre hx, rfl⟩

namespace Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}

/-- A generic point of an irreducible closed subset of the source point space of a
quasi-separated, locally of finite type morphism to a quasi-separated algebraic space. -/
noncomputable def genericPoint_of_good [IsQuasiSeparated B] (f : X ⟶ B)
    [QuasiSeparated f] [LocallyOfFiniteType f] (T : IrreducibleCloseds (Points X)) :
    Points X :=
  @IsIrreducible.genericPoint (Points X) _ (points_sober_of_quasiSeparated f).2
    T.carrier T.isIrreducible

/-- `genericPoint_of_good f T` is a generic point of `T`. -/
theorem isGenericPoint_genericPoint_of_good [IsQuasiSeparated B] (f : X ⟶ B)
    [QuasiSeparated f] [LocallyOfFiniteType f] (T : IrreducibleCloseds (Points X)) :
    IsGenericPoint (genericPoint_of_good f T) T.carrier :=
  @IsIrreducible.isGenericPoint_genericPoint (Points X) _
    (points_sober_of_quasiSeparated f).2 T.carrier T.isIrreducible T.isClosed

/-- The `δ`-dimension of an irreducible closed subset of `|X|`, evaluated at its generic
point via the relative dimension function of the morphism. -/
noncomputable def deltaDimension [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (T : IrreducibleCloseds (Points X)) : ℤ :=
  (relativeDimensionFunction f) δ (genericPoint_of_good f T)

/-- The dimension of an irreducible closed subset is the relative dimension function
at its chosen generic point. -/
theorem deltaDimension_def [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (T : IrreducibleCloseds (Points X)) :
    (deltaDimension f) δ T = (relativeDimensionFunction f) δ (genericPoint_of_good f T) :=
  rfl

/-- The `δ`-dimension of an irreducible closed subset may be evaluated at any generic point. -/
theorem deltaDimension_eq_of_isGenericPoint [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (T : IrreducibleCloseds (Points X)) (ξ : Points X)
    (hξ : IsGenericPoint ξ T.carrier) :
    (deltaDimension f) δ T = (relativeDimensionFunction f) δ ξ :=
  letI : T0Space (Points X) := (points_sober_of_quasiSeparated f).1
  let hgen : IsGenericPoint (genericPoint_of_good f T) T.carrier :=
    isGenericPoint_genericPoint_of_good f T
  let heq : ξ = genericPoint_of_good f T := hξ.eq hgen
  heq ▸ rfl

/-- The `δ`-dimension of a closed subset of `|X|` is the extended-integer supremum of the
`δ`-dimensions of its irreducible components. -/
noncomputable def closedSetDeltaDimension [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (T : Closeds (Points X)) : EInt :=
  ⨆ C : closedSetIrreducibleComponents T, ((deltaDimension f) δ C.1 : EInt)

/-- The dimension of a closed subset is the supremum of the dimensions of its
irreducible components. -/
theorem closedSetDeltaDimension_eq_iSup_irreducibleComponents
    [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (T : Closeds (Points X)) :
    (closedSetDeltaDimension f) δ T =
      ⨆ C : closedSetIrreducibleComponents T, ((deltaDimension f) δ C.1 : EInt) :=
  rfl

/-- The `δ`-dimension of a closed subset equals the pointwise supremum of the relative
dimension function. -/
theorem closedSetDeltaDimension_eq_iSup [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (T : Closeds (Points X)) :
    (closedSetDeltaDimension f) δ T =
      ⨆ t : T, ((relativeDimensionFunction f) δ (t : Points X) : EInt) := by
  letI : IsQuasiSeparated X := IsQuasiSeparated.of_quasiSeparated f
  have hδ : IsDimensionFunction (relativeDimensionFunction f δ) := inferInstance
  apply le_antisymm
  · refine iSup_le fun C ↦ ?_
    have hgen := isGenericPoint_genericPoint_of_good f C.1
    exact le_iSup_of_le ⟨genericPoint_of_good f C.1, C.2.1.2 hgen.mem⟩ le_rfl
  · refine iSup_le fun t ↦ ?_
    obtain ⟨C, hC⟩ := closedSetComponent_image_subtype T
      (irreducibleComponent_mem_irreducibleComponents t)
    have htC : (t : Points X) ∈ C.1.carrier := by
      rw [hC]
      exact ⟨t, mem_irreducibleComponent, rfl⟩
    have hspec := (isGenericPoint_genericPoint_of_good f C.1).specializes htC
    exact le_iSup_of_le C (WithBotTop.coe_le_coe.mpr
      (hδ.le_of_specializes hspec))

/-- On an irreducible closed subset, the closed-set `δ`-dimension is the extended-integer
coercion of `deltaDimension`. -/
theorem closedSetDeltaDimension_irreducibleCloseds [UniversallyCatenary B]
    [IsQuasiSeparated B] (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (T : IrreducibleCloseds (Points X)) :
    (closedSetDeltaDimension f) δ ⟨T.carrier, T.isClosed⟩ = ((deltaDimension f) δ T : EInt) := by
  have hT : T ∈ closedSetIrreducibleComponents ⟨T.carrier, T.isClosed⟩ :=
    ⟨⟨T.isIrreducible, Set.Subset.rfl⟩, fun _ hs _ ↦ hs.2⟩
  apply le_antisymm
  · refine iSup_le fun C ↦ ?_
    have hCT : C.1 = T := IrreducibleCloseds.ext
      (Set.Subset.antisymm C.2.1.2 (C.2.2 hT.1 C.2.1.2))
    exact le_of_eq (congrArg (fun D ↦ (deltaDimension f δ D : EInt)) hCT)
  · exact le_iSup_of_le ⟨T, hT⟩ le_rfl

/-- The `δ`-dimension of a closed subspace is the `δ`-dimension of its underlying point-set. -/
noncomputable def closedSubspaceDeltaDimension [UniversallyCatenary B] [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (Z : ClosedSubspace X) : EInt :=
  (closedSetDeltaDimension f) δ ⟨Z.pointsSet, Z.isClosed_pointsSet⟩

/-- The `δ`-dimension of a closed subspace equals the `δ`-dimension of `|Z|`. -/
theorem closedSubspaceDeltaDimension_eq_closedSet [UniversallyCatenary B]
    [IsQuasiSeparated B] (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (Z : ClosedSubspace X) :
    (closedSubspaceDeltaDimension f) δ Z =
      (closedSetDeltaDimension f) δ ⟨Z.pointsSet, Z.isClosed_pointsSet⟩ :=
  rfl

/-- Comparison with the generic-point supremum formula on a closed subspace. -/
theorem closedSubspaceDeltaDimension_eq_iSup_genericPoints [UniversallyCatenary B]
    [IsQuasiSeparated B] (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ]
    (Z : ClosedSubspace X) :
    (closedSubspaceDeltaDimension f) δ Z =
      ⨆ η : genericPoints Z.X,
        ((relativeDimensionFunction f) δ (Points.map Z.ι η.1) : EInt) := by
  letI : IsQuasiSeparated X := IsQuasiSeparated.of_quasiSeparated f
  letI : IsClosedImmersion Z.ι := Z.isClosedImmersion
  have hZ : Topology.IsClosedEmbedding (Points.map Z.ι) :=
    ⟨IsImmersion.isEmbedding_points Z.ι, Z.isClosed_pointsSet⟩
  letI : QuasiSober (Points Z.X) := hZ.quasiSober
  have hδ : IsDimensionFunction (relativeDimensionFunction f δ) := inferInstance
  rw [closedSubspaceDeltaDimension_eq_closedSet, closedSetDeltaDimension_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun t ↦ ?_
    obtain ⟨z, hz⟩ := t.2
    let D : irreducibleComponents (Points Z.X) :=
      ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
    let η : genericPoints Z.X := _root_.genericPoints.ofComponent D
    have hspec : Points.map Z.ι η.1 ⤳ Points.map Z.ι z :=
      ((_root_.genericPoints.isGenericPoint_ofComponent D).specializes
        (show z ∈ D.1 from mem_irreducibleComponent)).map (Points.continuous_map Z.ι)
    rw [← hz]
    exact le_iSup_of_le η (WithBotTop.coe_le_coe.mpr (hδ.le_of_specializes hspec))
  · refine iSup_le fun η ↦ ?_
    exact le_iSup_of_le ⟨Points.map Z.ι η.1, ⟨η.1, rfl⟩⟩ le_rfl

/-- A point of a closed subset whose relative dimension-function value attains an
integer upper bound for its `δ`-dimension is a generic point of an irreducible component. -/
@[stacks 0EE6]
theorem ofIrreducibleComponent_of_closedSetDeltaDimension_le
    {S : Scheme.{u}} {B X : AlgebraicSpace S} [UniversallyCatenary B]
    [IsQuasiSeparated B] (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) [IsDimensionFunction δ] (T : Closeds (Points X))
    (t : Points X) (ht : t ∈ T) (k : ℤ)
    (hdim : (closedSetDeltaDimension f) δ T ≤ (k : EInt))
    (htk : (relativeDimensionFunction f) δ t = k) :
    IsGenericPoint.ofIrreducibleComponent t T.carrier := by
  letI : IsQuasiSeparated X := IsQuasiSeparated.of_quasiSeparated f
  letI : QuasiSober T := T.isClosed.isClosedEmbedding_subtypeVal.quasiSober
  let D : irreducibleComponents T :=
    ⟨irreducibleComponent (⟨t, ht⟩ : T),
      irreducibleComponent_mem_irreducibleComponents _⟩
  let η := _root_.genericPoints.ofComponent D
  have hspec : η.1.1 ⤳ t :=
    ((_root_.genericPoints.isGenericPoint_ofComponent D).specializes
      (show (⟨t, ht⟩ : T) ∈ D.1 from mem_irreducibleComponent)).map continuous_subtype_val
  have hηle : (relativeDimensionFunction f) δ η.1.1 ≤ k := by
    have hle : ((relativeDimensionFunction f) δ η.1.1 : EInt) ≤ (k : EInt) := by
      exact (le_iSup (fun x : T ↦ ((relativeDimensionFunction f) δ x.1 : EInt)) η.1).trans
        ((closedSetDeltaDimension_eq_iSup f δ T) ▸ hdim)
    exact WithBotTop.coe_le_coe.mp hle
  have hδ : IsDimensionFunction (relativeDimensionFunction f δ) := inferInstance
  have hηeq : η.1.1 = t := (hδ.eq_iff_of_specializes hspec).mp
    (le_antisymm (hηle.trans_eq htk.symm) (hδ.le_of_specializes hspec))
  refine ⟨ht, ?_⟩
  have heq : η.1 = (⟨t, ht⟩ : T) := Subtype.ext hηeq
  exact heq ▸ η.2

end Hom

end AlgebraicGeometry.AlgebraicSpace
