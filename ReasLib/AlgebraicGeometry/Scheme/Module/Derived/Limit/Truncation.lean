module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Limit.Truncation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Products
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.DerivedCategory.Truncation
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- The affine-open basis gives the negative-degree vanishing required by the lower-truncation
comparison criterion.  The proof keeps the module-valued formulation: affine acyclicity is
applied after installing the quasi-coherence of each cohomology module, and the canonical
underlying-additive comparison is then reflected back to `ModuleCat`. -/
theorem lowerTruncationComparison_affineBasisNegative
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    RingedSpace.ModuleDerived.Limit.Truncation.Basis.Negative E.obj 0 X.affineOpens := by
  intro U hU p hp q hq
  have hqcoh := DerivedCategory.CohomologyIn.homology_mem
    (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) E q
  letI : ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules q).obj E.obj).IsQuasicoherent :=
    hqcoh
  have hzero := higherCohomology_isZero_on_affineOpen
    ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules q).obj E.obj)
    U hU p hp
  have hforget := RingedSpace.ModuleDerived.Limit.Truncation.openCohomology_forget
    E.obj U p q
  obtain ⟨i⟩ := hforget
  have hzero' : CategoryTheory.Limits.IsZero
      ((forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen X.toRingedSpace U))
        AddCommGrpCat).obj
        (RingedSpace.ModuleDerived.Limit.Truncation.openCohomology E.obj U p q)) :=
    CategoryTheory.Limits.IsZero.of_iso hzero i
  letI : Subsingleton
      (RingedSpace.ModuleDerived.Limit.Truncation.openCohomology E.obj U p q) :=
    AddCommGrpCat.subsingleton_of_isZero hzero'
  exact ModuleCat.isZero_of_subsingleton _

/-- A compatible map from a derived module with quasi-coherent cohomology to the limit of its
canonical lower-truncation tower is an isomorphism. -/
theorem lowerTruncationComparison_isIso
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    {K : RingedSpace.ModuleDerived X.toRingedSpace} {c : E.obj ⟶ K}
    (hc : Lower.Comparison.Exists E.obj c) :
    IsIso c := by
  exact RingedSpace.ModuleDerived.Limit.Truncation.Comparison.isIso_of_basisNegative
    hc X.isBasis_affineOpens (lowerTruncationComparison_affineBasisNegative E)

/-- Transport an existing compatible lower-truncation presentation to the identity
on a quasi-coherent derived object.  The resulting presentation is normalized at
every stage to the canonical map `(t.truncGEπ (-(n : ℤ))).app E.obj`. -/
theorem lowerTruncationComparison_id_specified
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    {K : RingedSpace.ModuleDerived X.toRingedSpace} {c : E.obj ⟶ K}
    (hc : Lower.Comparison.Exists E.obj c) :
    ∃ C : Lower.Comparison E.obj (𝟙 E.obj),
      ∀ n : ℕ, C.presentation.stageProjection n =
        (t.truncGEπ (Lower.index n)).app E.obj := by
  letI : IsIso c := lowerTruncationComparison_isIso E hc
  obtain ⟨C, hC⟩ :=
    Lower.Comparison.Exists.identity_of_isIso (K := E.obj) hc
  refine ⟨C, ?_⟩
  intro n
  rw [hC n, Lower.cone_π_app]

/-- The projection-normalized identity comparison, with its presentation data
forgotten. -/
theorem lowerTruncationComparison_id
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    {K : RingedSpace.ModuleDerived X.toRingedSpace} {c : E.obj ⟶ K}
    (hc : Lower.Comparison.Exists E.obj c) :
    Lower.Comparison.Exists E.obj (𝟙 E.obj) := by
  obtain ⟨C, _⟩ := lowerTruncationComparison_id_specified E hc
  exact ⟨C⟩

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent derived object admits a lower-truncation limit presentation whose
stage projections are the original truncation projections.  Existence of a compatible
comparison follows from exactness of represented Hom on the Milnor triangle; no
homotopy-limit object or comparison is chosen as public data. -/
theorem lowerTruncationComparison_id_exists
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    ∃ C : Lower.Comparison E.obj (𝟙 E.obj),
      ∀ n : ℕ, C.presentation.stageProjection n =
        (t.truncGEπ (Lower.index n)).app E.obj := by
  let S := Lower.tower E.obj
  let s := Lower.cone E.obj
  let f : E.obj ⟶ ∏ᶜ S.family :=
    Limits.Pi.lift (fun n => s.π.app (Opposite.op n))
  have hf : f ≫ S.milnorDifferenceMap = 0 := by
    apply Limits.Pi.hom_ext
    intro n
    rw [Category.assoc, derivedLimitDifferenceMap_comp_π, Preadditive.comp_sub,
      ← Category.assoc, Limits.Pi.lift_π, Limits.Pi.lift_π, Limits.zero_comp]
    exact sub_eq_zero.mpr (s.w (homOfLE (Nat.le_succ n)).op).symm
  obtain ⟨K, ι, δ, hT⟩ :=
    Pretriangulated.distinguished_cocone_triangle₁ S.milnorDifferenceMap
  obtain ⟨c, hc⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT f hf
  change f = c ≫ ι at hc
  let hK : IsDerivedLimit S K :=
    { hasProduct := inferInstance
      milnor := { ι := ι, δ := δ, mem_distTriang := hT } }
  have hcomp : Lower.Comparison.Exists E.obj c := by
    refine ⟨HomotopyLimit.Comparison.ofPresentation hK.toPresentation ?_⟩
    intro n
    change c ≫ (ι ≫ Limits.Pi.π S.family n) = s.π.app (Opposite.op n)
    calc
      _ = (c ≫ ι) ≫ Limits.Pi.π S.family n := (Category.assoc _ _ _).symm
      _ = f ≫ Limits.Pi.π S.family n :=
        congrArg (fun g => g ≫ Limits.Pi.π S.family n) hc.symm
      _ = _ := Limits.Pi.lift_π _ _
  exact lowerTruncationComparison_id_specified E hcomp

/-- Compatibility alias exposing the specified projection form of the unconditional
identity presentation theorem. -/
theorem lowerTruncationComparison_id_specified_exists
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    ∃ C : Lower.Comparison E.obj (𝟙 E.obj),
      ∀ n : ℕ, C.presentation.stageProjection n =
        (t.truncGEπ (Lower.index n)).app E.obj := by
  exact lowerTruncationComparison_id_exists E

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent derived object has a specified identity presentation for
every integer starting cutoff `c`. For nonnegative `c`, restore the first `c`
terms from the tail identified with the standard tower. For negative `c`,
restrict the standard tower to its `-c` tail. All projections are the actual
maps `truncGEπ (c - n)`, including the zeroth projection. -/
theorem lowerTruncationComparison_offset_id_exists
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) (c : ℤ) :
    ∃ A : HomotopyLimit.Comparison
        (Triangulated.TStructure.TruncGE.Sequence.offsetCone t E.obj c) (𝟙 E.obj),
      ∀ n : ℕ, A.presentation.stageProjection n =
        (t.truncGEπ (c - (n : ℤ))).app E.obj := by
  let p := Triangulated.TStructure.TruncGE.Sequence.offsetIndex
  have hzero : Nonempty (HomotopyLimit.Comparison
      (Triangulated.TStructure.TruncGE.Sequence.offsetCone t E.obj 0) (𝟙 E.obj)) := by
    obtain ⟨A, _⟩ := lowerTruncationComparison_id_exists E
    have hp₀ : Triangulated.TStructure.TruncGE.Sequence.offsetIndex 0 = Lower.index := by
      funext n
      simp only [Triangulated.TStructure.TruncGE.Sequence.offsetIndex, Lower.index, zero_sub]
    have hstandard (q : ℕ → ℤ) (hq : Antitone q) (heq : q = Lower.index) :
        Nonempty (HomotopyLimit.Comparison
          (Triangulated.TStructure.TruncGE.Sequence.cone t E.obj q hq) (𝟙 E.obj)) := by
      subst q
      exact ⟨A⟩
    exact hstandard _ _ hp₀
  obtain ⟨A₀⟩ := hzero
  have h : Nonempty (HomotopyLimit.Comparison
      (Triangulated.TStructure.TruncGE.Sequence.offsetCone t E.obj c) (𝟙 E.obj)) := by
    by_cases hc : 0 ≤ c
    · have heq : ∀ i, p c (c.toNat + i) = p 0 i := by
        intro i
        dsimp [p, Triangulated.TStructure.TruncGE.Sequence.offsetIndex]
        omega
      let Q := Limits.getLimitCone (Discrete.functor
        ((Triangulated.TStructure.TruncGE.Sequence.offsetTower t E.obj c).shift
          c.toNat).family)
      let A := Triangulated.TStructure.TruncGE.Sequence.ofReindexComparison
        t E.obj (p c) (p 0)
        (Triangulated.TStructure.TruncGE.Sequence.offsetIndex_antitone c)
        (Triangulated.TStructure.TruncGE.Sequence.offsetIndex_antitone 0)
        c.toNat heq A₀ Q
      exact ⟨A.ofShift (Limits.getLimitCone (Discrete.functor
        (Triangulated.TStructure.TruncGE.Sequence.offsetTower t E.obj c).family))⟩
    · have heq : ∀ i, p 0 ((-c).toNat + i) = p c i := by
        intro i
        dsimp [p, Triangulated.TStructure.TruncGE.Sequence.offsetIndex]
        omega
      let A := A₀.shift (-c).toNat (Limits.getLimitCone (Discrete.functor
        ((Triangulated.TStructure.TruncGE.Sequence.offsetTower t E.obj 0).shift
          (-c).toNat).family))
      exact ⟨Triangulated.TStructure.TruncGE.Sequence.reindexComparison
        t E.obj (p 0) (p c)
        (Triangulated.TStructure.TruncGE.Sequence.offsetIndex_antitone 0)
        (Triangulated.TStructure.TruncGE.Sequence.offsetIndex_antitone c)
        (-c).toNat heq A (Limits.getLimitCone (Discrete.functor
          (Triangulated.TStructure.TruncGE.Sequence.offsetTower t E.obj c).family))⟩
  obtain ⟨A⟩ := h
  refine ⟨A, ?_⟩
  intro n
  calc
    A.presentation.stageProjection n = 𝟙 E.obj ≫ A.presentation.stageProjection n :=
      (Category.id_comp _).symm
    _ = (Triangulated.TStructure.TruncGE.Sequence.offsetCone t E.obj c).π.app
        (Opposite.op n) := A.comp_stageProjection n
    _ = _ := rfl

/-- The arbitrary-cutoff presentation itself, with every truncation projection
specified. Existence is used only inside `Prop`. -/
theorem lowerTruncationPresentation_offset_exists
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) (c : ℤ) :
    ∃ P : HomotopyLimit.Presentation
        (Triangulated.TStructure.TruncGE.Sequence.offsetTower t E.obj c) E.obj,
      ∀ n : ℕ, P.stageProjection n = (t.truncGEπ (c - (n : ℤ))).app E.obj := by
  obtain ⟨A, hA⟩ := lowerTruncationComparison_offset_id_exists E c
  exact ⟨A.presentation, hA⟩

end AlgebraicGeometry.Scheme

end
