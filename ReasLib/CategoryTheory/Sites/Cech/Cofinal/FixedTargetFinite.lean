module

public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.FixedTarget
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.NativeModules
public import ReasLib.CategoryTheory.Sites.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite fixed-target cofinal Cech systems

This leaf is the universe-polymorphic, fixed-target form of Lemma 21.16.1.  Finiteness is a
property of each selected cover; no finite-product instance is required for unrelated slices.
As in `CofinalSystem`, cofinality tests covering families with index types in `Type w`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe i vi z w v u

namespace CategoryTheory.Sheaf.Cech.FixedTarget

variable {C : Type u} [Category.{v} C]

/-- A fixed-target cofinal Cech system whose selected covers have finite index. -/
@[stacks 0739 "finite fixed-target cofinal Cech system"]
structure FiniteCoverings
    (J : GrothendieckTopology C) (B : Set C)
    (Cov : ∀ U : C, Set (Cover.{w} U)) : Prop
    extends CofinalSystem J B Cov where
  /-- Every selected cover has finite index. -/
  finite : ∀ ⦃U : C⦄ {cover : Cover.{w} U}, cover ∈ Cov U →
    Finite cover.toFormalCoproduct.I

namespace FiniteCoverings.Compatibility

/-- Every original member of a selected finite cover lies in the controlled object family. -/
theorem members_mem
    {J : GrothendieckTopology C} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : FiniteCoverings J B Cov) {U : C} {cover : Cover.{w} U}
    (hcover : cover ∈ Cov U) (i : cover.toFormalCoproduct.I) :
    (cover.family i).left ∈ B := by
  exact CofinalSystem.members_mem hCov.toCofinalSystem hcover i

end FiniteCoverings.Compatibility

namespace FiniteCoverings

-- Preserve the existing facade name without declaring over the inherited `members_mem` field.
export Compatibility (members_mem)

/-- Every degree of the nerve of a selected finite cover has finite index. This uses only
finiteness of the original family, not finite products in unrelated slice categories. -/
theorem finite_index
    {J : GrothendieckTopology C} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : FiniteCoverings J B Cov) {U : C} {cover : Cover.{w} U}
    (hcover : cover ∈ Cov U) (n : ℕ) : Finite (cover.index n) := by
  letI := hCov.finite hcover
  change Finite (Fin (n + 1) → cover.toFormalCoproduct.I)
  infer_instance

/-- A finite fixed-target cofinal system refines every `w`-universe covering family over a
controlled object. -/
theorem exists_refinement
    {J : GrothendieckTopology C} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : FiniteCoverings J B Cov) {U : C} (hU : U ∈ B)
    (family : FormalCoproduct.{w} (Over U)) (hfamily : (J.over U).CoversTop family.obj) :
    ∃ cover : Cover.{w} U,
      cover ∈ Cov U ∧ Nonempty (cover.toFormalCoproduct ⟶ family) :=
  hCov.toCofinalSystem.cofinal hU family hfamily

end FiniteCoverings

namespace FiniteCoverings

/-- Covering in the slice is covering by the underlying arrows. -/
theorem coveringSieve_mem
    {J : GrothendieckTopology C} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : FiniteCoverings J B Cov) {U : C} {cover : Cover.{w} U}
    (hcover : cover ∈ Cov U) :
    Sieve.ofArrows (fun i ↦ (cover.family i).left)
      (fun i ↦ (cover.family i).hom) ∈ J U := by
  have hc := ((J.over U).coversTop_iff_of_isTerminal _
    (Over.mkIdTerminal (X := U)) cover.family).mp (hCov.coversTop hcover)
  rw [← Sieve.ofArrows_eq_ofObjects (Over.mkIdTerminal (X := U)) cover.family
    (fun i ↦ Over.homMk (cover.family i).hom (Category.comp_id _))] at hc
  rwa [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows] at hc

set_option backward.isDefEq.respectTransparency false in
/-- Fixed-universe cofinality applies to every covering sieve once the slice is small.
The index is a shrinking of the arrows in the sieve, with no choice of local sections. -/
theorem exists_refinement_of_sieve
    {J : GrothendieckTopology C} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : FiniteCoverings J B Cov) {U : C} [Small.{w} (Over U)]
    (hU : U ∈ B) (S : Sieve U) (hS : S ∈ J U) :
    ∃ cover : Cover.{w} U, cover ∈ Cov U ∧ ∀ i, S (cover.family i).hom := by
  let A := {V : Over U // S V.hom}
  let e := (equivShrink.{w} A).symm
  let L : FormalCoproduct.{w} (Over U) := ⟨Shrink.{w} A, fun i ↦ (e i).val⟩
  have hL : (J.over U).CoversTop L.obj := by
    apply ((J.over U).coversTop_iff_of_isTerminal _ (Over.mkIdTerminal (X := U)) L.obj).2
    rw [← Sieve.ofArrows_eq_ofObjects (Over.mkIdTerminal (X := U)) L.obj
      (fun i ↦ Over.homMk (L.obj i).hom (Category.comp_id _))]
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply J.superset_covering _ hS
    intro V f hf
    have he : L.obj (e.symm ⟨Over.mk f, hf⟩) = Over.mk f := by
      dsimp only [L]
      rw [e.apply_symm_apply]
    change Sieve.ofArrows (fun i ↦ (L.obj i).left) (fun i ↦ (L.obj i).hom) f
    apply (Sieve.mem_ofArrows_iff _ _ _).2
    exact ⟨e.symm ⟨Over.mk f, hf⟩, (eqToIso he).inv.left,
      (Over.w (eqToIso he).inv).symm⟩
  obtain ⟨cover, hcover, ⟨r⟩⟩ := hCov.exists_refinement hU L hL
  refine ⟨cover, hcover, fun i ↦ ?_⟩
  rw [← Over.w (r.φ i)]
  exact S.downward_closed (e (r.f i)).property (r.φ i).left

/-- Controlled objects are quasi-compact. Only cofinality and finiteness are used. -/
theorem quasiCompactObject
    {J : GrothendieckTopology C} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : FiniteCoverings J B Cov) {U : C} [Small.{w} (Over U)]
    (hU : U ∈ B) : J.QuasiCompactObject U := by
  intro S
  obtain ⟨cover, hcover, hmem⟩ := hCov.exists_refinement_of_sieve hU S.val S.condition
  letI := hCov.finite hcover
  let f : cover.toFormalCoproduct.I → S.Arrow :=
    fun i ↦ ⟨(cover.family i).left, (cover.family i).hom, hmem i⟩
  refine ⟨Set.range f, Set.finite_range f, ?_⟩
  apply J.superset_covering _ (hCov.coveringSieve_mem hcover)
  rintro V k ⟨Z, g, l, ⟨i⟩, rfl⟩
  exact ⟨_, g, _, ⟨(⟨f i, Set.mem_range_self i⟩ : Set.range f)⟩, rfl⟩

/-- Quasi-compactness transports along an actual isomorphism. This proof does not use the
legacy admitted isomorphism-invariance instance for quasi-compact objects. -/
theorem quasiCompactObject_of_iso {J : GrothendieckTopology C} {X Y : C}
    (e : X ≅ Y) (hX : J.QuasiCompactObject X) : J.QuasiCompactObject Y := by
  intro S
  let T : J.Cover X := ⟨S.val.pullback e.hom, J.pullback_stable e.hom S.condition⟩
  obtain ⟨A, hA, hcover⟩ := hX T
  letI := hA.to_subtype
  let f : A → S.Arrow := fun a ↦ ⟨a.val.Y, a.val.f ≫ e.hom, a.val.hf⟩
  refine ⟨Set.range f, Set.finite_range f, ?_⟩
  apply (J.pullback_mem_iff_of_isIso (i := e.hom)).mp
  apply J.superset_covering _ hcover
  rintro V k ⟨Z, g, l, ⟨a⟩, rfl⟩
  exact ⟨_, g, _, ⟨(⟨f a, Set.mem_range_self a⟩ : Set.range f)⟩,
    (Category.assoc _ _ _).symm⟩

end FiniteCoverings

namespace Cover

/-- The selected twofold intersection is a genuine pullback cone. -/
def pairwisePullbackCone {U : C} (cover : Cover.{w} U)
    (i j : cover.toFormalCoproduct.I) :
    PullbackCone (cover.family i).hom (cover.family j).hom := by
  let t : Fin 2 → cover.toFormalCoproduct.I := ![i, j]
  letI := familyHasProduct cover.family 1 t
  exact PullbackCone.mk (Pi.π (cover.family ∘ t) 0).left
    (Pi.π (cover.family ∘ t) 1).left
    ((Over.w (Pi.π (cover.family ∘ t) 0)).trans
      (Over.w (Pi.π (cover.family ∘ t) 1)).symm)

/-- The pullback universal property uses just the selected product in the slice. -/
def isLimit_pairwisePullbackCone {U : C} (cover : Cover.{w} U)
    (i j : cover.toFormalCoproduct.I) : IsLimit (cover.pairwisePullbackCone i j) := by
  let t : Fin 2 → cover.toFormalCoproduct.I := ![i, j]
  letI := familyHasProduct cover.family 1 t
  let b : BinaryFan (cover.family i) (cover.family j) :=
    BinaryFan.mk (Pi.π (cover.family ∘ t) 0) (Pi.π (cover.family ∘ t) 1)
  have hb : IsLimit b := by
    apply BinaryFan.isLimitMk
      (fun s ↦ Pi.lift (fun k : Fin 2 ↦
        Fin.cases s.fst (Fin.cases s.snd (fun k ↦ Fin.elim0 k)) k))
    · intro s
      exact Pi.lift_π _ 0
    · intro s
      exact Pi.lift_π _ 1
    · intro s m hm₀ hm₁
      apply Pi.hom_ext
      intro k
      fin_cases k
      · rw [Pi.lift_π]
        exact hm₀
      · rw [Pi.lift_π]
        exact hm₁
  exact IsLimit.pullbackConeEquivBinaryFanInverse hb

end Cover

namespace FiniteCoverings

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-target finite system supplies precisely the finite quasi-compact-overlap
refinements used by the sections theorem. No products in unrelated slices are assumed. -/
theorem hasCofinalRefinement
    {J : GrothendieckTopology C} {B : Set C}
    {Cov : ∀ U : C, Set (Cover.{w} U)}
    (hCov : FiniteCoverings J B Cov)
    (hsmall : ∀ V ∈ B, Small.{w} (Over V))
    {U : C} (hU : U ∈ B) : J.HasCofinalRefinement U := by
  classical
  letI := hsmall U hU
  constructor
  intro A hA
  obtain ⟨cover, hcover, hmem⟩ := hCov.exists_refinement_of_sieve hU A.toSieve hA
  letI := hCov.finite hcover
  let e : ULift.{max u v} (Fin (Nat.card cover.toFormalCoproduct.I)) ≃
      cover.toFormalCoproduct.I :=
    Equiv.ulift.trans (Finite.equivFin cover.toFormalCoproduct.I).symm
  let D : SemiRepresentableFamily.Over.{max u v} U :=
    ⟨ULift.{max u v} (Fin (Nat.card cover.toFormalCoproduct.I)), fun i ↦ cover.family (e i)⟩
  have hfactor (i : D.index) : ∃ j : A.index,
      ∃ g : (D.obj i).left ⟶ (A.obj j).left, g ≫ (A.obj j).hom = (D.obj i).hom := by
    obtain ⟨j, g, hg⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp (hmem (e i))
    exact ⟨j, g, hg.symm⟩
  choose f g hg using hfactor
  let r : D ⟶ A := ⟨f, fun i ↦ Over.homMk (g i) (hg i)⟩
  have hpair : D.toPresieve.HasPairwisePullbacks := by
    constructor
    rintro V W f ⟨i⟩ g ⟨j⟩
    exact ⟨⟨⟨cover.pairwisePullbackCone (e i) (e j),
      cover.isLimit_pairwisePullbackCone (e i) (e j)⟩⟩⟩
  letI := hpair
  refine ⟨D, inferInstance, r, hpair, ?_, ?_⟩
  · apply J.superset_covering _ (hCov.coveringSieve_mem hcover)
    rintro V k ⟨Z, g, l, ⟨i⟩, rfl⟩
    have he : D.obj (e.symm i) = cover.family i := by
      change cover.family (e (e.symm i)) = cover.family i
      rw [e.apply_symm_apply]
    have hm : D.toSieve (cover.family i).hom := by
      apply (Sieve.mem_ofArrows_iff _ _ _).2
      exact ⟨e.symm i, (eqToIso he).inv.left, (Over.w (eqToIso he).inv).symm⟩
    exact D.toSieve.downward_closed hm g
  · intro i j
    let p := cover.isLimit_pairwisePullbackCone (e i) (e j)
    letI : HasPullback (cover.family (e i)).hom (cover.family (e j)).hom :=
      ⟨⟨⟨_, p⟩⟩⟩
    let t : cover.index 1 := ![e i, e j]
    letI := hsmall _ (hCov.intersections_mem hcover 1 t)
    have hqc : J.QuasiCompactObject (cover.intersection 1 t) :=
      hCov.quasiCompactObject (hCov.intersections_mem hcover 1 t)
    exact quasiCompactObject_of_iso
      (p.conePointUniqueUpToIso (limit.isLimit _))
      hqc

end FiniteCoverings

section Cohomology

variable {J : GrothendieckTopology C}
variable {I : Type i} [Category.{vi} I] [IsFiltered I]
variable [HasSheafify J AddCommGrpCat.{max w v}]
variable [HasExt.{z} (Sheaf J AddCommGrpCat.{max w v})]

/-- Lemma 21.16.1 (0739): on a finite fixed-target cofinal system, filtered colimits commute with
objectwise sheaf cohomology. -/
@[stacks 0739 "filtered-colimit comparison on a finite fixed-target Cech system"]
theorem cohomologyOverObject_colimitComparison_isIso
    (B : Set C) (Cov : ∀ U : C, Set (Cover.{w} U))
    (hCov : FiniteCoverings J B Cov)
    (ℱ : I ⥤ Sheaf J AddCommGrpCat.{max w v}) [HasColimit ℱ] (p : ℕ)
    {U : C}
    [HasColimit (ℱ ⋙ Sheaf.cohomologyOverObjectFunctor.{z, w, v, u} J U p)]
    (hU : U ∈ B) :
    IsIso (colimit.post ℱ (Sheaf.cohomologyOverObjectFunctor.{z, w, v, u} J U p)) := sorry

end Cohomology

end CategoryTheory.Sheaf.Cech.FixedTarget
