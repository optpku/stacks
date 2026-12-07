module

public import ReasLib.AlgebraicGeometry.CycleGroup.Point
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle.Additivity
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent.SupportDimension.Serre
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.SerreQuotient
import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Additivity

/-!
# Cycles and the dimension-graded Grothendieck group

This file defines the Serre quotient of coherent sheaves in two consecutive support
dimensions and the two concrete additive maps comparing its Grothendieck group with cycles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Inside coherent sheaves supported in dimension at most `k`, the objects supported in
dimension at most `k - 1`. -/
def lowerCoh {X : Scheme.{u}} (d : X → ℤ) (k : ℤ) :
    ObjectProperty (RingedSpace.CohLE X.toRingedSpace d k) :=
  (RingedSpace.Coh.supportDimensionLE d (k - 1)).inverseImage
    (RingedSpace.Coh.supportDimensionLE d k).ι

/-- Membership in `lowerCoh d k` is the pointwise support bound `d x ≤ k - 1`. -/
theorem lowerCoh_iff {X : Scheme.{u}} (d : X → ℤ) (k : ℤ)
    (F : RingedSpace.CohLE X.toRingedSpace d k) :
    lowerCoh d k F ↔
      ∀ x ∈ RingedSpace.moduleSupport F.obj.obj, d x ≤ k - 1 := by
  simpa [lowerCoh, ObjectProperty.inverseImage] using
    (RingedSpace.Coh.supportDimensionLE_iff d (k - 1) F.obj)

/-- The lower-dimensional coherent objects form the canonical Serre class in the
upper-dimensional coherent category. -/
instance lowerCohIsSerreClass
    {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ) :
    -- The morphism `f` canonically supplies `IsLocallyNoetherian X`.
    -- Local instance justification (proof-local temporary data): `f` is not inferable from `X`.
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    (lowerCoh (f.relativeDimensionFunction δ) k).IsSerreClass := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  unfold lowerCoh
  infer_instance

/-- The Serre quotient `Coh≤k(X) / Coh≤k-1(X)` for the relative dimension function. -/
abbrev GradedCoh
    {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ) :=
  -- The morphism `f` canonically supplies `IsLocallyNoetherian X`.
  -- Local instance justification (proof-local temporary data): `f` is not inferable from `X`.
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  (lowerCoh (f.relativeDimensionFunction δ) k).isoModSerre.Localization

/-- The quotient image of an object of `Coh≤k(X)`. -/
noncomputable def gradedQuotientObj
    {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) :
    GradedCoh f δ k :=
  -- The morphism `f` canonically supplies `IsLocallyNoetherian X`.
  -- Local instance justification (proof-local temporary data): `f` is not inferable from `X`.
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  (lowerCoh (f.relativeDimensionFunction δ) k).isoModSerre.Q.obj F

/-- The quotient-object construction is the object map of the canonical Serre quotient. -/
theorem gradedQuotientObj_eq
    {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) :
    -- The morphism `f` canonically supplies `IsLocallyNoetherian X`.
    -- Local instance justification (proof-local temporary data): `f` is not inferable from `X`.
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    gradedQuotientObj f δ k F =
      (lowerCoh (f.relativeDimensionFunction δ) k).isoModSerre.Q.obj F := by
  rfl

/-- The Grothendieck group of `Coh≤k(X) / Coh≤k-1(X)`. -/
abbrev GradedK0
    {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S] [LocallyOfFiniteType f]
    (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ) :=
  AbelianK0 (GradedCoh f δ k)

namespace GradedK0

variable {S X : Scheme.{u}} (f : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType f] (δ : S → ℤ) [IsDimensionFunction δ] (k : ℤ)

/-- The Grothendieck class of a coherent object after passage to the graded Serre quotient. -/
noncomputable def of
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) :
    GradedK0 f δ k :=
  AbelianK0.of (gradedQuotientObj f δ k F)

/-- `of` is the class of the canonical quotient object. -/
theorem of_def
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) :
    of f δ k F = AbelianK0.of (gradedQuotientObj f δ k F) := by
  rfl

/-- The coproduct of reduced point-closure structure sheaves indexed by the positive
coefficients of a cycle. -/
noncomputable def positiveModule
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) : X.Modules :=
  ∐ fun i : Σ x : X, Fin (Int.toNat (α.1 x)) ↦
    closedSubschemeStructureSheafOn (PointClosure.reducedStructure i.1).ideal

/-- The positive coproduct attached to a cycle is coherent. -/
instance positiveModuleIsCoherent
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    (positiveModule f δ k α).IsCoherent := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The positive coproduct attached to a degree-`k` cycle is supported in dimension at most
`k`. -/
theorem positiveModule_support_le
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    ∀ x ∈ RingedSpace.moduleSupport (positiveModule f δ k α),
      f.relativeDimensionFunction δ x ≤ k := by
  classical
  intro y hy
  by_contra h
  let J := Σ x : X, Fin (Int.toNat (α.1 x))
  let M (i : J) :=
    closedSubschemeStructureSheafOn (PointClosure.reducedStructure i.1).ideal
  let T := RingedSpace.stalkModuleFunctor (X := X.toRingedSpace) y
  have hdim (i : J) : f.relativeDimensionFunction δ i.1 = k := by
    apply (AlgebraicCycle.mem_dimensionSubgroup _ _ _).1 α.property
    intro hi
    have hlt := i.2.isLt
    simp [hi] at hlt
  have hz (i : J) : IsZero (T.obj (M i)) := by
    apply ModuleCat.isZero_iff_subsingleton.mpr
    have hnot : y ∉ RingedSpace.moduleSupport (M i) := by
      intro hmem
      exact h (PointClosure.structureSheafOn_support_le f δ k i.1 (hdim i) y hmem)
    have heq (m : RingedSpace.stalkModuleCat (M i) y) : m = 0 := by
      by_contra hm
      exact hnot ((RingedSpace.mem_moduleSupport_iff (M i) y).2 ⟨m, hm⟩)
    exact ⟨fun a b ↦ (heq a).trans (heq b).symm⟩
  have hzero : IsZero (T.obj (positiveModule f δ k α)) :=
    (isColimitOfPreserves T (colimit.isColimit (Discrete.functor M))).isZero_pt
      ((Discrete.functor M ⋙ T).isZero (fun i ↦ hz i.as))
  obtain ⟨m, hm⟩ := (RingedSpace.mem_moduleSupport_iff _ y).1 hy
  exact hm ((ModuleCat.isZero_iff_subsingleton.mp hzero).elim m 0)

/-- The positive coproduct, bundled as an object of `Coh≤k(X)`. -/
noncomputable def positiveObject
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k :=
  ⟨⟨positiveModule f δ k α, positiveModuleIsCoherent f δ k α⟩,
    (RingedSpace.Coh.supportDimensionLE_iff
      (f.relativeDimensionFunction δ) k _).2 (positiveModule_support_le f δ k α)⟩

/-- The underlying module of `positiveObject` is its explicit locally finite coproduct. -/
theorem positiveObject_obj
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    (positiveObject f δ k α).obj.obj = positiveModule f δ k α := by
  rfl

/-- The coproduct of reduced point-closure structure sheaves indexed by the absolute values
of the negative coefficients of a cycle. -/
noncomputable def negativeModule
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) : X.Modules :=
  ∐ fun i : Σ x : X, Fin (Int.toNat (-α.1 x)) ↦
    closedSubschemeStructureSheafOn (PointClosure.reducedStructure i.1).ideal

/-- The negative coproduct attached to a cycle is coherent. -/
instance negativeModuleIsCoherent
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    (negativeModule f δ k α).IsCoherent := by
  change (positiveModule f δ k (-α)).IsCoherent
  exact positiveModuleIsCoherent f δ k (-α)

/-- The negative coproduct attached to a degree-`k` cycle is supported in dimension at most
`k`. -/
theorem negativeModule_support_le
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    ∀ x ∈ RingedSpace.moduleSupport (negativeModule f δ k α),
      f.relativeDimensionFunction δ x ≤ k := by
  exact positiveModule_support_le f δ k (-α)

/-- The negative coproduct, bundled as an object of `Coh≤k(X)`. -/
noncomputable def negativeObject
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k :=
  ⟨⟨negativeModule f δ k α, negativeModuleIsCoherent f δ k α⟩,
    (RingedSpace.Coh.supportDimensionLE_iff
      (f.relativeDimensionFunction δ) k _).2 (negativeModule_support_le f δ k α)⟩

/-- The underlying module of `negativeObject` is its explicit locally finite coproduct. -/
theorem negativeObject_obj
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    (negativeObject f δ k α).obj.obj = negativeModule f δ k α := by
  rfl

/-- The value of the cycle-to-`K₀` map: the positive coproduct class minus the negative
coproduct class. -/
noncomputable def toK0Value
    (α : CycleGroup X (f.relativeDimensionFunction δ) k) : GradedK0 f δ k :=
  of f δ k (positiveObject f δ k α) - of f δ k (negativeObject f δ k α)

/-- The cycle-to-`K₀` value sends zero to zero. -/
theorem toK0Value_zero : toK0Value f δ k 0 = 0 := by
  simp [toK0Value, positiveObject, negativeObject, positiveModule, negativeModule]

/-- The cycle-to-`K₀` value preserves addition. -/
theorem toK0Value_add
    (α β : CycleGroup X (f.relativeDimensionFunction δ) k) :
    toK0Value f δ k (α + β) = toK0Value f δ k α + toK0Value f δ k β := sorry

/-- The additive map from degree-`k` cycles to the Grothendieck group of the graded coherent
quotient. -/
noncomputable def toK0 :
    CycleGroup X (f.relativeDimensionFunction δ) k →+ GradedK0 f δ k where
  toFun := toK0Value f δ k
  map_zero' := toK0Value_zero f δ k
  map_add' := toK0Value_add f δ k

/-- The map `toK0` is computed by the difference of the explicit positive and negative
coproduct classes. -/
theorem toK0_apply (α : CycleGroup X (f.relativeDimensionFunction δ) k) :
    toK0 f δ k α =
      of f δ k (positiveObject f δ k α) - of f δ k (negativeObject f δ k α) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On a point cycle, `toK0` is the quotient class of the reduced point-closure structure
sheaf. -/
theorem toK0_point (x : X) (hx : f.relativeDimensionFunction δ x = k) :
    toK0 f δ k (CycleGroup.point (f.relativeDimensionFunction δ) k x hx) =
      of f δ k
        ⟨⟨closedSubschemeStructureSheafOn (PointClosure.reducedStructure x).ideal,
            @PointClosure.instIsCoherentStructureSheafOn X
              (LocallyOfFiniteType.isLocallyNoetherian f) x⟩,
          (RingedSpace.Coh.supportDimensionLE_iff
            (f.relativeDimensionFunction δ) k _).2
            (PointClosure.structureSheafOn_support_le f δ k x hx)⟩ := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let α := CycleGroup.point (f.relativeDimensionFunction δ) k x hx
  let M := closedSubschemeStructureSheafOn (PointClosure.reducedStructure x).ideal
  let F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k :=
    ⟨⟨M, inferInstance⟩,
      (RingedSpace.Coh.supportDimensionLE_iff _ _ _).2
        (PointClosure.structureSheafOn_support_le f δ k x hx)⟩
  change toK0Value f δ k α = of f δ k F
  have hα (y : X) : α.1 y = if y = x then 1 else 0 := by
    exact Function.locallyFinsuppWithin.single_apply
  let J := Σ y : X, Fin (Int.toNat (α.1 y))
  let j : J := ⟨x, ⟨0, by simp [hα]⟩⟩
  have hJ (i : J) : i.1 = x := by
    by_contra h
    have hi := i.2.isLt
    simp [hα, h] at hi
  letI : Unique J :=
    { default := j
      uniq := by
        rintro ⟨y, i⟩
        have hy : y = x := hJ ⟨y, i⟩
        subst y
        apply congrArg (Sigma.mk x)
        apply Fin.ext
        change i.val = 0
        have hi := i.isLt
        have hαx : Int.toNat (α.1 x) = 1 := by simp [hα]
        have hi' : i.val < 1 := lt_of_lt_of_eq hi hαx
        omega }
  let e : positiveModule f δ k α ≅ M :=
    coproductUniqueIso (fun i : J ↦
      closedSubschemeStructureSheafOn (PointClosure.reducedStructure i.1).ideal)
  let P := RingedSpace.Coh.supportDimensionLE (f.relativeDimensionFunction δ) k
  let I := P.ι ⋙ (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).ι
  letI : I.Additive := by
    dsimp [I, P]
    infer_instance
  letI : I.Faithful := by
    dsimp [I, P]
    infer_instance
  have hp : of f δ k (positiveObject f δ k α) = of f δ k F := by
    exact AbelianK0.of_iso ((lowerCoh (f.relativeDimensionFunction δ) k).isoModSerre.Q.mapIso
      (P.isoMk ((SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).isoMk e)))
  have hz : IsZero (negativeModule f δ k α) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply Sigma.hom_ext
    intro i
    have hi := i.2.isLt
    by_cases hy : i.1 = x <;> simp [hα, hy] at hi
  have hn : IsZero (negativeObject f δ k α) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply I.map_injective
    change 𝟙 (negativeModule f δ k α) = 0
    exact (IsZero.iff_id_eq_zero _).1 hz
  have hn' : of f δ k (negativeObject f δ k α) = 0 := by
    exact (AbelianK0.of_iso
      ((lowerCoh (f.relativeDimensionFunction δ) k).isoModSerre.Q.map_isZero hn).isoZero).trans
        AbelianK0.of_zero
  rw [toK0Value, hp, hn', sub_zero]

/-- The cycle associated to an object of `Coh≤k(X)`. -/
noncomputable def objectCycle
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) :
    CycleGroup X (f.relativeDimensionFunction δ) k :=
  ⟨@associatedCycle X (LocallyOfFiniteType.isLocallyNoetherian f) F.obj.obj
      F.obj.property (f.relativeDimensionFunction δ) k,
    @associatedCycle_mem_dimensionSubgroup X
      (LocallyOfFiniteType.isLocallyNoetherian f) F.obj.obj F.obj.property
      (f.relativeDimensionFunction δ) k⟩

/-- The underlying algebraic cycle of `objectCycle F` is the existing associated cycle of
the coherent module `F`. -/
theorem objectCycle_apply
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) (x : X) :
    CycleGroup.toAlgebraicCycle (f.relativeDimensionFunction δ) k
        (objectCycle f δ k F) x =
      @associatedCycle X (LocallyOfFiniteType.isLocallyNoetherian f) F.obj.obj
        F.obj.property (f.relativeDimensionFunction δ) k x := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The associated-cycle object function kills the defining short-exact relations in
`Coh≤k(X)`. -/
theorem objectCycle_relations_le_ker :
    AbelianK0.relations
        (RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) ≤
      (FreeAbelianGroup.lift (objectCycle f δ k)).ker := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  apply AbelianK0.relations_le_ker_of_shortExact
  intro C hC
  let I := (RingedSpace.Coh.supportDimensionLE (f.relativeDimensionFunction δ) k).ι ⋙
    (SheafOfModules.isCoherent X.toRingedSpace.ringCatSheaf).ι
  letI : I.Additive := by
    dsimp [I]
    infer_instance
  letI : PreservesFiniteLimits I := by
    dsimp [I]
    infer_instance
  letI : PreservesFiniteColimits I := by
    dsimp [I]
    infer_instance
  letI : C.X₁.obj.obj.IsCoherent := C.X₁.obj.property
  letI : C.X₂.obj.obj.IsCoherent := C.X₂.obj.property
  letI : C.X₃.obj.obj.IsCoherent := C.X₃.obj.property
  apply Subtype.ext
  exact @associatedCycle_eq_add_of_shortExact S X f inferInstance inferInstance δ
    inferInstance k (C.map I) C.X₁.obj.property C.X₂.obj.property C.X₃.obj.property
    (hC.map_of_exact I)
    (fun _ hx ↦ RingedSpace.CohLE.support_le C.X₁ hx)
    (fun _ hx ↦ RingedSpace.CohLE.support_le C.X₂ hx)
    (fun _ hx ↦ RingedSpace.CohLE.support_le C.X₃ hx)

/-- The associated-cycle homomorphism on `K₀(Coh≤k(X))`. -/
noncomputable def upperToCycle :
    AbelianK0 (RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) →+
      CycleGroup X (f.relativeDimensionFunction δ) k :=
  AbelianK0.lift (objectCycle f δ k) (objectCycle_relations_le_ker f δ k)

/-- The upper associated-cycle homomorphism sends an object class to its associated cycle. -/
theorem upperToCycle_of
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) :
    upperToCycle f δ k (AbelianK0.of F) = objectCycle f δ k F := by
  apply AbelianK0.lift_of

/-- The canonical surjection from `K₀(Coh≤k(X))` to the graded Grothendieck group. -/
noncomputable abbrev quotientK0 :
    AbelianK0 (RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) →+
      GradedK0 f δ k :=
  -- The morphism `f` canonically supplies `IsLocallyNoetherian X`.
  -- Local instance justification (proof-local temporary data): `f` is not inferable from `X`.
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  ObjectProperty.SerreClassLocalization.quotientK0
    (lowerCoh (f.relativeDimensionFunction δ) k)

omit [IsDimensionFunction δ] in
set_option backward.isDefEq.respectTransparency false in
/-- A coherent object supported in dimensions at most `k - 1` has zero degree-`k` cycle. -/
theorem objectCycle_eq_zero_of_lowerCoh
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k)
    (hF : lowerCoh (f.relativeDimensionFunction δ) k F) :
    objectCycle f δ k F = 0 := by
  classical
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro x
  simp only [objectCycle, associatedCycle]
  apply if_neg
  rintro ⟨hx, hk⟩
  have hle := (lowerCoh_iff (f.relativeDimensionFunction δ) k F).1 hF x hx.1
  omega

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the quotient map is contained in the kernel of the associated-cycle map. -/
theorem quotientKer_le_upperToCycleKer :
    (quotientK0 f δ k).ker ≤ (upperToCycle f δ k).ker := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let P := lowerCoh (f.relativeDimensionFunction δ) k
  letI : P.IsSerreClass := by
    dsimp [P]
    infer_instance
  letI : ObjectProperty.IsWeakSerreClass P :=
    ObjectProperty.IsWeakSerreClass.ofIsSerreClass P
  letI : P.ContainsZero := inferInstance
  letI : P.IsClosedUnderKernels := inferInstance
  letI : P.IsClosedUnderCokernels := inferInstance
  letI : P.IsClosedUnderFiniteProducts := inferInstance
  letI : Abelian P.FullSubcategory := by
    infer_instance
  have hcomp : (upperToCycle f δ k).comp
      (ObjectProperty.SerreClassLocalization.inclusionK0 P) = 0 := by
    apply AbelianK0.hom_ext
    intro F
    exact (congrArg (upperToCycle f δ k)
      (ObjectProperty.SerreClassLocalization.inclusionK0_of P F)).trans
        ((upperToCycle_of f δ k F.obj).trans
          (objectCycle_eq_zero_of_lowerCoh f δ k F.obj F.property))
  intro x hx
  obtain ⟨y, rfl⟩ := (ObjectProperty.SerreClassLocalization.k0_exact P x).1 hx
  exact DFunLike.congr_fun hcomp y

/-- The associated-cycle homomorphism descended to the graded Serre quotient. -/
noncomputable def toCycle :
    GradedK0 f δ k →+ CycleGroup X (f.relativeDimensionFunction δ) k :=
  -- The morphism `f` canonically supplies `IsLocallyNoetherian X`.
  -- Local instance justification (proof-local temporary data): `f` is not inferable from `X`.
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  (quotientK0 f δ k).liftOfSurjective
    (ObjectProperty.SerreClassLocalization.quotientK0_surjective
      (lowerCoh (f.relativeDimensionFunction δ) k))
    ⟨upperToCycle f δ k, quotientKer_le_upperToCycleKer f δ k⟩

/-- Descending `upperToCycle` through the quotient commutes with the quotient map. -/
theorem toCycle_comp_quotientK0 :
    (toCycle f δ k).comp (quotientK0 f δ k) = upperToCycle f δ k := by
  ext x
  simp [toCycle]

/-- The descended map sends the quotient class of a coherent object to its associated cycle. -/
theorem toCycle_of
    (F : RingedSpace.CohLE X.toRingedSpace (f.relativeDimensionFunction δ) k) :
    toCycle f δ k (of f δ k F) = objectCycle f δ k F := by
  change toCycle f δ k (quotientK0 f δ k (AbelianK0.of F)) = _
  calc
    toCycle f δ k (quotientK0 f δ k (AbelianK0.of F)) =
        upperToCycle f δ k (AbelianK0.of F) := by
      simpa using (DFunLike.congr_fun (toCycle_comp_quotientK0 f δ k)
        (AbelianK0.of F))
    _ = objectCycle f δ k F := upperToCycle_of f δ k F

/-- The descended associated-cycle map is uniquely characterized by its composite with the
surjective quotient map. -/
theorem toCycle_unique
    (g : GradedK0 f δ k →+ CycleGroup X (f.relativeDimensionFunction δ) k)
    (hg : g.comp (quotientK0 f δ k) = upperToCycle f δ k) :
    g = toCycle f δ k := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x, rfl⟩ :=
    ObjectProperty.SerreClassLocalization.quotientK0_surjective
      (lowerCoh (f.relativeDimensionFunction δ) k) y
  calc
    g (quotientK0 f δ k x) = upperToCycle f δ k x := by
      simpa using DFunLike.congr_fun hg x
    _ = toCycle f δ k (quotientK0 f δ k x) := by
      simpa using (DFunLike.congr_fun (toCycle_comp_quotientK0 f δ k) x).symm

end GradedK0

end AlgebraicGeometry.Scheme.Modules
