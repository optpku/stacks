module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Properties
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The cocycle-class comparison for a left exact functor

The comparison is induced by the actual kernel cones and the homology quotient.
In particular its definition needs no acyclicity or choice of a derived model.
The equation `homologyπ_homologyComparison` specifies its value on cycle classes.

For a nonnegative cochain complex, `Model.homologyComparison_isIso` proves that
this same map is invertible if the terms and homology objects are acyclic for
the specified right-derived functor and comparison unit. The proof alternates
the actual cycles--term--boundaries and boundaries--cycles--homology short exact
rows, and uses the long exact cohomology sequence of that model (Stacks 015D).
`Model.homologyComparison_isIso_of_units` accepts acyclicity directly as
invertibility of the model unit on the corresponding degree-zero objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w

namespace CategoryTheory.Functor.Derived.CohomologyComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The canonical map from cycles after applying a left exact functor. -/
def cyclesComparison (K : ShortComplex C) : (K.map F).cycles ⟶ F.obj K.cycles :=
  (KernelFork.mapIsLimit _ K.cyclesIsKernel F).lift
    (KernelFork.ofι (K.map F).iCycles (K.map F).iCycles_g)

@[reassoc (attr := simp)]
theorem cyclesComparison_i (K : ShortComplex C) :
    cyclesComparison F K ≫ F.map K.iCycles = (K.map F).iCycles :=
  Fork.IsLimit.lift_ι _

/-- The cycles comparison is the unique comparison of the two actual kernel cones.
Its inverse is another limit lift, rather than the inverse of an admitted `IsIso`. -/
def cyclesComparisonIso (K : ShortComplex C) : (K.map F).cycles ≅ F.obj K.cycles :=
  IsLimit.conePointUniqueUpToIso (K.map F).cyclesIsKernel
    (KernelFork.mapIsLimit _ K.cyclesIsKernel F)

@[simp]
theorem cyclesComparisonIso_hom (K : ShortComplex C) :
    (cyclesComparisonIso F K).hom = cyclesComparison F K := by
  apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ K.cyclesIsKernel F)
  simp only [KernelFork.map_ι, KernelFork.ι_ofι]
  rw [cyclesComparison_i]
  exact IsLimit.conePointUniqueUpToIso_hom_comp (K.map F).cyclesIsKernel
    (KernelFork.mapIsLimit _ K.cyclesIsKernel F) WalkingParallelPair.zero

@[reassoc (attr := simp)]
theorem toCycles_cyclesComparison (K : ShortComplex C) :
    (K.map F).toCycles ≫ cyclesComparison F K = F.map K.toCycles := by
  apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ K.cyclesIsKernel F)
  simp only [KernelFork.map_ι, KernelFork.ι_ofι]
  simp only [Category.assoc, cyclesComparison_i, ShortComplex.toCycles_i,
    ← F.map_comp, ShortComplex.toCycles_i]
  rfl

/-- The cocycle-class comparison `H(F(K)) ⟶ F(H(K))`. -/
def homologyComparison (K : ShortComplex C) :
    (K.map F).homology ⟶ F.obj K.homology :=
  (K.map F).descHomology (cyclesComparison F K ≫ F.map K.homologyπ) (by
    rw [← Category.assoc, toCycles_cyclesComparison, ← F.map_comp,
      K.toCycles_comp_homologyπ, F.map_zero])

@[reassoc (attr := simp)]
theorem homologyπ_homologyComparison (K : ShortComplex C) :
    (K.map F).homologyπ ≫ homologyComparison F K =
      cyclesComparison F K ≫ F.map K.homologyπ :=
  ShortComplex.π_descHomology _ _ _

/-- The value on cycle classes uniquely determines the comparison. -/
theorem homologyComparison_unique (K : ShortComplex C)
    (f : (K.map F).homology ⟶ F.obj K.homology)
    (h : (K.map F).homologyπ ≫ f = cyclesComparison F K ≫ F.map K.homologyπ) :
    f = homologyComparison F K := by
  apply (cancel_epi (K.map F).homologyπ).mp
  exact h.trans (homologyπ_homologyComparison F K).symm

/-- A cycle that is the image of a cycle in `K` is sent to the image of its class. -/
@[reassoc]
theorem mapped_cycle_class (K : ShortComplex C) {T : C}
    (z : T ⟶ K.X₂) (hz : z ≫ K.g = 0) :
    (K.map F).liftCycles (F.map z) (by
      change F.map z ≫ F.map K.g = 0
      rw [← F.map_comp, hz, F.map_zero]) ≫
        (K.map F).homologyπ ≫ homologyComparison F K =
      F.map (K.liftCycles z hz ≫ K.homologyπ) := by
  have hc : (K.map F).liftCycles (F.map z)
        (by
          change F.map z ≫ F.map K.g = 0
          rw [← F.map_comp, hz, F.map_zero]) ≫ cyclesComparison F K =
      F.map (K.liftCycles z hz) := by
    apply (cancel_mono (F.map K.iCycles)).mp
    rw [Category.assoc, cyclesComparison_i, ShortComplex.liftCycles_i,
      ← F.map_comp, ShortComplex.liftCycles_i]
  rw [homologyπ_homologyComparison, ← Category.assoc, hc, ← F.map_comp]

/-- The actual image of the presentation of homology by cycles and boundaries. -/
def mappedCyclesHomology (K : ShortComplex C) : ShortComplex D :=
  ShortComplex.mk (F.map K.toCycles) (F.map K.homologyπ) (by
    rw [← F.map_comp, K.toCycles_comp_homologyπ, F.map_zero])

private def cokernelColimitOfEq {X Y Z : D} {f g : X ⟶ Y}
    (hfg : f = g) {p : Y ⟶ Z} {hfp : f ≫ p = 0} {hgp : g ≫ p = 0}
    (h : IsColimit (CokernelCofork.ofπ p hgp)) :
    IsColimit (CokernelCofork.ofπ p hfp) := by
  subst g
  exact h

/-- A local criterion for the specified comparison: the image of the cycles presentation
must remain exact and its quotient map must remain epic. The resulting left homology data
uses the preserved kernel and this actual cokernel, so it identifies the specified map. -/
theorem homologyComparison_isIso_of_exact (K : ShortComplex C)
    (h : (mappedCyclesHomology F K).Exact) [Epi (F.map K.homologyπ)] :
    IsIso (homologyComparison F K) := by
  let hK := KernelFork.mapIsLimit _ K.cyclesIsKernel F
  have hf : hK.lift (KernelFork.ofι (K.map F).f (K.map F).zero) =
      F.map K.toCycles := by
    apply Fork.IsLimit.hom_ext hK
    simp only [KernelFork.map_ι, KernelFork.ι_ofι]
    rw [← F.map_comp, K.toCycles_i]
    exact Fork.IsLimit.lift_ι _
  haveI : Epi (mappedCyclesHomology F K).g := by
    change Epi (F.map K.homologyπ)
    infer_instance
  let hd : (K.map F).LeftHomologyData :=
    { K := F.obj K.cycles
      H := F.obj K.homology
      i := F.map K.iCycles
      π := F.map K.homologyπ
      wi := by
        change F.map K.iCycles ≫ F.map K.g = 0
        rw [← F.map_comp, K.iCycles_g, F.map_zero]
      hi := hK
      wπ := by rw [hf, ← F.map_comp, K.toCycles_comp_homologyπ, F.map_zero]
      hπ := by
        apply cokernelColimitOfEq hf
        exact h.gIsCokernel }
  have hc : hd.cyclesIso.hom = cyclesComparison F K := by
    apply Fork.IsLimit.hom_ext hK
    simp only [KernelFork.map_ι, KernelFork.ι_ofι]
    rw [cyclesComparison_i]
    exact hd.cyclesIso_hom_comp_i
  have hh : hd.homologyIso.hom = homologyComparison F K := by
    apply (cancel_epi (K.map F).homologyπ).mp
    rw [hd.homologyπ_comp_homologyIso_hom, homologyπ_homologyComparison, hc]
  rw [← hh]
  infer_instance

/-- The unique inverse of the specified comparison under the local exactness criterion.
The `IsIso` proof is the preceding proved comparison of kernel and cokernel data. -/
def homologyComparisonIsoOfExact (K : ShortComplex C)
    (h : (mappedCyclesHomology F K).Exact) [Epi (F.map K.homologyπ)] :
    (K.map F).homology ≅ F.obj K.homology := by
  letI := homologyComparison_isIso_of_exact F K h
  exact asIso (homologyComparison F K)

@[simp]
theorem homologyComparisonIsoOfExact_hom (K : ShortComplex C)
    (h : (mappedCyclesHomology F K).Exact) [Epi (F.map K.homologyπ)] :
    (homologyComparisonIsoOfExact F K h).hom = homologyComparison F K := rfl

/-- For a nonnegative complex the comparison on zeroth homology is already
invertible by left exactness; no acyclicity hypothesis is needed in degree zero. -/
def homologyZeroComparisonIso (K : CochainComplex C ℕ) :
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology 0) ≅
      F.obj (K.homology 0) :=
  (CochainComplex.isoHomologyπ₀ _).symm ≪≫ cyclesComparisonIso F (K.sc 0) ≪≫
    F.mapIso (CochainComplex.isoHomologyπ₀ K)

@[simp]
theorem homologyZeroComparisonIso_hom (K : CochainComplex C ℕ) :
    (homologyZeroComparisonIso F K).hom = homologyComparison F (K.sc 0) := by
  let L := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K
  apply (cancel_epi (L.homologyπ 0)).mp
  change L.homologyπ 0 ≫
      ((CochainComplex.isoHomologyπ₀ L).inv ≫
        (cyclesComparisonIso F (K.sc 0)).hom ≫ F.map (K.homologyπ 0)) = _
  rw [← Category.assoc, ← Category.assoc,
    HomologicalComplex.isoHomologyπ_hom_inv_id, Category.id_comp, cyclesComparisonIso_hom]
  exact (homologyπ_homologyComparison F (K.sc 0)).symm

/-- The specified comparison is invertible in degree zero by left exactness alone. -/
theorem homologyComparison_isIso_zero (K : CochainComplex C ℕ) :
    IsIso (homologyComparison F (K.sc 0)) := by
  rw [← homologyZeroComparisonIso_hom]
  infer_instance

@[reassoc]
theorem cyclesComparison_naturality {K L : ShortComplex C} (φ : K ⟶ L) :
    ShortComplex.cyclesMap (F.mapShortComplex.map φ) ≫ cyclesComparison F L =
      cyclesComparison F K ≫ F.map (ShortComplex.cyclesMap φ) := by
  apply Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ L.cyclesIsKernel F)
  simp only [KernelFork.map_ι, KernelFork.ι_ofι]
  erw [Category.assoc, cyclesComparison_i, ShortComplex.cyclesMap_i,
    Category.assoc, ← F.map_comp, ShortComplex.cyclesMap_i, F.map_comp,
    ← Category.assoc, cyclesComparison_i]
  rfl

@[reassoc]
theorem homologyComparison_naturality {K L : ShortComplex C} (φ : K ⟶ L) :
    ShortComplex.homologyMap (F.mapShortComplex.map φ) ≫ homologyComparison F L =
      homologyComparison F K ≫ F.map (ShortComplex.homologyMap φ) := by
  apply (cancel_epi (K.map F).homologyπ).1
  let ψ : K.map F ⟶ L.map F := F.mapShortComplex.map φ
  change (K.map F).homologyπ ≫ (ShortComplex.homologyMap ψ ≫ _) = _
  rw [← Category.assoc, ShortComplex.homologyπ_naturality ψ, Category.assoc,
    homologyπ_homologyComparison, ← Category.assoc]
  change (ShortComplex.cyclesMap (F.mapShortComplex.map φ) ≫ cyclesComparison F L) ≫
    F.map L.homologyπ = _
  rw [cyclesComparison_naturality, Category.assoc, ← F.map_comp,
    ← ShortComplex.homologyπ_naturality, F.map_comp, ← Category.assoc,
    ← homologyπ_homologyComparison, Category.assoc]


namespace Cochain

variable (K : CochainComplex C ℕ)

/-- Boundaries in degree `n + 1`, presented as `Kⁿ/Zⁿ`. This is the coimage
of the outgoing differential, so no image factorization needs to be selected. -/
abbrev boundaries (n : ℕ) : C := cokernel (K.iCycles n)

/-- The quotient by cycles in the preceding degree. -/
abbrev toBoundaries (n : ℕ) : K.X n ⟶ boundaries K n := cokernel.π (K.iCycles n)

instance toBoundaries_epi (n : ℕ) : Epi (toBoundaries K n) :=
  inferInstanceAs (Epi (cokernel.π (K.iCycles n)))

/-- The canonical cycles--term--boundaries row. -/
abbrev cyclesTermBoundaries (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles n) (toBoundaries K n) (cokernel.condition _)

theorem cyclesTermBoundaries_shortExact (n : ℕ) :
    (cyclesTermBoundaries K n).ShortExact := by
  exact
    { exact := ShortComplex.exact_cokernel (K.iCycles n)
      mono_f := by
        change Mono (K.iCycles n)
        infer_instance
      epi_g := by
        change Epi (toBoundaries K n)
        infer_instance }

theorem iCycles_toCycles (n : ℕ) :
    K.iCycles n ≫ K.toCycles n (n + 1) = 0 := by
  apply (cancel_mono (K.iCycles (n + 1))).mp
  rw [Category.assoc, HomologicalComplex.toCycles_i,
    HomologicalComplex.iCycles_d, zero_comp]

/-- The boundary inclusion into the cycles of the following degree. -/
def boundariesToCycles (n : ℕ) : boundaries K n ⟶ K.cycles (n + 1) :=
  cokernel.desc (K.iCycles n) (K.toCycles n (n + 1)) (iCycles_toCycles K n)

@[reassoc (attr := simp)]
theorem toBoundaries_boundariesToCycles (n : ℕ) :
    toBoundaries K n ≫ boundariesToCycles K n = K.toCycles n (n + 1) :=
  cokernel.π_desc _ _ _

/-- The boundary inclusion followed by inclusion of cycles is the differential. -/
@[reassoc (attr := simp)]
theorem toBoundaries_boundariesToCycles_iCycles (n : ℕ) :
    toBoundaries K n ≫ boundariesToCycles K n ≫ K.iCycles (n + 1) =
      K.d n (n + 1) := by
  rw [← Category.assoc, toBoundaries_boundariesToCycles, HomologicalComplex.toCycles_i]

theorem boundariesToCycles_mono (n : ℕ) : Mono (boundariesToCycles K n) := by
  let S : ShortComplex C := ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1))
    (iCycles_toCycles K n)
  have hS : S.Exact := by
    let S' := ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (K.iCycles_d n (n + 1))
    have hS' : S'.Exact :=
      ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n (n + 1) (by simp))
    let φ : S ⟶ S' :=
      { τ₁ := 𝟙 _
        τ₂ := 𝟙 _
        τ₃ := K.iCycles (n + 1)
        comm₂₃ := by simp [S, S'] }
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hS'
  exact hS.mono_cokernelDesc

@[reassoc (attr := simp)]
theorem boundariesToCycles_homologyπ (n : ℕ) :
    boundariesToCycles K n ≫ K.homologyπ (n + 1) = 0 := by
  apply (cancel_epi (toBoundaries K n)).mp
  rw [← Category.assoc, toBoundaries_boundariesToCycles,
    HomologicalComplex.toCycles_comp_homologyπ, comp_zero]

/-- The actual boundaries--cycles--homology row. -/
abbrev boundariesCyclesHomology (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (boundariesToCycles K n) (K.homologyπ (n + 1))
    (boundariesToCycles_homologyπ K n)

theorem boundariesCyclesHomology_shortExact (n : ℕ) :
    (boundariesCyclesHomology K n).ShortExact := by
  let S : ShortComplex C := ShortComplex.mk (K.toCycles n (n + 1))
    (K.homologyπ (n + 1)) (K.toCycles_comp_homologyπ n (n + 1))
  have hS : S.Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel n (n + 1) (by simp))
  let φ : S ⟶ boundariesCyclesHomology K n :=
    { τ₁ := toBoundaries K n
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [S, boundariesCyclesHomology] }
  exact
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp hS
      mono_f := boundariesToCycles_mono K n
      epi_g := by
        change Epi (K.homologyπ (n + 1))
        infer_instance }

end Cochain


namespace Model

open CategoryTheory.Pretriangulated

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D]
    (RF : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (α : F.toBoundedBelowDerived ⟶ DerivedCategory.Plus.Qh ⋙ RF)

/-- The single-object comparison, constructed using the actual functor after
inclusion. The inclusion equality is definitional, so no separate boundedness
certificate is used to select any comparison data. -/
def singleImageIso (n : ℤ) :
    HomotopyCategory.Plus.singleFunctor C n ⋙ F.toBoundedBelowDerived ⋙
        DerivedCategory.Plus.ι ≅ F ⋙ DerivedCategory.singleFunctor D n :=
  Functor.isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C n)
      (show F.toBoundedBelowDerived ⋙ DerivedCategory.Plus.ι ≅
        (HomotopyCategory.plus C).ι ⋙ Functor.Homotopy.toDerived F from Iso.refl _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (HomotopyCategory.Plus.singleFunctorCompιIso C n)
        (Functor.Homotopy.toDerived F) ≪≫ Functor.Homotopy.singleIso F n

/-- Degree-zero comparison built directly from the specified unit and actual
single-object comparisons. -/
def zeroComparison : F ⟶ Functor.RightDerived.degree RF 0 :=
  (Functor.isoWhiskerLeft F
      (DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).symm).hom ≫
    Functor.whiskerRight
      ((singleImageIso F 0).inv ≫
        Functor.whiskerRight
          (Functor.whiskerLeft (HomotopyCategory.Plus.singleFunctor C 0) α)
          DerivedCategory.Plus.ι)
      (DerivedCategory.homologyFunctor D 0) ≫
    (Functor.RightDerived.degree.fromHomotopyIso RF 0).hom

/-- Acyclicity for the specified model and unit: the actual degree-zero comparison
is invertible and the model has zero positive cohomology on the single object.
This is the criterion of Stacks 015C, with both model parameters retained. -/
def IsAcyclic (X : C) : Prop :=
  IsIso ((zeroComparison F RF α).app X) ∧
    ∀ (n : ℤ), 0 < n → IsZero ((Functor.RightDerived.degree RF n).obj X)

variable [RF.CommShift ℤ] [RF.IsTriangulated]

/-- Apply the specified model to the actual triangle of a short exact sequence. -/
def valueTriangle {S : ShortComplex C} (hS : S.ShortExact) :
    Triangle (DerivedCategory D) :=
  ((RF ⋙ DerivedCategory.Plus.ι).mapTriangle).obj
    (Functor.RightDerived.Bounded.Vanishes.dimensionShiftTriangle hS)

theorem valueTriangle_distinguished {S : ShortComplex C} (hS : S.ShortExact) :
    valueTriangle RF hS ∈ distTriang _ :=
  (RF ⋙ DerivedCategory.Plus.ι).map_distinguished _
    (Functor.RightDerived.Bounded.Vanishes.dimensionShiftTriangle_distinguished hS)

variable [RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso C)]
    [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
      (HomotopyCategory.Plus.quasiIso C)]

omit [RF.CommShift ℤ] [RF.IsTriangulated] in
/-- Left exactness identifies the specified model's zeroth degree with `F`.
The source-definedness hypothesis is retained, rather than inferring it from a
non-pointwise Kan extension. -/
theorem zeroComparison_isIso (X : C) :
    IsIso ((zeroComparison F RF α).app X) := by
  haveI : IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
      (α.app ((HomotopyCategory.Plus.singleFunctor C 0).obj X))) := by
    apply Functor.RightDerived.Value.modelIso.isIso_map_unit_of_refinements_of_isLocalization
      F.toBoundedBelowDerived (HomotopyCategory.Plus.quasiIso C)
      DerivedCategory.Plus.Qh RF α (DerivedCategory.Plus.homologyFunctor D 0)
      ((HomotopyCategory.Plus.singleFunctor C 0).obj X)
    intro U
    exact ⟨Functor.RightDerived.Bounded.Denominator.truncate X U,
      Functor.RightDerived.Bounded.Denominator.toTruncate X U,
      Functor.RightDerived.Bounded.Denominator.homology_map_isIso_of_nonnegative F X _
        (Functor.RightDerived.Bounded.Denominator.truncate_nonnegative X U)⟩
  change IsIso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).inv.app (F.obj X) ≫
      (DerivedCategory.homologyFunctor D 0).map
        ((singleImageIso F 0).inv.app X ≫
          DerivedCategory.Plus.ι.map
            (α.app ((HomotopyCategory.Plus.singleFunctor C 0).obj X))) ≫
      (RF ⋙ DerivedCategory.Plus.homologyFunctor D 0).map
        ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso C 0).hom.app X))
  rw [Functor.map_comp]
  haveI : IsIso ((DerivedCategory.homologyFunctor D 0).map
      (DerivedCategory.Plus.ι.map
        (α.app ((HomotopyCategory.Plus.singleFunctor C 0).obj X)))) :=
    (inferInstance : IsIso ((DerivedCategory.Plus.homologyFunctor D 0).map
      (α.app ((HomotopyCategory.Plus.singleFunctor C 0).obj X))))
  infer_instance

omit [RF.CommShift ℤ] [RF.IsTriangulated] in
/-- Positive vanishing in this specified model suffices for a left exact functor;
the degree-zero comparison is the actual map induced by `α`. -/
theorem isAcyclic_of_vanishes (X : C)
    (hX : ∀ (n : ℤ), 0 < n → IsZero ((Functor.RightDerived.degree RF n).obj X)) :
    IsAcyclic F RF α X :=
  ⟨zeroComparison_isIso F RF α X, hX⟩

omit [RF.CommShift ℤ] [RF.IsTriangulated] in
/-- Acyclicity can be supplied by invertibility of the actual model unit on
`X[0]`. This direction uses the single-object comparison and never erases the unit. -/
theorem isAcyclic_of_isIso_unit (X : C)
    (hX : IsIso (α.app ((HomotopyCategory.Plus.singleFunctor C 0).obj X))) :
    IsAcyclic F RF α X := by
  letI := hX
  refine ⟨zeroComparison_isIso F RF α X, ?_⟩
  intro n hn
  let e : (DerivedCategory.singleFunctor D 0).obj (F.obj X) ≅
      DerivedCategory.Plus.ι.obj
        (RF.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X)) :=
    ((singleImageIso F 0).app X).symm ≪≫
      DerivedCategory.Plus.ι.mapIso
        (asIso (α.app ((HomotopyCategory.Plus.singleFunctor C 0).obj X))) ≪≫
      (RF ⋙ DerivedCategory.Plus.ι).mapIso
        ((DerivedCategory.Plus.singleFunctor.fromHomotopy.iso C 0).app X)
  exact (DerivedCategory.isZero_of_isLE
    ((DerivedCategory.singleFunctor D 0).obj (F.obj X)) 0 n hn).of_iso
      ((DerivedCategory.homologyFunctor D n).mapIso e).symm

omit [RF.CommShift ℤ] [RF.IsTriangulated] in
/-- Acyclicity transports along an actual object isomorphism in the source. -/
theorem isAcyclic_of_iso {X Y : C} (e : X ≅ Y) (hY : IsAcyclic F RF α Y) :
    IsAcyclic F RF α X := by
  refine ⟨zeroComparison_isIso F RF α X, ?_⟩
  intro n hn
  exact (hY.2 n hn).of_iso ((Functor.RightDerived.degree RF n).mapIso e)

/-- Extension closure proved on the actual long exact sequence of the model. -/
theorem isAcyclic_middle {S : ShortComplex C} (hS : S.ShortExact)
    (hA : IsAcyclic F RF α S.X₁) (hC : IsAcyclic F RF α S.X₃) :
    IsAcyclic F RF α S.X₂ := by
  refine ⟨zeroComparison_isIso F RF α S.X₂, ?_⟩
  intro n hn
  have h := DerivedCategory.HomologySequence.exact₂
    (valueTriangle RF hS) (valueTriangle_distinguished RF hS) n
  exact h.isZero_X₂ ((hA.2 n hn).eq_of_src _ _) ((hC.2 n hn).eq_of_tgt _ _)

/-- Quotient closure, using `RⁿF(B) → RⁿF(C) → Rⁿ⁺¹F(A)` in the model's
long exact sequence. -/
theorem isAcyclic_right {S : ShortComplex C} (hS : S.ShortExact)
    (hA : IsAcyclic F RF α S.X₁) (hB : IsAcyclic F RF α S.X₂) :
    IsAcyclic F RF α S.X₃ := by
  refine ⟨zeroComparison_isIso F RF α S.X₃, ?_⟩
  intro n hn
  have h := DerivedCategory.HomologySequence.exact₃
    (valueTriangle RF hS) (valueTriangle_distinguished RF hS) n (n + 1) rfl
  exact h.isZero_X₂ ((hB.2 n hn).eq_of_src _ _)
    ((hA.2 (n + 1) (by omega)).eq_of_tgt _ _)

/-- The first connecting map vanishes when the left term is acyclic; naturality
of the actual degree-zero unit transfers the resulting epimorphism to `F`. -/
theorem epi_map_g {S : ShortComplex C} (hS : S.ShortExact)
    (hA : IsAcyclic F RF α S.X₁) : Epi (F.map S.g) := by
  haveI : Epi ((Functor.RightDerived.degree RF 0).map S.g) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff
      (valueTriangle RF hS) (valueTriangle_distinguished RF hS) 0 1 (by decide)).mpr
        ((hA.2 1 (by decide)).eq_of_tgt _ _)
  let η := zeroComparison F RF α
  haveI : IsIso (η.app S.X₂) := zeroComparison_isIso F RF α S.X₂
  haveI : IsIso (η.app S.X₃) := zeroComparison_isIso F RF α S.X₃
  haveI : Epi (F.map S.g ≫ η.app S.X₃) := by
    rw [η.naturality S.g]
    infer_instance
  haveI : Epi ((F.map S.g ≫ η.app S.X₃) ≫ CategoryTheory.inv (η.app S.X₃)) := inferInstance
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using this

/-- A left exact functor preserves a short exact row whose left term is
acyclic for the specified model. -/
theorem map_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (hA : IsAcyclic F RF α S.X₁) : (S.map F).ShortExact := by
  have h : (S.map F).Exact ∧ Mono (S.map F).f :=
    (ShortComplex.exact_and_mono_f_iff_f_is_kernel _).mpr
      ⟨KernelFork.mapIsLimit _ hS.fIsKernel F⟩
  exact { exact := h.1, mono_f := h.2, epi_g := epi_map_g F RF α hS hA }


/-- Simultaneous dimension shifting through cycles and boundaries. Starting with
`Z⁰ = H⁰`, alternate the cycles--term--boundaries and boundaries--cycles--homology
short exact rows. Every row is the actual row constructed above. -/
theorem cycles_isAcyclic (K : CochainComplex C ℕ)
    (hK : ∀ n, IsAcyclic F RF α (K.X n))
    (hH : ∀ n, IsAcyclic F RF α (K.homology n)) (n : ℕ) :
    IsAcyclic F RF α (K.cycles n) := by
  induction n with
  | zero =>
    exact isAcyclic_of_iso F RF α (CochainComplex.isoHomologyπ₀ K) (hH 0)
  | succ n ih =>
    have hB : IsAcyclic F RF α (Cochain.boundaries K n) :=
      isAcyclic_right F RF α (S := Cochain.cyclesTermBoundaries K n)
        (Cochain.cyclesTermBoundaries_shortExact K n) ih (hK n)
    exact isAcyclic_middle F RF α (S := Cochain.boundariesCyclesHomology K n)
      (Cochain.boundariesCyclesHomology_shortExact K n)
      hB (hH (n + 1))

/-- Nonnegative acyclic-complex comparison for the specified right-derived model.
The conclusion concerns the actual cocycle-class map, not an arbitrary isomorphism
between its endpoints. No acyclicity of injective-resolution terms is presumed. -/
theorem homologyComparison_isIso (K : CochainComplex C ℕ)
    (hK : ∀ n, IsAcyclic F RF α (K.X n))
    (hH : ∀ n, IsAcyclic F RF α (K.homology n)) (n : ℕ) :
    IsIso (homologyComparison F (K.sc n)) := by
  cases n with
  | zero => exact homologyComparison_isIso_zero F K
  | succ n =>
    have hZ := cycles_isAcyclic F RF α K hK hH n
    have hB : IsAcyclic F RF α (Cochain.boundaries K n) :=
      isAcyclic_right F RF α (S := Cochain.cyclesTermBoundaries K n)
        (Cochain.cyclesTermBoundaries_shortExact K n) hZ (hK n)
    have h₁ := map_shortExact F RF α (S := Cochain.cyclesTermBoundaries K n)
      (Cochain.cyclesTermBoundaries_shortExact K n) hZ
    have h₂ := map_shortExact F RF α (S := Cochain.boundariesCyclesHomology K n)
      (Cochain.boundariesCyclesHomology_shortExact K n) hB
    haveI : Epi (F.map (Cochain.toBoundaries K n)) := h₁.epi_g
    haveI : Epi (F.map (K.sc (n + 1)).homologyπ) := by
      change Epi (F.map (K.homologyπ (n + 1)))
      exact h₂.epi_g
    let hp : (ComplexShape.up ℕ).prev (n + 1) = n := by simp
    let e := K.XIsoOfEq hp
    have hc : (K.sc (n + 1)).toCycles = e.hom ≫ K.toCycles n (n + 1) := by
      apply (cancel_mono (K.iCycles (n + 1))).mp
      rw [Category.assoc, HomologicalComplex.toCycles_i]
      change (K.sc (n + 1)).toCycles ≫ (K.sc (n + 1)).iCycles = _
      rw [ShortComplex.toCycles_i]
      exact (K.XIsoOfEq_hom_comp_d hp (n + 1)).symm
    let φ : mappedCyclesHomology F (K.sc (n + 1)) ⟶
        (Cochain.boundariesCyclesHomology K n).map F :=
      { τ₁ := F.map (e.hom ≫ Cochain.toBoundaries K n)
        τ₂ := 𝟙 _
        τ₃ := 𝟙 _
        comm₁₂ := by
          symm
          change F.map (K.sc (n + 1)).toCycles ≫ 𝟙 _ =
            F.map (e.hom ≫ Cochain.toBoundaries K n) ≫ F.map (Cochain.boundariesToCycles K n)
          rw [Category.comp_id, hc, ← F.map_comp, Category.assoc,
            Cochain.toBoundaries_boundariesToCycles] }
    haveI : Epi φ.τ₁ := by
      change Epi (F.map (e.hom ≫ Cochain.toBoundaries K n))
      rw [F.map_comp]
      infer_instance
    exact homologyComparison_isIso_of_exact F (K.sc (n + 1))
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h₂.exact)

/-- The same criterion expressed directly using the specified unit on every
term and every homology object; no model-independent acyclicity predicate intervenes. -/
theorem homologyComparison_isIso_of_units (K : CochainComplex C ℕ)
    (hK : ∀ n, IsIso (α.app ((HomotopyCategory.Plus.singleFunctor C 0).obj (K.X n))))
    (hH : ∀ n, IsIso (α.app ((HomotopyCategory.Plus.singleFunctor C 0).obj (K.homology n))))
    (n : ℕ) : IsIso (homologyComparison F (K.sc n)) :=
  homologyComparison_isIso F RF α K
    (fun n => isAcyclic_of_isIso_unit F RF α (K.X n) (hK n))
    (fun n => isAcyclic_of_isIso_unit F RF α (K.homology n) (hH n)) n

/-- The unique inverse of the specified cocycle-class comparison. Its invertibility
is proved by dimension shifting for this very model and unit. -/
def homologyComparisonIso (K : CochainComplex C ℕ)
    (hK : ∀ n, IsAcyclic F RF α (K.X n))
    (hH : ∀ n, IsAcyclic F RF α (K.homology n)) (n : ℕ) :
    (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology n) ≅
      F.obj (K.homology n) := by
  letI := homologyComparison_isIso F RF α K hK hH n
  exact asIso (homologyComparison F (K.sc n))

@[simp]
theorem homologyComparisonIso_hom (K : CochainComplex C ℕ)
    (hK : ∀ n, IsAcyclic F RF α (K.X n))
    (hH : ∀ n, IsAcyclic F RF α (K.homology n)) (n : ℕ) :
    (homologyComparisonIso F RF α K hK hH n).hom = homologyComparison F (K.sc n) := rfl

/-- The inverse is normalized by the actual homology class projection. -/
@[reassoc]
theorem homologyComparisonIso_inv_cycle_class (K : CochainComplex C ℕ)
    (hK : ∀ n, IsAcyclic F RF α (K.X n))
    (hH : ∀ n, IsAcyclic F RF α (K.homology n)) (n : ℕ) :
    cyclesComparison F (K.sc n) ≫ F.map (K.homologyπ n) ≫
        (homologyComparisonIso F RF α K hK hH n).inv =
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ n := by
  change cyclesComparison F (K.sc n) ≫ F.map (K.sc n).homologyπ ≫
      (homologyComparisonIso F RF α K hK hH n).inv = ((K.sc n).map F).homologyπ
  rw [← Category.assoc, ← homologyπ_homologyComparison,
    ← homologyComparisonIso_hom F RF α K hK hH n, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Model


end CategoryTheory.Functor.Derived.CohomologyComparison
