module

public import ReasLib.CategoryTheory.Abelian.Functor.CohomologicalDimension
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Unbounded.RightDerived.Bounds
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Global
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Construction
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Preservation
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Limit.Truncation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Grothendieck
public import Mathlib.Order.WithBotTop
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.Vanishing
import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Degree.InjectiveResolution

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DerivedCategory.TStructure Functor.RightDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X : Scheme.{u}}

/-- Applying the total right derived functor of an additive functor to an upper-truncation
comparison induces an isomorphism on cohomology throughout the retained range, provided the
derived object has quasi-coherent cohomology. -/
theorem upperTruncation_homologyMap_isIso
    (F : X.toRingedSpace.Modules ⥤ AddCommGrpCat.{u}) [F.Additive]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    (N : ℕ) (hF : F.HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1))
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (a i : ℤ) (hi : i ≤ a) :
    IsIso
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
        ((KInjective.functor F).map ((t.truncLEι a).app E.obj))) := by
  letI : Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso X.toRingedSpace.Modules (.up ℤ)) :=
    Functor.KInjective.RightDerived.EverywhereDefined.of_kInjective_resolutions
      (Functor.Homotopy.toDerived F) (fun K => Nonempty.intro
        ((CochainComplex.KInjectiveResolution.Construction.functorial
          X.toRingedSpace.Modules).resolution K))
  let RF := KInjective.functor F
  let T := (t.triangleLEGE a (a + 1) rfl).obj E.obj
  have hT := RF.map_distinguished T (t.triangleLEGE_distinguished a (a + 1) rfl E.obj)
  have hGE : (RF.obj ((t.truncGE (a + 1)).obj E.obj)).IsGE (a + 1) := by
    simpa only [add_zero] using
      (Functor.RightDerived.Homotopy.mapsGE F RF
        (Functor.RightDerived.Homotopy.unit F)) _ (a + 1) inferInstance
  letI := hGE
  have h₀ := DerivedCategory.isZero_of_isGE
    (RF.obj ((t.truncGE (a + 1)).obj E.obj)) (a + 1) (i - 1) (by omega)
  have h₁ := DerivedCategory.isZero_of_isGE
    (RF.obj ((t.truncGE (a + 1)).obj E.obj)) (a + 1) i (by omega)
  haveI : Mono ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      (RF.map ((t.truncLEι a).app E.obj))) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
      (RF.mapTriangle.obj T) hT (i - 1) i).2 (h₀.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      (RF.map ((t.truncLEι a).app E.obj))) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff
      (RF.mapTriangle.obj T) hT i).2 (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Relative cohomological dimension controls a single cohomology piece. Only its
nonzero cohomology object must be quasi-coherent. In particular this includes `N = 0`. -/
theorem rightDerived_homology_isZero_of_concentrated
    (F : X.toRingedSpace.Modules ⥤ AddCommGrpCat.{u}) [F.Additive]
    (N : ℕ) (hF : F.HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1))
    (K : DerivedCategory X.toRingedSpace.Modules) (c i : ℤ)
    [K.IsGE c] [K.IsLE c]
    (hK : RingedSpace.quasiCoherentModuleProperty X.toRingedSpace
      ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules c).obj K))
    (hi : c + (N : ℤ) ≤ i) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).obj
      ((KInjective.functor F).obj K)) := by
  letI : Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso X.toRingedSpace.Modules (.up ℤ)) :=
    Functor.KInjective.RightDerived.EverywhereDefined.of_kInjective_resolutions
      (Functor.Homotopy.toDerived F) (fun L => Nonempty.intro
        ((CochainComplex.KInjectiveResolution.Construction.functorial
          X.toRingedSpace.Modules).resolution L))
  let RF := KInjective.functor F
  let P := RingedSpace.quasiCoherentModuleProperty X.toRingedSpace
  obtain ⟨M, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K c
  have hM : P M := P.prop_of_iso
    ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules c).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso X.toRingedSpace.Modules c).app M) hK
  let e₁ := ((DerivedCategory.singleFunctors X.toRingedSpace.Modules).shiftIso
    (-c) c 0 (by omega)).app M
  let e₂ := RF.mapIso e₁.symm ≪≫
    (RF.commShiftIso (-c)).app ((DerivedCategory.singleFunctor X.toRingedSpace.Modules 0).obj M)
  let e₃ := ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).shiftIso
    (-c) i (i - c) (by omega)).app
      (RF.obj ((DerivedCategory.singleFunctor X.toRingedSpace.Modules 0).obj M))
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - c by omega)
  have hz : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} (i - c)).obj
      (RF.obj ((DerivedCategory.singleFunctor X.toRingedSpace.Modules 0).obj M))) := by
    rw [hm]
    exact (hF m (by omega) hM).of_iso
      ((Functor.RightDerived.Homotopy.singleHomologyIso F m).app M)
  exact (hz.of_iso
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).mapIso e₂ ≪≫ e₃)).of_iso
      ((RF ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).mapIso e)

set_option backward.isDefEq.respectTransparency false in
/-- A successive lower-truncation step is controlled by the relative bound on the
quasi-coherent degree piece, without a bound on all module sheaves. -/
theorem lowerTruncation_step_homologyMap_isIso
    (F : X.toRingedSpace.Modules ⥤ AddCommGrpCat.{u}) [F.Additive]
    (N : ℕ) (hF : F.HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1))
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (c i : ℤ) (hi : c + (N : ℤ) ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      ((KInjective.functor F).map
        ((t.natTransTruncGEOfLE c (c + 1) (by omega)).app E.obj))) := by
  letI : Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso X.toRingedSpace.Modules (.up ℤ)) :=
    Functor.KInjective.RightDerived.EverywhereDefined.of_kInjective_resolutions
      (Functor.Homotopy.toDerived F) (fun L => Nonempty.intro
        ((CochainComplex.KInjectiveResolution.Construction.functorial
          X.toRingedSpace.Modules).resolution L))
  let RF := KInjective.functor F
  let P := RingedSpace.quasiCoherentModuleProperty X.toRingedSpace
  let M := (t.truncGE c).obj E.obj
  let T := (t.triangleLTGE (c + 1)).obj M
  let K := (t.truncLT (c + 1)).obj M
  haveI : K.IsLE c := by dsimp [K]; infer_instance
  haveI : K.IsGE c := (DerivedCategory.isGE_iff _ _).2 (by
    intro j hj
    letI := DerivedCategory.TruncLT.homologyMap_isIso M (c + 1) j (by omega)
    exact (DerivedCategory.isZero_of_isGE M c j hj).of_iso
      (asIso ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules j).map
        ((t.truncLTι (c + 1)).app M))))
  letI := DerivedCategory.TruncLT.homologyMap_isIso M (c + 1) c (by omega)
  have hK : P ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules c).obj K) :=
    P.prop_of_iso
      (asIso ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules c).map
          ((t.truncLTι (c + 1)).app M)) ≪≫
        DerivedCategory.TruncGE.homologyIso E.obj c c le_rfl).symm (E.property c)
  have hT := RF.map_distinguished T (t.triangleLTGE_distinguished (c + 1) M)
  have hz (j : ℤ) (hj : c + (N : ℤ) ≤ j) :=
    rightDerived_homology_isZero_of_concentrated F N hF K c j hK hj
  haveI : Mono ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      (RF.map ((t.truncGEπ (c + 1)).app M))) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff
      (RF.mapTriangle.obj T) hT i).2 ((hz i hi).eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      (RF.map ((t.truncGEπ (c + 1)).app M))) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff
      (RF.mapTriangle.obj T) hT i (i + 1)).2 ((hz (i + 1) (by omega)).eq_of_tgt _ _)
  have h := isIso_of_mono_of_epi
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      (RF.map ((t.truncGEπ (c + 1)).app M)))
  let q := (t.natTransTruncGEOfLE c (c + 1) (by omega)).app E.obj
  have fac : (t.truncGEπ (c + 1)).app M =
      q ≫ (t.truncGE (c + 1)).map ((t.truncGEπ c).app E.obj) := by
    apply t.from_truncGE_obj_ext
    dsimp [q, M]
    rw [← Category.assoc, t.π_natTransTruncGEOfLE_app]
    simpa only [Functor.id_map, Functor.id_obj] using
      ((t.truncGEπ (c + 1)).naturality ((t.truncGEπ c).app E.obj))
  haveI := t.isIso_truncGE_map_truncGEπ_app (c + 1) c (by omega) E.obj
  let G := RF ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} i
  haveI : IsIso (G.map q ≫ G.map ((t.truncGE (c + 1)).map
      ((t.truncGEπ c).app E.obj))) := by
    rw [← G.map_comp, ← fac]
    exact h
  change IsIso (G.map q)
  exact IsIso.of_isIso_comp_right (G.map q)
    (G.map ((t.truncGE (c + 1)).map ((t.truncGEπ c).app E.obj)))

set_option backward.isDefEq.respectTransparency false in
/-- For bounded-below input, finitely many successive degree pieces prove the lower
truncation comparison. Countable product preservation is only needed for unbounded input. -/
theorem lowerTruncation_homologyMap_isIso_of_isGE
    (F : X.toRingedSpace.Modules ⥤ AddCommGrpCat.{u}) [F.Additive]
    (N : ℕ) (hF : F.HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1))
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (c : ℤ) [E.obj.IsGE c] (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
      ((KInjective.functor F).map
        ((t.truncGEπ (b - (N : ℤ) + 1)).app E.obj))) := by
  let G := KInjective.functor F ⋙ DerivedCategory.homologyFunctor AddCommGrpCat.{u} i
  have aux : ∀ n : ℕ, c + (n : ℤ) + (N : ℤ) - 1 ≤ i →
      IsIso (G.map ((t.truncGEπ (c + (n : ℤ))).app E.obj)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [show c + ((0 : ℕ) : ℤ) = c by omega]
      infer_instance
    | succ n ih =>
      intro hn
      have he : c + ((n + 1 : ℕ) : ℤ) = (c + (n : ℤ)) + 1 := by omega
      rw [he, ← t.π_natTransTruncGEOfLE_app (c + (n : ℤ))
        ((c + (n : ℤ)) + 1) (by omega) E.obj, G.map_comp]
      exact IsIso.comp_isIso' (ih (by omega))
        (lowerTruncation_step_homologyMap_isIso F N hF E (c + (n : ℤ)) i (by omega))
  by_cases hc : b - (N : ℤ) + 1 ≤ c
  · haveI : E.obj.IsGE (b - (N : ℤ) + 1) :=
      t.isGE_of_ge E.obj _ c hc
    infer_instance
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le
      (show 0 ≤ b - (N : ℤ) + 1 - c by omega)
    have he : b - (N : ℤ) + 1 = c + (n : ℤ) := by omega
    change IsIso (G.map _)
    rw [he]
    exact aux n (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- If an additive functor preserves countable products and has bounded cohomological dimension
on quasi-coherent modules, applying its total right derived functor to the corresponding lower
truncation comparison induces an isomorphism on cohomology in the specified upper range. -/
theorem lowerTruncation_homologyMap_isIso
    (F : X.toRingedSpace.Modules ⥤ AddCommGrpCat.{u}) [F.Additive]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    (N : ℕ) (hF : F.HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1))
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (b i : ℤ) (hi : b ≤ i) :
    IsIso
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).map
        ((KInjective.functor F).map
          ((t.truncGEπ (b - (N : ℤ) + 1)).app E.obj))) := by
  let RF := KInjective.functor F
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{u} i
  let G := RF ⋙ H
  let P := RingedSpace.quasiCoherentModuleProperty X.toRingedSpace
  let S := DerivedCategory.Truncation.Lower.tower E.obj
  obtain ⟨C, hC⟩ := Scheme.lowerTruncationComparison_id_exists E
  let Q := KInjective.mapHomotopyLimitPresentation F C.presentation
  have hproj (n : ℕ) : Q.toIsDerivedLimit.stageProjection n =
      RF.map ((t.truncGEπ (-(n : ℤ))).app E.obj) := by
    rw [HomotopyLimit.Presentation.toIsDerivedLimit_stageProjection]
    change (KInjective.mapHomotopyLimitPresentation F C.presentation).stageProjection n = _
    rw [KInjective.mapHomotopyLimitPresentation_stageProjection, hC n]
  have hstep (j : ℤ) (n : ℕ) (hn : -((n + 1 : ℕ) : ℤ) + (N : ℤ) ≤ j) :
      IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} j).map
        (SequentialInverseSystem.stepMap (S ⋙ RF) n)) := by
    change IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} j).map
      (RF.map ((DerivedCategory.Truncation.Lower.tower E.obj).stepMap n)))
    rw [DerivedCategory.Truncation.Lower.tower_stepMap]
    dsimp only [DerivedCategory.Truncation.Lower.step,
      Triangulated.TStructure.TruncGE.Sequence.step]
    have he : DerivedCategory.Truncation.Lower.index n =
        DerivedCategory.Truncation.Lower.index (n + 1) + 1 := by
      dsimp only [DerivedCategory.Truncation.Lower.index]
      omega
    have aux (c d : ℤ) (hcd : c ≤ d) (hd : d = c + 1) (hc : c + (N : ℤ) ≤ j) :
        IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} j).map
          (RF.map ((t.natTransTruncGEOfLE c d hcd).app E.obj))) := by
      subst d
      exact lowerTruncation_step_homologyMap_isIso F N hF E c j hc
    exact aux _ _ _ he hn
  let k := b - (N : ℤ) + 1
  let n : ℕ := (-k).toNat
  let nLower : ℕ := ((N : ℤ) - i).toNat
  have hn : -(n : ℤ) ≤ k := by dsimp [n]; omega
  have hstage : IsIso (H.map (Q.toIsDerivedLimit.stageProjection n)) := by
    apply Q.toIsDerivedLimit.stageProjection_isIso_of_eventually_isIso i nLower n
    · intro m hm
      apply hstep
      dsimp [nLower] at hm
      omega
    · intro m hm
      apply hstep
      dsimp [n, k] at hm
      omega
  haveI : IsIso (G.map ((t.truncGEπ (-(n : ℤ))).app E.obj)) := by
    change IsIso (H.map (RF.map _))
    rw [← hproj n]
    exact hstage
  -- The stable stage can lie below the requested cutoff, including when that cutoff is
  -- positive.  Apply the finite comparison to this bounded-below stage.
  let M := (t.truncGE (-(n : ℤ))).obj E.obj
  have hM : DerivedCategory.cohomologyIn P M := by
    intro j
    by_cases hj : j < -(n : ℤ)
    · letI : (Scheme.Modules.fromRingedSpace X).PreservesZeroMorphisms :=
        ⟨fun _ _ => rfl⟩
      change Scheme.quasiCoherentModuleProperty X
        ((Scheme.Modules.fromRingedSpace X).obj
          ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules j).obj M))
      exact (Scheme.quasiCoherentModuleProperty X).prop_of_isZero
        ((Scheme.Modules.fromRingedSpace X).map_isZero
          (DerivedCategory.isZero_of_isGE M (-(n : ℤ)) j hj))
    · exact P.prop_of_iso
        (DerivedCategory.TruncGE.homologyIso E.obj (-(n : ℤ)) j (by omega)).symm
        (E.property j)
  let E' : DerivedCategory.CohomologyIn P := ⟨M, hM⟩
  have hbounded : IsIso (G.map ((t.truncGEπ k).app M)) :=
    lowerTruncation_homologyMap_isIso_of_isGE F N hF E' (-(n : ℤ)) b i hi
  let q := (t.natTransTruncGEOfLE (-(n : ℤ)) k hn).app E.obj
  have fac : (t.truncGEπ k).app M =
      q ≫ (t.truncGE k).map ((t.truncGEπ (-(n : ℤ))).app E.obj) := by
    apply t.from_truncGE_obj_ext
    dsimp [q, M]
    rw [← Category.assoc, t.π_natTransTruncGEOfLE_app]
    simpa only [Functor.id_map, Functor.id_obj] using
      ((t.truncGEπ k).naturality ((t.truncGEπ (-(n : ℤ))).app E.obj))
  haveI := t.isIso_truncGE_map_truncGEπ_app k (-(n : ℤ)) hn E.obj
  haveI : IsIso (G.map q ≫ G.map ((t.truncGE k).map
      ((t.truncGEπ (-(n : ℤ))).app E.obj))) := by
    rw [← G.map_comp, ← fac]
    exact hbounded
  haveI : IsIso (G.map q) := IsIso.of_isIso_comp_right (G.map q)
    (G.map ((t.truncGE k).map ((t.truncGEπ (-(n : ℤ))).app E.obj)))
  change IsIso (G.map ((t.truncGEπ k).app E.obj))
  rw [← t.π_natTransTruncGEOfLE_app (-(n : ℤ)) k hn E.obj, G.map_comp]
  infer_instance

/-! Module-valued interfaces for a scheme morphism.  These use the canonical
`moduleDerivedPushforward` model directly; in particular the codomain remains
the target module category (rather than being silently forgotten to
`AddCommGrpCat`). -/

theorem modulePushforward_upperTruncation_homologyMap_isIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (N : ℕ)
    (hF : (RingedSpace.Hom.pushforward f.toShHom).HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1))
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (a i : ℤ) (hi : i ≤ a) :
    IsIso ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).map
      ((RingedSpace.moduleDerivedPushforward f.toShHom).map
        ((t.truncLEι a).app E.obj))) := by
  let F := RingedSpace.Hom.pushforward f.toShHom
  let RF := RingedSpace.moduleDerivedPushforward f.toShHom
  letI := RingedSpace.moduleDerivedPushforward.everywhereDefined f.toShHom
  let T := (t.triangleLEGE a (a + 1) rfl).obj E.obj
  have hT := RF.map_distinguished T (t.triangleLEGE_distinguished a (a + 1) rfl E.obj)
  have hGE : (RF.obj ((t.truncGE (a + 1)).obj E.obj)).IsGE (a + 1) := by
    simpa only [add_zero] using
      (Functor.RightDerived.Homotopy.mapsGE F RF
        (Functor.RightDerived.Homotopy.unit F)) _ (a + 1) inferInstance
  letI := hGE
  have h₀ := DerivedCategory.isZero_of_isGE
    (RF.obj ((t.truncGE (a + 1)).obj E.obj)) (a + 1) (i - 1) (by omega)
  have h₁ := DerivedCategory.isZero_of_isGE
    (RF.obj ((t.truncGE (a + 1)).obj E.obj)) (a + 1) i (by omega)
  haveI : Mono ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).map
      (RF.map ((t.truncLEι a).app E.obj))) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
      (RF.mapTriangle.obj T) hT (i - 1) i).2 (h₀.eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).map
      (RF.map ((t.truncLEι a).app E.obj))) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff
      (RF.mapTriangle.obj T) hT i).2 (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem modulePushforward_lowerTruncation_homologyMap_isIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (N : ℕ)
    (hF : (RingedSpace.Hom.pushforward f.toShHom).HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1))
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).map
      ((RingedSpace.moduleDerivedPushforward f.toShHom).map
        ((t.truncGEπ (b - (N : ℤ) + 1)).app E.obj))) := sorry

theorem modulePushforward_mapsLE
    {X Y : Scheme.{u}} (f : X ⟶ Y) (N : ℕ)
    (hF : (RingedSpace.Hom.pushforward f.toShHom).HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1)) :
    ∀ (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) (a : ℤ),
      E.obj.IsLE a →
        ((RingedSpace.moduleDerivedPushforward f.toShHom).obj E.obj).IsLE
          (a + (N : ℤ) - 1) := by
  intro E a hE
  let R := RingedSpace.moduleDerivedPushforward f.toShHom
  letI := RingedSpace.moduleDerivedPushforward.everywhereDefined f.toShHom
  apply (DerivedCategory.isLE_iff _ _).2
  intro i hi
  let c : ℤ := i - (N : ℤ) + 1
  have hca : a ≤ c - 1 := by
    dsimp [c]
    omega
  haveI : E.obj.IsLE (c - 1) :=
    (DerivedCategory.isLE_iff _ _).2 (by
      intro j hj
      exact (DerivedCategory.isLE_iff _ _).1 hE j (by omega))
  have hz : IsZero ((t.truncGE c).obj E.obj) :=
    t.isZero_truncGE_obj_of_isLE (c - 1) c (by omega) E.obj
  have hmap : IsIso ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).map
      (R.map ((t.truncGEπ c).app E.obj))) :=
    modulePushforward_lowerTruncation_homologyMap_isIso f N hF E i i le_rfl
  have hz' : IsZero ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).obj
      (R.obj E.obj)) := by
    letI : IsIso ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).map
        (R.map ((t.truncGEπ c).app E.obj))) := hmap
    exact ((R ⋙ DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).map_isZero hz).of_iso
      (@asIso _ _ _ _ ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).map
        (R.map ((t.truncGEπ c).app E.obj))) hmap)
  exact hz'

set_option backward.isDefEq.respectTransparency false in
/-- If a derived module with quasi-coherent cohomology is supported on `[a, b]`, then applying
the total right derived functor of cohomological dimension at most `N - 1` yields cohomology
supported on `[a, b + N - 1]`. -/
theorem rightDerived_cohomology_isZero_outside
    (F : X.toRingedSpace.Modules ⥤ AddCommGrpCat.{u}) [F.Additive]
    [PreservesLimitsOfShape (Discrete ℕ) F]
    (N : ℕ) (hF : F.HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((N : ℤ) - 1))
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (a b : EInt) (hab : a ≤ b)
    (hE : ∀ i : ℤ, (i : EInt) ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules i).obj E.obj))
    (i : ℤ) (hi : (i : EInt) ∉
      Set.Icc a (b + (((N : ℤ) - 1 : ℤ) : EInt))) :
    IsZero
      ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} i).obj
        ((KInjective.functor F).obj E.obj)) := by
  letI : Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso X.toRingedSpace.Modules (.up ℤ)) :=
    Functor.KInjective.RightDerived.EverywhereDefined.of_kInjective_resolutions
      (Functor.Homotopy.toDerived F) (fun K => Nonempty.intro
        ((CochainComplex.KInjectiveResolution.Construction.functorial
          X.toRingedSpace.Modules).resolution K))
  let RF := KInjective.functor F
  let H := DerivedCategory.homologyFunctor AddCommGrpCat.{u} i
  by_cases ha : (i : EInt) < a
  · haveI : E.obj.IsGE (i + 1) := (DerivedCategory.isGE_iff _ _).2 (by
      intro j hj
      apply hE j
      intro hjab
      have hji : (j : EInt) ≤ (i : EInt) :=
        WithBotTop.coe_le_coe.mpr (by omega)
      exact (not_le_of_gt (lt_of_le_of_lt hji ha)) hjab.1)
    have hz := t.isZero_truncLE_obj_of_isGE i (i + 1) rfl E.obj
    letI := upperTruncation_homologyMap_isIso F N hF E i i le_rfl
    exact ((RF ⋙ H).map_isZero hz).of_iso
      (asIso (H.map (RF.map ((t.truncLEι i).app E.obj)))).symm
  · have hb : b + (((N : ℤ) - 1 : ℤ) : EInt) < (i : EInt) :=
      lt_of_not_ge (fun h => hi ⟨le_of_not_gt ha, h⟩)
    have hc : b < ((i - (N : ℤ) + 1 : ℤ) : EInt) := by
      induction b using WithBotTop.rec with
      | bot => exact WithBot.bot_lt_coe _
      | coe b =>
        change ((b + ((N : ℤ) - 1) : ℤ) : EInt) < (i : EInt) at hb
        rw [WithBotTop.coe_lt_coe] at hb ⊢
        omega
      | top =>
        have hb' : (⊤ : WithTop ℤ) < (i : WithTop ℤ) := WithBot.coe_lt_coe.mp hb
        exact (not_top_lt hb').elim
    let c := i - (N : ℤ) + 1
    haveI : E.obj.IsLE (c - 1) := (DerivedCategory.isLE_iff _ _).2 (by
      intro j hj
      apply hE j
      intro hjab
      have hcj : ((c : ℤ) : EInt) ≤ (j : EInt) :=
        WithBotTop.coe_le_coe.mpr (by omega)
      exact (not_le_of_gt (lt_of_lt_of_le hc hcj)) hjab.2)
    have hz := t.isZero_truncGE_obj_of_isLE (c - 1) c (by omega) E.obj
    letI := lowerTruncation_homologyMap_isIso F N hF E i i le_rfl
    exact ((RF ⋙ H).map_isZero hz).of_iso
      (asIso (H.map (RF.map ((t.truncGEπ c).app E.obj))))

/-- On a qcqs scheme one window `[-N, 0]` detects vanishing of global `H⁰`
for every complex with quasicoherent cohomology, including unbounded complexes.
The bound is chosen before the coefficient complex. -/
theorem exists_globalH0_detection_bound [CompactSpace X] [QuasiSeparatedSpace X] :
    ∃ N : ℕ, ∀ E : DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace),
      (∀ j ∈ Set.Icc (-(N : ℤ)) 0,
        IsZero ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules j).obj E.obj)) →
      IsZero (RingedSpace.moduleOpenHypercohomology X.toRingedSpace ⊤ E.obj 0) := by
  obtain ⟨N, hF⟩ := exists_moduleSectionsAsAbelian_cohomologicalDimension X
  refine ⟨N, ?_⟩
  intro E hE
  let F := RingedSpace.moduleSectionsAsAbelianFunctor X.toRingedSpace ⊤
  letI : Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso X.toRingedSpace.Modules (.up ℤ)) :=
    Functor.KInjective.RightDerived.EverywhereDefined.of_kInjective_resolutions
      (Functor.Homotopy.toDerived F) (fun K => Nonempty.intro
        ((CochainComplex.KInjectiveResolution.Construction.functorial
          X.toRingedSpace.Modules).resolution K))
  let RF := KInjective.functor F
  let c : ℤ := 0 - ((N + 1 : ℕ) : ℤ) + 1
  have hc : c = -(N : ℤ) := by dsimp [c]; omega
  let T := (t.truncGE c).obj E.obj
  have hT : T.IsGE 1 := by
    apply (DerivedCategory.isGE_iff T 1).2
    intro i hi
    by_cases hni : i < c
    · exact DerivedCategory.isZero_of_isGE T c i hni
    · exact (hE i ⟨by omega, by omega⟩).of_iso
        (DerivedCategory.TruncGE.homologyIso E.obj c i (by omega))
  have hRT : (RF.obj T).IsGE 1 := by
    simpa only [add_zero] using
      (Functor.RightDerived.Homotopy.mapsGE F RF
        (Functor.RightDerived.Homotopy.unit F)) T 1 hT
  letI := hRT
  have hzT := DerivedCategory.isZero_of_isGE (RF.obj T) 1 0 (by omega)
  have hF' : F.HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)
      (((N + 1 : ℕ) : ℤ) - 1) :=
    F.hasCohomologicalDimensionLEOn_mono (le_refl _) (by omega) hF
  have hcomp : IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
      (RF.map ((t.truncGEπ c).app E.obj))) :=
    lowerTruncation_homologyMap_isIso F (N + 1) hF' E 0 0 (le_refl 0)
  have hz : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (RF.obj E.obj)) := hzT.of_iso (@asIso _ _ _ _
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          (RF.map ((t.truncGEπ c).app E.obj))) hcomp)
  letI := KInjective.isRightDerived F
  let eRF := (Cochain.functor F).rightDerivedUnique RF (Cochain.unit F)
    (KInjective.unit F) (HomologicalComplex.quasiIso X.toRingedSpace.Modules (.up ℤ))
  obtain ⟨eAb⟩ := RingedSpace.moduleDerivedSectionsAtOpenToAb_isomorphic_moduleSectionsAsAbelianDerived
    X.toRingedSpace ⊤
  let V := forget₂ (ModuleCat (RingedSpace.sectionsRingOnOpen X.toRingedSpace ⊤))
    AddCommGrpCat.{u}
  exact hz.of_iso
    ((Functor.MapDerivedCategory.homologyIso V
      ((RingedSpace.moduleDerivedSectionsAtOpen X.toRingedSpace ⊤).obj E.obj) 0).symm ≪≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso (eAb.app E.obj) ≪≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso (eRF.app E.obj))

end AlgebraicGeometry.Scheme.DerivedQCoh

end
