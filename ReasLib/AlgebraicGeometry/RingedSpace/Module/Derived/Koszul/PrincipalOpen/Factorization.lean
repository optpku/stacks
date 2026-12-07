module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation.Affine
public import ReasLib.RingTheory.Sequence.Koszul.Homotopy.Cofiber
public import ReasLib.Algebra.Homology.Homotopy.CofiberShortComplex
public import ReasLib.CategoryTheory.Homology.Homotopy.ChainShift
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import ReasLib.Algebra.Homology.DerivedCategory.Koszul.Family
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AffineCover
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open KoszulComplex.PowerTower

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

/-- The chain model of a powered Koszul stage, reindexed by integer negation,
represents the actual cochain tower stage. This compares the two specified models,
including the empty family and degrees outside their support. -/
noncomputable def poweredStageChainCochainIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (e : ℕ) :
    DerivedCategory.Q.obj
        ((ChainComplex.chainToCochain (ModuleCat A)).obj
          ((KoszulComplex.powerComplex f e).extend ComplexShape.embeddingDownNatInt) :
            CochainComplex (ModuleCat A) ℤ) ≅ derivedStage f e :=
  DerivedCategory.Q.mapIso
    (KoszulComplex.Cofiber.chainCochainExtendIso (KoszulComplex.powerComplex f e))

/-- Multiplying the last Koszul entry gives a distinguished triangle of the
actual cochain models. The chain cofiber is first reindexed, its short exact
sequence is localized, and the specified extension comparisons identify all
three vertices. No triangle or homotopy equivalence is chosen as library data. -/
theorem exists_snocMul_distinguished
    {A : Type u} [CommRing A] {r : ℕ} (fs : Fin r → A) (a b : A) :
    ∃ T : Triangle (DerivedCategory (ModuleCat A)),
      T ∈ distTriang (DerivedCategory (ModuleCat A)) ∧
        Nonempty (T.obj₁ ≅ KoszulComplex.derivedFamily (Fin.snoc fs b)) ∧
        Nonempty (T.obj₂ ≅ KoszulComplex.derivedFamily (Fin.snoc fs (a * b))) ∧
        Nonempty (T.obj₃ ≅ KoszulComplex.derivedFamily (Fin.snoc fs a)) := by
  let F : ChainComplex (ModuleCat A) ℤ ⥤ CochainComplex (ModuleCat A) ℤ :=
    ChainComplex.chainToCochain (ModuleCat A)
  obtain ⟨α, ⟨hα⟩⟩ := KoszulComplex.Family.snocMul_exists_homotopyEquiv fs a b
  let S := (ChainComplex.homotopyCofiber.shortComplex α).map F
  have hS : S.ShortExact :=
    (ChainComplex.homotopyCofiber.shortComplex.shortExact α).map_of_exact F
  let hc : HomotopyEquiv (F.obj _) (F.obj _) :=
    { hom := F.map hα.hom
      inv := F.map hα.inv
      homotopyHomInvId := by
        rw [← F.map_comp, ← F.map_id]
        exact ChainComplex.ChainCochain.Homotopy.toCochain hα.homotopyHomInvId
      homotopyInvHomId := by
        rw [← F.map_comp, ← F.map_id]
        exact ChainComplex.ChainCochain.Homotopy.toCochain hα.homotopyInvHomId }
  refine ⟨DerivedCategory.triangleOfSES hS,
    DerivedCategory.triangleOfSES_distinguished hS, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact DerivedCategory.Q.mapIso
      (KoszulComplex.Cofiber.chainCochainExtendIso (KoszulComplex.family (Fin.snoc fs b)))
  · exact (DerivedCategory.Qh.mapIso (HomotopyCategory.isoOfHomotopyEquiv hc)).symm ≪≫
      DerivedCategory.Q.mapIso
        (KoszulComplex.Cofiber.chainCochainExtendIso
          (KoszulComplex.family (Fin.snoc fs (a * b))))
  · exact DerivedCategory.Q.mapIso
      (F.mapIso ((shiftFunctorCompIsoId (ChainComplex (ModuleCat A) ℤ)
          (1 : ℤ) (-1) (by decide)).app
        ((KoszulComplex.family (Fin.snoc fs a)).extend ComplexShape.embeddingDownNatInt)) ≪≫
        KoszulComplex.Cofiber.chainCochainExtendIso (KoszulComplex.family (Fin.snoc fs a)))

/-- A property closed under isomorphisms and middle vertices of distinguished
triangles propagates from the two factors to a product in the last Koszul entry. -/
theorem snocMul_mem_of_mem
    {A : Type u} [CommRing A] {r : ℕ}
    (P : ObjectProperty (DerivedCategory (ModuleCat A)))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    (fs : Fin r → A) (a b : A)
    (ha : P (KoszulComplex.derivedFamily (Fin.snoc fs a)))
    (hb : P (KoszulComplex.derivedFamily (Fin.snoc fs b))) :
    P (KoszulComplex.derivedFamily (Fin.snoc fs (a * b))) := by
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_snocMul_distinguished fs a b
  exact P.prop_of_iso e₂ (P.ext_of_isTriangulatedClosed₂ T hT
    (P.prop_of_iso e₁.symm hb) (P.prop_of_iso e₃.symm ha))

/-- Positive powers in the last Koszul coordinate preserve every property closed
under isomorphisms and extensions. The induction starts at exponent one. -/
theorem snocPowSucc_mem_of_mem
    {A : Type u} [CommRing A] {r : ℕ}
    (P : ObjectProperty (DerivedCategory (ModuleCat A)))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    (fs : Fin r → A) (a : A)
    (ha : P (KoszulComplex.derivedFamily (Fin.snoc fs a))) (n : ℕ) :
    P (KoszulComplex.derivedFamily (Fin.snoc fs (a ^ (n + 1)))) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    simpa only [Nat.succ_eq_add_one, pow_succ] using
      snocMul_mem_of_mem P fs (a ^ (n + 1)) a ih ha

/-- Positive powers in any one coordinate preserve extension-closed properties
of the actual Koszul object. A specified swap brings that coordinate to the end. -/
theorem updatePowSucc_mem_of_mem
    {A : Type u} [CommRing A] {r : ℕ}
    (P : ObjectProperty (DerivedCategory (ModuleCat A)))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    (f : Fin r → A) (hf : P (KoszulComplex.derivedFamily f)) (i : Fin r) (n : ℕ) :
    P (KoszulComplex.derivedFamily (Function.update f i (f i ^ (n + 1)))) := by
  classical
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    let σ := Equiv.swap i (Fin.last r)
    let g := f ∘ σ
    let E := ComplexShape.embeddingDownNat.extendFunctor (ModuleCat A)
    let e (f' : Fin (r + 1) → A) :=
      DerivedCategory.Q.mapIso (E.mapIso (KoszulComplex.Family.reindexIso f' σ))
    have hg : P (KoszulComplex.derivedFamily g) := P.prop_of_iso (e f).symm hf
    have hlast : g (Fin.last r) = f i := by simp [g, σ]
    have hs : Fin.snoc (Fin.init g) (f i) = g := by
      rw [← hlast]
      exact Fin.snoc_init_self g
    have hp := snocPowSucc_mem_of_mem P (Fin.init g) (f i) (by rwa [hs]) n
    have heq : Function.update f i (f i ^ (n + 1)) ∘ σ =
        Fin.snoc (Fin.init g) (f i ^ (n + 1)) := by
      ext j
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · simp [σ]
      · have hne : σ (Fin.castSucc j) ≠ i := by
          have hσ : σ (Fin.last r) = i := by simp [σ]
          rw [← hσ]
          exact fun h ↦ Fin.castSucc_ne_last j (σ.injective h)
        simp [Function.comp_apply, Function.update_of_ne hne, g, Fin.init]
    apply P.prop_of_iso (e (Function.update f i (f i ^ (n + 1))))
    rwa [heq]

/-- Coordinatewise positive powers preserve every isomorphism- and
extension-closed property of a finite Koszul object, including the empty family. -/
theorem powers_mem_of_mem
    {A : Type u} [CommRing A] {r : ℕ}
    (P : ObjectProperty (DerivedCategory (ModuleCat A)))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
    (f : Fin r → A) (hf : P (KoszulComplex.derivedFamily f)) (n : Fin r → ℕ) :
    P (KoszulComplex.derivedFamily (fun i ↦ f i ^ (n i + 1))) := by
  classical
  have h (s : Finset (Fin r)) :
      P (KoszulComplex.derivedFamily (fun i ↦ if i ∈ s then f i ^ (n i + 1) else f i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using hf
    | @insert i s his ih =>
      have hp := updatePowSucc_mem_of_mem P
        (fun j ↦ if j ∈ s then f j ^ (n j + 1) else f j) ih i (n i)
      convert hp using 1
      congr 1
      ext j
      by_cases hji : j = i
      · subst j
        simp [his]
      · simp [hji]
  simpa using h Finset.univ

/-- Orthogonality to the single stage-zero Koszul object propagates to every
powered stage through the product triangles and the induction in each coordinate. -/
theorem poweredStageHom_subsingleton_of_stageZero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (h : ∀ n : ℤ, Subsingleton
      ((affineDerivedTilde A).obj (derivedStage f 0) ⟶ E⟦n⟧)) :
    ∀ e : ℕ, ∀ n : ℤ, Subsingleton
      ((affineDerivedTilde A).obj (derivedStage f e) ⟶ E⟦n⟧) := by
  let Q := (ObjectProperty.ofObj (fun n : ℤ ↦ E⟦n⟧)).leftOrthogonal
  let P := Q.inverseImage (affineDerivedTilde A)
  letI : P.IsTriangulatedClosed₂ := .mk' (fun T hT h₁ h₃ ↦
    Q.ext_of_isTriangulatedClosed₂ _ ((affineDerivedTilde A).map_distinguished T hT) h₁ h₃)
  have hzero : KoszulComplex.powerComplex f 0 = KoszulComplex.family f := by
    simp only [KoszulComplex.powerComplex, Nat.zero_add, pow_one]
  have hstage : derivedStage f 0 = KoszulComplex.derivedFamily f :=
    congrArg (fun K : ChainComplex (ModuleCat A) ℕ ↦
      DerivedCategory.Q.obj (K.extend ComplexShape.embeddingDownNat)) hzero
  have h' : ∀ n : ℤ, Subsingleton
      ((affineDerivedTilde A).obj (KoszulComplex.derivedFamily f) ⟶ E⟦n⟧) := by
    intro n
    have hn := h n
    rw [hstage] at hn
    exact hn
  have hf : P (KoszulComplex.derivedFamily f) := by
    intro Y g hY
    obtain ⟨n⟩ := hY
    exact (h' n).elim g 0
  intro e n
  have hp := powers_mem_of_mem P f hf (fun _ ↦ e)
  refine ⟨fun a b ↦ ?_⟩
  have ha : a = 0 := hp a ⟨n⟩
  have hb : b = 0 := hp b ⟨n⟩
  rw [ha, hb]

/-- Exactness of the specified ideal/unit/Koszul triangle produces a lift along
its actual unit component. No replacement of the Koszul object is chosen. -/
theorem poweredStage_lift_of_ideal_comp_eq_zero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (s : affineUnitDerived A ⟶ E) (e : ℕ)
    (hs : poweredIdealToUnit f e ≫ s = 0) :
    ∃ g : (affineDerivedTilde A).obj (derivedStage f e) ⟶ E,
      (affineDerivedTilde A).map (DerivedCategory.Q.map (Fin.unitComponent f e)) ≫ g = s := by
  let T := (affineDerivedTilde A).mapTriangle.obj
    (DerivedCategory.Q.mapTriangle.obj (idealStageToUnitTriangle f e))
  have hT : T ∈ distTriang _ :=
    (affineDerivedTilde A).map_distinguished _ (idealStageToUnitTriangle_distinguished f e)
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT s hs
  refine ⟨g, ?_⟩
  change s = (affineDerivedTilde A).map
    (DerivedCategory.Q.map (idealStageToUnitTriangle f e).mor₂) ≫ g at hg
  rw [idealStageToUnitTriangle_mor₂] at hg
  exact hg.symm

set_option backward.isDefEq.respectTransparency false in
/-- Injectivity of the canonical colimit comparison clears a restriction-zero
section at one common powered ideal stage. The exponent is a single natural number. -/
theorem exists_poweredIdealToUnit_comp_eq_zero_of_restrict_map_eq_zero
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (s : affineUnitDerived A ⟶ E.obj)
    (hs : (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).map s = 0) :
    ∃ e : ℕ, poweredIdealToUnit f e ≫ s = 0 := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u + 1}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  let I := derivedIdealSystem f ⋙ affineDerivedTilde A
  let F := homDiagram I E.obj
  let c := homColimitToOpenH0 f E.obj
  letI : IsIso c := homColimitToOpenH0_isIso f E
  let j : (ℕᵒᵖ)ᵒᵖ := Opposite.op (Opposite.op 0)
  let x : F.obj j := poweredIdealToUnit f 0 ≫ s
  have hc : c (colimit.ι F j x) = 0 := by
    rw [← ConcreteCategory.comp_apply, homColimitToOpenH0_ι]
    change inv _ ≫ (moduleRestrictionToOpenDerived _ _).map
      (poweredIdealToUnit f 0 ≫ s) = 0
    rw [Functor.map_comp, hs, comp_zero, comp_zero]
  have heq : colimit.ι F j x = colimit.ι F j 0 := by
    apply ((AddCommGrpCat.mono_iff_injective c).mp inferInstance)
    simpa using hc
  obtain ⟨k, a, b, hab⟩ := Concrete.colimit_exists_of_rep_eq F x (0 : F.obj j) heq
  refine ⟨k.unop.unop, ?_⟩
  have hab' : I.map a.unop ≫ (poweredIdealToUnit f 0 ≫ s) = 0 := by
    change I.map a.unop ≫ x = (F.map b) 0 at hab
    simpa only [x, map_zero] using hab
  rw [← Category.assoc, poweredIdealToUnit_transition] at hab'
  exact hab'

/-- The empty Koszul family factors every section, without a cohomology
hypothesis: its ideal stage is the zero complex. -/
theorem exists_poweredStage_lift_empty
    {A : Type u} [CommRing A] (f : Fin 0 → A)
    (E : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (s : affineUnitDerived A ⟶ E) :
    ∃ g : (affineDerivedTilde A).obj (derivedStage f 0) ⟶ E,
      (affineDerivedTilde A).map (DerivedCategory.Q.map (Fin.unitComponent f 0)) ≫ g = s := by
  have hz : IsZero (idealStage f 0) := by
    apply (IsZero.iff_id_eq_zero _).mpr
    ext p : 1
    by_cases hp : 0 < p
    · exact (idealStage_isZero_of_pos f 0 p hp).eq_of_src _ _
    · exact (idealStage_isZero_of_lt f 0 p (by omega)).eq_of_src _ _
  apply poweredStage_lift_of_ideal_comp_eq_zero f E s 0
  exact ((affineDerivedTilde A).map_isZero (DerivedCategory.Q.map_isZero hz)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- A cover by `r` affine opens on a scheme with affine diagonal bounds the
cohomology window contributing to global degree-zero hypercohomology. The lower
truncation comparison applies to unbounded quasicoherent complexes as well. -/
theorem globalH0_isZero_of_affineCover_homology_window
    (X : Scheme.{u}) [IsAffineHom (prod.lift (𝟙 X) (𝟙 X))]
    {r : ℕ} (hcover : Scheme.AffineOpenCover.HasCard X r)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (hE : ∀ i : ℤ, -(r : ℤ) + 1 ≤ i → i ≤ 0 →
      IsZero ((DerivedCategory.homologyFunctor X.toRingedSpace.Modules i).obj E.obj)) :
    IsZero (moduleOpenHypercohomology X.toRingedSpace ⊤ E.obj 0) := by
  let F := moduleSectionsAsAbelianFunctor X.toRingedSpace ⊤
  have hF : F.HasCohomologicalDimensionLEOn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ((r : ℤ) - 1) := by
    intro p hp M hM
    letI : M.IsQuasicoherent := hM
    have hz := Scheme.AffineOpenCover.globalCohomology_isZero_of_hasCard
      hcover M p (by omega)
    let V := forget₂ (ModuleCat (sectionsRingOnOpen X.toRingedSpace ⊤)) AddCommGrpCat.{u}
    exact hz.of_iso
      ((Functor.RightDerived.postcompIso
          (moduleSectionsEvaluationFunctor X.toRingedSpace ⊤) V p).app M ≪≫
        (moduleCohomologyAtOpenForgetIso (X := X.toRingedSpace) ⊤ p).app M)
  letI : Functor.RightDerived.EverywhereDefined (Functor.Homotopy.toDerived F)
      (HomotopyCategory.quasiIso X.toRingedSpace.Modules (.up ℤ)) :=
    Functor.KInjective.RightDerived.EverywhereDefined.of_kInjective_resolutions
      (Functor.Homotopy.toDerived F) (fun K => Nonempty.intro
        ((CochainComplex.KInjectiveResolution.Construction.functorial
          X.toRingedSpace.Modules).resolution K))
  let RF := Functor.RightDerived.KInjective.functor F
  let c : ℤ := -(r : ℤ) + 1
  let T := (DerivedCategory.TStructure.t.truncGE c).obj E.obj
  have hT : T.IsGE 1 := by
    apply (DerivedCategory.isGE_iff T 1).2
    intro i hi
    by_cases hci : i < c
    · exact DerivedCategory.isZero_of_isGE T c i hci
    · exact (hE i (by omega) (by omega)).of_iso
        (DerivedCategory.TruncGE.homologyIso E.obj c i (by omega))
  have hRT : (RF.obj T).IsGE 1 := by
    simpa only [add_zero] using
      (Functor.RightDerived.Homotopy.mapsGE F RF
        (Functor.RightDerived.Homotopy.unit F)) T 1 hT
  letI := hRT
  have hzT := DerivedCategory.isZero_of_isGE (RF.obj T) 1 0 (by omega)
  have hcomp : IsIso ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
      (RF.map ((DerivedCategory.TStructure.t.truncGEπ c).app E.obj))) := by
    have h :=
      Scheme.DerivedQCoh.lowerTruncation_homologyMap_isIso F r hF E 0 0 le_rfl
    rw [show (0 : ℤ) - (r : ℤ) + 1 = c by dsimp [c]; omega] at h
    exact h
  have hz : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
      (RF.obj E.obj)) := hzT.of_iso (@asIso _ _ _ _
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          (RF.map ((DerivedCategory.TStructure.t.truncGEπ c).app E.obj))) hcomp)
  letI := Functor.RightDerived.KInjective.isRightDerived F
  let eRF := (Functor.RightDerived.Cochain.functor F).rightDerivedUnique RF
    (Functor.RightDerived.Cochain.unit F) (Functor.RightDerived.KInjective.unit F)
    (HomologicalComplex.quasiIso X.toRingedSpace.Modules (.up ℤ))
  obtain ⟨eAb⟩ := moduleDerivedSectionsAtOpenToAb_isomorphic_moduleSectionsAsAbelianDerived
    X.toRingedSpace ⊤
  let V := forget₂ (ModuleCat (sectionsRingOnOpen X.toRingedSpace ⊤)) AddCommGrpCat.{u}
  exact hz.of_iso
    ((Functor.MapDerivedCategory.homologyIso V
        ((moduleDerivedSectionsAtOpen X.toRingedSpace ⊤).obj E.obj) 0).symm ≪≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso (eAb.app E.obj) ≪≫
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso (eRF.app E.obj))

set_option backward.isDefEq.respectTransparency false in
/-- Finite-affine-cover vanishing needed in Stacks 08E3: only cohomology
in the interval `[1-r, 0]` contributes to the restriction of a degree-zero section. -/
theorem restrict_unit_map_eq_zero_of_homology_vanishing
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (hE : ∀ i : ℤ, -(r : ℤ) + 1 ≤ i → i ≤ 0 →
      IsZero
        ((moduleRestrictionToOpen (Spec (CommRingCat.of A)).toRingedSpace
          (Scheme.PrincipalOpenCech.openSubset f)).obj
            ((DerivedCategory.homologyFunctor
              (Spec (CommRingCat.of A)).toRingedSpace.Modules i).obj E.obj)))
    (s : affineUnitDerived A ⟶ E.obj) :
    (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).map s = 0 := by
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let U := Scheme.PrincipalOpenCech.openSubset f
  let Y := U.toScheme
  let R := moduleRestrictionToOpenDerived X U
  let E' : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace) :=
    ⟨R.obj E.obj, Scheme.DerivedQCoh.OpenImmersion.restriction_quasicoherent U E⟩
  have hcover : Scheme.AffineOpenCover.HasCard Y r := by
    refine ⟨fun i ↦ U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (f i), ?_, ?_⟩
    · change (⨆ i, U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen (f i)) = ⊤
      rw [← Scheme.Hom.preimage_iSup]
      exact U.ι_preimage_self
    · intro i
      exact (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of A) (f i)).preimage_of_isOpenImmersion U.ι
        (by
          rw [Scheme.Opens.opensRange_ι]
          exact le_iSup (fun i ↦ PrimeSpectrum.basicOpen (f i)) i)
  have hE' : ∀ i : ℤ, -(r : ℤ) + 1 ≤ i → i ≤ 0 →
      IsZero ((DerivedCategory.homologyFunctor Y.toRingedSpace.Modules i).obj E'.obj) := by
    intro i hi hi'
    exact (hE i hi hi').of_iso ((OpenSubspace.Restriction.exact X U).homologyIso E.obj i)
  letI : Y.IsSeparated := ⟨by
    change AlgebraicGeometry.IsSeparated (terminal.from U.toScheme)
    rw [← terminal.comp_from U.ι]
    infer_instance⟩
  letI : IsAffineHom (prod.lift (𝟙 Y) (𝟙 Y)) := inferInstance
  have hz := globalH0_isZero_of_affineCover_homology_window Y hcover E' hE'
  let L := moduleRestrictionToOpen X U
  letI : L.Additive := ExactFunctor.additive (OpenSubspace.Restriction.exact X U)
  letI : PreservesFiniteLimits L := (OpenSubspace.Restriction.exact X U).property.1
  letI : PreservesFiniteColimits L := (OpenSubspace.Restriction.exact X U).property.2
  let e : R.obj (affineUnitDerived A) ≅
      (DerivedCategory.singleFunctor Y.toRingedSpace.Modules 0).obj
        (SheafOfModules.unit Y.toRingedSpace.ringCatSheaf) :=
    R.mapIso (Scheme.DerivedQCoh.affineUnitDerivedStructureSheafIso (CommRingCat.of A)) ≪≫
      (L.mapDerivedCategorySingleFunctor 0).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
      (DerivedCategory.singleFunctor Y.toRingedSpace.Modules 0).mapIso
        (L.mapIso (unitIsoTensorUnit X) ≪≫
          Hom.pullbackUnitIso (X.ofRestrict U.isOpenEmbedding) ≪≫
          (unitIsoTensorUnit Y.toRingedSpace).symm)
  have hs : e.inv ≫ R.map s = 0 := by
    apply (moduleHomToGlobalHypercohomologyZero_bijective Y.toRingedSpace E'.obj).1
    exact (AddCommGrpCat.isZero_iff_subsingleton.mp hz).elim _ _
  exact zero_of_epi_comp e.inv hs

/-- If a derived module on an affine scheme has quasi-coherent homology and its
restrictions to a finite union of principal opens vanish in degrees `-r + 1, …, 0`,
then every degree-zero global section factors through a powered Koszul object. -/
theorem exists_poweredStage_lift {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (hE : ∀ i : ℤ, -(r : ℤ) + 1 ≤ i → i ≤ 0 →
      IsZero
        ((moduleRestrictionToOpen (Spec (CommRingCat.of A)).toRingedSpace
          (Scheme.PrincipalOpenCech.openSubset f)).obj
            ((DerivedCategory.homologyFunctor
              (Spec (CommRingCat.of A)).toRingedSpace.Modules i).obj E.obj)))
    (s : affineUnitDerived A ⟶ E.obj) :
    ∃ e : ℕ,
      ∃ g : (affineDerivedTilde A).obj (derivedStage f e) ⟶ E.obj,
        ((affineDerivedTilde A).map
          (DerivedCategory.Q.map (Fin.unitComponent f e)) :
            affineUnitDerived A ⟶ (affineDerivedTilde A).obj (derivedStage f e)) ≫ g = s := by
  cases r with
  | zero =>
    obtain ⟨g, hg⟩ := exists_poweredStage_lift_empty f E.obj s
    exact ⟨0, g, hg⟩
  | succ r =>
    obtain ⟨e, he⟩ := exists_poweredIdealToUnit_comp_eq_zero_of_restrict_map_eq_zero f E s
      (restrict_unit_map_eq_zero_of_homology_vanishing f E hE s)
    obtain ⟨g, hg⟩ := poweredStage_lift_of_ideal_comp_eq_zero f E.obj s e he
    exact ⟨e, g, hg⟩

/-- The factorization theorem kills each section as soon as every powered-stage
Hom group vanishes. The cohomology restriction condition remains explicit, including
when `r = 0`, when the interval is empty. -/
theorem affineUnitHom_eq_zero_of_poweredStageHom_subsingleton
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (hE : ∀ i : ℤ, -(r : ℤ) + 1 ≤ i → i ≤ 0 →
      IsZero
        ((moduleRestrictionToOpen (Spec (CommRingCat.of A)).toRingedSpace
          (Scheme.PrincipalOpenCech.openSubset f)).obj
            ((DerivedCategory.homologyFunctor
              (Spec (CommRingCat.of A)).toRingedSpace.Modules i).obj E.obj)))
    (h : ∀ e : ℕ, Subsingleton
      ((affineDerivedTilde A).obj (derivedStage f e) ⟶ E.obj))
    (s : affineUnitDerived A ⟶ E.obj) : s = 0 := by
  obtain ⟨e, g, hg⟩ := exists_poweredStage_lift f E hE s
  rw [← hg, (h e).elim g 0, CategoryTheory.Limits.comp_zero]

/-- A derived module restricting to zero is detected by all powered Koszul stages.
The restriction hypothesis is indispensable: orthogonality alone also holds for nonzero
objects pushed forward from the open. -/
theorem isZero_of_restrict_isZero_of_poweredStageHom_subsingleton
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (hE : IsZero
      ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).obj E.obj))
    (h : ∀ e : ℕ, ∀ n : ℤ, Subsingleton
      ((affineDerivedTilde A).obj (derivedStage f e) ⟶ E.obj⟦n⟧)) :
    IsZero E.obj := by
  let R := moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
    (Scheme.PrincipalOpenCech.openSubset f)
  have hzero : IsZero E := by
    apply Scheme.DerivedQCoh.isZero_of_affineUnitHom_subsingleton (CommRingCat.of A) E
    intro n
    let En : DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace) :=
      ⟨E.obj⟦n⟧, (Scheme.ModuleDerived.quasicoherentProperty
        (Spec (CommRingCat.of A))).le_shift n _ E.property⟩
    have hRn : IsZero (R.obj En.obj) :=
      ((shiftFunctor _ n).map_isZero hE).of_iso ((R.commShiftIso n).app E.obj)
    have hEn : ∀ i : ℤ, -(r : ℤ) + 1 ≤ i → i ≤ 0 →
        IsZero
          ((moduleRestrictionToOpen (Spec (CommRingCat.of A)).toRingedSpace
            (Scheme.PrincipalOpenCech.openSubset f)).obj
              ((DerivedCategory.homologyFunctor
                (Spec (CommRingCat.of A)).toRingedSpace.Modules i).obj En.obj)) := by
      intro i _ _
      exact ((DerivedCategory.homologyFunctor _ i).map_isZero hRn).of_iso
        ((OpenSubspace.Restriction.exact (Spec (CommRingCat.of A)).toRingedSpace
          (Scheme.PrincipalOpenCech.openSubset f)).homologyIso En.obj i).symm
    refine ⟨fun a b ↦ ?_⟩
    rw [affineUnitHom_eq_zero_of_poweredStageHom_subsingleton f En hEn (fun e ↦ h e n) a,
      affineUnitHom_eq_zero_of_poweredStageHom_subsingleton f En hEn (fun e ↦ h e n) b]
  exact (Scheme.ModuleDerived.quasicoherentProperty
    (Spec (CommRingCat.of A))).ι.map_isZero hzero

/-- The actual stage-zero Koszul object detects zero among quasicoherent derived
modules restricting to zero on the principal-open union. -/
theorem isZero_of_restrict_isZero_of_stageZeroHom_subsingleton
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (hE : IsZero
      ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).obj E.obj))
    (h : ∀ n : ℤ, Subsingleton
      ((affineDerivedTilde A).obj (derivedStage f 0) ⟶ E.obj⟦n⟧)) :
    IsZero E.obj :=
  isZero_of_restrict_isZero_of_poweredStageHom_subsingleton f E hE
    (poweredStageHom_subsingleton_of_stageZero f E.obj h)

/-- The same zero detection in the source-shift convention used by the open-unit
criterion. The shift adjunction reindexes the source by the negative target degree. -/
theorem isZero_of_restrict_isZero_of_koszulHom_subsingleton
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (hE : IsZero
      ((moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).obj E.obj))
    (h : ∀ n : ℤ, Subsingleton
      (((affineDerivedTilde A).obj (derivedStage f 0))⟦n⟧ ⟶ E.obj)) :
    IsZero E.obj := by
  apply isZero_of_restrict_isZero_of_stageZeroHom_subsingleton f E hE
  intro n
  exact ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv
    ((affineDerivedTilde A).obj (derivedStage f 0)) E.obj).subsingleton_congr.mp (h (-n))

end AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
