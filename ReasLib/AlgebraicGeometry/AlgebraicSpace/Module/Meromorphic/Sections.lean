module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.GoingDown
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction.AffineDescent
public import ReasLib.RingTheory.Localization.TotalQuotient.MinimalPrimeLocalizations
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.Scheme.Module.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pushforward.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.FiniteComponents
public import ReasLib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Meromorphic sections of module sheaves on algebraic spaces

For an algebraic space `X` and an `𝒪_X`-module `ℱ`, the sheaf of meromorphic sections
`𝒦_X(ℱ)` is the sheafification of the presheaf `U ↦ 𝒮_X(U)⁻¹ ℱ(U)`, equivalently
`ℱ ⊗_{𝒪_X} 𝒦_X`. A meromorphic section of `ℱ` is a global section of `𝒦_X(ℱ)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
open PresheafOfModules
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open Modules

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- The canonical action of `𝒮_X(U)⁻¹ 𝒪_X(U)` on `𝒮_X(U)⁻¹ ℱ(U)`. -/
noncomputable instance meromorphicSectionModule (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ) :
    Module ((regularStructureSections X).localizationPresheaf.obj U)
      (LocalizedModule ((regularStructureSections X).obj U) ((liftModule F).val.obj U)) :=
  LocalizedModule.moduleOfIsLocalization
    (S := (regularStructureSections X).obj U)
    (M := (liftModule F).val.obj U)
    (T := (regularStructureSections X).localizationPresheaf.obj U)

/-- The value `𝒮_X(U)⁻¹ ℱ(U)` of the meromorphic-section presheaf at an étale object. -/
noncomputable abbrev meromorphicSectionObj (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ) :
    ModuleCat.{u + 1} ((regularStructureSections X).localizationPresheaf.obj U) :=
  ModuleCat.of ((regularStructureSections X).localizationPresheaf.obj U)
    (LocalizedModule ((regularStructureSections X).obj U) ((liftModule F).val.obj U))

/-- The objectwise value of the meromorphic-section presheaf is the localized module of
sections. -/
theorem meromorphicSectionObj_eq (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ) :
    meromorphicSectionObj X F U =
      ModuleCat.of ((regularStructureSections X).localizationPresheaf.obj U)
        (LocalizedModule ((regularStructureSections X).obj U) ((liftModule F).val.obj U)) :=
  rfl

/-- Representative-wise restriction of a localized section `m / s` along an étale morphism. -/
noncomputable def meromorphicSectionRestrictRep (F : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (p : (liftModule F).val.obj U × (regularStructureSections X).obj U) :
    LocalizedModule ((regularStructureSections X).obj V) ((liftModule F).val.obj V) :=
  LocalizedModule.mk ((liftModule F).val.map i p.1)
    ⟨((commStructureSheafLift X).obj.map i).hom p.2,
      (regularStructureSections X).map i p.2.property⟩

set_option backward.isDefEq.respectTransparency false in
/-- Representative-wise restriction of localized sections is independent of the chosen
fraction. -/
theorem meromorphicSectionRestrictRep_wd (F : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (p p' : (liftModule F).val.obj U × (regularStructureSections X).obj U) (hp : p ≈ p') :
    meromorphicSectionRestrictRep X F i p = meromorphicSectionRestrictRep X F i p' :=
  by
    obtain ⟨s, hs⟩ := hp
    let f : (liftModule F).val.obj U → (liftModule F).val.obj V :=
      fun m ↦ (liftModule F).val.map i m
    have hf (r : (commStructureSheafLift X).obj.obj U) (m : (liftModule F).val.obj U) :
        f (r • m) = ((commStructureSheafLift X).obj.map i).hom r • f m :=
      ((liftModule F).val.map i).hom.map_smul r m
    apply LocalizedModule.mk_eq.mpr
    refine ⟨⟨((commStructureSheafLift X).obj.map i).hom s,
      (regularStructureSections X).map i s.property⟩, ?_⟩
    simpa only [Submonoid.smul_def, hf] using congrArg f hs

/-- Target of restriction of localized meromorphic sections. -/
abbrev meromorphicSectionRestrictTarget (F : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :=
  (ModuleCat.restrictScalars
      ((regularStructureSections X).localizationPresheaf.map i).hom).obj
    (meromorphicSectionObj X F V)

/-- Restriction of localized meromorphic sections lands in the restriction of scalars of the
target localized module. -/
theorem meromorphicSectionRestrictTarget_eq (F : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    meromorphicSectionRestrictTarget X F i =
      (ModuleCat.restrictScalars
          ((regularStructureSections X).localizationPresheaf.map i).hom).obj
        (meromorphicSectionObj X F V) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of localized meromorphic sections along an étale morphism. -/
noncomputable def meromorphicSectionRestrict (F : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    meromorphicSectionObj X F U ⟶ meromorphicSectionRestrictTarget X F i :=
  ModuleCat.ofHom
    (X := meromorphicSectionObj X F U)
    (Y := meromorphicSectionRestrictTarget X F i)
    { toFun := fun x ↦
        LocalizedModule.liftOn x (meromorphicSectionRestrictRep X F i)
          (meromorphicSectionRestrictRep_wd X F i)
      map_add' := by
        intro x y
        induction x, y using LocalizedModule.induction_on₂ with
        | h m n s t =>
          rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk,
            LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
          change LocalizedModule.mk (M := (liftModule F).val.obj V)
              ((liftModule F).val.map i (t • m + s • n)) _ =
            LocalizedModule.mk (M := (liftModule F).val.obj V)
                ((liftModule F).val.map i m) _ +
              LocalizedModule.mk (M := (liftModule F).val.obj V)
                ((liftModule F).val.map i n) _
          rw [LocalizedModule.mk_add_mk]
          simp only [map_add, Submonoid.smul_def, (liftModule F).val.map_smul i]
          apply congrArg (LocalizedModule.mk (M := (liftModule F).val.obj V) _)
          apply Subtype.ext
          exact ((commStructureSheafLift X).obj.map i).hom.map_mul s t
      map_smul' := by
        intro r x
        change LocalizedModule.liftOn (r • x) (meromorphicSectionRestrictRep X F i) _ =
          ((regularStructureSections X).localizationPresheaf.map i).hom r •
            LocalizedModule.liftOn x (meromorphicSectionRestrictRep X F i) _
        obtain ⟨⟨a, s⟩, rfl⟩ :=
          IsLocalization.mk'_surjective ((regularStructureSections X).obj U) r
        induction x using LocalizedModule.induction_on with
        | h m t =>
          rw [LocalizedModule.mk'_smul_mk, LocalizedModule.liftOn_mk,
            LocalizedModule.liftOn_mk]
          change LocalizedModule.mk (M := (liftModule F).val.obj V)
              ((liftModule F).val.map i (a • m)) _ =
            IsLocalization.map _ ((commStructureSheafLift X).obj.map i).hom
              ((regularStructureSections X).map i) (IsLocalization.mk' _ a s) •
                LocalizedModule.mk (M := (liftModule F).val.obj V)
                  ((liftModule F).val.map i m) _
          rw [IsLocalization.map_mk', LocalizedModule.mk'_smul_mk]
          simp only [(liftModule F).val.map_smul i]
          apply congrArg (LocalizedModule.mk (M := (liftModule F).val.obj V) _)
          apply Subtype.ext
          exact ((commStructureSheafLift X).obj.map i).hom.map_mul s t }

/-- Applying restriction of localized meromorphic sections recovers the representative-wise
formula on fractions. -/
theorem meromorphicSectionRestrict_mk (F : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (m : (liftModule F).val.obj U) (s : (regularStructureSections X).obj U) :
    meromorphicSectionRestrict X F i (LocalizedModule.mk m s) =
      meromorphicSectionRestrictRep X F i (m, s) :=
  LocalizedModule.liftOn_mk (meromorphicSectionRestrictRep_wd X F i) m s

set_option backward.isDefEq.respectTransparency false in
/-- The presheaf `U ↦ 𝒮_X(U)⁻¹ ℱ(U)` of localized modules of sections. -/
noncomputable def meromorphicSectionPresheaf (F : X.Modules) :
    PresheafOfModules.{u + 1}
      (ringPresheaf (regularStructureSections X).localizationPresheaf) where
  obj := meromorphicSectionObj X F
  map := meromorphicSectionRestrict X F
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change meromorphicSectionRestrict X F (𝟙 U) (LocalizedModule.mk m s) =
        LocalizedModule.mk m s
      rw [meromorphicSectionRestrict_mk]
      change LocalizedModule.mk (M := (liftModule F).val.obj U)
          ((liftModule F).val.map (𝟙 U) m) _ =
        LocalizedModule.mk m s
      have hm : (liftModule F).val.map (𝟙 U) m = m := by
        rw [(liftModule F).val.map_id]
        rfl
      rw [hm]
      exact congrArg (LocalizedModule.mk m)
        (Subtype.ext (ConcreteCategory.congr_hom
          ((commStructureSheafLift X).obj.map_id U) s))
  map_comp {U V W} i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change meromorphicSectionRestrict X F (i ≫ j) (LocalizedModule.mk m s) =
        meromorphicSectionRestrict X F j
          (meromorphicSectionRestrict X F i (LocalizedModule.mk m s))
      rw [meromorphicSectionRestrict_mk X F (i ≫ j), meromorphicSectionRestrict_mk X F i]
      dsimp only [meromorphicSectionRestrictRep]
      rw [meromorphicSectionRestrict_mk X F j]
      change LocalizedModule.mk (M := (liftModule F).val.obj W)
          ((liftModule F).val.map (i ≫ j) m) _ =
        LocalizedModule.mk (M := (liftModule F).val.obj W)
          ((liftModule F).val.map j ((liftModule F).val.map i m)) _
      rw [(liftModule F).val.map_comp_apply]
      apply congrArg (LocalizedModule.mk (M := (liftModule F).val.obj W) _)
      apply Subtype.ext
      exact ConcreteCategory.congr_hom ((commStructureSheafLift X).obj.map_comp i j) s

/-- The meromorphic-section presheaf evaluates by `meromorphicSectionObj`. -/
theorem meromorphicSectionPresheaf_obj (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ) :
    (meromorphicSectionPresheaf X F).obj U = meromorphicSectionObj X F U :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Removing the universe lift identifies all minimal primes of the actual chart ring.
No points of the ambient algebraic space are selected. -/
def affineMeromorphicMinimalPrimesEquiv (U : affineEtaleSite X) :
    minimalPrimes Γ(U.obj.left.left, ⊤) ≃
      minimalPrimes ((commStructureSheafLift X).obj.obj (op U.obj)) := by
  let e := AffineLocalizationDescent.structureEquiv U
  refine
    { toFun := fun p ↦ ⟨p.1.comap e.toRingHom, ?_⟩
      invFun := fun p ↦ ⟨p.1.comap e.symm.toRingHom, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := Ideal.minimalPrimes_comap_of_surjective
      (f := e.toRingHom) e.surjective p.2
    change (Ideal.comap e.toRingHom ⊥).IsMinimalPrime (Ideal.comap e.toRingHom p.1) at h
    have hb : Ideal.comap e.toRingHom (⊥ : Ideal Γ(U.obj.left.left, ⊤)) = ⊥ := by
      ext r
      change e r = 0 ↔ r = 0
      exact e.map_eq_zero_iff
    exact (congrArg (fun I : Ideal ((commStructureSheafLift X).obj.obj (op U.obj)) ↦
      I.IsMinimalPrime (p.1.comap e.toRingHom)) hb).mp h
  · have h := Ideal.minimalPrimes_comap_of_surjective
      (f := e.symm.toRingHom) e.symm.surjective p.2
    change (Ideal.comap e.symm.toRingHom ⊥).IsMinimalPrime
      (Ideal.comap e.symm.toRingHom p.1) at h
    have hb : Ideal.comap e.symm.toRingHom
        (⊥ : Ideal ((commStructureSheafLift X).obj.obj (op U.obj))) = ⊥ := by
      ext r
      change e.symm r = 0 ↔ r = 0
      exact e.symm.map_eq_zero_iff
    exact (congrArg (fun I : Ideal Γ(U.obj.left.left, ⊤) ↦
      I.IsMinimalPrime (p.1.comap e.symm.toRingHom)) hb).mp h
  · intro p
    apply Subtype.ext
    ext r
    change e (e.symm r) ∈ p.1 ↔ r ∈ p.1
    rw [e.apply_symm_apply]
  · intro p
    apply Subtype.ext
    ext r
    change e.symm (e r) ∈ p.1 ↔ r ∈ p.1
    rw [e.symm_apply_apply]

/-- The coordinate map for an arbitrary module of sections on an affine étale chart.
The source is the total localization of that actual module, and the index runs over
every minimal prime of the chart's structure-section ring, including for nonreduced charts. -/
def affineMeromorphicSectionsToMinimalPrimeModules (F : X.Modules)
    (U : affineEtaleSite X) :
    LocalizedModule (nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)))
        ((liftModule F).val.obj (op U.obj)) →ₗ[
          (commStructureSheafLift X).obj.obj (op U.obj)]
      ∀ p : minimalPrimes ((commStructureSheafLift X).obj.obj (op U.obj)),
        LocalizedModule p.1.primeCompl ((liftModule F).val.obj (op U.obj)) :=
  Localization.MinimalPrimeLocalizations.moduleToPi _ _

/-- Each coordinate keeps the numerator and the regular denominator. -/
@[simp]
theorem affineMeromorphicSectionsToMinimalPrimeModules_mk (F : X.Modules)
    (U : affineEtaleSite X) (m : (liftModule F).val.obj (op U.obj))
    (s : nonZeroDivisors ((commStructureSheafLift X).obj.obj (op U.obj)))
    (p : minimalPrimes ((commStructureSheafLift X).obj.obj (op U.obj))) :
    affineMeromorphicSectionsToMinimalPrimeModules X F U (LocalizedModule.mk m s) p =
      LocalizedModule.mk m
        ⟨s.1, Localization.MinimalPrimeLocalizations.regular_le_primeCompl _ p s.2⟩ :=
  Localization.MinimalPrimeLocalizations.moduleToPi_mk _ _ m s p

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The total localization comparison is bijective for every module; neither
finite generation nor quasi-coherence is needed for this objectwise assertion. -/
theorem affineMeromorphicSectionsToMinimalPrimeModules_bijective
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) :
    Function.Bijective (affineMeromorphicSectionsToMinimalPrimeModules X F U) := by
  classical
  obtain ⟨hfinite, hprimes⟩ := affineDescent_chart_ringConditions hweak U
  letI := hfinite.fintype
  letI : Finite (minimalPrimes ((commStructureSheafLift X).obj.obj (op U.obj))) :=
    Finite.of_equiv _ (affineMeromorphicMinimalPrimesEquiv X U)
  apply Localization.MinimalPrimeLocalizations.moduleToPi_bijective
  ext s
  constructor
  · intro hs hreg
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hs
    exact Set.disjoint_left.mp
      (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes p.2) hp hreg
  · intro hs
    let t : Γ(U.obj.left.left, ⊤) := s.down
    have hdown : t ∉ nonZeroDivisors Γ(U.obj.left.left, ⊤) := by
      intro hr
      apply hs
      exact mem_nonZeroDivisors_of_injective
        (f := AffineLocalizationDescent.structureEquiv U)
        (AffineLocalizationDescent.structureEquiv U).injective hr
    have hex : ∃ m : Γ(U.obj.left.left, ⊤), m ≠ 0 ∧ t • m = 0 := by
      rw [mem_nonZeroDivisors_iff_right] at hdown
      push Not at hdown
      obtain ⟨m, hm, hmn⟩ := hdown
      exact ⟨m, hmn, by simpa only [smul_eq_mul, mul_comm] using hm⟩
    have hw : t ∈ ⋃ q ∈ weaklyAssociatedPrimes
        Γ(U.obj.left.left, ⊤) Γ(U.obj.left.left, ⊤), (q : Set Γ(U.obj.left.left, ⊤)) := by
      rw [weaklyAssociatedPrimes.biUnion_eq_zero_divisors]
      exact hex
    obtain ⟨q, hq, hsq⟩ := Set.mem_iUnion₂.mp hw
    exact Set.mem_iUnion.mpr
      ⟨affineMeromorphicMinimalPrimesEquiv X U ⟨q, hprimes hq⟩, hsq⟩

/-- The canonical comparison on the actual meromorphic-section presheaf.
Only the denominator submonoid is rewritten: the module of sections is unchanged. -/
def chartGenericModuleComparison (F : X.Modules) (U : affineEtaleSite X) :
    meromorphicSectionObj X F (op U.obj) →ₗ[
        (commStructureSheafLift X).obj.obj (op U.obj)]
      ∀ p : minimalPrimes ((commStructureSheafLift X).obj.obj (op U.obj)),
        LocalizedModule p.1.primeCompl ((liftModule F).val.obj (op U.obj)) :=
  (affineMeromorphicSectionsToMinimalPrimeModules X F U).comp
    (LocalizedModule.liftOfLE _ _ (le_of_eq (regularStructureSections_eq_nonZeroDivisors U)))

/-- On a fraction of the actual presheaf, each coordinate is the same fraction. -/
@[simp]
theorem chartGenericModuleComparison_mk (F : X.Modules) (U : affineEtaleSite X)
    (m : (liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj))
    (p : minimalPrimes ((commStructureSheafLift X).obj.obj (op U.obj))) :
    chartGenericModuleComparison X F U (LocalizedModule.mk m s) p =
      LocalizedModule.mk m ⟨s.1, Localization.MinimalPrimeLocalizations.regular_le_primeCompl
        _ p ((mem_regularStructureSections_iff_mem_nonZeroDivisors s.1).mp s.2)⟩ := by
  change Localization.MinimalPrimeLocalizations.moduleToPi _ _
    (LocalizedModule.liftOfLE _ _ _ (LocalizedModule.mk m s)) p = _
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.liftOfLE_mk',
    ← IsLocalizedModule.mk_eq_mk']
  exact affineMeromorphicSectionsToMinimalPrimeModules_mk X F U m _ p

/-- Rewriting the affine regular-denominator submonoid preserves bijectivity. -/
theorem chartGenericModuleComparison_bijective
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) : Function.Bijective (chartGenericModuleComparison X F U) := by
  apply (affineMeromorphicSectionsToMinimalPrimeModules_bijective X hweak F U).comp
  let R := (commStructureSheafLift X).obj.obj (op U.obj)
  let M := (liftModule F).val.obj (op U.obj)
  have h (A B : Submonoid R) (heq : A = B) :
      Function.Bijective (LocalizedModule.liftOfLE A B (le_of_eq heq) :
        LocalizedModule A M →ₗ[R] LocalizedModule B M) := by
    subst B
    have hid : (LocalizedModule.liftOfLE A A (le_of_eq rfl) :
        LocalizedModule A M →ₗ[R] LocalizedModule A M) = LinearMap.id := by
      ext z
      induction z using LocalizedModule.induction_on with
      | h m s =>
        rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.liftOfLE_mk']
        rfl
    rw [hid]
    exact Function.bijective_id
  exact h _ _ (regularStructureSections_eq_nonZeroDivisors U)

/-- Restricting an actual fraction to another affine chart and then taking a
minimal-prime coordinate uses the actual restriction of its numerator and denominator. -/
theorem chartGenericModuleComparison_restrict_mk (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (m : (liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj))
    (p : minimalPrimes ((commStructureSheafLift X).obj.obj (op V.obj))) :
    chartGenericModuleComparison X F V
        (meromorphicSectionRestrict X F f.hom.op (LocalizedModule.mk m s)) p =
      LocalizedModule.mk (M := (liftModule F).val.obj (op V.obj))
        ((liftModule F).val.map f.hom.op m)
        ⟨((commStructureSheafLift X).obj.map f.hom.op).hom s.1,
          Localization.MinimalPrimeLocalizations.regular_le_primeCompl _ p
            ((mem_regularStructureSections_iff_mem_nonZeroDivisors _).mp
              ((regularStructureSections X).map f.hom.op s.2))⟩ := by
  rw [meromorphicSectionRestrict_mk]
  exact chartGenericModuleComparison_mk X F V _ _ p

/-- The actual scheme module obtained by pulling `F` back to the chart. -/
def affineMeromorphicChartModule (F : X.Modules) (U : affineEtaleSite X) :
    U.obj.left.left.Modules :=
  Modules.pullbackToScheme U.obj.hom F

/-- The chart point corresponding to a minimal prime of its unlifted section ring. -/
def affineMeromorphicChartPoint (U : affineEtaleSite X)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) : U.obj.left.left :=
  (isAffineOpen_top U.obj.left.left).fromSpec ⟨p.1, p.2.isPrime⟩

theorem affineMeromorphicChartPoint_mem_genericPoints (U : affineEtaleSite X)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    affineMeromorphicChartPoint X U p ∈ _root_.genericPoints U.obj.left.left :=
  (GenericPointCoproduct.Affine.genericPointOfMinimalPrime
    ⟨⊤, isAffineOpen_top U.obj.left.left⟩ p).2

/-- The ordinary Zariski stalk of the actual chart pullback, with scalars restricted
along the structure-sheaf germ. This is not a strict henselization. -/
def affineMeromorphicChartStalk (F : X.Modules) (U : affineEtaleSite X)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    ModuleCat Γ(U.obj.left.left, ⊤) :=
  (ModuleCat.restrictScalars
    (U.obj.left.left.presheaf.germ ⊤ (affineMeromorphicChartPoint X U p) trivial).hom).obj
      (RingedSpace.stalkModuleCat (affineMeromorphicChartModule X F U)
        (affineMeromorphicChartPoint X U p))

/-- The top-open chart occurring in the native scheme restriction. -/
def affineMeromorphicNativeTopObject (T : Over S) : smallEtaleSite (ofOver T) :=
  (SmallEtale.toPresentation (ofOver T)).obj
    ((SmallEtale.openChart (Modules.tautologicalChart T)).obj (⊤ : T.left.Opens))

/-- The top-open chart is canonically the identity chart, via `Scheme.topIso`. -/
def affineMeromorphicNativeTopObjectIso (T : Over S) :
    affineMeromorphicNativeTopObject T ≅ SmallEtaleGlueing.idObj T :=
  MorphismProperty.CostructuredArrow.isoMk
    (Over.isoMk T.left.topIso (by rfl)) trivial trivial (by
      change (ofOverFunctor S).map _ ≫ 𝟙 _ = _ ≫ 𝟙 _
      rfl)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Canonical additive identification of chart-pullback global sections and
original small-site sections. Both directions are the specified top-chart and
pullback-identity comparisons. -/
def affineMeromorphicChartSectionsAddEquiv (F : X.Modules) (U : affineEtaleSite X) :
    Γ(Modules.pullbackToScheme U.obj.hom F, ⊤) ≃+ F.val.obj (op U.obj) := by
  let P := (Modules.pullback U.obj.hom).obj F
  let e := P.val.presheaf.mapIso (affineMeromorphicNativeTopObjectIso U.obj.left).op
  exact (show Γ(Modules.pullbackToScheme U.obj.hom F, ⊤) ≃+
      P.val.obj (op (affineMeromorphicNativeTopObject U.obj.left)) from AddEquiv.refl _).trans
    (e.symm.addCommGroupIsoToAddEquiv.trans
      (((Modules.pullbackIdentityEvaluation U.obj).app F).toLinearEquiv.toAddEquiv))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The native top-open structure-ring comparison is the actual top immersion pullback. -/
theorem affineMeromorphicNativeTopScalar (T : Scheme.{u}) :
    (Scheme.restrictFunctorΓ (X := T)).inv.app (op (⊤ : T.Opens)) =
      T.topIso.hom.appTop := by
  change T.presheaf.map _ = T.presheaf.map _
  congr 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The specified additive chart-section comparison preserves the actual structure-ring action. -/
theorem affineMeromorphicChartSections_smul (F : X.Modules) (U : affineEtaleSite X)
    (r : Γ(U.obj.left.left, ⊤))
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    affineMeromorphicChartSectionsAddEquiv X F U (r • m) =
      r • affineMeromorphicChartSectionsAddEquiv X F U m := by
  let T := U.obj.left
  let P := (Modules.pullback U.obj.hom).obj F
  let i := (affineMeromorphicNativeTopObjectIso T).inv.op
  have hsc : ((structureSheaf (ofOver T)).obj.map i)
      (((Scheme.restrictFunctorΓ (X := T.left)).inv.app (op (⊤ : T.left.Opens))) r) = r := by
    change T.left.topIso.inv.appTop
      (((Scheme.restrictFunctorΓ (X := T.left)).inv.app (op (⊤ : T.left.Opens))) r) = r
    rw [affineMeromorphicNativeTopScalar]
    change (T.left.topIso.hom.appTop ≫ T.left.topIso.inv.appTop) r = r
    rw [← Scheme.Hom.comp_appTop, T.left.topIso.inv_hom_id, Scheme.Hom.id_appTop]
    rfl
  change ((Modules.pullbackIdentityEvaluation U.obj).app F).hom
      (P.val.map i (r • m)) =
    r • ((Modules.pullbackIdentityEvaluation U.obj).app F).hom (P.val.map i m)
  let r' : (structureSheaf (ofOver T)).obj.obj (op (affineMeromorphicNativeTopObject T)) :=
    ((Scheme.restrictFunctorΓ (X := T.left)).inv.app (op (⊤ : T.left.Opens))) r
  change ((Modules.pullbackIdentityEvaluation U.obj).app F).hom
      (P.val.map i (r' • (show P.val.obj (op (affineMeromorphicNativeTopObject T)) from m))) = _
  rw [P.val.map_smul]
  exact (congrArg
    (fun a : Γ(U.obj.left.left, ⊤) ↦
      ((Modules.pullbackIdentityEvaluation U.obj).app F).hom (a • P.val.map i m)) hsc).trans
        (((Modules.pullbackIdentityEvaluation U.obj).app F).hom.hom.map_smul r _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical chart-section comparison as an equivalence over the actual unlifted chart ring. -/
def affineMeromorphicChartSectionsLinearEquiv (F : X.Modules) (U : affineEtaleSite X) :
    Γ(affineMeromorphicChartModule X F U, ⊤) ≃ₗ[Γ(U.obj.left.left, ⊤)] F.val.obj (op U.obj) :=
  { affineMeromorphicChartSectionsAddEquiv X F U with map_smul' := affineMeromorphicChartSections_smul X F U }

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Removing the universe lift preserves the action of the original small-site structure ring. -/
theorem affineMeromorphicLiftedSection_smul_down (F : X.Modules) (U : affineEtaleSite X)
    (r : (commStructureSheafLift X).obj.obj (op U.obj))
    (m : (Modules.liftModule F).val.obj (op U.obj)) :
    (r • m).down = r.down • (show F.val.obj (op U.obj) from m.down) := rfl

/-- Remove the universe lift from an actual affine regular denominator. -/
def affineMeromorphicDenominatorDown (U : affineEtaleSite X) (s : (regularStructureSections X).obj (op U.obj)) :
    nonZeroDivisors Γ(U.obj.left.left, ⊤) :=
  ⟨s.1.down, (mem_regularStructureSections_iff_down_mem_nonZeroDivisors s.1).mp s.2⟩

/-- Lift an affine nonzerodivisor to its actual regular structure section. -/
def affineMeromorphicDenominatorUp (U : affineEtaleSite X) (s : nonZeroDivisors Γ(U.obj.left.left, ⊤)) :
    (regularStructureSections X).obj (op U.obj) :=
  ⟨ULift.up s.1, (mem_regularStructureSections_iff_down_mem_nonZeroDivisors (ULift.up s.1)).mpr s.2⟩


namespace MeromorphicConstruction

open scoped TensorProduct

universe v

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- In a flat quasi-finite algebra, each regular denominator divides a regular denominator from the base under the finite-prime and weak-assassin hypotheses. -/
theorem regularDenominator_dvd_base {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.QuasiFinite A B]
    (hfin : (minimalPrimes A).Finite)
    (hweak : weaklyAssociatedPrimes A A ⊆ minimalPrimes A) (t : nonZeroDivisors B) :
    ∃ s : nonZeroDivisors A, (t : B) ∣ algebraMap A B s := by
  have hu := Localization.totalQuotientBaseChange_isUnit_of_quasiFinite hfin hweak t
  change IsUnit (algebraMap B (Localization.totalQuotientRing A ⊗[A] B) (t : B)) at hu
  obtain ⟨b, hb, htb⟩ := (IsLocalization.algebraMap_isUnit_iff
    (M := Algebra.algebraMapSubmonoid B (nonZeroDivisors A))
    (S := Localization.totalQuotientRing A ⊗[A] B)).mp hu
  rcases hb with ⟨a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, htb⟩

end MeromorphicConstruction

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A denominator on an affine étale chart divides one restricted from the base chart. This controls localization of arbitrary module sections. -/
theorem affineMeromorphicDenominator_dvd_base
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (t : (regularStructureSections X).obj (op V.obj)) :
    ∃ s : (regularStructureSections X).obj (op U.obj),
      ∃ b : (commStructureSheafLift X).obj.obj (op V.obj),
        (t : (commStructureSheafLift X).obj.obj (op V.obj)) * b =
          ((commStructureSheafLift X).obj.map f.hom.op).hom s := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) := affineEtale_appTop_etale f
  obtain ⟨s, b, hb⟩ := MeromorphicConstruction.regularDenominator_dvd_base
    (affineDescent_chart_finite_minimalPrimes U)
    (affineDescent_chart_weaklyAssociatedPrimes_subset_minimalPrimes hweak U)
    (affineMeromorphicDenominatorDown X V t)
  refine ⟨affineMeromorphicDenominatorUp X U s, ULift.up b, ?_⟩
  apply ULift.ext
  exact hb.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Transport an actual small-site fraction to chart-pullback sections, applying the specified inverse section comparison to the numerator. The quotient proof checks independence of representatives. -/
def affineMeromorphicFractionsDown (F : X.Modules) (U : affineEtaleSite X)
    (z : meromorphicSectionObj X F (op U.obj)) :
    LocalizedModule (nonZeroDivisors Γ(U.obj.left.left, ⊤))
      Γ(affineMeromorphicChartModule X F U, ⊤) :=
  LocalizedModule.liftOn z
    (fun a ↦ LocalizedModule.mk ((affineMeromorphicChartSectionsLinearEquiv X F U).symm a.1.down) (affineMeromorphicDenominatorDown X U a.2))
    (by
      rintro ⟨m, s⟩ ⟨n, t⟩ ⟨a, h⟩
      apply LocalizedModule.mk_eq.mpr
      refine ⟨affineMeromorphicDenominatorDown X U a, ?_⟩
      have hd := congrArg (fun w : (Modules.liftModule F).val.obj (op U.obj) ↦
        (show F.val.obj (op U.obj) from w.down)) h
      change a.1.down • t.1.down • m.down = a.1.down • s.1.down • n.down at hd
      simpa only [(affineMeromorphicChartSectionsLinearEquiv X F U).symm.map_smul, Submonoid.smul_def, affineMeromorphicDenominatorDown]
        using congrArg (affineMeromorphicChartSectionsLinearEquiv X F U).symm hd)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit reverse transport of fractions: apply the specified forward section comparison and lift numerator and denominator. -/
def affineMeromorphicFractionsUp (F : X.Modules) (U : affineEtaleSite X)
    (z : LocalizedModule (nonZeroDivisors Γ(U.obj.left.left, ⊤))
      Γ(affineMeromorphicChartModule X F U, ⊤)) : meromorphicSectionObj X F (op U.obj) :=
  LocalizedModule.liftOn z
    (fun a ↦ LocalizedModule.mk (M := (Modules.liftModule F).val.obj (op U.obj))
      (ULift.up (affineMeromorphicChartSectionsLinearEquiv X F U a.1)) (affineMeromorphicDenominatorUp X U a.2))
    (by
      rintro ⟨m, s⟩ ⟨n, t⟩ ⟨a, h⟩
      apply LocalizedModule.mk_eq.mpr
      refine ⟨affineMeromorphicDenominatorUp X U a, ?_⟩
      apply ULift.ext
      change a.1 • t.1 • affineMeromorphicChartSectionsLinearEquiv X F U m =
        a.1 • s.1 • affineMeromorphicChartSectionsLinearEquiv X F U n
      simpa only [Submonoid.smul_def, (affineMeromorphicChartSectionsLinearEquiv X F U).map_smul]
        using congrArg (affineMeromorphicChartSectionsLinearEquiv X F U) h)

set_option maxRecDepth 2048 in
/-- The forward fraction transport computes on its actual numerator and denominator. -/
theorem affineMeromorphicFractionsDown_mk (F : X.Modules) (U : affineEtaleSite X)
    (m : (Modules.liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj)) :
    affineMeromorphicFractionsDown X F U (LocalizedModule.mk m s) =
      LocalizedModule.mk ((affineMeromorphicChartSectionsLinearEquiv X F U).symm m.down) (affineMeromorphicDenominatorDown X U s) := rfl

set_option maxRecDepth 2048 in
/-- The reverse fraction transport computes on its actual numerator and denominator. -/
theorem affineMeromorphicFractionsUp_mk (F : X.Modules) (U : affineEtaleSite X)
    (m : Γ(affineMeromorphicChartModule X F U, ⊤))
    (s : nonZeroDivisors Γ(U.obj.left.left, ⊤)) :
    affineMeromorphicFractionsUp X F U (LocalizedModule.mk m s) =
      LocalizedModule.mk (M := (Modules.liftModule F).val.obj (op U.obj))
        (ULift.up (affineMeromorphicChartSectionsLinearEquiv X F U m)) (affineMeromorphicDenominatorUp X U s) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Explicit mutually inverse fraction transports. No inverse is selected from a surjectivity certificate. -/
def affineMeromorphicChartFractionsEquiv (F : X.Modules) (U : affineEtaleSite X) :
    meromorphicSectionObj X F (op U.obj) ≃
      LocalizedModule (nonZeroDivisors Γ(U.obj.left.left, ⊤))
        Γ(affineMeromorphicChartModule X F U, ⊤) where
  toFun := affineMeromorphicFractionsDown X F U
  invFun := affineMeromorphicFractionsUp X F U
  left_inv z := by
    induction z using LocalizedModule.induction_on with
    | h m s =>
      rw [affineMeromorphicFractionsDown_mk, affineMeromorphicFractionsUp_mk, LinearEquiv.apply_symm_apply]
      rfl
  right_inv z := by
    induction z using LocalizedModule.induction_on with
    | h m s =>
      rw [affineMeromorphicFractionsUp_mk, affineMeromorphicFractionsDown_mk, LinearEquiv.symm_apply_apply]
      rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every denominator avoiding the chosen chart prime acts invertibly on the ordinary module stalk, by affine localization of the structure ring. No quasi-coherence is needed. -/
theorem affineMeromorphicChartStalk_denominator_isUnit (F : X.Modules) (U : affineEtaleSite X)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (s : p.1.primeCompl) :
    IsUnit (algebraMap Γ(U.obj.left.left, ⊤)
      (Module.End Γ(U.obj.left.left, ⊤) (affineMeromorphicChartStalk X F U p)) s.1) := by
  let Y := U.obj.left.left
  let x := affineMeromorphicChartPoint X U p
  let A := Y.presheaf.stalk x
  let N := RingedSpace.stalkModuleCat (affineMeromorphicChartModule X F U) x
  letI : Algebra Γ(Y, ⊤) A := Y.presheaf.algebra_section_stalk
    ⟨x, (show x ∈ (⊤ : Y.Opens) from trivial)⟩
  letI : IsLocalization p.1.primeCompl A :=
    (isAffineOpen_top Y).isLocalization_stalk' ⟨p.1, p.2.isPrime⟩ trivial
  letI : Module Γ(Y, ⊤) N := Module.compHom N (algebraMap Γ(Y, ⊤) A)
  letI : IsScalarTower Γ(Y, ⊤) A N := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  change IsUnit (algebraMap Γ(Y, ⊤) (Module.End Γ(Y, ⊤) N) s.1)
  exact (isLocalizedModule_id p.1.primeCompl N A).map_units s

/-- Forward germ localization uses only invertibility of denominators in the ordinary local ring. -/
def affineMeromorphicChartGermLocalization (F : X.Modules) (U : affineEtaleSite X)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    LocalizedModule p.1.primeCompl Γ(affineMeromorphicChartModule X F U, ⊤) →ₗ[
      Γ(U.obj.left.left, ⊤)] affineMeromorphicChartStalk X F U p :=
  LocalizedModule.lift p.1.primeCompl
    (Scheme.Modules.sectionToStalk (affineMeromorphicChartModule X F U) ⊤
      (affineMeromorphicChartPoint X U p) trivial)
    (affineMeromorphicChartStalk_denominator_isUnit X F U p)

/-- A numerator with denominator one maps to its actual ordinary germ. -/
theorem affineMeromorphicChartGermLocalization_mk_one (F : X.Modules) (U : affineEtaleSite X)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    affineMeromorphicChartGermLocalization X F U p (LocalizedModule.mk m 1) =
      (affineMeromorphicChartModule X F U).presheaf.germ ⊤
        (affineMeromorphicChartPoint X U p) trivial m :=
  LocalizedModule.lift_mk_one _ _ _ m

/-- The forward germ-localization map satisfies the fraction equation in the actual module stalk. -/
theorem affineMeromorphicChartGermLocalization_mk (F : X.Modules) (U : affineEtaleSite X)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) (s : p.1.primeCompl) :
    s.1 • affineMeromorphicChartGermLocalization X F U p (LocalizedModule.mk m s) =
      (affineMeromorphicChartModule X F U).presheaf.germ ⊤
        (affineMeromorphicChartPoint X U p) trivial m := by
  rw [← (affineMeromorphicChartGermLocalization X F U p).map_smul, LocalizedModule.smul'_mk]
  change affineMeromorphicChartGermLocalization X F U p (LocalizedModule.mk (s • m) s) = _
  rw [LocalizedModule.mk_cancel, affineMeromorphicChartGermLocalization_mk_one]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Quasi-coherence makes the specified forward ordinary-germ localization bijective.
This is a property theorem; no inverse data is extracted from its certificate. -/
theorem affineMeromorphicChartGermLocalization_bijective (F : X.Modules) [F.IsQuasicoherent]
    (U : affineEtaleSite X) (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    Function.Bijective (affineMeromorphicChartGermLocalization X F U p) := by
  letI : (affineMeromorphicChartModule X F U).IsQuasicoherent :=
    Modules.pullbackToScheme.instIsQuasicoherent U.obj.hom F
  let f : Γ(affineMeromorphicChartModule X F U, ⊤) →ₗ[Γ(U.obj.left.left, ⊤)]
      affineMeromorphicChartStalk X F U p :=
    Scheme.Modules.sectionToStalk (affineMeromorphicChartModule X F U) ⊤
      (affineMeromorphicChartPoint X U p) trivial
  letI : IsLocalizedModule p.1.primeCompl f :=
    Scheme.Modules.isLocalizedModule_sectionToStalk
      (affineMeromorphicChartModule X F U) (isAffineOpen_top U.obj.left.left)
        ⟨p.1, p.2.isPrime⟩ trivial
  have h : (fun z ↦ affineMeromorphicChartGermLocalization X F U p z) =
      (fun z ↦ IsLocalizedModule.fromLocalizedModule p.1.primeCompl f z) := by
    funext z
    induction z using LocalizedModule.induction_on with
    | h m s =>
      have hinj : Function.Injective
          (fun z : affineMeromorphicChartStalk X F U p ↦ s.1 • z) :=
        ((Module.End.isUnit_iff _).mp
          (affineMeromorphicChartStalk_denominator_isUnit X F U p s)).injective
      apply hinj
      exact (affineMeromorphicChartGermLocalization_mk X F U p m s).trans
        (IsLocalizedModule.mk'_cancel' f m s).symm
  change Function.Bijective (fun z ↦ affineMeromorphicChartGermLocalization X F U p z)
  rw [h]
  exact IsLocalizedModule.fromLocalizedModule.bij p.1.primeCompl f

section AffineOrdinaryStalkMaps

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The ordinary germ localization equivalence. Its inverse is certified by the
proved bijectivity of the specified germ map, and requires quasi-coherence. -/
def affineMeromorphicChartGermLocalizationEquiv (F : X.Modules) [F.IsQuasicoherent]
    (U : affineEtaleSite X) (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    LocalizedModule p.1.primeCompl Γ(affineMeromorphicChartModule X F U, ⊤) ≃ₗ[
      Γ(U.obj.left.left, ⊤)] affineMeromorphicChartStalk X F U p :=
  LinearEquiv.ofBijective (affineMeromorphicChartGermLocalization X F U p)
    (affineMeromorphicChartGermLocalization_bijective X F U p)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The coefficient homomorphism is the actual scheme morphism of the affine charts. -/
def affineMeromorphicChartRingMap {V U : affineEtaleSite X} (f : V ⟶ U) :
    Γ(U.obj.left.left, ⊤) →+* Γ(V.obj.left.left, ⊤) :=
  f.hom.left.left.appTop.hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Restriction on chart sections, transported along the specified top-chart
identifications. It uses the actual small-site restriction of `F`. -/
def affineMeromorphicChartSectionMap (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U) :
    Γ(affineMeromorphicChartModule X F U, ⊤) →ₛₗ[affineMeromorphicChartRingMap X f]
      Γ(affineMeromorphicChartModule X F V, ⊤) where
  toFun m := (affineMeromorphicChartSectionsLinearEquiv X F V).symm
    (F.val.map f.hom.op (affineMeromorphicChartSectionsLinearEquiv X F U m))
  map_add' m n := by simp
  map_smul' r m := by
    change (affineMeromorphicChartSectionsLinearEquiv X F V).symm
      (F.val.map f.hom.op (affineMeromorphicChartSectionsLinearEquiv X F U (r • m))) = _
    rw [(affineMeromorphicChartSectionsLinearEquiv X F U).map_smul,
      F.val.map_smul]
    exact (affineMeromorphicChartSectionsLinearEquiv X F V).symm.map_smul _ _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- A prime above a prime gives the actual map between their denominator monoids. -/
def affineMeromorphicChartPrimeComplementMap {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1) :
    p.1.primeCompl →* q.1.primeCompl where
  toFun s := ⟨affineMeromorphicChartRingMap X f s.1, by
    change affineMeromorphicChartRingMap X f s.1 ∉ q.1
    have hs := s.2
    change s.1 ∉ p.1 at hs
    intro h
    exact hs ((congrArg (fun I : Ideal Γ(U.obj.left.left, ⊤) ↦ s.1 ∈ I) hpq).mpr h)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' s t := Subtype.ext (map_mul _ _ _)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Restriction between the ordinary affine localizations is given on fractions
by the actual restriction of the numerator and the actual coefficient map. -/
def affineMeromorphicChartLocalizedMap (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z : LocalizedModule p.1.primeCompl Γ(affineMeromorphicChartModule X F U, ⊤)) :
    LocalizedModule q.1.primeCompl Γ(affineMeromorphicChartModule X F V, ⊤) :=
  z.liftOn (fun a ↦ LocalizedModule.mk (affineMeromorphicChartSectionMap X F f a.1)
    (affineMeromorphicChartPrimeComplementMap X f p q hpq a.2)) (by
      rintro ⟨m, s⟩ ⟨n, t⟩ ⟨a, h⟩
      apply LocalizedModule.mk_eq.mpr
      refine ⟨affineMeromorphicChartPrimeComplementMap X f p q hpq a, ?_⟩
      change affineMeromorphicChartRingMap X f a.1 •
          affineMeromorphicChartRingMap X f t.1 • affineMeromorphicChartSectionMap X F f m =
        affineMeromorphicChartRingMap X f a.1 •
          affineMeromorphicChartRingMap X f s.1 • affineMeromorphicChartSectionMap X F f n
      simpa only [Submonoid.smul_def, (affineMeromorphicChartSectionMap X F f).map_smulₛₗ]
        using congrArg (affineMeromorphicChartSectionMap X F f) h)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
@[simp]
theorem affineMeromorphicChartLocalizedMap_mk (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) (s : p.1.primeCompl) :
    affineMeromorphicChartLocalizedMap X F f p q hpq (LocalizedModule.mk m s) =
      LocalizedModule.mk (affineMeromorphicChartSectionMap X F f m)
        (affineMeromorphicChartPrimeComplementMap X f p q hpq s) := rfl

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The ordinary stalk map induced by a chart morphism, constructed using the
universal affine localization description of the actual ordinary module stalks. -/
def affineMeromorphicChartStalkMap (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z : affineMeromorphicChartStalk X F U p) : affineMeromorphicChartStalk X F V q :=
  affineMeromorphicChartGermLocalization X F V q
    (affineMeromorphicChartLocalizedMap X F f p q hpq
      ((affineMeromorphicChartGermLocalizationEquiv X F U p).symm z))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- On localized ordinary germs the stalk map is the map induced by the actual
chart restriction, with no choice of a stalk isomorphism as an input. -/
@[simp]
theorem affineMeromorphicChartStalkMap_localization (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z : LocalizedModule p.1.primeCompl Γ(affineMeromorphicChartModule X F U, ⊤)) :
    affineMeromorphicChartStalkMap X F f p q hpq
        (affineMeromorphicChartGermLocalization X F U p z) =
      affineMeromorphicChartGermLocalization X F V q
        (affineMeromorphicChartLocalizedMap X F f p q hpq z) := by
  change affineMeromorphicChartGermLocalization X F V q
      (affineMeromorphicChartLocalizedMap X F f p q hpq
        ((affineMeromorphicChartGermLocalizationEquiv X F U p).symm
          ((affineMeromorphicChartGermLocalizationEquiv X F U p) z))) = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The fraction map respects the actual change of coefficient rings. -/
theorem affineMeromorphicChartLocalizedMap_smul (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (r : Γ(U.obj.left.left, ⊤))
    (z : LocalizedModule p.1.primeCompl Γ(affineMeromorphicChartModule X F U, ⊤)) :
    affineMeromorphicChartLocalizedMap X F f p q hpq (r • z) =
      affineMeromorphicChartRingMap X f r •
        affineMeromorphicChartLocalizedMap X F f p q hpq z := by
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rw [LocalizedModule.smul'_mk, affineMeromorphicChartLocalizedMap_mk,
      affineMeromorphicChartLocalizedMap_mk, LocalizedModule.smul'_mk,
      (affineMeromorphicChartSectionMap X F f).map_smulₛₗ]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Additivity of the actual fraction restriction. -/
theorem affineMeromorphicChartLocalizedMap_add (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z w : LocalizedModule p.1.primeCompl Γ(affineMeromorphicChartModule X F U, ⊤)) :
    affineMeromorphicChartLocalizedMap X F f p q hpq (z + w) =
      affineMeromorphicChartLocalizedMap X F f p q hpq z +
        affineMeromorphicChartLocalizedMap X F f p q hpq w := by
  induction z, w using LocalizedModule.induction_on₂ with
  | h m n s t =>
    rw [LocalizedModule.mk_add_mk, affineMeromorphicChartLocalizedMap_mk,
      affineMeromorphicChartLocalizedMap_mk, affineMeromorphicChartLocalizedMap_mk,
      LocalizedModule.mk_add_mk]
    simp only [map_add, Submonoid.smul_def,
      (affineMeromorphicChartSectionMap X F f).map_smulₛₗ]
    congr 1
    exact (affineMeromorphicChartPrimeComplementMap X f p q hpq).map_mul _ _

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Coefficient compatibility for the actual ordinary chart stalk map. -/
theorem affineMeromorphicChartStalkMap_smul (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (r : Γ(U.obj.left.left, ⊤)) (z : affineMeromorphicChartStalk X F U p) :
    affineMeromorphicChartStalkMap X F f p q hpq (r • z) =
      affineMeromorphicChartRingMap X f r •
        affineMeromorphicChartStalkMap X F f p q hpq z := by
  simp only [affineMeromorphicChartStalkMap, map_smul,
    affineMeromorphicChartLocalizedMap_smul]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The ordinary stalk transition as a semilinear map over the actual chart
coefficient homomorphism. -/
def affineMeromorphicChartStalkMapLinear (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1) :
    affineMeromorphicChartStalk X F U p →ₛₗ[affineMeromorphicChartRingMap X f]
      affineMeromorphicChartStalk X F V q where
  toFun := affineMeromorphicChartStalkMap X F f p q hpq
  map_add' z w := by
    simp only [affineMeromorphicChartStalkMap, map_add,
      affineMeromorphicChartLocalizedMap_add]
  map_smul' := affineMeromorphicChartStalkMap_smul X F f p q hpq

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The stalk map sends the ordinary germ of a global section to the ordinary
germ of its actual chart restriction. -/
theorem affineMeromorphicChartStalkMap_germ (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    affineMeromorphicChartStalkMap X F f p q hpq
        ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
          (affineMeromorphicChartPoint X U p) trivial m) =
      (affineMeromorphicChartModule X F V).presheaf.germ ⊤
        (affineMeromorphicChartPoint X V q) trivial
          (affineMeromorphicChartSectionMap X F f m) := by
  rw [← affineMeromorphicChartGermLocalization_mk_one,
    affineMeromorphicChartStalkMap_localization, affineMeromorphicChartLocalizedMap_mk,
    map_one, affineMeromorphicChartGermLocalization_mk_one]

section NativeStalkComparison

set_option maxRecDepth 2048

/-- The prime-contraction hypothesis identifies the actual image of the chart point. -/
theorem affineMeromorphicChartPoint_map {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1) :
    f.hom.left.left (affineMeromorphicChartPoint X V q) =
      affineMeromorphicChartPoint X U p := by
  have hp : (Spec.map f.hom.left.left.appTop) ⟨q.1, q.2.isPrime⟩ =
      (⟨p.1, p.2.isPrime⟩ : PrimeSpectrum Γ(U.obj.left.left, ⊤)) := by
    apply PrimeSpectrum.ext
    exact hpq.symm
  have hn := congrArg (fun k : Spec Γ(V.obj.left.left, ⊤) ⟶ U.obj.left.left ↦
    k ⟨q.1, q.2.isPrime⟩) (Scheme.isoSpec_inv_naturality f.hom.left.left)
  simpa only [Scheme.Hom.comp_apply, hp, affineMeromorphicChartPoint,
    IsAffineOpen.fromSpec_top] using hn.symm

/-- The unlifted coefficient maps compose in the direction of restriction. -/
theorem affineMeromorphicChartRingMap_comp {W V U : affineEtaleSite X}
    (g : W ⟶ V) (f : V ⟶ U) :
    affineMeromorphicChartRingMap X (g ≫ f) =
      (affineMeromorphicChartRingMap X g).comp (affineMeromorphicChartRingMap X f) := by
  change (g.hom.left.left ≫ f.hom.left.left).appTop.hom = _
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- Contraction through two chart arrows is contraction through their composite. -/
theorem affineMeromorphicChartPrime_comap_comp {W V U : affineEtaleSite X}
    (g : W ⟶ V) (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (r : minimalPrimes Γ(W.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (hqr : q.1 = Ideal.comap (affineMeromorphicChartRingMap X g) r.1) :
    p.1 = Ideal.comap (affineMeromorphicChartRingMap X (g ≫ f)) r.1 := by
  rw [hpq, hqr, Ideal.comap_comap, affineMeromorphicChartRingMap_comp]

/-- Contraction along an actual affine étale chart arrow preserves minimal primes.
Only flatness of the chart arrow is used, with no finiteness or weak-assassin hypothesis. -/
theorem affineMeromorphicChartPrime_comap_mem_minimalPrimes
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (q : minimalPrimes Γ(V.obj.left.left, ⊤)) :
    Ideal.comap (affineMeromorphicChartRingMap X f) q.1 ∈
      minimalPrimes Γ(U.obj.left.left, ⊤) := by
  letI := (affineMeromorphicChartRingMap X f).toAlgebra
  letI : Algebra.Etale Γ(U.obj.left.left, ⊤) Γ(V.obj.left.left, ⊤) :=
    affineEtale_appTop_etale f
  letI : q.1.IsPrime := q.2.isPrime
  refine ⟨⟨Ideal.IsPrime.comap _, bot_le⟩, ?_⟩
  intro p hp hle
  letI : p.IsPrime := hp.1
  letI : q.1.LiesOver (Ideal.comap (affineMeromorphicChartRingMap X f) q.1) := ⟨rfl⟩
  obtain ⟨Q, hQ, hprime, hover⟩ := Ideal.exists_ideal_le_liesOver_of_le q.1 hle
  have heq : Q = q.1 := hQ.antisymm (q.2.2 ⟨hprime, bot_le⟩ hQ)
  subst Q
  exact hover.over.ge

/-- The prime below a chart prime is its actual contraction, rather than a chosen index. -/
def affineMeromorphicChartPrimeMap {V U : affineEtaleSite X} (f : V ⟶ U)
    (q : minimalPrimes Γ(V.obj.left.left, ⊤)) :
    minimalPrimes Γ(U.obj.left.left, ⊤) :=
  ⟨Ideal.comap (affineMeromorphicChartRingMap X f) q.1,
    affineMeromorphicChartPrime_comap_mem_minimalPrimes X f q⟩

@[simp]
theorem affineMeromorphicChartPrimeMap_coe {V U : affineEtaleSite X} (f : V ⟶ U)
    (q : minimalPrimes Γ(V.obj.left.left, ⊤)) :
    (affineMeromorphicChartPrimeMap X f q).1 =
      Ideal.comap (affineMeromorphicChartRingMap X f) q.1 := rfl

/-- The canonical contractions compose along actual chart arrows. -/
theorem affineMeromorphicChartPrimeMap_comp {W V U : affineEtaleSite X}
    (g : W ⟶ V) (f : V ⟶ U) (q : minimalPrimes Γ(W.obj.left.left, ⊤)) :
    affineMeromorphicChartPrimeMap X (g ≫ f) q =
      affineMeromorphicChartPrimeMap X f (affineMeromorphicChartPrimeMap X g q) := by
  apply Subtype.ext
  simp only [affineMeromorphicChartPrimeMap_coe, affineMeromorphicChartRingMap_comp,
    Ideal.comap_comap]

/-- The specified chart-section identifications cancel on a composite restriction. -/
theorem affineMeromorphicChartSectionMap_comp (F : X.Modules)
    {W V U : affineEtaleSite X} (g : W ⟶ V) (f : V ⟶ U)
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    affineMeromorphicChartSectionMap X F (g ≫ f) m =
      affineMeromorphicChartSectionMap X F g (affineMeromorphicChartSectionMap X F f m) := by
  change (affineMeromorphicChartSectionsLinearEquiv X F W).symm
      (F.val.map (g ≫ f).hom.op (affineMeromorphicChartSectionsLinearEquiv X F U m)) =
    (affineMeromorphicChartSectionsLinearEquiv X F W).symm
      (F.val.map g.hom.op (affineMeromorphicChartSectionsLinearEquiv X F V
        ((affineMeromorphicChartSectionsLinearEquiv X F V).symm
          (F.val.map f.hom.op (affineMeromorphicChartSectionsLinearEquiv X F U m)))))
  rw [LinearEquiv.apply_symm_apply,
    show (g ≫ f).hom.op = f.hom.op ≫ g.hom.op from rfl, F.val.map_comp_apply]

/-- A semilinear map out of an ordinary quasicoherent chart stalk is determined by
the germs of global sections. The proof cancels the denominator in the target stalk;
global sections need not surject onto the source stalk. -/
theorem affineMeromorphicChartStalk_hom_ext (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    {a b : affineMeromorphicChartStalk X F U p →ₛₗ[affineMeromorphicChartRingMap X f]
      affineMeromorphicChartStalk X F V q}
    (h : ∀ m : Γ(affineMeromorphicChartModule X F U, ⊤),
      a ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
          (affineMeromorphicChartPoint X U p) trivial m) =
        b ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
          (affineMeromorphicChartPoint X U p) trivial m)) : a = b := by
  ext z
  obtain ⟨z, rfl⟩ := (affineMeromorphicChartGermLocalization_bijective X F U p).surjective z
  induction z using LocalizedModule.induction_on with
  | h m s =>
    let t := affineMeromorphicChartPrimeComplementMap X f p q hpq s
    have hinj : Function.Injective (fun w : affineMeromorphicChartStalk X F V q ↦
        t.1 • w) :=
      ((Module.End.isUnit_iff _).mp
        (affineMeromorphicChartStalk_denominator_isUnit X F V q t)).injective
    apply hinj
    change affineMeromorphicChartRingMap X f s.1 • a _ =
      affineMeromorphicChartRingMap X f s.1 • b _
    rw [← a.map_smulₛₗ, ← b.map_smulₛₗ, affineMeromorphicChartGermLocalization_mk]
    exact h m

/-- Localization uniqueness identifies any semilinear candidate with the fixed chart
stalk transition once its ordinary germ formula has been established. -/
theorem affineMeromorphicChartStalkMap_eq_of_germ (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (a : affineMeromorphicChartStalk X F U p →ₛₗ[affineMeromorphicChartRingMap X f]
      affineMeromorphicChartStalk X F V q)
    (h : ∀ m : Γ(affineMeromorphicChartModule X F U, ⊤),
      a ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
          (affineMeromorphicChartPoint X U p) trivial m) =
        (affineMeromorphicChartModule X F V).presheaf.germ ⊤
          (affineMeromorphicChartPoint X V q) trivial
          (affineMeromorphicChartSectionMap X F f m)) :
    affineMeromorphicChartStalkMapLinear X F f p q hpq = a := by
  apply affineMeromorphicChartStalk_hom_ext X F f p q hpq
  intro m
  exact (affineMeromorphicChartStalkMap_germ X F f p q hpq m).trans (h m).symm

/-- Successive restrictions of ordinary chart stalks agree with restriction along
the composite, with the actual contracted primes. -/
theorem affineMeromorphicChartStalkMap_comp (F : X.Modules) [F.IsQuasicoherent]
    {W V U : affineEtaleSite X} (g : W ⟶ V) (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (r : minimalPrimes Γ(W.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (hqr : q.1 = Ideal.comap (affineMeromorphicChartRingMap X g) r.1)
    (z : affineMeromorphicChartStalk X F U p) :
    affineMeromorphicChartStalkMap X F (g ≫ f) p r
        (affineMeromorphicChartPrime_comap_comp X g f p q r hpq hqr) z =
      affineMeromorphicChartStalkMap X F g q r hqr
        (affineMeromorphicChartStalkMap X F f p q hpq z) := by
  let a : affineMeromorphicChartStalk X F U p →ₛₗ[affineMeromorphicChartRingMap X (g ≫ f)]
      affineMeromorphicChartStalk X F W r :=
    { toFun := fun z ↦ affineMeromorphicChartStalkMap X F g q r hqr
        (affineMeromorphicChartStalkMap X F f p q hpq z)
      map_add' := by
        intro z w
        change (affineMeromorphicChartStalkMapLinear X F g q r hqr)
          ((affineMeromorphicChartStalkMapLinear X F f p q hpq) (z + w)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := by
        intro s z
        rw [affineMeromorphicChartStalkMap_smul, affineMeromorphicChartStalkMap_smul]
        rfl }
  have h := affineMeromorphicChartStalkMap_eq_of_germ X F (g ≫ f) p r
    (affineMeromorphicChartPrime_comap_comp X g f p q r hpq hqr) a (by
      intro m
      change affineMeromorphicChartStalkMap X F g q r hqr
        (affineMeromorphicChartStalkMap X F f p q hpq _) = _
      rw [affineMeromorphicChartStalkMap_germ, affineMeromorphicChartStalkMap_germ,
        affineMeromorphicChartSectionMap_comp])
  exact congrArg (fun k ↦ k z) h

/-- The specified forward chart comparison: the represented-scheme pullback mate,
followed by the algebraic-space pullback associator and the chart triangle.
Only forward morphisms are used. -/
def affineMeromorphicChartPullbackComparison (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U) :
    (Scheme.Modules.pullback f.hom.left.left).obj (affineMeromorphicChartModule X F U) ⟶
      affineMeromorphicChartModule X F V :=
  Modules.SchemeRestriction.pullbackComparison f.hom.left ((Modules.pullback U.obj.hom).obj F) ≫
    (Modules.restrictToScheme V.obj.left).map
      ((Modules.pullbackCompIso (ofOverMap f.hom.left) U.obj.hom).hom.app F) ≫
    (Modules.restrictToScheme V.obj.left).map
      (eqToHom (congrArg (fun a ↦ (Modules.pullback a).obj F) (smallEtaleSite.w f.hom)))

/-- The actual scheme pullback unit followed by the fixed forward chart comparison,
as a morphism into the scheme direct image. -/
def affineMeromorphicChartNativePushforwardMap (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U) :
    affineMeromorphicChartModule X F U ⟶
      (Scheme.Modules.pushforward f.hom.left.left).obj (affineMeromorphicChartModule X F V) :=
  (Scheme.Modules.pullbackPushforwardAdjunction f.hom.left.left).unit.app
      (affineMeromorphicChartModule X F U) ≫
    (Scheme.Modules.pushforward f.hom.left.left).map
      (affineMeromorphicChartPullbackComparison X F f)

/-- The ordinary RingedSpace stalk morphism induced by the specified scheme unit
and chart comparison. The source-point transport is the proved prime-contraction
identity, and the last map is the native stalk-of-direct-image map. -/
def affineMeromorphicChartNativeStalkMap (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1) :
    AddCommGrpCat.of (affineMeromorphicChartStalk X F U p) ⟶
      AddCommGrpCat.of (affineMeromorphicChartStalk X F V q) :=
  eqToHom (congrArg (fun x ↦ (affineMeromorphicChartModule X F U).presheaf.stalk x)
      (affineMeromorphicChartPoint_map X f p q hpq).symm) ≫
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat
      (f.hom.left.left (affineMeromorphicChartPoint X V q))).map
      (affineMeromorphicChartNativePushforwardMap X F f).mapPresheaf ≫
    TopCat.Presheaf.stalkPushforward AddCommGrpCat f.hom.left.left.base
      (affineMeromorphicChartModule X F V).presheaf (affineMeromorphicChartPoint X V q)

set_option maxHeartbeats 3200000 in
/-- The native stalk map computes on ordinary germs using the actual unit/comparison
section map. -/
theorem affineMeromorphicChartNativeStalkMap_germ (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    affineMeromorphicChartNativeStalkMap X F f p q hpq
        ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
          (affineMeromorphicChartPoint X U p) trivial m) =
      (affineMeromorphicChartModule X F V).presheaf.germ
        (f.hom.left.left ⁻¹ᵁ ⊤) (affineMeromorphicChartPoint X V q) trivial
        ((affineMeromorphicChartNativePushforwardMap X F f).app ⊤ m) := by
  let M := affineMeromorphicChartModule X F U
  let N := affineMeromorphicChartModule X F V
  let y := affineMeromorphicChartPoint X V q
  let η := affineMeromorphicChartNativePushforwardMap X F f
  have he : ∀ {x x' : U.obj.left.left} (h : x = x'),
      (eqToHom (congrArg (fun z ↦ M.presheaf.stalk z) h))
        (M.presheaf.germ ⊤ x trivial m) = M.presheaf.germ ⊤ x' trivial m := by
    intro x x' h
    cases h
    rfl
  change TopCat.Presheaf.stalkPushforward AddCommGrpCat f.hom.left.left.base N.presheaf y
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat (f.hom.left.left y)).map η.mapPresheaf
        ((eqToHom (congrArg (fun x ↦ M.presheaf.stalk x)
          (affineMeromorphicChartPoint_map X f p q hpq).symm))
          (M.presheaf.germ ⊤ (affineMeromorphicChartPoint X U p) trivial m))) = _
  rw [he (affineMeromorphicChartPoint_map X f p q hpq).symm]
  have hn := TopCat.Presheaf.stalkFunctor_map_germ_apply
    (F := M.presheaf) (G := ((Scheme.Modules.pushforward f.hom.left.left).obj N).presheaf)
    ⊤ (f.hom.left.left y) trivial η.mapPresheaf m
  exact (congrArg (fun w ↦ TopCat.Presheaf.stalkPushforward AddCommGrpCat
    f.hom.left.left.base N.presheaf y w) hn).trans
      (ConcreteCategory.congr_hom
        (TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat f.hom.left.left.base
          N.presheaf ⊤ y trivial) (η.app ⊤ m))

set_option maxHeartbeats 800000 in
/-- The native unit/comparison map respects the actual chart coefficient map.
This follows from the native stalk functor and the scheme structure-map germ law. -/
theorem affineMeromorphicChartNativeStalkMap_smul (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (r : Γ(U.obj.left.left, ⊤)) (z : affineMeromorphicChartStalk X F U p) :
    affineMeromorphicChartNativeStalkMap X F f p q hpq (r • z) =
      affineMeromorphicChartRingMap X f r •
        affineMeromorphicChartNativeStalkMap X F f p q hpq z := by
  let M := affineMeromorphicChartModule X F U
  let N := affineMeromorphicChartModule X F V
  let y := affineMeromorphicChartPoint X V q
  let η := affineMeromorphicChartNativePushforwardMap X F f
  -- Expose the existing local-ring action through the scheme-module abbreviation.
  letI (x : U.obj.left.left) : Module (U.obj.left.left.presheaf.stalk x)
      (M.presheaf.stalk x) := RingedSpace.moduleStalkModule M x
  have he : ∀ {x x' : U.obj.left.left} (h : x = x') (w : M.presheaf.stalk x),
      (eqToHom (congrArg (fun a ↦ M.presheaf.stalk a) h))
          ((U.obj.left.left.presheaf.germ ⊤ x trivial r) • w) =
        (U.obj.left.left.presheaf.germ ⊤ x' trivial r) •
          (eqToHom (congrArg (fun a ↦ M.presheaf.stalk a) h)) w := by
    intro x x' h w
    cases h
    rfl
  change TopCat.Presheaf.stalkPushforward AddCommGrpCat f.hom.left.left.base N.presheaf y
      ((RingedSpace.moduleStalkHom (f.hom.left.left y) η)
        ((eqToHom (congrArg (fun x ↦ M.presheaf.stalk x)
          (affineMeromorphicChartPoint_map X f p q hpq).symm))
          ((U.obj.left.left.presheaf.germ ⊤ (affineMeromorphicChartPoint X U p)
            trivial r) • (show M.presheaf.stalk (affineMeromorphicChartPoint X U p) from z)))) = _
  rw [he (affineMeromorphicChartPoint_map X f p q hpq).symm,
    (RingedSpace.moduleStalkHom (f.hom.left.left y) η).hom.map_smul]
  erw [Scheme.Modules.stalkPushforward_smul f.hom.left.left N y]
  rw [Scheme.Hom.germ_stalkMap_apply]
  rfl

/-- The specified native chart stalk map, bundled over the actual chart ring map. -/
def affineMeromorphicChartNativeStalkMapLinear (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1) :
    affineMeromorphicChartStalk X F U p →ₛₗ[affineMeromorphicChartRingMap X f]
      affineMeromorphicChartStalk X F V q where
  toFun := affineMeromorphicChartNativeStalkMap X F f p q hpq
  map_add' := (affineMeromorphicChartNativeStalkMap X F f p q hpq).hom.map_add
  map_smul' := affineMeromorphicChartNativeStalkMap_smul X F f p q hpq

set_option maxHeartbeats 800000 in
/-- Equality of the localization transition with the specified native map is equivalent
to equality on ordinary germs of global sections, by localization uniqueness. -/
theorem affineMeromorphicChartStalkMap_eq_native_iff (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1) :
    affineMeromorphicChartStalkMapLinear X F f p q hpq =
        affineMeromorphicChartNativeStalkMapLinear X F f p q hpq ↔
      ∀ m : Γ(affineMeromorphicChartModule X F U, ⊤),
        (affineMeromorphicChartModule X F V).presheaf.germ (f.hom.left.left ⁻¹ᵁ ⊤)
            (affineMeromorphicChartPoint X V q) trivial
            ((affineMeromorphicChartNativePushforwardMap X F f).app ⊤ m) =
          (affineMeromorphicChartModule X F V).presheaf.germ ⊤
            (affineMeromorphicChartPoint X V q) trivial
            (affineMeromorphicChartSectionMap X F f m) := by
  constructor
  · intro h m
    have hg := congrArg (fun k ↦ k ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
      (affineMeromorphicChartPoint X U p) trivial m)) h
    change affineMeromorphicChartStalkMap X F f p q hpq _ =
      affineMeromorphicChartNativeStalkMap X F f p q hpq _ at hg
    rw [affineMeromorphicChartStalkMap_germ, affineMeromorphicChartNativeStalkMap_germ] at hg
    exact hg.symm
  · intro h
    apply affineMeromorphicChartStalkMap_eq_of_germ X F f p q hpq
    intro m
    exact (affineMeromorphicChartNativeStalkMap_germ X F f p q hpq m).trans (h m)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse identity-chart evaluation is restriction along the actual
identity-chart identification. -/
theorem affineMeromorphicRestrictIdentityEvaluation_inv_apply (F : X.Modules) (U : smallEtaleSite X) (x : F.val.obj (op U)) :
    ((Modules.restrictIdentityEvaluation U).inv.app F).hom x =
      F.val.map (eqToHom (SmallEtaleModuleGlueing.identityChart_eq X U)).op x := by
  rcases U with ⟨⟨T, ⟨⟨⟩⟩, f⟩, hf⟩
  let A : {g : ofOver T ⟶ X // Etale g} → smallEtaleSite X :=
    fun g ↦ smallEtaleSite.mk g.val g.property
  let E : {g : ofOver T ⟶ X // Etale g} →
      ModuleCat ((structureSheaf X).obj.obj (op (smallEtaleSite.mk f hf))) :=
    fun g ↦ (SheafOfModules.evaluation (structureSheaf X) (op (A g))).obj F
  have he (a b : {g : ofOver T ⟶ X // Etale g}) (h : a = b)
      (z : F.val.obj (op (A b))) :
      (eqToHom (congrArg E h.symm)).hom z =
        F.val.map (eqToHom (congrArg A h)).op z := by
    cases h
    simp
  exact he ⟨𝟙 (ofOver T) ≫ f, (Category.id_comp f).symm ▸ hf⟩
    ⟨f, hf⟩ (Subtype.ext (Category.id_comp f)) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse pullback evaluation is the specified restriction/pullback comparison
after identity-chart transport. -/
theorem affineMeromorphicPullbackIdentityEvaluation_inv_apply (F : X.Modules)
    (U : smallEtaleSite X) (x : F.val.obj (op U)) :
    ((Modules.pullbackIdentityEvaluation U).inv.app F).hom x =
      ((((Modules.restrictFunctorIsoPullback U.hom).hom.app F).val.app
        (op (SmallEtaleGlueing.idObj U.left))).hom)
        (F.val.map (eqToHom (SmallEtaleModuleGlueing.identityChart_eq X U)).op x) := by
  change ((((Modules.restrictFunctorIsoPullback U.hom).hom.app F).val.app
    (op (SmallEtaleGlueing.idObj U.left))).hom)
      (((Modules.restrictIdentityEvaluation U).inv.app F).hom x) = _
  rw [affineMeromorphicRestrictIdentityEvaluation_inv_apply X F U x]

theorem affineMeromorphicChartNativePushforwardMap_sections_bridge (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    (affineMeromorphicChartSectionsLinearEquiv X F V)
        ((affineMeromorphicChartModule X F V).val.map
          (eqToHom (congrArg Opposite.op
            (show f.hom.left.left ⁻¹ᵁ (⊤ : U.obj.left.left.Opens) = ⊤ by
              ext x
              simp)))
          (Modules.SchemeRestriction.schemePushforwardSectionEquiv f.hom.left
            (affineMeromorphicChartModule X F V) ⊤
            ((affineMeromorphicChartNativePushforwardMap X F f).app ⊤ m))) =
      F.val.map f.hom.op
        (affineMeromorphicChartSectionsLinearEquiv X F U m) := by
  sorry

/-- The native chart map has the expected formula on sections.  The explicit
transport along the inverse image of `⊤` is retained in the statement. -/
theorem affineMeromorphicChartNativePushforwardMap_sections (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    (affineMeromorphicChartSectionsLinearEquiv X F V)
        ((affineMeromorphicChartModule X F V).val.map
          (eqToHom (congrArg Opposite.op
            (show f.hom.left.left ⁻¹ᵁ (⊤ : U.obj.left.left.Opens) = ⊤ by
              ext x
              simp)))
          (Modules.SchemeRestriction.schemePushforwardSectionEquiv f.hom.left
            (affineMeromorphicChartModule X F V) ⊤
            ((affineMeromorphicChartNativePushforwardMap X F f).app ⊤ m))) =
      F.val.map f.hom.op
        (affineMeromorphicChartSectionsLinearEquiv X F U m) := by
  exact affineMeromorphicChartNativePushforwardMap_sections_bridge X F f m

/-- The transported top-open section formula in germ form. -/
theorem affineMeromorphicChartNativeStalkMap_germ_top (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (m : Γ(affineMeromorphicChartModule X F U, ⊤)) :
    (affineMeromorphicChartModule X F V).presheaf.germ
        (f.hom.left.left ⁻¹ᵁ ⊤) (affineMeromorphicChartPoint X V q) trivial
        ((affineMeromorphicChartNativePushforwardMap X F f).app ⊤ m) =
      (affineMeromorphicChartModule X F V).presheaf.germ ⊤
        (affineMeromorphicChartPoint X V q) trivial
        (affineMeromorphicChartSectionMap X F f m) := by
  let htop : f.hom.left.left ⁻¹ᵁ (⊤ : U.obj.left.left.Opens) = ⊤ := by
    ext x
    simp
  let spre := Modules.SchemeRestriction.schemePushforwardSectionEquiv f.hom.left
    (affineMeromorphicChartModule X F V) ⊤
    ((affineMeromorphicChartNativePushforwardMap X F f).app ⊤ m)
  let s := (affineMeromorphicChartSectionsLinearEquiv X F V).symm
    (F.val.map f.hom.op (affineMeromorphicChartSectionsLinearEquiv X F U m))
  have hs : s = affineMeromorphicChartSectionMap X F f m := rfl
  have hres := (affineMeromorphicChartModule X F V).presheaf.germ_res_apply
    (eqToHom htop.symm) (affineMeromorphicChartPoint X V q) (by simp) spre
  have hsec := affineMeromorphicChartNativePushforwardMap_sections X F f m
  have htopsec :
      (affineMeromorphicChartModule X F V).val.map
          (eqToHom (congrArg Opposite.op htop))
          spre = s := by
    apply (affineMeromorphicChartSectionsLinearEquiv X F V).injective
    rw [show (affineMeromorphicChartSectionsLinearEquiv X F V) s =
        (F.val.map f.hom.op)
          (affineMeromorphicChartSectionsLinearEquiv X F U m) by
      exact (affineMeromorphicChartSectionsLinearEquiv X F V).apply_symm_apply _]
    exact hsec
  calc
    _ = affineMeromorphicChartNativeStalkMap X F f p q hpq
        ((affineMeromorphicChartModule X F U).presheaf.germ ⊤
          (affineMeromorphicChartPoint X U p) trivial m) :=
      (affineMeromorphicChartNativeStalkMap_germ X F f p q hpq m).symm
    _ = _ := by
      apply (affineMeromorphicChartNativeStalkMap_germ X F f p q hpq m).trans
      simpa only [spre, Modules.SchemeRestriction.schemePushforwardSectionEquiv_apply] using
        (hres.symm.trans
          ((congrArg (fun z ↦
              (affineMeromorphicChartModule X F V).presheaf.germ ⊤
                (affineMeromorphicChartPoint X V q) trivial z) htopsec).trans
            (congrArg (fun z ↦
              (affineMeromorphicChartModule X F V).presheaf.germ ⊤
                (affineMeromorphicChartPoint X V q) trivial z) hs)))

/-- The ordinary affine chart stalk map is the native stalk map. -/
theorem affineMeromorphicChartStalkMap_eq_native (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1) :
    affineMeromorphicChartStalkMapLinear X F f p q hpq =
      affineMeromorphicChartNativeStalkMapLinear X F f p q hpq := by
  apply (affineMeromorphicChartStalkMap_eq_native_iff X F f p q hpq).2
  intro m
  exact affineMeromorphicChartNativeStalkMap_germ_top X F f p q hpq m

/-- Native affine chart stalk maps compose along chart morphisms. -/
theorem affineMeromorphicChartNativeStalkMap_comp (F : X.Modules) [F.IsQuasicoherent]
    {W V U : affineEtaleSite X} (g : W ⟶ V) (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (r : minimalPrimes Γ(W.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (hqr : q.1 = Ideal.comap (affineMeromorphicChartRingMap X g) r.1)
    (z : affineMeromorphicChartStalk X F U p) :
    affineMeromorphicChartNativeStalkMap X F (g ≫ f) p r
        (affineMeromorphicChartPrime_comap_comp X g f p q r hpq hqr) z =
      affineMeromorphicChartNativeStalkMap X F g q r hqr
        (affineMeromorphicChartNativeStalkMap X F f p q hpq z) := by
  have hcomp := affineMeromorphicChartStalkMap_comp X F g f p q r hpq hqr z
  have hc := congrArg (fun k ↦ k z)
    (affineMeromorphicChartStalkMap_eq_native X F (g ≫ f) p r
      (affineMeromorphicChartPrime_comap_comp X g f p q r hpq hqr))
  have hg := congrArg (fun k ↦ k (affineMeromorphicChartStalkMap X F f p q hpq z))
    (affineMeromorphicChartStalkMap_eq_native X F g q r hqr)
  have hf := congrArg (fun k ↦ affineMeromorphicChartNativeStalkMap X F g q r hqr (k z))
    (affineMeromorphicChartStalkMap_eq_native X F f p q hpq)
  exact hc.symm.trans (hcomp.trans (hg.trans hf))

end NativeStalkComparison

end AffineOrdinaryStalkMaps

/-- The actual meromorphic presheaf section module, with scalars restricted along the canonical universe-lift map of the chart ring. -/
def affineMeromorphicSectionOverChartRing (F : X.Modules) (U : affineEtaleSite X) : ModuleCat Γ(U.obj.left.left, ⊤) :=
  (ModuleCat.restrictScalars (ULift.ringEquiv.symm.toRingHom :
    Γ(U.obj.left.left, ⊤) →+* (commStructureSheafLift X).obj.obj (op U.obj))).obj
      (ModuleCat.of ((commStructureSheafLift X).obj.obj (op U.obj))
        (meromorphicSectionObj X F (op U.obj)))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The explicit fraction transports form a linear equivalence over the original chart ring. Both inverse maps are given on fractions and descend to the localization quotient. -/
def affineMeromorphicChartFractionsLinearEquiv (F : X.Modules) (U : affineEtaleSite X) :
    affineMeromorphicSectionOverChartRing X F U ≃ₗ[Γ(U.obj.left.left, ⊤)]
      LocalizedModule (nonZeroDivisors Γ(U.obj.left.left, ⊤))
        Γ(affineMeromorphicChartModule X F U, ⊤) := by
  letI : Module Γ(U.obj.left.left, ⊤)
      (LocalizedModule ((regularStructureSections X).obj (op U.obj))
        ((Modules.liftModule F).val.obj (op U.obj))) :=
    (affineMeromorphicSectionOverChartRing X F U).isModule
  letI : Module ((commStructureSheafLift X).obj.obj (op U.obj))
      ((Modules.liftModule F).val.obj (op U.obj)) :=
    ((Modules.liftModule F).val.obj (op U.obj)).isModule
  exact { affineMeromorphicChartFractionsEquiv X F U with
    map_add' := by
      intro x y
      induction x, y using LocalizedModule.induction_on₂ with
      | h m n s t =>
        change affineMeromorphicFractionsDown X F U (LocalizedModule.mk m s + LocalizedModule.mk n t) =
          affineMeromorphicFractionsDown X F U (LocalizedModule.mk m s) + affineMeromorphicFractionsDown X F U (LocalizedModule.mk n t)
        rw [LocalizedModule.mk_add_mk, affineMeromorphicFractionsDown_mk, affineMeromorphicFractionsDown_mk, affineMeromorphicFractionsDown_mk,
          LocalizedModule.mk_add_mk]
        congr 1
        change (affineMeromorphicChartSectionsLinearEquiv X F U).symm (t.1.down • m.down + s.1.down • n.down) = _
        simp only [map_add, (affineMeromorphicChartSectionsLinearEquiv X F U).symm.map_smul, Submonoid.smul_def, affineMeromorphicDenominatorDown]
    map_smul' := by
      intro r z
      induction z using LocalizedModule.induction_on with
      | h m s =>
        have hsmul : (r • (LocalizedModule.mk m s : affineMeromorphicSectionOverChartRing X F U)) =
            LocalizedModule.mk ((ULift.up r :
              (commStructureSheafLift X).obj.obj (op U.obj)) • m) s :=
          LocalizedModule.smul'_mk
            (R₀ := (commStructureSheafLift X).obj.obj (op U.obj)) (ULift.up r :
            (commStructureSheafLift X).obj.obj (op U.obj)) m s
        change affineMeromorphicFractionsDown X F U (r • (LocalizedModule.mk m s : affineMeromorphicSectionOverChartRing X F U)) =
          r • affineMeromorphicFractionsDown X F U (LocalizedModule.mk m s)
        rw [hsmul, affineMeromorphicFractionsDown_mk, affineMeromorphicFractionsDown_mk, LocalizedModule.smul'_mk]
        congr 1
        change (affineMeromorphicChartSectionsLinearEquiv X F U).symm (r • m.down) = _
        exact (affineMeromorphicChartSectionsLinearEquiv X F U).symm.map_smul r m.down }

/-- The canonical linear map from actual small-site meromorphic presheaf sections to the product of ordinary stalks of the chart pullback at every chart generic point. The forward map uses only genuine germs and invertibility of local denominators. -/
def chartGenericModuleStalkComparison (F : X.Modules) (U : affineEtaleSite X) :
    affineMeromorphicSectionOverChartRing X F U →ₗ[Γ(U.obj.left.left, ⊤)]
      ∀ p : minimalPrimes Γ(U.obj.left.left, ⊤), affineMeromorphicChartStalk X F U p :=
  (LinearMap.pi (fun p ↦ (affineMeromorphicChartGermLocalization X F U p).comp (LinearMap.proj p))).comp
    ((Localization.MinimalPrimeLocalizations.moduleToPi Γ(U.obj.left.left, ⊤)
      Γ(affineMeromorphicChartModule X F U, ⊤)).comp (affineMeromorphicChartFractionsLinearEquiv X F U).toLinearMap)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- In every ordinary chart stalk, the image of m/s is characterized by the germ equation with the same numerator and denominator. -/
theorem chartGenericModuleStalkComparison_mk (F : X.Modules) (U : affineEtaleSite X)
    (m : (Modules.liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj))
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    s.1.down • chartGenericModuleStalkComparison X F U (LocalizedModule.mk m s) p =
      (affineMeromorphicChartModule X F U).presheaf.germ ⊤
        (affineMeromorphicChartPoint X U p) trivial ((affineMeromorphicChartSectionsLinearEquiv X F U).symm m.down) := by
  change s.1.down • affineMeromorphicChartGermLocalization X F U p
    (Localization.MinimalPrimeLocalizations.moduleToPi _ _
      (affineMeromorphicFractionsDown X F U (LocalizedModule.mk m s)) p) = _
  rw [affineMeromorphicFractionsDown_mk, Localization.MinimalPrimeLocalizations.moduleToPi_mk]
  exact affineMeromorphicChartGermLocalization_mk X F U p _
    ⟨s.1.down, Localization.MinimalPrimeLocalizations.regular_le_primeCompl _ p (affineMeromorphicDenominatorDown X U s).2⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Under the original finite-component and weak-assassin hypotheses, the specified map to all ordinary chart generic stalks is bijective for quasi-coherent input. -/
theorem chartGenericModuleStalkComparison_bijective [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) [F.IsQuasicoherent]
    (U : affineEtaleSite X) : Function.Bijective (chartGenericModuleStalkComparison X F U) := by
  letI := (affineDescent_chart_finite_minimalPrimes U).fintype
  have halg := Localization.MinimalPrimeLocalizations.moduleToPi_bijective
    Γ(U.obj.left.left, ⊤) Γ(affineMeromorphicChartModule X F U, ⊤)
    (affine_zeroDivisors_eq_iUnion_minimalPrimes U.obj.left.left
      (affineDescent_chart_weakAss_subset_genericPoints hweak U) ⊤
        (isAffineOpen_top U.obj.left.left))
  have hstalk := Function.Bijective.piMap
    (fun p ↦ affineMeromorphicChartGermLocalization_bijective X F U p)
  exact hstalk.comp (halg.comp (affineMeromorphicChartFractionsLinearEquiv X F U).bijective)


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Restricting an actual small-site fraction and then taking a generic stalk of
the target chart uses the actual restricted numerator and denominator. -/
theorem chartGenericModuleStalkComparison_restrict_mk (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (m : (liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj))
    (p : minimalPrimes Γ(V.obj.left.left, ⊤)) :
    (show Γ(V.obj.left.left, ⊤) from
      (((commStructureSheafLift X).obj.map f.hom.op).hom s.1).down) •
        chartGenericModuleStalkComparison X F V
          (meromorphicSectionRestrict X F f.hom.op (LocalizedModule.mk m s)) p =
      (affineMeromorphicChartModule X F V).presheaf.germ ⊤
        (affineMeromorphicChartPoint X V p) trivial
          ((affineMeromorphicChartSectionsLinearEquiv X F V).symm
            (show (liftModule F).val.obj (op V.obj) from
              (liftModule F).val.map f.hom.op m).down) := by
  rw [meromorphicSectionRestrict_mk]
  exact chartGenericModuleStalkComparison_mk X F V
    ((liftModule F).val.map f.hom.op m)
    ⟨((commStructureSheafLift X).obj.map f.hom.op).hom s.1,
      (regularStructureSections X).map f.hom.op s.2⟩ p

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- The comparison coordinate is the specified ordinary germ localization of
the same fraction, after removing the universe lift. -/
theorem chartGenericModuleStalkComparison_fraction (F : X.Modules) (U : affineEtaleSite X)
    (m : (liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj))
    (p : minimalPrimes Γ(U.obj.left.left, ⊤)) :
    chartGenericModuleStalkComparison X F U (LocalizedModule.mk m s) p =
      affineMeromorphicChartGermLocalization X F U p
        (LocalizedModule.mk ((affineMeromorphicChartSectionsLinearEquiv X F U).symm m.down)
          ⟨s.1.down, Localization.MinimalPrimeLocalizations.regular_le_primeCompl _ p
            (affineMeromorphicDenominatorDown X U s).2⟩) := by
  change affineMeromorphicChartGermLocalization X F U p
    (Localization.MinimalPrimeLocalizations.moduleToPi _ _
      (affineMeromorphicFractionsDown X F U (LocalizedModule.mk m s)) p) = _
  rw [affineMeromorphicFractionsDown_mk,
    Localization.MinimalPrimeLocalizations.moduleToPi_mk]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
/-- Naturality between two ordinary stalks along an actual chart morphism.
The source coordinate is at the prime below the chosen target prime. -/
theorem chartGenericModuleStalkComparison_naturality (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z : meromorphicSectionObj X F (op U.obj)) :
    chartGenericModuleStalkComparison X F V (meromorphicSectionRestrict X F f.hom.op z) q =
      affineMeromorphicChartStalkMap X F f p q hpq
        (chartGenericModuleStalkComparison X F U z p) := by
  induction z using LocalizedModule.induction_on with
  | h m s =>
    rw [meromorphicSectionRestrict_mk]
    dsimp only [meromorphicSectionRestrictRep]
    rw [chartGenericModuleStalkComparison_fraction,
      chartGenericModuleStalkComparison_fraction,
      affineMeromorphicChartStalkMap_localization, affineMeromorphicChartLocalizedMap_mk]
    congr 1
    congr 1
    · change (affineMeromorphicChartSectionsLinearEquiv X F V).symm
          ((liftModule F).val.map f.hom.op m).down =
        (affineMeromorphicChartSectionsLinearEquiv X F V).symm
          (F.val.map f.hom.op ((affineMeromorphicChartSectionsLinearEquiv X F U)
            ((affineMeromorphicChartSectionsLinearEquiv X F U).symm m.down)))
      rw [LinearEquiv.apply_symm_apply]
      rfl

/-- The sheafification unit of the objectwise localization of `𝒪_X` at regular sections is
locally injective. -/
instance localizationPresheaf_sheafificationRingMap_isLocallyInjective :
    Presheaf.IsLocallyInjective (smallEtaleTopology X)
      (sheafificationRingMap (smallEtaleTopology X)
        (regularStructureSections X).localizationPresheaf) :=
  by
    letI := (PullbackFactory.CoefficientSheafification.commRing
      (smallEtaleTopology X)).isRightAdjoint
    letI := PullbackFactory.CoefficientSheafification.commRingW (smallEtaleTopology X)
    have h := ((smallEtaleTopology X).W_toSheafify
      (regularStructureSections X).localizationPresheaf).isLocallyInjective
    exact ⟨h.equalizerSieve_mem⟩

/-- The sheafification unit of the objectwise localization of `𝒪_X` at regular sections is
locally surjective. -/
instance localizationPresheaf_sheafificationRingMap_isLocallySurjective :
    Presheaf.IsLocallySurjective (smallEtaleTopology X)
      (sheafificationRingMap (smallEtaleTopology X)
        (regularStructureSections X).localizationPresheaf) :=
  by
    letI := (PullbackFactory.CoefficientSheafification.commRing
      (smallEtaleTopology X)).isRightAdjoint
    letI := PullbackFactory.CoefficientSheafification.commRingW (smallEtaleTopology X)
    have h := ((smallEtaleTopology X).W_toSheafify
      (regularStructureSections X).localizationPresheaf).isLocallySurjective
    exact ⟨h.imageSieve_mem⟩

/-- For an `𝒪_X`-module sheaf `ℱ`, the sheaf of meromorphic sections `𝒦_X(ℱ)` is the
sheafification of `U ↦ 𝒮_X(U)⁻¹ ℱ(U)`, equivalently `ℱ ⊗_{𝒪_X} 𝒦_X`. -/
noncomputable def meromorphicSectionSheaf (F : X.Modules) :
    ringedSiteModuleCategory.{u + 1, u, u + 1, u + 1}
      (smallEtaleTopology X) (meromorphicFunctionSheaf X) :=
  (moduleSheafification (smallEtaleTopology X)
      (regularStructureSections X).localizationPresheaf).obj
    (meromorphicSectionPresheaf X F)

/-- `𝒦_X(ℱ)` is the module sheafification of `U ↦ 𝒮_X(U)⁻¹ ℱ(U)` along the
localization of `𝒪_X` at regular sections. -/
theorem meromorphicSectionSheaf_eq (F : X.Modules) :
    meromorphicSectionSheaf X F =
      (moduleSheafification (smallEtaleTopology X)
          (regularStructureSections X).localizationPresheaf).obj
        (meromorphicSectionPresheaf X F) :=
  rfl

/-- The specified module-sheafification unit, retaining its actual module structure. -/
def meromorphicSectionToSheafify (F : X.Modules) :
    meromorphicSectionPresheaf X F ⟶
      (PresheafOfModules.restrictScalars
        (sheafificationRingMap (smallEtaleTopology X)
          (regularStructureSections X).localizationPresheaf)).obj
        (meromorphicSectionSheaf X F).val :=
  (PresheafOfModules.sheafificationAdjunction
    (sheafificationRingMap (smallEtaleTopology X)
      (regularStructureSections X).localizationPresheaf)).unit.app
        (meromorphicSectionPresheaf X F)

/-- The affine component of the specified module-sheafification unit. -/
def affineMeromorphicSection_toSheafify (F : X.Modules) (U : affineEtaleSite X) :
    meromorphicSectionObj X F (op U.obj) ⟶
      (ModuleCat.restrictScalars
        ((sheafificationRingMap (smallEtaleTopology X)
          (regularStructureSections X).localizationPresheaf).app (op U.obj)).hom).obj
        ((meromorphicSectionSheaf X F).val.obj (op U.obj)) :=
  (meromorphicSectionToSheafify X F).app (op U.obj)

/-- Forgetting scalars gives precisely the additive sheafification unit. -/
@[simp]
theorem meromorphicSectionToSheafify_apply (F : X.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (z : meromorphicSectionObj X F U) :
    (meromorphicSectionToSheafify X F).app U z =
      (CategoryTheory.toSheafify (smallEtaleTopology X)
        (meromorphicSectionPresheaf X F).presheaf).app U z := rfl

/-- The actual module-sheafification unit commutes with restriction on the small étale site. -/
theorem meromorphicSectionToSheafify_restrict (F : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) (z : meromorphicSectionObj X F U) :
    (meromorphicSectionSheaf X F).val.map i
        ((meromorphicSectionToSheafify X F).app U z) =
      (meromorphicSectionToSheafify X F).app V (meromorphicSectionRestrict X F i z) :=
  (PresheafOfModules.naturality_apply (meromorphicSectionToSheafify X F) i z).symm

/-- On fractions this naturality square uses the representative-wise restriction formula. -/
theorem meromorphicSectionToSheafify_restrict_mk (F : X.Modules)
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V)
    (m : (liftModule F).val.obj U) (s : (regularStructureSections X).obj U) :
    (meromorphicSectionSheaf X F).val.map i
        ((meromorphicSectionToSheafify X F).app U (LocalizedModule.mk m s)) =
      (meromorphicSectionToSheafify X F).app V
        (meromorphicSectionRestrictRep X F i (m, s)) := by
  rw [meromorphicSectionToSheafify_restrict, meromorphicSectionRestrict_mk]


section AffineModuleDescent

open CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite affine covering restrictions jointly detect zero in the localized module. The proof uses a common base denominator and the original module-sheaf separatedness. -/
theorem affineMeromorphicSection_zero_of_restrict_zero_finite
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers)
    (x : meromorphicSectionObj X F (op U.obj))
    (hx : ∀ i, meromorphicSectionRestrict X F (f i).hom.op x = 0) : x = 0 := by
  classical
  induction x using LocalizedModule.induction_on with
  | h m s =>
    have hi (i : Fin n) : ∃ a : (regularStructureSections X).obj (op U.obj),
        ((commStructureSheafLift X).obj.map (f i).hom.op).hom a •
          (show (liftModule F).val.obj (op (V i).obj) from
            (liftModule F).val.map (f i).hom.op m) = 0 := by
      have hz := hx i
      rw [meromorphicSectionRestrict_mk] at hz
      have hz' : LocalizedModule.mk
          ((liftModule F).val.map (f i).hom.op m)
          (⟨((commStructureSheafLift X).obj.map (f i).hom.op).hom s,
            (regularStructureSections X).map (f i).hom.op s.property⟩ :
              (regularStructureSections X).obj (op (V i).obj)) =
          LocalizedModule.mk (0 : (liftModule F).val.obj (op (V i).obj)) 1 := by
        simpa only [meromorphicSectionRestrictRep, LocalizedModule.zero_mk] using hz
      obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp hz'
      have ht0 : (t : (commStructureSheafLift X).obj.obj (op (V i).obj)) •
          (show (liftModule F).val.obj (op (V i).obj) from
            (liftModule F).val.map (f i).hom.op m) = 0 := by
        simpa only [one_smul, smul_zero, Submonoid.smul_def] using ht
      obtain ⟨a, b, hab⟩ := affineMeromorphicDenominator_dvd_base X hweak (f i) t
      refine ⟨a, ?_⟩
      rw [← hab, mul_smul, smul_comm, ht0, smul_zero]
    choose a ha using hi
    let t : (regularStructureSections X).obj (op U.obj) := ∏ i, a i
    have hd (i : Fin n) : (a i : (commStructureSheafLift X).obj.obj (op U.obj)) ∣
        (t : (commStructureSheafLift X).obj.obj (op U.obj)) := by
      exact map_dvd (Submonoid.subtype _) (Finset.dvd_prod_of_mem a (Finset.mem_univ i))
    let Q : Sheaf (affineEtaleTopology X) AddCommGrpCat.{u + 1} :=
      ((affineEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (affineEtaleTopology X) (smallEtaleTopology X)).obj
          ⟨(liftModule F).val.presheaf, (liftModule F).isSheaf⟩
    have hQ : Presieve.IsSheaf (affineEtaleTopology X) (Q.obj ⋙ forget AddCommGrpCat) := by
      apply (isSheaf_iff_isSheaf_of_type _ _).mp
      exact Presheaf.isSheaf_comp_of_isSheaf _ Q.obj (forget AddCommGrpCat) Q.property
    have hcover := affineEtaleSite.finiteFamily_mem_topology V f
      (fun i ↦ affineEtale_chartMap_etale (f i)) hc
    have hsep := ((Presieve.isSheafFor_iff_generate _).mpr (hQ _ hcover)).isSeparatedFor
    have htm : (t : (commStructureSheafLift X).obj.obj (op U.obj)) • m = 0 := by
      change (show (Q.obj ⋙ forget AddCommGrpCat).obj (op U) from
        (t : (commStructureSheafLift X).obj.obj (op U.obj)) • m) = 0
      apply hsep.ext
      intro W g hg
      cases hg with
      | mk i =>
        change (liftModule F).val.map (f i).hom.op
            ((t : (commStructureSheafLift X).obj.obj (op U.obj)) • m) =
          (liftModule F).val.map (f i).hom.op 0
        rw [(liftModule F).val.map_smul, map_zero]
        change ((commStructureSheafLift X).obj.map (f i).hom.op).hom
            (t : (commStructureSheafLift X).obj.obj (op U.obj)) •
          (show (liftModule F).val.obj (op (V i).obj) from
            (liftModule F).val.map (f i).hom.op m) = 0
        obtain ⟨b, hb⟩ := hd i
        rw [hb, map_mul, mul_smul, smul_comm, ha i, smul_zero]
    have hz : LocalizedModule.mk m s =
        LocalizedModule.mk (0 : (liftModule F).val.obj (op U.obj)) 1 :=
      LocalizedModule.mk_eq.mpr ⟨t, by simpa only [one_smul, smul_zero, Submonoid.smul_def] using htm⟩
    simpa only [LocalizedModule.zero_mk] using hz

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified module-sheafification unit is injective on affine charts. -/
theorem affineMeromorphicSection_toSheafify_injective
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X) : Function.Injective (affineMeromorphicSection_toSheafify X F U) := by
  have hz : ∀ z, affineMeromorphicSection_toSheafify X F U z = 0 → z = 0 := by
    intro z h
    let J := smallEtaleTopology X
    let P := (meromorphicSectionPresheaf X F).presheaf
    let R : Sieve U.obj := Presheaf.equalizerSieve (F := P) z 0
    have h' : (toSheafify J P).app (op U.obj) z = (toSheafify J P).app (op U.obj) 0 := by
      change affineMeromorphicSection_toSheafify X F U z =
        affineMeromorphicSection_toSheafify X F U 0
      simpa only [map_zero] using h
    have hR : R ∈ J U.obj := Presheaf.equalizerSieve_mem J (toSheafify J P) z 0 h'
    have hRa : R.functorPullback (affineEtaleInclusion X) ∈ affineEtaleTopology X U :=
      (affineEtaleInclusion X).cover_lift (affineEtaleTopology X) J hR
    obtain ⟨n, V, f, he, hc, hf⟩ :=
      AffineLocalizationDescent.affineEtaleTopology_finite_refinement hRa
    apply affineMeromorphicSection_zero_of_restrict_zero_finite X hweak F V f hc z
    intro i
    have hi := hf i
    change meromorphicSectionRestrict X F (f i).hom.op z =
      meromorphicSectionRestrict X F (f i).hom.op 0 at hi
    simpa only [map_zero] using hi
  intro x y hxy
  apply sub_eq_zero.mp
  apply hz
  rw [map_sub, hxy, sub_self]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The existing affine overlap cone is a pullback. Its lift is the actual scheme pullback lift, with the given chart triangle. -/
def affineMeromorphicOverlapIsLimit {V W U : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ U) :
    IsLimit (AffineLocalizationDescent.overlapCone f g) := by
  let c := AffineLocalizationDescent.overlapCone f g
  refine PullbackCone.IsLimit.mk c.condition (fun d ↦ ?_) ?_ ?_ ?_
  · let l := pullback.lift d.fst.hom.left.left d.snd.hom.left.left
      (congrArg (fun k ↦ k.hom.left.left) d.condition)
    let a : d.pt.obj.left ⟶ c.pt.obj.left := Over.homMk l (by
      change l ≫ (pullback.fst f.hom.left.left g.hom.left.left ≫ V.obj.left.hom) = d.pt.obj.left.hom
      rw [← Category.assoc, pullback.lift_fst]
      exact d.fst.hom.left.w)
    exact ObjectProperty.homMk (MorphismProperty.CostructuredArrow.homMk a trivial (by
      change yoneda.map a ≫ (yoneda.map c.fst.hom.left ≫ V.obj.hom) = d.pt.obj.hom
      rw [← Category.assoc, ← yoneda.map_comp]
      have ha : a ≫ c.fst.hom.left = d.fst.hom.left := by
        apply Over.OverMorphism.ext
        exact pullback.lift_fst _ _ _
      rw [ha]
      exact d.fst.hom.w))
  · intro d
    apply ObjectProperty.hom_ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _
  · intro d
    apply ObjectProperty.hom_ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_snd _ _ _
  · intro d m h₁ h₂
    apply ObjectProperty.hom_ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (congrArg (fun k ↦ k.hom.left.left) h₁).trans
        (pullback.lift_fst (f := f.hom.left.left) (g := g.hom.left.left)
          d.fst.hom.left.left d.snd.hom.left.left
          (congrArg (fun k ↦ k.hom.left.left) d.condition)).symm
    · exact (congrArg (fun k ↦ k.hom.left.left) h₂).trans
        (pullback.lift_snd (f := f.hom.left.left) (g := g.hom.left.left)
          d.fst.hom.left.left d.snd.hom.left.left
          (congrArg (fun k ↦ k.hom.left.left) d.condition)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Each localized section over a chart can be written with a denominator restricted from its base chart. -/
theorem affineMeromorphicSection_baseDenominator
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (x : meromorphicSectionObj X F (op V.obj)) :
    ∃ s : (regularStructureSections X).obj (op U.obj),
      ∃ m : (liftModule F).val.obj (op V.obj),
        LocalizedModule.mk m
          (⟨((commStructureSheafLift X).obj.map f.hom.op).hom s,
            (regularStructureSections X).map f.hom.op s.property⟩ :
              (regularStructureSections X).obj (op V.obj)) = x := by
  induction x using LocalizedModule.induction_on with
  | h m t =>
    obtain ⟨s, b, hsb⟩ := affineMeromorphicDenominator_dvd_base X hweak f t
    refine ⟨s, b • m, LocalizedModule.mk_eq.mpr ⟨1, ?_⟩⟩
    simpa only [one_smul, Submonoid.smul_def, ← mul_smul, hsb]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finite family of localized sections admits one denominator on the common base chart. -/
theorem affineMeromorphicSection_commonDenominator_finite
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (x : ∀ i, meromorphicSectionObj X F (op (V i).obj)) :
    ∃ s : (regularStructureSections X).obj (op U.obj),
      ∃ m : ∀ i, (liftModule F).val.obj (op (V i).obj), ∀ i,
        LocalizedModule.mk (m i)
          (⟨((commStructureSheafLift X).obj.map (f i).hom.op).hom s,
            (regularStructureSections X).map (f i).hom.op s.property⟩ :
              (regularStructureSections X).obj (op (V i).obj)) = x i := by
  classical
  choose a m hm using (fun i ↦ affineMeromorphicSection_baseDenominator X hweak F (f i) (x i))
  let s : (regularStructureSections X).obj (op U.obj) := ∏ i, a i
  have hd (i : Fin n) : (a i : (commStructureSheafLift X).obj.obj (op U.obj)) ∣
      (s : (commStructureSheafLift X).obj.obj (op U.obj)) :=
    map_dvd (Submonoid.subtype _) (Finset.dvd_prod_of_mem a (Finset.mem_univ i))
  choose b hb using hd
  refine ⟨s, fun i ↦ ((commStructureSheafLift X).obj.map (f i).hom.op).hom (b i) • m i, ?_⟩
  intro i
  rw [← hm i]
  apply LocalizedModule.mk_eq.mpr
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, ← mul_smul, ← map_mul, ← hb i]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equality of fractions with a common denominator is cleared by a regular scalar restricted from the base. -/
theorem affineMeromorphicSection_numerators_eq_after_base_smul
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (m n : (liftModule F).val.obj (op V.obj))
    (s : (regularStructureSections X).obj (op V.obj))
    (h : LocalizedModule.mk m s = LocalizedModule.mk n s) :
    ∃ a : (regularStructureSections X).obj (op U.obj),
      ((commStructureSheafLift X).obj.map f.hom.op).hom a • m =
        ((commStructureSheafLift X).obj.map f.hom.op).hom a • n := by
  obtain ⟨t, ht⟩ := LocalizedModule.mk_eq.mp h
  obtain ⟨a, b, hab⟩ := affineMeromorphicDenominator_dvd_base X hweak f (t * s)
  refine ⟨a, ?_⟩
  have ht' : ((t * s : (regularStructureSections X).obj (op V.obj)) :
      (commStructureSheafLift X).obj.obj (op V.obj)) • m =
      ((t * s : (regularStructureSections X).obj (op V.obj)) :
        (commStructureSheafLift X).obj.obj (op V.obj)) • n := by
    simpa only [Submonoid.coe_mul, mul_smul, Submonoid.smul_def] using ht
  rw [← hab, mul_smul, mul_smul, smul_comm _ b m, smul_comm _ b n, ht']

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Compatible localized module sections glue uniquely on every finite affine étale covering. No quasi-coherence or finite-generation condition is needed. -/
theorem affineMeromorphicSection_finite_glue
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers)
    (x : ∀ i, meromorphicSectionObj X F (op (V i).obj))
    (hx : ∀ (i j : Fin n) (W : affineEtaleSite X) (a : W ⟶ V i) (b : W ⟶ V j),
      a ≫ f i = b ≫ f j →
      meromorphicSectionRestrict X F a.hom.op (x i) =
        meromorphicSectionRestrict X F b.hom.op (x j)) :
    ∃! z : meromorphicSectionObj X F (op U.obj),
      ∀ i, meromorphicSectionRestrict X F (f i).hom.op z = x i := by
  classical
  let R := (commStructureSheafLift X).obj
  let M := (liftModule F).val
  have rcomp {A B C : affineEtaleSite X} (a : B ⟶ A) (b : C ⟶ B)
      (r : R.obj (op A.obj)) :
      (R.map b.hom.op).hom ((R.map a.hom.op).hom r) =
        (R.map (b ≫ a).hom.op).hom r := by
    have h := congrArg (fun k : R.obj (op A.obj) ⟶ R.obj (op C.obj) ↦ k.hom r)
      (R.map_comp a.hom.op b.hom.op)
    change (R.map (b ≫ a).hom.op).hom r =
      (R.map b.hom.op).hom ((R.map a.hom.op).hom r) at h
    exact h.symm
  obtain ⟨r, m, hm⟩ := affineMeromorphicSection_commonDenominator_finite X hweak F V f x
  let C (i j : Fin n) := AffineLocalizationDescent.overlapCone (f i) (f j)
  have heq (i j : Fin n) :
      ∃ a : (regularStructureSections X).obj (op U.obj),
        (R.map ((C i j).fst ≫ f i).hom.op).hom a •
            (show M.obj (op (C i j).pt.obj) from M.map (C i j).fst.hom.op (m i)) =
          (R.map ((C i j).fst ≫ f i).hom.op).hom a •
            (show M.obj (op (C i j).pt.obj) from M.map (C i j).snd.hom.op (m j)) := by
    let si : (regularStructureSections X).obj (op (V i).obj) :=
      ⟨(R.map (f i).hom.op).hom r, (regularStructureSections X).map (f i).hom.op r.property⟩
    let sj : (regularStructureSections X).obj (op (V j).obj) :=
      ⟨(R.map (f j).hom.op).hom r, (regularStructureSections X).map (f j).hom.op r.property⟩
    let ti : (regularStructureSections X).obj (op (C i j).pt.obj) :=
      ⟨(R.map (C i j).fst.hom.op).hom si,
        (regularStructureSections X).map (C i j).fst.hom.op si.property⟩
    let tj : (regularStructureSections X).obj (op (C i j).pt.obj) :=
      ⟨(R.map (C i j).snd.hom.op).hom sj,
        (regularStructureSections X).map (C i j).snd.hom.op sj.property⟩
    have ht : ti = tj := by
      apply Subtype.ext
      change (R.map (C i j).fst.hom.op).hom ((R.map (f i).hom.op).hom r) =
        (R.map (C i j).snd.hom.op).hom ((R.map (f j).hom.op).hom r)
      rw [rcomp, rcomp, (C i j).condition]
    have hh := hx i j (C i j).pt (C i j).fst (C i j).snd (C i j).condition
    rw [← hm i, ← hm j, meromorphicSectionRestrict_mk, meromorphicSectionRestrict_mk] at hh
    change LocalizedModule.mk (M.map (C i j).fst.hom.op (m i)) ti =
      LocalizedModule.mk (M.map (C i j).snd.hom.op (m j)) tj at hh
    rw [← ht] at hh
    exact affineMeromorphicSection_numerators_eq_after_base_smul X hweak F
      ((C i j).fst ≫ f i) _ _ ti hh
  choose a ha using (fun k : Fin n × Fin n ↦ heq k.1 k.2)
  let t : (regularStructureSections X).obj (op U.obj) := ∏ k : Fin n × Fin n, a k
  have hd (k : Fin n × Fin n) : (a k : R.obj (op U.obj)) ∣ (t : R.obj (op U.obj)) :=
    map_dvd (Submonoid.subtype _) (Finset.dvd_prod_of_mem a (Finset.mem_univ k))
  let m' (i : Fin n) : M.obj (op (V i).obj) := (R.map (f i).hom.op).hom t • m i
  have hover (i j : Fin n) : M.map (C i j).fst.hom.op (m' i) =
      M.map (C i j).snd.hom.op (m' j) := by
    change M.map (C i j).fst.hom.op ((R.map (f i).hom.op).hom t • m i) =
      M.map (C i j).snd.hom.op ((R.map (f j).hom.op).hom t • m j)
    rw [M.map_smul, M.map_smul]
    change (R.map (C i j).fst.hom.op).hom ((R.map (f i).hom.op).hom t) •
        (show M.obj (op (C i j).pt.obj) from M.map (C i j).fst.hom.op (m i)) =
      (R.map (C i j).snd.hom.op).hom ((R.map (f j).hom.op).hom t) •
        (show M.obj (op (C i j).pt.obj) from M.map (C i j).snd.hom.op (m j))
    rw [rcomp, rcomp, ← (C i j).condition]
    obtain ⟨b, hb⟩ := hd (i, j)
    rw [hb, map_mul, mul_smul, mul_smul,
      smul_comm _ _ (show M.obj (op (C i j).pt.obj) from M.map (C i j).fst.hom.op (m i)),
      smul_comm _ _ (show M.obj (op (C i j).pt.obj) from M.map (C i j).snd.hom.op (m j)),
      ha (i, j)]
  have hcompat (i j : Fin n) (W : affineEtaleSite X) (b : W ⟶ V i) (c : W ⟶ V j)
      (hbc : b ≫ f i = c ≫ f j) : M.map b.hom.op (m' i) = M.map c.hom.op (m' j) := by
    let hc := affineMeromorphicOverlapIsLimit X (f i) (f j)
    let l := PullbackCone.IsLimit.lift hc b c hbc
    have hl₁ : l ≫ (C i j).fst = b := PullbackCone.IsLimit.lift_fst hc b c hbc
    have hl₂ : l ≫ (C i j).snd = c := PullbackCone.IsLimit.lift_snd hc b c hbc
    have hh := congrArg (fun z : M.obj (op (C i j).pt.obj) ↦ M.map l.hom.op z) (hover i j)
    rw [← M.map_comp_apply, ← M.map_comp_apply] at hh
    change M.map (l ≫ (C i j).fst).hom.op (m' i) =
      M.map (l ≫ (C i j).snd).hom.op (m' j) at hh
    have hl₁' := congrArg (fun k ↦ k.hom) hl₁
    have hl₂' := congrArg (fun k ↦ k.hom) hl₂
    rw [hl₁', hl₂'] at hh
    exact hh
  let Q : Sheaf (affineEtaleTopology X) AddCommGrpCat.{u + 1} :=
    ((affineEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (affineEtaleTopology X) (smallEtaleTopology X)).obj ⟨M.presheaf, (liftModule F).isSheaf⟩
  have hQ : Presieve.IsSheaf (affineEtaleTopology X) (Q.obj ⋙ forget AddCommGrpCat) := by
    apply (isSheaf_iff_isSheaf_of_type _ _).mp
    exact Presheaf.isSheaf_comp_of_isSheaf _ Q.obj (forget AddCommGrpCat) Q.property
  have hcover := affineEtaleSite.finiteFamily_mem_topology V f
    (fun i ↦ affineEtale_chartMap_etale (f i)) hc
  have hfor := (Presieve.isSheafFor_iff_generate _).mpr (hQ _ hcover)
  rw [Presieve.isSheafFor_arrows_iff] at hfor
  obtain ⟨m₀, hm₀, _⟩ := hfor m' hcompat
  let z : meromorphicSectionObj X F (op U.obj) := LocalizedModule.mk m₀ (t * r)
  have hz (i : Fin n) : meromorphicSectionRestrict X F (f i).hom.op z = x i := by
    change meromorphicSectionRestrict X F (f i).hom.op (LocalizedModule.mk m₀ (t * r)) = x i
    rw [meromorphicSectionRestrict_mk]
    change LocalizedModule.mk (M.map (f i).hom.op m₀)
      (⟨(R.map (f i).hom.op).hom (t * r),
        (regularStructureSections X).map (f i).hom.op (t * r).property⟩ :
          (regularStructureSections X).obj (op (V i).obj)) = x i
    have hg := hm₀ i
    change M.map (f i).hom.op m₀ = m' i at hg
    rw [hg, ← hm i]
    let ti : (regularStructureSections X).obj (op (V i).obj) :=
      ⟨(R.map (f i).hom.op).hom t, (regularStructureSections X).map (f i).hom.op t.property⟩
    let ri : (regularStructureSections X).obj (op (V i).obj) :=
      ⟨(R.map (f i).hom.op).hom r, (regularStructureSections X).map (f i).hom.op r.property⟩
    have hden : (⟨(R.map (f i).hom.op).hom (t * r),
        (regularStructureSections X).map (f i).hom.op (t * r).property⟩ :
          (regularStructureSections X).obj (op (V i).obj)) = ti * ri :=
      Subtype.ext (map_mul (R.map (f i).hom.op).hom
        (t : R.obj (op U.obj)) (r : R.obj (op U.obj)))
    rw [hden]
    exact LocalizedModule.mk_cancel_common_left ti ri (m i)
  refine ⟨z, hz, ?_⟩
  intro y hy
  apply sub_eq_zero.mp
  apply affineMeromorphicSection_zero_of_restrict_zero_finite X hweak F V f hc
  intro i
  rw [map_sub, hy i, hz i, sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- Localized module sections satisfy the sheaf condition for finite affine covering families. -/
theorem affineMeromorphicSection_finiteFamily_isSheafFor
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers) :
    Presieve.IsSheafFor
      ((affineEtaleInclusion X).op ⋙ (meromorphicSectionPresheaf X F).presheaf ⋙
        forget AddCommGrpCat.{u + 1}) (Presieve.ofArrows V f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact affineMeromorphicSection_finite_glue X hweak F V f hc x hx

/-- Localized module sections are separated for every affine étale covering sieve. -/
theorem affineMeromorphicSection_isSeparatedFor_cover
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    Presieve.IsSeparatedFor
      ((affineEtaleInclusion X).op ⋙ (meromorphicSectionPresheaf X F).presheaf ⋙
        forget AddCommGrpCat.{u + 1}) R.arrows := by
  obtain ⟨n, V, f, he, hc, hf⟩ := AffineLocalizationDescent.affineEtaleTopology_finite_refinement hR
  have hF := (affineMeromorphicSection_finiteFamily_isSheafFor X hweak F V f hc).isSeparatedFor
  have hle : Presieve.ofArrows V f ≤ R.arrows := by
    rintro W a ⟨i⟩
    exact hf i
  intro x t₁ t₂ ht₁ ht₂
  exact hF _ _ _ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hle x t₂ ht₂)

/-- Finite affine refinements give gluing on every affine étale covering sieve. -/
theorem affineMeromorphicSection_isSheafFor_cover
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    Presieve.IsSheafFor
      ((affineEtaleInclusion X).op ⋙ (meromorphicSectionPresheaf X F).presheaf ⋙
        forget AddCommGrpCat.{u + 1}) R.arrows := by
  let P := (affineEtaleInclusion X).op ⋙ (meromorphicSectionPresheaf X F).presheaf ⋙
    forget AddCommGrpCat.{u + 1}
  obtain ⟨n, V, f, he, hc, hf⟩ := AffineLocalizationDescent.affineEtaleTopology_finite_refinement hR
  let T := Sieve.generate (Presieve.ofArrows V f)
  have hT : Presieve.IsSheafFor P T.arrows :=
    (Presieve.isSheafFor_iff_generate _).mp
      (affineMeromorphicSection_finiteFamily_isSheafFor X hweak F V f hc)
  have hle : T.arrows ≤ R.arrows := by
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W a ⟨i⟩
    exact hf i
  apply Presieve.isSheafFor_subsieve_aux P hle hT
  intro W a ha
  exact affineMeromorphicSection_isSeparatedFor_cover X hweak F
    ((affineEtaleTopology X).pullback_stable a
      (affineEtaleSite.finiteFamily_mem_topology V f he hc))

/-- Under the original ring hypotheses, localizing an arbitrary module sheaf is already a sheaf on the affine étale subsite. -/
theorem affineMeromorphicSectionPresheaf_isSheaf
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) :
    Presheaf.IsSheaf (affineEtaleTopology X)
      ((affineEtaleInclusion X).op ⋙ (meromorphicSectionPresheaf X F).presheaf) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u + 1})).mpr
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro U R hR
  exact affineMeromorphicSection_isSheafFor_cover X hweak F hR

set_option backward.isDefEq.respectTransparency false in
/-- The affine component of the specified module-sheafification unit is bijective, with its original structure-ring action. This is the actual unit, and no inverse data is selected here. -/
theorem affineMeromorphicSection_toSheafify_bijective
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) (U : affineEtaleSite X) :
    Function.Bijective (affineMeromorphicSection_toSheafify X F U) := by
  letI : IsIso ((toSheafify (smallEtaleTopology X)
      (meromorphicSectionPresheaf X F).presheaf).app (op U.obj)) :=
    (affineEtaleInclusion X).isIso_toSheafify_app_of_restriction_isSheaf
    (affineEtaleTopology X) (smallEtaleTopology X) (meromorphicSectionPresheaf X F).presheaf
    (affineMeromorphicSectionPresheaf_isSheaf X hweak F) (op U)
  exact ConcreteCategory.bijective_of_isIso
    ((toSheafify (smallEtaleTopology X) (meromorphicSectionPresheaf X F).presheaf).app (op U.obj))

/-! The preceding bijectivity statement concerns the specified sheafification unit.  We
package its inverse only after installing the named `IsIso` certificate, and use that
inverse to expose the stalk comparison on the actual sheafified module. -/

noncomputable def affineMeromorphicSection_toSheafifyIso
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) (U : affineEtaleSite X) :
    meromorphicSectionObj X F (op U.obj) ≅
      (ModuleCat.restrictScalars
        ((sheafificationRingMap (smallEtaleTopology X)
          (regularStructureSections X).localizationPresheaf).app (op U.obj)).hom).obj
        ((meromorphicSectionSheaf X F).val.obj (op U.obj)) := by
  letI : IsIso (affineMeromorphicSection_toSheafify X F U) := by
    apply (ConcreteCategory.isIso_iff_bijective
      (affineMeromorphicSection_toSheafify X F U)).mpr
    exact affineMeromorphicSection_toSheafify_bijective X hweak F U
  exact asIso (affineMeromorphicSection_toSheafify X F U)

/-- The named invertibility certificate for the actual affine module-sheafification
unit. The inverse used below is therefore the inverse of the specified unit, rather
than a section selected from an existence statement. -/
theorem affineMeromorphicSection_toSheafify_isIso
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) (U : affineEtaleSite X) :
    IsIso (affineMeromorphicSection_toSheafify X F U) := by
  letI : IsIso (affineMeromorphicSection_toSheafify X F U) := by
    apply (ConcreteCategory.isIso_iff_bijective
      (affineMeromorphicSection_toSheafify X F U)).mpr
    exact affineMeromorphicSection_toSheafify_bijective X hweak F U
  infer_instance

/-- Read an actual section of the sheafified meromorphic module back as the unique
localized section represented by it on an affine chart. -/
noncomputable def affineMeromorphicSection_fromSheafify
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) (U : affineEtaleSite X) :
    (meromorphicSectionSheaf X F).val.obj (op U.obj) →
      meromorphicSectionObj X F (op U.obj) :=
  fun z => (affineMeromorphicSection_toSheafifyIso X hweak F U).inv z

@[simp]
theorem affineMeromorphicSection_fromSheafify_unit
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) (U : affineEtaleSite X)
    (z : meromorphicSectionObj X F (op U.obj)) :
    affineMeromorphicSection_fromSheafify X hweak F U
      (affineMeromorphicSection_toSheafify X F U z) = z := by
  exact congrArg (fun q => q.hom z)
    (affineMeromorphicSection_toSheafifyIso X hweak F U).hom_inv_id

@[simp]
theorem affineMeromorphicSection_unit_fromSheafify
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) (U : affineEtaleSite X)
    (z : (meromorphicSectionSheaf X F).val.obj (op U.obj)) :
    affineMeromorphicSection_toSheafify X F U
      (affineMeromorphicSection_fromSheafify X hweak F U z) = z := by
  exact congrArg (fun q => q.hom z)
    (affineMeromorphicSection_toSheafifyIso X hweak F U).inv_hom_id

/-- The ordinary-generic-stalk comparison of a sheafified meromorphic section.  Its
source is the actual value of `meromorphicSectionSheaf`; the inverse is taken only
from the named isomorphism of the specified sheafification unit. -/
noncomputable def chartGenericModuleSheafificationComparison
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) (U : affineEtaleSite X) :
    (meromorphicSectionSheaf X F).val.obj (op U.obj) →
      ∀ p : minimalPrimes Γ(U.obj.left.left, ⊤), affineMeromorphicChartStalk X F U p :=
  fun z ↦ chartGenericModuleStalkComparison X F U
    ((affineMeromorphicSection_toSheafifyIso X hweak F U).inv z)

@[simp]
theorem chartGenericModuleSheafificationComparison_unit
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) (U : affineEtaleSite X)
    (z : meromorphicSectionObj X F (op U.obj)) :
    chartGenericModuleSheafificationComparison X hweak F U
        ((affineMeromorphicSection_toSheafify X F U).hom z) =
      chartGenericModuleStalkComparison X F U z := by
  change chartGenericModuleStalkComparison X F U
      ((affineMeromorphicSection_toSheafifyIso X hweak F U).inv.hom
        ((affineMeromorphicSection_toSheafify X F U).hom z)) =
    chartGenericModuleStalkComparison X F U z
  have hz := congrArg (fun q ↦ q.hom z)
    (affineMeromorphicSection_toSheafifyIso X hweak F U).hom_inv_id
  change (affineMeromorphicSection_toSheafifyIso X hweak F U).inv.hom
      ((affineMeromorphicSection_toSheafify X F U).hom z) = z at hz
  exact congrArg (chartGenericModuleStalkComparison X F U) hz

theorem chartGenericModuleSheafificationComparison_restrict_mk
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (m : (liftModule F).val.obj (op U.obj))
    (s : (regularStructureSections X).obj (op U.obj))
    (p : minimalPrimes Γ(V.obj.left.left, ⊤)) :
    chartGenericModuleSheafificationComparison X hweak F V
        ((meromorphicSectionSheaf X F).val.map f.hom.op
          ((meromorphicSectionToSheafify X F).app (op U.obj) (LocalizedModule.mk m s))) p =
      chartGenericModuleStalkComparison X F V
        (meromorphicSectionRestrict X F f.hom.op (LocalizedModule.mk m s)) p := by
  rw [meromorphicSectionToSheafify_restrict_mk]
  exact congrArg (fun q ↦ q p)
    (chartGenericModuleSheafificationComparison_unit X hweak F V
      (meromorphicSectionRestrict X F f.hom.op (LocalizedModule.mk m s)))

/-- The sheafified comparison commutes with the ordinary stalk map induced by
the actual chart morphism, on every section of the sheafified module. -/
theorem chartGenericModuleSheafificationComparison_naturality
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z : (meromorphicSectionSheaf X F).val.obj (op U.obj)) :
    chartGenericModuleSheafificationComparison X hweak F V
        ((meromorphicSectionSheaf X F).val.map f.hom.op z) q =
      affineMeromorphicChartStalkMap X F f p q hpq
        (chartGenericModuleSheafificationComparison X hweak F U z p) := by
  obtain ⟨w, rfl⟩ := (affineMeromorphicSection_toSheafify_bijective X hweak F U).surjective z
  change chartGenericModuleSheafificationComparison X hweak F V
      ((meromorphicSectionSheaf X F).val.map f.hom.op
        ((meromorphicSectionToSheafify X F).app (op U.obj) w)) q = _
  rw [meromorphicSectionToSheafify_restrict]
  have hV := congrArg (fun a ↦ a q)
    (chartGenericModuleSheafificationComparison_unit X hweak F V
      (meromorphicSectionRestrict X F f.hom.op w))
  have hU := congrArg (fun a ↦ a p)
    (chartGenericModuleSheafificationComparison_unit X hweak F U w)
  exact hV.trans ((chartGenericModuleStalkComparison_naturality X F f p q hpq w).trans
    (congrArg (affineMeromorphicChartStalkMap X F f p q hpq) hU.symm))

/-! The native RingedSpace stalk map is the specified comparison map.  Keeping
this as a separate bridge makes the sheafification naturality statement usable
by downstream affine-fibre comparisons without selecting a second family of
stalk maps. -/
theorem chartGenericModuleSheafificationComparison_native_naturality
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules) [F.IsQuasicoherent]
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (p : minimalPrimes Γ(U.obj.left.left, ⊤))
    (q : minimalPrimes Γ(V.obj.left.left, ⊤))
    (hpq : p.1 = Ideal.comap (affineMeromorphicChartRingMap X f) q.1)
    (z : (meromorphicSectionSheaf X F).val.obj (op U.obj)) :
    chartGenericModuleSheafificationComparison X hweak F V
        ((meromorphicSectionSheaf X F).val.map f.hom.op z) q =
      affineMeromorphicChartNativeStalkMap X F f p q hpq
        (chartGenericModuleSheafificationComparison X hweak F U z p) := by
  have h := chartGenericModuleSheafificationComparison_naturality
    X hweak F f p q hpq z
  have hm := congrArg (fun k ↦ k
      (chartGenericModuleSheafificationComparison X hweak F U z p))
    (affineMeromorphicChartStalkMap_eq_native X F f p q hpq)
  exact h.trans hm

end AffineModuleDescent

/-- A meromorphic section of an `𝒪_X`-module sheaf is a global section of `𝒦_X(ℱ)`. -/
abbrev meromorphicSections (F : X.Modules) : Type (u + 1) :=
  (meromorphicSectionSheaf X F).sections

/-- Meromorphic sections of `ℱ` are the global sections of `𝒦_X(ℱ)`. -/
theorem meromorphicSections_eq_sections (F : X.Modules) :
    meromorphicSections X F = (meromorphicSectionSheaf X F).sections :=
  rfl

namespace MeromorphicSection

/-- Coefficients in a supplied trivialization of the module on an étale chart.
This is defined on the actual localized module of sections, without selecting a
fraction representative or selecting a generator. -/
def chartCoefficient (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (e : (liftModule F).val.obj U ≃ₗ[(commStructureSheafLift X).obj.obj U]
      (commStructureSheafLift X).obj.obj U)
    (z : LocalizedModule ((regularStructureSections X).obj U)
      ((liftModule F).val.obj U)) :
    (regularStructureSections X).localizationPresheaf.obj U :=
  LocalizedModule.liftOn z
    (fun p => IsLocalization.mk' _ (e p.1) p.2)
    (by
      rintro ⟨m, b⟩ ⟨n, c⟩ ⟨d, h⟩
      apply IsLocalization.mk'_eq_iff_eq.mpr
      apply (IsLocalization.eq_iff_exists (M := (regularStructureSections X).obj U)
        (S := (regularStructureSections X).localizationPresheaf.obj U)).mpr
      refine ⟨d, ?_⟩
      simpa only [Submonoid.smul_def, e.map_smul, smul_eq_mul] using congrArg e h)

/-- The coefficient construction computes by applying the trivialization to
the numerator and keeping the regular denominator. -/
theorem chartCoefficient_mk (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (e : (liftModule F).val.obj U ≃ₗ[(commStructureSheafLift X).obj.obj U]
      (commStructureSheafLift X).obj.obj U)
    (m : (liftModule F).val.obj U) (b : (regularStructureSections X).obj U) :
    chartCoefficient X F U e (LocalizedModule.mk m b) =
      IsLocalization.mk' _ (e m) b := rfl

/-- A supplied generator and its trivialization give the actual section
identity before applying the sheafification unit. -/
theorem chartCoefficient_section (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (t : (liftModule F).val.obj U)
    (e : (liftModule F).val.obj U ≃ₗ[(commStructureSheafLift X).obj.obj U]
      (commStructureSheafLift X).obj.obj U) (ht : e t = 1)
    (m : (liftModule F).val.obj U) (b : (regularStructureSections X).obj U) :
    LocalizedModule.mk m b = LocalizedModule.mk (e m • t) b := by
  have hm : m = e m • t := e.injective (by simp [ht])
  rw [← hm]

theorem chartCoefficient_reconstruct (F : X.Modules) (U : (smallEtaleSite X)ᵒᵖ)
    (t : (liftModule F).val.obj U)
    (e : (liftModule F).val.obj U ≃ₗ[(commStructureSheafLift X).obj.obj U]
      (commStructureSheafLift X).obj.obj U) (ht : e t = 1)
    (z : meromorphicSectionObj X F U) :
    z = chartCoefficient X F U e z • LocalizedModule.mk t 1 := by
  induction z using LocalizedModule.induction_on with
  | h m b =>
    rw [chartCoefficient_mk, LocalizedModule.mk'_smul_mk]
    simpa using (chartCoefficient_section X F U t e ht m b)

theorem chartCoefficient_reconstruct_sheafify
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X)
    (t : (liftModule F).val.obj (op U.obj))
    (e : (liftModule F).val.obj (op U.obj) ≃ₗ[(commStructureSheafLift X).obj.obj (op U.obj)]
      (commStructureSheafLift X).obj.obj (op U.obj)) (ht : e t = 1)
    (z : (meromorphicSectionSheaf X F).val.obj (op U.obj)) :
    affineMeromorphicSection_fromSheafify X hweak F U z =
      chartCoefficient X F (op U.obj) e
        (affineMeromorphicSection_fromSheafify X hweak F U z) •
          LocalizedModule.mk t 1 := by
  exact chartCoefficient_reconstruct X F (op U.obj) t e ht
    (affineMeromorphicSection_fromSheafify X hweak F U z)

/-- The coefficient identity remains an equality of actual meromorphic
sections after applying the sheafification unit. -/
theorem chartCoefficient_sheafification (F : X.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (t : (liftModule F).val.obj U)
    (e : (liftModule F).val.obj U ≃ₗ[(commStructureSheafLift X).obj.obj U]
      (commStructureSheafLift X).obj.obj U) (ht : e t = 1)
    (m : (liftModule F).val.obj U) (b : (regularStructureSections X).obj U) :
    (CategoryTheory.toSheafify (smallEtaleTopology X)
        (meromorphicSectionPresheaf X F).presheaf).app U (LocalizedModule.mk m b) =
      (CategoryTheory.toSheafify (smallEtaleTopology X)
        (meromorphicSectionPresheaf X F).presheaf).app U
          (LocalizedModule.mk (e m • t) b) :=
  congrArg _ (chartCoefficient_section X F U t e ht m b)

set_option backward.isDefEq.respectTransparency false in
/-- Rescaling the supplied generator by a unit rescales its coefficient by
the inverse unit. Both trivializations are explicit input data. -/
theorem chartCoefficient_changeGenerator (F : X.Modules)
    (U : (smallEtaleSite X)ᵒᵖ) (t t' : (liftModule F).val.obj U)
    (e e' : (liftModule F).val.obj U ≃ₗ[(commStructureSheafLift X).obj.obj U]
      (commStructureSheafLift X).obj.obj U)
    (ht : e t = 1) (ht' : e' t' = 1)
    (v : ((commStructureSheafLift X).obj.obj U)ˣ) (hv : t' = (v : (commStructureSheafLift X).obj.obj U) • t)
    (z : LocalizedModule ((regularStructureSections X).obj U)
      ((liftModule F).val.obj U)) :
    chartCoefficient X F U e' z =
      algebraMap _ ((regularStructureSections X).localizationPresheaf.obj U)
        (↑(v⁻¹) : (commStructureSheafLift X).obj.obj U) *
          chartCoefficient X F U e z := by
  have htinv : t = (↑(v⁻¹) : (commStructureSheafLift X).obj.obj U) • t' := by
    rw [hv, smul_smul]
    simp
  have he (m : (liftModule F).val.obj U) :
      e' m = (↑(v⁻¹) : (commStructureSheafLift X).obj.obj U) * e m := by
    have hm : m = e m • t := e.injective (by simp [ht])
    calc
      e' m = e' (e m • t) := congrArg e' hm
      _ = e m * e' t := e'.map_smul _ _
      _ = _ := by rw [htinv, e'.map_smul, ht']; simp [mul_comm]
  induction z using LocalizedModule.induction_on with
  | h m b =>
    rw [chartCoefficient_mk, chartCoefficient_mk, he]
    exact (IsLocalization.mul_mk'_eq_mk'_of_mul _ _ _).symm

/-! The following interface reads an actual section of the sheafified module on an
affine chart.  The inverse is the inverse of the specified sheafification unit;
no representative or existence witness is chosen. -/

noncomputable def chartCoefficient_ofSheafify
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X)
    (e : (liftModule F).val.obj (op U.obj) ≃ₗ[(commStructureSheafLift X).obj.obj (op U.obj)]
      (commStructureSheafLift X).obj.obj (op U.obj))
    (z : (meromorphicSectionSheaf X F).val.obj (op U.obj)) :
    (regularStructureSections X).localizationPresheaf.obj (op U.obj) :=
  chartCoefficient X F (op U.obj) e
    (affineMeromorphicSection_fromSheafify X hweak F U z)

@[simp]
theorem chartCoefficient_ofSheafify_unit
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X)
    (e : (liftModule F).val.obj (op U.obj) ≃ₗ[(commStructureSheafLift X).obj.obj (op U.obj)]
      (commStructureSheafLift X).obj.obj (op U.obj))
    (z : meromorphicSectionObj X F (op U.obj)) :
    chartCoefficient_ofSheafify X hweak F U e
        (affineMeromorphicSection_toSheafify X F U z) =
      chartCoefficient X F (op U.obj) e z := by
  rw [chartCoefficient_ofSheafify,
    affineMeromorphicSection_fromSheafify_unit]

theorem affineMeromorphicSection_fromSheafify_restrict
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (z : (meromorphicSectionSheaf X F).val.obj (op U.obj)) :
    affineMeromorphicSection_fromSheafify X hweak F V
        ((meromorphicSectionSheaf X F).val.map f.hom.op z) =
      meromorphicSectionRestrict X F f.hom.op
        (affineMeromorphicSection_fromSheafify X hweak F U z) := by
  apply (affineMeromorphicSection_toSheafify_bijective X hweak F V).injective
  change affineMeromorphicSection_toSheafify X F V _ =
    (meromorphicSectionToSheafify X F).app (op V.obj) _
  rw [affineMeromorphicSection_unit_fromSheafify,
    ← meromorphicSectionToSheafify_restrict]
  exact congrArg (fun w => (meromorphicSectionSheaf X F).val.map f.hom.op w)
    (affineMeromorphicSection_unit_fromSheafify X hweak F U z).symm

theorem chartCoefficient_ofSheafify_restrict
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    {V U : affineEtaleSite X} (f : V ⟶ U)
    (eV : (liftModule F).val.obj (op V.obj) ≃ₗ[(commStructureSheafLift X).obj.obj (op V.obj)]
      (commStructureSheafLift X).obj.obj (op V.obj))
    (z : (meromorphicSectionSheaf X F).val.obj (op U.obj)) :
    chartCoefficient_ofSheafify X hweak F V eV
        ((meromorphicSectionSheaf X F).val.map f.hom.op z) =
      chartCoefficient X F (op V.obj) eV
        (meromorphicSectionRestrict X F f.hom.op
          (affineMeromorphicSection_fromSheafify X hweak F U z)) := by
  rw [chartCoefficient_ofSheafify, affineMeromorphicSection_fromSheafify_restrict]

theorem chartCoefficient_ofSheafify_changeGenerator
    [HasFiniteIrreducibleComponentsOnCompactOpens X]
    (hweak : X.weakAss ⊆ codimZeroPoints X) (F : X.Modules)
    (U : affineEtaleSite X)
    (t t' : (liftModule F).val.obj (op U.obj))
    (e e' : (liftModule F).val.obj (op U.obj) ≃ₗ[(commStructureSheafLift X).obj.obj (op U.obj)]
      (commStructureSheafLift X).obj.obj (op U.obj))
    (ht : e t = 1) (ht' : e' t' = 1)
    (v : ((commStructureSheafLift X).obj.obj (op U.obj))ˣ)
    (hv : t' = (v : (commStructureSheafLift X).obj.obj (op U.obj)) • t)
    (z : (meromorphicSectionSheaf X F).val.obj (op U.obj)) :
    chartCoefficient_ofSheafify X hweak F U e' z =
      algebraMap _ ((regularStructureSections X).localizationPresheaf.obj (op U.obj))
        (↑(v⁻¹) : (commStructureSheafLift X).obj.obj (op U.obj)) *
          chartCoefficient_ofSheafify X hweak F U e z := by
  rw [chartCoefficient_ofSheafify, chartCoefficient_ofSheafify]
  exact chartCoefficient_changeGenerator X F (op U.obj) t t' e e' ht ht' v hv
    (affineMeromorphicSection_fromSheafify X hweak F U z)


end MeromorphicSection

end AlgebraicGeometry.AlgebraicSpace
