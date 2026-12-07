module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import ReasLib.Algebra.Homology.HomologicalComplex.HomologyMaps
public import ReasLib.AlgebraicGeometry.Scheme.Module.BasicOpenTorsion
public import Mathlib.Topology.QuasiSeparated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.MayerVietoris.Hom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.CompactOpenInduction

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Category
open scoped AlgebraicGeometry

noncomputable section

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.DerivedQCoh

namespace SupportNilpotence

/-- A finite family of elements in an elementwise power-torsion module has a
common annihilating power. No exponent is prescribed for the ambient module. -/
theorem finite_family_pow_torsion
    {A : Type u} [CommRing A] {N : Type*} [AddCommGroup N] [Module A N]
    (f : A) (hN : ∀ x : N, ∃ n : ℕ, f ^ n • x = 0)
    {ι : Type*} (s : Finset ι) (x : ι → N) :
    ∃ n : ℕ, ∀ i ∈ s, f ^ n • x i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn⟩ := hN (x i)
    obtain ⟨m, hm⟩ := ih
    refine ⟨n + m, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [Nat.add_comm, pow_add, mul_smul, hn, smul_zero]
    · rw [pow_add, mul_smul, hm j hj, smul_zero]

/-- A map from a finite module to an elementwise power-torsion module is killed
by a power depending on the map. The target need not be finite. -/
theorem finite_linearMap_pow_torsion
    {A : Type u} [CommRing A] {P N : Type*}
    [AddCommGroup P] [Module A P] [Module.Finite A P]
    [AddCommGroup N] [Module A N]
    (f : A) (hN : ∀ x : N, ∃ n : ℕ, f ^ n • x = 0)
    (g : P →ₗ[A] N) : ∃ n : ℕ, f ^ n • g = 0 := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := P)
  obtain ⟨n, hn⟩ := finite_family_pow_torsion f hN s g
  refine ⟨n, ?_⟩
  ext x
  have hx : x ∈ Submodule.span A (s : Set P) := by rw [hs]; trivial
  have hspan : Submodule.span A (s : Set P) ≤ (f ^ n • g).ker := by
    apply Submodule.span_le.mpr
    intro y hy
    change f ^ n • g y = 0
    exact hn y hy
  exact hspan hx

/-- Power torsion of maps into a fixed target is closed under an actual
distinguished triangle in the source. The exponents are allowed to depend on
the maps; exactness supplies the second map only after killing the first. -/
theorem triangle_pow_torsion
    {A : Type*} [CommRing A] {C : Type*} [Category* C]
    [Preadditive C] [Linear A C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (f : A) (T : Triangle C) (hT : T ∈ distTriang C) (M : C)
    (h₁ : ∀ β : T.obj₁ ⟶ M, ∃ n : ℕ, f ^ n • β = 0)
    (h₃ : ∀ β : T.obj₃ ⟶ M, ∃ n : ℕ, f ^ n • β = 0)
    (α : T.obj₂ ⟶ M) : ∃ n : ℕ, f ^ n • α = 0 := by
  obtain ⟨n, hn⟩ := h₁ (T.mor₁ ≫ α)
  obtain ⟨β, hβ⟩ := T.yoneda_exact₂ hT (f ^ n • α) (by
    simpa only [Linear.comp_smul] using hn)
  obtain ⟨m, hm⟩ := h₃ β
  refine ⟨m + n, ?_⟩
  rw [pow_add, mul_smul, hβ, ← Linear.comp_smul, hm, comp_zero]

/-- The canonical cohomology functor on the derived category is linear.
Linearity descends from complexes through the localization. -/
theorem derived_homologyFunctor_linear
    {A : Type*} [CommRing A] {C : Type*} [Category* C] [Abelian C]
    [Linear A C] [HasDerivedCategory C] (i : ℤ) :
    Functor.Linear A (DerivedCategory.homologyFunctor C i) := by
  letI : Functor.Linear A (HomologicalComplex.homologyFunctor C (.up ℤ) i) :=
    ⟨fun φ r => HomologicalComplex.homologyMap_smul r φ i⟩
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (.up ℤ))
      (HomologicalComplex.homologyFunctor C (.up ℤ) i)
      (DerivedCategory.homologyFunctor C i) :=
    ⟨DerivedCategory.homologyFunctorFactors C i⟩
  exact (Localization.functor_linear_iff DerivedCategory.Q
    (HomologicalComplex.quasiIso C (.up ℤ)) A
    (HomologicalComplex.homologyFunctor C (.up ℤ) i)
    (DerivedCategory.homologyFunctor C i)).mp inferInstance

/-- A map from a projective single complex inducing zero in its only
cohomology degree is null homotopic. -/
theorem single_map_nullHomotopic
    {C : Type*} [Category* C] [Abelian C] (P : C) [Projective P]
    (i : ℤ) (L : CochainComplex C ℤ)
    (φ : (CochainComplex.singleFunctor C i).obj P ⟶ L)
    (hφ : HomologicalComplex.homologyMap φ i = 0) :
    Nonempty (Homotopy φ 0) := by
  classical
  let a : P ⟶ L.cycles i :=
    (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) i P).inv ≫
      HomologicalComplex.cyclesMap φ i
  have ha : a ≫ L.homologyπ i = 0 := by
    dsimp only [a]
    rw [Category.assoc, ← HomologicalComplex.homologyπ_naturality, hφ,
      comp_zero, comp_zero]
  let S := ShortComplex.mk (L.toCycles (i - 1) i) (L.homologyπ i)
    (L.toCycles_comp_homologyπ (i - 1) i)
  have hS : S.Exact := S.exact_of_g_is_cokernel
    (L.homologyIsCokernel (i - 1) i (by simp))
  let g : P ⟶ L.X (i - 1) := hS.liftFromProjective a ha
  have hg : g ≫ L.d (i - 1) i =
      (HomologicalComplex.singleObjXSelf (.up ℤ) i P).inv ≫ φ.f i := by
    rw [← L.toCycles_i (i - 1) i, ← Category.assoc]
    change (hS.liftFromProjective a ha ≫ S.f) ≫ L.iCycles i = _
    rw [hS.liftFromProjective_comp, Category.assoc]
    dsimp only [a, S]
    rw [HomologicalComplex.cyclesMap_i]
    change (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) i P).inv ≫
      ((HomologicalComplex.single C (.up ℤ) i).obj P).iCycles i ≫ φ.f i = _
    rw [HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc]
  let z := CochainComplex.HomComplex.Cochain.fromSingleMk (p := i) (n := -1)
    g (by omega)
  refine ⟨(CochainComplex.HomComplex.Cochain.equivHomotopy φ 0).symm ⟨z, ?_⟩⟩
  simp only [CochainComplex.HomComplex.Cochain.ofHom_zero, add_zero]
  dsimp only [z]
  rw [CochainComplex.HomComplex.Cochain.δ_fromSingleMk _ _ 0 i (by omega)]
  apply (CochainComplex.HomComplex.Cochain.fromSingleEquiv (p := i)
    (q := i) (n := 0) (by omega)).injective
  simpa [CochainComplex.HomComplex.Cochain.fromSingleEquiv] using hg.symm

/-- A K-projective source represents every derived morphism by an actual
chain map. The representatives are used only in proofs. -/
theorem q_map_surjective_of_isKProjective
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (K L : CochainComplex C ℤ) [K.IsKProjective] :
    Function.Surjective (DerivedCategory.Q.map : (K ⟶ L) → _) := by
  intro α
  let e := DerivedCategory.quotientCompQhIso C
  obtain ⟨β, hβ⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K
    ((HomotopyCategory.quotient C (.up ℤ)).obj L)).surjective
      (e.hom.app K ≫ α ≫ e.inv.app L)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective β
  refine ⟨φ, ?_⟩
  have hnat := e.hom.naturality φ
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map φ) ≫
    e.hom.app L = e.hom.app K ≫ DerivedCategory.Q.map φ at hnat
  rw [hβ] at hnat
  have h := congrArg (fun k => e.inv.app K ≫ k) hnat
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app, comp_id] using h.symm

/-- The canonical comparison sends a derived map from a single complex to
its map on cohomology, using only the canonical single-complex and localization
isomorphisms. -/
def singleCohomologyMap
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : C) (i : ℤ) (M : DerivedCategory C)
    (α : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C i).obj P) ⟶ M) :
    P ⟶ (DerivedCategory.homologyFunctor C i).obj M :=
  (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) i P).inv ≫
    (DerivedCategory.homologyFunctorFactors C i).inv.app _ ≫
      (DerivedCategory.homologyFunctor C i).map α

/-- The comparison is computed by the usual chain-map action on cohomology. -/
theorem singleCohomologyMap_q_map
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : C) (i : ℤ) (L : CochainComplex C ℤ)
    (φ : (CochainComplex.singleFunctor C i).obj P ⟶ L) :
    singleCohomologyMap P i (DerivedCategory.Q.obj L) (DerivedCategory.Q.map φ) ≫
        (DerivedCategory.homologyFunctorFactors C i).hom.app L =
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) i P).inv ≫
        HomologicalComplex.homologyMap φ i := by
  dsimp only [singleCohomologyMap]
  rw [Category.assoc, Category.assoc,
    DerivedCategory.homologyFunctorFactors_hom_naturality]
  change (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) i P).inv ≫
    (DerivedCategory.homologyFunctorFactors C i).inv.app
      ((HomologicalComplex.single C (.up ℤ) i).obj P) ≫
    (DerivedCategory.homologyFunctorFactors C i).hom.app
      ((HomologicalComplex.single C (.up ℤ) i).obj P) ≫
    HomologicalComplex.homologyMap φ i = _
  rw [Iso.inv_hom_id_app_assoc]

/-- A projective single complex detects its derived morphisms on cohomology. -/
theorem singleCohomologyMap_injective
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : C) [Projective P] (i : ℤ) (M : DerivedCategory C) :
    Function.Injective (singleCohomologyMap P i M) := by
  classical
  let K := (CochainComplex.singleFunctor C i).obj P
  haveI (j : ℤ) : Projective (K.X j) := by
    by_cases hj : j = i
    · subst j
      exact Projective.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) i P).symm
        inferInstance
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) i P j hj).projective
  haveI : K.IsKProjective := CochainComplex.isKProjective_of_projective K i
  obtain ⟨L, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (DerivedCategory.Q (C := C)) M
  intro α β h
  obtain ⟨a, ha⟩ := q_map_surjective_of_isKProjective K L (α ≫ e.inv)
  obtain ⟨b, hb⟩ := q_map_surjective_of_isKProjective K L (β ≫ e.inv)
  have hab : HomologicalComplex.homologyMap (a - b) i = 0 := by
    have h' := congrArg (fun k => k ≫ (DerivedCategory.homologyFunctor C i).map e.inv ≫
      (DerivedCategory.homologyFunctorFactors C i).hom.app L) h
    have hcomp (γ : DerivedCategory.Q.obj K ⟶ M) :
        singleCohomologyMap P i (DerivedCategory.Q.obj L) (γ ≫ e.inv) =
          singleCohomologyMap P i M γ ≫
            (DerivedCategory.homologyFunctor C i).map e.inv := by
      simp only [singleCohomologyMap, Functor.map_comp, Category.assoc]
    rw [← Category.assoc, ← Category.assoc, ← hcomp, ← hcomp, ← ha, ← hb,
      singleCohomologyMap_q_map, singleCohomologyMap_q_map] at h'
    have h'' := (cancel_epi
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) i P).inv).mp h'
    change (HomologicalComplex.homologyFunctor C (.up ℤ) i).map (a - b) = 0
    rw [Functor.map_sub, sub_eq_zero]
    change HomologicalComplex.homologyMap a i = HomologicalComplex.homologyMap b i
    exact h''
  have hz := single_map_nullHomotopic P i L (a - b) hab
  have hzero : DerivedCategory.Q.map (a - b) = 0 := by
    apply (cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app K)).mp
    rw [← DerivedCategory.quotientCompQhIso_hom_naturality]
    rw [HomotopyCategory.eq_of_homotopy (a - b) 0 hz.some,
      Functor.map_zero, Functor.map_zero, zero_comp, comp_zero]

  have : DerivedCategory.Q.map a = DerivedCategory.Q.map b := by
    simpa only [Functor.map_sub, sub_eq_zero] using hzero
  rw [ha, hb] at this
  exact (cancel_mono e.inv).mp this

/-- The canonical single-complex comparison respects the original scalar
actions on derived morphisms and on the target cohomology module. -/
theorem singleCohomologyMap_smul
    {A : Type*} [CommRing A] {C : Type*} [Category* C] [Abelian C]
    [Linear A C] [HasDerivedCategory C]
    (P : C) (i : ℤ) (M : DerivedCategory C)
    (r : A) (α : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C i).obj P) ⟶ M) :
    singleCohomologyMap P i M (r • α) = r • singleCohomologyMap P i M α := by
  letI := derived_homologyFunctor_linear (A := A) (C := C) i
  simp [singleCohomologyMap, Linear.comp_smul]

/-- Naturality of the canonical comparison in the target. -/
theorem singleCohomologyMap_comp
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : C) (i : ℤ) {M N : DerivedCategory C}
    (α : DerivedCategory.Q.obj ((CochainComplex.singleFunctor C i).obj P) ⟶ M)
    (γ : M ⟶ N) :
    singleCohomologyMap P i N (α ≫ γ) =
      singleCohomologyMap P i M α ≫ (DerivedCategory.homologyFunctor C i).map γ := by
  simp only [singleCohomologyMap, Functor.map_comp, Category.assoc]

/-- Projectivity supplies representatives of all maps to the cohomology
module. The comparison itself uses no choice of such representatives. -/
theorem singleCohomologyMap_surjective
    {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (P : C) [Projective P] (i : ℤ) (M : DerivedCategory C) :
    Function.Surjective (singleCohomologyMap P i M) := by
  classical
  obtain ⟨L, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (DerivedCategory.Q (C := C)) M
  intro β
  let b := β ≫ (DerivedCategory.homologyFunctor C i).map e.inv ≫
    (DerivedCategory.homologyFunctorFactors C i).hom.app L
  let a := Projective.factorThru b (L.homologyπ i)
  let φ : (CochainComplex.singleFunctor C i).obj P ⟶ L :=
    HomologicalComplex.mkHomFromSingle (a ≫ L.iCycles i) (fun j hj => by
      rw [Category.assoc, L.iCycles_d i j, comp_zero])
  have hcyc : (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) i P).inv ≫
      HomologicalComplex.cyclesMap φ i = a := by
    apply (cancel_mono (L.iCycles i)).mp
    rw [Category.assoc, HomologicalComplex.cyclesMap_i]
    dsimp only [φ]
    rw [HomologicalComplex.mkHomFromSingle_f]
    change (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) i P).inv ≫
      ((HomologicalComplex.single C (.up ℤ) i).obj P).iCycles i ≫
      ((HomologicalComplex.singleObjXSelf (.up ℤ) i P).hom ≫ (a ≫ L.iCycles i)) = _
    simp only [HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc,
      Iso.inv_hom_id_assoc]
  have hφ : singleCohomologyMap P i (DerivedCategory.Q.obj L)
      (DerivedCategory.Q.map φ) ≫
      (DerivedCategory.homologyFunctorFactors C i).hom.app L = b := by
    rw [singleCohomologyMap_q_map,
      ← HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ_assoc,
      HomologicalComplex.homologyπ_naturality]
    rw [← Category.assoc, hcyc]
    exact Projective.factorThru_comp b (L.homologyπ i)
  refine ⟨DerivedCategory.Q.map φ ≫ e.hom, ?_⟩
  apply (cancel_mono ((DerivedCategory.homologyFunctor C i).map e.inv ≫
    (DerivedCategory.homologyFunctorFactors C i).hom.app L)).mp
  rw [singleCohomologyMap_comp]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, e.hom_inv_id, CategoryTheory.Functor.map_id, id_comp]
  exact hφ

/-- The Hom/cohomology comparison for a projective single complex is a linear
equivalence. Its inverse is the unique inverse of the explicitly specified,
proved-bijective comparison map. -/
def singleCohomologyLinearEquiv
    {A : Type*} [CommRing A] {C : Type*} [Category* C] [Abelian C]
    [Linear A C] [HasDerivedCategory C]
    (P : C) [Projective P] (i : ℤ) (M : DerivedCategory C) :
    (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C i).obj P) ⟶ M) ≃ₗ[A]
      (P ⟶ (DerivedCategory.homologyFunctor C i).obj M) :=
  LinearEquiv.ofBijective
    { toFun := singleCohomologyMap P i M
      map_add' := by
        intro α β
        simp only [singleCohomologyMap, Functor.map_add, Preadditive.comp_add]
      map_smul' := fun r α => singleCohomologyMap_smul P i M r α }
    ⟨singleCohomologyMap_injective P i M, singleCohomologyMap_surjective P i M⟩

/-- A morphism from a finite projective single complex to an arbitrary derived
module is killed by a power if the cohomology in that degree is elementwise
power torsion. No boundedness or common cohomology exponent is assumed. -/
theorem single_pow_torsion
    {A : Type u} [CommRing A] [HasDerivedCategory (ModuleCat.{u} A)]
    (f : A) (P : ModuleCat.{u} A) [Module.Finite A P] [Projective P]
    (i : ℤ) (M : DerivedCategory (ModuleCat.{u} A))
    (hM : ∀ x : (DerivedCategory.homologyFunctor (ModuleCat A) i).obj M,
      ∃ n : ℕ, f ^ n • x = 0)
    (α : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat A) i).obj P) ⟶ M) :
    ∃ n : ℕ, f ^ n • α = 0 := by
  let e := singleCohomologyLinearEquiv (A := A) P i M
  obtain ⟨n, hn⟩ := finite_linearMap_pow_torsion f hM (e α).hom
  refine ⟨n, e.injective ?_⟩
  rw [map_smul, map_zero]
  exact ModuleCat.hom_ext hn

/-- The inclusion of the highest term of a bounded-above complex.
The outgoing differential vanishes by the stated bound. -/
def topTermι
    {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (t : ℤ) [P.IsStrictlyLE t] :
    (CochainComplex.singleFunctor C t).obj (P.X t) ⟶ P :=
  HomologicalComplex.mkHomFromSingle (𝟙 (P.X t)) (fun j hj =>
    (P.isZero_of_isStrictlyLE t j (by simp only [ComplexShape.up_Rel] at hj; omega)).eq_of_tgt _ _)

/-- The top-term inclusion is a monomorphism in each degree. -/
theorem topTermι_mono
    {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (t : ℤ) [P.IsStrictlyLE t] : Mono (topTermι P t) := by
  classical
  apply HomologicalComplex.mono_of_mono_f
  intro j
  by_cases hj : j = t
  · subst j
    dsimp only [topTermι]
    rw [HomologicalComplex.mkHomFromSingle_f, comp_id]
    infer_instance
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) t (P.X t) j hj).mono _

/-- The actual stupid-truncation sequence removing the highest term.
The quotient is the categorical cokernel of the canonical top-term inclusion;
it agrees with `P` below `t` and is zero at and above `t`. -/
def topTermSequence
    {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (t : ℤ) [P.IsStrictlyLE t] :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.cokernelSequence (topTermι P t)

/-- The stupid-truncation sequence is short exact, hence yields a canonical
distinguished triangle through `DerivedCategory.triangleOfSES`. -/
theorem topTermSequence_shortExact
    {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (t : ℤ) [P.IsStrictlyLE t] :
    (topTermSequence P t).ShortExact := by
  letI := topTermι_mono P t
  exact
    { exact := ShortComplex.cokernelSequence_exact (topTermι P t)
      mono_f := by change Mono (topTermι P t); infer_instance
      epi_g := by change Epi (cokernel.π (topTermι P t)); infer_instance }

/-- Away from the removed degree the quotient projection is canonically
invertible. This specifies the retained terms and their differentials. -/
theorem topTermSequence_isIso_g_f
    {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (t : ℤ) [P.IsStrictlyLE t]
    (j : ℤ) (hj : j ≠ t) : IsIso ((topTermSequence P t).g.f j) := by
  have hS := (HomologicalComplex.shortExact_iff_degreewise_shortExact
    (topTermSequence P t)).mp (topTermSequence_shortExact P t) j
  exact hS.isIso_g_iff.mpr
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) t (P.X t) j hj)

/-- The removed highest term of the quotient is zero. -/
theorem topTermSequence_isZero_top
    {C : Type*} [Category* C] [Abelian C]
    (P : CochainComplex C ℤ) (t : ℤ) [P.IsStrictlyLE t] :
    IsZero ((topTermSequence P t).X₃.X t) := by
  have hS := (HomologicalComplex.shortExact_iff_degreewise_shortExact
    (topTermSequence P t)).mp (topTermSequence_shortExact P t) t
  apply hS.isIso_f_iff.mp
  change IsIso ((topTermι P t).f t)
  dsimp only [topTermι]
  rw [HomologicalComplex.mkHomFromSingle_f, comp_id]
  infer_instance

/-- Algebraic power nilpotence, with an explicit finite interval for the source.
The proof uses the actual top-term stupid-truncation triangles and induction
on interval length, applying `single_pow_torsion` at each step. -/
theorem complex_pow_torsion_of_interval
    {A : Type u} [CommRing A] [HasDerivedCategory (ModuleCat.{u} A)]
    (f : A) (M : DerivedCategory (ModuleCat.{u} A))
    (hM : ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat A) i).obj M),
      ∃ n : ℕ, f ^ n • x = 0)
    (a : ℤ) (n : ℕ) (P : CochainComplex (ModuleCat.{u} A) ℤ)
    [∀ i, Module.Finite A (P.X i)] [∀ i, Projective (P.X i)]
    (hlo : ∀ i : ℤ, i < a → IsZero (P.X i))
    (hhi : ∀ i : ℤ, a + n ≤ i → IsZero (P.X i))
    (α : DerivedCategory.Q.obj P ⟶ M) : ∃ k : ℕ, f ^ k • α = 0 := by
  induction n generalizing P with
  | zero =>
    have hP : IsZero P := by
      rw [IsZero.iff_id_eq_zero]
      ext i : 1
      by_cases hi : i < a
      · exact (hlo i hi).eq_of_src _ _
      · exact (hhi i (by simpa using le_of_not_gt hi)).eq_of_src _ _
    exact ⟨0, by simpa using (DerivedCategory.Q.map_isZero hP).eq_of_src α 0⟩
  | succ n ih =>
    let t : ℤ := a + n
    haveI : P.IsStrictlyLE t := by
      rw [CochainComplex.isStrictlyLE_iff]
      intro i hi
      exact hhi i (by dsimp [t] at hi; omega)
    let S := topTermSequence P t
    have hS : S.ShortExact := topTermSequence_shortExact P t
    have hSj (j : ℤ) :=
      (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp hS j
    haveI (j : ℤ) : Module.Finite A (S.X₃.X j) := by
      haveI : Epi (S.g.f j) := (hSj j).epi_g
      haveI : Module.Finite A (S.X₂.X j) := by
        change Module.Finite A (P.X j)
        infer_instance
      exact Module.Finite.of_surjective (S.g.f j).hom
        ((ModuleCat.epi_iff_surjective (S.g.f j)).mp inferInstance)
    haveI (j : ℤ) : Projective (S.X₃.X j) := by
      by_cases hj : j = t
      · subst j
        exact (topTermSequence_isZero_top P t).projective
      · letI := topTermSequence_isIso_g_f P t j hj
        have hproj : Projective (S.X₂.X j) := by
          change Projective (P.X j)
          infer_instance
        exact Projective.of_iso (asIso (S.g.f j)) hproj
    have hlo' (i : ℤ) (hi : i < a) : IsZero (S.X₃.X i) := by
      haveI : Epi (S.g.f i) := (hSj i).epi_g
      exact IsZero.of_epi (S.g.f i) (hlo i hi)
    have hhi' (i : ℤ) (hi : a + n ≤ i) : IsZero (S.X₃.X i) := by
      by_cases hit : i = t
      · subst i
        exact topTermSequence_isZero_top P t
      · haveI : Epi (S.g.f i) := (hSj i).epi_g
        exact IsZero.of_epi (S.g.f i) (hhi i (by dsimp [t] at hit; omega))
    exact triangle_pow_torsion f (DerivedCategory.triangleOfSES hS)
      (DerivedCategory.triangleOfSES_distinguished hS) M
      (fun β => single_pow_torsion f (P.X t) t M (hM t) β)
      (fun β => ih S.X₃ hlo' hhi' β) α

/-- Any morphism from the derived image of a bounded finite projective complex
to an arbitrary object with elementwise `f`-power-torsion cohomology is killed
by a power depending on the morphism. The target may be unbounded. -/
theorem bounded_finite_projective_pow_torsion
    {A : Type u} [CommRing A] [HasDerivedCategory (ModuleCat.{u} A)]
    (f : A) (P : CochainComplex (ModuleCat.{u} A) ℤ)
    [∀ i, Module.Finite A (P.X i)] [∀ i, Projective (P.X i)]
    (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b]
    (M : DerivedCategory (ModuleCat.{u} A))
    (hM : ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat A) i).obj M),
      ∃ n : ℕ, f ^ n • x = 0)
    (α : DerivedCategory.Q.obj P ⟶ M) : ∃ n : ℕ, f ^ n • α = 0 := by
  apply complex_pow_torsion_of_interval f M hM a (b + 1 - a).toNat P
    (fun i hi => P.isZero_of_isStrictlyGE a i hi) ?_ α
  intro i hi
  exact P.isZero_of_isStrictlyLE b i (by omega)

/-- The algebraic nilpotence theorem for a perfect source, without choosing any
finite-projective model as exported data. The model is eliminated only in Prop. -/
theorem perfect_pow_torsion
    {A : Type u} [CommRing A] (f : A)
    {P M : DerivedCategory (ModuleCat.{u} A)} (hP : DerivedCategory.IsPerfect P)
    (hM : ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat A) i).obj M),
      ∃ n : ℕ, f ^ n • x = 0) (α : P ⟶ M) :
    ∃ n : ℕ, f ^ n • α = 0 := by
  obtain ⟨K, e, hK⟩ := hP
  letI := hK
  obtain ⟨a, b, ha, hb⟩ := hK.bounded
  letI := ha
  letI := hb
  haveI (i : ℤ) : Projective (K.X i) := inferInstance
  obtain ⟨n, hn⟩ := bounded_finite_projective_pow_torsion f K a b M hM (e.inv ≫ α)
  refine ⟨n, (cancel_epi e.inv).mp ?_⟩
  simpa only [Linear.comp_smul, comp_zero] using hn

/-- On an affine scheme, support in `V(f)` makes every cohomology section
power torsion. The `R` action is the canonical action through `ΓSpecIso.inv`. -/
theorem cohomology_elementwise_pow_torsion
    {R : CommRingCat.{u}}
    (K : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec R).toRingedSpace))
    (f : R)
    (hK : RingedSpace.ModuleDerived.IsSupportedOn K.obj
      ((Spec R).zeroLocus {(Scheme.ΓSpecIso R).inv f})) :
    ∀ (i : ℤ) (s : (Scheme.Modules.presheaf (X := Spec R)
      ((DerivedCategory.homologyFunctor
        (Spec R).toRingedSpace.Modules i).obj K.obj)).obj (Opposite.op ⊤)),
      ∃ n : ℕ, f ^ n • s = 0 := by
  intro i s
  let M : (Spec R).Modules :=
    (DerivedCategory.homologyFunctor (Spec R).toRingedSpace.Modules i).obj K.obj
  haveI : M.IsQuasicoherent := K.property i
  have hs : M.presheaf.map (PrimeSpectrum.basicOpen f).leTop.op s = 0 := by
    apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj M)
    intro x hx
    have hx' : x ∉ RingedSpace.moduleSupport (X := (Spec R).toRingedSpace) M := by
      intro hm
      have h := hK i hm
      rw [Scheme.zeroLocus_singleton, basicOpen_eq_of_affine] at h
      exact h hx
    have hz : IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf x) := by
      by_contra hn
      exact hx' ((SheafOfModules.mem_support_iff (𝒪 := (Spec R).ringCatSheaf) M x).mpr hn)
    exact @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero hz) _ _
  let φ := ((modulesSpecToSheaf.obj M).obj.map
    (PrimeSpectrum.basicOpen f).leTop.op).hom
  haveI : IsLocalizedModule (.powers f) φ :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance f
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers f) φ).mp hs
  exact ⟨n, hn⟩

/-- Support gives elementwise power torsion in the cohomology of the actual
affine inverse, via the specified tilde/counit comparison. -/
theorem affineInverse_cohomology_pow_torsion
    {A : CommRingCat.{u}}
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace))
    (f : A) (hE : RingedSpace.ModuleDerived.IsSupportedOn E.obj
      ((Spec A).zeroLocus {(Scheme.ΓSpecIso A).inv f})) :
    ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor (ModuleCat A) i).obj
      ((affineAssociatedInverse A).obj E)), ∃ n : ℕ, f ^ n • x = 0 := by
  intro i x
  let e := (affineAssociatedInverseCohomologyIso A E i).toLinearEquiv
  obtain ⟨n, hn⟩ := cohomology_elementwise_pow_torsion E f hE i (e x)
  refine ⟨n, e.injective ?_⟩
  simpa only [map_smul, map_zero] using hn

/-- Affine form of Stacks 08EJ. Algebraic nilpotence is applied to the
specified inverse and then transported by the canonical adjunction counit.
No finite-projective model is selected as a data definition. -/
theorem spec_exists_pow_smul_eq_zero
    (A : CommRingCat.{u}) (f : A)
    {E E' : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec A).toRingedSpace)}
    (α : E ⟶ E') (hE : RingedSpace.ModuleDerived.IsPerfect E.obj)
    (hE' : RingedSpace.ModuleDerived.IsSupportedOn E'.obj
      ((Spec A).zeroLocus {(Scheme.ΓSpecIso A).inv f})) :
    ∃ n : ℕ, ((Scheme.ΓSpecIso A).inv f) ^ n • α = 0 := by
  have hP := (affineAssociatedInverse_isPerfect_iff A E).mpr hE
  obtain ⟨n, hn⟩ := perfect_pow_torsion f hP
    (affineInverse_cohomology_pow_torsion E' f hE')
    ((affineAssociatedInverse A).map α)
  have hz := congrArg (fun β => (affineAssociatedComparison A).map β) hn
  rw [affineAssociatedComparison_map_smul, Functor.map_zero] at hz
  rw [map_pow] at hz
  letI := affineAssociated_counit_isIso A
  have hnat :
      (affineAssociatedComparison A).map ((affineAssociatedInverse A).map α) ≫
        (affineAssociatedDerivedAdjunction A).counit.app E' =
      (affineAssociatedDerivedAdjunction A).counit.app E ≫ α := by
    simpa using (affineAssociatedDerivedAdjunction A).counit.naturality α
  refine ⟨n, (cancel_epi ((affineAssociatedDerivedAdjunction A).counit.app E)).mp ?_⟩
  rw [Linear.comp_smul, ← hnat]
  change ((Scheme.ΓSpecIso A).inv f) ^ n •
      ((affineAssociatedComparison A).map ((affineAssociatedInverse A).map α) ≫
        (affineAssociatedDerivedAdjunction A).counit.app E') = _
  rw [← Linear.smul_comp, hz, zero_comp, comp_zero]

/-- The two-open step with overlap torsion on the actual local shifted Hom.
The action here is the restriction of the ambient multiplication endomorphism;
identification with scalar notation over the intrinsic local section ring is separate. -/
theorem two_open_pow_torsion
    {X : Scheme.{u}} (U V : TopologicalSpace.Opens X.toRingedSpace.carrier)
    [siteU : CategoryTheory.GrothendieckTopology.PreservesSheafification
      (_root_.Opens.grothendieckTopology (TopCat.of U))
      (forget₂ CommRingCat RingCat.{u})]
    [siteV : CategoryTheory.GrothendieckTopology.PreservesSheafification
      (_root_.Opens.grothendieckTopology (TopCat.of V))
      (forget₂ CommRingCat RingCat.{u})]
    [siteI : CategoryTheory.GrothendieckTopology.PreservesSheafification
      (_root_.Opens.grothendieckTopology (TopCat.of (U ⊓ V : TopologicalSpace.Opens X.toRingedSpace.carrier)))
      (forget₂ CommRingCat RingCat.{u})]
    (hUV : U ⊔ V = ⊤) (f : Γ(X, ⊤))
    {E F : RingedSpace.ModuleDerived X.toRingedSpace} (α : E ⟶ F)
    (hU : ∃ n : ℕ,
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace U).map (f ^ n • α) = 0)
    (hV : ∃ n : ℕ,
      (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace V).map (f ^ n • α) = 0)
    (hI : ∀ γ : CategoryTheory.ShiftedHom
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (U ⊓ V)).obj E)
        ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (U ⊓ V)).obj F) (-1 : ℤ),
      ∃ n : ℕ, γ ≫ (shiftFunctor (RingedSpace.moduleDerivedOnOpen X.toRingedSpace (U ⊓ V))
        (-1 : ℤ)).map
          ((RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace (U ⊓ V)).map
            (f ^ n • 𝟙 F)) = 0) :
    ∃ n : ℕ, f ^ n • α = 0 := by
  refine @RingedSpace.ModuleDerived.MayerVietoris.exists_pow_smul_eq_zero_of_two_open
    X.toRingedSpace U V siteU siteV siteI _ _ _ hUV f E F α hU hV ?_
  exact @RingedSpace.ModuleDerived.MayerVietoris.lowerShriek_pow_torsion_of_shiftedHom
    X.toRingedSpace _ _ _ (U ⊓ V) siteI E F f hI

end SupportNilpotence

/-- The affine nilpotence statement transported from `Spec Γ(X, ⊤)` along the canonical
isomorphism of an affine scheme.  The only data used here are the specified canonical
isomorphism and its pullback; all compatibility facts are exposed as named propositions in
`Quasicoherent.Pullback`. -/
theorem affine_exists_pow_smul_eq_zero {X : Scheme.{u}} [IsAffine X]
    (f : Γ(X, ⊤))
    {E E' : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)} (α : E ⟶ E')
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj)
    (hE' : RingedSpace.ModuleDerived.IsSupportedOn E'.obj (X.zeroLocus {f})) :
    ∃ n : ℕ, (f ^ n) • α = 0 := by
  let A : CommRingCat := CommRingCat.of Γ(X, ⊤)
  let e : (Spec A) ≅ X := X.isoSpec.symm
  let Eₛ := (AlgebraicGeometry.Scheme.DerivedQCoh.pullback e.hom).obj E
  let E'ₛ := (AlgebraicGeometry.Scheme.DerivedQCoh.pullback e.hom).obj E'
  have hEₛ : RingedSpace.ModuleDerived.IsPerfect Eₛ.obj :=
    pullback_iso_isPerfect e E hE
  have hE'ₛ : RingedSpace.ModuleDerived.IsSupportedOn E'ₛ.obj
      ((Spec A).zeroLocus {(Scheme.ΓSpecIso A).inv f}) := by
    change RingedSpace.ModuleDerived.IsSupportedOn
      ((AlgebraicGeometry.Scheme.DerivedQCoh.pullback X.isoSpec.inv).obj E').obj
      ((Spec (CommRingCat.of Γ(X, ⊤))).zeroLocus
        {(Scheme.ΓSpecIso (CommRingCat.of Γ(X, ⊤))).inv f})
    exact pullback_iso_supportedOn_zeroLocus f hE'
  let αₛ : Eₛ ⟶ E'ₛ := (AlgebraicGeometry.Scheme.DerivedQCoh.pullback e.hom).map α
  obtain ⟨n, hn⟩ := SupportNilpotence.spec_exists_pow_smul_eq_zero A f αₛ hEₛ hE'ₛ
  have hmap : (AlgebraicGeometry.Scheme.DerivedQCoh.pullback e.hom).map ((f ^ n) • α) = 0 := by
    change (AlgebraicGeometry.Scheme.DerivedQCoh.pullback X.isoSpec.inv).map
      ((f ^ n) • α) = 0
    rw [pullback_iso_map_smul]
    simpa [αₛ, Eₛ, E'ₛ, e, A] using hn
  exact ⟨n, pullback_iso_map_injective (X.isoSpec.symm)
    (α := (f ^ n) • α) hmap⟩

namespace SupportNilpotence

/-- The full local nilpotence statement. Quantifying over the target is essential:
the overlap term in Mayer--Vietoris has the target shifted by `-1`. -/
def HomPowTorsion (X : Scheme.{u}) : Prop :=
  ∀ (f : Γ(X, ⊤))
    {E F : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)} (α : E ⟶ F),
    RingedSpace.ModuleDerived.IsPerfect E.obj →
      RingedSpace.ModuleDerived.IsSupportedOn F.obj (X.zeroLocus {f}) →
        ∃ n : ℕ, f ^ n • α = 0

/-- Glue the full nilpotence statement on two actual opens. The overlap need
not be affine; its full statement is applied to the shifted target. -/
theorem homPowTorsion_two_open {X : Scheme.{u}} (U V : X.Opens)
    (hUV : U ⊔ V = ⊤)
    (hU : HomPowTorsion U.toScheme) (hV : HomPowTorsion V.toScheme)
    (hI : HomPowTorsion (U ⊓ V).toScheme) : HomPowTorsion X := by
  let siteU := RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing X.toRingedSpace U
  let siteV := RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing X.toRingedSpace V
  let siteI := RingedSpace.OpenSubspace.preservesSheafificationForgetCommRing X.toRingedSpace (U ⊓ V)
  intro f E F α hE hF
  have hlocal (W : X.Opens) (hW : HomPowTorsion W.toScheme) :
      ∃ n : ℕ, (RingedSpace.moduleRestrictionToOpenDerived X.toRingedSpace W).map
        (f ^ n • α.hom) = 0 := by
    apply OpenImmersion.restriction_pow_torsion_of_qcoh W f α
    exact hW (W.ι.appTop f) ((OpenImmersion.pullback W.ι).map α)
      (OpenImmersion.restriction_isPerfect W E hE)
      (OpenImmersion.restriction_supportedOn_zeroLocus W f F.obj hF)
  have hoverlap := OpenImmersion.overlap_pow_torsion_of_qcoh (U ⊓ V) f E F (-1 : ℤ)
    (fun γ => hI ((U ⊓ V).ι.appTop f) γ
      (OpenImmersion.restriction_isPerfect (U ⊓ V) E hE)
      (OpenImmersion.shift_supportedOn_zeroLocus ((U ⊓ V).ι.appTop f)
        ((OpenImmersion.pullback (U ⊓ V).ι).obj F)
        (OpenImmersion.restriction_supportedOn_zeroLocus (U ⊓ V) f F.obj hF) (-1 : ℤ)))
  obtain ⟨n, hn⟩ := @two_open_pow_torsion X U V siteU siteV siteI hUV f E.obj F.obj α.hom
    (hlocal U hU) (hlocal V hV) hoverlap
  exact ⟨n, ObjectProperty.hom_ext _ hn⟩

end SupportNilpotence

/-- On a quasi-compact quasi-separated scheme, a morphism from a perfect derived module with
quasicoherent cohomology to one supported on the zero locus of a global section is annihilated
by a power of that section. -/
@[stacks 08EJ]
theorem exists_pow_smul_eq_zero {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (f : Γ(X, ⊤))
    {E E' : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)} (α : E ⟶ E')
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj)
    (hE' : RingedSpace.ModuleDerived.IsSupportedOn E'.obj (X.zeroLocus {f})) :
    ∃ n : ℕ, (f ^ n) • α = 0 := by
  -- Use all presentations of an open by an open immersion. This lets the
  -- induction hypotheses apply directly to the actual opens of a union,
  -- without selecting isomorphisms between iterated open subschemes.
  let P : X.Opens → Prop := fun W =>
    ∀ (Y : Scheme.{u}) (j : Y ⟶ X) [IsOpenImmersion j],
      j.opensRange = W → SupportNilpotence.HomPowTorsion Y
  have h_affine : ∀ W : X.affineOpens, P W := by
    intro W Y j hj hrange
    have htop : IsAffineOpen (⊤ : Y.Opens) := by
      apply j.isAffineOpen_iff_of_isOpenImmersion.mp
      simpa only [Scheme.Hom.image_top_eq_opensRange, hrange] using
        (show IsAffineOpen W.1 from W.2)
    letI : IsAffine (⊤ : Y.Opens).toScheme := htop
    letI : IsAffine Y := IsAffine.of_isIso Y.topIso.inv
    intro g K L β hK hL
    exact affine_exists_pow_smul_eq_zero g β hK hL
  have h_union : ∀ (U : X.Opens), IsCompact (U : Set X) → ∀ V : X.affineOpens,
      P U → P V → P (U ⊓ V) → P (U ⊔ V) := by
    intro U hUc V hU hV hI Y j hj hrange
    let U' : Y.Opens := j ⁻¹ᵁ U
    let V' : Y.Opens := j ⁻¹ᵁ (V : X.Opens)
    have hcover : U' ⊔ V' = ⊤ := by
      change j ⁻¹ᵁ (U ⊔ (V : X.Opens)) = ⊤
      rw [← hrange, Scheme.Hom.preimage_opensRange]
    have hUr : (U'.ι ≫ j).opensRange = U := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
      change j ''ᵁ (j ⁻¹ᵁ U) = U
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange, inf_eq_right.mpr le_sup_left]
    have hVr : (V'.ι ≫ j).opensRange = (V : X.Opens) := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
      change j ''ᵁ (j ⁻¹ᵁ (V : X.Opens)) = (V : X.Opens)
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange, inf_eq_right.mpr le_sup_right]
    have hIr : ((U' ⊓ V').ι ≫ j).opensRange = U ⊓ (V : X.Opens) := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
      change j ''ᵁ (j ⁻¹ᵁ (U ⊓ (V : X.Opens))) = U ⊓ (V : X.Opens)
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hrange,
        inf_eq_right.mpr (inf_le_left.trans le_sup_left)]
    exact SupportNilpotence.homPowTorsion_two_open U' V' hcover
      (hU U'.toScheme (U'.ι ≫ j) hUr)
      (hV V'.toScheme (V'.ι ≫ j) hVr)
      (hI (U' ⊓ V').toScheme ((U' ⊓ V').ι ≫ j) hIr)
  have htop := Scheme.compactOpen_induction_principle_top (X := X) P h_affine h_union
  exact htop X (𝟙 X) (Scheme.Hom.opensRange_of_isIso (𝟙 X)) f α hE hE'

end AlgebraicGeometry.Scheme.DerivedQCoh
