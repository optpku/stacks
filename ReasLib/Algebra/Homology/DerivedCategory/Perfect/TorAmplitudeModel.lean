module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.FlatCokernel
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.GlobalDimension
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Finite-projective good truncations

The truncation is the existing good truncation, with its canonical projection. At the lower
endpoint its term is the incoming differential cokernel. Finite presentation uses only finite
generation of the preceding term and finite presentation of the endpoint, over any ring.
@stack 0658

The derived comparisons invert specified truncation maps; no representative is selected from an
admitted existence theorem. This leaf is independent of determinant constructions.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CochainComplex

variable {R : Type u} [Ring R]

/-- Finite presentation of the new endpoint of a good lower truncation. -/
theorem opcycles_finitePresentation_of_finite
    (E : CochainComplex (ModuleCat R) ℤ) (a : ℤ)
    (hprev : Module.Finite R (E.X ((ComplexShape.up ℤ).prev a)))
    (hpres : Module.FinitePresentation R (E.X a)) :
    Module.FinitePresentation R (E.opcycles a) := by
  letI : Module.Finite R ((E.sc a).X₁) := by
    change Module.Finite R (E.X ((ComplexShape.up ℤ).prev a))
    exact hprev
  letI : Module.FinitePresentation R ((E.sc a).X₂) := by
    change Module.FinitePresentation R (E.X a)
    exact hpres
  let f := (E.sc a).f.hom
  have hquot : Module.FinitePresentation R ((E.sc a).X₂ ⧸ LinearMap.range f) :=
    Module.finitePresentation_of_surjective (LinearMap.range f).mkQ
      (Submodule.mkQ_surjective _) (by simpa using Submodule.fg_range f)
  exact ((E.sc a).moduleCatOpcyclesIso.toLinearEquiv.finitePresentation_iff).mpr hquot

/-- Split the kernel of the differential once the next cycles are projective. -/
theorem finite_projective_cycles_of_next
    (E : CochainComplex (ModuleCat R) ℤ) (i : ℤ)
    (hfinite : Module.Finite R (E.X i))
    (hprojective : Module.Projective R (E.X i))
    (hnext : Projective (E.cycles (i + 1)))
    (hexact : E.ExactAt (i + 1)) :
    Module.Finite R (E.cycles i) ∧ Module.Projective R (E.cycles i) := by
  letI := hfinite
  letI := hprojective
  letI := hnext
  haveI : Epi (E.toCycles i (i + 1)) := by
    have h : (E.sc' i (i + 1) (i + 2)).Exact :=
      (E.exactAt_iff' i (i + 1) (i + 2) (by simp) (by simp; omega)).mp hexact
    have hepi : Epi (E.toCycles i (i + 1) ≫
        (E.cyclesIsoSc' i (i + 1) (i + 2) (by simp) (by simp; omega)).hom) := by
      rw [HomologicalComplex.toCycles_cyclesIsoSc'_hom]
      exact h.epi_toCycles
    exact (epi_comp_iff_of_isIso (E.toCycles i (i + 1))
      (E.cyclesIsoSc' i (i + 1) (i + 2) (by simp) (by simp; omega)).hom).mp hepi
  let s := Projective.factorThru (𝟙 (E.cycles (i + 1))) (E.toCycles i (i + 1))
  have hs : s ≫ E.toCycles i (i + 1) = 𝟙 _ := Projective.factorThru_comp _ _
  let p : E.X i ⟶ E.X i := 𝟙 _ - E.toCycles i (i + 1) ≫ s
  have hp : p ≫ E.d i (i + 1) = 0 := by
    have hpt : p ≫ E.toCycles i (i + 1) = 0 := by
      dsimp only [p]
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs,
        Category.comp_id, sub_self]
    calc
      p ≫ E.d i (i + 1) = (p ≫ E.toCycles i (i + 1)) ≫ E.iCycles (i + 1) := by
        rw [Category.assoc, HomologicalComplex.toCycles_i]
      _ = 0 := by rw [hpt, zero_comp]
  let r : E.X i ⟶ E.cycles i := E.liftCycles p (i + 1) (by simp) hp
  have hir : E.iCycles i ≫ r = 𝟙 _ := by
    apply (cancel_mono (E.iCycles i)).mp
    dsimp only [r]
    rw [Category.assoc, HomologicalComplex.liftCycles_i, Category.id_comp]
    have hz : E.iCycles i ≫ E.toCycles i (i + 1) = 0 := by
      apply (cancel_mono (E.iCycles (i + 1))).mp
      simp
    simp [p, Preadditive.comp_sub, hz, ← Category.assoc]
  have hsplit : r.hom.comp (E.iCycles i).hom = LinearMap.id :=
    ModuleCat.hom_ext_iff.mp hir
  exact ⟨Module.Finite.of_surjective r.hom (fun x ↦
      ⟨E.iCycles i x, DFunLike.congr_fun hsplit x⟩),
    Module.Projective.of_split (E.iCycles i).hom r.hom hsplit⟩

/-- Descending from a strict upper bound, exactness above `b` makes the cycles at `b`
a finite projective direct summand. -/
theorem finite_projective_cycles_of_boundedAbove
    (E : CochainComplex (ModuleCat R) ℤ) (b : ℤ)
    (hbounded : ∃ n, E.IsStrictlyLE n)
    (hfinite : ∀ i, Module.Finite R (E.X i))
    (hprojective : ∀ i, Module.Projective R (E.X i))
    (hLE : E.IsLE b) :
    Module.Finite R (E.cycles b) ∧ Module.Projective R (E.cycles b) := by
  obtain ⟨n, hn⟩ := hbounded
  letI := hn
  letI := hLE
  have step : ∀ k : ℕ, ∀ i : ℤ, b ≤ i → n + 1 - k = i →
      Module.Finite R (E.cycles i) ∧ Module.Projective R (E.cycles i) := by
    intro k
    induction k with
    | zero =>
      intro i hi heq
      have hz := IsZero.of_mono (E.iCycles i)
        (E.isZero_of_isStrictlyLE n i (by omega))
      letI := ModuleCat.subsingleton_of_isZero hz
      exact ⟨inferInstance, inferInstance⟩
    | succ k ih =>
      intro i hi heq
      by_cases hin : n < i
      · have hz := IsZero.of_mono (E.iCycles i)
          (E.isZero_of_isStrictlyLE n i hin)
        letI := ModuleCat.subsingleton_of_isZero hz
        exact ⟨inferInstance, inferInstance⟩
      · have hnext := ih (i + 1) (by omega) (by push_cast at heq ⊢; omega)
        letI := hnext.2
        exact finite_projective_cycles_of_next E i (hfinite i) (hprojective i)
          inferInstance (E.exactAt_of_isLE b (i + 1) (by omega))
  by_cases hbn : b ≤ n + 1
  · exact step (n + 1 - b).toNat b le_rfl (by omega)
  · have hz := IsZero.of_mono (E.iCycles b)
      (E.isZero_of_isStrictlyLE n b (by omega))
    letI := ModuleCat.subsingleton_of_isZero hz
    exact ⟨inferInstance, inferInstance⟩

/-- Good upper truncation preserves finite projectivity when the omitted homology vanishes. -/
theorem truncLE_finite_projective
    (E : CochainComplex (ModuleCat R) ℤ) (b : ℤ)
    (hbounded : ∃ n, E.IsStrictlyLE n)
    (hfinite : ∀ i, Module.Finite R (E.X i))
    (hprojective : ∀ i, Module.Projective R (E.X i))
    (hLE : E.IsLE b) (i : ℤ) :
    Module.Finite R ((E.truncLE b).X i) ∧
      Module.Projective R ((E.truncLE b).X i) := by
  rcases lt_trichotomy i b with hi | heq | hi
  · letI := hfinite i
    letI := hprojective i
    exact ⟨Module.Finite.equiv (E.truncLEXIso b i hi).symm.toLinearEquiv,
      Module.Projective.of_equiv (E.truncLEXIso b i hi).symm.toLinearEquiv⟩
  · subst i
    have h := finite_projective_cycles_of_boundedAbove E b hbounded hfinite hprojective hLE
    letI := h.1
    letI := h.2
    exact ⟨Module.Finite.equiv (E.truncLEXIsoCycles b).symm.toLinearEquiv,
      Module.Projective.of_equiv (E.truncLEXIsoCycles b).symm.toLinearEquiv⟩
  · letI := ModuleCat.subsingleton_of_isZero
      ((E.truncLE b).isZero_of_isStrictlyLE b i hi)
    exact ⟨inferInstance, inferInstance⟩

end CochainComplex

namespace CochainComplex

variable {R : Type u} [CommRing R]

/-- The specified interval truncation. Its terms and differentials are the canonical good
truncations of `E`, independently of any existence or projectivity certificate. -/
def finiteProjectiveWindow (E : CochainComplex (ModuleCat R) ℤ) (a b : ℤ) :
    CochainComplex (ModuleCat R) ℤ :=
  (E.truncLE b).truncGE a

/-- The realization of the specified truncation inverts precisely the upper inclusion and lower
projection. Both quasi-isomorphism proofs come from mathlib's truncation API. -/
def finiteProjectiveWindowRealization
    (E : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    (hGE : E.IsGE a) (hLE : E.IsLE b) :
    DerivedCategory.Q.obj E ≅ DerivedCategory.Q.obj (E.finiteProjectiveWindow a b) := by
  letI := hGE
  letI := hLE
  haveI : IsIso (DerivedCategory.Q.map (E.ιTruncLE b)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) _).mpr inferInstance
  let eLE : DerivedCategory.Q.obj (E.truncLE b) ≅ DerivedCategory.Q.obj E :=
    asIso (DerivedCategory.Q.map (E.ιTruncLE b))
  haveI : (E.truncLE b).IsGE a :=
    (DerivedCategory.isGE_Q_obj_iff _ _).mp
      (DerivedCategory.TStructure.t.isGE_of_iso eLE.symm a)
  have hπ : IsIso (DerivedCategory.Q.map ((E.truncLE b).πTruncGE a)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) _).mpr inferInstance
  exact eLE.symm ≪≫ @asIso _ _ _ _ _ hπ

/-- The realization is characterized by the two canonical truncation maps. -/
theorem finiteProjectiveWindowRealization_hom_fac
    (E : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    (hGE : E.IsGE a) (hLE : E.IsLE b) :
    DerivedCategory.Q.map (E.ιTruncLE b) ≫
        (E.finiteProjectiveWindowRealization a b hGE hLE).hom =
      DerivedCategory.Q.map ((E.truncLE b).πTruncGE a) := by
  letI := hLE
  haveI : IsIso (DerivedCategory.Q.map (E.ιTruncLE b)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) _).mpr inferInstance
  change DerivedCategory.Q.map (E.ιTruncLE b) ≫
      (inv (DerivedCategory.Q.map (E.ιTruncLE b)) ≫
        DerivedCategory.Q.map ((E.truncLE b).πTruncGE a)) = _
  simp only [IsIso.hom_inv_id_assoc]

/-- Finite projectivity of a lower good truncation, including its finitely presented flat
endpoint. The upper bound is preserved even when the requested interval is empty. -/
theorem truncGE_isFiniteProjectiveIn
    (E : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    (hupper : E.IsStrictlyLE b)
    (hfinite : ∀ i, Module.Finite R (E.X i))
    (hprojective : ∀ i, Module.Projective R (E.X i))
    (hTor : DerivedCategory.HasTorAmplitudeGE R (DerivedCategory.Q.obj E) a) :
    (E.truncGE a).IsFiniteProjectiveIn a b := by
  letI := hupper
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    haveI : Epi ((E.πTruncGE a).f i) := by
      dsimp [CochainComplex.πTruncGE]
      infer_instance
    exact IsZero.of_epi ((E.πTruncGE a).f i)
      (E.isZero_of_isStrictlyLE b i hi)
  · intro i
    rcases lt_trichotomy i a with hi | heq | hi
    · letI := ModuleCat.subsingleton_of_isZero
        ((E.truncGE a).isZero_of_isStrictlyGE a i hi)
      exact ⟨inferInstance, inferInstance⟩
    · subst i
      letI := hfinite a
      letI := hprojective a
      letI := E.opcycles_finitePresentation_of_finite a (hfinite _)
        (Module.finitePresentation_of_projective R (E.X a))
      have hflat : HomologicalComplex.IsTermwiseFlat E := by
        intro i
        letI := hprojective i
        letI : Module.Flat R (E.X i) := inferInstance
        constructor
        rw [CategoryTheory.exactFunctor_iff]
        exact ((Functor.exact_tfae
          (MonoidalCategory.tensorRight (E.X i))).out 1 3).mp
          (Module.Flat.rTensor_shortComplex_exact (E.X i))
      letI := DerivedCategory.FlatCokernel.ofTorAmplitudeGE E a ⟨b, hupper⟩ hflat hTor
      letI : Module.Projective R (E.opcycles a) :=
        Module.Flat.projective_of_finitePresentation
      exact ⟨Module.Finite.equiv (E.truncGEXIsoOpcycles a).symm.toLinearEquiv,
        Module.Projective.of_equiv (E.truncGEXIsoOpcycles a).symm.toLinearEquiv⟩
    · letI := hfinite i
      letI := hprojective i
      exact ⟨Module.Finite.equiv (E.truncGEXIso a i hi).symm.toLinearEquiv,
        Module.Projective.of_equiv (E.truncGEXIso a i hi).symm.toLinearEquiv⟩

/-- Cutting a bounded-above finite-projective representative to its Tor-amplitude interval
preserves its finite projectivity. -/
theorem finiteProjectiveWindow_isFiniteProjectiveIn
    (E : CochainComplex (ModuleCat R) ℤ) (a b : ℤ)
    (hbounded : ∃ n, E.IsStrictlyLE n)
    (hfinite : ∀ i, Module.Finite R (E.X i))
    (hprojective : ∀ i, Module.Projective R (E.X i))
    (hTor : DerivedCategory.HasTorAmplitudeIn R (DerivedCategory.Q.obj E) a b) :
    (E.finiteProjectiveWindow a b).IsFiniteProjectiveIn a b := by
  have hLE : E.IsLE b :=
    (DerivedCategory.isLE_Q_obj_iff E b).mp
      (DerivedCategory.TorAmplitude.FlatComparison.isLE hTor.2)
  letI := hLE
  haveI : IsIso (DerivedCategory.Q.map (E.ιTruncLE b)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) _).mpr inferInstance
  have hfp := E.truncLE_finite_projective b hbounded hfinite hprojective hLE
  exact truncGE_isFiniteProjectiveIn (E.truncLE b) a b inferInstance
    (fun i ↦ (hfp i).1) (fun i ↦ (hfp i).2)
    (DerivedCategory.DerivedTensor.HasTorAmplitudeGE.ofIso hTor.1
      (asIso (DerivedCategory.Q.map (E.ιTruncLE b))).symm)

end CochainComplex

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R]

/-- The interval model is constructed by good truncations of the supplied representative.
No existence theorem for a second representative is used. -/
theorem exists_finiteProjective_model_of_boundedAbove
    {K : DerivedCategory (ModuleCat R)}
    (E : CochainComplex (ModuleCat R) ℤ) (e : K ≅ DerivedCategory.Q.obj E)
    (hbounded : ∃ n, E.IsStrictlyLE n)
    (hfinite : ∀ i, Module.Finite R (E.X i))
    (hprojective : ∀ i, Module.Projective R (E.X i))
    {a b : ℤ} (hTor : HasTorAmplitudeIn R K a b) :
    ∃ L : CochainComplex (ModuleCat R) ℤ,
      ∃ (_ : K ≅ DerivedCategory.Q.obj L), L.IsFiniteProjectiveIn a b := by
  have hTorE := DerivedTensor.HasTorAmplitudeIn.ofIso hTor e
  have hGE : E.IsGE a := (DerivedCategory.isGE_Q_obj_iff E a).mp
    (TorAmplitude.FlatComparison.isGE hTorE.1)
  have hLE : E.IsLE b := (DerivedCategory.isLE_Q_obj_iff E b).mp
    (TorAmplitude.FlatComparison.isLE hTorE.2)
  exact ⟨E.finiteProjectiveWindow a b,
    e ≪≫ E.finiteProjectiveWindowRealization a b hGE hLE,
    E.finiteProjectiveWindow_isFiniteProjectiveIn a b hbounded hfinite hprojective hTorE⟩

/-- A perfect object with Tor-amplitude in `[a,b]` admits a finite-projective representative
in that same interval, over any commutative ring. -/
theorem IsPerfect.exists_finiteProjective_model
    {K : DerivedCategory (ModuleCat R)} {a b : ℤ}
    (hK : K.IsPerfect) (hTor : HasTorAmplitudeIn R K a b) :
    ∃ L : CochainComplex (ModuleCat R) ℤ,
      ∃ (_ : K ≅ DerivedCategory.Q.obj L), L.IsFiniteProjectiveIn a b := by
  obtain ⟨E, e, hE⟩ := hK
  obtain ⟨c, d, hc, hd⟩ := hE.bounded
  exact exists_finiteProjective_model_of_boundedAbove E e ⟨d, hd⟩ hE.finite hE.projective hTor

end CategoryTheory.DerivedCategory
