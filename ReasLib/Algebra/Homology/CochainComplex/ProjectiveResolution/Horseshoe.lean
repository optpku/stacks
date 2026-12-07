module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Map
public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Map.Zero
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Horseshoe.Map

/-!
# Horseshoes for projective resolutions of cochain complexes

This file specializes the property-indexed bounded-above horseshoe API to projective objects.  The
reusable data and map constructions are owned by `Minus.TermsIn.QuasiIsoFrom.Horseshoe`; this leaf
retains the established projective-resolution names and the projective existence theorems.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.ProjectiveResolution

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A projective horseshoe is the projective specialization of the property-indexed bounded-above
horseshoe extending a prescribed resolution of the right term. -/
@[stacks 064C]
abbrev Horseshoe (S : ShortComplex (CochainComplex A ℤ))
    (P : ProjectiveResolution S.X₃) :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe S P

namespace Horseshoe

variable {S : ShortComplex (CochainComplex A ℤ)}
  {P : ProjectiveResolution S.X₃}

/-- Construct a projective horseshoe from the fields of the neutral property-indexed owner. -/
def mk (sourceShortExact : S.ShortExact)
    (leftResolution : ProjectiveResolution S.X₁) (middle : ProjectiveMinus A)
    (f : leftResolution.model ⟶ middle) (g : middle ⟶ P.model)
    (zero : f ≫ g = 0)
    (comparison : (ShortComplex.mk f g zero).map (ProjectiveMinus.ι A) ⟶ S)
    (comparison_left : comparison.τ₁ = leftResolution.π)
    (comparison_right : comparison.τ₃ = P.π)
    (shortExact : ((ShortComplex.mk f g zero).map (ProjectiveMinus.ι A)).ShortExact) :
    Horseshoe S P :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.mk sourceShortExact leftResolution middle f g zero
    comparison comparison_left comparison_right shortExact

/-- The source row of a projective horseshoe is short exact. -/
theorem sourceShortExact (H : Horseshoe S P) : S.ShortExact :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.sourceShortExact H

/-- The chosen projective resolution of the left term. -/
abbrev leftResolution (H : Horseshoe S P) : ProjectiveResolution S.X₁ :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.leftResolution H

/-- The middle bounded-above complex of projective objects. -/
abbrev middle (H : Horseshoe S P) : ProjectiveMinus A :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.middle H

/-- The left arrow of the projective resolving row. -/
abbrev f (H : Horseshoe S P) : H.leftResolution.model ⟶ H.middle :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.f H

/-- The right arrow of the projective resolving row. -/
abbrev g (H : Horseshoe S P) : H.middle ⟶ P.model :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.g H

/-- The two arrows of the projective resolving row have zero composite. -/
theorem zero (H : Horseshoe S P) : H.f ≫ H.g = 0 :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.zero H

/-- The comparison from the projective resolving row to the source row. -/
abbrev comparison (H : Horseshoe S P) :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison H

/-- The left component of the comparison is the chosen left-resolution comparison. -/
@[simp]
theorem comparison_left (H : Horseshoe S P) :
    H.comparison.τ₁ = H.leftResolution.π :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison_left H

/-- The right component of the comparison is the prescribed right-resolution comparison. -/
@[simp]
theorem comparison_right (H : Horseshoe S P) : H.comparison.τ₃ = P.π :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison_right H

/-- The projective resolving row is short exact after forgetting its bundled models. -/
theorem shortExact (H : Horseshoe S P) :
    ((ShortComplex.mk H.f H.g H.zero).map (ProjectiveMinus.ι A)).ShortExact :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.shortExact H

/-- The short exact upper resolving row of bounded-above termwise-projective complexes. -/
abbrev row (H : Horseshoe S P) : ShortComplex (ProjectiveMinus A) :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.row H

/-- The named resolving row remains short exact after forgetting to cochain complexes. -/
theorem row_shortExact (H : Horseshoe S P) :
    (H.row.map (ProjectiveMinus.ι A)).ShortExact :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.shortExact H

/-- The left object of the resolving row is the chosen left projective model. -/
@[simp]
theorem row_X₁ (H : Horseshoe S P) : H.row.X₁ = H.leftResolution.model := rfl

/-- The middle object of the resolving row is the horseshoe middle model. -/
@[simp]
theorem row_X₂ (H : Horseshoe S P) : H.row.X₂ = H.middle := rfl

/-- The right object of the resolving row is the prescribed projective model. -/
@[simp]
theorem row_X₃ (H : Horseshoe S P) : H.row.X₃ = P.model := rfl

/-- The left arrow of the resolving row is the horseshoe left model morphism. -/
@[simp]
theorem row_f (H : Horseshoe S P) : H.row.f = H.f := rfl

/-- The right arrow of the resolving row is the horseshoe right model morphism. -/
@[simp]
theorem row_g (H : Horseshoe S P) : H.row.g = H.g := rfl

/-- The comparison from the upper resolving row to the source row, expressed through `row`. -/
abbrev rowComparison (H : Horseshoe S P) : H.row.map (ProjectiveMinus.ι A) ⟶ S :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.rowComparison H

/-- The middle component of the projective horseshoe comparison. -/
abbrev middleComparison (H : Horseshoe S P) :
    (H.middle : CochainComplex A ℤ) ⟶ S.X₂ :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.middleComparison H

/-- The left component of the row comparison is the chosen left resolution comparison. -/
@[simp]
theorem rowComparison_τ₁ (H : Horseshoe S P) :
    H.rowComparison.τ₁ = H.leftResolution.π :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison_left H

/-- The middle component of the row comparison is the horseshoe middle comparison. -/
@[simp]
theorem rowComparison_τ₂ (H : Horseshoe S P) :
    H.rowComparison.τ₂ = H.middleComparison := rfl

/-- The right component of the row comparison is the prescribed resolution comparison. -/
@[simp]
theorem rowComparison_τ₃ (H : Horseshoe S P) : H.rowComparison.τ₃ = P.π :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison_right H

/-- The left comparison in a projective horseshoe is a quasi-isomorphism. -/
theorem leftComparison_quasiIso (H : Horseshoe S P) :
    QuasiIso H.comparison.τ₁ := by
  rw [Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison_left H]
  exact H.leftResolution.hw

/-- The right comparison in a projective horseshoe is a quasi-isomorphism. -/
theorem rightComparison_quasiIso (H : Horseshoe S P) :
    QuasiIso H.comparison.τ₃ := by
  rw [Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison_right H]
  exact P.hw

/-- The middle comparison in a projective horseshoe is a quasi-isomorphism. -/
theorem middleComparison_quasiIso (H : Horseshoe S P) :
    QuasiIso H.middleComparison := by
  have h₁ := H.leftComparison_quasiIso
  have h₃ := H.rightComparison_quasiIso
  change QuasiIso H.comparison.τ₂
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (HomologicalComplex.homologyMap H.comparison.τ₂ n) := by
    apply Abelian.mono_of_epi_of_mono_of_mono'' (k := 2) (by decide)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact
        (Minus.TermsIn.QuasiIsoFrom.Horseshoe.shortExact H) (n - 1) n (by simp))
      (HomologicalComplex.HomologySequence.composableArrows₅_exact
        (Minus.TermsIn.QuasiIsoFrom.Horseshoe.sourceShortExact H) (n - 1) n (by simp))
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ H.comparison
        (Minus.TermsIn.QuasiIsoFrom.Horseshoe.shortExact H)
        (Minus.TermsIn.QuasiIsoFrom.Horseshoe.sourceShortExact H) (n - 1) n (by simp))
      2 3 4 5 rfl rfl rfl rfl
    · change Epi (HomologicalComplex.homologyMap H.comparison.τ₃ (n - 1))
      infer_instance
    · change Mono (HomologicalComplex.homologyMap H.comparison.τ₁ n)
      infer_instance
    · change Mono (HomologicalComplex.homologyMap H.comparison.τ₃ n)
      infer_instance
  have he : Epi (HomologicalComplex.homologyMap H.comparison.τ₂ n) := by
    apply Abelian.epi_of_epi_of_epi_of_mono'' (k := 0) (by decide)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact
        (Minus.TermsIn.QuasiIsoFrom.Horseshoe.shortExact H) n (n + 1) (by simp))
      (HomologicalComplex.HomologySequence.composableArrows₅_exact
        (Minus.TermsIn.QuasiIsoFrom.Horseshoe.sourceShortExact H) n (n + 1) (by simp))
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ H.comparison
        (Minus.TermsIn.QuasiIsoFrom.Horseshoe.shortExact H)
        (Minus.TermsIn.QuasiIsoFrom.Horseshoe.sourceShortExact H) n (n + 1) (by simp))
      0 1 2 3 rfl rfl rfl rfl
    · change Epi (HomologicalComplex.homologyMap H.comparison.τ₁ n)
      infer_instance
    · change Epi (HomologicalComplex.homologyMap H.comparison.τ₃ n)
      infer_instance
    · change Mono (HomologicalComplex.homologyMap H.comparison.τ₁ (n + 1))
      infer_instance
  exact isIso_of_mono_of_epi _

/-- The projective resolution of the middle term supplied by a horseshoe. -/
abbrev middleResolution (H : Horseshoe S P) : ProjectiveResolution S.X₂ :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.middleResolution H

/-- The bundled model of the middle resolution is the horseshoe middle object. -/
@[simp]
theorem middleResolution_model (H : Horseshoe S P) :
    H.middleResolution.model = H.middle := rfl

/-- The underlying complex of the middle resolution is the horseshoe middle complex. -/
@[simp]
theorem middleResolution_complex (H : Horseshoe S P) :
    H.middleResolution.complex = (H.middle : CochainComplex A ℤ) := rfl

/-- The comparison map of the middle resolution is the horseshoe middle comparison. -/
@[simp]
theorem middleResolution_π (H : Horseshoe S P) :
    H.middleResolution.π = H.middleComparison := rfl

/-- The horseshoe left model morphism satisfies the comparison square over `S.f`. -/
@[reassoc]
theorem f_naturality (H : Horseshoe S P) :
    (ProjectiveMinus.ι A).map H.f ≫ H.middleResolution.π =
      H.leftResolution.π ≫ S.f := by
  have h := H.comparison.comm₁₂
  change H.comparison.τ₁ ≫ S.f =
    (ProjectiveMinus.ι A).map H.f ≫ H.comparison.τ₂ at h
  rw [Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison_left H] at h
  exact h.symm

/-- The left arrow of a projective horseshoe as a map of projective resolutions over `S.f`. -/
@[stacks 064C "left map of a projective horseshoe"]
abbrev leftMap (H : Horseshoe S P) : Map S.f H.leftResolution H.middleResolution :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.leftMap H

/-- The left resolution map retains the horseshoe left model morphism. -/
@[simp]
theorem leftMap_modelHom (H : Horseshoe S P) : H.leftMap.modelHom = H.f := rfl

/-- The underlying cochain map of the left resolution map is induced by the model inclusion. -/
@[simp]
theorem leftMap_hom (H : Horseshoe S P) :
    H.leftMap.hom = (ProjectiveMinus.ι A).map H.f := rfl

/-- The left resolution map commutes with the projective-resolution comparisons. -/
@[reassoc]
theorem leftMap_naturality (H : Horseshoe S P) :
    H.leftMap.hom ≫ H.middleResolution.π = H.leftResolution.π ≫ S.f := by
  rw [leftMap_hom H]
  exact H.f_naturality

/-- The horseshoe right model morphism satisfies the comparison square over `S.g`. -/
@[reassoc]
theorem g_naturality (H : Horseshoe S P) :
    (ProjectiveMinus.ι A).map H.g ≫ P.π = H.middleResolution.π ≫ S.g :=
  by
  have h := H.comparison.comm₂₃
  change H.comparison.τ₂ ≫ S.g =
    (ProjectiveMinus.ι A).map H.g ≫ H.comparison.τ₃ at h
  rw [Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison_right H] at h
  exact h.symm

/-- The right arrow of a projective horseshoe as a map of projective resolutions over `S.g`. -/
@[stacks 064C "right map of a projective horseshoe"]
abbrev rightMap (H : Horseshoe S P) : Map S.g H.middleResolution P :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.rightMap H

/-- The right resolution map retains the horseshoe right model morphism. -/
@[simp]
theorem rightMap_modelHom (H : Horseshoe S P) : H.rightMap.modelHom = H.g := rfl

/-- The underlying cochain map of the right resolution map is induced by the model inclusion. -/
@[simp]
theorem rightMap_hom (H : Horseshoe S P) :
    H.rightMap.hom = (ProjectiveMinus.ι A).map H.g := rfl

/-- The right resolution map commutes with the projective-resolution comparisons. -/
@[reassoc]
theorem rightMap_naturality (H : Horseshoe S P) :
    H.rightMap.hom ≫ P.π = H.middleResolution.π ≫ S.g := by
  rw [rightMap_hom H]
  exact H.g_naturality

/-- The two projective-resolution maps in a horseshoe compose to the zero map between its outer
resolutions, after reindexing along the zero relation of the source short complex. -/
@[simp]
theorem maps_comp (H : Horseshoe S P) :
    Map.reindex S.zero (Map.comp H.leftMap H.rightMap) =
      Map.zero H.leftResolution P := by
  have h : ∀ (m n : Map (0 : S.X₁ ⟶ S.X₃) H.leftResolution P),
      m.modelHom = n.modelHom → m = n := by
    rintro ⟨m, hm⟩ ⟨n, hn⟩ hmn
    cases hmn
    rfl
  apply h
  exact Minus.TermsIn.QuasiIsoFrom.Horseshoe.zero H

/-- The left comparison of short exact rows is a quasi-isomorphism if the middle and
right comparisons are quasi-isomorphisms. -/
private theorem quasiIso_left_of_shortExact
    {T U : ShortComplex (CochainComplex A ℤ)} (φ : T ⟶ U)
    (hT : T.ShortExact) (hU : U.ShortExact)
    (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) : QuasiIso φ.τ₁ := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hm : Mono (HomologicalComplex.homologyMap φ.τ₁ n) := by
    apply Abelian.mono_of_epi_of_mono_of_mono'' (k := 1) (by decide)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hT (n - 1) n (by simp))
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hU (n - 1) n (by simp))
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hT hU (n - 1) n (by simp))
      1 2 3 4 rfl rfl rfl rfl
    · change Epi (HomologicalComplex.homologyMap φ.τ₂ (n - 1))
      infer_instance
    · change Mono (HomologicalComplex.homologyMap φ.τ₃ (n - 1))
      infer_instance
    · change Mono (HomologicalComplex.homologyMap φ.τ₂ n)
      infer_instance
  have he : Epi (HomologicalComplex.homologyMap φ.τ₁ n) := by
    apply Abelian.epi_of_epi_of_epi_of_mono'' (k := 2) (by decide)
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hT (n - 1) n (by simp))
      (HomologicalComplex.HomologySequence.composableArrows₅_exact hU (n - 1) n (by simp))
      (HomologicalComplex.HomologySequence.mapComposableArrows₅ φ hT hU (n - 1) n (by simp))
      2 3 4 5 rfl rfl rfl rfl
    · change Epi (HomologicalComplex.homologyMap φ.τ₃ (n - 1))
      infer_instance
    · change Epi (HomologicalComplex.homologyMap φ.τ₂ n)
      infer_instance
    · change Mono (HomologicalComplex.homologyMap φ.τ₃ n)
      infer_instance
  exact isIso_of_mono_of_epi _

/-- A projective horseshoe can preserve a common strict upper bound on a prescribed right
resolution and the left source term. -/
@[stacks 064C]
theorem exists_strictlyLE [EnoughProjectives A] (hS : S.ShortExact)
    (P : ProjectiveResolution S.X₃) (b : ℤ)
    (hP : P.complex.IsStrictlyLE b)
    (h₁ : S.X₁.IsStrictlyLE b) :
    ∃ H : Horseshoe S P,
      (H.middle : CochainComplex A ℤ).IsStrictlyLE b ∧
        H.leftResolution.complex.IsStrictlyLE b := by
  classical
  letI := hS.mono_f
  letI := hS.epi_g
  letI := hP
  letI := h₁
  -- Pull back the source row along the prescribed right comparison.
  let D := Limits.pullback S.g P.π
  let i : S.X₁ ⟶ D := Limits.pullback.lift S.f 0 (by simp)
  let T : ShortComplex (CochainComplex A ℤ) :=
    ShortComplex.mk i (Limits.pullback.snd S.g P.π) (by simp [i, Limits.pullback.lift_snd])
  have hi : Mono i := by
    have : Mono (i ≫ Limits.pullback.fst S.g P.π) := by
      simpa [i, Limits.pullback.lift_fst] using hS.mono_f
    exact mono_of_mono i (Limits.pullback.fst S.g P.π)
  have hT : T.ShortExact := by
    refine { exact := T.exact_of_f_is_kernel ?_, mono_f := hi, epi_g := inferInstance }
    refine Limits.KernelFork.IsLimit.ofι' i T.zero (fun k hk => ?_)
    have hk' : (k ≫ Limits.pullback.fst S.g P.π) ≫ S.g = 0 := by
      rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hk, Limits.zero_comp]
    refine ⟨hS.exact.lift _ hk', ?_⟩
    apply Limits.pullback.hom_ext
    · simp [i, Limits.pullback.lift_fst]
    · simpa [i, Limits.pullback.lift_snd] using hk.symm
  have hD : D.IsStrictlyLE b := by
    rw [isStrictlyLE_iff]
    intro n hn
    have ht := hT.map_of_exact (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
    exact ht.exact.isZero_X₂
      ((S.X₁.isZero_of_isStrictlyLE b n hn).eq_of_src _ _)
      ((P.complex.isZero_of_isStrictlyLE b n hn).eq_of_tgt _ _)
  -- Resolve the pullback by a termwise epimorphic projective resolution.
  obtain ⟨Q, hQ, hQepi⟩ := ProjectiveResolution.exists_strictlyLE_with_termwise_epi b hD
  let q : Q.complex ⟶ P.complex := Q.π ≫ T.g
  have hqepi (n : ℤ) : Epi (q.f n) := by
    have := hQepi n
    have := (hT.map_of_exact (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).epi_g
    dsimp [q]
    infer_instance
  have : Epi q := HomologicalComplex.epi_of_epi_f q hqepi
  let L := Limits.kernel q
  let U : ShortComplex (CochainComplex A ℤ) :=
    ShortComplex.mk (Limits.kernel.ι q) q (Limits.kernel.condition q)
  have hU : U.ShortExact :=
    { exact := U.exact_of_f_is_kernel (Limits.kernelIsKernel q)
      mono_f := inferInstance
      epi_g := inferInstance }
  have hL : L.IsStrictlyLE b := by
    letI := hQ
    rw [isStrictlyLE_iff]
    intro n hn
    have := (hU.map_of_exact (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).mono_f
    exact Limits.IsZero.of_mono ((Limits.kernel.ι q).f n)
      (Q.complex.isZero_of_isStrictlyLE b n hn)
  have hLproj (n : ℤ) : Projective (L.X n) := by
    let V := U.map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
    have hV : V.ShortExact := hU.map_of_exact _
    letI : Projective V.X₃ := P.projective n
    let σ := hV.splittingOfProjective
    exact (show Retract (L.X n) (Q.complex.X n) from
      { i := V.f, r := σ.r, retract := σ.f_r }).projective
  have hz : (Limits.kernel.ι q ≫ Q.π) ≫ T.g = 0 := by
    simpa [q, Category.assoc] using Limits.kernel.condition q
  let φ : U ⟶ T :=
    { τ₁ := hT.exact.lift _ hz
      τ₂ := Q.π
      τ₃ := 𝟙 _
      comm₁₂ := by simp [U]
      comm₂₃ := by simp [U, q] }
  have hφ : QuasiIso φ.τ₁ :=
    quasiIso_left_of_shortExact φ hU hT Q.hw (by dsimp [φ]; infer_instance)
  let M : ProjectiveMinus A := ⟨⟨L, ⟨b, hL⟩⟩, hLproj⟩
  let R : ProjectiveResolution S.X₁ := ProjectiveResolution.mk M φ.τ₁ hφ
  let f : R.model ⟶ Q.model := (ProjectiveMinus.ι A).preimage (Limits.kernel.ι q)
  let g : Q.model ⟶ P.model := (ProjectiveMinus.ι A).preimage q
  have hfg : f ≫ g = 0 := by
    apply (ProjectiveMinus.ι A).map_injective
    dsimp only [f, g]
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_zero]
    exact Limits.kernel.condition q
  let ψ : T ⟶ S :=
    { τ₁ := 𝟙 _
      τ₂ := Limits.pullback.fst S.g P.π
      τ₃ := P.π
      comm₁₂ := by simp [T, i, Limits.pullback.lift_fst]
      comm₂₃ := Limits.pullback.condition }
  let comparison : (ShortComplex.mk f g hfg).map (ProjectiveMinus.ι A) ⟶ S :=
    { τ₁ := φ.τ₁
      τ₂ := Q.π ≫ ψ.τ₂
      τ₃ := P.π
      comm₁₂ := by
        change φ.τ₁ ≫ S.f = (ProjectiveMinus.ι A).map f ≫ (Q.π ≫ ψ.τ₂)
        dsimp only [f]
        rw [Functor.map_preimage]
        change φ.τ₁ ≫ S.f = U.f ≫ (φ.τ₂ ≫ ψ.τ₂)
        rw [← Category.assoc, ← φ.comm₁₂, Category.assoc]
        change φ.τ₁ ≫ S.f = φ.τ₁ ≫ (i ≫ Limits.pullback.fst S.g P.π)
        rw [show i ≫ Limits.pullback.fst S.g P.π = S.f from
          Limits.pullback.lift_fst _ _ _]
      comm₂₃ := by
        change (Q.π ≫ ψ.τ₂) ≫ S.g = (ProjectiveMinus.ι A).map g ≫ P.π
        dsimp only [g]
        rw [Functor.map_preimage]
        simpa [φ, ψ, U, Category.assoc] using (φ ≫ ψ).comm₂₃ }
  have hupper : ((ShortComplex.mk f g hfg).map (ProjectiveMinus.ι A)).ShortExact := by
    let e : (ShortComplex.mk f g hfg).map (ProjectiveMinus.ι A) ≅ U :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by
          change 𝟙 _ ≫ Limits.kernel.ι q = (ProjectiveMinus.ι A).map f ≫ 𝟙 _
          dsimp only [f]
          rw [Category.id_comp, Category.comp_id, Functor.map_preimage])
        (by
          change 𝟙 _ ≫ q = (ProjectiveMinus.ι A).map g ≫ 𝟙 _
          dsimp only [g]
          rw [Category.id_comp, Category.comp_id, Functor.map_preimage])
    exact ShortComplex.shortExact_of_iso e.symm hU
  exact ⟨mk hS R Q.model f g hfg comparison rfl rfl hupper, hQ, hL⟩

/-- A projective horseshoe exists with any prescribed right projective resolution when the source
row is short exact and its left term is bounded above. -/
@[stacks 064C]
theorem nonempty [EnoughProjectives A] (hS : S.ShortExact)
    (P : ProjectiveResolution S.X₃) (h₁ : CochainComplex.minus A S.X₁) :
    Nonempty (Horseshoe S P) := by
  obtain ⟨bP, hP⟩ := ProjectiveResolution.exists_isStrictlyLE P
  obtain ⟨a, h₁a⟩ := h₁
  letI : P.complex.IsStrictlyLE bP := hP
  letI : S.X₁.IsStrictlyLE a := h₁a
  let b := max a bP
  obtain ⟨H, _⟩ := exists_strictlyLE hS P b
    (P.complex.isStrictlyLE_of_le bP b (le_max_right _ _))
    (S.X₁.isStrictlyLE_of_le a b (le_max_left _ _))
  exact ⟨H⟩

end Horseshoe

/-- A bounded-above short exact row admits a projective horseshoe together with its right
projective resolution. -/
@[stacks 064C]
theorem exists_horseshoe [EnoughProjectives A]
    (S : ShortComplex (CochainComplex A ℤ)) (hS : S.ShortExact)
    (h₁ : CochainComplex.minus A S.X₁) (h₃ : CochainComplex.minus A S.X₃) :
    Nonempty (Σ P : ProjectiveResolution S.X₃, Horseshoe S P) := by
  obtain ⟨b, h₃b⟩ := h₃
  obtain ⟨P, hP, _⟩ := ProjectiveResolution.exists_strictlyLE_with_termwise_epi b h₃b
  obtain ⟨H⟩ := Horseshoe.nonempty hS P h₁
  exact ⟨⟨P, H⟩⟩

/-- A bounded-above short exact row admits an upper resolving row and a comparison whose three
comparison components are quasi-isomorphisms. -/
@[stacks 064C "row-level projective horseshoe existence"]
theorem exists_horseshoe_row [EnoughProjectives A]
    (S : ShortComplex (CochainComplex A ℤ)) (hS : S.ShortExact)
    (h₁ : CochainComplex.minus A S.X₁) (h₃ : CochainComplex.minus A S.X₃) :
    ∃ (row : ShortComplex (ProjectiveMinus A))
      (comparison : row.map (ProjectiveMinus.ι A) ⟶ S),
      (row.map (ProjectiveMinus.ι A)).ShortExact ∧
        QuasiIso comparison.τ₁ ∧ QuasiIso comparison.τ₂ ∧ QuasiIso comparison.τ₃ := by
  obtain ⟨P, H⟩ := exists_horseshoe S hS h₁ h₃
  exact ⟨H.row, H.rowComparison, H.row_shortExact,
    H.leftComparison_quasiIso, H.middleComparison_quasiIso, H.rightComparison_quasiIso⟩

/-- The row-level projective horseshoe can be chosen zero above degree zero when both outer
complexes are zero above degree zero. -/
@[stacks 064C "strictly nonpositive row-level projective horseshoe"]
theorem exists_horseshoe_row_strictlyLE_zero [EnoughProjectives A]
    (S : ShortComplex (CochainComplex A ℤ)) (hS : S.ShortExact)
    (h₁ : S.X₁.IsStrictlyLE 0) (h₃ : S.X₃.IsStrictlyLE 0) :
    ∃ (row : ShortComplex (ProjectiveMinus A))
      (comparison : row.map (ProjectiveMinus.ι A) ⟶ S),
      (row.map (ProjectiveMinus.ι A)).ShortExact ∧
        QuasiIso comparison.τ₁ ∧ QuasiIso comparison.τ₂ ∧ QuasiIso comparison.τ₃ ∧
        (row.X₁ : CochainComplex A ℤ).IsStrictlyLE 0 ∧
        (row.X₂ : CochainComplex A ℤ).IsStrictlyLE 0 ∧
        (row.X₃ : CochainComplex A ℤ).IsStrictlyLE 0 := by
  obtain ⟨P, hP, _⟩ := ProjectiveResolution.exists_strictlyLE_with_termwise_epi 0 h₃
  obtain ⟨H, h₂, h₁'⟩ := Horseshoe.exists_strictlyLE hS P 0 hP h₁
  exact ⟨H.row, H.rowComparison, H.row_shortExact,
    H.leftComparison_quasiIso, H.middleComparison_quasiIso, H.rightComparison_quasiIso,
    h₁', h₂, hP⟩

end CochainComplex.ProjectiveResolution
