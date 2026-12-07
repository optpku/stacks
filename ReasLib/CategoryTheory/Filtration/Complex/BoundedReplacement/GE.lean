module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.Support
public import ReasLib.CategoryTheory.Filtration.Complex.Computation
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import ReasLib.CategoryTheory.Filtration.Strict.FiniteKernelCokernel
public import ReasLib.CategoryTheory.Filtration.KernelCokernel.Universal
public import ReasLib.CategoryTheory.Filtration.Strict.Homology
public import ReasLib.CategoryTheory.Filtration.Strict.Exact
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower Truncation of Filtered Complexes

This file constructs the filtered analogue of good lower truncation.  At the cutoff it uses the
canonical filtered cokernel, so the object, differential, projection, and descent map are genuine
data.  Finiteness, support, and associated-graded quasi-isomorphism are exposed separately.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory ZeroObject

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe v u

namespace CategoryTheory.FilteredComplex

open DecreasingFilteredObject

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace TruncGE

/-- The degree-`n` filtered object in the good lower truncation at `a`. -/
@[stacks 05S5 "filtered lower truncation"]
noncomputable def obj (K : FilteredComplex A) (a n : ℤ) : DecreasingFilteredObject A :=
  if _ : n < a then 0
  else if _ : n = a then Hom.cokernel (K.d (a - 1) a)
  else K.X n

/-- Below the cutoff, the good lower truncation is zero. -/
@[stacks 05S5 "filtered lower truncation", simp]
theorem obj_eq_zero (K : FilteredComplex A) (a n : ℤ) (hn : n < a) :
    obj K a n = 0 := by
  simp only [obj, dif_pos hn]

/-- At the cutoff, the good lower truncation is the filtered cokernel of the incoming
differential. -/
@[stacks 05S5 "filtered lower truncation", simp]
theorem obj_eq_cokernel (K : FilteredComplex A) (a n : ℤ) (hn : n = a) :
    obj K a n = Hom.cokernel (K.d (a - 1) a) := by
  subst n
  simp only [obj, lt_self_iff_false, ↓reduceDIte]

/-- Above the cutoff, the good lower truncation retains the original filtered object. -/
@[stacks 05S5 "filtered lower truncation", simp]
theorem obj_eq_self (K : FilteredComplex A) (a n : ℤ) (hn : a < n) :
    obj K a n = K.X n := by
  simp only [obj, dif_neg (not_lt_of_ge hn.le), dif_neg (ne_of_gt hn)]

/-- A cochain differential starting at the cutoff ends strictly above it. -/
theorem target_gt (a i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) (hi : i = a) :
    a < j := by
  change i + 1 = j at hij
  omega

/-- A cochain differential starting above the cutoff also ends above it. -/
theorem target_gt_of_gt (a i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) (hi : a < i) :
    a < j := by
  change i + 1 = j at hij
  omega

/-- The incoming cutoff differential composes trivially with every outgoing differential. -/
theorem cutoff_comp (K : FilteredComplex A) (a j : ℤ) :
    K.d (a - 1) a ≫ K.d a j = 0 := by
  exact K.d_comp_d _ _ _

/-- The differential on the good lower truncation. -/
@[stacks 05S5 "filtered lower truncation"]
noncomputable def d (K : FilteredComplex A) (a i j : ℤ) : obj K a i ⟶ obj K a j :=
  if hij : (ComplexShape.up ℤ).Rel i j then
    if hi : i = a then
      eqToHom (obj_eq_cokernel K a i hi) ≫
        Hom.cokernelDesc (K.d (a - 1) a) (K.d a j) (cutoff_comp K a j) ≫
        eqToHom (obj_eq_self K a j (target_gt a i j hij hi)).symm
    else if hai : a < i then
      eqToHom (obj_eq_self K a i hai) ≫ K.d i j ≫
        eqToHom (obj_eq_self K a j (target_gt_of_gt a i j hij hai)).symm
    else 0
  else 0

/-- The lower-truncation differential vanishes away from the cochain shape. -/
theorem shape (K : FilteredComplex A) (a i j : ℤ)
    (hij : ¬ (ComplexShape.up ℤ).Rel i j) : d K a i j = 0 := by
  simp only [d, dif_neg hij]

/-- Consecutive lower-truncation differentials compose to zero. -/
theorem d_comp_d (K : FilteredComplex A) (a i j k : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) (hjk : (ComplexShape.up ℤ).Rel j k) :
    d K a i j ≫ d K a j k = 0 := by
  change i + 1 = j at hij
  change j + 1 = k at hjk
  subst j
  subst k
  rcases lt_trichotomy i a with hi | heq | hi
  · simp [d, ne_of_lt hi, not_lt_of_gt hi]
  · subst i
    have hnext : a < a + 1 := by omega
    have hnext' : a < a + 1 + 1 := by omega
    simp [d, hnext, hnext', Category.assoc]
    apply Hom.cokernel_hom_ext (K.d (a - 1) a)
    simp only [Category.assoc, Hom.toCokernel_cokernelDesc_assoc, K.d_comp_d,
      comp_zero, zero_comp]
    rw [← Category.assoc, K.d_comp_d, zero_comp]
  · have hnext : a < i + 1 := by omega
    simp [d, ne_of_gt hi, ne_of_gt hnext, hi, hnext, Category.assoc, K.d_comp_d]

end TruncGE

/-- The good lower truncation of a filtered cochain complex. -/
@[stacks 05S5 "filtered lower truncation"]
noncomputable def truncGE (K : FilteredComplex A) (a : ℤ) : FilteredComplex A where
  X := TruncGE.obj K a
  d := TruncGE.d K a
  shape := TruncGE.shape K a
  d_comp_d' := TruncGE.d_comp_d K a

namespace TruncGE

/-- Evaluation of good lower truncation on an object degree. -/
@[stacks 05S5 "filtered lower truncation", simp]
theorem complex_X (K : FilteredComplex A) (a n : ℤ) :
    (truncGE K a).X n = obj K a n := rfl

/-- Evaluation of the good lower-truncation differential. -/
@[stacks 05S5 "filtered lower truncation", simp]
theorem complex_d (K : FilteredComplex A) (a i j : ℤ) :
    (truncGE K a).d i j = d K a i j := rfl

/-- The degreewise component of the canonical projection to good lower truncation. -/
@[stacks 05S5 "filtered lower truncation projection"]
noncomputable def πComponent (K : FilteredComplex A) (a n : ℤ) : K.X n ⟶ obj K a n :=
  if _ : n < a then 0
  else if hna : n = a then
    eqToHom (congrArg (fun m : ℤ ↦ K.X m) hna) ≫ Hom.toCokernel (K.d (a - 1) a) ≫
      eqToHom (obj_eq_cokernel K a n hna).symm
  else if han : a < n then eqToHom (obj_eq_self K a n han).symm
  else 0

/-- The lower-truncation projection commutes with differentials. -/
theorem π_comm (K : FilteredComplex A) (a i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    πComponent K a i ≫ d K a i j = K.d i j ≫ πComponent K a j := by
  change i + 1 = j at hij
  subst j
  rcases lt_trichotomy i a with hi | rfl | hi
  · by_cases hnext : i + 1 < a
    · simp [πComponent, d, hi, hnext, not_lt_of_gt hi, ne_of_lt hi]
    · have heq : i = a - 1 := by omega
      subst i
      have hlt : a - 1 < a := by omega
      simp only [πComponent, d, dif_pos hlt]
      apply Hom.ext
      simp [Hom.toCokernel, DecreasingFilteredObject.toPushforward, Category.assoc]
      change 0 = (K.d (a - 1) a).hom ≫
        Limits.cokernel.π (K.d (a - 1) a).hom ≫ _
      rw [← Category.assoc, Limits.cokernel.condition, zero_comp]
  · simp [πComponent, d, Category.assoc]
  · have hnext : a < i + 1 := by omega
    simp [πComponent, d, hi, hnext, not_lt_of_gt hi, ne_of_gt hi,
      not_lt_of_gt hnext, ne_of_gt hnext, Category.assoc]

end TruncGE

/-- The canonical projection from a filtered complex to its good lower truncation. -/
@[stacks 05S5 "filtered lower truncation projection"]
noncomputable def πTruncGE (K : FilteredComplex A) (a : ℤ) : K ⟶ truncGE K a where
  f := TruncGE.πComponent K a
  comm' := TruncGE.π_comm K a

namespace TruncGE

/-- Evaluation of the canonical lower-truncation projection in one degree. -/
@[stacks 05S5 "filtered lower truncation projection", simp]
theorem π_f (K : FilteredComplex A) (a n : ℤ) :
    (πTruncGE K a).f n = πComponent K a n := rfl

/-- Good lower truncation preserves termwise finite filtrations. -/
@[stacks 05S5 "filtered lower truncation"]
theorem finite (K : FilteredComplex A) (hK : K.HasFiniteFiltrations) (a : ℤ) :
    (truncGE K a).HasFiniteFiltrations := by
  intro n
  change (obj K a n).IsFinite
  unfold obj
  split_ifs
  · exact DecreasingFilteredObject.isFinite_zero
  · obtain ⟨l, u, hl, hu⟩ := hK a
    refine ⟨l, u, ?_, ?_⟩
    · change (Subobject.«exists» (Limits.cokernel.π (K.d (a - 1) a).hom)).obj
        ((K.X a).filtration.stage l) = ⊤
      rw [hl]
      let F := Subobject.imageFactorisation (Limits.cokernel.π (K.d (a - 1) a).hom) ⊤
      haveI : Epi F.F.m := epi_of_epi_fac F.F.fac
      apply (Subobject.isIso_arrow_iff_eq_top _).1
      exact isIso_of_mono_of_epi F.F.m
    · change (Subobject.«exists» (Limits.cokernel.π (K.d (a - 1) a).hom)).obj
        ((K.X a).filtration.stage u) = ⊥
      rw [hu]
      apply le_antisymm _ bot_le
      exact leOfHom (((Subobject.existsPullbackAdj _).homEquiv ⊥ ⊥).symm
        (homOfLE bot_le))
  · exact hK n

/-- Good lower truncation is strictly bounded below after forgetting the filtration. -/
@[stacks 05S5 "filtered lower truncation"]
theorem isStrictlyGE (K : FilteredComplex A) (a : ℤ) :
    (truncGE K a).underlying.IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  change IsZero (obj K a n).obj
  rw [obj_eq_zero K a n hn]
  exact (DecreasingFilteredObject.forget : DecreasingFilteredObject A ⥤ A).map_isZero
    (isZero_zero (DecreasingFilteredObject A))

/-- Good lower truncation preserves a strict upper bound. -/
@[stacks 05S5 "filtered lower truncation"]
theorem isStrictlyLE (K : FilteredComplex A) (a b : ℤ)
    (hK : K.underlying.IsStrictlyLE b) :
    (truncGE K a).underlying.IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff] at hK ⊢
  intro n hn
  change IsZero (obj K a n).obj
  by_cases hna : n < a
  · rw [obj_eq_zero K a n hna]
    exact (DecreasingFilteredObject.forget : DecreasingFilteredObject A ⥤ A).map_isZero
      (isZero_zero (DecreasingFilteredObject A))
  · by_cases hna' : n = a
    · subst n
      rw [obj_eq_cokernel K a a rfl]
      change IsZero (Limits.cokernel (K.d (a - 1) a).hom)
      exact IsZero.of_epi (cokernel.π (K.d (a - 1) a).hom) (hK a hn)
    · rw [obj_eq_self K a n (by omega)]
      exact hK n hn

private theorem quasiIso_of_cokernel {S T : ShortComplex A} (φ : S ⟶ T)
    (hf : T.f = 0) (w : S.f ≫ φ.τ₂ = 0)
    (hp : IsColimit (CokernelCofork.ofπ φ.τ₂ w)) [IsIso φ.τ₃] :
    ShortComplex.QuasiIso φ := by
  let d := hp.desc (CokernelCofork.ofπ S.g S.zero)
  have hd : φ.τ₂ ≫ d = S.g := hp.fac _ WalkingParallelPair.one
  have hu : d ≫ φ.τ₃ = T.g := by
    apply Cofork.IsColimit.hom_ext hp
    change φ.τ₂ ≫ (d ≫ φ.τ₃) = φ.τ₂ ≫ T.g
    rw [← Category.assoc, hd, φ.comm₂₃]
  let h₂ := ShortComplex.RightHomologyData.ofHasKernel T hf
  let h₁ : S.RightHomologyData :=
    { Q := T.X₂
      H := kernel T.g
      p := φ.τ₂
      ι := kernel.ι T.g
      wp := w
      hp := hp
      wι := by
        apply (cancel_mono φ.τ₃).1
        change (kernel.ι T.g ≫ d) ≫ φ.τ₃ = 0 ≫ _
        rw [zero_comp, Category.assoc, hu, kernel.condition]
      hι := KernelFork.isLimitOfIsLimitOfIff' (kernelIsKernel T.g) d (by
        intro W z
        rw [← cancel_mono φ.τ₃, zero_comp, Category.assoc, hu]) }
  let γ : ShortComplex.RightHomologyMapData φ h₁ h₂ :=
    { φQ := 𝟙 _
      φH := 𝟙 _
      commp := by simp [h₁, h₂, ShortComplex.RightHomologyData.ofHasKernel,
        ShortComplex.RightHomologyData.ofIsLimitKernelFork]
      commg' := by
        change 𝟙 _ ≫ h₂.g' = d ≫ φ.τ₃
        rw [Category.id_comp, hu]
        exact ShortComplex.RightHomologyData.ofIsLimitKernelFork_g' _ _ _ _
      commι := by simp [h₁, h₂, ShortComplex.RightHomologyData.ofHasKernel,
        ShortComplex.RightHomologyData.ofIsLimitKernelFork] }
  exact γ.quasiIso_iff.2 (by change IsIso (𝟙 _); infer_instance)

set_option maxHeartbeats 4000000 in
/-- Under lower cohomological boundedness of the associated graded complex, the canonical lower
truncation projection is a filtered quasi-isomorphism. -/
@[stacks 05S5 "filtered lower truncation quasi-isomorphism"]
theorem quasiIso_π (K : FilteredComplex A) (hKfin : K.HasFiniteFiltrations) (a : ℤ)
    (hK : K.associatedGraded.IsGE a) :
    QuasiIso (associatedGradedMap (πTruncGE K a)) := by
  let F : DecreasingFilteredObject A ⥤ GradedObject ℤ A := DecreasingFilteredObject.associatedGradedFunctor
  have hs : Hom.Strict (K.d (a - 1) a) := by
    let S := K.sc' (a - 2) (a - 1) a
    have hex := (CochainComplex.isGE_iff K.associatedGraded a).1 hK (a - 1) (by omega)
    have hex' : (S.map F).Exact :=
      (HomologicalComplex.exactAt_iff' K.associatedGraded (a - 2) (a - 1) a (by simp <;> omega) (by simp <;> omega)).1 hex
    exact ShortComplex.Filtered.AssociatedGraded.strict_g (S := S)
      (hKfin (a - 2)) (hKfin (a - 1)) (hKfin a) hex'
  have hiso (m : ℤ) (hm : a < m) : IsIso (F.map (TruncGE.πComponent K a m)) := by
    simp only [TruncGE.πComponent, dif_neg (by omega : ¬ m < a),
      dif_neg (by omega : ¬ m = a), dif_pos hm]
    infer_instance
  have hepi (m : ℤ) (hm : a ≤ m) : Epi (F.map (TruncGE.πComponent K a m)) := by
    by_cases ha : m = a
    · subst m
      haveI : Epi (F.map (Hom.toCokernel (K.d (a - 1) a))) :=
        Hom.Graded.Cokernel.associated_epi (K.d (a - 1) a)
      simp only [TruncGE.πComponent, lt_self_iff_false, ↓reduceDIte, eqToHom_refl,
        Category.id_comp, Functor.map_comp]
      infer_instance
    · letI := hiso m (by omega)
      infer_instance
  rw [_root_.quasiIso_iff]
  intro n
  by_cases hn : n < a
  · have he := (CochainComplex.isGE_iff K.associatedGraded a).1 hK n hn
    apply (_root_.quasiIsoAt_iff_exactAt _ n he).2
    apply HomologicalComplex.ExactAt.of_isZero
    change IsZero (F.obj (TruncGE.obj K a n))
    rw [TruncGE.obj_eq_zero K a n hn]
    exact F.map_isZero (isZero_zero (DecreasingFilteredObject A))
  · rw [_root_.quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
    let φ := (HomologicalComplex.shortComplexFunctor' (GradedObject ℤ A)
      (ComplexShape.up ℤ) (n - 1) n (n + 1)).map (associatedGradedMap (πTruncGE K a))
    change ShortComplex.QuasiIso φ
    by_cases hna : n = a
    · subst n
      have hf : ((truncGE K a).associatedGraded.sc' (a - 1) a (a + 1)).f = 0 := by
        apply IsZero.eq_of_src
        change IsZero (F.obj (TruncGE.obj K a (a - 1)))
        rw [TruncGE.obj_eq_zero K a (a - 1) (by omega)]
        exact F.map_isZero (isZero_zero (DecreasingFilteredObject A))
      have w : ((K.associatedGraded.sc' (a - 1) a (a + 1)).f) ≫ φ.τ₂ = 0 := by
        calc
          _ = φ.τ₁ ≫ ((truncGE K a).associatedGraded.sc' (a - 1) a (a + 1)).f := φ.comm₁₂.symm
          _ = 0 := by rw [hf, comp_zero]
      haveI : IsIso φ.τ₃ := hiso (a + 1) (by omega)
      apply quasiIso_of_cokernel φ hf w
      let e := F.mapIso (eqToIso (TruncGE.obj_eq_cokernel K a a rfl).symm)
      have he : φ.τ₂ = Hom.associatedGradedMap (Hom.toCokernel (K.d (a - 1) a)) ≫ e.hom := by
        change F.map (TruncGE.πComponent K a a) = _
        simp only [TruncGE.πComponent, lt_self_iff_false, ↓reduceDIte, eqToHom_refl,
          Category.id_comp, Functor.map_comp]
        rfl
      exact (Hom.Graded.Cokernel.associated_isColimit_of_strict (K.d (a - 1) a) hs).ofIsoColimit
        (Cofork.ext e (by simpa only [CokernelCofork.π_ofπ] using he.symm))
    · haveI : Epi φ.τ₁ := hepi (n - 1) (by omega)
      haveI : IsIso φ.τ₂ := hiso n (by omega)
      haveI : IsIso φ.τ₃ := hiso (n + 1) (by omega)
      exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

/-- The incoming differential is killed by any map to a complex strictly bounded below at the
cutoff. -/
theorem incoming_comp {K L : FilteredComplex A} (a : ℤ) (f : K ⟶ L)
    (hL : L.underlying.IsStrictlyGE a) :
    K.d (a - 1) a ≫ f.f a = 0 := by
  letI := hL
  have hz := L.underlying.isZero_of_isStrictlyGE a (a - 1) (by omega)
  change IsZero (L.X (a - 1)).obj at hz
  have hd : L.d (a - 1) a = 0 := by
    apply Hom.ext
    exact hz.eq_of_src _ _
  rw [← f.comm, hd, comp_zero]

/-- The degreewise component of descent through good lower truncation. -/
@[stacks 05S5 "filtered lower truncation descent"]
noncomputable def descComponent {K L : FilteredComplex A} (a : ℤ) (f : K ⟶ L)
    (hL : L.underlying.IsStrictlyGE a) (n : ℤ) : obj K a n ⟶ L.X n :=
  if _ : n < a then 0
  else if hna : n = a then
    eqToHom (obj_eq_cokernel K a n hna) ≫
      Hom.cokernelDesc (K.d (a - 1) a) (f.f a) (incoming_comp a f hL) ≫
      eqToHom (congrArg (fun m : ℤ ↦ L.X m) hna).symm
  else if han : a < n then eqToHom (obj_eq_self K a n han) ≫ f.f n
  else 0

/-- Descent through good lower truncation commutes with differentials. -/
theorem desc_comm {K L : FilteredComplex A} (a : ℤ) (f : K ⟶ L)
    (hL : L.underlying.IsStrictlyGE a) (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    d K a i j ≫ descComponent a f hL j = descComponent a f hL i ≫ L.d i j := by
  change i + 1 = j at hij
  subst j
  rcases lt_trichotomy i a with hi | heq | hi
  · have hz : IsZero (obj K a i) := by
      rw [obj_eq_zero K a i hi]
      exact isZero_zero _
    exact hz.eq_of_src _ _
  · subst i
    have hnext : a < a + 1 := by omega
    simp [d, descComponent, hnext, Category.assoc]
    apply (cancel_epi (eqToHom (obj_eq_cokernel K a a rfl).symm)).1
    simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    apply Hom.cokernel_hom_ext (K.d (a - 1) a)
    simpa only [Category.assoc, Hom.toCokernel_cokernelDesc_assoc] using
      (f.comm a (a + 1)).symm
  · have hnext : a < i + 1 := by omega
    simpa [d, descComponent, hi, hnext, ne_of_gt hi, ne_of_gt hnext,
      not_lt_of_gt hi, not_lt_of_gt hnext, Category.assoc] using
      (f.comm i (i + 1)).symm

/-- Any map to a complex strictly bounded below at `a` descends through good lower truncation. -/
@[stacks 05S5 "filtered lower truncation descent"]
noncomputable def desc {K L : FilteredComplex A} (a : ℤ) (f : K ⟶ L)
    (hL : L.underlying.IsStrictlyGE a) : truncGE K a ⟶ L where
  f := descComponent a f hL
  comm' i j hij := (desc_comm a f hL i j hij).symm

/-- Evaluation of lower-truncation descent in one degree. -/
@[stacks 05S5 "filtered lower truncation descent", simp]
theorem desc_f {K L : FilteredComplex A} (a : ℤ) (f : K ⟶ L)
    (hL : L.underlying.IsStrictlyGE a) (n : ℤ) :
    (desc a f hL).f n = descComponent a f hL n := rfl

/-- The lower-truncation projection followed by descent recovers the original map. -/
@[stacks 05S5 "filtered lower truncation descent"]
theorem π_desc {K L : FilteredComplex A} (a : ℤ) (f : K ⟶ L)
    (hL : L.underlying.IsStrictlyGE a) :
    πTruncGE K a ≫ desc a f hL = f := by
  apply HomologicalComplex.hom_ext
  intro n
  change πComponent K a n ≫ descComponent a f hL n = f.f n
  by_cases hna : n < a
  · letI := hL
    have hz := L.underlying.isZero_of_isStrictlyGE a n hna
    have hf : f.f n = 0 := by
      apply Hom.ext
      exact hz.eq_of_tgt _ _
    simp only [πComponent, descComponent, dif_pos hna, zero_comp, hf]
  · by_cases hna' : n = a
    · subst n
      simp [πComponent, descComponent, Category.assoc]
    · have han : a < n := by omega
      simp [πComponent, descComponent, hna, hna', han, Category.assoc]

/-- If `f` and the canonical lower-truncation projection are filtered quasi-isomorphisms, then
the descended map is a filtered quasi-isomorphism as well. -/
@[stacks 05S5 "filtered lower truncation descent"]
theorem quasiIso_desc {K L : FilteredComplex A} (hKfin : K.HasFiniteFiltrations) (a : ℤ)
    (hK : K.associatedGraded.IsGE a) (f : K ⟶ L)
    (hf : QuasiIso (associatedGradedMap f)) (hL : L.underlying.IsStrictlyGE a) :
    QuasiIso (associatedGradedMap (desc a f hL)) := by
  apply Gr.QuasiIso.of_comp_left (πTruncGE K a) (desc a f hL)
    (quasiIso_π K hKfin a hK)
  rw [π_desc]
  exact hf

end TruncGE

end CategoryTheory.FilteredComplex
