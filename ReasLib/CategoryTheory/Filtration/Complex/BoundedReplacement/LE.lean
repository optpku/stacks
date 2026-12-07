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
# Upper Truncation of Filtered Complexes

This file constructs the filtered analogue of good upper truncation.  At the cutoff it uses the
canonical filtered kernel, so the object, differential, inclusion, and lift are genuine data.
Finiteness, support, and associated-graded quasi-isomorphism are exposed separately.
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

namespace TruncLE

/-- The degree-`n` filtered object in the good upper truncation at `b`. -/
@[stacks 05S5 "filtered upper truncation"]
noncomputable def obj (K : FilteredComplex A) (b n : ℤ) : DecreasingFilteredObject A :=
  if _ : n < b then K.X n
  else if _ : n = b then Hom.kernel (K.d b (b + 1))
  else 0

/-- Below the cutoff, the good upper truncation retains the original filtered object. -/
@[stacks 05S5 "filtered upper truncation", simp]
theorem obj_eq_self (K : FilteredComplex A) (b n : ℤ) (hn : n < b) :
    obj K b n = K.X n := by
  simp only [obj, dif_pos hn]

/-- At the cutoff, the good upper truncation is the filtered kernel of the outgoing
differential. -/
@[stacks 05S5 "filtered upper truncation", simp]
theorem obj_eq_kernel (K : FilteredComplex A) (b n : ℤ) (hn : n = b) :
    obj K b n = Hom.kernel (K.d b (b + 1)) := by
  subst n
  simp only [obj, lt_self_iff_false, ↓reduceDIte]

/-- Above the cutoff, the good upper truncation is zero. -/
@[stacks 05S5 "filtered upper truncation", simp]
theorem obj_eq_zero (K : FilteredComplex A) (b n : ℤ) (hn : b < n) :
    obj K b n = 0 := by
  simp only [obj, dif_neg (not_lt_of_ge hn.le), dif_neg (ne_of_gt hn)]

/-- A cochain differential ending at the cutoff starts strictly below it. -/
theorem source_lt (b i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) (hj : j = b) :
    i < b := by
  change i + 1 = j at hij
  omega

/-- A cochain differential ending below the cutoff also starts below it. -/
theorem source_lt_of_lt (b i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) (hj : j < b) :
    i < b := by
  change i + 1 = j at hij
  omega

/-- Every incoming differential to the cutoff composes trivially with its outgoing
differential. -/
theorem cutoff_comp (K : FilteredComplex A) (i b : ℤ) :
    K.d i b ≫ K.d b (b + 1) = 0 := by
  exact K.d_comp_d _ _ _

/-- The differential on the good upper truncation. -/
@[stacks 05S5 "filtered upper truncation"]
noncomputable def d (K : FilteredComplex A) (b i j : ℤ) : obj K b i ⟶ obj K b j :=
  if hij : (ComplexShape.up ℤ).Rel i j then
    if hj : j = b then
      eqToHom (obj_eq_self K b i (source_lt b i j hij hj)) ≫
        Hom.kernelLift (K.d b (b + 1)) (K.d i b) (cutoff_comp K i b) ≫
        eqToHom (obj_eq_kernel K b j hj).symm
    else if hjb : j < b then
      eqToHom (obj_eq_self K b i (source_lt_of_lt b i j hij hjb)) ≫ K.d i j ≫
        eqToHom (obj_eq_self K b j hjb).symm
    else 0
  else 0

/-- The upper-truncation differential vanishes away from the cochain shape. -/
theorem shape (K : FilteredComplex A) (b i j : ℤ)
    (hij : ¬ (ComplexShape.up ℤ).Rel i j) : d K b i j = 0 := by
  simp only [d, dif_neg hij]

/-- Consecutive upper-truncation differentials compose to zero. -/
theorem d_comp_d (K : FilteredComplex A) (b i j k : ℤ)
    (hij : (ComplexShape.up ℤ).Rel i j) (hjk : (ComplexShape.up ℤ).Rel j k) :
    d K b i j ≫ d K b j k = 0 := by
  change i + 1 = j at hij
  change j + 1 = k at hjk
  subst j
  subst k
  rcases lt_trichotomy (i + 1 + 1) b with hk | hk | hk
  · have hj : i + 1 < b := by omega
    simp [d, ne_of_lt hk, ne_of_lt hj, hk, hj, Category.assoc, K.d_comp_d]
  · subst b
    have hj : i + 1 < i + 1 + 1 := by omega
    simp [d, hj, Category.assoc]
    apply (cancel_mono (eqToHom (obj_eq_kernel K (i + 1 + 1) (i + 1 + 1) rfl))).1
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, zero_comp]
    apply Hom.kernel_hom_ext (K.d (i + 1 + 1) (i + 1 + 1 + 1))
    simp only [Category.assoc, Hom.kernelLift_kernelι, K.d_comp_d, comp_zero, zero_comp]
  · simp [d, ne_of_gt hk, not_lt_of_gt hk]

end TruncLE

/-- The good upper truncation of a filtered cochain complex. -/
@[stacks 05S5 "filtered upper truncation"]
noncomputable def truncLE (K : FilteredComplex A) (b : ℤ) : FilteredComplex A where
  X := TruncLE.obj K b
  d := TruncLE.d K b
  shape := TruncLE.shape K b
  d_comp_d' := TruncLE.d_comp_d K b

namespace TruncLE

/-- Evaluation of good upper truncation on an object degree. -/
@[stacks 05S5 "filtered upper truncation", simp]
theorem complex_X (K : FilteredComplex A) (b n : ℤ) :
    (truncLE K b).X n = obj K b n := rfl

/-- Evaluation of the good upper-truncation differential. -/
@[stacks 05S5 "filtered upper truncation", simp]
theorem complex_d (K : FilteredComplex A) (b i j : ℤ) :
    (truncLE K b).d i j = d K b i j := rfl

/-- The degreewise component of the canonical inclusion from good upper truncation. -/
@[stacks 05S5 "filtered upper truncation inclusion"]
noncomputable def ιComponent (K : FilteredComplex A) (b n : ℤ) : obj K b n ⟶ K.X n :=
  if hnb : n < b then eqToHom (obj_eq_self K b n hnb)
  else if hbn : n = b then
    eqToHom (obj_eq_kernel K b n hbn) ≫ Hom.kernelι (K.d b (b + 1)) ≫
      eqToHom (congrArg (fun m : ℤ ↦ K.X m) hbn).symm
  else if _ : b < n then 0
  else 0

/-- The upper-truncation inclusion commutes with differentials. -/
theorem ι_comm (K : FilteredComplex A) (b i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    ιComponent K b i ≫ K.d i j = d K b i j ≫ ιComponent K b j := by
  change i + 1 = j at hij
  subst j
  rcases lt_trichotomy (i + 1) b with hj | heq | hj
  · have hi : i < b := by omega
    simp [ιComponent, d, hj, hi, ne_of_lt hj, Category.assoc]
  · have heq' : i = b - 1 := by omega
    subst i
    simp [ιComponent, d, Category.assoc]
  · by_cases hbi : b < i
    · simp [ιComponent, d, hj, hbi, not_lt_of_gt hj, ne_of_gt hj,
        not_lt_of_gt hbi, ne_of_gt hbi]
    · have heq : i = b := by omega
      subst i
      simp [ιComponent, d, Category.assoc]
      apply Hom.ext
      exact kernelSubobject_arrow_comp (K.d b (b + 1)).hom

end TruncLE

/-- The canonical inclusion from good upper truncation into a filtered complex. -/
@[stacks 05S5 "filtered upper truncation inclusion"]
noncomputable def ιTruncLE (K : FilteredComplex A) (b : ℤ) : truncLE K b ⟶ K where
  f := TruncLE.ιComponent K b
  comm' := TruncLE.ι_comm K b

namespace TruncLE

/-- Evaluation of the canonical upper-truncation inclusion in one degree. -/
@[stacks 05S5 "filtered upper truncation inclusion", simp]
theorem ι_f (K : FilteredComplex A) (b n : ℤ) :
    (ιTruncLE K b).f n = ιComponent K b n := rfl

/-- Good upper truncation preserves termwise finite filtrations. -/
@[stacks 05S5 "filtered upper truncation"]
theorem finite (K : FilteredComplex A) (hK : K.HasFiniteFiltrations) (b : ℤ) :
    (truncLE K b).HasFiniteFiltrations := by
  intro n
  change (obj K b n).IsFinite
  unfold obj
  split_ifs
  · exact hK n
  · obtain ⟨l, u, hl, hu⟩ := hK b
    refine ⟨l, u, ?_, ?_⟩
    · change (Subobject.pullback (kernelSubobject (K.d b (b + 1)).hom).arrow).obj
        ((K.X b).filtration.stage l) = ⊤
      rw [hl, Subobject.pullback_top]
    · change (Subobject.pullback (kernelSubobject (K.d b (b + 1)).hom).arrow).obj
        ((K.X b).filtration.stage u) = ⊥
      rw [hu, ← Subobject.map_bot (kernelSubobject (K.d b (b + 1)).hom).arrow,
        Subobject.pullback_map_self]
  · exact DecreasingFilteredObject.isFinite_zero

/-- Good upper truncation is strictly bounded above after forgetting the filtration. -/
@[stacks 05S5 "filtered upper truncation"]
theorem isStrictlyLE (K : FilteredComplex A) (b : ℤ) :
    (truncLE K b).underlying.IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  change IsZero (obj K b n).obj
  rw [obj_eq_zero K b n hn]
  exact (DecreasingFilteredObject.forget : DecreasingFilteredObject A ⥤ A).map_isZero
    (isZero_zero (DecreasingFilteredObject A))

/-- Good upper truncation preserves a strict lower bound. -/
@[stacks 05S5 "filtered upper truncation"]
theorem isStrictlyGE (K : FilteredComplex A) (a b : ℤ)
    (hK : K.underlying.IsStrictlyGE a) :
    (truncLE K b).underlying.IsStrictlyGE a := by
  rw [CochainComplex.isStrictlyGE_iff] at hK ⊢
  intro n hn
  change IsZero (obj K b n).obj
  by_cases hnb : n < b
  · rw [obj_eq_self K b n hnb]
    exact hK n hn
  · by_cases hnb' : n = b
    · subst n
      rw [obj_eq_kernel K b b rfl]
      change IsZero (kernelSubobject (K.d b (b + 1)).hom : A)
      exact IsZero.of_mono (kernelSubobject (K.d b (b + 1)).hom).arrow (hK b hn)
    · rw [obj_eq_zero K b n (by omega)]
      exact (DecreasingFilteredObject.forget : DecreasingFilteredObject A ⥤ A).map_isZero
        (isZero_zero (DecreasingFilteredObject A))

private theorem quasiIso_of_kernel {S T : ShortComplex A} (φ : S ⟶ T)
    (hg : S.g = 0) (w : φ.τ₂ ≫ T.g = 0)
    (hp : IsLimit (KernelFork.ofι φ.τ₂ w)) [IsIso φ.τ₁] :
    ShortComplex.QuasiIso φ := by
  let d := hp.lift (KernelFork.ofι T.f T.zero)
  have hd : d ≫ φ.τ₂ = T.f := hp.fac _ WalkingParallelPair.zero
  have hu : φ.τ₁ ≫ d = S.f := by
    apply Fork.IsLimit.hom_ext hp
    change (φ.τ₁ ≫ d) ≫ φ.τ₂ = S.f ≫ φ.τ₂
    rw [Category.assoc, hd, φ.comm₁₂]
  let h₁ := ShortComplex.LeftHomologyData.ofHasCokernel S hg
  let h₂ : T.LeftHomologyData :=
    { K := S.X₂
      H := cokernel S.f
      i := φ.τ₂
      π := cokernel.π S.f
      wi := w
      hi := hp
      wπ := by
        change d ≫ cokernel.π S.f = 0
        apply (cancel_epi φ.τ₁).1
        rw [comp_zero, ← Category.assoc, hu, cokernel.condition]
      hπ := CokernelCofork.isColimitOfIsColimitOfIff' (cokernelIsCokernel S.f) d (by
        intro W z
        constructor
        · intro hz
          apply (cancel_epi φ.τ₁).1
          rw [comp_zero, ← Category.assoc, hu, hz]
        · intro hz
          rw [← hu, Category.assoc, hz, comp_zero]) }
  let γ : ShortComplex.LeftHomologyMapData φ h₁ h₂ :=
    { φK := 𝟙 _
      φH := 𝟙 _
      commi := by simp [h₁, h₂, ShortComplex.LeftHomologyData.ofHasCokernel,
        ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork]
      commf' := by
        change h₁.f' ≫ 𝟙 _ = φ.τ₁ ≫ d
        rw [Category.comp_id, hu]
        exact ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork_f' _ _ _ _
      commπ := by simp [h₁, h₂, ShortComplex.LeftHomologyData.ofHasCokernel,
        ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork] }
  exact γ.quasiIso_iff.2 (by change IsIso (𝟙 _); infer_instance)

set_option maxHeartbeats 4000000 in
/-- Under upper cohomological boundedness of the associated graded complex, the canonical upper
truncation inclusion is a filtered quasi-isomorphism. -/
@[stacks 05S5 "filtered upper truncation quasi-isomorphism"]
theorem quasiIso_ι (K : FilteredComplex A) (hKfin : K.HasFiniteFiltrations) (b : ℤ)
    (hK : K.associatedGraded.IsLE b) :
    QuasiIso (associatedGradedMap (ιTruncLE K b)) := by
  let F : DecreasingFilteredObject A ⥤ GradedObject ℤ A := DecreasingFilteredObject.associatedGradedFunctor
  have hs : Hom.Strict (K.d b (b + 1)) := by
    let S := K.sc' b (b + 1) (b + 2)
    have hex := (CochainComplex.isLE_iff K.associatedGraded b).1 hK (b + 1) (by omega)
    have hex' : (S.map F).Exact :=
      (HomologicalComplex.exactAt_iff' K.associatedGraded b (b + 1) (b + 2)
        (by simp <;> omega) (by simp <;> omega)).1 hex
    exact ShortComplex.Filtered.AssociatedGraded.strict_f (S := S)
      (hKfin b) (hKfin (b + 1)) (hKfin (b + 2)) hex'
  have hiso (m : ℤ) (hm : m < b) : IsIso (F.map (TruncLE.ιComponent K b m)) := by
    simp only [TruncLE.ιComponent, dif_pos hm]
    infer_instance
  have hmono (m : ℤ) (hm : m ≤ b) : Mono (F.map (TruncLE.ιComponent K b m)) := by
    by_cases ha : m = b
    · subst m
      haveI : Mono (F.map (Hom.kernelι (K.d b (b + 1)))) :=
        Hom.Graded.Kernel.associated_mono (K.d b (b + 1))
      simp only [TruncLE.ιComponent, lt_self_iff_false, ↓reduceDIte, eqToHom_refl,
        Category.comp_id, Functor.map_comp]
      infer_instance
    · letI := hiso m (by omega)
      infer_instance
  rw [_root_.quasiIso_iff]
  intro n
  by_cases hn : b < n
  · have he := (CochainComplex.isLE_iff K.associatedGraded b).1 hK n hn
    apply (_root_.quasiIsoAt_iff_exactAt' _ n he).2
    apply HomologicalComplex.ExactAt.of_isZero
    change IsZero (F.obj (TruncLE.obj K b n))
    rw [TruncLE.obj_eq_zero K b n hn]
    exact F.map_isZero (isZero_zero (DecreasingFilteredObject A))
  · rw [_root_.quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
    let φ := (HomologicalComplex.shortComplexFunctor' (GradedObject ℤ A)
      (ComplexShape.up ℤ) (n - 1) n (n + 1)).map (associatedGradedMap (ιTruncLE K b))
    change ShortComplex.QuasiIso φ
    by_cases hnb : n = b
    · subst n
      have hg : ((truncLE K b).associatedGraded.sc' (b - 1) b (b + 1)).g = 0 := by
        apply IsZero.eq_of_tgt
        change IsZero (F.obj (TruncLE.obj K b (b + 1)))
        rw [TruncLE.obj_eq_zero K b (b + 1) (by omega)]
        exact F.map_isZero (isZero_zero (DecreasingFilteredObject A))
      have w : φ.τ₂ ≫ (K.associatedGraded.sc' (b - 1) b (b + 1)).g = 0 := by
        calc
          _ = ((truncLE K b).associatedGraded.sc' (b - 1) b (b + 1)).g ≫ φ.τ₃ := φ.comm₂₃
          _ = 0 := by rw [hg, zero_comp]
      haveI : IsIso φ.τ₁ := hiso (b - 1) (by omega)
      apply quasiIso_of_kernel φ hg w
      let e := F.mapIso (eqToIso (TruncLE.obj_eq_kernel K b b rfl))
      have he : φ.τ₂ = e.hom ≫ Hom.associatedGradedMap (Hom.kernelι (K.d b (b + 1))) := by
        change F.map (TruncLE.ιComponent K b b) = _
        simp only [TruncLE.ιComponent, lt_self_iff_false, ↓reduceDIte, eqToHom_refl,
          Category.comp_id, Functor.map_comp]
        rfl
      exact (Hom.Graded.Kernel.associated_isLimit_of_strict (K.d b (b + 1)) hs).ofIsoLimit
        (Fork.ext e.symm (by simp only [KernelFork.ι_ofι, he, Iso.symm_hom, Iso.inv_hom_id_assoc]))
    · haveI : IsIso φ.τ₁ := hiso (n - 1) (by omega)
      haveI : IsIso φ.τ₂ := hiso n (by omega)
      haveI : Mono φ.τ₃ := hmono (n + 1) (by omega)
      exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono φ

/-- The outgoing differential kills the cutoff component of any map from a complex strictly
bounded above at the cutoff. -/
theorem comp_outgoing {L K : FilteredComplex A} (b : ℤ) (f : L ⟶ K)
    (hL : L.underlying.IsStrictlyLE b) :
    f.f b ≫ K.d b (b + 1) = 0 := by
  letI := hL
  have hz := L.underlying.isZero_of_isStrictlyLE b (b + 1) (by omega)
  change IsZero (L.X (b + 1)).obj at hz
  have hd : L.d b (b + 1) = 0 := by
    apply Hom.ext
    exact hz.eq_of_tgt _ _
  rw [f.comm, hd, zero_comp]

/-- The degreewise component of a lift through good upper truncation. -/
@[stacks 05S5 "filtered upper truncation lift"]
noncomputable def liftComponent {L K : FilteredComplex A} (b : ℤ) (f : L ⟶ K)
    (hL : L.underlying.IsStrictlyLE b) (n : ℤ) : L.X n ⟶ obj K b n :=
  if hnb : n < b then f.f n ≫ eqToHom (obj_eq_self K b n hnb).symm
  else if hbn : n = b then
    eqToHom (congrArg (fun m : ℤ ↦ L.X m) hbn) ≫
      Hom.kernelLift (K.d b (b + 1)) (f.f b) (comp_outgoing b f hL) ≫
      eqToHom (obj_eq_kernel K b n hbn).symm
  else if _ : b < n then 0
  else 0

/-- A lift through good upper truncation commutes with differentials. -/
theorem lift_comm {L K : FilteredComplex A} (b : ℤ) (f : L ⟶ K)
    (hL : L.underlying.IsStrictlyLE b) (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    liftComponent b f hL i ≫ d K b i j = L.d i j ≫ liftComponent b f hL j := by
  change i + 1 = j at hij
  subst j
  rcases lt_trichotomy (i + 1) b with hj | heq | hj
  · have hi : i < b := by omega
    simpa [d, liftComponent, hi, hj, ne_of_lt hj, Category.assoc] using f.comm i (i + 1)
  · subst b
    have hi : i < i + 1 := by omega
    simp [d, liftComponent, hi, Category.assoc]
    apply (cancel_mono (eqToHom (obj_eq_kernel K (i + 1) (i + 1) rfl))).1
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    apply Hom.kernel_hom_ext (K.d (i + 1) (i + 1 + 1))
    simpa only [Category.assoc, Hom.kernelLift_kernelι] using f.comm i (i + 1)
  · have hz : IsZero (obj K b (i + 1)) := by
      rw [obj_eq_zero K b (i + 1) hj]
      exact isZero_zero _
    exact hz.eq_of_tgt _ _

/-- Any map from a complex strictly bounded above at `b` lifts through good upper truncation. -/
@[stacks 05S5 "filtered upper truncation lift"]
noncomputable def lift {L K : FilteredComplex A} (b : ℤ) (f : L ⟶ K)
    (hL : L.underlying.IsStrictlyLE b) : L ⟶ truncLE K b where
  f := liftComponent b f hL
  comm' := lift_comm b f hL

/-- Evaluation of a lift through good upper truncation in one degree. -/
@[stacks 05S5 "filtered upper truncation lift", simp]
theorem lift_f {L K : FilteredComplex A} (b : ℤ) (f : L ⟶ K)
    (hL : L.underlying.IsStrictlyLE b) (n : ℤ) :
    (lift b f hL).f n = liftComponent b f hL n := rfl

/-- A lift followed by the upper-truncation inclusion recovers the original map. -/
@[stacks 05S5 "filtered upper truncation lift"]
theorem lift_ι {L K : FilteredComplex A} (b : ℤ) (f : L ⟶ K)
    (hL : L.underlying.IsStrictlyLE b) :
    lift b f hL ≫ ιTruncLE K b = f := by
  apply HomologicalComplex.hom_ext
  intro n
  change liftComponent b f hL n ≫ ιComponent K b n = f.f n
  by_cases hnb : n < b
  · simp [liftComponent, ιComponent, hnb, Category.assoc]
  · by_cases hnb' : n = b
    · subst n
      simp [liftComponent, ιComponent, Category.assoc]
    · have hbn : b < n := by omega
      letI := hL
      have hz := L.underlying.isZero_of_isStrictlyLE b n hbn
      have hf : f.f n = 0 := by
        apply Hom.ext
        exact hz.eq_of_src _ _
      simp [liftComponent, ιComponent, hnb, hnb', hbn, hf]

/-- If `f` and the canonical upper-truncation inclusion are filtered quasi-isomorphisms, then
the lifted map is a filtered quasi-isomorphism as well. -/
@[stacks 05S5 "filtered upper truncation lift"]
theorem quasiIso_lift {L K : FilteredComplex A} (hKfin : K.HasFiniteFiltrations) (b : ℤ)
    (hK : K.associatedGraded.IsLE b) (f : L ⟶ K)
    (hf : QuasiIso (associatedGradedMap f)) (hL : L.underlying.IsStrictlyLE b) :
    QuasiIso (associatedGradedMap (lift b f hL)) := by
  apply Gr.QuasiIso.of_comp_right (lift b f hL) (ιTruncLE K b)
    (quasiIso_ι K hKfin b hK)
  rw [lift_ι]
  exact hf

end TruncLE

end CategoryTheory.FilteredComplex
