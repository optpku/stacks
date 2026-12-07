module

public import ReasLib.Algebra.Homology.CochainComplex.SmallAcyclic.Termwise
public import ReasLib.CategoryTheory.Abelian.SeparatorCoproduct.Refinement.Grothendieck
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! # The termwise small acyclic subcomplex supply of Stacks 079K

The source size `|X|` is the cardinal of `Subobject X`. Starting from a generator map
`ψ : U ⟶ M.X n`, the construction takes its image in degree `n`, the image of `ψ ≫ d`
in degree `n + 1`, and zero in all higher degrees. Natural-number recursion constructs
successive lower terms: pull back the kernel of the preceding restricted differential,
then take the image of the bounded separator-coproduct map of Stacks 079J.

All choices below are native generator choices or conditional choices of individual
morphisms. No complex, refinement, or supply is chosen from an admitted existence theorem.
Compatibility, exactness, and cardinal estimates are separate propositions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe z w v u

namespace CochainComplex

namespace SmallAcyclic

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Every nonzero acyclic complex is assigned an actual nonzero
subcomplex which is bounded above, acyclic, and termwise bounded by `kappa`. -/
@[stacks 079K "data-level small acyclic subcomplex supply"]
structure SubcomplexSupply (kappa : Cardinal.{z}) where
  /-- The assigned small acyclic subcomplex of a nonzero acyclic complex. -/
  sub : ∀ (Q : CochainComplex C ℤ), Q.Acyclic → ¬ IsZero Q → Subobject Q
  /-- The assigned subcomplex is nonzero. -/
  not_isZero (Q : CochainComplex C ℤ) (hQ : Q.Acyclic) (hne : ¬ IsZero Q) :
    ¬ IsZero (sub Q hQ hne : CochainComplex C ℤ)
  /-- The assigned subcomplex is bounded above, acyclic and termwise bounded by `kappa`. -/
  boundedBy (Q : CochainComplex C ℤ) (hQ : Q.Acyclic) (hne : ¬ IsZero Q) :
    BoundedBy kappa (sub Q hQ hne : CochainComplex C ℤ)

variable {C}

/-- Enlarge the cardinal bound of a supply, keeping its assigned subcomplexes. -/
def SubcomplexSupply.enlarge {kappa lambda : Cardinal.{z}}
    (S : SubcomplexSupply C kappa) (h : kappa ≤ lambda) : SubcomplexSupply C lambda where
  sub := S.sub
  not_isZero := S.not_isZero
  boundedBy Q hQ hne := (S.boundedBy Q hQ hne).mono h

@[simp]
lemma SubcomplexSupply.enlarge_sub {kappa lambda : Cardinal.{z}}
    (S : SubcomplexSupply C kappa) (h : kappa ≤ lambda)
    (Q : CochainComplex C ℤ) (hQ : Q.Acyclic) (hne : ¬ IsZero Q) :
    (S.enlarge h).sub Q hQ hne = S.sub Q hQ hne := rfl

/-- A data-level supply witnesses the uniform subcomplex bound. -/
theorem SubcomplexSupply.hasSubcomplexes {kappa : Cardinal.{z}}
    (S : SubcomplexSupply C kappa) : HasSubcomplexes C kappa :=
  fun Q hQ hne ↦ ⟨S.sub Q hQ hne, S.not_isZero Q hQ hne, S.boundedBy Q hQ hne⟩

end SmallAcyclic

namespace SmallAcyclic.Grothendieck

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- The small-universe version of `c(κ) = |∐ κ U|`, so it can be iterated. -/
@[stacks 079J "iterable source cardinal"]
def growth (U : C) (κ : Cardinal.{w}) : Cardinal.{w} :=
  Subobject.smallCardinal (∐ fun _ : κ.out ↦ U)

/-- Enlarging the index cardinal enlarges the source size. -/
theorem growth_mono (U : C) : Monotone (growth U) :=
  fun _ _ h ↦ Subobject.smallCoproductCardinal_mono U h

/-- Quotients do not increase the small-universe subobject cardinal. -/
theorem smallCardinal_le_of_epi {A B : C} (f : A ⟶ B) [Epi f] :
    Subobject.smallCardinal B ≤ Subobject.smallCardinal A := by
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
    Cardinal.lift_le.{w}.mpr (Subobject.cardinalMk_le_of_epi f)

/-- The source's uniform cardinal `sup {c^r(|U|) | r ≥ 1}`. -/
@[stacks 079K "source uniform cardinal"]
def bound (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] :
    Cardinal.{w} :=
  ⨆ r : ℕ, (growth (separator C))^[r + 1] (Subobject.smallCardinal (separator C))

/-- One summand embeds the generator into the first coproduct used in the bound. -/
theorem seed_le_growth (U : C) :
    Subobject.smallCardinal U ≤ growth U (Subobject.smallCardinal U) := by
  haveI : Nonempty (Shrink.{w} (Subobject U)) := (equivShrink (Subobject U)).symm.nonempty
  obtain ⟨a⟩ := Cardinal.nonempty_out
    (Cardinal.mk_ne_zero (Shrink.{w} (Subobject U)))
  exact Subobject.smallCardinal_le_of_mono
    (Sigma.ι (fun _ : (Subobject.smallCardinal U).out ↦ U) a)

/-- The supremum also bounds the zeroth iterate, using the first summand inclusion. -/
theorem iterate_growth_le_bound (r : ℕ) :
    (growth (separator C))^[r] (Subobject.smallCardinal (separator C)) ≤ bound C := by
  cases r with
  | zero =>
      exact (seed_le_growth (separator C)).trans
        (le_ciSup Cardinal.bddAbove_of_small 0)
  | succ r => exact le_ciSup Cardinal.bddAbove_of_small r

/-- A nonzero complex has a nonzero map from the generator in some degree.
This fully proved statement is the only existence statement used to select the seed. -/
theorem exists_nonzero_generator_map {U : C} (hU : IsSeparator U)
    (M : CochainComplex C ℤ) (hne : ¬ IsZero M) :
    ∃ n : ℤ, ∃ ψ : U ⟶ M.X n, ψ ≠ 0 := by
  classical
  by_contra! h
  apply hne
  apply (IsZero.iff_id_eq_zero M).2
  ext i
  exact hU.def _ _ (fun f ↦ by simp [h i f])

/-- The chosen nonzero source degree; the existence proof is fully proved above. -/
def seedDegree {U : C} (hU : IsSeparator U) (M : CochainComplex C ℤ)
    (hne : ¬ IsZero M) : ℤ :=
  (exists_nonzero_generator_map hU M hne).choose

/-- The chosen generator map in the seed degree. -/
def seedMap {U : C} (hU : IsSeparator U) (M : CochainComplex C ℤ)
    (hne : ¬ IsZero M) : U ⟶ M.X (seedDegree hU M hne) :=
  (exists_nonzero_generator_map hU M hne).choose_spec.choose

theorem seedMap_ne_zero {U : C} (hU : IsSeparator U) (M : CochainComplex C ℤ)
    (hne : ¬ IsZero M) : seedMap hU M hne ≠ 0 :=
  (exists_nonzero_generator_map hU M hne).choose_spec.choose_spec

/-- A specified separator-test map, choosing an individual witness only when one exists.
The top subobject, and any index with no avoiding map, gives zero. The data do not depend
on a proof that `π` is epic or on `SeparatorEpi.Family.nonempty`. -/
def testMap (U : C) {A B : C} (π : A ⟶ B)
    (i : Shrink.{w} (Subobject B)) : U ⟶ A :=
  open Classical in
  if h : ∃ f : U ⟶ A, ¬ (SeparatorEpi.subobjectAt i).Factors (f ≫ π) then h.choose else 0

/-- The actual 079J coproduct map. -/
def refinementMap (U : C) {A B : C} (π : A ⟶ B) :
    (∐ fun _ : Shrink.{w} (Subobject B) ↦ U) ⟶ A :=
  Sigma.desc (testMap U π)

/-- The actual bounded-size refinement is the image of the separator coproduct map. -/
@[stacks 079J "specified bounded refinement"]
def refinement (U : C) {A B : C} (π : A ⟶ B) : Subobject A :=
  imageSubobject (refinementMap U π)

theorem testMap_eq_zero_of_top (U : C) {A B : C} (π : A ⟶ B)
    (i : Shrink.{w} (Subobject B))
    (hi : SeparatorEpi.subobjectAt i = ⊤) : testMap U π i = 0 := by
  classical
  simp only [testMap]
  split_ifs with h
  · have ht : ∀ f : U ⟶ A, (SeparatorEpi.subobjectAt i).Factors (f ≫ π) := by
      intro f
      rw [hi]
      exact Subobject.top_factors _
    exact False.elim (h.choose_spec (ht _))
  · rfl

theorem testMap_not_factors {U : C} (hU : IsSeparator U) {A B : C}
    (π : A ⟶ B) [Epi π] (i : Shrink.{w} (Subobject B))
    (hi : SeparatorEpi.subobjectAt i ≠ ⊤) :
    ¬ ((Subobject.pullback π).obj (SeparatorEpi.subobjectAt i)).Factors
      (testMap U π i) := by
  classical
  obtain ⟨f, hf⟩ :=
    (isSeparator_iff_exists_not_factors_subobject C U).mp hU
      ((Subobject.pullback π).obj (SeparatorEpi.subobjectAt i))
      (Subobject.pullback_ne_top_of_epi π hi)
  have hex : ∃ f : U ⟶ A,
      ¬ (SeparatorEpi.subobjectAt i).Factors (f ≫ π) :=
    ⟨f, fun hfac' ↦ hf ((pullback_factors_iff π (SeparatorEpi.subobjectAt i) f).mpr hfac')⟩
  rw [testMap]
  split_ifs with h
  · exact fun hfac' ↦ h.choose_spec ((pullback_factors_iff π (SeparatorEpi.subobjectAt i)
      h.choose).mp hfac')
  · exact (h hex).elim

/-- For an epimorphism the test maps form the existing 079J family. -/
def epiFamily {U : C} (hU : IsSeparator U) {A B : C} (π : A ⟶ B) [Epi π] :
    SeparatorEpi.Family U π where
  component := testMap U π
  component_eq_zero := testMap_eq_zero_of_top U π
  not_factors := testMap_not_factors hU π

/-- The specified refinement agrees with the reusable 079J image construction. -/
theorem refinement_eq {U : C} (hU : IsSeparator U) {A B : C} (π : A ⟶ B) [Epi π] :
    refinement U π = (epiFamily hU π).refinement := rfl

/-- A refinement of an epimorphism still surjects onto the target. -/
theorem refinement_epi {U : C} (hU : IsSeparator U) {A B : C} (π : A ⟶ B) [Epi π] :
    Epi ((refinement U π).arrow ≫ π) := by
  rw [refinement_eq hU π]
  exact (epiFamily hU π).epi_toTarget

/-- The 079J bound, in the universe in which the cardinal is iterated. -/
theorem refinement_cardinal {U : C} (hU : IsSeparator U) {A B : C} (π : A ⟶ B) [Epi π] :
    Subobject.smallCardinal (refinement U π : C) ≤ growth U (Subobject.smallCardinal B) := by
  rw [refinement_eq hU π]
  have hEq := Subobject.cardinalMk_coprod_const_eq_coproductCardinal U
    (Subobject.smallCardinal B) (I := Shrink.{w} (Subobject B)) rfl
  dsimp [Subobject.coproductCardinal] at hEq
  unfold growth
  have h := (epiFamily hU π).cardinalMk_refinement_le
  have h' := h.trans_eq hEq
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
    Cardinal.lift_le.{w}.mpr h'

/-- One downward term, with the actual outgoing differential. The target is retained as
an object, avoiding transport of the previously constructed term in the recursion. -/
structure DownTerm (M : CochainComplex C ℤ) (k : ℤ) where
  sub : Subobject (M.X k)
  target : C
  d : (sub : C) ⟶ target

/-- The inverse image of the preceding kernel, with its native pullback projections. -/
def inverseImage {M : CochainComplex C ℤ} {k : ℤ} (T : DownTerm M k) : C :=
  pullback (M.d (k - 1) k) (kernel.ι T.d ≫ T.sub.arrow)

/-- The native pullback projection to the preceding kernel. At recursive terms of an
acyclic source it is epic, as recorded by `descend_inverseImage_epi`. -/
def inverseImageπ {M : CochainComplex C ℤ} {k : ℤ} (T : DownTerm M k) :
    inverseImage T ⟶ kernel T.d :=
  pullback.snd _ _

/-- Its inclusion into the next lower term of the ambient complex. -/
def inverseImageι {M : CochainComplex C ℤ} {k : ℤ} (T : DownTerm M k) :
    inverseImage T ⟶ M.X (k - 1) :=
  pullback.fst _ _

/-- This inclusion is monic because the other leg is a composite of kernel and subobject
inclusions. The proof uses only native pullback instances. -/
instance mono_inverseImageι {M : CochainComplex C ℤ} {k : ℤ} (T : DownTerm M k) :
    Mono (inverseImageι T) := by
  haveI : Mono (kernel.ι T.d ≫ T.sub.arrow) := inferInstance
  exact pullback.fst_of_mono (f := M.d (k - 1) k) (g := kernel.ι T.d ≫ T.sub.arrow)

/-- One descending 079K step: the image refinement inside the inverse image is embedded
in `M.X (k - 1)`, and its differential is the actual projection to the old kernel. -/
@[stacks 079K "descending kernel preimage step"]
def lower (U : C) {M : CochainComplex C ℤ} {k : ℤ} (T : DownTerm M k) :
    DownTerm M (k - 1) :=
  let P := refinement U (inverseImageπ T)
  let f := P.arrow ≫ inverseImageι T
  { sub := Subobject.mk f
    target := (T.sub : C)
    d := (Subobject.underlyingIso f).hom ≫ P.arrow ≫ inverseImageπ T ≫ kernel.ι T.d }

/-- The lower differential is the restriction of the ambient differential. -/
theorem lower_comm (U : C) {M : CochainComplex C ℤ} {k : ℤ} (T : DownTerm M k) :
    (lower U T).sub.arrow ≫ M.d (k - 1) k = (lower U T).d ≫ T.sub.arrow := by
  dsimp only [lower]
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  simp only [Category.assoc]
  congr 2
  exact pullback.condition

/-- The initial differential from `image ψ` to `image (ψ ≫ d)` satisfies the
cokernel equation needed by the native `Abelian.monoLift`. -/
theorem initial_condition {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n) :
    ((imageSubobject ψ).arrow ≫ M.d n (n + 1)) ≫
      cokernel.π (imageSubobject (ψ ≫ M.d n (n + 1))).arrow = 0 := by
  apply (cancel_epi (factorThruImageSubobject ψ)).1
  simp only [← Category.assoc, imageSubobject_arrow_comp, comp_zero]
  calc
    (ψ ≫ M.d n (n + 1)) ≫ cokernel.π (imageSubobject (ψ ≫ M.d n (n + 1))).arrow =
        factorThruImageSubobject (ψ ≫ M.d n (n + 1)) ≫
          (imageSubobject (ψ ≫ M.d n (n + 1))).arrow ≫
            cokernel.π (imageSubobject (ψ ≫ M.d n (n + 1))).arrow := by
              simp only [← Category.assoc, imageSubobject_arrow_comp]
    _ = 0 := by simp

/-- The source's initial two image terms and their restricted differential. -/
def initial {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n) : DownTerm M n where
  sub := imageSubobject ψ
  target := (imageSubobject (ψ ≫ M.d n (n + 1)) : C)
  d := Abelian.monoLift (imageSubobject (ψ ≫ M.d n (n + 1))).arrow
    ((imageSubobject ψ).arrow ≫ M.d n (n + 1)) (initial_condition M n ψ)

/-- Recursive degrees descend one integer at each natural-number step. -/
def degree (n : ℤ) : ℕ → ℤ
  | 0 => n
  | r + 1 => degree n r - 1

theorem degree_eq (n : ℤ) (r : ℕ) : degree n r = n - (r : ℤ) := by
  induction r with
  | zero => simp [degree]
  | succ r hr => simp only [degree, hr, Nat.cast_add, Nat.cast_one]; omega

/-- Actual descending termwise recursion, beginning at `image ψ`. -/
def descend {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n) :
    (r : ℕ) → DownTerm M (degree n r)
  | 0 => initial M n ψ
  | r + 1 => lower U (descend M n ψ r)

/-- The kernel of every recursive differential consists of ambient cycles. -/
theorem descend_cycles {U : C} (M : CochainComplex C ℤ) (n : ℤ)
    (ψ : U ⟶ M.X n) (r : ℕ) :
    kernel.ι (descend M n ψ r).d ≫ (descend M n ψ r).sub.arrow ≫
      M.d (degree n r) (degree n r + 1) = 0 := by
  cases r with
  | zero =>
      change kernel.ι (initial M n ψ).d ≫
        ((imageSubobject ψ).arrow ≫ M.d n (n + 1)) = 0
      calc
        _ = kernel.ι (initial M n ψ).d ≫
            ((initial M n ψ).d ≫ (imageSubobject (ψ ≫ M.d n (n + 1))).arrow) :=
          congrArg (fun f ↦ kernel.ι (initial M n ψ).d ≫ f)
            (Abelian.monoLift_comp _ _ (initial_condition M n ψ)).symm
        _ = 0 := by rw [← Category.assoc, kernel.condition, zero_comp]
  | succ r =>
      have hd : degree n (r + 1) + 1 = degree n r := by simp [degree]
      rw [hd]
      change kernel.ι (lower U (descend M n ψ r)).d ≫
        (lower U (descend M n ψ r)).sub.arrow ≫
          M.d (degree n r - 1) (degree n r) = 0
      rw [lower_comm, ← Category.assoc]
      rw [kernel.condition, zero_comp]

/-- Acyclicity makes the inverse-image projection in each actual recursive step epic. -/
theorem descend_inverseImage_epi {U : C} (hU : IsSeparator U) (M : CochainComplex C ℤ)
    (hM : M.Acyclic) (n : ℤ) (ψ : U ⟶ M.X n) (r : ℕ) :
    Epi (inverseImageπ (descend M n ψ r)) := by
  let T := descend M n ψ r
  let k := degree n r
  let S := ShortComplex.mk (M.d (k - 1) k) (M.d k (k + 1)) (M.d_comp_d _ _ _)
  have hS : S.Exact := (M.exactAt_iff' (i := k - 1) (j := k) (k := k + 1)
    (by simp) (by simp)).mp (hM k)
  let e := kernel.lift S.g S.f S.zero
  let j := kernel.lift S.g (kernel.ι T.d ≫ T.sub.arrow)
    (by simpa only [Category.assoc] using descend_cycles M n ψ r)
  haveI : Epi e := hS.epi_kernelLift
  let a : pullback e j ⟶ inverseImage T := pullback.lift (pullback.fst e j)
    (pullback.snd e j) (by
      have h := congrArg (fun f ↦ f ≫ kernel.ι S.g) (pullback.condition (f := e) (g := j))
      simpa only [Category.assoc, kernel.lift_ι, e, j] using h)
  exact epi_of_epi_fac (show a ≫ inverseImageπ T = pullback.snd e j from
    pullback.lift_snd _ _ _)

/-- After `r` downward steps the size is at most `c^r(|U|)`. -/
theorem descend_cardinal {U : C} (hU : IsSeparator U) (M : CochainComplex C ℤ)
    (hM : M.Acyclic) (n : ℤ) (ψ : U ⟶ M.X n) (r : ℕ) :
    Subobject.smallCardinal ((descend M n ψ r).sub : C) ≤
      (growth U)^[r] (Subobject.smallCardinal U) := by
  induction r with
  | zero =>
      change Subobject.smallCardinal (imageSubobject ψ : C) ≤ Subobject.smallCardinal U
      exact smallCardinal_le_of_epi (factorThruImageSubobject ψ)
  | succ r ih =>
      let T := descend M n ψ r
      haveI : Epi (inverseImageπ T) := descend_inverseImage_epi hU M hM n ψ r
      change Subobject.smallCardinal
        (Subobject.mk ((refinement U (inverseImageπ T)).arrow ≫ inverseImageι T) : C) ≤ _
      calc
        _ ≤ Subobject.smallCardinal (refinement U (inverseImageπ T) : C) :=
          Subobject.smallCardinal_le_of_mono (Subobject.underlyingIso
            ((refinement U (inverseImageπ T)).arrow ≫ inverseImageι T)).hom
        _ ≤ growth U (Subobject.smallCardinal (kernel T.d)) :=
          refinement_cardinal hU (inverseImageπ T)
        _ ≤ growth U (Subobject.smallCardinal (T.sub : C)) :=
          growth_mono U (Subobject.smallCardinal_le_of_mono (kernel.ι T.d))
        _ ≤ growth U ((growth U)^[r] (Subobject.smallCardinal U)) := growth_mono U ih
        _ = (growth U)^[r + 1] (Subobject.smallCardinal U) :=
          (Function.iterate_succ_apply' _ _ _).symm

/-- The chosen subobject in every degree: descending terms, the upper image, then zero. -/
def term {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n) (i : ℤ) :
    Subobject (M.X i) :=
  open Classical in
  if hi : i ≤ n then
    let e : degree n (n - i).toNat = i := by rw [degree_eq]; omega
    e ▸ (descend M n ψ (n - i).toNat).sub
  else if hi : i = n + 1 then
    hi.symm ▸ imageSubobject (ψ ≫ M.d n (n + 1))
  else ⊥

/-- Equal recursion indices give equal subobjects after transport to the same degree. -/
theorem descend_sub_transport {U : C} (M : CochainComplex C ℤ) (n : ℤ)
    (ψ : U ⟶ M.X n) {r s : ℕ} (h : r = s) (e : degree n r = degree n s) :
    e ▸ (descend M n ψ r).sub = (descend M n ψ s).sub := by
  subst s
  rfl

/-- Evaluating at a recursive degree removes the equality transport in `term`. -/
theorem term_degree {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n)
    (r : ℕ) : term M n ψ (degree n r) = (descend M n ψ r).sub := by
  classical
  have hle : degree n r ≤ n := by rw [degree_eq]; omega
  have hr : (n - degree n r).toNat = r := by rw [degree_eq]; omega
  simp only [term, dif_pos hle]
  exact descend_sub_transport M n ψ hr _

/-- The upper image is the only term above the seed degree which can be nonzero. -/
theorem term_upper {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n) :
    term M n ψ (n + 1) = imageSubobject (ψ ≫ M.d n (n + 1)) := by
  classical
  simp [term, show ¬ n + 1 ≤ n by omega]

/-- The termwise inclusions are closed under the ambient differential. This is an equation,
not an existential factorization from which a morphism is chosen. -/
theorem term_condition {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n)
    (i j : ℤ) :
    ((term M n ψ i).arrow ≫ M.d i j) ≫ cokernel.π (term M n ψ j).arrow = 0 := by
  classical
  by_cases hij : i + 1 = j
  · subst j
    by_cases hi : i ≤ n
    · by_cases hin : i = n
      · subst i
        have ht : term M n ψ n = imageSubobject ψ := by
          simpa only [degree, descend, initial] using term_degree M n ψ 0
        rw [ht, term_upper]
        exact initial_condition M n ψ
      · have hi : i < n := lt_of_le_of_ne hi hin
        let r := (n - (i + 1)).toNat
        have hr : degree n r = i + 1 := by rw [degree_eq]; dsimp [r]; omega
        have hrs : degree n (r + 1) = i := by rw [degree, hr]; omega
        have hstep :
            ((term M n ψ (degree n (r + 1))).arrow ≫
              M.d (degree n (r + 1)) (degree n r)) ≫
                cokernel.π (term M n ψ (degree n r)).arrow = 0 := by
          rw [term_degree, term_degree]
          change ((lower U (descend M n ψ r)).sub.arrow ≫
            M.d (degree n r - 1) (degree n r)) ≫
              cokernel.π (descend M n ψ r).sub.arrow = 0
          rw [lower_comm]
          simpa only [Category.assoc, comp_zero] using
            congrArg (fun f ↦ (lower U (descend M n ψ r)).d ≫ f)
              (cokernel.condition (descend M n ψ r).sub.arrow)
        rw [hrs, hr] at hstep
        exact hstep
    · by_cases hi' : i = n + 1
      · subst i
        rw [term_upper]
        have hz : (imageSubobject (ψ ≫ M.d n (n + 1))).arrow ≫
            M.d (n + 1) (n + 1 + 1) = 0 :=
          imageSubobject_arrow_comp_eq_zero (by
            rw [Category.assoc, M.d_comp_d, comp_zero])
        rw [hz, zero_comp]
      · have ht : term M n ψ i = ⊥ := by simp [term, hi, hi']
        rw [ht]
        simp
  · rw [M.shape i j (by simpa using hij), comp_zero, zero_comp]

/-- The full termwise subcomplex, with native kernel lifts for all restricted differentials. -/
@[stacks 079K "actual termwise subcomplex"]
def termwise {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n) :
    HomologicalComplex.TermwiseSubcomplex M where
  X := term M n ψ
  d i j := Abelian.monoLift (term M n ψ j).arrow
    ((term M n ψ i).arrow ≫ M.d i j) (term_condition M n ψ i j)
  comm _ _ := (Abelian.monoLift_comp _ _ _).symm

/-- All terms strictly above `n + 1` are zero by construction. -/
theorem term_eq_bot {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n)
    (i : ℤ) (hi : n + 1 < i) : term M n ψ i = ⊥ := by
  simp [term, show ¬ i ≤ n by omega, show i ≠ n + 1 by omega]

/-- Bounded-above support is literal zero support above the upper image. -/
theorem termwise_isZero {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n)
    (i : ℤ) (hi : n + 1 < i) : IsZero ((termwise M n ψ).X i : C) := by
  change IsZero (term M n ψ i : C)
  rw [term_eq_bot M n ψ i hi]
  exact (isZero_zero C).of_iso Subobject.botCoeIsoZero

/-- The lower refinement surjects onto the kernel of the preceding differential. -/
theorem lower_exact {U : C} (hU : IsSeparator U) {M : CochainComplex C ℤ} {k : ℤ}
    (T : DownTerm M k) [Epi (inverseImageπ T)] :
    (ShortComplex.mk (lower U T).d T.d (by
      simp only [lower, Category.assoc, kernel.condition, comp_zero])).Exact := by
  have hz : (lower U T).d ≫ T.d = 0 := by
    simp only [lower, Category.assoc, kernel.condition, comp_zero]
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  change Epi (kernel.lift T.d (lower U T).d hz)
  have heq : kernel.lift T.d (lower U T).d hz =
      (Subobject.underlyingIso
        ((refinement U (inverseImageπ T)).arrow ≫ inverseImageι T)).hom ≫
          ((refinement U (inverseImageπ T)).arrow ≫ inverseImageπ T) := by
    apply (cancel_mono (kernel.ι T.d)).mp
    simp only [kernel.lift_ι, lower, Category.assoc]
  rw [heq]
  haveI := refinement_epi hU (inverseImageπ T)
  infer_instance

/-- Exactness of a lower step transfers along the canonical subobject isomorphisms.
Only the outgoing inclusion in the ambient complex needs to be monic. -/
theorem termwise_exact_of_lower {U : C} (hU : IsSeparator U)
    {M : CochainComplex C ℤ} (S : HomologicalComplex.TermwiseSubcomplex M)
    (k l : ℤ) (T : DownTerm M k) [Epi (inverseImageπ T)]
    (hl : S.X (k - 1) = (lower U T).sub) (hm : S.X k = T.sub)
    (b : T.target ⟶ M.X l) [Mono b]
    (hc : T.sub.arrow ≫ M.d k l = T.d ≫ b) :
    imageSubobject (S.d (k - 1) k) = kernelSubobject (S.d k l) := by
  let e₁ := Subobject.isoOfEq _ _ hl.symm
  let e₂ := Subobject.isoOfEq _ _ hm.symm
  have he₁ : e₁.hom ≫ (S.X (k - 1)).arrow = (lower U T).sub.arrow := by simp [e₁]
  have he₂ : e₂.hom ≫ (S.X k).arrow = T.sub.arrow := by simp [e₂]
  let A := ShortComplex.mk (lower U T).d T.d (by
    simp only [lower, Category.assoc, kernel.condition, comp_zero])
  let B := ShortComplex.mk (S.d (k - 1) k) (S.d k l ≫ (S.X l).arrow) (by
    rw [← Category.assoc, S.d_comp_d, zero_comp])
  let φ : A ⟶ B := ShortComplex.homMk e₁.hom e₂.hom b (by
    apply (cancel_mono (S.X k).arrow).mp
    change (e₁.hom ≫ S.d (k - 1) k) ≫ (S.X k).arrow =
      ((lower U T).d ≫ e₂.hom) ≫ (S.X k).arrow
    calc
      _ = (e₁.hom ≫ (S.X (k - 1)).arrow) ≫ M.d (k - 1) k := by
        rw [Category.assoc, ← S.comm, ← Category.assoc]
      _ = (lower U T).d ≫ T.sub.arrow := by rw [he₁, lower_comm]
      _ = _ := by rw [Category.assoc, he₂]) (by
    change e₂.hom ≫ (S.d k l ≫ (S.X l).arrow) = T.d ≫ b
    rw [← S.comm, ← Category.assoc, he₂, hc])
  haveI : Epi φ.τ₁ := inferInstanceAs (Epi e₁.hom)
  haveI : IsIso φ.τ₂ := inferInstanceAs (IsIso e₂.hom)
  haveI : Mono φ.τ₃ := inferInstanceAs (Mono b)
  have hB : B.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp
    (lower_exact hU T)
  let D := ShortComplex.mk (S.d (k - 1) k) (S.d k l) (S.d_comp_d _ _ _)
  let χ : D ⟶ B := ShortComplex.homMk (𝟙 _) (𝟙 _) (S.X l).arrow (by simp [B, D])
    (by simp [B, D])
  haveI : Epi χ.τ₁ := inferInstanceAs (Epi (𝟙 (S.X (k - 1) : C)))
  haveI : IsIso χ.τ₂ := inferInstanceAs (IsIso (𝟙 (S.X k : C)))
  haveI : Mono χ.τ₃ := inferInstanceAs (Mono (S.X l).arrow)
  exact (ShortComplex.exact_iff_image_eq_kernel D).mp
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono χ).mpr hB)

/-- The image differential at the top of the seed construction is epic. -/
theorem termwise_upper_epi {U : C} (M : CochainComplex C ℤ) (n : ℤ)
    (ψ : U ⟶ M.X n) : Epi ((termwise M n ψ).d n (n + 1)) := by
  let S := termwise M n ψ
  have ht : S.X n = imageSubobject ψ := by
    simpa only [S, termwise, degree, descend, initial] using term_degree M n ψ 0
  let e₁ := Subobject.isoOfEq _ _ ht
  let e₂ := Subobject.isoOfEq _ _ (term_upper M n ψ)
  have he₁ : e₁.inv ≫ (S.X n).arrow = (imageSubobject ψ).arrow := by simp [e₁]
  have he₂ : e₂.hom ≫ (imageSubobject (ψ ≫ M.d n (n + 1))).arrow =
      (S.X (n + 1)).arrow := by simp [e₂, S, termwise]
  have hfac : (factorThruImageSubobject ψ ≫ e₁.inv) ≫
      (S.d n (n + 1) ≫ e₂.hom) = factorThruImageSubobject (ψ ≫ M.d n (n + 1)) := by
    apply (cancel_mono (imageSubobject (ψ ≫ M.d n (n + 1))).arrow).mp
    calc
      _ = factorThruImageSubobject ψ ≫ (e₁.inv ≫ (S.X n).arrow) ≫ M.d n (n + 1) := by
        simp only [Category.assoc, he₂, ← S.comm]
      _ = ψ ≫ M.d n (n + 1) := by
        rw [he₁, ← Category.assoc, imageSubobject_arrow_comp]
      _ = _ := (imageSubobject_arrow_comp _).symm
  haveI : Epi (S.d n (n + 1) ≫ e₂.hom) := epi_of_epi_fac hfac
  exact (epi_comp_iff_of_isIso (S.d n (n + 1)) e₂.hom).mp inferInstance

/-- Acyclicity of the source supplies exactness at every recursively constructed term. -/
theorem termwise_exact {U : C} (hU : IsSeparator U) (M : CochainComplex C ℤ)
    (hM : M.Acyclic) (n : ℤ) (ψ : U ⟶ M.X n) (i : ℤ) :
    imageSubobject ((termwise M n ψ).d (i - 1) i) =
      kernelSubobject ((termwise M n ψ).d i (i + 1)) := by
  let S := termwise M n ψ
  by_cases hi : i ≤ n
  · let r := (n - i).toNat
    have hr : degree n r = i := by rw [degree_eq]; dsimp [r]; omega
    suffices hs : ∀ r : ℕ,
        imageSubobject (S.d (degree n r - 1) (degree n r)) =
          kernelSubobject (S.d (degree n r) (degree n r + 1)) by
      have h := hs r
      rw [hr] at h
      exact h
    intro r
    have hl : S.X (degree n r - 1) = (lower U (descend M n ψ r)).sub := by
      simpa only [S, termwise, degree, descend] using term_degree M n ψ (r + 1)
    have hm : S.X (degree n r) = (descend M n ψ r).sub := term_degree M n ψ r
    cases r with
    | zero =>
        haveI : Epi (inverseImageπ (initial M n ψ)) :=
          descend_inverseImage_epi hU M hM n ψ 0
        exact termwise_exact_of_lower hU S n (n + 1) (initial M n ψ) hl hm
          (imageSubobject (ψ ≫ M.d n (n + 1))).arrow
          (Abelian.monoLift_comp _ _ (initial_condition M n ψ)).symm
    | succ r =>
        haveI : Epi (inverseImageπ (lower U (descend M n ψ r))) :=
          descend_inverseImage_epi hU M hM n ψ (r + 1)
        change imageSubobject (S.d (degree n r - 1 - 1) (degree n r - 1)) =
          kernelSubobject (S.d (degree n r - 1) (degree n r - 1 + 1))
        rw [sub_add_cancel]
        exact termwise_exact_of_lower hU S (degree n r - 1) (degree n r)
          (lower U (descend M n ψ r)) hl hm (descend M n ψ r).sub.arrow
          (lower_comm U (descend M n ψ r))
  · let D := ShortComplex.mk (S.d (i - 1) i) (S.d i (i + 1)) (S.d_comp_d _ _ _)
    apply (ShortComplex.exact_iff_image_eq_kernel D).mp
    by_cases hi' : i = n + 1
    · subst i
      haveI : Epi D.f := by
        change Epi (S.d (n + 1 - 1) (n + 1))
        rw [add_sub_cancel_right]
        exact termwise_upper_epi M n ψ
      exact (D.exact_iff_epi ((termwise_isZero M n ψ (n + 1 + 1) (by omega)).eq_of_tgt _ _)).mpr
        inferInstance
    · exact D.exact_of_isZero_X₂ (termwise_isZero M n ψ i (by omega))

/-- The uniform cardinal controls every term, as in the descending induction of 079K. -/
theorem termwise_cardinal (M : CochainComplex C ℤ) (hM : M.Acyclic)
    (n : ℤ) (ψ : separator C ⟶ M.X n) (i : ℤ) :
    Cardinal.lift.{w, max u v} (Cardinal.mk (Subobject ((termwise M n ψ).X i : C))) ≤
      Cardinal.lift.{max u v, w} (bound C) := by
  suffices hs : Subobject.smallCardinal (term M n ψ i : C) ≤ bound C by
    change Cardinal.lift.{w, max u v} (Cardinal.mk (Subobject (term M n ψ i : C))) ≤ _
    simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{max u v}.mpr hs
  by_cases hi : i ≤ n
  · let r := (n - i).toNat
    have hr : degree n r = i := by rw [degree_eq]; dsimp [r]; omega
    rw [← hr, term_degree]
    exact (descend_cardinal (isSeparator_separator C) M hM n ψ r).trans
      (iterate_growth_le_bound r)
  · by_cases hi' : i = n + 1
    · subst i
      rw [term_upper]
      exact (smallCardinal_le_of_epi (factorThruImageSubobject (ψ ≫ M.d n (n + 1)))).trans
        (iterate_growth_le_bound 0)
    · have hz : IsZero (term M n ψ i : C) := termwise_isZero M n ψ i (by omega)
      haveI : Mono (0 : (term M n ψ i : C) ⟶ separator C) := hz.mono _
      exact (Subobject.smallCardinal_le_of_mono
        (0 : (term M n ψ i : C) ⟶ separator C)).trans (iterate_growth_le_bound 0)

/-- The constructed subcomplex is bounded above, acyclic, and uniformly small. -/
theorem termwise_boundedBy (M : CochainComplex C ℤ) (hM : M.Acyclic)
    (n : ℤ) (ψ : separator C ⟶ M.X n) : BoundedBy (bound C) (termwise M n ψ).complex := by
  refine ⟨⟨n + 1, ?_⟩, ?_, termwise_cardinal M hM n ψ⟩
  · exact (CochainComplex.isStrictlyLE_iff _ _).2 (termwise_isZero M n ψ)
  · exact (HomologicalComplex.TermwiseSubcomplex.acyclic_iff_image_eq_kernel _).2
      (termwise_exact (isSeparator_separator C) M hM n ψ)

/-- The seed factors through the constructed degree `n`. -/
theorem seed_factors {U : C} (M : CochainComplex C ℤ) (n : ℤ) (ψ : U ⟶ M.X n) :
    (term M n ψ n).Factors ψ := by
  classical
  have ht : term M n ψ n = imageSubobject ψ := by
    simpa only [degree, descend, initial] using term_degree M n ψ 0
  rw [ht]
  simpa only [imageSubobject_arrow_comp] using
    (Subobject.factors_comp_arrow (factorThruImageSubobject ψ))

/-- The subcomplex supplied to the reduction tower; only the seed map and degree are chosen. -/
def subcomplex (M : CochainComplex C ℤ) (hne : ¬ IsZero M) : Subobject M :=
  (termwise M (seedDegree (isSeparator_separator C) M hne)
    (seedMap (isSeparator_separator C) M hne)).toSubobject

/-- A nonzero seed makes the constructed subcomplex nonzero. -/
theorem subcomplex_not_isZero (M : CochainComplex C ℤ) (hne : ¬ IsZero M) :
    ¬ IsZero (subcomplex M hne : CochainComplex C ℤ) := by
  intro hz
  let n := seedDegree (isSeparator_separator C) M hne
  let ψ := seedMap (isSeparator_separator C) M hne
  let S := termwise M n ψ
  have hzS : IsZero S.complex := hz.of_iso S.underlyingIso.symm
  have hzn : IsZero (term M n ψ n : C) :=
    (HomologicalComplex.eval C (.up ℤ) n).map_isZero hzS
  have hf := seed_factors M n ψ
  apply seedMap_ne_zero (isSeparator_separator C) M hne
  change ψ = 0
  rw [← Subobject.factorThru_arrow (term M n ψ n) ψ hf,
    hzn.eq_of_src (term M n ψ n).arrow 0, comp_zero]

theorem subcomplex_boundedBy (M : CochainComplex C ℤ) (hM : M.Acyclic) (hne : ¬ IsZero M) :
    BoundedBy (bound C) (subcomplex M hne : CochainComplex C ℤ) :=
  (termwise_boundedBy M hM _ _).of_iso
    (termwise M (seedDegree (isSeparator_separator C) M hne)
      (seedMap (isSeparator_separator C) M hne)).underlyingIso.symm

/-- Ambient-category producer of the actual 079K (1) supply. -/
@[stacks 079K "Grothendieck subcomplex supply"]
def subcomplexSupply (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C] :
    SubcomplexSupply C (bound C) where
  sub M _ hne := subcomplex M hne
  not_isZero M _ hne := subcomplex_not_isZero M hne
  boundedBy M hM hne := subcomplex_boundedBy M hM hne

end SmallAcyclic.Grothendieck

end CochainComplex
