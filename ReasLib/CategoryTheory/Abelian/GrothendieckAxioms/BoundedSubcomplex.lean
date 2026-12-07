module

public import ReasLib.CategoryTheory.Abelian.SeparatorCoproduct.Refinement.Grothendieck
public import ReasLib.Algebra.Homology.CochainComplex.Subobject.Termwise
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

@[expose] public section

/-!
# Cardinal estimates for bounded subcomplex constructions

These are the one-step estimates used in descending constructions of subcomplexes:
subobjects do not increase size, and lifting a prescribed subobject along an epimorphism
costs one application of the coproduct growth function. The finite-stage bound below
bounds all finite stages, but makes no assertion that growth preserves that bound.
The strict Brown cutoff below additionally closes under growth and countable sums.
This is a cardinal estimate; factorization of derived morphisms is a separate construction.
-/

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false

universe w v u

namespace CategoryTheory.GrothendieckBoundedSubcomplex

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- An explicit increasing sequence of budgets, including the size of a detecting seed. -/
noncomputable def stage (G : C) : ℕ → Cardinal.{w}
  | 0 => Subobject.smallCardinal.{w} G + Cardinal.aleph0
  | n + 1 => stage G n + Subobject.smallCoproductCardinal G (stage G n)

/-- A single cardinal depending only on the chosen generator bounds all finite stages. -/
noncomputable def finiteStageBound (G : C) : Cardinal.{w} :=
  Cardinal.aleph0 + Cardinal.sum (stage G)

theorem stage_le_succ (G : C) (n : ℕ) : stage G n ≤ stage G (n + 1) :=
  le_add_right le_rfl

theorem growth_stage_le_succ (G : C) (n : ℕ) :
    Subobject.smallCoproductCardinal G (stage G n) ≤ stage G (n + 1) :=
  le_add_left le_rfl

theorem stage_le_finiteStageBound (G : C) (n : ℕ) :
    stage G n ≤ finiteStageBound G :=
  (Cardinal.le_sum (stage G) n).trans (le_add_left le_rfl)

/-- Successive refinement costs one stage, not growth evaluated at the final bound. -/
theorem growth_le_next_stage (G : C) {κ : Cardinal.{w}} {n : ℕ}
    (hκ : κ ≤ stage G n) :
    Subobject.smallCoproductCardinal G κ ≤ stage G (n + 1) :=
  (Subobject.smallCoproductCardinal_mono G hκ).trans (growth_stage_le_succ G n)

/-- A uniform strict Brown cutoff depending only on the category and its chosen generator. -/
noncomputable def brownBound (G : C) : Cardinal.{w} :=
  Cardinal.GrowthClosure.bound (fun κ ↦ Subobject.smallCoproductCardinal G κ)
    (Subobject.smallCardinal.{w} G)

theorem seed_lt_brownBound (G : C) :
    Subobject.smallCardinal.{w} G < brownBound G :=
  Cardinal.GrowthClosure.seed_lt_bound
    (growth := fun κ ↦ Subobject.smallCoproductCardinal G κ)
    (fun _ _ h ↦ Subobject.smallCoproductCardinal_mono G h) (Subobject.smallCardinal G)

/-- The strict cutoff closes under one refinement step, without any assertion about
`smallCoproductCardinal G (brownBound G)`. -/
theorem growth_lt_brownBound (G : C) {μ : Cardinal.{w}} (hμ : μ < brownBound G) :
    Subobject.smallCoproductCardinal G μ < brownBound G :=
  Cardinal.GrowthClosure.growth_lt_bound
    (growth := fun κ ↦ Subobject.smallCoproductCardinal G κ)
    (fun _ _ h ↦ Subobject.smallCoproductCardinal_mono G h) (Subobject.smallCardinal G) hμ

/-- Countable total budgets remain strictly below the same uniform cutoff. -/
theorem sum_lt_brownBound (G : C) (μ : ℕ → Cardinal.{w})
    (hμ : ∀ n, μ n < brownBound G) : Cardinal.sum μ < brownBound G :=
  Cardinal.GrowthClosure.sum_lt_bound
    (growth := fun κ ↦ Subobject.smallCoproductCardinal G κ)
    (fun _ _ h ↦ Subobject.smallCoproductCardinal_mono G h) (Subobject.smallCardinal G) μ hμ

/-- The image of a map from the generator is a bounded seed, independently of its target. -/
theorem seed_cardinal_le {G Z : C} (f : G ⟶ Z) :
    Subobject.smallCardinal.{w} (imageSubobject f : C) ≤
      Subobject.smallCardinal.{w} G := by
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [Subobject.smallCardinal, Cardinal.lift_mk_shrink'] using
    Cardinal.lift_le.{w}.mpr (Subobject.cardinalMk_image_le f)

/-- A nonzero quotient map is detected on an image of the separator of bounded size.
Applied to cycles mapping onto nonzero cohomology, this supplies the nonempty seed;
no detection property is imposed on a model type as an input field. -/
theorem exists_detecting_seed {G Z H : C} (hG : IsSeparator G)
    (q : Z ⟶ H) (hq : q ≠ 0) :
    ∃ f : G ⟶ Z,
      (imageSubobject f).arrow ≫ q ≠ 0 ∧
      Subobject.smallCardinal.{w} (imageSubobject f : C) ≤
        Subobject.smallCardinal.{w} G := by
  classical
  have hf : ∃ f : G ⟶ Z, f ≫ q ≠ 0 := by
    by_contra! h
    exact hq (hG.def q 0 (fun f ↦ by simpa using h f))
  obtain ⟨f, hf⟩ := hf
  refine ⟨f, ?_, seed_cardinal_le f⟩
  intro h
  apply hf
  rw [← imageSubobject_arrow_comp f, Category.assoc, h, comp_zero]

/-- A prescribed subobject can be lifted along an epimorphism without paying for the
size of the ambient target. The construction is the existing separator refinement of
the pullback epimorphism, followed by the monomorphic projection. -/
theorem exists_bounded_lift {G M N : C} (hG : IsSeparator G)
    (π : M ⟶ N) [Epi π] (S : Subobject N) :
    ∃ (P : Subobject M) (p : (P : C) ⟶ (S : C)),
      Epi p ∧ P.arrow ≫ π = p ≫ S.arrow ∧
      Subobject.smallCardinal.{w} (P : C) ≤
        Subobject.smallCoproductCardinal G (Subobject.smallCardinal.{w} (S : C)) := by
  classical
  let F := SeparatorEpi.Family.ofSeparator hG (pullback.snd π S.arrow)
  let a := F.refinement.arrow ≫ pullback.fst π S.arrow
  let P := Subobject.mk a
  let e : (P : C) ≅ (F.refinement : C) := Subobject.underlyingIso a
  let p := e.hom ≫ F.toTarget
  haveI := F.epi_toTarget
  refine ⟨P, p, inferInstance, ?_, ?_⟩
  · change (Subobject.mk a).arrow ≫ π = _
    rw [← Subobject.underlyingIso_hom_comp_eq_mk a]
    dsimp only [p, e, a, SeparatorEpi.Family.toTarget]
    simp only [Category.assoc, pullback.condition]
  · have h := (Subobject.cardinalMk_eq_of_iso e).le.trans F.cardinalMk_refinement_le
    rw [SeparatorEpi.familyBound,
      Subobject.cardinalMk_coprod_const_eq_coproductCardinal G
        (Subobject.smallCardinal.{w} (S : C)) rfl] at h
    apply Cardinal.lift_le.{max u v}.mp
    simpa only [Subobject.smallCardinal, Subobject.smallCoproductCardinal,
      Subobject.coproductCardinal, Cardinal.lift_mk_shrink'] using
        Cardinal.lift_le.{w}.mpr h

/-- Successive epi refinements preserve the strict uniform bound. -/
theorem exists_bounded_lift_lt {G M N : C} (hG : IsSeparator G)
    (π : M ⟶ N) [Epi π] (S : Subobject N)
    (hS : Subobject.smallCardinal.{w} (S : C) < brownBound G) :
    ∃ (P : Subobject M) (p : (P : C) ⟶ (S : C)),
      Epi p ∧ P.arrow ≫ π = p ≫ S.arrow ∧
      Subobject.smallCardinal.{w} (P : C) < brownBound G := by
  obtain ⟨P, p, hp, heq, hsize⟩ := exists_bounded_lift hG π S
  exact ⟨P, p, hp, heq, hsize.trans_lt (growth_lt_brownBound G hS)⟩

/-- The differential closure of an arbitrary graded seed. No cycle or support condition
is imposed on the seed: in degree `i` we add the image of its preceding term. -/
noncomputable def differentialClosureX {M : CochainComplex C ℤ}
    (S : ∀ i : ℤ, Subobject (M.X i)) (i : ℤ) : Subobject (M.X i) :=
  S i ⊔ imageSubobject ((S (i - 1)).arrow ≫ M.d (i - 1) i)

/-- The seed embeds in its differential closure in every degree. -/
theorem le_differentialClosureX {M : CochainComplex C ℤ}
    (S : ∀ i : ℤ, Subobject (M.X i)) (i : ℤ) :
    S i ≤ differentialClosureX S i := le_sup_left

/-- Stability of the explicit closure under all ambient differentials. -/
theorem differentialClosure_factors {M : CochainComplex C ℤ}
    (S : ∀ i : ℤ, Subobject (M.X i)) (i j : ℤ) :
    (differentialClosureX S j).Factors
      ((differentialClosureX S i).arrow ≫ M.d i j) := by
  by_cases hij : i + 1 = j
  · subst j
    apply (pullback_factors_iff (M.d i (i + 1)) _ _).mp
    apply Subobject.factors_of_le _ ?_ (Subobject.factors_self _)
    apply sup_le
    · apply Subobject.le_of_factors
      apply pullback_factors
      apply Subobject.factors_of_le _ (show
        imageSubobject ((S i).arrow ≫ M.d i (i + 1)) ≤
          differentialClosureX S (i + 1) by
            have hi : i + 1 - 1 = i := by omega
            dsimp only [differentialClosureX]
            have he := congrArg
              (fun k : ℤ ↦ imageSubobject ((S k).arrow ≫ M.d k (i + 1))) hi
            rw [he]
            exact le_sup_right)
      simpa only [Category.id_comp] using
        imageSubobject_factors_comp_self ((S i).arrow ≫ M.d i (i + 1))
          (𝟙 (S i : C))
    · apply Subobject.le_of_factors
      apply pullback_factors
      rw [imageSubobject_arrow_comp_eq_zero (by
        rw [Category.assoc, M.d_comp_d, comp_zero])]
      exact Subobject.factors_zero
  · rw [M.shape i j hij, comp_zero]
    exact Subobject.factors_zero

/-- A genuine subcomplex generated by an arbitrary graded family, using the unique
factorizations through its explicitly specified subobjects. -/
noncomputable def differentialClosure {M : CochainComplex C ℤ}
    (S : ∀ i : ℤ, Subobject (M.X i)) : HomologicalComplex.TermwiseSubcomplex M where
  X := differentialClosureX S
  d i j := (differentialClosureX S j).factorThru
    ((differentialClosureX S i).arrow ≫ M.d i j) (differentialClosure_factors S i j)
  comm i j := (Subobject.factorThru_arrow _ _ _).symm

/-- The closure is the least subcomplex containing the graded seed. -/
theorem differentialClosure_le {M : CochainComplex C ℤ}
    (S : ∀ i : ℤ, Subobject (M.X i)) (T : HomologicalComplex.TermwiseSubcomplex M)
    (h : ∀ i, S i ≤ T.X i) (i : ℤ) : differentialClosureX S i ≤ T.X i := by
  apply sup_le (h i)
  apply imageSubobject_le _ (Subobject.ofLE _ _ (h (i - 1)) ≫ T.d (i - 1) i)
  rw [Category.assoc, ← T.comm, ← Category.assoc, Subobject.ofLE_arrow]

/-- The degreewise seed maps into the generated complex. -/
noncomputable def toDifferentialClosure {M : CochainComplex C ℤ}
    (S : ∀ i : ℤ, Subobject (M.X i)) (i : ℤ) :
    (S i : C) ⟶ (differentialClosure S).complex.X i :=
  Subobject.ofLE _ _ (le_differentialClosureX S i)

@[reassoc (attr := simp)]
theorem toDifferentialClosure_arrow {M : CochainComplex C ℤ}
    (S : ∀ i : ℤ, Subobject (M.X i)) (i : ℤ) :
    toDifferentialClosure S i ≫ (differentialClosure S).inclusion.f i = (S i).arrow :=
  Subobject.ofLE_arrow _

/-- A finite sum of bounded subobjects costs one application of the existing generator
coproduct growth function. The separator hypothesis is essential. -/
theorem smallCardinal_sup_le {G X : C} (hG : IsSeparator G) (S T : Subobject X) :
    Subobject.smallCardinal.{w} ((S ⊔ T : Subobject X) : C) ≤
      Subobject.smallCoproductCardinal G
        (Subobject.smallCardinal.{w} (S : C) + Subobject.smallCardinal.{w} (T : C)) := by
  classical
  let F := SeparatorEpi.Family.ofSeparator hG (𝟙 (S : C))
  let H := SeparatorEpi.Family.ofSeparator hG (𝟙 (T : C))
  let I := Shrink.{w} (Subobject (S : C))
  let J := Shrink.{w} (Subobject (T : C))
  let f : (∐ fun _ : I ⊕ J ↦ G) ⟶ X :=
    Sigma.desc (Sum.elim (fun i ↦ F.component i ≫ S.arrow)
      (fun j ↦ H.component j ≫ T.arrow))
  have hS : S ≤ imageSubobject f := by
    haveI := F.epi_map_of_identity
    have h := imageSubobject_comp_le
      (Sigma.desc (fun i : I ↦ Sigma.ι (fun _ : I ⊕ J ↦ G) (Sum.inl i))) f
    have he : Sigma.desc (fun i : I ↦ Sigma.ι (fun _ : I ⊕ J ↦ G) (Sum.inl i)) ≫ f =
        F.map ≫ S.arrow := by
      apply Sigma.hom_ext
      intro i
      simp [f, SeparatorEpi.Family.map, ← Category.assoc, Sigma.ι_desc]
    rw [he, imageSubobject_comp_eq_of_epi_left, imageSubobject_mono,
      Subobject.mk_arrow] at h
    exact h
  have hT : T ≤ imageSubobject f := by
    haveI := H.epi_map_of_identity
    have h := imageSubobject_comp_le
      (Sigma.desc (fun j : J ↦ Sigma.ι (fun _ : I ⊕ J ↦ G) (Sum.inr j))) f
    have he : Sigma.desc (fun j : J ↦ Sigma.ι (fun _ : I ⊕ J ↦ G) (Sum.inr j)) ≫ f =
        H.map ≫ T.arrow := by
      apply Sigma.hom_ext
      intro j
      simp [f, SeparatorEpi.Family.map, ← Category.assoc, Sigma.ι_desc]
    rw [he, imageSubobject_comp_eq_of_epi_left, imageSubobject_mono,
      Subobject.mk_arrow] at h
    exact h
  have he : imageSubobject f = S ⊔ T := by
    apply le_antisymm
    · apply imageSubobject_le f (Sigma.desc (Sum.elim
        (fun i ↦ F.component i ≫ Subobject.ofLE S (S ⊔ T) le_sup_left)
        (fun j ↦ H.component j ≫ Subobject.ofLE T (S ⊔ T) le_sup_right)))
      apply Sigma.hom_ext
      intro i
      cases i <;> simp [f]
    · exact sup_le hS hT
  rw [← he]
  have h := Subobject.cardinalMk_image_le f
  rw [Subobject.cardinalMk_coprod_const_eq_coproductCardinal G
    (Subobject.smallCardinal.{w} (S : C) + Subobject.smallCardinal.{w} (T : C))
    (by simpa only [Cardinal.lift_id] using Cardinal.mk_sum I J)] at h
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [Subobject.smallCardinal, Subobject.smallCoproductCardinal,
    Subobject.coproductCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{w}.mpr h

/-- Pointwise budgets for differential closure, allowing a different bound in every degree. -/
noncomputable def differentialClosureBudget (G : C) (κ : ℤ → Cardinal.{w})
    (i : ℤ) : Cardinal.{w} :=
  Subobject.smallCoproductCardinal G (κ i + κ (i - 1))

/-- Differential closure of a termwise bounded seed stays bounded independently of the
size and homology of the ambient complex. -/
theorem differentialClosure_cardinal_le {G : C} (hG : IsSeparator G)
    {M : CochainComplex C ℤ} (S : ∀ i : ℤ, Subobject (M.X i))
    (κ : ℤ → Cardinal.{w})
    (hS : ∀ i, Subobject.smallCardinal.{w} (S i : C) ≤ κ i) (i : ℤ) :
    Subobject.smallCardinal.{w} ((differentialClosure S).complex.X i) ≤
      differentialClosureBudget G κ i := by
  exact (smallCardinal_sup_le hG _ _).trans
    (Subobject.smallCoproductCardinal_mono G
      (add_le_add (hS i) ((seed_cardinal_le _).trans (hS (i - 1)))))

/-- Comparable termwise subcomplexes have the canonical componentwise inclusion. -/
noncomputable def inclusionOfLE {M : CochainComplex C ℤ}
    (S T : HomologicalComplex.TermwiseSubcomplex M) (h : ∀ i, S.X i ≤ T.X i) :
    S.complex ⟶ T.complex where
  f i := Subobject.ofLE _ _ (h i)
  comm' i j _ := by
    change Subobject.ofLE _ _ (h i) ≫ T.d i j = S.d i j ≫ Subobject.ofLE _ _ (h j)
    apply (cancel_mono (T.X j).arrow).mp
    rw [Category.assoc, ← T.comm, ← Category.assoc, Subobject.ofLE_arrow,
      S.comm, Category.assoc, Subobject.ofLE_arrow]

@[reassoc (attr := simp)]
theorem inclusionOfLE_inclusion {M : CochainComplex C ℤ}
    (S T : HomologicalComplex.TermwiseSubcomplex M) (h : ∀ i, S.X i ≤ T.X i) :
    inclusionOfLE S T h ≫ T.inclusion = S.inclusion := by
  ext i
  exact Subobject.ofLE_arrow (h i)

/-- The stalk subcomplex generated by a map into cycles. Its sole nonzero term is
an actual image, rather than a representative selected by an existence theorem. -/
noncomputable def seedComplex {G : C} {K : CochainComplex C ℤ} {n : ℤ}
    (f : G ⟶ K.cycles n) : CochainComplex C ℤ :=
  (HomologicalComplex.single C (ComplexShape.up ℤ) n).obj (imageSubobject f : C)

/-- The explicit inclusion of the seed stalk in the ambient complex. -/
noncomputable def seedInclusion {G : C} {K : CochainComplex C ℤ} {n : ℤ}
    (f : G ⟶ K.cycles n) : seedComplex f ⟶ K :=
  HomologicalComplex.mkHomFromSingle ((imageSubobject f).arrow ≫ K.iCycles n)
    (fun j _ ↦ by simp only [Category.assoc, K.iCycles_d, comp_zero])

omit [IsGrothendieckAbelian.{w} C] in
theorem seedInclusion_mono {G : C} {K : CochainComplex C ℤ} {n : ℤ}
    (f : G ⟶ K.cycles n) : Mono (seedInclusion f) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  by_cases hi : i = n
  · subst i
    dsimp only [seedInclusion]
    rw [HomologicalComplex.mkHomFromSingle_f]
    infer_instance
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n
      (imageSubobject f : C) i hi).mono _

/-- Every term of the seed subcomplex is bounded by the generator. -/
theorem seedComplex_cardinal_le {G : C} {K : CochainComplex C ℤ} {n : ℤ}
    (f : G ⟶ K.cycles n) (i : ℤ) :
    Subobject.smallCardinal.{w} ((seedComplex f).X i) ≤
      Subobject.smallCardinal.{w} G := by
  by_cases hi : i = n
  · subst i
    change Subobject.smallCardinal.{w}
      (((HomologicalComplex.single C (ComplexShape.up ℤ) n).obj
        (imageSubobject f : C)).X n) ≤ _
    rw [HomologicalComplex.single_obj_X_self]
    exact seed_cardinal_le f
  · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n
      (imageSubobject f : C) i hi
    haveI := hz.mono (0 : (seedComplex f).X i ⟶ G)
    exact Subobject.smallCardinal_le_of_mono (0 : (seedComplex f).X i ⟶ G)

omit [IsGrothendieckAbelian.{w} C] in
/-- A seed nonzero in cohomology remains nonzero on the induced homology map. -/
theorem seedInclusion_homologyMap_ne_zero {G : C} {K : CochainComplex C ℤ} {n : ℤ}
    (f : G ⟶ K.cycles n) (hf : (imageSubobject f).arrow ≫ K.homologyπ n ≠ 0) :
    HomologicalComplex.homologyMap (seedInclusion f) n ≠ 0 := by
  intro h
  let L := seedComplex f
  let a : (imageSubobject f : C) ⟶ L.X n :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (imageSubobject f : C)).inv
  let b : (imageSubobject f : C) ⟶ L.cycles n :=
    L.liftCycles a (n + 1) (by simp) (by
      simp [L, seedComplex])
  have hb : b ≫ HomologicalComplex.cyclesMap (seedInclusion f) n =
      (imageSubobject f).arrow := by
    apply (cancel_mono (K.iCycles n)).mp
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    dsimp only [b]
    rw [HomologicalComplex.liftCycles_i_assoc]
    dsimp only [a, seedInclusion]
    rw [HomologicalComplex.mkHomFromSingle_f]
    simp only [Iso.inv_hom_id_assoc]
  apply hf
  rw [← hb, Category.assoc, ← HomologicalComplex.homologyπ_naturality, h, comp_zero,
    comp_zero]

/-- Iterate an explicitly supplied extension operation; no representatives are chosen
from an existence assertion. -/
noncomputable def extensionTower {M : CochainComplex C ℤ}
    (extend : HomologicalComplex.TermwiseSubcomplex M →
      HomologicalComplex.TermwiseSubcomplex M)
    (S : HomologicalComplex.TermwiseSubcomplex M) :
    ℕ → HomologicalComplex.TermwiseSubcomplex M
  | 0 => S
  | n + 1 => extend (extensionTower extend S n)

/-- The canonical transition map in an increasing extension tower. -/
noncomputable def extensionTowerMap {M : CochainComplex C ℤ}
    (extend : HomologicalComplex.TermwiseSubcomplex M →
      HomologicalComplex.TermwiseSubcomplex M)
    (hle : ∀ T i, T.X i ≤ (extend T).X i)
    (S : HomologicalComplex.TermwiseSubcomplex M) (n : ℕ) :
    (extensionTower extend S n).complex ⟶ (extensionTower extend S (n + 1)).complex :=
  inclusionOfLE _ _ (hle _)

@[reassoc (attr := simp)]
theorem extensionTowerMap_inclusion {M : CochainComplex C ℤ}
    (extend : HomologicalComplex.TermwiseSubcomplex M →
      HomologicalComplex.TermwiseSubcomplex M)
    (hle : ∀ T i, T.X i ≤ (extend T).X i)
    (S : HomologicalComplex.TermwiseSubcomplex M) (n : ℕ) :
    extensionTowerMap extend hle S n ≫ (extensionTower extend S (n + 1)).inclusion =
      (extensionTower extend S n).inclusion := inclusionOfLE_inclusion _ _ _

/-- The final subcomplex is the differential closure of the countable union of the
specified stages. This definition also works for families not assumed increasing. -/
noncomputable def countableClosure {M : CochainComplex C ℤ}
    (T : ℕ → HomologicalComplex.TermwiseSubcomplex M) :
    HomologicalComplex.TermwiseSubcomplex M :=
  differentialClosure (fun i ↦ ⨆ n, (T n).X i)

/-- Each stage maps to the specified final subcomplex. -/
noncomputable def toCountableClosure {M : CochainComplex C ℤ}
    (T : ℕ → HomologicalComplex.TermwiseSubcomplex M) (n : ℕ) :
    (T n).complex ⟶ (countableClosure T).complex :=
by
  refine inclusionOfLE (T n) (countableClosure T) ?_
  intro i
  change (T n).X i ≤ differentialClosureX (fun j ↦ ⨆ k : ℕ, (T k).X j) i
  exact (le_iSup (fun k : ℕ ↦ (T k).X i) n).trans
    (le_differentialClosureX (fun j ↦ ⨆ k : ℕ, (T k).X j) i)

@[reassoc (attr := simp)]
theorem toCountableClosure_inclusion {M : CochainComplex C ℤ}
    (T : ℕ → HomologicalComplex.TermwiseSubcomplex M) (n : ℕ) :
    toCountableClosure T n ≫ (countableClosure T).inclusion = (T n).inclusion :=
  inclusionOfLE_inclusion _ _ _

/-- A countable supremum is covered by the sum of separator presentations of its
terms. No compactness of the separator is required. -/
theorem smallCardinal_iSup_le {G X : C} (hG : IsSeparator G)
    (S : ℕ → Subobject X) :
    Subobject.smallCardinal.{w} ((⨆ n, S n : Subobject X) : C) ≤
      Subobject.smallCoproductCardinal G
        (Cardinal.sum (fun n ↦ Subobject.smallCardinal.{w} (S n : C))) := by
  classical
  let F := fun n ↦ SeparatorEpi.Family.ofSeparator hG (𝟙 (S n : C))
  let I := fun n ↦ Shrink.{w} (Subobject (S n : C))
  let f : (∐ fun _ : Sigma I ↦ G) ⟶ X :=
    Sigma.desc (fun a ↦ (F a.1).component a.2 ≫ (S a.1).arrow)
  have hn : ∀ n, S n ≤ imageSubobject f := by
    intro n
    haveI := (F n).epi_map_of_identity
    have h := imageSubobject_comp_le
      (Sigma.desc (fun i : I n ↦ Sigma.ι (fun _ : Sigma I ↦ G) ⟨n, i⟩)) f
    have he : Sigma.desc (fun i : I n ↦ Sigma.ι (fun _ : Sigma I ↦ G) ⟨n, i⟩) ≫ f =
        (F n).map ≫ (S n).arrow := by
      apply Sigma.hom_ext
      intro i
      simp [f, SeparatorEpi.Family.map, ← Category.assoc, Sigma.ι_desc]
    rw [he, imageSubobject_comp_eq_of_epi_left, imageSubobject_mono,
      Subobject.mk_arrow] at h
    exact h
  have he : imageSubobject f = ⨆ n, S n := by
    apply le_antisymm
    · apply imageSubobject_le f (Sigma.desc (fun a ↦
        (F a.1).component a.2 ≫ Subobject.ofLE _ _ (le_iSup S a.1)))
      apply Sigma.hom_ext
      intro a
      simp [f]
    · exact iSup_le hn
  rw [← he]
  have h := Subobject.cardinalMk_image_le f
  rw [Subobject.cardinalMk_coprod_const_eq_coproductCardinal G
    (Cardinal.sum (fun n ↦ Subobject.smallCardinal.{w} (S n : C)))
    (by simp only [Cardinal.mk_sigma, Subobject.smallCardinal, I])] at h
  apply Cardinal.lift_le.{max u v}.mp
  simpa only [Subobject.smallCardinal, Subobject.smallCoproductCardinal,
    Subobject.coproductCardinal, Cardinal.lift_mk_shrink'] using
      Cardinal.lift_le.{w}.mpr h

/-- Binary sums below the strict cutoff remain below it. -/
theorem add_lt_brownBound (G : C) {κ μ : Cardinal.{w}}
    (hκ : κ < brownBound G) (hμ : μ < brownBound G) : κ + μ < brownBound G := by
  let a : ℕ → Cardinal.{w} := fun n ↦ if n = 0 then κ else μ
  have ha : ∀ n, a n < brownBound G := fun n ↦ by
    dsimp [a]
    split_ifs <;> assumption
  have h : κ + μ ≤ Cardinal.sum a := by
    rw [Cardinal.sum_nat_eq_add_sum_succ]
    exact add_le_add le_rfl (Cardinal.le_sum (fun n ↦ a (n + 1)) 0)
  exact h.trans_lt (sum_lt_brownBound G a ha)

/-- The strict version of the degreewise differential-closure estimate. -/
theorem differentialClosure_cardinal_lt {G : C} (hG : IsSeparator G)
    {M : CochainComplex C ℤ} (S : ∀ i : ℤ, Subobject (M.X i))
    (hS : ∀ i, Subobject.smallCardinal.{w} (S i : C) < brownBound G) (i : ℤ) :
    Subobject.smallCardinal.{w} ((differentialClosure S).complex.X i) < brownBound G := by
  exact (differentialClosure_cardinal_le hG S
    (fun j ↦ Subobject.smallCardinal.{w} (S j : C)) (fun _ ↦ le_rfl) i).trans_lt
      (growth_lt_brownBound G (add_lt_brownBound G (hS i) (hS (i - 1))))

/-- Countable unions and differential closure preserve the same strict Brown cutoff.
The separator is needed for the size estimate for sums of subobjects. -/
theorem countableClosure_cardinal_lt {G : C} (hG : IsSeparator G)
    {M : CochainComplex C ℤ} (T : ℕ → HomologicalComplex.TermwiseSubcomplex M)
    (hT : ∀ n i, Subobject.smallCardinal.{w} ((T n).complex.X i) < brownBound G)
    (i : ℤ) :
    Subobject.smallCardinal.{w} ((countableClosure T).complex.X i) < brownBound G := by
  apply differentialClosure_cardinal_lt hG
  intro j
  exact (smallCardinal_iSup_le hG (fun n ↦ (T n).X j)).trans_lt
    (growth_lt_brownBound G (sum_lt_brownBound G _ (fun n ↦ hT n j)))

end CategoryTheory.GrothendieckBoundedSubcomplex
