module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Milnor
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler.Envelope

/-!
# Milnor Cochain Complexes of Sequential Inverse Systems

This leaf realizes the product-level Milnor difference map of a sequential inverse system as the
explicit two-term cochain complex concentrated in degrees `0` and `1`. The finite-prefix
envelope gives an augmented resolution in the category of inverse systems. Coordinate
projections and limit lifts identify its termwise limit with the original Milnor complex.
The construction is independent of derived categories.
@stack 07KW
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

noncomputable section

universe u v

namespace CategoryTheory.SequentialInverseSystem

section Milnor

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C]
  [HasCountableProducts C]

/-- The term in degree `n` of the two-term Milnor cochain complex of `K`: the product of the
stages in degrees `0` and `1`, and zero elsewhere. -/
noncomputable def milnorCochainTerm (K : SequentialInverseSystem C) (n : ℤ) : C :=
  if n = 0 ∨ n = 1 then ∏ᶜ K.family else 0

/-- The differential of the two-term Milnor cochain complex: it is the canonical difference map
in degree `0` and zero in every other degree. -/
noncomputable def milnorCochainDifferential
    (K : SequentialInverseSystem C) (n : ℤ) :
    milnorCochainTerm K n ⟶ milnorCochainTerm K (n + 1) :=
  if hn : n = 0 then
    eqToHom (by subst n; simp [milnorCochainTerm]) ≫
      K.milnorDifferenceMap ≫
        eqToHom (by subst n; simp [milnorCochainTerm])
  else 0

/-- The Milnor cochain differential squares to zero. -/
theorem milnorCochainDifferential_sq_zero
    (K : SequentialInverseSystem C) (n : ℤ) :
    milnorCochainDifferential K n ≫ milnorCochainDifferential K (n + 1) = 0 := by
  by_cases h : n = 0
  · subst n
    change _ ≫ (0 : _ ⟶ _) = 0
    exact comp_zero
  · simp [milnorCochainDifferential, h]

/-- Lemma 15.87.1 [07KW]: the explicit cochain complex with the Milnor difference map from
degree `0` to degree `1`. -/
@[stacks 07KW]
noncomputable def milnorCochainComplex (K : SequentialInverseSystem C) : CochainComplex C ℤ :=
  CochainComplex.of
    (milnorCochainTerm K)
    (milnorCochainDifferential K)
    (milnorCochainDifferential_sq_zero K)

/-- The terms of `milnorCochainComplex` are the advertised two-term Milnor term function. -/
@[simp]
theorem milnorCochainComplex_X
    (K : SequentialInverseSystem C) (n : ℤ) :
    (milnorCochainComplex K).X n = milnorCochainTerm K n := rfl

/-- The only nonzero differential of `milnorCochainComplex` is its degree-`0` Milnor difference
map. -/
@[simp]
theorem milnorCochainComplex_d_zero
    (K : SequentialInverseSystem C) :
    (milnorCochainComplex K).d 0 1 = K.milnorDifferenceMap := by
  simp [milnorCochainComplex, CochainComplex.of.d, milnorCochainDifferential,
    milnorCochainTerm]

end Milnor

namespace FiniteProductEnvelope

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]

set_option backward.isDefEq.respectTransparency false

/-- Truncation preserves each coordinate in a longer prefix. -/
@[reassoc]
theorem tower_transition_π (K : SequentialInverseSystem C) {n m : ℕ} (h : n ≤ m)
    (i : Fin (n + 1)) :
    (tower K).transitionMap h ≫ Pi.π (fun j : Fin (n + 1) ↦ K.family j) i =
      Pi.π (fun j : Fin (m + 1) ↦ K.family j) ⟨i, lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩ := by
  induction m, h using Nat.le_induction with
  | base => simp [transitionMap]
  | succ m h ih =>
      rw [show (tower K).transitionMap (Nat.le_succ_of_le h) =
        (tower K).stepMap m ≫ (tower K).transitionMap h from
          (tower K).map_comp (homOfLE (Nat.le_succ m)).op (homOfLE h).op]
      simp only [Category.assoc, ih, tower_step, drop, Pi.lift_π]
      rfl

variable [HasCountableProducts C]

/-- The cone on `B` given by all finite truncations of the countable product. -/
def productCone (K : SequentialInverseSystem C) : Cone (tower K) where
  pt := ∏ᶜ K.family
  π := NatTrans.ofOpSequence (fun n ↦ Pi.lift fun i : Fin (n + 1) ↦ Pi.π K.family i)
    (fun n ↦ by
      simp only [Functor.const_obj_map]
      change _ = _ ≫ (tower K).stepMap n
      rw [tower_step]
      apply Pi.hom_ext
      intro i
      simp only [drop, Category.assoc, Pi.lift_π]
      exact Category.id_comp _)

variable [HasLimitsOfShape ℕᵒᵖ C]

/-- Read the final coordinate of each stage of `lim B`. -/
def limitToProduct (K : SequentialInverseSystem C) : limit (tower K) ⟶ ∏ᶜ K.family :=
  Pi.lift fun n ↦ limit.π (tower K) (op n) ≫ retraction K n

/-- The inverse comparison is a limit lift of the finite truncation cone. -/
def productToLimit (K : SequentialInverseSystem C) : ∏ᶜ K.family ⟶ limit (tower K) :=
  limit.lift (tower K) (productCone K)

@[reassoc (attr := simp)]
theorem productToLimit_π (K : SequentialInverseSystem C) (n : ℕ) :
    productToLimit K ≫ limit.π (tower K) (op n) =
      Pi.lift (fun i : Fin (n + 1) ↦ Pi.π K.family i) := by
  apply limit.lift_π

@[reassoc (attr := simp)]
theorem limitToProduct_π (K : SequentialInverseSystem C) (n : ℕ) :
    limitToProduct K ≫ Pi.π K.family n = limit.π (tower K) (op n) ≫ retraction K n := by
  simp [limitToProduct]

/-- The limit of `B` is canonically the product, with both maps specified by coordinates. -/
def limitIsoProduct (K : SequentialInverseSystem C) : limit (tower K) ≅ ∏ᶜ K.family where
  hom := limitToProduct K
  inv := productToLimit K
  hom_inv_id := by
    apply limit.hom_ext
    intro ⟨n⟩
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, productToLimit_π_assoc, Pi.lift_π, Category.id_comp, limitToProduct_π]
    have h := congrArg (fun f ↦ f ≫ retraction K i) (limit.w (tower K)
      (homOfLE (Nat.le_of_lt_succ i.isLt)).op)
    simpa only [retraction, Category.assoc, tower_transition_π, Fin.val_last, Fin.eta] using h.symm
  inv_hom_id := by
    apply Pi.hom_ext
    intro n
    simp [Category.assoc, retraction]

omit [HasLimitsOfShape ℕᵒᵖ C] in
/-- Truncating the shorter prefix preserves each of its coordinates. -/
@[reassoc]
theorem prefixTower_transition_π (K : SequentialInverseSystem C) {n m : ℕ} (h : n ≤ m)
    (i : Fin n) :
    (prefixTower K).transitionMap h ≫ Pi.π (fun j : Fin n ↦ K.family j) i =
      Pi.π (fun j : Fin m ↦ K.family j) ⟨i, lt_of_lt_of_le i.isLt h⟩ := by
  induction m, h using Nat.le_induction with
  | base => simp [transitionMap]
  | succ m h ih =>
      rw [show (prefixTower K).transitionMap (Nat.le_succ_of_le h) =
        (prefixTower K).stepMap m ≫ (prefixTower K).transitionMap h from
          (prefixTower K).map_comp (homOfLE (Nat.le_succ m)).op (homOfLE h).op]
      simp only [Category.assoc, ih, prefixTower_step, prefixDrop, Pi.lift_π]
      rfl

/-- The cone on `C` given by all shorter truncations, including the empty one. -/
def productPrefixCone (K : SequentialInverseSystem C) : Cone (prefixTower K) where
  pt := ∏ᶜ K.family
  π := NatTrans.ofOpSequence (fun n ↦ Pi.lift fun i : Fin n ↦ Pi.π K.family i)
    (fun n ↦ by
      simp only [Functor.const_obj_map]
      change _ = _ ≫ (prefixTower K).stepMap n
      rw [prefixTower_step]
      apply Pi.hom_ext
      intro i
      simp only [prefixDrop, Category.assoc, Pi.lift_π]
      exact Category.id_comp _)

/-- Read coordinate `n` at stage `n+1` of `lim C`. -/
def prefixLimitToProduct (K : SequentialInverseSystem C) :
    limit (prefixTower K) ⟶ ∏ᶜ K.family :=
  Pi.lift fun n ↦ limit.π (prefixTower K) (op (n + 1)) ≫
    Pi.π (fun j : Fin (n + 1) ↦ K.family j) (Fin.last n)

/-- The inverse comparison for `C` is the lift of the shorter truncation cone. -/
def productToPrefixLimit (K : SequentialInverseSystem C) :
    ∏ᶜ K.family ⟶ limit (prefixTower K) :=
  limit.lift (prefixTower K) (productPrefixCone K)

@[reassoc (attr := simp)]
theorem productToPrefixLimit_π (K : SequentialInverseSystem C) (n : ℕ) :
    productToPrefixLimit K ≫ limit.π (prefixTower K) (op n) =
      Pi.lift (fun i : Fin n ↦ Pi.π K.family i) := by
  apply limit.lift_π

@[reassoc (attr := simp)]
theorem prefixLimitToProduct_π (K : SequentialInverseSystem C) (n : ℕ) :
    prefixLimitToProduct K ≫ Pi.π K.family n =
      limit.π (prefixTower K) (op (n + 1)) ≫
        Pi.π (fun j : Fin (n + 1) ↦ K.family j) (Fin.last n) := by
  simp [prefixLimitToProduct]

/-- The limit of `C` is the same product; stage zero contributes no coordinate. -/
def prefixLimitIsoProduct (K : SequentialInverseSystem C) :
    limit (prefixTower K) ≅ ∏ᶜ K.family where
  hom := prefixLimitToProduct K
  inv := productToPrefixLimit K
  hom_inv_id := by
    apply limit.hom_ext
    intro ⟨n⟩
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, productToPrefixLimit_π_assoc, Pi.lift_π, Category.id_comp,
      prefixLimitToProduct_π]
    have h := congrArg (fun f ↦ f ≫
      Pi.π (fun j : Fin ((i : ℕ) + 1) ↦ K.family j) (Fin.last i))
      (limit.w (prefixTower K) (homOfLE (Nat.succ_le_of_lt i.isLt)).op)
    simpa only [Category.assoc, prefixTower_transition_π, Fin.val_last, Fin.eta] using h.symm
  inv_hom_id := by
    apply Pi.hom_ext
    intro n
    simp [Category.assoc]

section Preadditive

variable [Preadditive C]

/-- Under the coordinate comparisons the limit differential is the Milnor difference. -/
theorem limit_d (K : SequentialInverseSystem C) :
    lim.map (d K) ≫ (prefixLimitIsoProduct K).hom =
      (limitIsoProduct K).hom ≫ K.milnorDifferenceMap := by
  apply Pi.hom_ext
  intro n
  change (lim.map (d K) ≫ prefixLimitToProduct K) ≫ Pi.π K.family n =
    (limitToProduct K ≫ K.milnorDifferenceMap) ≫ Pi.π K.family n
  simp only [Category.assoc, prefixLimitToProduct_π, milnorDifferenceMap,
    Preadditive.sub_comp, Category.id_comp, Pi.map'_comp_π,
    Preadditive.comp_sub, limitToProduct_π, limitToProduct_π_assoc]
  rw [← Category.assoc]
  erw [limMap_π]
  change (limit.π (tower K) (op (n + 1)) ≫ dApp K (n + 1)) ≫ _ = _
  rw [Category.assoc, dApp_π]
  erw [Preadditive.comp_sub]
  have h := congrArg (fun f ↦ f ≫ retraction K n)
    (limit.w (tower K) (homOfLE (Nat.le_succ n)).op)
  have h' : limit.π (tower K) (op (n + 1)) ≫
      Pi.π (fun j : Fin (n + 2) ↦ K.family j) (Fin.last n).castSucc =
        limit.π (tower K) (op n) ≫ retraction K n := by
    change (limit.π (tower K) (op (n + 1)) ≫ (tower K).stepMap n) ≫
      retraction K n = _ at h
    rw [tower_step] at h
    simpa only [retraction, Category.assoc, drop, Pi.lift_π] using h
  simp only [h', retraction, Category.assoc]
  rfl

end Preadditive

section Resolution

variable [HasZeroObject C] [Preadditive C]

/-- The terms of the envelope resolution: `B` in degree zero, `C` in degree one. -/
def resolutionTerm (K : SequentialInverseSystem C) (n : ℤ) : SequentialInverseSystem C :=
  if n = 0 then tower K else if n = 1 then prefixTower K else 0

/-- The natural finite difference, placed in degree zero. -/
def resolutionDifferential (K : SequentialInverseSystem C) (n : ℤ) :
    resolutionTerm K n ⟶ resolutionTerm K (n + 1) :=
  if h : n = 0 then
    eqToHom (by subst n; simp [resolutionTerm]) ≫ d K ≫
      eqToHom (by subst n; simp [resolutionTerm])
  else 0

omit [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C] in
theorem resolutionDifferential_sq_zero (K : SequentialInverseSystem C) (n : ℤ) :
    resolutionDifferential K n ≫ resolutionDifferential K (n + 1) = 0 := by
  by_cases h : n = 0
  · subst n
    change _ ≫ (0 : _ ⟶ _) = 0
    exact comp_zero
  · simp [resolutionDifferential, h]

/-- The two-term resolution in the category of inverse systems. -/
def resolution (K : SequentialInverseSystem C) : CochainComplex (SequentialInverseSystem C) ℤ :=
  CochainComplex.of (resolutionTerm K) (resolutionDifferential K)
    (resolutionDifferential_sq_zero K)

omit [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C] in
@[simp]
theorem resolution_X (K : SequentialInverseSystem C) (n : ℤ) :
    (resolution K).X n = resolutionTerm K n := rfl

omit [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C] in
@[simp]
theorem resolution_d_zero (K : SequentialInverseSystem C) :
    (resolution K).d 0 1 = d K := by
  simp [resolution, CochainComplex.of.d, resolutionDifferential, resolutionTerm]

/-- The augmentation `K[0] → [B → C]` induced by the existing finite-prefix embedding. -/
def augmentation (K : SequentialInverseSystem C) :
    (HomologicalComplex.single (SequentialInverseSystem C) (ComplexShape.up ℤ) 0).obj K ⟶
      resolution K :=
  HomologicalComplex.mkHomFromSingle
    (ι K ≫ eqToHom (by simp [resolutionTerm])) (fun k hk ↦ by
      have : k = 1 := by simpa using hk.symm
      subst k
      simpa using ι_comp_d K)

omit [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C] in
@[simp]
theorem augmentation_f_zero (K : SequentialInverseSystem C) :
    (augmentation K).f 0 = ι K := by
  simp [augmentation, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, resolutionTerm]

/-- Apply ordinary inverse limit degree by degree to the envelope resolution. -/
def limitResolution (K : SequentialInverseSystem C) : CochainComplex C ℤ :=
  (lim.mapHomologicalComplex (ComplexShape.up ℤ)).obj (resolution K)

omit [HasCountableProducts C] in
@[simp] theorem limitResolution_X (K : SequentialInverseSystem C) (n : ℤ) :
    (limitResolution K).X n = limit (resolutionTerm K n) := rfl

omit [HasCountableProducts C] in
@[simp] theorem limitResolution_d_zero (K : SequentialInverseSystem C) :
    (limitResolution K).d 0 1 = lim.map (d K) := by
  change lim.map ((resolution K).d 0 1) = _
  rw [resolution_d_zero]

/-- Componentwise comparison; outside degrees zero and one both objects are zero. -/
def milnorTermIso (K : SequentialInverseSystem C) (n : ℤ) :
    (limitResolution K).X n ≅ (milnorCochainComplex K).X n := by
  by_cases h₀ : n = 0
  · subst n
    exact limitIsoProduct K
  · by_cases h₁ : n = 1
    · subst n
      exact prefixLimitIsoProduct K
    · have hz : IsZero ((limitResolution K).X n) := by
        change IsZero (lim.obj (resolutionTerm K n))
        rw [resolutionTerm, if_neg h₀, if_neg h₁]
        exact lim.map_isZero (isZero_zero _)
      exact hz.isoZero ≪≫ eqToIso (by
        simp [milnorCochainTerm, h₀, h₁])

/-- The specified coordinate comparisons commute with the differentials. -/
theorem milnorTermIso_comm (K : SequentialInverseSystem C) (n m : ℤ)
    (hnm : (ComplexShape.up ℤ).Rel n m) :
    (milnorTermIso K n).hom ≫ (milnorCochainComplex K).d n m =
      (limitResolution K).d n m ≫ (milnorTermIso K m).hom := by
  have hm : m = n + 1 := hnm.symm
  subst m
  by_cases h₀ : n = 0
  · subst n
    simpa [milnorTermIso] using (limit_d K).symm
  · have hd : (milnorCochainComplex K).d n (n + 1) = 0 := by
      simp [milnorCochainComplex, CochainComplex.of_d, milnorCochainDifferential, h₀]
    have hd' : (limitResolution K).d n (n + 1) = 0 := by
      change lim.map ((resolution K).d n (n + 1)) = 0
      have hz : (resolution K).d n (n + 1) = 0 := by
        simp [resolution, CochainComplex.of_d, resolutionDifferential, h₀]
      rw [hz, Functor.map_zero]
    rw [hd, hd', comp_zero, zero_comp]

/-- The actual Milnor complex is isomorphic to the termwise limit of the envelope resolution. -/
def milnorIsoLimitResolution (K : SequentialInverseSystem C) :
    milnorCochainComplex K ≅ limitResolution K :=
  (HomologicalComplex.Hom.isoOfComponents (milnorTermIso K) (milnorTermIso_comm K)).symm

@[simp] theorem milnorIsoLimitResolution_hom_f_zero (K : SequentialInverseSystem C) :
    (milnorIsoLimitResolution K).hom.f 0 = productToLimit K := rfl

@[simp] theorem milnorIsoLimitResolution_hom_f_one (K : SequentialInverseSystem C) :
    (milnorIsoLimitResolution K).hom.f 1 = productToPrefixLimit K := rfl

@[simp] theorem milnorIsoLimitResolution_inv_f_zero (K : SequentialInverseSystem C) :
    (milnorIsoLimitResolution K).inv.f 0 = limitToProduct K := rfl

@[simp] theorem milnorIsoLimitResolution_inv_f_one (K : SequentialInverseSystem C) :
    (milnorIsoLimitResolution K).inv.f 1 = prefixLimitToProduct K := rfl

end Resolution

section Abelian

variable [Abelian C]

omit [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C] in
/-- The augmentation is a quasi-isomorphism, checked using the split exact sequence at each
stage. The recursive splittings are used only stagewise, never as a natural transformation. -/
theorem augmentation_quasiIso (K : SequentialInverseSystem C) :
    QuasiIso (augmentation K) := by
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro j
  rw [quasiIso_iff]
  intro n
  let φ := (((evaluation ℕᵒᵖ C).obj j).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (augmentation K)
  change QuasiIsoAt φ n
  by_cases h₀ : n = 0
  · subst n
    rw [quasiIsoAt_iff' φ (-1) 0 1 (by simp) (by simp)]
    apply (ShortComplex.quasiIso_iff_of_zeros _ (by simp [φ]) (by simp [φ]) ?_).2
    · constructor
      · simpa [φ, HomologicalComplex.shortComplexFunctor',
          HomologicalComplex.single, Functor.mapHomologicalComplex, resolutionTerm,
          stageComplex, ι, d]
          using (stageComplex_shortExact K j.unop).exact
      · change Mono (((augmentation K).f 0).app j)
        rw [augmentation_f_zero]
        change Mono (ιApp K j.unop)
        infer_instance
    · simp [φ, resolution, CochainComplex.of.d, resolutionDifferential]
  · have hsrc : ((((evaluation ℕᵒᵖ C).obj j).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((HomologicalComplex.single (SequentialInverseSystem C)
          (ComplexShape.up ℤ) 0).obj K)).ExactAt n := by
      apply HomologicalComplex.ExactAt.of_isZero
      change IsZero ((((HomologicalComplex.single (SequentialInverseSystem C)
        (ComplexShape.up ℤ) 0).obj K).X n).obj j)
      simpa [HomologicalComplex.single, h₀] using (isZero_zero C)
    rw [quasiIsoAt_iff_exactAt φ n hsrc]
    by_cases h₁ : n = 1
    · subst n
      rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
      apply (ShortComplex.exact_iff_epi _ ?_).2
      · have hEpi : Epi ((d K).app j) := by
          change Epi (dApp K j.unop)
          exact (stageComplex_shortExact K j.unop).epi_g
        simpa [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor'] using hEpi
      · simp [φ, resolution, CochainComplex.of.d, resolutionDifferential]
    · apply HomologicalComplex.ExactAt.of_isZero
      change IsZero ((resolutionTerm K n).obj j)
      simpa [resolutionTerm, h₀, h₁] using (isZero_zero C)

end Abelian

end FiniteProductEnvelope

end CategoryTheory.SequentialInverseSystem
