module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactModules
public import ReasLib.Topology.Algebra.Group.FiniteExponent.OpenSubgroup
public import ReasLib.RepresentationTheory.Continuous.FiniteDimensionalSeparation
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic

@[expose] public section

open CategoryTheory Opposite Topology

noncomputable section

universe u

namespace CompactModule

variable (Λ : Type u) [CommRing Λ] [Finite Λ]

/-- Continuous characters of an actual compact module. Values lie in the
finite annihilator; an arbitrary algebraic character is not admitted. -/
def characters (M : CompactModule Λ) : Submodule Λ (CharacterModule M.toModule) where
  carrier := {χ | Continuous (CompactCharacters.evaluationCoordinates Λ M.toModule χ)}
  zero_mem' := by
    change Continuous (CompactCharacters.evaluationCoordinates Λ M.toModule 0)
    let z : CompactCharacters.Roots (Nat.card Λ) := ⟨0, by simp⟩
    have hz : CompactCharacters.evaluationCoordinates Λ M.toModule 0 =
        fun _ ↦ z := by
      funext m
      apply Subtype.ext
      rfl
    rw [hz]
    exact continuous_const
  add_mem' := by
    intro χ ψ hχ hψ
    let addRoots : CompactCharacters.Roots (Nat.card Λ) ×
        CompactCharacters.Roots (Nat.card Λ) → CompactCharacters.Roots (Nat.card Λ) :=
      fun x ↦ ⟨x.1.val + x.2.val, by
        rw [nsmul_add, x.1.property, x.2.property, add_zero]⟩
    exact (continuous_of_discreteTopology : Continuous addRoots).comp (hχ.prodMk hψ)
  smul_mem' := by
    intro r χ hχ
    exact hχ.comp (continuous_const_smul r)

def characterModule (M : CompactModule Λ) : ModuleCat.{u} Λ :=
  ModuleCat.of Λ (characters Λ M)

/-- Actual precomposition, restricted to continuous characters. -/
def characterMap {M N : CompactModule Λ} (f : M ⟶ N) :
    characterModule Λ N ⟶ characterModule Λ M :=
  ModuleCat.ofHom
    (LinearMap.codRestrict (characters Λ M)
      ((CharacterModule.dual (linear Λ f)).domRestrict (characters Λ N)) (by
        intro χ
        exact χ.property.comp f.cont))

def continuousCharacterFunctor : (CompactModule Λ)ᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj M := characterModule Λ M.unop
  map f := characterMap Λ f.unop
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- The discrete evaluation map sends m to the continuous character χ ↦ χ(m). -/
def discreteEvaluation (M : ModuleCat.{u} Λ) :
    M →ₗ[Λ] characterModule Λ (ofCharacter Λ M) :=
  LinearMap.codRestrict (characters Λ (ofCharacter Λ M))
    (CharacterModule.evalLinear Λ) (by
      intro m
      exact CompactCharacters.continuous_coordinate Λ M m)

theorem discreteEvaluation_bijective (M : ModuleCat.{u} Λ) :
    Function.Bijective (discreteEvaluation Λ M) := by
  exact CompactCharacters.continuousEvaluation_bijective Λ M

def discreteEvaluationIso (M : ModuleCat.{u} Λ) :
    M ≅ characterModule Λ (ofCharacter Λ M) :=
  (LinearEquiv.ofBijective (discreteEvaluation Λ M)
    (discreteEvaluation_bijective Λ M)).toModuleIso

/-- Compact evaluation tests only continuous characters. -/
def compactEvaluation (M : CompactModule Λ) :
    M.toModule →ₗ[Λ] (ofCharacter Λ (characterModule Λ M)).toModule where
  toFun m :=
    { toFun := fun χ ↦ χ.val m
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  map_add' := by
    intro m n
    apply CharacterModule.ext
    intro χ
    exact χ.val.map_add m n
  map_smul' := by
    intro r m
    apply CharacterModule.ext
    intro χ
    rfl

theorem compactEvaluation_continuous (M : CompactModule Λ) :
    Continuous (compactEvaluation Λ M) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro χ
  change Continuous (CompactCharacters.evaluationCoordinates Λ M.toModule χ.val)
  exact χ.property

/-- Compactness turns finite-coordinate realizability into surjectivity of
continuous-character evaluation. This does not require a separation theorem. -/
theorem compactEvaluation_surjective (M : CompactModule Λ) :
    Function.Surjective (compactEvaluation Λ M) := by
  intro η
  let t : characterModule Λ M → Set M.toModule := fun χ ↦
    {m | CompactCharacters.evaluationCoordinates Λ M.toModule χ.val m =
      CompactCharacters.evaluationCoordinates Λ (characterModule Λ M) η χ}
  have htc : ∀ χ, IsClosed (t χ) := fun χ ↦
    isClosed_singleton.preimage χ.property
  have hst : ∀ s : Finset (characterModule Λ M), (⋂ χ ∈ s, t χ).Nonempty := by
    intro s
    let N : Submodule Λ (characterModule Λ M) := Submodule.span Λ (s : Set _)
    letI : Module.Finite Λ N := Module.Finite.span_of_finite Λ s.finite_toSet
    obtain ⟨n, t, ht⟩ := Module.Finite.exists_fin (R := Λ) (M := N)
    letI : Finite (Fin n →₀ Λ) :=
      Finite.of_injective (Finsupp.equivFunOnFinite : (Fin n →₀ Λ) ≃ (Fin n → Λ))
        (Finsupp.equivFunOnFinite : (Fin n →₀ Λ) ≃ (Fin n → Λ)).injective
    let f : (Fin n →₀ Λ) →ₗ[Λ] N := Finsupp.linearCombination Λ t
    have hf : Function.Surjective f := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ht]
    haveI : Finite N := Finite.of_surjective f hf
    let r : M.toModule →ₗ[Λ] CharacterModule N :=
      (CharacterModule.dual N.subtype).comp (compactEvaluation Λ M)
    have hr : Function.Surjective r := by
      apply CharacterModule.surjective_of_dual_injective
      intro a b h
      obtain ⟨x, rfl⟩ := (CompactCharacters.finite_eval_bijective Λ N).2 a
      obtain ⟨y, rfl⟩ := (CompactCharacters.finite_eval_bijective Λ N).2 b
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      apply CharacterModule.ext
      intro m
      exact congrArg (fun χ : CharacterModule M.toModule ↦ χ m) h
    obtain ⟨m, hm⟩ := hr (η.comp N.subtype.toAddMonoidHom)
    refine ⟨m, ?_⟩
    simp only [Set.mem_iInter]
    intro χ hχ
    apply Subtype.ext
    exact congrArg (fun ψ : CharacterModule N ↦
      ψ ⟨χ, Submodule.subset_span hχ⟩) hm
  obtain ⟨m, hm⟩ := CompactSpace.iInter_nonempty htc hst
  refine ⟨m, ?_⟩
  apply CharacterModule.ext
  intro χ
  exact congrArg Subtype.val (Set.mem_iInter.mp hm χ)

/-- Finite coefficients force an open additive subgroup basis on a compact
Hausdorff module. This is a property of the existing topology, not extra data
or a global nonarchimedean instance. The bounded-exponent compact-group theorem
applies with exponent `Nat.card Λ`. -/
theorem finiteCoefficient_nonarchimedean (M : CompactModule Λ) :
    NonarchimedeanAddGroup M.toModule := by
  have hn : Nat.card Λ ≠ 0 := Nat.card_pos.ne'
  letI := FiniteExponent.totallyDisconnectedSpace_of_compact_t2_annihilated
    M.toModule hn (CompactCharacters.module_annihilated Λ M.toModule)
  exact FiniteExponent.nonarchimedean_of_compact_t2_totallyDisconnected M.toModule

omit [Finite Λ] in
/-- Local bridge for the finite-coefficient consumer once the bounded-exponent connected
component theorem supplies total disconnectedness. -/
theorem finiteCoefficient_nonarchimedean_of_totallyDisconnected
    (M : CompactModule Λ) [TotallyDisconnectedSpace M.toModule] :
    NonarchimedeanAddGroup M.toModule :=
  FiniteExponent.nonarchimedean_of_compact_t2_totallyDisconnected M.toModule

/-- Open finite quotients separate points by continuous characters. -/
theorem compactEvaluation_bijective_of_nonarchimedean (M : CompactModule Λ)
    [NonarchimedeanAddGroup M.toModule] :
    Function.Bijective (compactEvaluation Λ M) := by
  classical
  refine ⟨?_, compactEvaluation_surjective Λ M⟩
  intro x y h
  apply sub_eq_zero.mp
  by_contra hne
  have hU : ({x - y}ᶜ : Set M.toModule) ∈ nhds (0 : M.toModule) :=
    isOpen_compl_singleton.mem_nhds (by simpa using Ne.symm hne)
  obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hU
  let q := QuotientAddGroup.mk' V.toAddSubgroup
  have hq : q (x - y) = 0 := by
    apply CharacterModule.eq_zero_of_character_apply
    intro χ
    let c : M.toModule ⧸ V.toAddSubgroup → CompactCharacters.Roots (Nat.card Λ) :=
      fun z ↦ ⟨χ z, by
        obtain ⟨m, rfl⟩ := QuotientAddGroup.mk'_surjective V.toAddSubgroup z
        rw [← map_nsmul, ← map_nsmul, CompactCharacters.module_annihilated Λ,
          map_zero, map_zero]⟩
    let ψ : characters Λ M := ⟨χ.comp q,
      (continuous_of_discreteTopology : Continuous c).comp
        QuotientAddGroup.continuous_mk⟩
    have he := congrArg (fun η : (ofCharacter Λ (characterModule Λ M)).toModule ↦
      (show CharacterModule (characterModule Λ M) from η) ψ) h
    change χ (q (x - y)) = 0
    change ψ.val (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  exact hV ((QuotientAddGroup.eq_zero_iff _).mp hq) (Set.mem_singleton _)

theorem compactEvaluation_bijective (M : CompactModule Λ) :
    Function.Bijective (compactEvaluation Λ M) := by
  letI := finiteCoefficient_nonarchimedean Λ M
  exact compactEvaluation_bijective_of_nonarchimedean Λ M

/-- The specified continuous evaluation morphism; its forward map is fixed
before any invertibility certificate is used. -/
def compactEvaluationHom (M : CompactModule Λ) :
    M ⟶ ofCharacter Λ (characterModule Λ M) :=
  { toLinearMap := compactEvaluation Λ M
    cont := compactEvaluation_continuous Λ M }

/-- Invertibility of the specified evaluation morphism, obtained from bijectivity
and the compact Hausdorff topology. -/
theorem compactEvaluation_isIso (M : CompactModule Λ) :
    IsIso (compactEvaluationHom Λ M) := by
  let e := LinearEquiv.ofBijective (compactEvaluation Λ M)
    (compactEvaluation_bijective Λ M)
  have hc : Continuous e.toEquiv := compactEvaluation_continuous Λ M
  let h := e.toEquiv.toHomeomorphOfContinuousClosed hc hc.isClosedMap
  let g : ofCharacter Λ (characterModule Λ M) ⟶ M :=
    { toLinearMap := e.symm.toLinearMap
      cont := h.continuous_symm }
  exact ⟨⟨g, by
    apply ContinuousLinearMap.ext
    intro x
    exact e.left_inv x, by
    apply ContinuousLinearMap.ext
    intro x
    exact e.right_inv x⟩⟩

/-- Invert only the canonical evaluation morphism, using its named certificate. -/
def compactEvaluationIso (M : CompactModule Λ) :
    M ≅ ofCharacter Λ (characterModule Λ M) :=
  @asIso _ _ _ _ (compactEvaluationHom Λ M) (compactEvaluation_isIso Λ M)

def compactEvaluationEquiv (M : CompactModule Λ) :
    M.toModule ≃ₗ[Λ] (ofCharacter Λ (characterModule Λ M)).toModule :=
  ((forget Λ).mapIso (compactEvaluationIso Λ M)).toLinearEquiv

/-- Inverse continuity is read from the continuous categorical inverse. -/
theorem compactEvaluation_inverse_continuous (M : CompactModule Λ) :
    Continuous (compactEvaluationEquiv Λ M).symm :=
  (compactEvaluationIso Λ M).inv.cont

@[simp]
theorem compactEvaluationIso_hom_apply (M : CompactModule Λ) (m : M.toModule)
    (χ : characterModule Λ M) :
    (show CharacterModule (characterModule Λ M) from
      linear Λ (compactEvaluationIso Λ M).hom m) χ = χ.val m := rfl

@[simp]
theorem compactEvaluationEquiv_apply (M : CompactModule Λ) (m : M.toModule)
    (χ : characterModule Λ M) :
    (show CharacterModule (characterModule Λ M) from
      compactEvaluationEquiv Λ M m) χ = χ.val m := rfl

/-- Contravariant continuous character duality, with evaluation unit/counit. -/
def characterEquivalence : (ModuleCat.{u} Λ)ᵒᵖ ≌ CompactModule Λ where
  functor := characterFunctor Λ
  inverse := (continuousCharacterFunctor Λ).rightOp
  unitIso := NatIso.ofComponents (fun M ↦ (discreteEvaluationIso Λ M.unop).symm.op) (by
    intro X Y f
    apply Quiver.Hom.unop_inj
    change (discreteEvaluationIso Λ Y.unop).inv ≫ f.unop =
      characterMap Λ (dualMap Λ f.unop) ≫ (discreteEvaluationIso Λ X.unop).inv
    apply (cancel_epi (discreteEvaluationIso Λ Y.unop).hom).1
    simp only [Iso.hom_inv_id_assoc]
    apply (cancel_mono (discreteEvaluationIso Λ X.unop).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    apply CharacterModule.ext
    intro χ
    rfl)
  counitIso := NatIso.ofComponents (fun M ↦ (compactEvaluationIso Λ M).symm) (by
    intro X Y f
    change dualMap Λ (characterMap Λ f) ≫ (compactEvaluationIso Λ Y).inv =
      (compactEvaluationIso Λ X).inv ≫ f
    apply (cancel_epi (compactEvaluationIso Λ X).hom).1
    apply (cancel_mono (compactEvaluationIso Λ Y).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    apply ContinuousLinearMap.ext
    intro m
    apply CharacterModule.ext
    intro χ
    rfl)
  functor_unitIso_comp := by
    intro M
    change dualMap Λ (discreteEvaluationIso Λ M.unop).inv ≫
      (compactEvaluationIso Λ (ofCharacter Λ M.unop)).inv = 𝟙 _
    apply (cancel_mono (compactEvaluationIso Λ (ofCharacter Λ M.unop)).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    apply ContinuousLinearMap.ext
    intro χ
    apply CharacterModule.ext
    intro η
    exact congrArg (fun k ↦ (k.hom η).val χ) (discreteEvaluationIso Λ M.unop).inv_hom_id

end CompactModule
