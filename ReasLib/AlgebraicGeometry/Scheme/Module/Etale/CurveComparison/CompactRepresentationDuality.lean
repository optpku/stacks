module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactModuleDuality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.AmbientDiscreteCohomology
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

open CategoryTheory CategoryTheory.Action.ModuleCat Opposite

noncomputable section

universe u

namespace CompactRepresentation

variable (Λ G : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The actual contragredient action on compact characters, g acting by
precomposition with g⁻¹. -/
def dualAction (M : DiscreteModuleCat Λ G) : Action (CompactModule Λ) G where
  V := CompactModule.ofCharacter Λ M.obj.V
  ρ :=
    { toFun := fun g ↦ CompactModule.dualMap Λ (M.obj.ρ g⁻¹)
      map_one' := by
        rw [inv_one, M.obj.ρ.map_one]
        rfl
      map_mul' := by
        intro g h
        rw [mul_inv_rev, M.obj.ρ.map_mul]
        rfl }

theorem dualAction_continuous (M : DiscreteModuleCat Λ G) :
    continuousAction Λ G (dualAction Λ G M) := by
  letI : TopologicalSpace M.obj.V := ⊥
  letI : DiscreteTopology M.obj.V := ⟨rfl⟩
  letI : ContinuousSMul G M.obj.V :=
    continuousSMul_iff_stabilizer_isOpen.mpr M.property
  change Continuous (fun p : G × CompactCharacters.Dual Λ M.obj.V ↦
    CompactCharacters.map Λ M.obj.V (M.obj.ρ p.1⁻¹).hom p.2)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro m
  have heval : Continuous (fun p : CompactCharacters.Dual Λ M.obj.V × M.obj.V ↦
      CompactCharacters.evaluationCoordinates Λ M.obj.V p.1 p.2) := by
    rw [continuous_prod_of_discrete_right]
    intro x
    have hc : Continuous (fun χ : CompactCharacters.Dual Λ M.obj.V ↦
        CompactCharacters.evaluationCoordinates Λ M.obj.V χ) := continuous_induced_dom
    exact (continuous_apply x).comp hc
  have horbit : Continuous (fun g : G ↦ (M.obj.ρ g⁻¹).hom m) := by
    change Continuous (fun g : G ↦ g⁻¹ • m)
    exact continuous_inv.smul continuous_const
  exact heval.comp (continuous_snd.prodMk (horbit.comp continuous_fst))

def dual (M : DiscreteModuleCat Λ G) : Cat Λ G :=
  ⟨dualAction Λ G M, dualAction_continuous Λ G M⟩

def dualMap {M N : DiscreteModuleCat Λ G} (f : M ⟶ N) : dual Λ G N ⟶ dual Λ G M :=
  ObjectProperty.homMk
    { hom := CompactModule.dualMap Λ f.hom.hom
      comm := by
        intro g
        apply ContinuousLinearMap.ext
        intro χ
        apply CharacterModule.ext
        intro m
        exact congrArg (fun k ↦ (show CharacterModule N.obj.V from χ) (k.hom m))
          (f.hom.comm g⁻¹).symm }

def dualFunctor : (DiscreteModuleCat Λ G)ᵒᵖ ⥤ Cat Λ G where
  obj M := dual Λ G M.unop
  map f := dualMap Λ G f.unop
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- Only continuous characters of a compact representation are made discrete. -/
def continuousDualAction (M : Cat Λ G) : Action (ModuleCat.{u} Λ) G where
  V := CompactModule.characterModule Λ M.obj.V
  ρ :=
    { toFun := fun g ↦ CompactModule.characterMap Λ (M.obj.ρ g⁻¹)
      map_one' := by
        rw [inv_one, M.obj.ρ.map_one]
        rfl
      map_mul' := by
        intro g h
        rw [mul_inv_rev, M.obj.ρ.map_mul]
        rfl }

/-- A continuous character of a compact module has open stabilizer under
a jointly continuous action. Its image lies in the finite annihilator. -/
theorem continuousDualAction_open (M : Cat Λ G) :
    openStabilizer Λ G (continuousDualAction Λ G M) := by
  intro χ
  let c := CompactCharacters.evaluationCoordinates Λ M.obj.V.toModule χ.val
  let a : G × M.obj.V.toModule → M.obj.V.toModule :=
    fun p ↦ CompactModule.linear Λ (M.obj.ρ p.1⁻¹) p.2
  have ha : Continuous a :=
    M.property.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd)
  have hc : Continuous c := χ.property
  have hopen : IsOpen {p : G × M.obj.V.toModule | c (a p) = c p.2} :=
    (isOpen_discrete {q : CompactCharacters.Roots (Nat.card Λ) ×
      CompactCharacters.Roots (Nat.card Λ) | q.1 = q.2}).preimage
      ((hc.comp ha).prodMk (hc.comp continuous_snd))
  have hslice : ({1} : Set G) ×ˢ (Set.univ : Set M.obj.V.toModule) ⊆
      {p : G × M.obj.V.toModule | c (a p) = c p.2} := by
    rintro ⟨g, m⟩ ⟨hg, hm⟩
    have hg' : g = 1 := hg
    subst g
    change c (CompactModule.linear Λ (M.obj.ρ (1 : G)⁻¹) m) = c m
    rw [inv_one, M.obj.ρ.map_one]
    rfl
  obtain ⟨U, V, hU, hV, h1, hVall, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hslice
  apply (MulAction.stabilizer G χ).isOpen_of_mem_nhds (g := (1 : G))
  have hUone : (1 : G) ∈ U := h1 rfl
  apply Filter.mem_of_superset (hU.mem_nhds hUone)
  intro g hg
  apply MulAction.mem_stabilizer_iff.mpr
  apply Subtype.ext
  apply CharacterModule.ext
  intro m
  exact congrArg Subtype.val (show c (a (g, m)) = c m from
    hUV ⟨hg, hVall (Set.mem_univ m)⟩)

def continuousDual (M : Cat Λ G) : DiscreteModuleCat Λ G :=
  ⟨continuousDualAction Λ G M, continuousDualAction_open Λ G M⟩

def continuousDualMap {M N : Cat Λ G} (f : M ⟶ N) :
    continuousDual Λ G N ⟶ continuousDual Λ G M :=
  ObjectProperty.homMk
    { hom := CompactModule.characterMap Λ f.hom.hom
      comm := by
        intro g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro χ
        apply Subtype.ext
        apply CharacterModule.ext
        intro m
        exact congrArg (fun k ↦ χ.val (CompactModule.linear Λ k m))
          (f.hom.comm g⁻¹).symm }

def continuousDualFunctor : (Cat Λ G)ᵒᵖ ⥤ DiscreteModuleCat Λ G where
  obj M := continuousDual Λ G M.unop
  map f := continuousDualMap Λ G f.unop
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- Double-dual evaluation intertwines the contragredient actions. -/
theorem discreteEvaluation_equivariant (M : DiscreteModuleCat Λ G) (g : G) :
    M.obj.ρ g ≫ (CompactModule.discreteEvaluationIso Λ M.obj.V).hom =
    (CompactModule.discreteEvaluationIso Λ M.obj.V).hom ≫
      (continuousDual Λ G (dual Λ G M)).obj.ρ g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  apply Subtype.ext
  apply CharacterModule.ext
  intro χ
  change (show CharacterModule M.obj.V from χ) ((M.obj.ρ g).hom m) =
    (show CharacterModule M.obj.V from χ) ((M.obj.ρ g⁻¹⁻¹).hom m)
  rw [inv_inv]

/-- Compact evaluation intertwines the actions on continuous characters. -/
theorem compactEvaluation_equivariant (M : Cat Λ G) (g : G) :
    M.obj.ρ g ≫ (CompactModule.compactEvaluationIso Λ M.obj.V).hom =
    (CompactModule.compactEvaluationIso Λ M.obj.V).hom ≫
      (dual Λ G (continuousDual Λ G M)).obj.ρ g := by
  apply ContinuousLinearMap.ext
  intro m
  apply CharacterModule.ext
  intro χ
  change χ.val (CompactModule.linear Λ (M.obj.ρ g) m) =
    χ.val (CompactModule.linear Λ (M.obj.ρ g⁻¹⁻¹) m)
  rw [inv_inv]

/-- Evaluation in the discrete category, equivariant for the specified actions. -/
def discreteEvaluationIso (M : DiscreteModuleCat Λ G) :
    M ≅ continuousDual Λ G (dual Λ G M) where
  hom := ObjectProperty.homMk
    { hom := (CompactModule.discreteEvaluationIso Λ M.obj.V).hom
      comm := discreteEvaluation_equivariant Λ G M }
  inv := ObjectProperty.homMk
    { hom := (CompactModule.discreteEvaluationIso Λ M.obj.V).inv
      comm := (Action.mkIso
        (M := M.obj) (N := (continuousDual Λ G (dual Λ G M)).obj)
        (CompactModule.discreteEvaluationIso Λ M.obj.V)
        (discreteEvaluation_equivariant Λ G M)).inv.comm }
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    exact (CompactModule.discreteEvaluationIso Λ M.obj.V).hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    exact (CompactModule.discreteEvaluationIso Λ M.obj.V).inv_hom_id

/-- Compact double-dual evaluation uses continuous, not all algebraic, characters. -/
def compactEvaluationIso (M : Cat Λ G) : M ≅ dual Λ G (continuousDual Λ G M) where
  hom := ObjectProperty.homMk
    { hom := (CompactModule.compactEvaluationIso Λ M.obj.V).hom
      comm := compactEvaluation_equivariant Λ G M }
  inv := ObjectProperty.homMk
    { hom := (CompactModule.compactEvaluationIso Λ M.obj.V).inv
      comm := (Action.mkIso
        (M := M.obj) (N := (dual Λ G (continuousDual Λ G M)).obj)
        (CompactModule.compactEvaluationIso Λ M.obj.V)
        (compactEvaluation_equivariant Λ G M)).inv.comm }
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    exact (CompactModule.compactEvaluationIso Λ M.obj.V).hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    exact (CompactModule.compactEvaluationIso Λ M.obj.V).inv_hom_id

/-- Actual compact/discrete Pontryagin anti-equivalence for finite coefficients. -/
def equivalence : (DiscreteModuleCat Λ G)ᵒᵖ ≌ Cat Λ G where
  functor := dualFunctor Λ G
  inverse := (continuousDualFunctor Λ G).rightOp
  unitIso := NatIso.ofComponents (fun M ↦ (discreteEvaluationIso Λ G M.unop).symm.op) (by
    intro X Y f
    apply Quiver.Hom.unop_inj
    change (discreteEvaluationIso Λ G Y.unop).inv ≫ f.unop =
      continuousDualMap Λ G (dualMap Λ G f.unop) ≫
        (discreteEvaluationIso Λ G X.unop).inv
    apply (cancel_epi (discreteEvaluationIso Λ G Y.unop).hom).1
    simp only [Iso.hom_inv_id_assoc]
    apply (cancel_mono (discreteEvaluationIso Λ G X.unop).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    apply Subtype.ext
    apply CharacterModule.ext
    intro χ
    rfl)
  counitIso := NatIso.ofComponents (fun M ↦ (compactEvaluationIso Λ G M).symm) (by
    intro X Y f
    change dualMap Λ G (continuousDualMap Λ G f) ≫
        (compactEvaluationIso Λ G Y).inv =
      (compactEvaluationIso Λ G X).inv ≫ f
    apply (cancel_epi (compactEvaluationIso Λ G X).hom).1
    apply (cancel_mono (compactEvaluationIso Λ G Y).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc]
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    apply ContinuousLinearMap.ext
    intro m
    apply CharacterModule.ext
    intro χ
    rfl)
  functor_unitIso_comp := by
    intro M
    change dualMap Λ G (discreteEvaluationIso Λ G M.unop).inv ≫
        (compactEvaluationIso Λ G (dual Λ G M.unop)).inv = 𝟙 _
    apply (cancel_mono (compactEvaluationIso Λ G (dual Λ G M.unop)).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    apply ObjectProperty.hom_ext
    apply Action.hom_ext
    apply ContinuousLinearMap.ext
    intro χ
    apply CharacterModule.ext
    intro η
    exact congrArg (fun k ↦ (k.hom η).val χ)
      (CompactModule.discreteEvaluationIso Λ M.unop.obj.V).inv_hom_id

end CompactRepresentation
