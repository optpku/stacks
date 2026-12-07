module

public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory

universe w v₂ u₂ v₁ u₁ v u

namespace CategoryTheory.Limits

variable (C : Type u) [Category.{v} C]

/-
A finite connected limit is intrinsically a limit over a finite connected shape. This is weaker
than `HasFiniteLimits`: nullary and disconnected shapes are deliberately excluded. As for
`HasFiniteLimits`, finite shapes can be resized, so the root owner stores only `Type`-small shapes
and the instance below transports it to every universe. The nLab construction by pullbacks and
equalizers is a characterization of this semantic owner, not its definition.
-/

/-- A category has finite connected limits if it has limits of every finite connected small
diagram. -/
@[stacks 04AT "finite connected limits"]
class HasFiniteConnectedLimits : Prop where
  /-- Every `Type`-small finite connected shape admits limits in the ambient category. -/
  out (J : Type) [SmallCategory J] [FinCategory J] [IsConnected J] : HasLimitsOfShape J C

namespace HasFiniteConnectedLimits

/-- Finite connected limits supply limits for every finite connected small diagram, independently
of the universe of its shape. -/
@[stacks 04AT "finite connected limits of arbitrary shape"]
instance (priority := 90) hasLimitsOfShape [HasFiniteConnectedLimits C]
    (J : Type w) [SmallCategory J] [FinCategory J] [IsConnected J] : HasLimitsOfShape J C :=
  @hasLimitsOfShape_of_equivalence _ _ _ _ _ _ (FinCategory.equivAsType J)
    (@HasFiniteConnectedLimits.out C _ _ (FinCategory.AsType J) _ _
      (isConnected_of_equivalent (FinCategory.equivAsType J).symm))
/- Proof strategy: transfer the stored instance along `FinCategory.equivAsType J`; transport
connectedness across its inverse and apply `HasFiniteConnectedLimits.out` to
`FinCategory.AsType J`. -/

/-- Finite limits include finite connected limits. -/
@[stacks 04AT "finite limits imply finite connected limits"]
instance (priority := 100) ofFiniteLimits [HasFiniteLimits C] : HasFiniteConnectedLimits C :=
  ⟨fun J _ _ _ ↦ @HasFiniteLimits.out C _ _ J _ _⟩
/- Proof strategy: every finite connected shape is finite, so use the corresponding
`HasLimitsOfShape` instance supplied by `HasFiniteLimits C`. -/

/-- Construct finite connected limits by supplying them in any one universe. -/
theorem ofSize
    (h : ∀ (J : Type w) [SmallCategory J] [FinCategory J] [IsConnected J],
      HasLimitsOfShape J C) :
    HasFiniteConnectedLimits C := by
  refine ⟨fun J _ _ _ ↦ ?_⟩
  letI : Category.{0} (ULift.{w} J) := uliftCategory J
  letI : IsConnected (ULiftHom.{w} (ULift.{w} J)) :=
    isConnected_of_equivalent (ULiftHomULiftCategory.equiv J)
  letI := h (ULiftHom.{w} (ULift.{w} J))
  exact hasLimitsOfShape_of_equivalence (ULiftHomULiftCategory.equiv J).symm
/- Proof strategy: apply `h` to `ULiftHom (ULift J)`, transport connectedness along
`ULiftHomULiftCategory.equiv J`, and transfer the resulting limit instance back to the stored
`Type`-small shape. -/

namespace Pullbacks

/-- Extend a partial family of projections across one edge of the index category. The family
represents maps from genuine cones, even before all naturality equations have been imposed. -/
private theorem extend_partial_cone [HasPullbacks C]
    {J : Type} [SmallCategory J] [DecidableEq J] (F : J ⥤ C) (S : Finset J)
    (P : C) (π : ∀ j, j ∈ S → (P ⟶ F.obj j))
    (hP : ∀ s : Cone F, ∃! l : s.pt ⟶ P, ∀ j hj, l ≫ π j hj = s.π.app j)
    {i j : J} (hi : i ∈ S) (hj : j ∉ S) (hij : Zag i j) :
    ∃ (Q : C) (ρ : ∀ k, k ∈ insert j S → (Q ⟶ F.obj k)),
      ∀ s : Cone F, ∃! l : s.pt ⟶ Q, ∀ k hk, l ≫ ρ k hk = s.π.app k := by
  classical
  have h : ∃ (Q : C) (q : Q ⟶ P) (r : Q ⟶ F.obj j),
      ∀ s : Cone F, ∃! l : s.pt ⟶ Q,
        (∀ k hk, l ≫ q ≫ π k hk = s.π.app k) ∧ l ≫ r = s.π.app j := by
    rcases (show Nonempty (i ⟶ j) ∨ Nonempty (j ⟶ i) from hij) with hf | hf
    · obtain ⟨f⟩ := hf
      refine ⟨P, 𝟙 P, π i hi ≫ F.map f, ?_⟩
      intro s
      obtain ⟨l, hl, hu⟩ := hP s
      refine ⟨l, ⟨?_, ?_⟩, ?_⟩
      · simpa using hl
      · rw [← Category.assoc, hl i hi, s.w f]
      · intro m hm
        apply hu m
        simpa using hm.1
    · obtain ⟨f⟩ := hf
      refine ⟨pullback (π i hi) (F.map f), pullback.fst _ _, pullback.snd _ _, ?_⟩
      intro s
      obtain ⟨l, hl, hu⟩ := hP s
      let m := pullback.lift l (s.π.app j) ((hl i hi).trans (s.w f).symm)
      refine ⟨m, ⟨?_, ?_⟩, ?_⟩
      · intro k hk
        simp only [m, ← Category.assoc, pullback.lift_fst, hl k hk]
      · simp only [m, pullback.lift_snd]
      · intro n hn
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
          apply hu
          intro k hk
          simpa only [Category.assoc] using hn.1 k hk
        · simpa only [m, pullback.lift_snd] using hn.2
  obtain ⟨Q, q, r, hQ⟩ := h
  let ρ : ∀ k, k ∈ insert j S → (Q ⟶ F.obj k) := fun k hk ↦
    if h : k = j then r ≫ eqToHom (congrArg F.obj h.symm)
    else q ≫ π k ((Finset.mem_insert.mp hk).resolve_left h)
  refine ⟨Q, ρ, ?_⟩
  intro s
  obtain ⟨l, hl, hu⟩ := hQ s
  refine ⟨l, ?_, ?_⟩
  · intro k hk
    by_cases h : k = j
    · subst k
      simpa [ρ] using hl.2
    · simpa [ρ, h] using hl.1 k ((Finset.mem_insert.mp hk).resolve_left h)
  · intro m hm
    apply hu m
    constructor
    · intro k hk
      have h : k ≠ j := fun h ↦ hj (h ▸ hk)
      simpa [ρ, h] using hm k (Finset.mem_insert_of_mem hk)
    · simpa [ρ] using hm j (Finset.mem_insert_self j S)

/-- Pullbacks produce a finite family of projections through which every genuine cone factors
uniquely. Connectedness ensures that adjoining vertices along edges eventually covers the shape. -/
private theorem exists_cone_factorization [HasPullbacks C]
    {J : Type} [SmallCategory J] [FinCategory J] [IsConnected J] (F : J ⥤ C) :
    ∃ (P : C) (π : ∀ j, P ⟶ F.obj j),
      ∀ s : Cone F, ∃! l : s.pt ⟶ P, ∀ j, l ≫ π j = s.π.app j := by
  classical
  obtain ⟨j₀⟩ := (inferInstance : Nonempty J)
  let Q (S : Finset J) : Prop := j₀ ∈ S ∧
    ∃ (P : C) (π : ∀ j, j ∈ S → (P ⟶ F.obj j)),
      ∀ s : Cone F, ∃! l : s.pt ⟶ P, ∀ j hj, l ≫ π j hj = s.π.app j
  have h₀ : Q {j₀} := by
    refine ⟨by simp, F.obj j₀, (fun j hj ↦ eqToHom (congrArg F.obj (Finset.mem_singleton.mp hj).symm)), ?_⟩
    intro s
    refine ⟨s.π.app j₀, ?_, ?_⟩
    · intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      simp
    · intro m hm
      simpa using hm j₀ (by simp)
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter Q) Finset.card
    ⟨{j₀}, by simpa using h₀⟩
  have hQS : Q S := (Finset.mem_filter.mp hS).2
  obtain ⟨hroot, P, π, hP⟩ := hQS
  have hclosed {i j : J} (hij : Zag i j) (hi : i ∈ S) : j ∈ S := by
    by_contra hj
    obtain ⟨R, ρ, hR⟩ := extend_partial_cone C F S P π hP hi hj hij
    have hQ : Q (insert j S) := ⟨Finset.mem_insert_of_mem hroot, R, ρ, hR⟩
    have hle := hmax (insert j S) (by simpa using hQ)
    rw [Finset.card_insert_of_notMem hj] at hle
    exact Nat.not_succ_le_self _ hle
  have hall (j : J) : j ∈ S :=
    induct_on_objects (S : Set J) hroot
      (fun f ↦ ⟨hclosed (Zag.of_hom f), hclosed (Zag.of_inv f)⟩) j
  refine ⟨P, (fun j ↦ π j (hall j)), ?_⟩
  intro s
  obtain ⟨l, hl, hu⟩ := hP s
  refine ⟨l, (fun j ↦ hl j (hall j)), ?_⟩
  intro m hm
  exact hu m (fun j _ ↦ hm j)

/-- Impose the finitely many naturality equations by successive equalizers. -/
private theorem hasLimit_of_cone_factorization [HasEqualizers C]
    {J : Type} [SmallCategory J] [FinCategory J] (F : J ⥤ C)
    (h : ∃ (P : C) (π : ∀ j, P ⟶ F.obj j),
      ∀ s : Cone F, ∃! l : s.pt ⟶ P, ∀ j, l ≫ π j = s.π.app j) : HasLimit F := by
  classical
  let A := Σ p : J × J, p.1 ⟶ p.2
  letI : Fintype A := by
    dsimp [A]
    infer_instance
  have hfinite (T : Finset A) : ∃ (P : C) (π : ∀ j, P ⟶ F.obj j),
      (∀ s : Cone F, ∃! l : s.pt ⟶ P, ∀ j, l ≫ π j = s.π.app j) ∧
      ∀ a ∈ T, π a.1.1 ≫ F.map a.2 = π a.1.2 := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨P, π, hP⟩ := h
      exact ⟨P, π, hP, by simp⟩
    | @insert a T ha ih =>
      obtain ⟨P, π, hP, hT⟩ := ih
      let f := π a.1.1 ≫ F.map a.2
      let g := π a.1.2
      let ρ := fun j ↦ equalizer.ι f g ≫ π j
      refine ⟨equalizer f g, ρ, ?_, ?_⟩
      · intro s
        obtain ⟨l, hl, hu⟩ := hP s
        have hlfg : l ≫ f = l ≫ g := by
          dsimp [f, g]
          rw [← Category.assoc, hl, hl, s.w a.2]
        refine ⟨equalizer.lift l hlfg, ?_, ?_⟩
        · intro j
          dsimp [ρ]
          rw [← Category.assoc, equalizer.lift_ι, hl]
        · intro m hm
          apply equalizer.hom_ext
          rw [equalizer.lift_ι]
          apply hu
          intro j
          simpa only [ρ, Category.assoc] using hm j
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (Category.assoc _ _ _).trans (equalizer.condition f g)
        · dsimp [ρ]
          rw [Category.assoc, hT b hb]
  obtain ⟨P, π, hP, hπ⟩ := hfinite Finset.univ
  let c : Cone F :=
    { pt := P
      π :=
        { app := π
          naturality := fun i j f ↦
            (Category.id_comp (π j)).trans (hπ ⟨(i, j), f⟩ (Finset.mem_univ _)).symm } }
  exact HasLimit.mk { cone := c, isLimit := IsLimit.ofExistsUnique hP }

/-- Equalizers and pullbacks construct all finite connected limits. -/
theorem ofEqualizers [HasEqualizers C] [HasPullbacks C] :
    HasFiniteConnectedLimits C := by
  refine ⟨fun J _ _ _ ↦ ⟨fun F ↦ ?_⟩⟩
  exact hasLimit_of_cone_factorization C F (exists_cone_factorization C F)

/-- A category has limits of every finite connected small diagram if and only if it has
equalizers and pullbacks. -/
@[stacks 04AT "finite connected limit criteria"]
theorem iff_equalizers :
    HasFiniteConnectedLimits C ↔ HasEqualizers C ∧ HasPullbacks C := by
  constructor
  · intro h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    exact ofEqualizers C
/- Proof strategy: specialize `hasLimitsOfShape` to `WalkingParallelPair` and `WalkingCospan` in
the forward direction. For the reverse direction, install the two components and apply
`Pullbacks.ofEqualizers C`. -/

end Pullbacks

end HasFiniteConnectedLimits

/-
Finite connected colimits are a first-class dual owner. Encoding them permanently as
`HasFiniteConnectedLimits Cᵒᵖ` leaks an implementation device into every source-facing
statement; the explicit owner below keeps ordinary colimit APIs readable, while `iff_limits_op`
supplies the duality bridge when a proof needs it.
-/

/-- A category has finite connected colimits if it has colimits of every finite connected small
diagram. -/
@[stacks 04AV "finite connected colimits"]
class HasFiniteConnectedColimits : Prop where
  /-- Every `Type`-small finite connected shape admits colimits in the ambient category. -/
  out (J : Type) [SmallCategory J] [FinCategory J] [IsConnected J] : HasColimitsOfShape J C

namespace HasFiniteConnectedColimits

/-- Finite connected colimits supply colimits for every finite connected small diagram,
independently of the universe of its shape. -/
@[stacks 04AV "finite connected colimits of arbitrary shape"]
instance (priority := 90) hasColimitsOfShape [HasFiniteConnectedColimits C]
    (J : Type w) [SmallCategory J] [FinCategory J] [IsConnected J] :
    HasColimitsOfShape J C :=
  @hasColimitsOfShape_of_equivalence _ _ _ _ _ _ (FinCategory.equivAsType J)
    (@HasFiniteConnectedColimits.out C _ _ (FinCategory.AsType J) _ _
      (isConnected_of_equivalent (FinCategory.equivAsType J).symm))
/- Proof strategy: transfer the stored instance along `FinCategory.equivAsType J`, transporting
connectedness across the inverse equivalence exactly as in the limit case. -/

/-- Finite colimits include finite connected colimits. -/
@[stacks 04AV "finite colimits imply finite connected colimits"]
instance (priority := 100) ofFiniteColimits [HasFiniteColimits C] :
    HasFiniteConnectedColimits C :=
  ⟨fun J _ _ _ ↦ @HasFiniteColimits.out C _ _ J _ _⟩
/- Proof strategy: every finite connected shape is finite, so use the corresponding
`HasColimitsOfShape` instance supplied by `HasFiniteColimits C`. -/

/-- Construct finite connected colimits by supplying them in any one universe. -/
theorem ofSize
    (h : ∀ (J : Type w) [SmallCategory J] [FinCategory J] [IsConnected J],
      HasColimitsOfShape J C) :
    HasFiniteConnectedColimits C := by
  refine ⟨fun J _ _ _ ↦ ?_⟩
  letI : Category.{0} (ULift.{w} J) := uliftCategory J
  letI : IsConnected (ULiftHom.{w} (ULift.{w} J)) :=
    isConnected_of_equivalent (ULiftHomULiftCategory.equiv J)
  letI := h (ULiftHom.{w} (ULift.{w} J))
  exact hasColimitsOfShape_of_equivalence (ULiftHomULiftCategory.equiv J).symm
/- Proof strategy: apply `h` to `ULiftHom (ULift J)`, transport connectedness along the lifted
equivalence, and transfer the colimit instance back to the stored `Type`-small shape. -/

/-- Finite connected colimits in `C` are finite connected limits in `Cᵒᵖ`. -/
theorem iff_limits_op :
    HasFiniteConnectedColimits C ↔ HasFiniteConnectedLimits Cᵒᵖ := by
  constructor
  · intro h
    refine ⟨fun J _ _ _ ↦ ?_⟩
    letI := HasFiniteConnectedColimits.out (C := C) Jᵒᵖ
    exact hasLimitsOfShape_op_of_hasColimitsOfShape
  · intro h
    refine ⟨fun J _ _ _ ↦ ?_⟩
    letI := HasFiniteConnectedLimits.out (C := Cᵒᵖ) Jᵒᵖ
    exact hasColimitsOfShape_of_hasLimitsOfShape_op
/- Proof strategy: replace each finite connected shape `J` by `Jᵒᵖ`; use the generic opposite
equivalences between `HasColimitsOfShape J C` and `HasLimitsOfShape Jᵒᵖ Cᵒᵖ`, noting that
finiteness and connectedness are preserved by opposite categories. -/

namespace Pushouts

/-- Coequalizers and pushouts construct all finite connected colimits. -/
theorem ofCoequalizers [HasCoequalizers C] [HasPushouts C] :
    HasFiniteConnectedColimits C := by
  exact (iff_limits_op C).mpr (HasFiniteConnectedLimits.Pullbacks.ofEqualizers Cᵒᵖ)
/- Proof strategy: dualize `HasFiniteConnectedLimits.Pullbacks.ofEqualizers` through
`iff_limits_op`. -/

/-- A category has all finite connected colimits if and only if it has coequalizers and
pushouts. -/
@[stacks 04AV "finite connected colimit criteria"]
theorem iff_coequalizers :
    HasFiniteConnectedColimits C ↔ HasCoequalizers C ∧ HasPushouts C := by
  constructor
  · intro h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    exact ofCoequalizers C

end Pushouts

/-- Finite connected colimits in `C` give finite connected limits in `Cᵒᵖ`. -/
theorem op [HasFiniteConnectedColimits C] : HasFiniteConnectedLimits Cᵒᵖ :=
  (iff_limits_op C).mp inferInstance

/-- Finite connected colimits in `Cᵒᵖ` give finite connected limits in `C`. -/
theorem unop [HasFiniteConnectedColimits Cᵒᵖ] : HasFiniteConnectedLimits C := by
  refine ⟨fun J _ _ _ ↦ ?_⟩
  letI := HasFiniteConnectedColimits.out (C := Cᵒᵖ) Jᵒᵖ
  exact hasLimitsOfShape_of_hasColimitsOfShape_op

end HasFiniteConnectedColimits

namespace HasFiniteConnectedLimits

/-- Finite connected limits in `C` are finite connected colimits in `Cᵒᵖ`. -/
theorem iff_colimits_op :
    HasFiniteConnectedLimits C ↔ HasFiniteConnectedColimits Cᵒᵖ := by
  constructor
  · intro h
    refine ⟨fun J _ _ _ ↦ ?_⟩
    letI := HasFiniteConnectedLimits.out (C := C) Jᵒᵖ
    exact hasColimitsOfShape_op_of_hasLimitsOfShape
  · intro h
    refine ⟨fun J _ _ _ ↦ ?_⟩
    letI := HasFiniteConnectedColimits.out (C := Cᵒᵖ) Jᵒᵖ
    exact hasLimitsOfShape_of_hasColimitsOfShape_op

/-- Finite connected limits in `C` give finite connected colimits in `Cᵒᵖ`. -/
theorem op [HasFiniteConnectedLimits C] : HasFiniteConnectedColimits Cᵒᵖ :=
  (iff_colimits_op C).mp inferInstance

/-- Finite connected limits in `Cᵒᵖ` give finite connected colimits in `C`. -/
theorem unop [HasFiniteConnectedLimits Cᵒᵖ] : HasFiniteConnectedColimits C := by
  refine ⟨fun J _ _ _ ↦ ?_⟩
  letI := HasFiniteConnectedLimits.out (C := Cᵒᵖ) Jᵒᵖ
  exact hasColimitsOfShape_of_hasLimitsOfShape_op

end HasFiniteConnectedLimits

end CategoryTheory.Limits


