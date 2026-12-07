module

public import ReasLib.CategoryTheory.Pro.Sequential.Shift
public import ReasLib.CategoryTheory.Pro.Sequential.CommonRefinement.Functoriality
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms of sequential pro-morphism representatives

The categorical notion of invertibility belongs to `IsIso r.toHom`.  A sequential presentation
also has a useful concrete inverse criterion, stated here in terms of another monotone
representative and common refinements.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory

namespace Pro.SequentialHom

variable {C : Type u} [Category.{v} C]
variable {X Y : SequentialInverseSystem C}

/-- A natural transformation `α : X ⟶ Y` and a map `Y.shift c ⟶ X` are inverse up to the
transition maps across the fixed shift `c`.

This is the constant-shift criterion commonly used to identify two sequential presentations of
the same pro-object. -/
@[stacks 0G3K "constant-shift inverse for sequential pro-objects"]
def IsShiftInverse (α : X ⟶ Y) (c : ℕ) (β : Y.shift c ⟶ X) : Prop :=
  (∀ n : ℕ,
      α.app (op (c + n)) ≫ β.app (op n) =
        X.transitionMap (Nat.le_add_left n c)) ∧
    ∀ n : ℕ,
      β.app (op n) ≫ α.app (op n) =
        Y.transitionMap (Nat.le_add_left n c)

/-- A sequential representative has a representative inverse when it admits an inverse up to the
common-refinement relation. -/
@[stacks 0G3C]
def HasRepresentativeInverse (r : Pro.SequentialHom X Y) : Prop :=
  ∃ s : Pro.SequentialHom Y X,
    Equivalent (comp r s) (id X) ∧ Equivalent (comp s r) (id Y)

/-- Equality of representative data follows from equality of the index and level maps. -/
private theorem representative_ext {r s : Pro.SequentialHom X Y}
    (hindex : r.reindex = s.reindex) (hhom : HEq r.hom s.hom) : r = s := by
  cases r
  cases s
  cases hindex
  cases hhom
  rfl

/-- A representative whose components are transitions represents the identity up to refinement. -/
private theorem equivalent_id_of_transition (r : Pro.SequentialHom X X)
    (hle : ∀ n, n ≤ r.reindex n)
    (h : ∀ n, r.hom.app (op n) = X.transitionMap (hle n)) :
    Equivalent r (id X) := by
  refine ⟨r.reindex, le_rfl, hle, ?_⟩
  apply NatTrans.ext
  funext i
  change X.transitionMap (le_refl _) ≫ r.hom.app i =
    X.transitionMap (hle i.unop) ≫ 𝟙 _
  erw [show X.transitionMap (le_refl (r.reindex i.unop)) = 𝟙 _ from X.map_id _,
    Category.id_comp, Category.comp_id]
  exact h i.unop

/-- Realize a representative composite which is equivalent to the identity. -/
private theorem comp_toHom_eq_id (r : Pro.SequentialHom X Y) (s : Pro.SequentialHom Y X)
    (h : Equivalent (comp r s) (id X)) : r.toHom ≫ s.toHom = 𝟙 _ := by
  rw [← toHom_comp, (toHom_eq_iff _ _).mpr h, toHom_id]

namespace IsShiftInverse

/-- Stagewise functors preserve a constant-shift inverse. -/
@[stacks 0G3K "stagewise functor preserves a shifted inverse"]
theorem whiskerRight {D : Type uD} [Category.{vD} D]
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) (F : C ⥤ D) :
    IsShiftInverse (Functor.whiskerRight α F) c (Functor.whiskerRight β F) := by
  constructor
  · intro n
    exact (F.map_comp _ _).symm.trans (congrArg F.map (h.1 n))
  · intro n
    exact (F.map_comp _ _).symm.trans (congrArg F.map (h.2 n))

/-- The forward map at the shifted index followed by its shift inverse is the source transition. -/
theorem forward_comp
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) (n : ℕ) :
    α.app (op (c + n)) ≫ β.app (op n) =
      X.transitionMap (Nat.le_add_left n c) := by
  exact h.1 n

/-- The shift inverse followed by the forward map is the target transition. -/
theorem reverse_comp
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) (n : ℕ) :
    β.app (op n) ≫ α.app (op n) =
      Y.transitionMap (Nat.le_add_left n c) := by
  exact h.2 n

/-- A constant-shift inverse gives a representative inverse for the natural-transformation
presentation. -/
theorem hasRepresentativeInverse
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) :
    (ofNatTrans α).HasRepresentativeInverse := by
  refine ⟨ofShiftNatTrans c β, ?_, ?_⟩
  · apply equivalent_id_of_transition _ (fun n ↦ Nat.le_add_left n c)
    exact h.1
  · apply equivalent_id_of_transition _ (fun n ↦ Nat.le_add_left n c)
    exact h.2

/-- A natural transformation admitting an inverse after a fixed shift induces an isomorphism of
the associated pro-objects. -/
@[stacks 0G3K "constant-shift criterion for pro-isomorphisms"]
theorem isIso
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) :
    IsIso (ofNatTrans α).toHom := by
  obtain ⟨s, hs, ht⟩ := h.hasRepresentativeInverse
  exact ⟨s.toHom, comp_toHom_eq_id _ _ hs, comp_toHom_eq_id _ _ ht⟩

/-- The shifted reverse representative in constant-shift inverse data is also an isomorphism of
the associated pro-objects. -/
@[stacks 0G3K "reverse constant-shift criterion for pro-isomorphisms"]
theorem reverse_isIso
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) :
    IsIso (ofShiftNatTrans c β).toHom := by
  have hs : Equivalent (comp (ofNatTrans α) (ofShiftNatTrans c β)) (id X) := by
    apply equivalent_id_of_transition _ (fun n ↦ Nat.le_add_left n c)
    exact h.1
  have ht : Equivalent (comp (ofShiftNatTrans c β) (ofNatTrans α)) (id Y) := by
    apply equivalent_id_of_transition _ (fun n ↦ Nat.le_add_left n c)
    exact h.2
  exact ⟨(ofNatTrans α).toHom, comp_toHom_eq_id _ _ ht, comp_toHom_eq_id _ _ hs⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse on limits supplied by a shifted reverse map.  Its components use the
projection at `c + n`, so no inverse morphism is selected. -/
noncomputable def limitInv
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (_h : IsShiftInverse α c β) [Limits.HasLimit X] [Limits.HasLimit Y] :
    Limits.limit Y ⟶ Limits.limit X :=
  Limits.limit.lift X
    { pt := Limits.limit Y
      π :=
        { app := fun i ↦ Limits.limit.π Y (op (c + i.unop)) ≫ β.app i
          naturality := by
            intro i j f
            change (𝟙 (Limits.limit Y) ≫
                (Limits.limit.π Y (op (c + j.unop)) ≫ β.app j)) =
              (Limits.limit.π Y (op (c + i.unop)) ≫ β.app i) ≫ X.map f
            rw [Category.id_comp, Category.assoc, ← β.naturality f, ← Category.assoc]
            exact (congrArg (fun t ↦ t ≫ β.app j)
              (Limits.limit.w Y ((SequentialInverseSystem.tailFunctor c).map f))).symm } }

/-- The explicit inverse on limits has the prescribed shifted components. -/
@[reassoc]
theorem limitInv_comp_π
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) [Limits.HasLimit X] [Limits.HasLimit Y] (n : ℕ) :
    h.limitInv ≫ Limits.limit.π X (op n) =
      Limits.limit.π Y (op (c + n)) ≫ β.app (op n) :=
  Limits.limit.lift_π _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A shifted inverse gives an isomorphism of limits with the canonical forward map. -/
noncomputable def limitIso
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) [Limits.HasLimit X] [Limits.HasLimit Y] :
    Limits.limit X ≅ Limits.limit Y where
  hom := Limits.limMap α
  inv := h.limitInv
  hom_inv_id := by
    apply Limits.limit.hom_ext
    intro i
    obtain ⟨n⟩ := i
    rw [Category.assoc, limitInv_comp_π, ← Category.assoc, Limits.limMap_π,
      Category.assoc, h.1 n, Category.id_comp]
    exact Limits.limit.w X (homOfLE (Nat.le_add_left n c)).op
  inv_hom_id := by
    apply Limits.limit.hom_ext
    intro i
    obtain ⟨n⟩ := i
    rw [Category.assoc, Limits.limMap_π, ← Category.assoc, limitInv_comp_π,
      Category.assoc, h.2 n, Category.id_comp]
    exact Limits.limit.w Y (homOfLE (Nat.le_add_left n c)).op

/-- The map on limits induced by a natural transformation with a shifted inverse is invertible. -/
theorem limitMap_isIso
    {α : X ⟶ Y} {c : ℕ} {β : Y.shift c ⟶ X}
    (h : IsShiftInverse α c β) [Limits.HasLimitsOfShape ℕᵒᵖ C] :
    IsIso (Limits.lim.map α) :=
  h.limitIso.isIso_hom

end IsShiftInverse

/-- The arithmetic transition index for two shifted maps. -/
@[stacks 0G3K "two-sided shift transition index"]
theorem shift_le (c d n : ℕ) : n ≤ c + (d + n) := by
  exact (Nat.le_add_left n d).trans (Nat.le_add_left (d + n) c)

/-- Inverse data for a pair of natural transformations with shifts on both sides. -/
@[stacks 0G3K "two-sided shifted inverse for sequential pro-objects"]
def IsShiftedInverse
    {X Y : SequentialInverseSystem C} (c d : ℕ)
    (α : X.shift c ⟶ Y) (β : Y.shift d ⟶ X) : Prop :=
  (∀ n : ℕ,
      α.app (op (d + n)) ≫ β.app (op n) =
        X.transitionMap (shift_le c d n)) ∧
    ∀ n : ℕ,
      β.app (op (c + n)) ≫ α.app (op n) =
        Y.transitionMap (shift_le d c n)

namespace IsShiftedInverse

/-- The first shifted composite is the source transition. -/
theorem forward_comp
    {X Y : SequentialInverseSystem C} {c d : ℕ}
    {α : X.shift c ⟶ Y} {β : Y.shift d ⟶ X}
    (h : IsShiftedInverse c d α β) (n : ℕ) :
    α.app (op (d + n)) ≫ β.app (op n) =
      X.transitionMap (shift_le c d n) := by
  exact h.1 n

/-- The second shifted composite is the target transition. -/
theorem reverse_comp
    {X Y : SequentialInverseSystem C} {c d : ℕ}
    {α : X.shift c ⟶ Y} {β : Y.shift d ⟶ X}
    (h : IsShiftedInverse c d α β) (n : ℕ) :
    β.app (op (c + n)) ≫ α.app (op n) =
      Y.transitionMap (shift_le d c n) := by
  exact h.2 n

/-- Two-sided shifted inverse data gives a representative inverse. -/
theorem hasRepresentativeInverse
    {X Y : SequentialInverseSystem C} {c d : ℕ}
    {α : X.shift c ⟶ Y} {β : Y.shift d ⟶ X}
    (h : IsShiftedInverse c d α β) :
    (ofShiftNatTrans c α).HasRepresentativeInverse := by
  refine ⟨ofShiftNatTrans d β, ?_, ?_⟩
  · apply equivalent_id_of_transition _ (shift_le c d)
    exact h.1
  · apply equivalent_id_of_transition _ (shift_le d c)
    exact h.2

/-- Two-sided shifted inverse data gives an isomorphism of the associated pro-objects. -/
@[stacks 0G3K "two-sided shifted pro-isomorphism criterion"]
theorem isIso
    {X Y : SequentialInverseSystem C} {c d : ℕ}
    {α : X.shift c ⟶ Y} {β : Y.shift d ⟶ X}
    (h : IsShiftedInverse c d α β) :
    IsIso (ofShiftNatTrans c α).toHom := by
  obtain ⟨s, hs, ht⟩ := h.hasRepresentativeInverse
  exact ⟨s.toHom, comp_toHom_eq_id _ _ hs, comp_toHom_eq_id _ _ ht⟩

/-- The explicit isomorphism of pro-objects determined by two-sided shifted inverse data. -/
@[stacks 0G3K "explicit two-sided shifted pro-isomorphism"]
noncomputable def iso
    {X Y : SequentialInverseSystem C} {c d : ℕ}
    {α : X.shift c ⟶ Y} {β : Y.shift d ⟶ X}
    (h : IsShiftedInverse c d α β) :
    (Pro.lim (C := C) ℕᵒᵖ).obj X ≅ (Pro.lim (C := C) ℕᵒᵖ).obj Y where
  hom := (ofShiftNatTrans c α).toHom
  inv := (ofShiftNatTrans d β).toHom
  hom_inv_id := by
    apply comp_toHom_eq_id
    apply equivalent_id_of_transition _ (shift_le c d)
    exact h.1
  inv_hom_id := by
    apply comp_toHom_eq_id
    apply equivalent_id_of_transition _ (shift_le d c)
    exact h.2

/-- The forward map of the explicit shifted pro-isomorphism is the original representative. -/
@[simp, stacks 0G3K "explicit shifted pro-isomorphism forward map"]
theorem iso_hom
    {X Y : SequentialInverseSystem C} {c d : ℕ}
    {α : X.shift c ⟶ Y} {β : Y.shift d ⟶ X}
    (h : IsShiftedInverse c d α β) :
    h.iso.hom = (ofShiftNatTrans c α).toHom := by
  rfl

/-- The inverse map of the explicit shifted pro-isomorphism is the reverse representative. -/
@[simp, stacks 0G3K "explicit shifted pro-isomorphism inverse map"]
theorem iso_inv
    {X Y : SequentialInverseSystem C} {c d : ℕ}
    {α : X.shift c ⟶ Y} {β : Y.shift d ⟶ X}
    (h : IsShiftedInverse c d α β) :
    h.iso.inv = (ofShiftNatTrans d β).toHom := by
  rfl

end IsShiftedInverse

/-- A representative inverse induces an isomorphism of the associated
pro-objects. -/
theorem isIso_toHom_of_hasRepresentativeInverse (r : Pro.SequentialHom X Y)
    (h : r.HasRepresentativeInverse) :
    IsIso r.toHom := by
  obtain ⟨s, hs, ht⟩ := h
  exact ⟨s.toHom, comp_toHom_eq_id _ _ hs, comp_toHom_eq_id _ _ ht⟩

/-- Every isomorphism of the pro-morphisms represented by `r` admits a representative-level
inverse after monotone refinement. -/
theorem hasRepresentativeInverse_of_isIso_toHom (r : Pro.SequentialHom X Y)
    (h : IsIso r.toHom) :
    r.HasRepresentativeInverse := by
  obtain ⟨g, hg, gh⟩ := h.out
  obtain ⟨s, rfl⟩ := toHom_surjective g
  refine ⟨s, (toHom_eq_iff _ _).mp ?_, (toHom_eq_iff _ _).mp ?_⟩
  · rw [toHom_comp, toHom_id, hg]
  · rw [toHom_comp, toHom_id, gh]

/-- A sequential representative has a representative inverse exactly when its associated
pro-morphism is categorically invertible. -/
theorem isIso_toHom_iff_hasRepresentativeInverse (r : Pro.SequentialHom X Y) :
    IsIso r.toHom ↔ r.HasRepresentativeInverse := by
  exact ⟨hasRepresentativeInverse_of_isIso_toHom r,
    isIso_toHom_of_hasRepresentativeInverse r⟩

/-- Applying a functor stagewise preserves the invertibility of the pro-morphism represented by
a sequential representative. -/
theorem isIso_toHom_map {D : Type uD} [Category.{vD} D]
    (r : Pro.SequentialHom X Y) (h : IsIso r.toHom) (F : C ⥤ D) :
    IsIso (r.map F).toHom := by
  obtain ⟨s, hs, ht⟩ := hasRepresentativeInverse_of_isIso_toHom r h
  have map_comp' {Z : SequentialInverseSystem C}
      (a : Pro.SequentialHom X Y) (b : Pro.SequentialHom Y Z) :
      comp (a.map F) (b.map F) = (comp a b).map F := by
    apply representative_ext
    · rfl
    · apply heq_of_eq
      apply NatTrans.ext
      funext i
      exact (F.map_comp _ _).symm
  have map_id' (Z : SequentialInverseSystem C) : (id Z).map F = id (Z ⋙ F) := by
    apply representative_ext
    · rfl
    · apply heq_of_eq
      apply NatTrans.ext
      funext i
      exact F.map_id _
  apply isIso_toHom_of_hasRepresentativeInverse
  refine ⟨s.map F, ?_, ?_⟩
  · rw [map_comp', ← map_id']
    exact hs.map F
  · have hc : comp (s.map F) (r.map F) = (comp s r).map F := by
      apply representative_ext
      · rfl
      · apply heq_of_eq
        apply NatTrans.ext
        funext i
        exact (F.map_comp _ _).symm
    rw [hc, ← map_id']
    exact ht.map F

/-- Whiskering a natural transformation of sequential inverse systems on the right preserves the
invertibility of the induced pro-morphism. -/
theorem isIso_toHom_whiskerRight {D : Type uD} [Category.{vD} D]
    (α : X ⟶ Y) (h : IsIso (ofNatTrans α).toHom) (F : C ⥤ D) :
    IsIso (ofNatTrans (Functor.whiskerRight α F)).toHom := by
  rw [← map_ofNatTrans]
  exact isIso_toHom_map (ofNatTrans α) h F

namespace HasRepresentativeInverse

/-- Functorial postcomposition carries a representative inverse to a representative inverse. -/
theorem map {D : Type uD} [Category.{vD} D] {r : Pro.SequentialHom X Y}
    (h : r.HasRepresentativeInverse) (F : C ⥤ D) :
    (r.map F).HasRepresentativeInverse := by
  exact hasRepresentativeInverse_of_isIso_toHom _
    (isIso_toHom_map r (isIso_toHom_of_hasRepresentativeInverse r h) F)

/-- Under a natural transformation with a representative inverse, every target transition map
eventually factors through the corresponding component of that transformation. -/
theorem targetTransition_factors (α : X ⟶ Y)
    (h : (ofNatTrans α).HasRepresentativeInverse) (n : ℕ) :
    ∃ (m : ℕ) (hnm : n ≤ m) (t : Y.obj (op m) ⟶ X.obj (op n)),
      Y.transitionMap hnm = t ≫ α.app (op n) := by
  obtain ⟨s, _, ρ, hs, hn, he⟩ := h
  change ∀ k, s.reindex k ≤ ρ k at hs
  change ∀ k, k ≤ ρ k at hn
  have he' := congrArg (fun a ↦ a.app (op n)) he
  change Y.transitionMap (hs n) ≫ (s.hom.app (op n) ≫ α.app (op n)) =
    Y.transitionMap (hn n) ≫ 𝟙 _ at he'
  refine ⟨ρ n, hn n, Y.transitionMap (hs n) ≫ s.hom.app (op n), ?_⟩
  simpa only [Category.comp_id, Category.assoc] using he'.symm

/-- Under a natural transformation with a representative inverse, every source transition map
eventually factors through a later component of that transformation. -/
theorem sourceTransition_factors (α : X ⟶ Y)
    (h : (ofNatTrans α).HasRepresentativeInverse) (n : ℕ) :
    ∃ (m : ℕ) (hnm : n ≤ m) (t : Y.obj (op m) ⟶ X.obj (op n)),
      X.transitionMap hnm = α.app (op m) ≫ t := by
  obtain ⟨s, ⟨ρ, hs, hn, he⟩, _⟩ := h
  change ∀ k, s.reindex k ≤ ρ k at hs
  change ∀ k, k ≤ ρ k at hn
  have he' := congrArg (fun a ↦ a.app (op n)) he
  change X.transitionMap (hs n) ≫
      (α.app (op (s.reindex n)) ≫ s.hom.app (op n)) =
    X.transitionMap (hn n) ≫ 𝟙 _ at he'
  refine ⟨ρ n, hn n, Y.transitionMap (hs n) ≫ s.hom.app (op n), ?_⟩
  have hnat := α.naturality (homOfLE (hs n)).op
  change X.transitionMap (hs n) ≫ α.app (op (s.reindex n)) =
    α.app (op (ρ n)) ≫ Y.transitionMap (hs n) at hnat
  calc
    X.transitionMap (hn n) =
        X.transitionMap (hs n) ≫
          (α.app (op (s.reindex n)) ≫ s.hom.app (op n)) := by
      simpa only [Category.comp_id] using he'.symm
    _ = α.app (op (ρ n)) ≫ (Y.transitionMap (hs n) ≫ s.hom.app (op n)) := by
      rw [← Category.assoc, hnat, Category.assoc]

end HasRepresentativeInverse

end Pro.SequentialHom

end CategoryTheory
