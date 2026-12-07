module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Adjoining a Generic Point

This module owns the generic-point extension of a topological space.  Its
nonempty opens are obtained by adjoining the new point to an open of the
original space.  The resulting functor on opens is a cover-dense basis, and
the `Opens` namespace records the induced site and its comparison equivalence.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology

universe u v w

namespace TopCat.GenericPoint

/-- The predicate defining the opens of the generic-point extension of `X`. -/
def isOpen (X : TopCat.{u}) (s : Set (Option X)) : Prop :=
  s = ∅ ∨ none ∈ s ∧ IsOpen ((Option.some : X → Option X) ⁻¹' s)

/-- The whole generic-point extension is open. -/
theorem isOpen_univ (X : TopCat.{u}) :
    isOpen X (Set.univ : Set (Option X)) := by
  exact Or.inr ⟨Set.mem_univ _, _root_.isOpen_univ⟩

/-- The generic-point open predicate is closed under binary intersections. -/
theorem isOpen_inter (X : TopCat.{u}) {s t : Set (Option X)}
    (hs : isOpen X s) (ht : isOpen X t) :
    isOpen X (s ∩ t) := by
  rcases hs with rfl | ⟨hs, hs'⟩
  · exact Or.inl (Set.empty_inter t)
  rcases ht with rfl | ⟨ht, ht'⟩
  · exact Or.inl (Set.inter_empty s)
  exact Or.inr ⟨⟨hs, ht⟩, hs'.inter ht'⟩

/-- Taking preimages along `Option.some` commutes with unions of sets. -/
theorem preimage_some_sUnion (X : TopCat.{u}) (S : Set (Set (Option X))) :
    ((Option.some : X → Option X) ⁻¹' ⋃₀ S) =
      ⋃₀ (((Option.some : X → Option X) ⁻¹' ·) '' S) := by
  ext x
  simp

/-- The generic-point open predicate is closed under arbitrary unions. -/
theorem isOpen_sUnion (X : TopCat.{u}) {S : Set (Set (Option X))}
    (hS : ∀ s ∈ S, isOpen X s) :
    isOpen X (⋃₀ S) := by
  classical
  by_cases h : ⋃₀ S = ∅
  · exact Or.inl h
  · right
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    have hn : none ∈ ⋃₀ S := by
      rcases hS s hs with he | ⟨hn, _⟩
      · simp [he] at hxs
      · exact Set.mem_sUnion.mpr ⟨s, hs, hn⟩
    refine ⟨hn, ?_⟩
    rw [preimage_some_sUnion]
    apply _root_.isOpen_sUnion
    rintro _ ⟨s, hs, rfl⟩
    rcases hS s hs with rfl | ⟨_, ho⟩
    · simp
    · exact ho

/-- The topology on `Option X` whose nonempty opens are `U ∪ {none}` for open `U` in `X`. -/
@[reducible]
def topology (X : TopCat.{u}) : TopologicalSpace (Option X) where
  IsOpen := isOpen X
  isOpen_univ := isOpen_univ X
  isOpen_inter _ _ := isOpen_inter X
  isOpen_sUnion _ := isOpen_sUnion X

/-- The topological space obtained by adjoining one generic point to `X`. -/
def extension (X : TopCat.{u}) : TopCat.{u} where
  carrier := Option X
  str := topology X

/-- A subset containing the generic point is determined by its ordinary points. -/
theorem eq_insert_image (X : TopCat.{u}) {s : Set (Option X)} (hs : none ∈ s) :
    s = Set.insert (none : Option X)
      (Option.some '' ((Option.some : X → Option X) ⁻¹' s)) := by
  ext x
  constructor
  · intro hx
    cases x with
    | none => exact Set.mem_insert _ _
    | some x => exact Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact hs
    · exact hx

/-- Pulling `insert none (Option.some '' U)` back along `Option.some` recovers `U`. -/
theorem preimage_insert (U : Set X) :
    ((Option.some : X → Option X) ⁻¹' Set.insert (none : Option X) (Option.some '' U)) = U := by
  ext x
  change (Option.some x = none ∨ ∃ y ∈ U, Option.some y = Option.some x) ↔ x ∈ U
  constructor
  · rintro (h | ⟨y, hy, h⟩)
    · cases h
    · exact Option.some.inj h ▸ hy
  · intro hx
    exact Or.inr ⟨x, hx, rfl⟩

/-- The canonical inclusion of `X` into its generic-point extension. -/
def inclusion (X : TopCat.{u}) : X ⟶ extension X :=
  -- `Option X` has no ambient topology until it is viewed as the carrier of `extension X`.
  letI : TopologicalSpace (Option X) := topology X
  TopCat.ofHom ⟨fun x ↦ (Option.some x : extension X), by
    apply continuous_def.mpr
    intro s hs
    rcases hs with rfl | ⟨_, hs⟩
    · simp
    · exact hs⟩

/-- The inclusion sends an ordinary point to its `Option.some` image. -/
@[simp]
theorem inclusion_apply (X : TopCat.{u}) (x : X) :
    inclusion X x = (Option.some x : extension X) := by rfl

/-- The canonical inclusion induces the original topology on `X`. -/
theorem inclusion_isInducing (X : TopCat.{u}) :
    Topology.IsInducing (inclusion X) := by
  constructor
  apply TopologicalSpace.ext
  funext U
  apply propext
  rw [isOpen_induced_iff]
  constructor
  · intro hU
    refine ⟨Set.insert none (Option.some '' U), ?_, preimage_insert U⟩
    exact Or.inr ⟨Set.mem_insert _ _, (preimage_insert U).symm ▸ hU⟩
  · rintro ⟨s, hs, rfl⟩
    exact (inclusion X).hom.continuous.isOpen_preimage s hs

/-- The opens of the generic-point extension are exactly the empty set and the basic opens. -/
theorem isOpen_iff (X : TopCat.{u}) {s : Set (extension X)} :
    IsOpen s ↔
      s = ∅ ∨ ∃ U : Set X, IsOpen U ∧
        s = Set.insert (none : extension X)
          ((Option.some : X → extension X) '' U) := by
  constructor
  · rintro (h | ⟨hn, ho⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, ho, eq_insert_image X hn⟩
  · rintro (rfl | ⟨U, hU, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Set.mem_insert _ _, by simpa only [preimage_insert] using hU⟩

/-- A basic generic-point open is open whenever its ordinary part is open. -/
theorem isOpen_basic (X : TopCat.{u}) {U : Set X} (hU : IsOpen U) :
    IsOpen
      ((Set.insert (none : extension X)
          ((Option.some : X → extension X) '' U)) : Set (extension X)) := by
  exact (isOpen_iff X).mpr (Or.inr ⟨U, hU, rfl⟩)

/-- The basic open of the generic-point extension corresponding to `U`. -/
def basicOpen (X : TopCat.{u}) (U : Opens X) : Opens (extension X) :=
  ⟨((Set.insert (none : extension X)
      ((Option.some : X → extension X) '' (U : Set X))) : Set (extension X)),
    isOpen_basic X U.2⟩

/-- Membership in a basic generic-point open is its explicit set-theoretic condition. -/
@[simp]
theorem mem_basicOpen_iff (X : TopCat.{u}) (U : Opens X) {x : extension X} :
    x ∈ basicOpen X U ↔
      x ∈ Set.insert (none : extension X)
        ((Option.some : X → extension X) '' (U : Set X)) := by rfl

/-- Pulling a basic generic-point open back along the inclusion recovers its ordinary part. -/
theorem map_basicOpen (X : TopCat.{u}) (U : Opens X) :
    (Opens.map (inclusion X)).obj (basicOpen X U) = U := by
  apply Opens.ext
  exact preimage_insert (U : Set X)

/-- The functor on opens induced by the canonical inclusion. -/
noncomputable def basis (X : TopCat.{u}) : Opens X ⥤ Opens (extension X) :=
  (inclusion_isInducing X).functor

/-- The canonical basis functor sends `U` to the corresponding basic open. -/
@[simp]
theorem basis_obj_eq_basicOpen (X : TopCat.{u}) (U : Opens X) :
    (basis X).obj U = basicOpen X U := by
  apply le_antisymm
  · intro x hx
    rcases x with _ | x
    · exact Set.mem_insert _ _
    · have h := (inclusion_isInducing X).mem_functorObj_iff U (x := x)
      exact Set.mem_insert_of_mem _ ⟨x, h.mp hx, rfl⟩
  · exact (inclusion_isInducing X).le_functorObj_iff.mpr (map_basicOpen X U).le

/-- Membership in the basis image has the explicit `U ∪ {none}` description. -/
@[simp]
theorem mem_basis_obj_iff (X : TopCat.{u}) (U : Opens X) {x : extension X} :
    x ∈ (basis X).obj U ↔
      x ∈ Set.insert (none : extension X)
        ((Option.some : X → extension X) '' (U : Set X)) := by
  rw [basis_obj_eq_basicOpen]
  rfl

/-- The generic-point basis functor is full. -/
instance basis_full (X : TopCat.{u}) : Functor.Full (basis X) := by
  constructor
  intro U V f
  refine ⟨homOfLE ?_, Subsingleton.elim _ _⟩
  intro x hx
  have h := f.le ((inclusion_isInducing X).mem_functorObj_iff U |>.mpr hx)
  exact ((inclusion_isInducing X).mem_functorObj_iff V).mp h

/-- The generic-point basis functor is faithful. -/
instance basis_faithful (X : TopCat.{u}) : Functor.Faithful (basis X) := by infer_instance

/-- The image of the generic-point basis functor is a basis of opens. -/
theorem basis_isBasis (X : TopCat.{u}) :
    Opens.IsBasis (Set.range (basis X).obj) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  rcases (isOpen_iff X).mp U.2 with he | ⟨V, hV, he⟩
  · have : x ∈ (∅ : Set (extension X)) := he ▸ hx
    exact this.elim
  · refine ⟨(basis X).obj ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩, ?_, ?_⟩
    · rw [mem_basis_obj_iff]
      change x ∈ Set.insert none (Option.some '' V)
      exact he ▸ hx
    · rw [basis_obj_eq_basicOpen]
      exact le_of_eq (Opens.ext he.symm)

/-- The generic-point basis functor is cover-dense for the opens topology upstairs. -/
instance basis_isCoverDense (X : TopCat.{u}) :
    (basis X).IsCoverDense (Opens.grothendieckTopology (extension X)) := by
  exact (TopCat.Opens.coverDense_iff_isBasis (basis X)).mpr (basis_isBasis X)

namespace Opens

/-- The textbook covering predicate on the opens of `X` induced by adjoining a generic point. -/
def covering (X : TopCat.{u}) {U : Opens X} (R : Presieve U) : Prop :=
  (∀ x ∈ U, ∃ (V : Opens X) (f : V ⟶ U), R f ∧ x ∈ V) ∧
    (U = ⊥ → ∃ (V : Opens X) (f : V ⟶ U), R f)

/-- The Grothendieck topology on `Opens X` induced by the generic-point basis. -/
noncomputable def topology (X : TopCat.{u}) : GrothendieckTopology (Opens X) :=
  (basis X).inducedTopology (Opens.grothendieckTopology (extension X))

/-- A generic-point covering family contains an arrow. -/
theorem covering_exists_arrow (X : TopCat.{u}) {U : Opens X} {R : Presieve U}
    (hR : covering X R) :
    ∃ (V : Opens X) (f : V ⟶ U), R f := by
  classical
  by_cases h : U = ⊥
  · exact hR.2 h
  · have hn : (U : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
      intro he
      exact h (Opens.ext he))
    obtain ⟨x, hx⟩ := hn
    obtain ⟨V, f, hf, _⟩ := hR.1 x hx
    exact ⟨V, f, hf⟩

/-- The explicit generic-point covering predicate presents the induced opens topology. -/
theorem covering_iff_mem_topology (X : TopCat.{u}) {U : Opens X} {R : Presieve U} :
    covering X R ↔ Sieve.generate R ∈ topology X U := by
  rw [topology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  have hpoint :
      (Sieve.generate R).functorPushforward (basis X) ∈
          Opens.grothendieckTopology (extension X) ((basis X).obj U) ↔
        ∀ x ∈ (basis X).obj U,
          ∃ (V : Opens X) (f : V ⟶ U), R f ∧ x ∈ (basis X).obj V := by
    constructor
    · intro h x hx
      obtain ⟨W, f, ⟨V, g, i, hg, _⟩, hxW⟩ := h x hx
      obtain ⟨V', j, k, hk, _⟩ := hg
      exact ⟨V', k, hk, ((basis X).map j).le (i.le hxW)⟩
    · intro h x hx
      obtain ⟨V, f, hf, hxV⟩ := h x hx
      refine ⟨(basis X).obj V, (basis X).map f, ?_, hxV⟩
      exact ⟨V, f, 𝟙 _, Sieve.le_generate R _ _ hf, by simp⟩
  rw [hpoint]
  constructor
  · intro h x hx
    cases x with
    | none =>
      obtain ⟨V, f, hf⟩ := covering_exists_arrow X h
      exact ⟨V, f, hf, (mem_basis_obj_iff X V).mpr (Set.mem_insert _ _)⟩
    | some x =>
      have hxU : x ∈ U :=
        ((inclusion_isInducing X).mem_functorObj_iff U).mp hx
      obtain ⟨V, f, hf, hxV⟩ := h.1 x hxU
      exact ⟨V, f, hf, ((inclusion_isInducing X).mem_functorObj_iff V).mpr hxV⟩
  · intro h
    constructor
    · intro x hx
      obtain ⟨V, f, hf, hxV⟩ := h (Option.some x)
        (((inclusion_isInducing X).mem_functorObj_iff U).mpr hx)
      exact ⟨V, f, hf, ((inclusion_isInducing X).mem_functorObj_iff V).mp hxV⟩
    · intro _
      obtain ⟨V, f, hf, _⟩ := h none ((mem_basis_obj_iff X U).mpr (Set.mem_insert _ _))
      exact ⟨V, f, hf⟩

/-- The identity family on the empty open is a generic-point covering. -/
theorem covering_bot_singleton (X : TopCat.{u}) :
    covering X (Presieve.singleton (𝟙 (⊥ : Opens X))) := by
  constructor
  · intro x hx
    exact hx.elim
  · intro _
    exact ⟨⊥, 𝟙 _, Presieve.singleton_self _⟩

/-- The comparison equivalence from generic-point opens to sheaves on the extension. -/
noncomputable def sheafEquiv (X : TopCat.{u}) (C : Type v) [Category.{w} C]
    [∀ U : (Opens (extension X))ᵒᵖ,
      Limits.HasLimitsOfShape (StructuredArrow U (basis X).op) C] :
    _root_.CategoryTheory.Sheaf (topology X) C ≌
      _root_.CategoryTheory.Sheaf (Opens.grothendieckTopology (extension X)) C :=
  (basis X).sheafInducedTopologyEquivOfIsCoverDense
    (Opens.grothendieckTopology (extension X)) C

/-- Type has the structured-arrow limits needed for generic-point sheaf comparison. -/
instance type_hasLimits (X : TopCat.{u}) :
    ∀ U : (Opens (extension X))ᵒᵖ,
      Limits.HasLimitsOfShape (StructuredArrow U (basis X).op) (Type (max u v)) :=
  fun _ ↦ inferInstance

/-- The Type-valued generic-point comparison without extra ambient limit arguments. -/
noncomputable def typeSheafEquiv (X : TopCat.{u}) :
    _root_.CategoryTheory.Sheaf (topology X) (Type (max u v)) ≌
      TopCat.Sheaf (Type (max u v)) (extension X) :=
  sheafEquiv X (Type (max u v))

end Opens

end TopCat.GenericPoint
