module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.Topology.Sheaves.Ring.Definition

/-!
# Supports of additive and ring sheaves

This module owns the support constructions that use only a topological space and a sheaf of
additive groups or rings. Module-sheaf and ringed-space specializations live in their respective
algebraic support modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe u

section AbelianSheaf

variable {X : TopCat.{u}} {U : Opens X}

/-- The support of a local section of an abelian sheaf: points where the germ is nonzero. -/
@[stacks 01AU "local-section support, additive core"]
def abelianSheafSectionSupport (ℱ : X.Sheaf AddCommGrpCat.{u}) (s : ℱ.presheaf.obj (op U)) :
    Set U :=
  { x | ℱ.presheaf.germ U x.1 x.2 s ≠ 0 }

/-- Membership in a local section's support is nonvanishing of its germ. -/
@[simp]
theorem mem_abelianSheafSectionSupport_iff
    (ℱ : X.Sheaf AddCommGrpCat.{u}) (s : ℱ.presheaf.obj (op U)) (x : U) :
    x ∈ abelianSheafSectionSupport ℱ s ↔ ℱ.presheaf.germ U x.1 x.2 s ≠ 0 := Iff.rfl

/-- The support of a local section of an additive sheaf is closed in its domain. -/
@[stacks 01AU "(1), additive core"]
theorem isClosed_abelianSheafSectionSupport
    (ℱ : X.Sheaf AddCommGrpCat.{u}) (s : ℱ.presheaf.obj (op U)) :
    IsClosed (abelianSheafSectionSupport ℱ s) := by
  classical
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have hx0 : ℱ.presheaf.germ U x.1 x.2 s = 0 := by
    simpa [abelianSheafSectionSupport] using hx
  obtain ⟨W, hxW, iU, iU', he⟩ :=
    ℱ.presheaf.germ_eq x.1 x.2 x.2 s 0 (by simpa using hx0)
  refine ⟨Subtype.val ⁻¹' (W : Set X), ?_,
    W.isOpen.preimage continuous_subtype_val, hxW⟩
  intro y hy
  change ¬ ℱ.presheaf.germ U y.1 y.2 s ≠ 0
  apply not_not.mpr
  rw [← ℱ.presheaf.germ_res_apply iU y.1 hy s, he]
  simp

/-- The support of a sum of local sections lies in the union of their supports. -/
@[stacks 01AU "(3), additive core"]
theorem abelianSheafSectionSupport_add_subset
    (ℱ : X.Sheaf AddCommGrpCat.{u}) (s t : ℱ.presheaf.obj (op U)) :
    abelianSheafSectionSupport ℱ (s + t) ⊆
      abelianSheafSectionSupport ℱ s ∪ abelianSheafSectionSupport ℱ t := by
  classical
  intro x hx
  by_contra h
  have hs : ℱ.presheaf.germ U x.1 x.2 s = 0 := by
    simpa [abelianSheafSectionSupport] using (not_or.mp h).1
  have ht : ℱ.presheaf.germ U x.1 x.2 t = 0 := by
    simpa [abelianSheafSectionSupport] using (not_or.mp h).2
  exact hx (by change ℱ.presheaf.germ U x.1 x.2 (s + t) = 0; simp [hs, ht])

/-- A morphism of additive sheaves cannot enlarge the support of a local section. -/
@[stacks 01AU "(5), additive core"]
theorem abelianSheafSectionSupport_map_subset
    {ℱ 𝒢 : X.Sheaf AddCommGrpCat.{u}} (φ : ℱ ⟶ 𝒢)
    (s : ℱ.presheaf.obj (op U)) :
    abelianSheafSectionSupport 𝒢 (φ.hom.app (op U) s) ⊆
      abelianSheafSectionSupport ℱ s := by
  intro x hx hs
  apply hx
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply U x.1 x.2 φ.hom s, hs]
  exact map_zero (((TopCat.Presheaf.stalkFunctor AddCommGrpCat x.1).map φ.hom).hom)

/-- The ambient support of a global section of an abelian sheaf: the points where its germ is
nonzero. -/
@[stacks 01AT "additive global-section support"]
def abelianSheafGlobalSectionSupport
    (ℱ : X.Sheaf AddCommGrpCat.{u}) (s : ℱ.presheaf.obj (op (⊤ : Opens X))) : Set X :=
  {x | ℱ.presheaf.Γgerm x s ≠ 0}

/-- Membership in the ambient support of a global section is nonvanishing of its germ. -/
@[simp]
theorem mem_abelianSheafGlobalSectionSupport_iff
    (ℱ : X.Sheaf AddCommGrpCat.{u}) (s : ℱ.presheaf.obj (op (⊤ : Opens X))) (x : X) :
    x ∈ abelianSheafGlobalSectionSupport ℱ s ↔ ℱ.presheaf.Γgerm x s ≠ 0 := Iff.rfl

/-- A global section restricts to zero on every open disjoint from its ambient support. -/
theorem restrict_eq_zero_of_disjoint_abelianSheafGlobalSectionSupport
    (ℱ : X.Sheaf AddCommGrpCat.{u}) (s : ℱ.presheaf.obj (op (⊤ : Opens X)))
    (U : Opens X) (h : Disjoint (abelianSheafGlobalSectionSupport ℱ s) (U : Set X)) :
    ℱ.presheaf.map (homOfLE (le_top : U ≤ (⊤ : Opens X))).op s = 0 := by
  classical
  apply TopCat.Presheaf.section_ext ℱ U
  intro x hx
  rw [ℱ.presheaf.germ_res_apply]
  have hz : ℱ.presheaf.Γgerm x s = 0 := by
    by_contra hn
    exact Set.disjoint_left.mp h hn hx
  simpa [TopCat.Presheaf.Γgerm] using hz

/-- The support of an abelian sheaf: points where the stalk is nonzero. -/
@[stacks 01AT "additive core"]
def abelianSheafSupport (ℱ : X.Sheaf AddCommGrpCat.{u}) : Set X :=
  { x | ¬ IsZero (ℱ.presheaf.stalk x) }

/-- Membership in an abelian sheaf's support is nontriviality of its stalk. -/
@[simp]
theorem mem_abelianSheafSupport_iff (ℱ : X.Sheaf AddCommGrpCat.{u}) (x : X) :
    x ∈ abelianSheafSupport ℱ ↔ ¬ IsZero (ℱ.presheaf.stalk x) := Iff.rfl

/-- The support of an additive sheaf is the union of the ambient images of the supports of all
local sections. -/
@[stacks 01AU "(4), additive core"]
theorem abelianSheafSupport_eq_iUnion_sectionSupport
    (ℱ : X.Sheaf AddCommGrpCat.{u}) :
    abelianSheafSupport ℱ =
      ⋃ (U : Opens X) (s : ℱ.presheaf.obj (op U)),
        Subtype.val '' abelianSheafSectionSupport ℱ s := by
  classical
  ext x
  constructor
  · intro hx
    have hn : ¬ Subsingleton (ℱ.presheaf.stalk x) := by
      simpa [abelianSheafSupport, AddCommGrpCat.isZero_iff_subsingleton] using hx
    have he : ∃ t : ℱ.presheaf.stalk x, t ≠ 0 := by
      by_contra h
      apply hn
      exact ⟨fun a b => (not_not.mp (not_exists.mp h a)).trans
        (not_not.mp (not_exists.mp h b)).symm⟩
    obtain ⟨t, ht⟩ := he
    obtain ⟨U, hxU, s, hs⟩ := ℱ.presheaf.exists_germ_eq t
    exact Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr
      ⟨s, ⟨⟨x, hxU⟩, by simpa [abelianSheafSectionSupport, hs], rfl⟩⟩⟩
  · intro hx
    obtain ⟨U, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s, y, hy, he⟩ := Set.mem_iUnion.mp hx
    subst x
    intro hz
    letI := AddCommGrpCat.subsingleton_of_isZero hz
    exact hy (Subsingleton.elim _ _)

end AbelianSheaf

namespace TopCat.Sheaf

variable {X : TopCat.{u}}

/-- Support of a local section of a sheaf of rings, computed in the underlying additive sheaf. -/
@[stacks 01AU "(2), ring-sheaf section support"]
abbrev ringSectionSupport {U : Opens X} {ℱ : X.Sheaf RingCat.{u}}
    (s : ℱ.presheaf.obj (op U)) : Set U :=
  abelianSheafSectionSupport
    ((sheafCompose (Opens.grothendieckTopology X)
      (forget₂ RingCat AddCommGrpCat)).obj ℱ) s

/-- Membership in the support of a local ring section is nonvanishing of its germ. -/
@[simp]
theorem mem_ringSectionSupport_iff
    {U : Opens X} {ℱ : X.Sheaf RingCat.{u}}
    (s : ℱ.presheaf.obj (op U)) (x : U) :
    x ∈ ringSectionSupport s ↔ ℱ.presheaf.germ U x.1 x.2 s ≠ 0 := by
  let A : X.Sheaf AddCommGrpCat.{u} := ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ RingCat AddCommGrpCat)).obj ℱ)
  change A.presheaf.germ U x.1 x.2 s ≠ 0 ↔ _
  constructor
  · intro h hn
    obtain ⟨W, hxW, iU, iU', he⟩ :=
      ℱ.presheaf.germ_eq x.1 x.2 x.2 s 0 (by simpa using hn)
    apply h
    rw [← A.presheaf.germ_res_apply iU x.1 hxW s]
    have hz : A.presheaf.map iU.op s = 0 := by
      change ℱ.presheaf.map iU.op s = 0
      simpa using he
    rw [hz]
    simp
  · intro h hn
    obtain ⟨W, hxW, iU, iU', he⟩ :=
      A.presheaf.germ_eq x.1 x.2 x.2 s 0 (by simpa using hn)
    apply h
    rw [← ℱ.presheaf.germ_res_apply iU x.1 hxW s]
    have hz : ℱ.presheaf.map iU.op s = 0 := by
      change ℱ.presheaf.map iU.op s = ℱ.presheaf.map iU'.op 0 at he
      simpa using he
    rw [hz]
    simp

/-- Support of a sheaf of rings: the support of its underlying additive sheaf. -/
abbrev ringSheafSupport (ℱ : X.Sheaf RingCat.{u}) : Set X :=
  abelianSheafSupport
    ((sheafCompose (Opens.grothendieckTopology X) (forget₂ RingCat AddCommGrpCat)).obj ℱ)

/-- A point belongs to the support of a ring sheaf exactly when the germ of its global unit is
nonzero. -/
@[stacks 01AV "ring-sheaf support membership"]
theorem mem_ringSheafSupport_iff_one_germ_ne_zero
    (ℱ : X.Sheaf RingCat.{u}) (x : X) :
    x ∈ ringSheafSupport ℱ ↔
      ℱ.presheaf.Γgerm x (1 : ℱ.presheaf.obj (op ⊤)) ≠ 0 := by
  let A : X.Sheaf AddCommGrpCat.{u} := ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ RingCat AddCommGrpCat)).obj ℱ)
  constructor
  · intro hx hz
    change x ∈ abelianSheafSupport A at hx
    rw [abelianSheafSupport_eq_iUnion_sectionSupport] at hx
    obtain ⟨U, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨s, y, hy, he⟩ := Set.mem_iUnion.mp hx
    subst x
    have hn := (mem_ringSectionSupport_iff (ℱ := ℱ) s y).mp hy
    have h10 : (1 : ℱ.presheaf.stalk y.1) = 0 := by simpa using hz
    letI : Subsingleton (ℱ.presheaf.stalk y.1) := subsingleton_of_zero_eq_one h10.symm
    exact hn (Subsingleton.elim _ _)
  · intro hn hz
    change IsZero (A.presheaf.stalk x) at hz
    letI := AddCommGrpCat.subsingleton_of_isZero hz
    have ha : A.presheaf.germ ⊤ x True.intro (1 : ℱ.presheaf.obj (op ⊤)) = 0 :=
      Subsingleton.elim _ _
    exact ((mem_ringSectionSupport_iff (ℱ := ℱ) (1 : ℱ.presheaf.obj (op ⊤))
      (⟨x, True.intro⟩ : (⊤ : Opens X))).mpr hn) ha

/-- The support of a sheaf of rings on a topological space is closed. -/
@[stacks 01AV]
theorem isClosed_ringSheafSupport
    (ℱ : X.Sheaf RingCat.{u}) :
    IsClosed (ringSheafSupport ℱ) := by
  let A : X.Sheaf AddCommGrpCat.{u} := ((sheafCompose (Opens.grothendieckTopology X)
    (forget₂ RingCat AddCommGrpCat)).obj ℱ)
  have he : ringSheafSupport ℱ =
      (fun x : X => (⟨x, True.intro⟩ : (⊤ : Opens X))) ⁻¹'
        abelianSheafSectionSupport A (1 : ℱ.presheaf.obj (op ⊤)) := by
    ext x
    exact (mem_ringSheafSupport_iff_one_germ_ne_zero ℱ x).trans
      (mem_ringSectionSupport_iff (ℱ := ℱ) (1 : ℱ.presheaf.obj (op ⊤))
        (⟨x, True.intro⟩ : (⊤ : Opens X))).symm
  rw [he]
  exact (isClosed_abelianSheafSectionSupport A _).preimage
    (continuous_id.subtype_mk _)

end TopCat.Sheaf
