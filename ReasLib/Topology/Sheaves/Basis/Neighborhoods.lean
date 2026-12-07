module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.Topology.Sheaves.Basis.Basic

/-!
# Neighborhoods from a topological basis

This file compares neighborhoods drawn from a basis with the category of all open
neighborhoods of a point.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace

universe u

variable {X : TopCat.{u}}

/-- The full subcategory of basis opens containing the point `x`. -/
abbrev BasisOpenNhds (B : Set (Opens X)) (x : X) :=
  ObjectProperty.FullSubcategory fun U : BasisOpen B ↦ x ∈ U.1

/-- The inclusion of basis neighborhoods of `x` into the category of basis opens. -/
abbrev basisOpenNhdsInclusion (B : Set (Opens X)) (x : X) :
    BasisOpenNhds B x ⥤ BasisOpen B :=
  ObjectProperty.ι fun U : BasisOpen B ↦ x ∈ U.1

/-- The inclusion of basis neighborhoods of `x` into the category of all open neighborhoods of
`x`. -/
abbrev basisOpenNhdsToOpenNhds (B : Set (Opens X)) (x : X) :
    BasisOpenNhds B x ⥤ OpenNhds x where
  obj U := ⟨(basisOpenInclusion B).obj ((basisOpenNhdsInclusion B x).obj U), U.2⟩
  map {U V} i :=
    show ((basisOpenInclusion B).obj ((basisOpenNhdsInclusion B x).obj U)) ⟶
        ((basisOpenInclusion B).obj ((basisOpenNhdsInclusion B x).obj V)) from
      (basisOpenInclusion B).map ((basisOpenNhdsInclusion B x).map i)

/-- The two descriptions of the inclusion of basis neighborhoods into all open neighborhoods are
canonically naturally isomorphic. -/
public noncomputable def basisOpenNhdsInclusionIso (B : Set (Opens X)) (x : X) :
    (basisOpenNhdsInclusion B x).op ⋙ (basisOpenInclusion B).op ≅
      (basisOpenNhdsToOpenNhds B x).op ⋙ (OpenNhds.inclusion x).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)

/-- The opposite of the category of basis neighborhoods of `x` is filtered when `B` is a
topological basis. -/
theorem basisOpenNhds_isFiltered {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (x : X) :
    IsFiltered ((BasisOpenNhds B x)ᵒᵖ) := by
  haveI : IsCofiltered (BasisOpenNhds B x) := by
    refine
      { nonempty := ?_
        cone_objs := ?_
        cone_maps := ?_ }
    · intro U V
      obtain ⟨_, ⟨W, hWB, rfl⟩, hxW, hW⟩ :=
        hB.exists_subset_of_mem_open
          (show x ∈ (U.obj.obj ⊓ V.obj.obj : Opens X) from ⟨U.property, V.property⟩)
          (U.obj.obj ⊓ V.obj.obj).isOpen
      exact ⟨⟨⟨W, hWB⟩, hxW⟩,
        ⟨⟨homOfLE (le_trans hW inf_le_left)⟩⟩,
        ⟨⟨homOfLE (le_trans hW inf_le_right)⟩⟩, trivial⟩
    · intro U V f g
      refine ⟨U, 𝟙 U, ?_⟩
      apply ObjectProperty.hom_ext
      apply ObjectProperty.hom_ext
      exact Subsingleton.elim _ _
    · obtain ⟨_, ⟨V, hVB, rfl⟩, hxV, _⟩ :=
        hB.exists_subset_of_mem_open (show x ∈ (⊤ : Opens X) from trivial) isOpen_univ
      exact ⟨⟨⟨V, hVB⟩, hxV⟩⟩
  infer_instance

/-- Basis neighborhoods containing `x` are final among all neighborhoods of `x` when `B` is a
topological basis. -/
theorem basisOpenNhdsToOpenNhds_final {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (x : X) :
    Functor.Final (basisOpenNhdsToOpenNhds B x).op := by
  letI := basisOpenNhds_isFiltered hB x
  apply Functor.final_of_exists_of_isFiltered
  · intro U
    obtain ⟨_, ⟨V, hVB, rfl⟩, hxV, hVU⟩ :=
      hB.exists_subset_of_mem_open U.unop.property U.unop.val.isOpen
    exact ⟨op ⟨⟨V, hVB⟩, hxV⟩, ⟨(show
      (basisOpenNhdsToOpenNhds B x).obj ⟨⟨V, hVB⟩, hxV⟩ ⟶ U.unop from
        homOfLE hVU).op⟩⟩
  · intro U V f g
    exact ⟨V, 𝟙 V, Subsingleton.elim _ _⟩
