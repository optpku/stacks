module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Sections of subobjects of module sheaves

This file owns the sectionwise image submodule attached to a subobject of an
arbitrary sheaf of modules.  It is independent of commutativity, ideal sheaves,
and any geometric realization of the site.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.Subobject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}} {M : SheafOfModules.{z} R}

/-- The component of a module-sheaf subobject inclusion on an object of the site. -/
noncomputable abbrev inclusionApp
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ) :
    (I : SheafOfModules.{z} R).val.obj U ⟶ M.val.obj U :=
  (Hom.val I.arrow).app U

/-- The component of a subobject inclusion is injective on sections. -/
@[stacks 0GLY "injective section component"]
theorem inclusionApp_injective
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ) :
    Function.Injective (inclusionApp I U).hom := by
  exact (ModuleCat.mono_iff_injective ((evaluation R U).map I.arrow)).mp inferInstance

/-- The submodule of `M(U)` consisting of sections coming from the subobject `I`. -/
@[stacks 0GLY "module-subobject section image"]
noncomputable def sections
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ) :
    Submodule (R.obj.obj U) (M.val.obj U) :=
  LinearMap.range (inclusionApp I U).hom

/-- Sections of a module-sheaf subobject identify canonically with their image in the ambient
module of sections. -/
noncomputable def sectionsIso
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ) :
    (I : SheafOfModules.{z} R).val.obj U ≅
      ModuleCat.of (R.obj.obj U) (sections I U) :=
  (LinearEquiv.ofInjective (inclusionApp I U).hom
    (inclusionApp_injective I U)).toModuleIso

/-- The forward map of `sectionsIso` is the subobject inclusion with codomain restricted to its
section image. -/
@[simp, stacks 0GLY "section-image equivalence specification"]
theorem sectionsIso_hom_apply
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ)
    (s : (I : SheafOfModules.{z} R).val.obj U) :
    (sectionsIso I U).hom s =
      ⟨inclusionApp I U s, LinearMap.mem_range_self (inclusionApp I U).hom s⟩ := rfl

/-- The forward section equivalence reads as the original subobject inclusion after coercion. -/
@[simp, stacks 0GLY "section-image coercion bridge"]
theorem sectionsIso_hom_coe
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ)
    (s : (I : SheafOfModules.{z} R).val.obj U) :
    ((sectionsIso I U).hom s : M.val.obj U) = inclusionApp I U s := rfl

/-- Membership in `sections I U` is witnessed by a section of the subobject over `U`. -/
theorem mem_sections
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ) (x : M.val.obj U) :
    x ∈ sections I U ↔
      ∃ s : (I : SheafOfModules.{z} R).val.obj U, inclusionApp I U s = x := Iff.rfl

/-- Every section of a module-sheaf subobject maps into its section image submodule. -/
theorem inclusionApp_mem_sections
    (I : CategoryTheory.Subobject M) (U : Cᵒᵖ)
    (s : (I : SheafOfModules.{z} R).val.obj U) :
    inclusionApp I U s ∈ sections I U := LinearMap.mem_range_self _ s

/-- The section image over `U` lies in the inverse image of the section image over `V`. -/
theorem sections_le_comap
    (I : CategoryTheory.Subobject M) {U V : Cᵒᵖ} (f : U ⟶ V) :
    sections I U ≤ Submodule.comap (M.val.restrictₛₗ f) (sections I V) := by
  rintro x ⟨y, rfl⟩
  exact ⟨(I : SheafOfModules.{z} R).val.map f y,
    PresheafOfModules.naturality_apply I.arrow.val f y⟩

/-- Restricting a section belonging to a subobject section image preserves membership. -/
theorem map_mem_sections
    (I : CategoryTheory.Subobject M) {U V : Cᵒᵖ} (f : U ⟶ V)
    {x : M.val.obj U} (hx : x ∈ sections I U) :
    M.val.map f x ∈ sections I V := sections_le_comap I f hx

/-- Section image submodules are monotone in the module-sheaf subobject. -/
theorem sections_mono
    {I K : CategoryTheory.Subobject M} (h : I ≤ K) (U : Cᵒᵖ) :
    sections I U ≤ sections K U := by
  rintro x ⟨y, rfl⟩
  refine ⟨((CategoryTheory.Subobject.ofLE I K h).val.app U) y, ?_⟩
  change (((CategoryTheory.Subobject.ofLE I K h) ≫ K.arrow).val.app U) y = _
  rw [CategoryTheory.Subobject.ofLE_arrow]

/-- Taking the section image over a fixed object is a monotone operation on subobjects. -/
theorem sections_monotone (U : Cᵒᵖ) :
    Monotone (fun I : CategoryTheory.Subobject M ↦ sections I U) :=
  fun _ _ h ↦ sections_mono h U

/-- The underlying type-valued presheaf of a module sheaf is a sheaf on the same site. -/
theorem underlyingType_isSheaf (N : SheafOfModules.{z} R) :
    Presieve.IsSheaf J (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
  (isSheaf_iff_isSheaf_of_type J _).mp
    (Presheaf.isSheaf_comp_of_isSheaf J _ (CategoryTheory.forget AddCommGrpCat) N.isSheaf)

/-- The inverse of the section-image equivalence is an actual lift of its input. -/
@[simp]
theorem sectionsIso_inv_inclusion (I : CategoryTheory.Subobject M) (U : Cᵒᵖ)
    (x : sections I U) :
    inclusionApp I U ((sectionsIso I U).inv x) = x.val :=
  LinearEquiv.ofInjective_symm_apply _ _

/-- Membership in the section image of a module-sheaf subobject is local for a covering
sieve. The lifts glue in the subobject, and injectivity identifies their restrictions. -/
theorem mem_sections_of_cover (I : CategoryTheory.Subobject M) {U : C}
    (S : Sieve U) (hS : S ∈ J U) (x : M.val.obj (Opposite.op U))
    (hx : ∀ (V : C) (f : V ⟶ U), S f →
      M.val.map f.op x ∈ sections I (Opposite.op V)) :
    x ∈ sections I (Opposite.op U) := by
  let N := (I : SheafOfModules.{z} R)
  let t : Presieve.FamilyOfElements (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) S.arrows :=
    fun V f hf ↦ (sectionsIso I (Opposite.op V)).inv ⟨M.val.map f.op x, hx V f hf⟩
  have ht (V : C) (f : V ⟶ U) (hf : S f) :
      inclusionApp I (Opposite.op V) (t f hf) = M.val.map f.op x :=
    sectionsIso_inv_inclusion I _ _
  have hc : t.Compatible := by
    intro V₁ V₂ V₃ a b f g hf hg e
    apply inclusionApp_injective I (Opposite.op V₃)
    change inclusionApp I (Opposite.op V₃) (N.val.map a.op (t f hf)) =
      inclusionApp I (Opposite.op V₃) (N.val.map b.op (t g hg))
    rw [PresheafOfModules.naturality_apply I.arrow.val, ht V₁ f hf,
      PresheafOfModules.naturality_apply I.arrow.val, ht V₂ g hg,
      ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
      ← op_comp, ← op_comp, e]
  obtain ⟨y, hy, _⟩ := underlyingType_isSheaf N S hS t hc
  refine ⟨y, ?_⟩
  apply (underlyingType_isSheaf M S hS).isSeparatedFor.ext
  intro V f hf
  change M.val.map f.op (inclusionApp I (Opposite.op U) y) = M.val.map f.op x
  rw [← PresheafOfModules.naturality_apply I.arrow.val]
  exact (congrArg (inclusionApp I (Opposite.op V)) (hy f hf)).trans (ht V f hf)

/-- A restriction-stable family of submodules inside an existing module sheaf is a sheaf
when membership is local. This uses the canonical subsheaf criterion, without a module
sheafification existence assumption or a chosen sheaf model. -/
theorem submodule_isSheaf_of_local (N : M.val.Submodule)
    (hlocal : ∀ {U : C} (S : Sieve U), S ∈ J U →
      ∀ x : M.val.obj (Opposite.op U),
      (∀ (V : C) (f : V ⟶ U), S f → M.val.map f.op x ∈ N.obj (Opposite.op V)) →
      x ∈ N.obj (Opposite.op U)) :
    Presheaf.IsSheaf J N.toPresheafOfModules.presheaf := by
  let Q : Subfunctor (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    { obj U := (N.obj U : Set (M.val.obj U))
      map f := N.map f }
  have hQ : Presieve.IsSheaf J Q.toFunctor :=
    (Subfunctor.isSheaf_iff Q (underlyingType_isSheaf M)).mpr
      (fun U x hx ↦ hlocal (Q.sieveOfSection x) hx x (fun V f hf ↦ hf))
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget AddCommGrpCat)
    ((isSheaf_iff_isSheaf_of_type J _).mpr
      (Presieve.isSheaf_of_nat_equiv (P₁ := Q.toFunctor)
        (P₂ := N.toPresheafOfModules.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
        (fun {_} ↦ Equiv.refl _) (fun {_ _} _ _ ↦ rfl) hQ))



section SectionLifts

set_option backward.isDefEq.respectTransparency false in
/-- A specified lift of every section through a subobject inclusion is automatically
linear and natural when its composite is the given module-sheaf morphism. -/
noncomputable def homOfSectionLifts {N : SheafOfModules.{z} R}
    (G : CategoryTheory.Subobject M) (f : N ⟶ M)
    (t : ∀ U : Cᵒᵖ, N.val.obj U → (G : SheafOfModules.{z} R).val.obj U)
    (ht : ∀ U x, inclusionApp G U (t U x) = f.val.app U x) :
    N ⟶ (G : SheafOfModules.{z} R) where
  val :=
    { app U := ModuleCat.ofHom (X := N.val.obj U)
        (Y := (G : SheafOfModules.{z} R).val.obj U)
        { toFun := t U
          map_add' := fun x y ↦ by
            apply inclusionApp_injective G U
            simpa only [map_add, ht] using map_add (f.val.app U).hom x y
          map_smul' := fun r x ↦ by
            apply inclusionApp_injective G U
            simp only [map_smul, ht, RingHom.id_apply] }
      naturality {U V} a := by
        ext x
        apply inclusionApp_injective G V
        change inclusionApp G V (t V (N.val.map a x)) =
          inclusionApp G V ((G : SheafOfModules.{z} R).val.map a (t U x))
        have hG := (PresheafOfModules.naturality_apply G.arrow.val a (t U x)).symm
        change M.val.map a (inclusionApp G U (t U x)) =
          inclusionApp G V ((G : SheafOfModules.{z} R).val.map a (t U x)) at hG
        rw [ht] at hG
        rw [ht, ← hG]
        exact PresheafOfModules.naturality_apply f.val a x }

/-- The sectionwise lift has the specified composite with the subobject inclusion. -/
@[reassoc (attr := simp)]
theorem homOfSectionLifts_arrow {N : SheafOfModules.{z} R}
    (G : CategoryTheory.Subobject M) (f : N ⟶ M)
    (t : ∀ U : Cᵒᵖ, N.val.obj U → (G : SheafOfModules.{z} R).val.obj U)
    (ht : ∀ U x, inclusionApp G U (t U x) = f.val.app U x) :
    homOfSectionLifts G f t ht ≫ G.arrow = f := by
  ext U x
  exact ht U x

end SectionLifts


end SheafOfModules.Subobject
