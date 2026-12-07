module

public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import ReasLib.CategoryTheory.Sites.Cech.Zero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Refinement of matching families

This leaf supplies the refinement congruence API for mathlib's concrete
matching families and for the indexed-family zeroth Čech cohomology `cechH0`.
The latter retains the index maps and component morphisms of a refinement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe t w' w v u i j

namespace CategoryTheory.GrothendieckTopology.Meq

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type w} [Category.{w'} D]
variable {FD : D → D → Type*} {CD : D → Type t}
variable [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{t} D FD]

/-- Refining a matching family depends only on the source and target covers,
not on the selected refinement morphism. -/
theorem refine_eq
    {X : C} {P : Cᵒᵖ ⥤ D} {S T : J.Cover X}
    (x : Meq P T) (e e' : S ⟶ T) :
    x.refine e = x.refine e' := sorry

/-- Compatibility on pairwise pullbacks gives equal restrictions along any two
arrows into members of the family with the same composite to its target. -/
theorem cechH0_restrict_eq
    (K : Coverage C) (F : Cᵒᵖ ⥤ Type w)
    {L : Type j} {Y : L → C} {V : C}
    (ρ : ∀ l, Y l ⟶ V) (h𝒱 : Presieve.ofArrows Y ρ ∈ K V)
    [∀ l l', HasPullback (ρ l) (ρ l')]
    (s : cechH0 K F ρ h𝒱) {W : C} (l l' : L)
    (a : W ⟶ Y l) (b : W ⟶ Y l') (hab : a ≫ ρ l = b ≫ ρ l') :
    F.map a.op (s.1 l) = F.map b.op (s.1 l') := by
  have h := congrArg (fun z => F.map (pullback.lift a b hab).op z) (s.2 l l')
  simpa only [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp,
    pullback.lift_fst, pullback.lift_snd] using h

/-- The map on family-level zeroth Čech cohomology induced by a morphism of
covering families, with explicit index map and component morphisms. -/
def cechH0Pullback
    (K : Coverage C) (F : Cᵒᵖ ⥤ Type w)
    {I : Type i} {L : Type j} {X : I → C} {Y : L → C} {U V : C}
    (π : ∀ k, X k ⟶ U) (ρ : ∀ l, Y l ⟶ V)
    (h𝒰 : Presieve.ofArrows X π ∈ K U) (h𝒱 : Presieve.ofArrows Y ρ ∈ K V)
    [∀ k k', HasPullback (π k) (π k')]
    [∀ l l', HasPullback (ρ l) (ρ l')]
    (base : U ⟶ V) (α : I → L) (f : ∀ k, X k ⟶ Y (α k))
    (hf : ∀ k, f k ≫ ρ (α k) = π k ≫ base) :
    cechH0 K F ρ h𝒱 → cechH0 K F π h𝒰 := fun s =>
  ⟨fun k => F.map (f k).op (s.1 (α k)), fun k k' => by
    have h := cechH0_restrict_eq K F ρ h𝒱 s (α k) (α k')
      (pullback.fst (π k) (π k') ≫ f k)
      (pullback.snd (π k) (π k') ≫ f k') (by
        simp only [Category.assoc, hf]
        rw [← Category.assoc, pullback.condition, Category.assoc])
    simpa only [op_comp, F.map_comp, ConcreteCategory.comp_apply] using h⟩

/-- Two morphisms of covering families over the same base morphism induce the
same map on zeroth Čech cohomology (Stacks 00W7). The index maps and component
morphisms may differ; the equality uses compatibility of the sections. -/
theorem pullback_refine_eq
    (K : Coverage C) (F : Cᵒᵖ ⥤ Type w)
    {I : Type i} {L : Type j} {X : I → C} {Y : L → C} {U V : C}
    (π : ∀ k, X k ⟶ U) (ρ : ∀ l, Y l ⟶ V)
    (h𝒰 : Presieve.ofArrows X π ∈ K U) (h𝒱 : Presieve.ofArrows Y ρ ∈ K V)
    [∀ k k', HasPullback (π k) (π k')]
    [∀ l l', HasPullback (ρ l) (ρ l')]
    (base : U ⟶ V) (α β : I → L)
    (f : ∀ k, X k ⟶ Y (α k)) (g : ∀ k, X k ⟶ Y (β k))
    (hf : ∀ k, f k ≫ ρ (α k) = π k ≫ base)
    (hg : ∀ k, g k ≫ ρ (β k) = π k ≫ base) :
    cechH0Pullback K F π ρ h𝒰 h𝒱 base α f hf =
      cechH0Pullback K F π ρ h𝒰 h𝒱 base β g hg := by
  funext s
  apply Subtype.ext
  funext k
  exact cechH0_restrict_eq K F ρ h𝒱 s (α k) (β k) (f k) (g k)
    ((hf k).trans (hg k).symm)

/-- Matching families for two covers which refine each other are identified by
transport along the equality of covers induced by antisymmetry. -/
@[stacks 00W8]
def mutualRefinementEquiv
    {X : C} {P : Cᵒᵖ ⥤ D} {𝒰 𝒱 : J.Cover X}
    (hUV : 𝒰 ⟶ 𝒱) (hVU : 𝒱 ⟶ 𝒰) :
    Meq P 𝒰 ≃ Meq P 𝒱 :=
  Equiv.cast (congrArg (Meq P) (le_antisymm (leOfHom hUV) (leOfHom hVU)))

/-- `mutualRefinementEquiv` is the canonical `Equiv.cast` along the equality
of covers supplied by the two refinement morphisms. -/
theorem mutualRefinementEquiv_def
    {X : C} {P : Cᵒᵖ ⥤ D} {𝒰 𝒱 : J.Cover X}
    (hUV : 𝒰 ⟶ 𝒱) (hVU : 𝒱 ⟶ 𝒰) :
    mutualRefinementEquiv hUV hVU =
      Equiv.cast (congrArg (Meq P) (le_antisymm (leOfHom hUV) (leOfHom hVU))) := sorry

end CategoryTheory.GrothendieckTopology.Meq
