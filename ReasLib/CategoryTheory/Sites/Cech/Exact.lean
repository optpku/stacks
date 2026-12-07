module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Sites.Cech.Additive
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct.Presheaf.Cech.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of Cech complexes

Restriction to a slice is exact without additive hypotheses.  For an Abelian
coefficient category, the Cech-complex functor is left exact as soon as the
required products exist; exactness of those products is needed only for the
right exact and exact declarations.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe a w vA uA v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Restriction of presheaves to a slice is exact because it is precomposition with the slice
forgetful functor. -/
@[stacks 03AP "exact restriction of presheaves to a slice"]
theorem restrictPresheafToOver_exact
    {A : Type uA} [Category.{vA} A] (U : C) :
    exactFunctor (Cᵒᵖ ⥤ A) ((Over U)ᵒᵖ ⥤ A) (restrictPresheafToOver U) := sorry

namespace Cech

variable {A : Type uA} [Category.{vA} A]
variable (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)
variable [HasProducts.{w} A]

section LeftExact

variable [Preadditive A] [HasFiniteLimits A]

/-- The Cech-complex functor is left exact whenever its required products exist. -/
@[stacks 03AQ "left exactness of the Cech-complex functor"]
theorem complexFunctor_leftExact :
    leftExactFunctor (Cᵒᵖ ⥤ A) (CochainComplex A ℕ)
      (cechComplexOnPresheaves U family) := sorry

/-- The Cech-complex functor bundled with its left exactness property. -/
@[stacks 03AQ "bundled left exact Cech-complex functor"]
noncomputable def complexLeftExactFunctor :
    LeftExactFunctor (Cᵒᵖ ⥤ A) (CochainComplex A ℕ) :=
  ⟨cechComplexOnPresheaves U family, complexFunctor_leftExact U family⟩

end LeftExact

section Exact

variable [Abelian A] [AB4StarOfSize.{w} A]

/-- The Cech-complex functor is right exact when its required products are exact. -/
@[stacks 03AQ "right exactness of the Cech-complex functor"]
theorem complexFunctor_rightExact :
    rightExactFunctor (Cᵒᵖ ⥤ A) (CochainComplex A ℕ)
      (cechComplexOnPresheaves U family) := sorry

/-- The Cech-complex functor bundled with its right exactness property. -/
@[stacks 03AQ "bundled right exact Cech-complex functor"]
noncomputable def complexRightExactFunctor :
    RightExactFunctor (Cᵒᵖ ⥤ A) (CochainComplex A ℕ) :=
  ⟨cechComplexOnPresheaves U family, complexFunctor_rightExact U family⟩

/-- The Cech-complex functor associated to a family in `Over U` is exact for presheaves valued in
`A` when its required products are exact. -/
@[stacks 03AQ]
theorem complexFunctor_exact :
    exactFunctor (Cᵒᵖ ⥤ A) (CochainComplex A ℕ)
      (cechComplexOnPresheaves U family) := sorry

/-- The Cech-complex functor bundled with its exactness property. -/
@[stacks 03AQ "bundled exact Cech-complex functor"]
noncomputable def complexExactFunctor :
    ExactFunctor (Cᵒᵖ ⥤ A) (CochainComplex A ℕ) :=
  ⟨cechComplexOnPresheaves U family, complexFunctor_exact U family⟩

/-- A short exact sequence of presheaves induces a short exact sequence of Cech complexes. -/
@[stacks 03AQ "short exact sequences of Cech complexes"]
theorem map_shortExact {S : ShortComplex (Cᵒᵖ ⥤ A)}
    (hS : S.ShortExact) :
    (S.map (cechComplexOnPresheaves U family)).ShortExact := by
  haveI : PreservesFiniteLimits (cechComplexOnPresheaves (A := A) U family) :=
    (complexFunctor_exact U family).1
  haveI : PreservesFiniteColimits (cechComplexOnPresheaves (A := A) U family) :=
    (complexFunctor_exact U family).2
  exact hS.map_of_exact _

end Exact

end Cech

namespace Cech.FixedTarget

open CategoryTheory.Limits
open Opposite

variable {U : C} {ι : Type w}
variable (family : ι → Over U)
variable [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]

/-- The fixed-target Cech cochain functor on additive presheaves, with no global finite-product
assumption on `Over U`. -/
abbrev cochainFunctor :
    (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤ CochainComplex AddCommGrpCat.{max u v} ℕ :=
  restrictPresheafToOver U ⋙
    FormalCoproduct.cochainComplexFunctor (A := AddCommGrpCat.{max u v}) (familyCech family)

/-- The actual coefficient maps of the selected Čech complex send zero to zero. -/
instance cochainFunctor_preservesZeroMorphisms :
    (cochainFunctor family).PreservesZeroMorphisms where
  map_zero {F G} := by
    ext n : 1
    apply Pi.hom_ext
    intro i
    change Limits.Pi.map (fun i : (familyPower family n).I ↦
      (0 : F ⟶ G).app (op ((familyPower family n).obj i).left)) ≫
        Pi.π (fun i : (familyPower family n).I ↦
          G.obj (op ((familyPower family n).obj i).left)) i =
      0 ≫ Pi.π (fun i : (familyPower family n).I ↦
        G.obj (op ((familyPower family n).obj i).left)) i
    rw [Limits.Pi.map_π]
    simp

/-- Additivity follows from the actual component maps of the selected complex. -/
theorem cochainFunctor_additive_certificate : (cochainFunctor family).Additive where
  map_add := by
    intro F G f g
    ext n : 1
    apply Pi.hom_ext
    intro i
    let P := fun i : (familyPower family n).I ↦ G.obj (op ((familyPower family n).obj i).left)
    change Limits.Pi.map (fun i : (familyPower family n).I ↦
      (f + g).app (op ((familyPower family n).obj i).left)) ≫ Pi.π P i =
        (Limits.Pi.map (fun i : (familyPower family n).I ↦
          f.app (op ((familyPower family n).obj i).left)) +
        Limits.Pi.map (fun i : (familyPower family n).I ↦
          g.app (op ((familyPower family n).obj i).left))) ≫ Pi.π P i
    rw [Limits.Pi.map_π, Preadditive.add_comp, Limits.Pi.map_π, Limits.Pi.map_π]
    exact Preadditive.comp_add _ _ _
      (Pi.π (fun j : (familyPower family n).I ↦
        F.obj (op ((familyPower family n).obj j).left)) i)
      (f.app (op ((familyPower family n).obj i).left))
      (g.app (op ((familyPower family n).obj i).left))

/-- Assemble a tuple in the chosen product by its universal property, using maps from ℤ.
This also works when the given product has a larger indexing universe. -/
def productElement {I : Type w} (P : I → AddCommGrpCat.{a}) [HasProduct P]
    (x : ∀ i, P i) : (∏ᶜ P : AddCommGrpCat.{a}) :=
  (Pi.lift (fun i ↦ AddCommGrpCat.ofHom
    { toFun := fun z : ULift.{a} ℤ ↦ z.down • x i
      map_zero' := by simp
      map_add' := by
        intro z z'
        exact add_zsmul (x i) z.down z'.down })) (ULift.up 1)

omit [HasProducts.{w} AddCommGrpCat.{max u v}] in
@[simp]
private theorem productElement_π {I : Type w} (P : I → AddCommGrpCat.{a})
    [HasProduct P] (x : ∀ i, P i) (i : I) : Pi.π P i (productElement P x) = x i := by
  rw [productElement, ← ConcreteCategory.comp_apply, Pi.lift_π]
  exact one_zsmul (x i)

/-- Exactness in one Čech degree only uses exactness at its selected intersections. -/
theorem cochainFunctor_degree_exact
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})) (n : ℕ)
    (hS : ∀ i : (familyPower family n).I,
      (S.map ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj
        (op ((familyPower family n).obj i).left))).Exact) :
    ((S.map (cochainFunctor family)).map
      (HomologicalComplex.eval AddCommGrpCat.{max u v} (ComplexShape.up ℕ) n)).Exact := by
  let P₁ := fun i : (familyPower family n).I ↦
    S.X₁.obj (op ((familyPower family n).obj i).left)
  let P₂ := fun i : (familyPower family n).I ↦
    S.X₂.obj (op ((familyPower family n).obj i).left)
  let P₃ := fun i : (familyPower family n).I ↦
    S.X₃.obj (op ((familyPower family n).obj i).left)
  let f := fun i : (familyPower family n).I ↦
    S.f.app (op ((familyPower family n).obj i).left)
  let g := fun i : (familyPower family n).I ↦
    S.g.app (op ((familyPower family n).obj i).left)
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  change Limits.Pi.map g x = 0 at hx
  have hpre : ∀ i, ∃ y : P₁ i, f i y = Pi.π P₂ i x := by
    intro i
    have hi := congrArg (fun z ↦ Pi.π P₃ i z) hx
    change (Limits.Pi.map g ≫ Pi.π P₃ i) x = Pi.π P₃ i 0 at hi
    rw [Limits.Pi.map_π] at hi
    have hzero : g i (Pi.π P₂ i x) = 0 := by
      simpa only [ConcreteCategory.comp_apply, map_zero] using hi
    exact (ShortComplex.ab_exact_iff _).1 (hS i) _ hzero
  choose y hy using hpre
  refine ⟨productElement P₁ y, ?_⟩
  apply Concrete.limit_ext (Discrete.functor P₂)
  intro ⟨i⟩
  change (Limits.Pi.map f ≫ Pi.π P₂ i) (productElement P₁ y) = Pi.π P₂ i x
  rw [Limits.Pi.map_π]
  change f i (Pi.π P₁ i (productElement P₁ y)) = Pi.π P₂ i x
  rw [productElement_π]
  exact hy i

/-- A componentwise monomorphism remains monic in each selected Čech degree. -/
theorem cochainFunctor_degree_mono {F G : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}}
    (f : F ⟶ G) (n : ℕ)
    (hf : ∀ i : (familyPower family n).I,
      Mono (f.app (op ((familyPower family n).obj i).left))) :
    Mono (((cochainFunctor family).map f).f n) := by
  let P₁ := fun i : (familyPower family n).I ↦ F.obj (op ((familyPower family n).obj i).left)
  let P₂ := fun i : (familyPower family n).I ↦ G.obj (op ((familyPower family n).obj i).left)
  let g := fun i : (familyPower family n).I ↦ f.app (op ((familyPower family n).obj i).left)
  change Mono (Limits.Pi.map g)
  rw [AddCommGrpCat.mono_iff_injective]
  intro x y hxy
  apply Concrete.limit_ext (Discrete.functor P₁)
  intro ⟨i⟩
  apply (AddCommGrpCat.mono_iff_injective _).1 (hf i)
  have hi := congrArg (fun z ↦ Pi.π P₂ i z) hxy
  change (Limits.Pi.map g ≫ Pi.π P₂ i) x = (Limits.Pi.map g ≫ Pi.π P₂ i) y at hi
  rw [Limits.Pi.map_π] at hi
  exact hi

/-- A sequence need only be short exact at the actual selected intersections to induce a short
exact sequence of Čech complexes. It need not be short exact as a presheaf sequence. -/
theorem cochainFunctor_shortExact_of_intersections
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}))
    (hS : ∀ n : ℕ, ∀ i : (familyPower family n).I,
      (S.map ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj
        (op ((familyPower family n).obj i).left))).ShortExact) :
    (S.map (cochainFunctor family)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have he := cochainFunctor_degree_exact family S n (fun i ↦ (hS n i).exact)
  have hm := cochainFunctor_degree_mono family S.f n (fun i ↦ (hS n i).mono_f)
  refine { exact := he, mono_f := hm, epi_g := ?_ }
  let P₂ := fun i : (familyPower family n).I ↦
    S.X₂.obj (op ((familyPower family n).obj i).left)
  let P₃ := fun i : (familyPower family n).I ↦
    S.X₃.obj (op ((familyPower family n).obj i).left)
  let g := fun i : (familyPower family n).I ↦
    S.g.app (op ((familyPower family n).obj i).left)
  change Epi (Limits.Pi.map g)
  rw [AddCommGrpCat.epi_iff_surjective]
  intro x
  have hpre : ∀ i, ∃ y : P₂ i, g i y = Pi.π P₃ i x := by
    intro i
    exact (hS n i).ab_surjective_g (Pi.π P₃ i x)
  choose y hy using hpre
  refine ⟨productElement P₂ y, ?_⟩
  apply Concrete.limit_ext (Discrete.functor P₃)
  intro ⟨i⟩
  change (Limits.Pi.map g ≫ Pi.π P₃ i) (productElement P₂ y) = Pi.π P₃ i x
  rw [Limits.Pi.map_π]
  change g i (Pi.π P₂ i (productElement P₂ y)) = Pi.π P₃ i x
  rw [productElement_π]
  exact hy i

/-- The actual degree-zero cochain obtained by restricting sections on original cover members
onto their selected singleton intersections. -/
def zeroCochainOfSections (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v})
    (x : ∀ i : ι, F.obj (op (family i).left)) : ((cochainFunctor family).obj F).X 0 :=
  productElement (fun i : (familyPower family 0).I ↦
    F.obj (op ((familyPower family 0).obj i).left))
    (fun i ↦ F.map (((familyPowerProjection family 0 (0 : Fin 1)).φ i).left.op) (x (i 0)))

@[simp]
theorem zeroCochainOfSections_π (F : Cᵒᵖ ⥤ AddCommGrpCat.{max u v})
    (x : ∀ i : ι, F.obj (op (family i).left)) (i : (familyPower family 0).I) :
    Pi.π (fun i : (familyPower family 0).I ↦ F.obj (op ((familyPower family 0).obj i).left)) i
      (zeroCochainOfSections family F x) =
      F.map (((familyPowerProjection family 0 (0 : Fin 1)).φ i).left.op) (x (i 0)) :=
  productElement_π _ _ _

/-- When the slice has finite products, the selected-family cochain functor agrees with
the original public Čech-complex functor, including its actual selected intersections. -/
theorem cochainFunctor_eq_cechComplexOnPresheaves [HasFiniteProducts (Over U)] :
    cochainFunctor family =
      cechComplexOnPresheaves (A := AddCommGrpCat.{max u v}) U family := by
  rfl

/-- The fixed-target Cech cochain functor is exact in its additive presheaf coefficient. -/
@[stacks 03AQ "exact fixed-target Cech cochain functor"]
theorem cochainFunctor_exact :
    exactFunctor (Cᵒᵖ ⥤ AddCommGrpCat.{max u v})
      (CochainComplex AddCommGrpCat.{max u v} ℕ) (cochainFunctor family) := by
  letI : (cochainFunctor family).Additive := cochainFunctor_additive_certificate family
  letI : (cochainFunctor family).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ (fun S hS ↦ by
      apply HomologicalComplex.exact_of_degreewise_exact
      intro n
      apply cochainFunctor_degree_exact
      intro i
      exact hS.map ((evaluation Cᵒᵖ AddCommGrpCat.{max u v}).obj
        (op ((familyPower family n).obj i).left)))
  exact ⟨Functor.preservesFiniteLimits_of_preservesHomology _,
    Functor.preservesFiniteColimits_of_preservesHomology _⟩

-- This local instance is derived from the existing exactness theorem. The public
-- additive instance remains owned by `Cech.DeltaFunctor`.
local instance cochainFunctor_additive_local : (cochainFunctor family).Additive :=
  exactFunctor_le_additiveFunctor _ _ _ (cochainFunctor_exact family)

/-- On coefficients, the degreewise Cech map is the product of the component maps at the
actual selected intersections. -/
theorem cochainFunctor_map_f {F G : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}}
    (f : F ⟶ G) (n : ℕ) :
    ((cochainFunctor family).map f).f n =
      Limits.Pi.map (fun i : (familyPower family n).I ↦
        f.app (Opposite.op ((familyPower family n).obj i).left)) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A short exact sequence of sheaves gives a short exact sequence of selected-family Cech
complexes provided the right map is surjective on every selected intersection. Sheaf epimorphy
alone is not objectwise surjectivity. -/
theorem map_sheaf_shortExact
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max u v}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})} (hS : S.ShortExact)
    (hsurj : ∀ n (i : (familyPower family n).I), Function.Surjective
      (S.g.hom.app (Opposite.op ((familyPower family n).obj i).left))) :
    (S.map (sheafToPresheaf J AddCommGrpCat.{max u v} ⋙ cochainFunctor family)).ShortExact := by
  let K := sheafToPresheaf J AddCommGrpCat.{max u v} ⋙ cochainFunctor family
  haveI : PreservesFiniteLimits (cochainFunctor family) := (cochainFunctor_exact family).1
  haveI : PreservesFiniteLimits K := inferInstance
  have hleft := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono K).1
    inferInstance S hS
  refine { exact := hleft.1, mono_f := hleft.2, epi_g := ?_ }
  apply HomologicalComplex.epi_of_epi_f
  intro n
  change Epi (((cochainFunctor family).map S.g.hom).f n)
  change Epi (Limits.Pi.map (fun i : (familyPower family n).I ↦
    S.g.hom.app (Opposite.op ((familyPower family n).obj i).left)))
  rw [AddCommGrpCat.epi_iff_surjective]
  change Function.Surjective (Limits.Pi.map (fun i : (familyPower family n).I ↦
    S.g.hom.app (Opposite.op ((familyPower family n).obj i).left)))
  intro x
  let A₃ (i : (familyPower family n).I) : AddCommGrpCat.{max u v} :=
    S.X₃.obj.obj (Opposite.op ((familyPower family n).obj i).left)
  choose t ht using fun i ↦ hsurj n i ((Pi.π A₃ i).hom x)
  -- Use the universal property with the free cyclic group, rather than identifying
  -- a potentially large-index categorical product with a product of underlying types.
  let point {A : AddCommGrpCat.{max u v}} (a : A) :
      AddCommGrpCat.of (ULift.{max u v} ℤ) ⟶ A :=
    AddCommGrpCat.ofHom
      { toFun := fun z ↦ z.down • a
        map_zero' := zero_zsmul a
        map_add' := fun _ _ ↦ add_zsmul _ _ _ }
  let l := Pi.lift (fun i : (familyPower family n).I ↦
    point (A := S.X₂.obj.obj (Opposite.op ((familyPower family n).obj i).left)) (t i))
  have hl : l ≫ Limits.Pi.map (fun i : (familyPower family n).I ↦
      S.g.hom.app (Opposite.op ((familyPower family n).obj i).left)) = point x := by
    apply Limits.Pi.hom_ext
    intro i
    dsimp only [l]
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Pi.lift_π]
    apply AddCommGrpCat.ext
    intro z
    change S.g.hom.app _ (z.down • t i) = (Pi.π A₃ i).hom (z.down • x)
    simp only [map_zsmul, ht]
  refine ⟨l (ULift.up (1 : ℤ)), ?_⟩
  have h := ConcreteCategory.congr_hom hl (ULift.up (1 : ℤ))
  change (Limits.Pi.map (fun i : (familyPower family n).I ↦
    S.g.hom.app (Opposite.op ((familyPower family n).obj i).left)))
      (l (ULift.up (1 : ℤ))) = (1 : ℤ) • x at h
  simpa only [one_zsmul] using h

/-- The preceding short exact sequence is short exact in each cochain degree. -/
theorem map_sheaf_shortExact_degree
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{max u v}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})} (hS : S.ShortExact)
    (hsurj : ∀ n (i : (familyPower family n).I), Function.Surjective
      (S.g.hom.app (Opposite.op ((familyPower family n).obj i).left))) (n : ℕ) :
    ((S.map (sheafToPresheaf J AddCommGrpCat.{max u v} ⋙ cochainFunctor family)).map
      (HomologicalComplex.eval _ _ n)).ShortExact :=
  (map_sheaf_shortExact family hS hsurj).map_of_exact _

end Cech.FixedTarget

/-! The coefficient universe is independent of the site universes in the local H¹ argument.
These helpers use the same canonical formal-coproduct complex as `FixedTarget.cochainFunctor`;
no new nerve or choice of intersections is introduced. -/
namespace Cech.Coefficients

open Opposite

variable {U : C} {ι : Type w} (family : ι → Over U)
variable [HasIteratedFiberProducts family] [HasProducts.{w} AddCommGrpCat.{a}]

/-- The canonical selected-family complex with an independent coefficient universe. -/
abbrev cochainFunctor : (Cᵒᵖ ⥤ AddCommGrpCat.{a}) ⥤ CochainComplex AddCommGrpCat.{a} ℕ :=
  restrictPresheafToOver U ⋙ FormalCoproduct.cochainComplexFunctor (A := AddCommGrpCat.{a})
    (familyCech family)

/-- The actual coefficient maps of the selected Čech complex send zero to zero. -/
instance cochainFunctor_preservesZeroMorphisms :
    (cochainFunctor family).PreservesZeroMorphisms where
  map_zero {F G} := by
    ext n : 1
    apply Pi.hom_ext
    intro i
    change Limits.Pi.map (fun i : (familyPower family n).I ↦
      (0 : F ⟶ G).app (op ((familyPower family n).obj i).left)) ≫
        Pi.π (fun i : (familyPower family n).I ↦
          G.obj (op ((familyPower family n).obj i).left)) i =
      0 ≫ Pi.π (fun i : (familyPower family n).I ↦
        G.obj (op ((familyPower family n).obj i).left)) i
    rw [Limits.Pi.map_π]
    simp

/-- Additivity follows from the actual component maps of the selected complex. -/
theorem cochainFunctor_additive_certificate : (cochainFunctor family).Additive where
  map_add := by
    intro F G f g
    ext n : 1
    apply Pi.hom_ext
    intro i
    let P := fun i : (familyPower family n).I ↦ G.obj (op ((familyPower family n).obj i).left)
    change Limits.Pi.map (fun i : (familyPower family n).I ↦
      (f + g).app (op ((familyPower family n).obj i).left)) ≫ Pi.π P i =
        (Limits.Pi.map (fun i : (familyPower family n).I ↦
          f.app (op ((familyPower family n).obj i).left)) +
        Limits.Pi.map (fun i : (familyPower family n).I ↦
          g.app (op ((familyPower family n).obj i).left))) ≫ Pi.π P i
    rw [Limits.Pi.map_π, Preadditive.add_comp, Limits.Pi.map_π, Limits.Pi.map_π]
    exact Preadditive.comp_add _ _ _
      (Pi.π (fun j : (familyPower family n).I ↦
        F.obj (op ((familyPower family n).obj j).left)) i)
      (f.app (op ((familyPower family n).obj i).left))
      (g.app (op ((familyPower family n).obj i).left))

/-- Compatibility alias for the universe-polymorphic canonical product element. -/
abbrev productElement {I : Type w} (P : I → AddCommGrpCat.{a}) [HasProduct P]
    (x : ∀ i, P i) : (∏ᶜ P : AddCommGrpCat.{a}) :=
  FixedTarget.productElement P x

omit [HasProducts.{w} AddCommGrpCat.{a}] in
@[simp]
private theorem productElement_π {I : Type w} (P : I → AddCommGrpCat.{a})
    [HasProduct P] (x : ∀ i, P i) (i : I) : Pi.π P i (productElement P x) = x i :=
  FixedTarget.productElement_π P x i

/-- Exactness in one Čech degree only uses exactness at its selected intersections. -/
theorem cochainFunctor_degree_exact
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{a})) (n : ℕ)
    (hS : ∀ i : (familyPower family n).I,
      (S.map ((evaluation Cᵒᵖ AddCommGrpCat.{a}).obj
        (op ((familyPower family n).obj i).left))).Exact) :
    ((S.map (cochainFunctor family)).map
      (HomologicalComplex.eval AddCommGrpCat.{a} (ComplexShape.up ℕ) n)).Exact := by
  let P₁ := fun i : (familyPower family n).I ↦
    S.X₁.obj (op ((familyPower family n).obj i).left)
  let P₂ := fun i : (familyPower family n).I ↦
    S.X₂.obj (op ((familyPower family n).obj i).left)
  let P₃ := fun i : (familyPower family n).I ↦
    S.X₃.obj (op ((familyPower family n).obj i).left)
  let f := fun i : (familyPower family n).I ↦
    S.f.app (op ((familyPower family n).obj i).left)
  let g := fun i : (familyPower family n).I ↦
    S.g.app (op ((familyPower family n).obj i).left)
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  change Limits.Pi.map g x = 0 at hx
  have hpre : ∀ i, ∃ y : P₁ i, f i y = Pi.π P₂ i x := by
    intro i
    have hi := congrArg (fun z ↦ Pi.π P₃ i z) hx
    change (Limits.Pi.map g ≫ Pi.π P₃ i) x = Pi.π P₃ i 0 at hi
    rw [Limits.Pi.map_π] at hi
    have hzero : g i (Pi.π P₂ i x) = 0 := by
      simpa only [ConcreteCategory.comp_apply, map_zero] using hi
    exact (ShortComplex.ab_exact_iff _).1 (hS i) _ hzero
  choose y hy using hpre
  refine ⟨productElement P₁ y, ?_⟩
  apply Concrete.limit_ext (Discrete.functor P₂)
  intro ⟨i⟩
  change (Limits.Pi.map f ≫ Pi.π P₂ i) (productElement P₁ y) = Pi.π P₂ i x
  rw [Limits.Pi.map_π]
  change f i (Pi.π P₁ i (productElement P₁ y)) = Pi.π P₂ i x
  rw [productElement_π]
  exact hy i

/-- A componentwise monomorphism remains monic in each selected Čech degree. -/
theorem cochainFunctor_degree_mono {F G : Cᵒᵖ ⥤ AddCommGrpCat.{a}}
    (f : F ⟶ G) (n : ℕ)
    (hf : ∀ i : (familyPower family n).I,
      Mono (f.app (op ((familyPower family n).obj i).left))) :
    Mono (((cochainFunctor family).map f).f n) := by
  let P₁ := fun i : (familyPower family n).I ↦ F.obj (op ((familyPower family n).obj i).left)
  let P₂ := fun i : (familyPower family n).I ↦ G.obj (op ((familyPower family n).obj i).left)
  let g := fun i : (familyPower family n).I ↦ f.app (op ((familyPower family n).obj i).left)
  change Mono (Limits.Pi.map g)
  rw [AddCommGrpCat.mono_iff_injective]
  intro x y hxy
  apply Concrete.limit_ext (Discrete.functor P₁)
  intro ⟨i⟩
  apply (AddCommGrpCat.mono_iff_injective _).1 (hf i)
  have hi := congrArg (fun z ↦ Pi.π P₂ i z) hxy
  change (Limits.Pi.map g ≫ Pi.π P₂ i) x = (Limits.Pi.map g ≫ Pi.π P₂ i) y at hi
  rw [Limits.Pi.map_π] at hi
  exact hi

/-- A sequence need only be short exact at the actual selected intersections to induce a short
exact sequence of Čech complexes. It need not be short exact as a presheaf sequence. -/
theorem cochainFunctor_shortExact_of_intersections
    (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{a}))
    (hS : ∀ n : ℕ, ∀ i : (familyPower family n).I,
      (S.map ((evaluation Cᵒᵖ AddCommGrpCat.{a}).obj
        (op ((familyPower family n).obj i).left))).ShortExact) :
    (S.map (cochainFunctor family)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have he := cochainFunctor_degree_exact family S n (fun i ↦ (hS n i).exact)
  have hm := cochainFunctor_degree_mono family S.f n (fun i ↦ (hS n i).mono_f)
  refine { exact := he, mono_f := hm, epi_g := ?_ }
  let P₂ := fun i : (familyPower family n).I ↦
    S.X₂.obj (op ((familyPower family n).obj i).left)
  let P₃ := fun i : (familyPower family n).I ↦
    S.X₃.obj (op ((familyPower family n).obj i).left)
  let g := fun i : (familyPower family n).I ↦
    S.g.app (op ((familyPower family n).obj i).left)
  change Epi (Limits.Pi.map g)
  rw [AddCommGrpCat.epi_iff_surjective]
  intro x
  have hpre : ∀ i, ∃ y : P₂ i, g i y = Pi.π P₃ i x := by
    intro i
    exact (hS n i).ab_surjective_g (Pi.π P₃ i x)
  choose y hy using hpre
  refine ⟨productElement P₂ y, ?_⟩
  apply Concrete.limit_ext (Discrete.functor P₃)
  intro ⟨i⟩
  change (Limits.Pi.map g ≫ Pi.π P₃ i) (productElement P₂ y) = Pi.π P₃ i x
  rw [Limits.Pi.map_π]
  change g i (Pi.π P₂ i (productElement P₂ y)) = Pi.π P₃ i x
  rw [productElement_π]
  exact hy i

/-- The actual degree-zero cochain obtained by restricting sections on original cover members
onto their selected singleton intersections. -/
def zeroCochainOfSections (F : Cᵒᵖ ⥤ AddCommGrpCat.{a})
    (x : ∀ i : ι, F.obj (op (family i).left)) : ((cochainFunctor family).obj F).X 0 :=
  productElement (fun i : (familyPower family 0).I ↦
    F.obj (op ((familyPower family 0).obj i).left))
    (fun i ↦ F.map (((familyPowerProjection family 0 (0 : Fin 1)).φ i).left.op) (x (i 0)))

@[simp]
theorem zeroCochainOfSections_π (F : Cᵒᵖ ⥤ AddCommGrpCat.{a})
    (x : ∀ i : ι, F.obj (op (family i).left)) (i : (familyPower family 0).I) :
    Pi.π (fun i : (familyPower family 0).I ↦ F.obj (op ((familyPower family 0).obj i).left)) i
      (zeroCochainOfSections family F x) =
      F.map (((familyPowerProjection family 0 (0 : Fin 1)).φ i).left.op) (x (i 0)) :=
  productElement_π _ _ _


end Cech.Coefficients

end CategoryTheory
