module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.CategoryTheory.Sites.Cech.Basic
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian
public import ReasLib.CategoryTheory.Sites.Cech.Sheaf
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Logic.UnivLE
public import Mathlib.Logic.Small.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cofinal Cech vanishing and surjectivity on sections

The vanishing predicate is degree-parametric and applies to additive presheaves.  Its degree-one
specialization is the obstruction-vanishing hypothesis that makes the right map of a short exact
sequence of additive sheaves surjective on sections.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits
open SemiRepresentableFamily.Over

noncomputable section

universe a w v u

namespace CategoryTheory.Cech

variable {C : Type u} [Category.{v} C]
variable [UnivLE.{w, v}]

/-- An additive presheaf has cofinally vanishing degree-`p` Cech cohomology at `U` when every
covering family admits a covering refinement on which that cohomology object is zero. -/
@[stacks 03F8 "cofinal degreewise Cech vanishing"]
def VanishesCofinally
    (J : GrothendieckTopology C) (U : C) [HasFiniteProducts (Over U)]
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{v}) (p : ℕ) : Prop :=
  ∀ {ι : Type w} (V : ι → Over U), (J.over U).CoversTop V →
    ∃ (κ : Type w) (W : κ → Over U),
      (J.over U).CoversTop W ∧
        Refines
          (ofArrows (fun i ↦ (W i).left) fun i ↦ (W i).hom)
          (ofArrows (fun i ↦ (V i).left) fun i ↦ (V i).hom) ∧
        IsZero (cechCohomology U W F p)

namespace VanishesCofinally

/-- A cofinally vanishing presheaf admits a vanishing covering refinement of any given cover. -/
theorem exists_refinement
    {J : GrothendieckTopology C} {U : C} [HasFiniteProducts (Over U)]
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} {p : ℕ}
    (hF : VanishesCofinally.{w, v, u} J U F p)
    {ι : Type w} (V : ι → Over U) (hV : (J.over U).CoversTop V) :
    ∃ (κ : Type w) (W : κ → Over U),
      (J.over U).CoversTop W ∧
        Refines
          (ofArrows (fun i ↦ (W i).left) fun i ↦ (W i).hom)
          (ofArrows (fun i ↦ (V i).left) fun i ↦ (V i).hom) ∧
        IsZero (cechCohomology U W F p) :=
  hF V hV

end VanishesCofinally

end CategoryTheory.Cech

namespace CategoryTheory.Sheaf.Cech

section LocalLifts

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {F G : Sheaf J AddCommGrpCat.{a}} (g : F ⟶ G) {U : C}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- An epimorphism of abelian sheaves is locally surjective. The sheafification hypothesis
ensures that the sheaf category has its usual abelian exact structure. -/
theorem isLocallySurjective_of_epi [HasSheafify J AddCommGrpCat.{a}] [Epi g] :
    IsLocallySurjective g := by
  let R := Subfunctor.range (Functor.whiskerRight g.hom (forget AddCommGrpCat.{a}))
  let T := R.sheafify J
  have hT (X : Cᵒᵖ) (s : G.obj.obj X) :
      s ∈ T.obj X ↔ Presheaf.imageSieve g.hom s ∈ J X.unop := by
    rw [Presheaf.imageSieve_eq_sieveOfSection]
    rfl
  let P (X : Cᵒᵖ) : AddSubgroup (G.obj.obj X) :=
    { carrier := T.obj X
      zero_mem' := by
        apply (hT X 0).2
        have h := Presheaf.imageSieve_app g.hom (0 : F.obj.obj X)
        rw [map_zero] at h
        rw [h]
        exact J.top_mem _
      add_mem' := by
        intro x y hx hy
        apply (hT X (x + y)).2
        apply J.superset_covering _ (J.intersection_covering ((hT X x).1 hx) ((hT X y).1 hy))
        rintro V f ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
        exact ⟨s + t, by simp only [map_add, hs, ht]⟩
      neg_mem' := by
        intro x hx
        apply (hT X (-x)).2
        apply J.superset_covering _ ((hT X x).1 hx)
        rintro V f ⟨s, hs⟩
        exact ⟨-s, by simp only [map_neg, hs]⟩ }
  let H : Cᵒᵖ ⥤ AddCommGrpCat.{a} :=
    { obj := fun X ↦ AddCommGrpCat.of (P X)
      map := fun f ↦ AddCommGrpCat.ofHom
        { toFun := fun x ↦ ⟨G.obj.map f x.val, T.map f x.property⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun x y ↦ Subtype.ext (map_add _ _ _) }
      map_id := by intro X; ext x; exact ConcreteCategory.congr_hom (G.obj.map_id X) x.val
      map_comp := by intro X Y Z f k; ext x; exact ConcreteCategory.congr_hom (G.obj.map_comp f k) x.val }
  have hH : Presheaf.IsSheaf J H := by
    apply Presheaf.isSheaf_of_isSheaf_comp J H (forget AddCommGrpCat.{a})
    change Presheaf.IsSheaf J T.toFunctor
    apply (isSheaf_iff_isSheaf_of_type _ _).2
    apply R.sheafify_isSheaf
    exact (isSheaf_iff_isSheaf_of_type _ _).1
      (Presheaf.isSheaf_comp_of_isSheaf J G.obj (forget AddCommGrpCat.{a}) G.property)
  let K : Sheaf J AddCommGrpCat.{a} := ⟨H, hH⟩
  let i : K ⟶ G := ⟨{ app := fun X ↦ AddCommGrpCat.ofHom (P X).subtype }⟩
  let q : F ⟶ K := ⟨
    { app := fun X ↦ AddCommGrpCat.ofHom
        { toFun := fun s ↦ ⟨g.hom.app X s, R.le_sheafify J X ⟨s, rfl⟩⟩
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun s t ↦ Subtype.ext (map_add _ _ _) }
      naturality := by intro X Y f; ext s; exact NatTrans.naturality_apply g.hom f s }⟩
  have hfac : q ≫ i = g := rfl
  haveI : Epi i := epi_of_epi_fac hfac
  haveI : Mono i := by
    apply (sheafToPresheaf J AddCommGrpCat.{a}).mono_of_mono_map
    haveI : ∀ X, Mono (i.hom.app X) := fun X ↦
      (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
    change Mono i.hom
    exact NatTrans.mono_of_mono_app _
  haveI : IsIso i := isIso_of_mono_of_epi i
  let e := asIso i
  constructor
  intro X s
  let t := e.inv.hom.app (op X) s
  have ht : i.hom.app (op X) t = s := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun f : G ⟶ G ↦ f.hom.app (op X)) e.inv_hom_id) s
    exact h
  exact (hT (op X) s).1 (ht ▸ t.property)

/-- All arrows on which a section lifts. The index records membership in the image sieve;
no preimage or covering family is selected from an existence theorem. Its index universe is
`max u v`, independently of the universe of the coefficients. -/
def localLiftingFamily (s : G.obj.obj (op U)) : FormalCoproduct.{max u v} (Over U) where
  I := {V : Over U // Presheaf.imageSieve g.hom s V.hom}
  obj i := i.val

/-- The displayed local-lifting family generates precisely the image sieve. -/
theorem localLiftingFamily_sieve (s : G.obj.obj (op U)) :
    Sieve.ofArrows (fun i ↦ ((localLiftingFamily g s).obj i).left)
      (fun i ↦ ((localLiftingFamily g s).obj i).hom) = Presheaf.imageSieve g.hom s := by
  apply le_antisymm
  · apply (Sieve.generate_le_iff _ _).2
    rintro V f ⟨i⟩
    exact i.property
  · intro V f hf
    exact Sieve.le_generate
      (Presieve.ofArrows (fun i ↦ ((localLiftingFamily g s).obj i).left)
        (fun i ↦ ((localLiftingFamily g s).obj i).hom)) V f
      (Presieve.ofArrows.mk (⟨Over.mk f, hf⟩ : (localLiftingFamily g s).I))

/-- Local surjectivity makes the canonical family of lifting arrows a cover. -/
theorem localLiftingFamily_coversTop [IsLocallySurjective g]
    (s : G.obj.obj (op U)) : (J.over U).CoversTop (localLiftingFamily g s).obj := by
  apply ((J.over U).coversTop_iff_of_isTerminal _ (Over.mkIdTerminal (X := U))
    (localLiftingFamily g s).obj).2
  rw [← Sieve.ofArrows_eq_ofObjects (Over.mkIdTerminal (X := U))
    (localLiftingFamily g s).obj (fun i ↦ Over.homMk ((localLiftingFamily g s).obj i).hom (Category.comp_id _))]
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  change Sieve.ofArrows (fun i ↦ ((localLiftingFamily g s).obj i).left)
    (fun i ↦ ((localLiftingFamily g s).obj i).hom) ∈ J U
  rw [localLiftingFamily_sieve]
  exact Presheaf.imageSieve_mem J g.hom s

/-- The canonical lift cover can be tested by fixed-`w` cofinality when its arrow-index
type is `w`-small. Shrinking here only reindexes a fully specified family by an equivalence. -/
theorem exists_local_lifts [Small.{w} (Over U)] [IsLocallySurjective g]
    (s : G.obj.obj (op U)) :
    ∃ family : FormalCoproduct.{w} (Over U), (J.over U).CoversTop family.obj ∧
      ∀ i, ∃ t : F.obj.obj (op (family.obj i).left),
        g.hom.app _ t = G.obj.map (family.obj i).hom.op s := by
  let L := localLiftingFamily g s
  haveI : Small.{w} L.I := by
    change Small.{w} {V : Over U // Presheaf.imageSieve g.hom s V.hom}
    infer_instance
  let e := (equivShrink.{w} L.I).symm
  refine ⟨⟨Shrink.{w} L.I, fun i ↦ L.obj (e i)⟩, ?_, ?_⟩
  · intro V
    apply (J.over U).superset_covering _ (localLiftingFamily_coversTop g s V)
    rintro Z f ⟨i, ⟨q⟩⟩
    exact ⟨e.symm i, ⟨by simpa only [e.apply_symm_apply] using q⟩⟩
  · intro i
    exact (e i).property

/-- The degree-one obstruction step: correct local lifts by a Cech zero-cochain and glue.
Only products for this selected family are required. -/
theorem exists_lift_of_isZero_h1
    [HasSheafify J AddCommGrpCat.{a}]
    {ι : Type w} (family : ι → Over U) [HasIteratedFiberProducts family]
    [HasProducts.{w} AddCommGrpCat.{a}]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{a})) (hS : S.ShortExact)
    (hfamily : (J.over U).CoversTop family)
    (hH1 : IsZero (((restrictPresheafToOver U ⋙
      FormalCoproduct.cochainComplexFunctor (familyCech family)).obj S.X₁.obj).homology 1))
    (s : S.X₃.obj.obj (op U))
    (hlifts : ∀ i, ∃ t : S.X₂.obj.obj (op (family i).left),
      S.g.hom.app _ t = S.X₃.obj.map (family i).hom.op s) :
    ∃ t : S.X₂.obj.obj (op U), S.g.hom.app _ t = s := by
  choose t ht using hlifts
  exact CategoryTheory.Cech.Coefficients.lift_section_of_isZero_cohomology_one
    family J hfamily S hS hH1 s
    (CategoryTheory.Cech.Coefficients.zeroCochainOfSections family S.X₂.obj t)
    (CategoryTheory.Cech.Coefficients.zeroCochainOfSections_map_of_lifts
      family S.g.hom s t ht)

end LocalLifts

end CategoryTheory.Sheaf.Cech

namespace CategoryTheory.Sheaf.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [UnivLE.{w, v}]

/-- Cofinal degreewise Cech vanishing for the underlying additive presheaf of a sheaf. -/
abbrev VanishesCofinally
    (F : Sheaf J AddCommGrpCat.{v}) (U : C) [HasFiniteProducts (Over U)] (p : ℕ) : Prop :=
  CategoryTheory.Cech.VanishesCofinally.{w, v, u} J U
    ((sheafToPresheaf J AddCommGrpCat.{v}).obj F) p

namespace VanishesCofinally

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- If the left term of a short exact sequence has cofinally vanishing first Cech cohomology at
`U`, the map from middle to right sections over `U` is surjective. -/
@[stacks 03F8 "surjectivity on sections from cofinal Cech vanishing"]
theorem surjective_right
    (U : C) [HasFiniteProducts (Over U)]
    [Small.{w} (Over U)] [HasSheafify J AddCommGrpCat.{v}]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{v})) (hS : S.ShortExact)
    (hF : VanishesCofinally.{w} S.X₁ U 1) :
    Function.Surjective
      (((sheafSections J AddCommGrpCat.{v}).obj (op U)).map S.g) := by
  letI := hS.epi_g
  letI : IsLocallySurjective S.g := Sheaf.Cech.isLocallySurjective_of_epi S.g
  intro s
  have hlocal : ∃ L : FormalCoproduct.{w} (Over U), (J.over U).CoversTop L.obj ∧
      ∀ i, ∃ t : S.X₂.obj.obj (op (L.obj i).left),
        S.g.hom.app _ t = S.X₃.obj.map (L.obj i).hom.op s := exists_local_lifts S.g s
  obtain ⟨L, hL, hlifts⟩ := hlocal
  obtain ⟨κ, W, hW, ⟨r⟩, hH1⟩ := hF L.obj hL
  refine exists_lift_of_isZero_h1 W S hS hW ?_ s ?_
  · exact hH1
  · intro i
    obtain ⟨t, ht⟩ := hlifts (r.α i)
    refine ⟨S.X₂.obj.map (r.f i).left.op t, ?_⟩
    calc
      _ = S.X₃.obj.map (r.f i).left.op (S.g.hom.app _ t) :=
        NatTrans.naturality_apply S.g.hom (r.f i).left.op t
      _ = S.X₃.obj.map (r.f i).left.op
          (S.X₃.obj.map (L.obj (r.α i)).hom.op s) :=
        congrArg (fun x ↦ S.X₃.obj.map (r.f i).left.op x) ht
      _ = S.X₃.obj.map ((r.f i).left ≫ (L.obj (r.α i)).hom).op s :=
        (ConcreteCategory.congr_hom
          (S.X₃.obj.map_comp (L.obj (r.α i)).hom.op (r.f i).left.op) s).symm
      _ = _ := congrArg (fun f ↦ S.X₃.obj.map f.op s) (Over.w (r.f i))

end VanishesCofinally

end CategoryTheory.Sheaf.Cech

namespace SheafOfModules.CofinalCech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{a})
variable [HasSheafify J AddCommGrpCat.{a}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{a}]

/-- Epimorphisms of module sheaves admit local lifts. Only exactness of the
underlying additive sheaf functor is used, never preservation of injectives. -/
theorem isLocallySurjective_of_epi
    {F G : SheafOfModules.{a} R} (g : F ⟶ G) [Epi g] :
    CategoryTheory.Sheaf.IsLocallySurjective ((toSheaf R).map g) := by
  exact CategoryTheory.Sheaf.Cech.isLocallySurjective_of_epi ((toSheaf R).map g)

/-- The canonical family of arrows on which a module section lifts. Its index
contains image-sieve membership, rather than a choice of a preimage. -/
abbrev localLiftingFamily
    {F G : SheafOfModules.{a} R} (g : F ⟶ G) {U : C}
    (s : ((toSheaf R).obj G).obj.obj (op U)) :
    FormalCoproduct.{max u v} (Over U) :=
  CategoryTheory.Sheaf.Cech.localLiftingFamily ((toSheaf R).map g) s

/-- The canonical lifting family for an epimorphism of module sheaves is covering. -/
theorem localLiftingFamily_coversTop
    {F G : SheafOfModules.{a} R} (g : F ⟶ G) [Epi g] {U : C}
    (s : ((toSheaf R).obj G).obj.obj (op U)) :
    (J.over U).CoversTop (localLiftingFamily R g s).obj := by
  letI := isLocallySurjective_of_epi R g
  exact CategoryTheory.Sheaf.Cech.localLiftingFamily_coversTop ((toSheaf R).map g) s

/-- Local module lifts can be reindexed into the universe tested by cofinality. -/
theorem exists_local_lifts
    {F G : SheafOfModules.{a} R} (g : F ⟶ G) [Epi g] {U : C}
    [Small.{w} (Over U)] (s : ((toSheaf R).obj G).obj.obj (op U)) :
    ∃ family : FormalCoproduct.{w} (Over U), (J.over U).CoversTop family.obj ∧
      ∀ i, ∃ t : ((toSheaf R).obj F).obj.obj (op (family.obj i).left),
        ((toSheaf R).map g).hom.app _ t =
          ((toSheaf R).obj G).obj.map (family.obj i).hom.op s := by
  letI := isLocallySurjective_of_epi R g
  exact CategoryTheory.Sheaf.Cech.exists_local_lifts ((toSheaf R).map g) s

end SheafOfModules.CofinalCech
