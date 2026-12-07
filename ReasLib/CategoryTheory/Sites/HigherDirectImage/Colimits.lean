module

public import ReasLib.CategoryTheory.Sites.HigherDirectImage
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of higher direct images

This leaf owns the local criterion ensuring that a higher direct image commutes with a colimit.
The conclusion is stated for the canonical `colimit.post` morphism, so downstream results can
reuse the map rather than only an object-level isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v i j

namespace CategoryTheory.Sheaf.HigherDirectImage

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable {I : Type i} [Category.{j} I]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable (u : D ⥤ C) [Functor.IsContinuous u JD JC]
variable [HasSheafify JC AddCommGrpCat.{v}] [HasSheafify JD AddCommGrpCat.{v}]
variable [HasExt (Sheaf JC AddCommGrpCat.{v})]
variable [HasInjectiveResolutions (Sheaf JC AddCommGrpCat.{v})]
variable [HasColimitsOfShape I (Sheaf JC AddCommGrpCat.{v})]
variable [HasColimitsOfShape I (Sheaf JD AddCommGrpCat.{v})]

/-- Lemma 21.16.4 (0H7B): if every object of the target site has a covering on
which the canonical cohomology-presheaf colimit comparison is invertible, then the canonical
colimit comparison for the degree-`p` higher direct image is invertible. -/
@[stacks 0H7B]
theorem colimitComparison_isIso_of_cover
    (F : I ⥤ Sheaf JC AddCommGrpCat.{v}) (p : ℕ)
    (hcover : ∀ V : D,
      ∃ S : JD.Cover V,
        ∀ A : S.Arrow,
          IsIso ((colimit.post F (cohomologyPresheafFunctor JC p)).app
            (op (u.obj A.Y)))) :
    IsIso (colimit.post F
      (@higherDirectImageFunctor C _ D _ JC JD u _ _ _ _ p)) := sorry

end CategoryTheory.Sheaf.HigherDirectImage


namespace CategoryTheory.Sheaf.HigherDirectImage.ModuleCoefficients

universe uC vC uD vD r m

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable (R : Type r) [Ring R]

/-- A module-presheaf morphism that is invertible on a covering of every object
becomes invertible on sheafification. The local-bijection hypothesis is explicit,
so the coefficient universe need not coincide with the site universe. -/
theorem sheafification_map_isIso_of_coveringPresieve
    [HasSheafify JD (ModuleCat.{m} R)]
    [JD.WEqualsLocallyBijective (ModuleCat.{m} R)]
    {P Q : Dᵒᵖ ⥤ ModuleCat.{m} R} (f : P ⟶ Q)
    (hcover : ∀ V : D, ∃ S : Presieve V,
      Sieve.generate S ∈ JD V ∧ ∀ ⦃W : D⦄ (g : W ⟶ V),
        S g → IsIso (f.app (op W))) :
    IsIso ((presheafToSheaf JD (ModuleCat.{m} R)).map f) := by
  apply (JD.W_iff f).mp
  apply (JD.W_iff_isLocallyBijective f).mpr
  constructor
  · refine ⟨?_⟩
    intro V x y hxy
    obtain ⟨S, hS, hiso⟩ := hcover V.unop
    apply JD.superset_covering ((Sieve.generate_le_iff S _).mpr ?_) hS
    intro W g hg
    letI := hiso g hg
    apply (ConcreteCategory.bijective_of_isIso (f.app (op W))).injective
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hxy]
  · refine ⟨?_⟩
    intro V s
    obtain ⟨S, hS, hiso⟩ := hcover V
    apply JD.superset_covering ((Sieve.generate_le_iff S _).mpr ?_) hS
    intro W g hg
    letI := hiso g hg
    exact (ConcreteCategory.bijective_of_isIso (f.app (op W))).surjective (Q.map g.op s)

/-- Sieve-cover version of the local sheafification criterion. -/
theorem sheafification_map_isIso_of_cover
    [HasSheafify JD (ModuleCat.{m} R)]
    [JD.WEqualsLocallyBijective (ModuleCat.{m} R)]
    {P Q : Dᵒᵖ ⥤ ModuleCat.{m} R} (f : P ⟶ Q)
    (hcover : ∀ V : D, ∃ S : JD.Cover V,
      ∀ A : S.Arrow, IsIso (f.app (op A.Y))) :
    IsIso ((presheafToSheaf JD (ModuleCat.{m} R)).map f) := by
  apply sheafification_map_isIso_of_coveringPresieve R f
  intro V
  obtain ⟨S, hS⟩ := hcover V
  exact ⟨S.1.arrows, by simpa using S.condition, fun {_} g hg ↦ hS ⟨_, g, hg⟩⟩

variable [HasSheafify JC (ModuleCat.{m} R)] [HasSheafify JD (ModuleCat.{m} R)]
variable (u : D ⥤ C) [Functor.IsContinuous u JD JC]
variable [HasInjectiveResolutions (Sheaf JC (ModuleCat.{m} R))]
variable {I : Type i} [Category.{j} I]
variable [HasColimitsOfShape I (ModuleCat.{m} R)]
variable [HasColimitsOfShape I (Sheaf JC (ModuleCat.{m} R))]
variable [HasColimitsOfShape I (Sheaf JD (ModuleCat.{m} R))]

/-- The canonical higher-direct-image colimit comparison. -/
abbrev colimitComparison (F : I ⥤ Sheaf JC (ModuleCat.{m} R)) (p : ℕ) :=
  colimit.post F (functor (JC := JC) (JD := JD) R u p)

omit [HasColimitsOfShape I (ModuleCat.{m} R)] in
/-- The comparison is determined by the actual colimit injections. -/
@[reassoc (attr := simp)]
theorem ι_colimitComparison (F : I ⥤ Sheaf JC (ModuleCat.{m} R)) (p : ℕ) (a : I) :
    colimit.ι (F ⋙ functor (JC := JC) (JD := JD) R u p) a ≫ colimitComparison (JD := JD) R u F p =
      (functor (JC := JC) (JD := JD) R u p).map (colimit.ι F a) :=
  colimit.ι_post F (functor (JC := JC) (JD := JD) R u p) a

omit [HasColimitsOfShape I (ModuleCat.{m} R)] in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with morphisms of coefficient diagrams. -/
@[reassoc]
theorem colimitComparison_naturality
    {F G : I ⥤ Sheaf JC (ModuleCat.{m} R)} (f : F ⟶ G) (p : ℕ) :
    colimitComparison (JD := JD) R u F p ≫ (functor (JC := JC) (JD := JD) R u p).map (colimMap f) =
      colimMap (Functor.whiskerRight f (functor (JC := JC) (JD := JD) R u p)) ≫ colimitComparison (JD := JD) R u G p :=
  colimit.map_post f (functor (JC := JC) (JD := JD) R u p)

omit [HasColimitsOfShape I (ModuleCat.{m} R)]
    [HasColimitsOfShape I (Sheaf JD (ModuleCat.{m} R))] in
/-- The sheafification computation respects every injection into a coefficient colimit. -/
@[reassoc]
theorem sheafificationIso_colimit_ι
    (F : I ⥤ Sheaf JC (ModuleCat.{m} R)) (p : ℕ) (a : I) :
    (presheafToSheaf JD (ModuleCat.{m} R)).map
        ((presheafFunctor (JC := JC) R u p).map (colimit.ι F a)) ≫
        (sheafificationIso (JC := JC) (JD := JD) R u p).hom.app (colimit F) =
      (sheafificationIso (JC := JC) (JD := JD) R u p).hom.app (F.obj a) ≫
        (functor (JC := JC) (JD := JD) R u p).map (colimit.ι F a) :=
  sheafificationIso_naturality R u p (colimit.ι F a)

omit [HasColimitsOfShape I (ModuleCat.{m} R)] in
set_option backward.isDefEq.respectTransparency false in
/-- The natural sheafification computation carries the colimit comparison to the specified
`colimit.post` for ordinary higher direct image. -/
theorem sheafificationIso_colimitComparison
    (F : I ⥤ Sheaf JC (ModuleCat.{m} R)) (p : ℕ) :
    colim.map (Functor.whiskerLeft F
        (sheafificationIso (JC := JC) (JD := JD) R u p).hom) ≫
        colimit.post F (functor (JC := JC) (JD := JD) R u p) =
      colimit.post F
          (presheafFunctor (JC := JC) R u p ⋙ presheafToSheaf JD (ModuleCat.{m} R)) ≫
        (sheafificationIso (JC := JC) (JD := JD) R u p).hom.app (colimit F) := by
  apply colimit.hom_ext
  intro a
  simp only [colimit.ι_map_assoc, Functor.whiskerLeft_app, Category.assoc,
    colimit.ι_post, colimit.ι_post_assoc]
  exact (sheafificationIso_naturality R u p (colimit.ι F a)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Stacks 0H7B with general module coefficients: a covering criterion for the
specified `colimit.post`, with no colimit-preservation or final invertibility input. -/
theorem colimitComparison_isIso_of_coveringPresieve
    [JD.WEqualsLocallyBijective (ModuleCat.{m} R)]
    (F : I ⥤ Sheaf JC (ModuleCat.{m} R)) (p : ℕ)
    (hcover : ∀ V : D, ∃ S : Presieve V,
      Sieve.generate S ∈ JD V ∧ ∀ ⦃W : D⦄ (g : W ⟶ V), S g →
        IsIso ((colimit.post F (presheafFunctor (JC := JC) R u p)).app (op W))) :
    IsIso (colimitComparison (JD := JD) R u F p) := by
  let P := presheafFunctor (JC := JC) R u p
  let L := presheafToSheaf JD (ModuleCat.{m} R)
  letI hmap : IsIso (L.map (colimit.post F P)) :=
    sheafification_map_isIso_of_coveringPresieve R _ hcover
  letI hpost : IsIso (colimit.post (F ⋙ P) L) := by
    dsimp only [L]
    infer_instance
  letI : IsIso (colimit.post F (P ⋙ L)) := by
    rw [← colimit.post_post]
    exact IsIso.comp_isIso' hpost hmap
  letI : PreservesColimit F (P ⋙ L) := preservesColimit_of_isIso_post (F := F) (G := P ⋙ L)
  letI : PreservesColimit F (functor (JC := JC) (JD := JD) R u p) :=
    preservesColimit_of_natIso F (sheafificationIso (JC := JC) (JD := JD) R u p)
  exact inferInstanceAs (IsIso (colimit.post F (functor (JC := JC) (JD := JD) R u p)))

/-- Sieve-cover version, parallel to the existing abelian interface. -/
theorem colimitComparison_isIso_of_cover
    [JD.WEqualsLocallyBijective (ModuleCat.{m} R)]
    (F : I ⥤ Sheaf JC (ModuleCat.{m} R)) (p : ℕ)
    (hcover : ∀ V : D, ∃ S : JD.Cover V, ∀ A : S.Arrow,
      IsIso ((colimit.post F (presheafFunctor (JC := JC) R u p)).app (op A.Y))) :
    IsIso (colimitComparison (JD := JD) R u F p) := by
  apply colimitComparison_isIso_of_coveringPresieve R u F p
  intro V
  obtain ⟨S, hS⟩ := hcover V
  exact ⟨S.1.arrows, by simpa using S.condition, fun {_} g hg ↦ hS ⟨_, g, hg⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to check the source object-cohomology presheaf comparison over `u(W)`.
Restriction preserves presheaf colimits, so its canonical comparison adds no assumption. -/
theorem colimitComparison_isIso_of_objectwise_cover
    [JD.WEqualsLocallyBijective (ModuleCat.{m} R)]
    (F : I ⥤ Sheaf JC (ModuleCat.{m} R)) (p : ℕ)
    (hcover : ∀ V : D, ∃ S : Presieve V,
      Sieve.generate S ∈ JD V ∧ ∀ ⦃W : D⦄ (g : W ⟶ V), S g →
        IsIso ((colimit.post F (cohomologyPresheafFunctor (JC := JC) R p)).app
          (op (u.obj W)))) :
    IsIso (colimitComparison (JD := JD) R u F p) := by
  apply colimitComparison_isIso_of_coveringPresieve R u F p
  intro V
  obtain ⟨S, hS, hiso⟩ := hcover V
  refine ⟨S, hS, fun {W} g hg ↦ ?_⟩
  letI := hiso g hg
  change IsIso ((colimit.post F
    (cohomologyPresheafFunctor (JC := JC) R p ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{m} R)).obj u.op)).app (op W))
  rw [← colimit.post_post, NatTrans.comp_app]
  apply IsIso.comp_isIso'
  · infer_instance
  · change IsIso ((colimit.post F (cohomologyPresheafFunctor (JC := JC) R p)).app
      (op (u.obj W)))
    exact hiso g hg

set_option backward.isDefEq.respectTransparency false in
/-- A criterion stated directly for ordinary derived module evaluation. This is the
form consumed by object-cohomology colimit theorems: the input compares the actual
`colimit.post` over `u(W)`, rather than a separately chosen cohomology isomorphism. -/
theorem colimitComparison_isIso_of_derivedEvaluation_cover
    [JD.WEqualsLocallyBijective (ModuleCat.{m} R)]
    (F : I ⥤ Sheaf JC (ModuleCat.{m} R)) (p : ℕ)
    (hcover : ∀ V : D, ∃ S : Presieve V,
      Sieve.generate S ∈ JD V ∧ ∀ ⦃W : D⦄ (g : W ⟶ V), S g →
        IsIso (colimit.post F
          ((sheafToPresheaf JC (ModuleCat.{m} R) ⋙
            (evaluation Cᵒᵖ (ModuleCat.{m} R)).obj (op (u.obj W))).rightDerived p))) :
    IsIso (colimitComparison (JD := JD) R u F p) := by
  apply colimitComparison_isIso_of_objectwise_cover R u F p
  intro V
  obtain ⟨S, hS, hiso⟩ := hcover V
  refine ⟨S, hS, fun {W} g hg ↦ ?_⟩
  let E := (evaluation Cᵒᵖ (ModuleCat.{m} R)).obj (op (u.obj W))
  let Q := cohomologyPresheafFunctor (JC := JC) R p
  let H := (sheafToPresheaf JC (ModuleCat.{m} R) ⋙ E).rightDerived p
  letI : IsIso (colimit.post F H) := hiso g hg
  letI : PreservesColimit F H := preservesColimit_of_isIso_post (F := F) (G := H)
  letI : PreservesColimit F (Q ⋙ E) :=
    preservesColimit_of_natIso F (evaluationIso R (u.obj W) p).symm
  letI : IsIso (colimit.post (F ⋙ Q) E ≫ E.map (colimit.post F Q)) := by
    rw [colimit.post_post]
    infer_instance
  exact IsIso.of_isIso_comp_left (colimit.post (F ⋙ Q) E) (E.map (colimit.post F Q))

end CategoryTheory.Sheaf.HigherDirectImage.ModuleCoefficients
