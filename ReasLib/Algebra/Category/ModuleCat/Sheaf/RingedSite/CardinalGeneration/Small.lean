module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CardinalGeneration
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# Smallness of cardinal-generated module sheaves

Cardinal-bounded local generation is invariant under isomorphism and defines an essentially
small object property. Consequently, its isomorphism classes admit a set of representatives.
-/

@[expose] public section

open CategoryTheory

universe u v w

private theorem hasSheafifySmallSite (D : Type w) [SmallCategory D]
    (K : GrothendieckTopology D) : HasSheafify K AddCommGrpCat.{w} := by
  infer_instance

private theorem wEqualsLocallyBijectiveSmallSite (D : Type w) [SmallCategory D]
    (K : GrothendieckTopology D) : K.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  letI := hasSheafifySmallSite D K
  infer_instance

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Cardinal-bounded local generation is equivalent for isomorphic module sheaves. -/
theorem isKappaGenerated_iff_of_iso {M N : SheafOfModules.{w} R}
    (e : M ≅ N) (κ : Cardinal.{w}) :
    M.IsKappaGenerated κ ↔ N.IsKappaGenerated κ := by
  suffices h : ∀ {M N : SheafOfModules.{w} R}, (M ≅ N) →
      M.IsKappaGenerated κ → N.IsKappaGenerated κ from ⟨h e, h e.symm⟩
  intro M N e ⟨q, hq⟩
  refine ⟨{
    I := q.I
    X := q.X
    coversTop := q.coversTop
    generators i := (q.generators i).ofEpi (e.hom.over (q.X i)) }, hq⟩

/-- Cardinal-bounded local generation is invariant under isomorphism. -/
instance isKappaGenerated_isClosedUnderIsomorphisms (κ : Cardinal.{w}) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun M : SheafOfModules.{w} R => M.IsKappaGenerated κ) where
  of_iso e h := (isKappaGenerated_iff_of_iso e κ).mp h

omit [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Equality after restricting to a family covering the final object implies
equality of module-sheaf maps. -/
theorem hom_ext_of_coversTop_over {M N : SheafOfModules.{w} R}
    {I : Type*} (U : I → C) (hU : J.CoversTop U) (f g : M ⟶ N)
    (h : ∀ i, f.over (U i) = g.over (U i)) : f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hN : Presheaf.IsSheaf J
      (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat) :=
    Presheaf.isSheaf_comp_of_isSheaf J N.val.presheaf _ N.isSheaf
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp hN).isSeparated _ (hU V.unop)).ext
  rintro W a ⟨i, ⟨b⟩⟩
  have hw := congrArg (fun k => k.val.app (Opposite.op (Over.mk b)) (M.val.map a.op x)) (h i)
  exact (PresheafOfModules.naturality_apply f.val a.op x).symm.trans
    (hw.trans (PresheafOfModules.naturality_apply g.val a.op x))

namespace IsKappaGenerated

/-- Cardinal-generated module sheaves form an essentially small object property relative to the
universe `max u v w` of the site and of the section modules, so their isomorphism classes are
indexed by a type in that universe (rather than in the larger universe of all module sheaves). -/
instance essentiallySmall (κ : Cardinal.{w}) :
    ObjectProperty.EssentiallySmall.{max u v w}
      (fun M : SheafOfModules.{w} R => M.IsKappaGenerated κ) := by
  let E := equivSmallModel.{max u v w} C
  let K := E.inverse.inducedTopology J
  haveI : HasSheafify K AddCommGrpCat.{max u v w} :=
    hasSheafifySmallSite (SmallModel.{max u v w} C) K
  haveI : K.WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    wEqualsLocallyBijectiveSmallSite (SmallModel.{max u v w} C) K
  letI : HasSheafify J AddCommGrpCat.{max u v w} :=
    E.hasSheafify J K AddCommGrpCat.{max u v w}
  letI : J.WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v,
      max u v w, u, (max u v w) + 1, max u v w} J
  let P : ObjectProperty (SheafOfModules.{w} R) := fun M => M.IsKappaGenerated κ
  let F := UniverseLift.FixedCoefficients.functor.{w, w, max u v} R
  let Q : ObjectProperty (SheafOfModules.{max u v w} R) :=
    .ofObj (fun c : RingedSite.CardinalGeneration.PresentationCode R κ => c.reconstructed)
  have hmap : ObjectProperty.EssentiallySmall.{max u v w} (P.map F) := by
    apply ObjectProperty.EssentiallySmall.of_le (Q := Q.isoClosure)
    rintro N ⟨M, ⟨q, hq⟩, ⟨e⟩⟩
    exact ⟨_, ⟨RingedSite.CardinalGeneration.PresentationCode.ofLocalGenerators q hq⟩,
      ⟨e.symm ≪≫
        (RingedSite.CardinalGeneration.PresentationCode.localGeneratorsReconstructedIso q hq).symm⟩⟩
  apply ObjectProperty.EssentiallySmall.of_functor P F hmap
  intro Y
  by_cases h : ∃ M, P M ∧ Nonempty (F.obj M ≅ Y)
  · obtain ⟨M, hM, ⟨eM⟩⟩ := h
    refine { exists_small_le' := ⟨(fun N => N = M), ?_, ?_⟩ }
    · haveI : Subsingleton {N : SheafOfModules.{w} R // N = M} := by
        constructor
        rintro ⟨_, rfl⟩ ⟨_, rfl⟩
        rfl
      exact small_subsingleton _
    · rintro N ⟨hN, ⟨eN⟩⟩
      exact ⟨M, rfl,
        ⟨(UniverseLift.FixedCoefficients.fullyFaithfulFunctor.{w, w, max u v} R).preimageIso
          (eN ≪≫ eM.symm)⟩⟩
  · refine { exists_small_le' := ⟨(fun _ => False), ?_, ?_⟩ }
    · haveI : Subsingleton {M : SheafOfModules.{w} R // False} :=
        ⟨fun x _ => x.property.elim⟩
      exact small_subsingleton _
    · rintro M ⟨hM, eM⟩
      exact (h ⟨M, hM, eM⟩).elim

/-- There is a family of cardinal-generated module sheaves, indexed by a type in the universe
`max u v w`, such that every cardinal-generated module sheaf is isomorphic to one of them. -/
theorem exists_set_representatives (κ : Cardinal.{w}) :
    ∃ (T : Type (max u v w)) (F : T → SheafOfModules.{w} R),
      (∀ t, (F t).IsKappaGenerated κ) ∧
      ∀ M : SheafOfModules.{w} R, M.IsKappaGenerated κ →
        ∃ t, Nonempty (F t ≅ M) :=
  ObjectProperty.EssentiallySmall.exists_family_representatives
    (fun M : SheafOfModules.{w} R => M.IsKappaGenerated κ)

end IsKappaGenerated

end SheafOfModules
