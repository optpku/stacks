module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Presentation
public import Mathlib.CategoryTheory.Presentable.ColimitPresentation
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.IndEtale.Basic

@[expose] public section

/-!
# Filtered colimits of ind-etale ring maps

This module owns the categorical closure properties of
`RingHom.IndEtale.Raw`. It deliberately exposes only the
presentation and closure interfaces that downstream consumers need, rather
than a particular pair-stage construction of their proofs.

@stack 0BSJ
-/

open CategoryTheory Limits MorphismProperty
open CommRingCat CommRingCat.Hom

universe u v w

namespace CommRingCat.IndEtaleColimit

/-- Recognize the specified filtered ring cocone by coverage and relations.
The descent map is obtained from the standard colimit in a sufficiently large
universe and the inverse of its specified, bijective comparison map. -/
noncomputable def isColimitOfCoverage
    {J : Type v} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ CommRingCat.{u}} (c : Cocone F)
    (hsurj : ∀ z : c.pt, ∃ i a, (c.ι.app i).hom a = z)
    (hrel : ∀ i j (a : F.obj i) (b : F.obj j),
      (c.ι.app i).hom a = (c.ι.app j).hom b →
        ∃ (k : J) (f : i ⟶ k) (g : j ⟶ k),
          (F.map f).hom a = (F.map g).hom b) : IsColimit c := by
  let L := liftFunctor.{u, max v w}
  letI : HasColimitsOfSize.{w, v} CommRingCat.{max u v w} :=
    hasColimitsOfSizeShrink.{w, v, max u v w, max u v w} _
  letI : PreservesFilteredColimitsOfSize.{w, v}
      (forget CommRingCat.{max u v w}) :=
    preservesFilteredColimitsOfSize_shrink.{v, max u v w, w, max u v w} _
  letI : L.Full := fullyFaithfulLiftFunctor.full
  letI : L.Faithful := fullyFaithfulLiftFunctor.faithful
  let D := F ⋙ L
  let t := L.mapCocone c
  let h := colimit.isColimit D
  let comparison := h.desc t
  have hfac (i : J) (a : F.obj i) :
      comparison.hom ((colimit.ι D i).hom (ULift.up a)) =
        ULift.up ((c.ι.app i).hom a) :=
    congrArg (fun f => f.hom (ULift.up a)) (h.fac t i)
  have htype := isColimitOfPreserves (forget CommRingCat) h
  have hbij : Function.Bijective comparison := by
    constructor
    · intro x y hxy
      obtain ⟨i, a, rfl⟩ := Types.jointly_surjective_of_isColimit htype x
      obtain ⟨j, b, rfl⟩ := Types.jointly_surjective_of_isColimit htype y
      change comparison.hom ((colimit.ι D i).hom (ULift.up a.down)) =
        comparison.hom ((colimit.ι D j).hom (ULift.up b.down)) at hxy
      rw [hfac, hfac] at hxy
      obtain ⟨k, f, g, heq⟩ := hrel i j a.down b.down
        (congrArg ULift.down hxy)
      apply (Types.FilteredColimit.isColimit_eq_iff _ htype).mpr
      exact ⟨k, f, g, congrArg ULift.up heq⟩
    · intro z
      obtain ⟨i, a, ha⟩ := hsurj z.down
      exact ⟨(colimit.ι D i).hom (ULift.up a), (hfac i a).trans (congrArg ULift.up ha)⟩
  letI : IsIso comparison := (ConcreteCategory.isIso_iff_bijective comparison).mpr hbij
  exact isColimitOfReflects L (h.ofPointIso (t := t))

end CommRingCat.IndEtaleColimit

namespace CommAlgCat.IndEtaleColimit

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Recover the algebra universal property from the specified underlying ring
universal property. Scalar compatibility is checked on any stage, only in Prop. -/
noncomputable def ofRingIsColimit
    {R : Type u} [CommRing R] {J : Type v} [Category.{w} J] [Nonempty J]
    {F : J ⥤ CommAlgCat.{u} R} (c : Cocone F)
    (h : IsColimit ((forget₂ (CommAlgCat R) CommRingCat).mapCocone c)) :
    IsColimit c where
  desc s := CommAlgCat.ofHom
    { toRingHom := (h.desc ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)).hom
      commutes' := fun r => by
        obtain ⟨i⟩ := ‹Nonempty J›
        have hf := congrArg (fun f => f.hom (algebraMap R (F.obj i) r))
          (h.fac ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s) i)
        change (h.desc ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)).hom
            ((c.ι.app i).hom (algebraMap R (F.obj i) r)) =
          (s.ι.app i).hom (algebraMap R (F.obj i) r) at hf
        rw [(c.ι.app i).hom.commutes, (s.ι.app i).hom.commutes] at hf
        exact hf }
  fac s i := by
    apply CommAlgCat.hom_ext
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom
      (h.fac ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s) i)
  uniq s m hm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.coe_ringHom_injective
    exact congrArg CommRingCat.Hom.hom (h.uniq
      ((forget₂ (CommAlgCat R) CommRingCat).mapCocone s)
      (CommRingCat.ofHom m.hom.toRingHom)
      (fun i => congrArg (fun f => CommRingCat.ofHom f.hom.toRingHom) (hm i)))

end CommAlgCat.IndEtaleColimit

namespace RingHom

namespace IndEtale.Raw

section

variable {R : Type u} [CommRing R]

/-- An ind-etale morphism in the under-category admits a filtered presentation
by etale under-objects. -/
@[stacks 0BSJ "ind-etale presentation"]
theorem under_presentation {S : Under (CommRingCat.of R)}
    (hS : ind.{v, u, u + 1} CommRingCat.etale S.hom) :
    ∃ (K : Type v) (_ : SmallCategory K) (_ : IsFiltered K)
      (pres : ColimitPresentation K S), ∀ k, CommRingCat.etale (pres.diag.obj k).hom := by
  have hS' : ObjectProperty.ind.{v} CommRingCat.etale.underObj
      (CategoryTheory.Under.mk S.hom) :=
    (MorphismProperty.ind_iff_ind_underMk (P := CommRingCat.etale)
      (f := S.hom)).mp hS
  obtain ⟨K, hKsmall, hKfiltered, pres, hpres⟩ := hS'
  refine ⟨K, hKsmall, hKfiltered, ?_, ?_⟩
  · cases S
    exact pres
  · intro k
    cases S
    exact hpres k

section StageInterfaces

variable {J : Type v} [Category.{v} J] [IsFiltered J]

/-- The actual ring hom carried by a stage of a filtered presentation in an
under-category.  This is the underlying map of the supplied cocone component;
no stage or map is selected by this definition. -/
def stageToTarget {S : Under (CommRingCat.of R)} {K : Type v} [SmallCategory K]
    (pres : ColimitPresentation K S) (k : K) :
    (pres.diag.obj k).right →+* S.right :=
  (pres.ι.app k).right.hom

/-- The stage map is definitionally the original colimit-presentation
component after forgetting the `Under` wrapper. -/
@[simp]
theorem stageToTarget_eq_component {S : Under (CommRingCat.of R)} {K : Type v}
    [SmallCategory K] (pres : ColimitPresentation K S) (k : K) :
    stageToTarget pres k = (pres.ι.app k).right.hom := rfl

/-- The canonical scalar structure on a presentation stage, obtained from its
`Under` structure map. -/
@[reducible] def stageAlgebra {S : Under (CommRingCat.of R)} {K : Type v} [SmallCategory K]
    (pres : ColimitPresentation K S) (k : K) :
    Algebra (CommRingCat.of R) (pres.diag.obj k).right :=
  RingHom.toAlgebra (pres.diag.obj k).hom.hom

/-- The canonical scalar structure on an `Under R` target. -/
@[reducible] def targetAlgebra (S : Under (CommRingCat.of R)) :
    Algebra (CommRingCat.of R) S.right :=
  RingHom.toAlgebra S.hom.hom

/-- The same stage map as an `R`-algebra homomorphism. -/
def stageToTargetAlgHom {S : Under (CommRingCat.of R)} {K : Type v} [SmallCategory K]
    (pres : ColimitPresentation K S) (k : K) :
    @AlgHom (CommRingCat.of R) (pres.diag.obj k).right S.right
      _ _ _ (stageAlgebra pres k) (targetAlgebra S) :=
  CommRingCat.toAlgHom (pres.ι.app k)

/-- The stage map as a morphism in `CommAlgCat`, with the scalar structures
made explicit so that no coercion hides the target object. -/
def stageToTargetCommAlgCat {S : Under (CommRingCat.of R)} {K : Type v}
    [SmallCategory K] (pres : ColimitPresentation K S) (k : K) :
    @CommAlgCat.of R _ (pres.diag.obj k).right _ (stageAlgebra pres k) ⟶
      @CommAlgCat.of R _ S.right _ (targetAlgebra S) := by
  letI := stageAlgebra pres k
  letI := targetAlgebra S
  let f : @AlgHom (CommRingCat.of R) (pres.diag.obj k).right S.right
      _ _ _ (stageAlgebra pres k) (targetAlgebra S) :=
    stageToTargetAlgHom pres k
  exact CommAlgCat.ofHom f

/-- Transport a presentation point through a specified isomorphism of
`Under`-objects and expose the resulting map to the concrete target ring. -/
def stageToTargetOfIso {S T : Under (CommRingCat.of R)} {K : Type v} [SmallCategory K]
    (pres : ColimitPresentation K S) (e : S ≅ T) (k : K) :
    (pres.diag.obj k).right →+* T.right :=
  (pres.ι.app k ≫ e.hom).right.hom

@[simp]
theorem stageToTargetOfIso_eq_component {S T : Under (CommRingCat.of R)} {K : Type v}
    [SmallCategory K] (pres : ColimitPresentation K S) (e : S ≅ T) (k : K) :
    stageToTargetOfIso pres e k = (pres.ι.app k ≫ e.hom).right.hom := rfl

/-- The transported stage map as an `R`-algebra homomorphism. -/
def stageToTargetOfIsoAlgHom {S T : Under (CommRingCat.of R)} {K : Type v}
    [SmallCategory K] (pres : ColimitPresentation K S) (e : S ≅ T) (k : K) :
    @AlgHom (CommRingCat.of R) (pres.diag.obj k).right T.right
      _ _ _ (stageAlgebra pres k) (targetAlgebra T) :=
  CommRingCat.toAlgHom (pres.ι.app k ≫ e.hom)

/-- The transported stage map as a `CommAlgCat` morphism, using the named
canonical scalar structures on both endpoints. -/
def stageToTargetOfIsoCommAlgCat {S T : Under (CommRingCat.of R)} {K : Type v}
    [SmallCategory K] (pres : ColimitPresentation K S) (e : S ≅ T) (k : K) :
    @CommAlgCat.of R _ (pres.diag.obj k).right _ (stageAlgebra pres k) ⟶
      @CommAlgCat.of R _ T.right _ (targetAlgebra T) := by
  letI := stageAlgebra pres k
  letI := targetAlgebra T
  let f : @AlgHom (CommRingCat.of R) (pres.diag.obj k).right T.right
      _ _ _ (stageAlgebra pres k) (targetAlgebra T) :=
    stageToTargetOfIsoAlgHom pres e k
  exact CommAlgCat.ofHom f

/-- A finite-presentation `R`-algebra map factors through an actual stage of a
filtered `Under R`-cocone. -/
theorem exists_stage_factorization {S : Under (CommRingCat.of R)}
    (hS : S.hom.hom.FinitePresentation)
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    [PreservesColimit (F ⋙ Under.forget (CommRingCat.of R)) (forget CommRingCat)]
    (g : S ⟶ c.pt) :
    ∃ (j : J) (q : S ⟶ F.obj j), q ≫ c.ι.app j = g := by
  let D := F ⋙ Under.forget (CommRingCat.of R)
  let α : (Functor.const J).obj (CommRingCat.of R) ⟶ D :=
    { app := fun j ↦ (F.obj j).hom
      naturality := by
        intro i j f
        change (F.obj j).hom = (F.obj i).hom ≫ (F.map f).right
        exact (Under.w (F.map f)).symm }
  let c' := (Under.forget (CommRingCat.of R)).mapCocone c
  obtain ⟨j, q, hq, hq'⟩ :=
    RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
      (CommRingCat.of R) D α S.hom c'
      (PreservesColimit.preserves hc).some (by simpa using hS) g.right (by
        intro j
        exact (Under.w g).trans (Under.w (c.ι.app j)).symm)
  refine ⟨j, Under.homMk q hq, ?_⟩
  apply Under.UnderMorphism.ext
  exact hq'.symm

/-- Two factorizations from a finite-presentation `R`-algebra become equal at
a common later stage. -/
theorem exists_common_stage_eq {S : Under (CommRingCat.of R)}
    (hS : S.hom.hom.FinitePresentation)
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    [PreservesColimit (F ⋙ Under.forget (CommRingCat.of R)) (forget CommRingCat)]
    {i j : J} (q₁ : S ⟶ F.obj i) (q₂ : S ⟶ F.obj j)
    (h : q₁ ≫ c.ι.app i = q₂ ≫ c.ι.app j) :
    ∃ (k : J) (hik : i ⟶ k) (hjk : j ⟶ k),
      q₁ ≫ F.map hik = q₂ ≫ F.map hjk := by
  let D := F ⋙ Under.forget (CommRingCat.of R)
  let α : (Functor.const J).obj (CommRingCat.of R) ⟶ D :=
    { app := fun j ↦ (F.obj j).hom
      naturality := by
        intro i j f
        change (F.obj j).hom = (F.obj i).hom ≫ (F.map f).right
        exact (Under.w (F.map f)).symm }
  let c' := (Under.forget (CommRingCat.of R)).mapCocone c
  obtain ⟨k, hik, hjk, hk⟩ :=
    RingHom.EssFiniteType.exists_comp_map_eq_of_isColimit
      (CommRingCat.of R) D α S.hom c'
      (PreservesColimit.preserves hc).some
      (RingHom.FiniteType.of_finitePresentation hS).essFiniteType
      q₁.right (Under.w q₁) q₂.right (Under.w q₂)
      (congrArg Under.Hom.right h)
  exact ⟨k, hik, hjk, Under.UnderMorphism.ext hk⟩

end StageInterfaces

end

section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {J : Type v} [Category.{v} J] [IsFiltered J]

/-- A filtered colimit of ind-etale `R`-algebras is ind-etale over `R`. -/
@[stacks 0BSJ "filtered colimits of ind-etale maps"]
theorem of_isColimit
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ j, ind.{v, u, u + 1} CommRingCat.etale (F.obj j).hom) :
    ind.{v, u, u + 1} CommRingCat.etale c.pt.hom := sorry

/-- Arbitrary-universe ring-map form of filtered-colimit closure, transported
through a chosen identification of the colimit object with an `R`-algebra. -/
theorem algebraMap_of_isColimit
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    (e : c.pt ≅ Under.mk (CommRingCat.ofHom (algebraMap R A)))
    (hF : ∀ j, ind.{v, u, u + 1} CommRingCat.etale (F.obj j).hom) :
    RingHom.IndEtale.Raw.{u, u, v} (algebraMap R A) := sorry

end

section

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]

/-- Arbitrary-universe form of directed-colimit closure for ind-etale
commutative-ring maps. -/
theorem colimit_of_directed
    (F : I ⥤ Arrow CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ i, RingHom.IndEtale.Raw.{u, u, v} (hom (F.obj i).hom)) :
    RingHom.IndEtale.Raw.{u, u, v} (hom c.pt.hom) := sorry

end

end IndEtale.Raw

namespace IndEtale

section

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable {J : Type v} [Category.{v} J] [IsFiltered J]

/-- A filtered colimit of ind-etale `R`-algebras is ind-etale, in ring-map
form. -/
@[stacks 0BSJ "filtered colimits of ind-etale maps"]
theorem of_isColimit
    (F : J ⥤ Under (CommRingCat.of R)) (c : Cocone F) (hc : IsColimit c)
    (e : c.pt ≅ Under.mk (CommRingCat.ofHom (algebraMap R A)))
    (hF : ∀ j, (hom (F.obj j).hom).IndEtale) :
    (algebraMap R A).IndEtale := sorry

end

section

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirectedOrder I]

/-- The colimit map of a directed system of ind-etale commutative-ring maps is
ind-etale. -/
@[stacks 0GIM "directed colimits of ind-etale maps"]
theorem colimit_of_directed
    (F : I ⥤ Arrow CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c)
    (hF : ∀ i, (hom (F.obj i).hom).IndEtale) :
    (hom c.pt.hom).IndEtale := sorry

end

end IndEtale

end RingHom
