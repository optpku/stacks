module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Point.Map
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Sites.FiniteRefinement
public import ReasLib.CategoryTheory.Sites.Point.SeparatingSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Enough points and indexed point families

This module supplies the indexed-family interface to the canonical
`GrothendieckTopology.HasEnoughPoints` and
`ObjectProperty.IsConservativeFamilyOfPoints` owners.  It also records the
stalkwise tests and the cover-local criterion that are useful when constructing
enough points on a site.
-/

@[expose] public section

open CategoryTheory Limits

universe u v w w' w''

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

-- Derive preservation of zero morphisms from the stalk adjunction, so elaborating
-- exactness statements does not specialize their independent `LocallySmall` universe.
attribute [local instance 2000] Functor.preservesZeroMorphisms_of_isLeftAdjoint

namespace PointFamily

/-- An indexed family of points is conservative precisely when its stalk functors jointly
reflect isomorphisms. -/
theorem isConservative_iff
    {ι : Type w'} (p : ι → Point.{w} J) :
    (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints ↔
      ∀ ⦃F G : Sheaf J (Type w)⦄ (f : F ⟶ G),
        (∀ i : ι, IsIso ((p i).sheafFiber.map f)) → IsIso f := by
  constructor
  · intro hP F G f hf
    letI : ∀ Φ : (ObjectProperty.ofObj p).FullSubcategory,
        IsIso (Φ.obj.sheafFiber.map f) := by
      intro Φ
      obtain ⟨i, hi⟩ := (ObjectProperty.ofObj_iff p Φ.obj).1 Φ.property
      rw [← hi]
      exact hf i
    exact hP.jointlyReflectIsomorphisms_type.isIso f
  · intro hP
    constructor
    constructor
    intro F G f hf
    exact hP f (fun i ↦ hf ⟨p i, ⟨i⟩⟩)

/-- The stalk functors of an indexed conservative family jointly reflect isomorphisms. -/
theorem jointlyReflectsIsomorphisms
    {ι : Type w'} (p : ι → Point.{w} J)
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints) :
    JointlyReflectIsomorphisms
      (fun i : ι ↦ ((p i).sheafFiber : Sheaf J (Type w) ⥤ Type w)) := by
  constructor
  intro F G f hf
  exact (isConservative_iff p).1 hP f hf

section Stalkwise

variable [LocallySmall.{w} C]
variable {ι : Type w'} (p : ι → Point.{w} J)
variable {F G : Sheaf J (Type w)}

/-- Stalkwise injectivity along a conservative indexed family implies that a sheaf map is mono. -/
theorem mono_of_stalkwise_injective
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (f : F ⟶ G)
    (hf : ∀ i : ι, Function.Injective ((p i).sheafFiber.map f)) :
    Mono f := by
  letI : ∀ i : ι, Mono ((p i).sheafFiber.map f) :=
    fun i ↦ (mono_iff_injective _).2 (hf i)
  exact (jointlyReflectsIsomorphisms p hP).mono f

/-- Stalkwise surjectivity along a conservative indexed family implies that a sheaf map is epi. -/
theorem epi_of_stalkwise_surjective
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (f : F ⟶ G)
    (hf : ∀ i : ι, Function.Surjective ((p i).sheafFiber.map f)) :
    Epi f := by
  letI : ∀ i : ι, Epi ((p i).sheafFiber.map f) :=
    fun i ↦ (epi_iff_surjective _).2 (hf i)
  exact (jointlyReflectsIsomorphisms p hP).jointlyFaithful.jointlyReflectEpimorphisms.epi f

/-- Maps of sheaves are equal when they agree after applying every stalk functor in a conservative
indexed family. -/
theorem hom_ext_of_stalkwise
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    {f g : F ⟶ G}
    (hfg : ∀ i : ι, (p i).sheafFiber.map f = (p i).sheafFiber.map g) :
    f = g := by
  exact (jointlyReflectsIsomorphisms p hP).jointlyFaithful.map_injective hfg

variable {K : Type w''} [Category K] [FinCategory K]
variable {D : K ⥤ Sheaf J (Type w)}

/-- A cone on a finite sheaf diagram is limiting exactly when all stalkwise cones for a
conservative indexed family are limiting. -/
theorem isLimit_iff_stalkwise
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (c : Cone D) :
    Nonempty (IsLimit c) ↔
      ∀ i : ι, Nonempty (IsLimit ((p i).sheafFiber.mapCone c)) := by
  classical
  constructor
  · rintro ⟨hc⟩ i
    exact ⟨isLimitOfPreserves (p i).sheafFiber hc⟩
  · intro hc
    exact ⟨(jointlyReflectsIsomorphisms p hP).jointlyReflectsLimit
      (fun i ↦ (hc i).some)⟩

/-- A cocone on a finite sheaf diagram is colimiting exactly when all stalkwise cocones for a
conservative indexed family are colimiting. -/
theorem isColimit_iff_stalkwise
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      ∀ i : ι, Nonempty (IsColimit ((p i).sheafFiber.mapCocone c)) := sorry

end Stalkwise

-- Keep the proof independent of the section's `LocallySmall` universe parameter.
private theorem exact_iff_stalkwise_aux
    {I : Type w'} (p : I → J.Point)
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})) :
    S.Exact ↔ ∀ i : I, (S.map (p i).sheafFiber).Exact := by
  letI : LocallySmall.{max u v} C := locallySmall_max.{u}
  rw [(hP.jointlyReflectIsomorphisms AddCommGrpCat).exact_iff S]
  constructor
  · intro h i
    exact h ⟨p i, ⟨i⟩⟩
  · intro h Φ
    obtain ⟨i, hi⟩ := (ObjectProperty.ofObj_iff p Φ.obj).1 Φ.property
    rw [← hi]
    exact h i

section Exactness

variable [LocallySmall C]

/-- Lemma 18.14.4 (1): a conservative indexed family of points detects exact short complexes
of abelian sheaves stalkwise. -/
@[stacks 05V3 "conservative family"]
theorem exact_iff_stalkwise
    {I : Type w'} (p : I → J.Point)
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints)
    (S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})) :
    S.Exact ↔ ∀ i : I, (S.map (p i).sheafFiber).Exact := by
  exact exact_iff_stalkwise_aux p hP S

end Exactness

/-- An indexed family of points is conservative exactly when its germs distinguish unequal local
sections of every set-valued sheaf. -/
theorem isConservative_iff_separatingSections
    {ι : Type w'} (p : ι → Point.{w} J)
    [LocallySmall.{w} C] [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] :
    (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints ↔
      ∀ ⦃F : Sheaf J (Type w)⦄ (U : C) (s t : F.obj.obj (Opposite.op U)),
        s ≠ t →
          ∃ i : ι, ∃ x : (p i).fiber.obj U,
            (p i).toPresheafFiber U x F.obj s ≠ (p i).toPresheafFiber U x F.obj t := by
  classical
  constructor
  · intro hP F U s t hst
    by_contra h
    push Not at h
    let H := (presheafToSheaf J (Type w)).obj (shrinkYoneda.{w}.obj U)
    let a : H ⟶ F := ⟨CategoryTheory.sheafifyLift J (shrinkYonedaEquiv.symm s) F.property⟩
    let b : H ⟶ F := ⟨CategoryTheory.sheafifyLift J (shrinkYonedaEquiv.symm t) F.property⟩
    have hab : a = b := by
      apply hom_ext_of_stalkwise p hP
      intro i
      change (p i).presheafFiber.map a.hom = (p i).presheafFiber.map b.hom
      apply (cancel_epi ((p i).presheafFiber.map
        (CategoryTheory.toSheafify J (shrinkYoneda.{w}.obj U)))).1
      simp only [← Functor.map_comp, a, b, CategoryTheory.toSheafify_sheafifyLift]
      apply (cancel_epi ((p i).shrinkYonedaCompPresheafFiberIso.inv.app U)).1
      ext x
      change (p i).presheafFiber.map (shrinkYonedaEquiv.symm s)
          ((p i).shrinkYonedaCompPresheafFiberIso.inv.app U x) =
        (p i).presheafFiber.map (shrinkYonedaEquiv.symm t)
          ((p i).shrinkYonedaCompPresheafFiberIso.inv.app U x)
      rw [(p i).shrinkYonedaCompPresheafFiberIso_inv_app_toPresheafFiber,
        (p i).toPresheafFiber_naturality_apply,
        (p i).toPresheafFiber_naturality_apply]
      change (p i).toPresheafFiber U x F.obj
          (shrinkYonedaEquiv (shrinkYonedaEquiv.symm s)) =
        (p i).toPresheafFiber U x F.obj
          (shrinkYonedaEquiv (shrinkYonedaEquiv.symm t))
      simpa only [Equiv.apply_symm_apply] using h i x
    apply hst
    apply shrinkYonedaEquiv.symm.injective
    have hab' := congrArg
      (fun f : H ⟶ F ↦ CategoryTheory.toSheafify J (shrinkYoneda.{w}.obj U) ≫ f.hom) hab
    simpa only [a, b, CategoryTheory.toSheafify_sheafifyLift] using hab'
  · intro hsep
    have hfaith : JointlyFaithful
        (fun i : ι ↦ ((p i).sheafFiber : Sheaf J (Type w) ⥤ Type w)) := by
      constructor
      intro F G f g hfg
      apply Sheaf.hom_ext
      ext U s
      by_contra h
      obtain ⟨i, x, hx⟩ := hsep U.unop (f.hom.app U s) (g.hom.app U s) h
      apply hx
      rw [← (p i).toPresheafFiber_naturality_apply,
        ← (p i).toPresheafFiber_naturality_apply]
      exact congrArg (fun k ↦ k ((p i).toPresheafFiber U.unop x F.obj s)) (hfg i)
    apply (isConservative_iff p).2
    intro F G f hf
    letI := hf
    exact hfaith.jointlyReflectsIsomorphisms.isIso f

end PointFamily

namespace HasEnoughPoints

-- Keep the proof independent of the section's `LocallySmall` universe parameter.
private theorem exact_iff_stalkwise_aux
    [HasEnoughPoints.{max u v} J]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})) :
    S.Exact ↔ ∀ p : J.Point, (S.map p.sheafFiber).Exact := by
  letI : LocallySmall.{max u v} C := locallySmall_max.{u}
  constructor
  · intro hS p
    exact hS.map p.sheafFiber
  · intro hS
    obtain ⟨P, _, hP⟩ := HasEnoughPoints.exists_objectProperty J
    exact ((hP.jointlyReflectIsomorphisms AddCommGrpCat).exact_iff S).2
      (fun Φ ↦ hS Φ.obj)

section Stalkwise

variable [LocallySmall C]

/-- Lemma 18.14.4 (2): on a site with enough points, exactness of a short complex of abelian
sheaves is equivalent to exactness on every stalk. -/
@[stacks 05V3 "enough points"]
theorem exact_iff_stalkwise
    [HasEnoughPoints.{max u v} J]
    (S : ShortComplex (Sheaf J AddCommGrpCat.{max u v})) :
    S.Exact ↔ ∀ p : J.Point, (S.map p.sheafFiber).Exact := by
  exact exact_iff_stalkwise_aux S

end Stalkwise

/-- A site has enough points exactly when it admits a small indexed conservative family of points. -/
theorem iff_exists_indexedConservativeFamily :
    HasEnoughPoints.{w} J ↔
      ∃ (ι : Type w) (p : ι → Point.{w} J),
        (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints := by
  classical
  constructor
  · intro hJ
    letI := hJ
    obtain ⟨P, hsmall, hP⟩ := HasEnoughPoints.exists_objectProperty J
    letI := hsmall
    let p : Shrink.{w} (Subtype P) → Point.{w} J :=
      fun i ↦ ((equivShrink (Subtype P)).symm i).val
    refine ⟨Shrink.{w} (Subtype P), p, ?_⟩
    have hp : ObjectProperty.ofObj p = P := by
      funext q
      apply propext
      constructor
      · rintro ⟨i⟩
        exact ((equivShrink (Subtype P)).symm i).property
      · intro hq
        have hi := (equivShrink (Subtype P)).symm_apply_apply ⟨q, hq⟩
        exact (ObjectProperty.ofObj_iff p q).2
          ⟨equivShrink (Subtype P) ⟨q, hq⟩, congrArg Subtype.val hi⟩
    rw [hp]
    exact hP
  · rintro ⟨ι, p, hP⟩
    exact ⟨ObjectProperty.ofObj p, inferInstance, hP⟩

/-- Extract a small indexed conservative family from an enough-points hypothesis. -/
theorem exists_indexedConservativeFamily
    (hJ : HasEnoughPoints.{w} J) :
    ∃ (ι : Type w) (p : ι → Point.{w} J),
      (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints := by
  exact iff_exists_indexedConservativeFamily.mp hJ

/-- A small indexed conservative family supplies enough points on its ambient site. -/
theorem of_indexedConservativeFamily
    {ι : Type w} (p : ι → Point.{w} J)
    (hP : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints) :
    HasEnoughPoints.{w} J := by
  exact iff_exists_indexedConservativeFamily.mpr ⟨ι, p, hP⟩

/-- A covering family whose slice sites all have enough points supplies enough points on the
ambient site. -/
theorem of_coversTop
    [LocallySmall.{w} C]
    {ι : Type w} (U : ι → C) (hU : J.CoversTop U)
    (hlocal : ∀ i : ι, HasEnoughPoints.{w} (J.over (U i))) :
    HasEnoughPoints.{w} J := by
  classical
  choose I p hp using fun i ↦ exists_indexedConservativeFamily (hlocal i)
  let q : (Σ i, I i) → Point.{w} J :=
    fun j ↦ (p j.1 j.2).map (Over.forget (U j.1)) J
  apply of_indexedConservativeFamily q
  apply (PointFamily.isConservative_iff q).2
  intro F G f hf
  have hres (i : ι) : IsIso ((J.overPullback (Type w) (U i)).map f) := by
    apply (PointFamily.isConservative_iff (p i)).1 (hp i)
    intro j
    exact (NatIso.isIso_map_iff
      ((p i j).sheafFiberMapIso (Over.forget (U i)) J (Type w)) f).1 (hf ⟨i, j⟩)
  have hbij (X : Cᵒᵖ) (i : ι) (g : X.unop ⟶ U i) :
      Function.Bijective (f.hom.app X) := by
    letI := hres i
    haveI : IsIso (f.hom.app X) :=
      inferInstanceAs (IsIso (((J.overPullback (Type w) (U i)).map f).hom.app
        (Opposite.op (Over.mk g))))
    exact (isIso_iff_bijective _).1 inferInstance
  apply (Sheaf.isLocallyBijective_iff_isIso f).1
  constructor
  · constructor
    intro X s t hst
    apply J.superset_covering _ (hU X.unop)
    rintro Y g ⟨i, ⟨a⟩⟩
    apply (hbij (Opposite.op Y) i a).1
    rw [f.hom.naturality_apply, f.hom.naturality_apply, hst]
  · constructor
    intro X s
    apply J.superset_covering _ (hU X)
    rintro Y g ⟨i, ⟨a⟩⟩
    exact (hbij (Opposite.op Y) i a).2 (G.obj.map g.op s)

/-- A covering family whose slice sites have finite limits and finite refinements has enough
points on the ambient site. -/
theorem of_coversTop_of_slice_finiteRefinement
    [LocallySmall.{max (u + 1) (v + 1)} C]
    {ι : Type (max (u + 1) (v + 1))} (U : ι → C) (hU : J.CoversTop U)
    [∀ i : ι, HasFiniteLimits (Over (U i))]
    (hfinite : ∀ i : ι, ∀ X : Over (U i),
      (J.over (U i)).HasFiniteRefinement X) :
    HasEnoughPoints.{max (u + 1) (v + 1)} J := by
  apply of_coversTop U hU
  intro i
  exact HasFiniteRefinement.hasEnoughPoints.{max (u + 1) (v + 1)} (hfinite i)

end HasEnoughPoints

end CategoryTheory.GrothendieckTopology
