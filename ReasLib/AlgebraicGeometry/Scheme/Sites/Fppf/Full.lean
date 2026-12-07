module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.ChosenPresentation
public import ReasLib.CategoryTheory.Sites.QuasiCompact
public import ReasLib.CategoryTheory.Sites.FilteredColimits

/-!
# The full chosen big fppf site

All schemes form a chosen presentation with small fppf covering families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u w

namespace AlgebraicGeometry.ChosenBigFppfSite

/-- A presieve is a small fppf covering if it is the family of a universe-small fppf cover. -/
def smallCovering {target : Scheme.{u}} (family : Presieve target) : Prop :=
  ∃ cover : Scheme.Cover.{u} Scheme.fppfPrecoverage target,
    family = Presieve.ofArrows cover.X cover.f

/-- A singleton isomorphism is a small fppf covering. -/
theorem smallCovering_hasIsos {target source : Scheme.{u}} (arrow : source ⟶ target)
    [IsIso arrow] : smallCovering (Presieve.singleton arrow) :=
  sorry

/-- Pulling back a small fppf covering gives a small fppf covering. -/
theorem smallCovering_pullbacks {target source : Scheme.{u}} (arrow : source ⟶ target)
    (family : Presieve target) (covering : smallCovering family) :
    smallCovering (Presieve.pullbackArrows arrow family) :=
  sorry

/-- Composing small fppf coverings gives a small fppf covering. -/
theorem smallCovering_transitive {target : Scheme.{u}} (family : Presieve target)
    (refinement : ∀ ⦃source⦄ (arrow : source ⟶ target), family arrow → Presieve source)
    (covering : smallCovering family)
    (refinementCovering : ∀ ⦃source⦄ (arrow : source ⟶ target) (membership : family arrow),
      smallCovering (refinement arrow membership)) :
    smallCovering (family.bind refinement) :=
  sorry

/-- The pretopology on schemes whose covering presieves are small fppf covering families. -/
def smallPretopology : Pretopology Scheme.{u} where
  coverings := fun _ ↦ {family | smallCovering family}
  has_isos := fun {target source} arrow ↦
    smallCovering_hasIsos (target := target) (source := source) arrow
  pullbacks := fun {target source} arrow family covering ↦
    smallCovering_pullbacks (target := target) (source := source) arrow family covering
  transitive := fun {target} family refinement covering refinementCovering ↦
    smallCovering_transitive (target := target) family refinement covering refinementCovering

/-- The identity presentation of all schemes with small fppf covers satisfies the chosen-site laws. -/
theorem full_specification :
    IsChosenBigSite Scheme.fppfPrecoverage (Cat.of Scheme.{u})
      (inferInstanceAs (HasPullbacks Scheme.{u}))
      (𝟭 Scheme.{u}) Set.univ (fun _ ↦ {family | smallCovering family}) smallPretopology :=
  sorry

/-- The full chosen fppf presentation has all schemes, the identity functor, and small fppf covers. -/
def full : ChosenBigFppfSite.{u, u + 1} where
  carrier := Cat.of Scheme.{u}
  hasPullbacks := inferInstanceAs (HasPullbacks Scheme.{u})
  toScheme := 𝟭 Scheme.{u}
  fullyFaithful := Functor.FullyFaithful.id Scheme.{u}
  seedSchemes := Set.univ
  seedCoverings := fun _ ↦ {family | smallCovering family}
  pretopology := smallPretopology
  specification := full_specification

/-- Small fppf covering families generate the ordinary fppf topology.
An arbitrary covering family is refined by the small family indexed by target points. -/
theorem full_toGrothendieck : full.toGrothendieck = Scheme.fppfTopology := by
  letI : Scheme.JointlySurjective Scheme.fppfPrecoverage :=
    inferInstanceAs (Scheme.JointlySurjective
      (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)))
  change smallPretopology.toGrothendieck = Scheme.fppfPrecoverage.toGrothendieck
  apply le_antisymm
  · rintro X S ⟨R, ⟨E, rfl⟩, hRS⟩
    exact Scheme.fppfTopology.superset_covering
      ((Sieve.generate_le_iff _ _).2 hRS)
      (Precoverage.generate_mem_toGrothendieck E.mem₀)
  · apply Precoverage.toGrothendieck_le_iff_le_toPrecoverage.mpr
    intro X R hR
    obtain ⟨E, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hR
    refine ⟨(Scheme.Cover.ulift E).presieve₀, ⟨(Scheme.Cover.ulift E), rfl⟩, ?_⟩
    rintro Y g ⟨i⟩
    exact Sieve.le_generate _ _ _ (Presieve.ofArrows.mk (Scheme.Cover.idx E i))

/-- The slice topology of the full chosen presentation is the ordinary big fppf topology. -/
theorem full_bigTopology (base : Scheme.{u}) :
    full.bigTopology base = Scheme.fppfTopology.over base := by
  change (full.toGrothendieck).over base = _
  rw [full_toGrothendieck]
  rfl

/-- Definitional form of the slice topology attached to the chosen presentation. -/
theorem full_bigTopology_def (base : Scheme.{u}) :
    full.bigTopology base = (full.toGrothendieck).over base :=
  rfl

/-- Quasi-compactness for the full chosen presentation can be checked in the
ordinary big fppf topology. -/
theorem full_quasiCompactObject_iff (base : Scheme.{u}) (U : full.bigSite base) :
    (full.bigTopology base).QuasiCompactObject U ↔
      (Scheme.fppfTopology.over base).QuasiCompactObject U := by
  rw [full_bigTopology]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A geometrically quasi-compact test scheme is quasi-compact in the full big fppf site.
Flat morphisms locally of finite presentation are open; compactness selects finitely
many of their images from any covering family. -/
theorem full_quasiCompactObject (base : Scheme.{u}) (U : Over base)
    [CompactSpace U.left] : (full.bigTopology base).QuasiCompactObject U := by
  classical
  letI : (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)).HasIsos :=
    ⟨fun f _ ↦ Scheme.Hom.singleton_mem_fppfPrecoverage f⟩
  intro S
  have hS : Sieve.overEquiv U (S : Sieve U) ∈ Scheme.fppfTopology U.left := by
    have h := S.condition
    change Sieve.overEquiv U (S : Sieve U) ∈ full.toGrothendieck U.left at h
    rwa [full_toGrothendieck] at h
  have hS' : Sieve.overEquiv U (S : Sieve U) ∈
      (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)).toGrothendieck U.left := hS
  obtain ⟨R, hR, hRS⟩ :=
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hS'
  obtain ⟨E, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hR
  have hE := (Scheme.ofArrows_mem_precoverage_iff _).mp E.mem₀
  have hopen (i : E.I₀) : IsOpen (Set.range (E.f i)) := by
    letI : Flat (E.f i) := (hE.2 i).1
    letI : LocallyOfFinitePresentation (E.f i) := (hE.2 i).2
    exact (E.f i).isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i : E.I₀ ↦ Set.range (E.f i)) hopen (by
      intro x _
      obtain ⟨i, hi⟩ := hE.1 x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  let a : t → S.Arrow := fun i ↦
    ⟨Over.mk (E.f i.val ≫ U.hom), Over.homMk (E.f i.val),
      (Sieve.overEquiv_iff _ _).mp (hRS _ _ (Presieve.ofArrows.mk i.val))⟩
  have hcov : Sieve.ofArrows (fun i : t ↦ (a i).Y) (fun i ↦ (a i).f) ∈
      (full.bigTopology base) U := by
    change Sieve.overEquiv U (Sieve.ofArrows (fun i : t ↦ (a i).Y)
      (fun i ↦ (a i).f)) ∈ full.toGrothendieck U.left
    rw [full_toGrothendieck, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    change Presieve.ofArrows (fun i : t ↦ E.X i.val) (fun i ↦ E.f i.val) ∈
      Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) U.left
    apply (Scheme.ofArrows_mem_precoverage_iff _).mpr
    refine ⟨fun x ↦ ?_, fun i ↦ hE.2 i.val⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hit, hi⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i, hit⟩, hi⟩
  refine ⟨Set.range a, Set.finite_range a, (full.bigTopology base).superset_covering ?_ hcov⟩
  apply (Sieve.generate_le_iff _ _).2
  rintro V f ⟨i⟩
  exact Sieve.ofArrows_mk _ _ (⟨a i, Set.mem_range_self i⟩ : Set.range a)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A section of a monic filtered colimit on a quasi-compact test scheme is
represented at one stage of that same diagram, through its canonical colimit map. -/
theorem full_exists_stage_section_of_mono (base : Scheme.{u})
    {I : Type w} [Category I] [Small.{u + 1} I] [IsFiltered I]
    [HasWeakSheafify (full.bigTopology base) (Type (u + 1))]
    (F : I ⥤ Sheaf (full.bigTopology base) (Type (u + 1)))
    (U : Over base) [CompactSpace U.left]
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (F.map f))
    (s : (colimit F).obj.obj (Opposite.op U)) :
    ∃ (i : I) (x : (F.obj i).obj.obj (Opposite.op U)),
      (colimit.ι F i).hom.app (Opposite.op U) x = s := by
  obtain ⟨t, ht⟩ := Sites.FilteredColimitSections.surjective_of_quasiCompactObject_of_mono.{0, _, _, _, _}
    F U (full_quasiCompactObject base U) hF s
  obtain ⟨i, x, rfl⟩ := Types.jointly_surjective_of_isColimit
    (colimit.isColimit (F ⋙ (sheafSections (full.bigTopology base)
      (Type (u + 1))).obj (Opposite.op U))) t
  refine ⟨i, x, ?_⟩
  change Sites.FilteredColimitSections.comparison F U (colimit.ι
    (F ⋙ (sheafSections (full.bigTopology base) (Type (u + 1))).obj (Opposite.op U)) i x) = s at ht
  exact (Sites.FilteredColimitSections.comparison_ι.{0, _, _, _, _} F U i x).symm.trans ht

end AlgebraicGeometry.ChosenBigFppfSite
