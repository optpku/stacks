module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import ReasLib.RingTheory.RingHom.IndEtale.Basic

@[expose] public section

/-!
# Localizations of ind-etale ring maps

This leaf provides ind-etale constructors for arbitrary localizations and
their common away-localization specialization, without exposing a chosen
filtered presentation.

@stack 00CR
-/

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace RingHom.IndEtale

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite sets of denominators give the specified localization its actual
filtered presentation. Descent uses the localization universal property. -/
private theorem localizationPresentation (M : Submonoid R) [IsLocalization M A] :
    RingHom.IndEtale.Raw.{u, v, max u w} (algebraMap R A) := by
  classical
  let J := Finset (ULift.{w} M)
  let r (s : J) : R := s.prod (fun m => (m.down : R))
  let L (s : J) := Localization.Away (r s)
  have hr (s : J) : r s ∈ M :=
    M.prod_mem (fun m _ => m.down.property)
  let stageMap {s t : J} (h : s ⊆ t) : L s →+* L t :=
    IsLocalization.Away.lift (r s)
      (IsLocalization.Away.isUnit_of_dvd (r t)
        (Finset.prod_dvd_prod_of_subset s t (fun m => (m.down : R)) h))
  have stageMap_base {s t : J} (h : s ⊆ t) (a : R) :
      stageMap h (algebraMap R (L s) a) = algebraMap R (L t) a :=
    IsLocalization.Away.lift_eq _ _ _
  have stageMap_id (s : J) : stageMap (s := s) (t := s) le_rfl = RingHom.id (L s) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (r s))
    ext a
    exact stageMap_base le_rfl a
  have stageMap_comp {s t z : J} (h : s ⊆ t) (k : t ⊆ z) :
      stageMap (h.trans k) = (stageMap k).comp (stageMap h) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (r s))
    ext a
    simp only [RingHom.comp_apply, stageMap_base]
  let D : J ⥤ CommRingCat.{max u v} :=
    { obj := fun s => CommRingCat.of (ULift.{v} (L s))
      map := fun f => CommRingCat.ofHom (stageMap (leOfHom f)).ulift
      map_id := fun s => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        change ULift.up (stageMap le_rfl x.down) = x
        rw [stageMap_id]
        rfl
      map_comp := fun f g => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        change ULift.up (stageMap ((leOfHom f).trans (leOfHom g)) x.down) =
          ULift.up (stageMap (leOfHom g) (stageMap (leOfHom f) x.down))
        rw [stageMap_comp (leOfHom f) (leOfHom g)]
        rfl }
  let fromBase : (Functor.const J).obj (CommRingCat.of (ULift.{v} R)) ⟶ D :=
    { app := fun s => CommRingCat.ofHom (algebraMap R (L s)).ulift
      naturality := fun {s t} f => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        change ULift.up (algebraMap R (L t) x.down) =
          ULift.up (stageMap (leOfHom f) (algebraMap R (L s) x.down))
        exact congrArg ULift.up (stageMap_base (leOfHom f) x.down).symm }
  let toA (s : J) : L s →+* A :=
    IsLocalization.Away.lift (r s) (IsLocalization.map_units A ⟨r s, hr s⟩)
  have toA_base (s : J) (a : R) :
      toA s (algebraMap R (L s) a) = algebraMap R A a :=
    IsLocalization.Away.lift_eq _ _ _
  have toA_comp {s t : J} (h : s ⊆ t) :
      (toA t).comp (stageMap h) = toA s := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (r s))
    ext a
    simp only [RingHom.comp_apply, stageMap_base, toA_base]
  let toTarget : D ⟶ (Functor.const J).obj (CommRingCat.of (ULift.{u} A)) :=
    { app := fun s => CommRingCat.ofHom (toA s).ulift
      naturality := fun {s t} f => by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        change ULift.up (toA t (stageMap (leOfHom f) x.down)) = ULift.up (toA s x.down)
        exact congrArg ULift.up (RingHom.congr_fun (toA_comp (leOfHom f)) x.down) }
  let baseMap (c : Cocone D) : R →+* c.pt :=
    (c.ι.app ∅).hom.comp
      ((ULift.ringEquiv (R := L ∅)).symm.toRingHom.comp (algebraMap R (L ∅)))
  have baseMap_eq (c : Cocone D) (s : J) (a : R) :
      (c.ι.app s).hom (ULift.up (algebraMap R (L s) a)) = baseMap c a := by
    let f : (∅ : J) ⟶ s := homOfLE (Finset.empty_subset s)
    have h := congrArg (fun g => g.hom (ULift.up (algebraMap R (L ∅) a))) (c.w f)
    change (c.ι.app s).hom
        (ULift.up (stageMap (Finset.empty_subset s) (algebraMap R (L ∅) a))) =
      baseMap c a at h
    rw [stageMap_base (Finset.empty_subset s)] at h
    exact h
  have base_units (c : Cocone D) (m : M) : IsUnit (baseMap c m) := by
    let s : J := {ULift.up m}
    have hu : IsUnit (algebraMap R (L s) (m : R)) := by
      have hs : r s = (m : R) :=
        Finset.prod_singleton (fun m : ULift.{w} M => (m.down : R)) (ULift.up m)
      rw [← hs]
      exact IsLocalization.Away.algebraMap_isUnit (r s)
    rw [← baseMap_eq c s (m : R)]
    exact hu.map ((c.ι.app s).hom.comp (ULift.ringEquiv (R := L s)).symm.toRingHom)
  let descend (c : Cocone D) : A →+* c.pt :=
    IsLocalization.lift (M := M) (base_units c)
  have descend_base (c : Cocone D) (a : R) :
      descend c (algebraMap R A a) = baseMap c a :=
    IsLocalization.lift_eq _ _
  have descend_fac (c : Cocone D) (s : J) :
      (descend c).comp (toA s) =
        (c.ι.app s).hom.comp (ULift.ringEquiv (R := L s)).symm.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (r s))
    ext a
    change descend c (toA s (algebraMap R (L s) a)) =
      (c.ι.app s).hom (ULift.up (algebraMap R (L s) a))
    rw [toA_base, descend_base]
    exact (baseMap_eq c s a).symm
  have hc : IsColimit (Cocone.mk (CommRingCat.of (ULift.{u} A)) toTarget) := by
    refine
      { desc := fun c => CommRingCat.ofHom
          ((descend c).comp (ULift.ringEquiv (R := A)).toRingHom)
        fac := ?_
        uniq := ?_ }
    · intro c s
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact RingHom.congr_fun (descend_fac c s) x.down
    · intro c m hm
      have he : m.hom.comp (ULift.ringEquiv (R := A)).symm.toRingHom = descend c := by
        apply IsLocalization.ringHom_ext M
        ext a
        change m.hom (ULift.up (algebraMap R A a)) = descend c (algebraMap R A a)
        rw [descend_base]
        have h := congrArg (fun g => g.hom (ULift.up (algebraMap R (L ∅) a))) (hm ∅)
        change m.hom (ULift.up (toA ∅ (algebraMap R (L ∅) a))) = baseMap c a at h
        rw [toA_base] at h
        exact h
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      exact RingHom.congr_fun he x.down
  refine ⟨J, inferInstance, inferInstance, D, fromBase, toTarget, hc, ?_⟩
  intro s
  constructor
  · have he : (algebraMap R (L s)).Etale :=
      RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (r s))
    exact he.ulift _
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact congrArg ULift.up (toA_base s x.down)

/-- A localization at an arbitrary submonoid is ind-etale over its source ring. -/
theorem of_isLocalization (M : Submonoid R) [IsLocalization M A] :
    (algebraMap R A).IndEtale :=
  localizationPresentation.{u, v, v} M

end RingHom.IndEtale

namespace RingHom.IndEtale.Raw

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- A localization at an arbitrary submonoid has an ind-etale presentation in
any universe at least as large as the source ring's universe. The filtered
system is indexed by the submonoid, ordered by divisibility. -/
theorem of_isLocalization (M : Submonoid R) [IsLocalization M A] :
    RingHom.IndEtale.Raw.{u, v, max u w} (algebraMap R A) :=
  RingHom.IndEtale.localizationPresentation.{u, v, w} M

end RingHom.IndEtale.Raw

namespace RingHom.IndEtale

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- An away localization is ind-etale over its source ring. -/
theorem of_isLocalizationAway (r : R) [IsLocalization.Away r A] :
    (algebraMap R A).IndEtale :=
  RingHom.IndEtale.ofEtale _
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r))

end RingHom.IndEtale

namespace RingHom.IndEtale.Raw

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- An away localization has an arbitrary-size ind-etale presentation. -/
theorem of_isLocalizationAway (r : R) [IsLocalization.Away r A] :
    RingHom.IndEtale.Raw.{u, v, w} (algebraMap R A) :=
  RingHom.IndEtale.Raw.ofEtale _
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway r))

end RingHom.IndEtale.Raw
