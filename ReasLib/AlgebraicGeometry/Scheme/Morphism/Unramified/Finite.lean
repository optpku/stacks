module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Unramified

set_option backward.isDefEq.respectTransparency false in
/-- A finite unramified morphism with a singleton fibre and purely inseparable residue-field
extension restricts to a closed immersion over an open neighbourhood of the image point. -/
theorem exists_isClosedImmersion_morphismRestrict
    {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f] [Unramified f]
    (s : S) (x : X) (hxs : f x = s)
    (h_fiber : f ⁻¹' ({s} : Set S) = {x})
    (hκ : ((Scheme.residueFieldCongr hxs).inv ≫
      f.residueFieldMap x).hom.IsPurelyInseparable) :
    ∃ U : S.Opens, s ∈ U ∧ IsClosedImmersion (f ∣_ U) := by
  subst s
  have hpure : (f.residueFieldMap x).hom.IsPurelyInseparable := by
    simpa using hκ
  have hsingle (t : X) (ht : f t = f x) : t = x := by
    have : t ∈ f ⁻¹' ({f x} : Set S) := ht
    simpa only [h_fiber, Set.mem_singleton_iff] using this
  have hfield {K : Type u} [Field K] (l m : Spec (.of K) ⟶ X)
      (hlm : l ≫ f = m ≫ f)
      (hl : f (l (IsLocalRing.closedPoint K)) = f x) : l = m := by
    have hel := hsingle _ hl
    have hem : m (IsLocalRing.closedPoint K) = x := hsingle _
      ((congrArg (fun k : Spec (.of K) ⟶ S ↦ k (IsLocalRing.closedPoint K))
        hlm).symm.trans hl)
    have he := hel.trans hem.symm
    obtain ⟨e, h⟩ := Scheme.SpecToEquivOfField_eq_iff.mp
      (congrArg (S.SpecToEquivOfField K) hlm)
    have hcomp : f.residueFieldMap (l (IsLocalRing.closedPoint K)) ≫
        X.descResidueField (Scheme.stalkClosedPointTo l) =
        (S.residueFieldCongr (congrArg f he)).hom ≫
          f.residueFieldMap (m (IsLocalRing.closedPoint K)) ≫
            X.descResidueField (Scheme.stalkClosedPointTo m) := by
      simpa only [Scheme.SpecToEquivOfField, Equiv.coe_fn_mk,
        Scheme.descResidueField_stalkClosedPointTo_comp] using h
    rw [← f.residueFieldMap_congr'_assoc he, CommRingCat.hom_ext_iff] at hcomp
    apply (X.SpecToEquivOfField K).injective
    rw [Scheme.SpecToEquivOfField_eq_iff]
    dsimp only [Scheme.SpecToEquivOfField, Equiv.coe_fn_mk]
    have hpl : (f.residueFieldMap (l (IsLocalRing.closedPoint K))).hom.IsPurelyInseparable :=
      hel.symm ▸ hpure
    algebraize [(f.residueFieldMap (l (IsLocalRing.closedPoint K))).hom]
    refine ⟨he, CommRingCat.hom_ext ?_⟩
    exact IsPurelyInseparable.injective_comp_algebraMap
      (S.residueField (f (l (IsLocalRing.closedPoint K))))
      (X.residueField (l (IsLocalRing.closedPoint K))) _ hcomp
  let d := pullback.diagonal f
  let q : pullback f f ⟶ S := pullback.fst f f ≫ f
  have hdiag (z : (pullback f f : Scheme)) (hz : q z = f x) : z ∈ Set.range d := by
    let φ := (pullback f f).fromSpecResidueField z
    have he : φ ≫ pullback.fst f f = φ ≫ pullback.snd f f := by
      apply hfield
      · simp only [Category.assoc, pullback.condition]
      · change (φ ≫ q) (IsLocalRing.closedPoint _) = f x
        rw [Scheme.Hom.comp_apply]
        dsimp only [φ]
        rw [Scheme.fromSpecResidueField_apply]
        exact hz
    have hφ : φ = (φ ≫ pullback.fst f f) ≫ d := by
      apply pullback.hom_ext
      · simp [d]
      · simpa [d] using he.symm
    refine ⟨(φ ≫ pullback.fst f f) (IsLocalRing.closedPoint _), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hφ, Scheme.fromSpecResidueField_apply]
  let bad : Set S := q '' (Set.range d)ᶜ
  have hbad : IsClosed bad :=
    q.isClosedMap _ (IsOpenImmersion.isOpen_range d).isClosed_compl
  let U : S.Opens := ⟨badᶜ, hbad.isOpen_compl⟩
  have hxU : f x ∈ U := by
    rintro ⟨z, hz, hzx⟩
    exact hz (hdiag z hzx)
  refine ⟨U, hxU, ?_⟩
  apply (IsClosedImmersion.iff_isFinite_and_mono (f ∣_ U)).mpr
  refine ⟨inferInstance, ⟨?_⟩⟩
  intro T g h e
  apply (cancel_mono (f ⁻¹ᵁ U).ι).mp
  let a := g ≫ (f ⁻¹ᵁ U).ι
  let b := h ≫ (f ⁻¹ᵁ U).ι
  have hab : a ≫ f = b ≫ f := by
    simpa only [a, b, Category.assoc, ← morphismRestrict_ι] using
      congrArg (fun k ↦ k ≫ U.ι) e
  let k := pullback.lift a b hab
  have hk : Set.range k ⊆ Set.range d := by
    rintro _ ⟨t, rfl⟩
    by_contra ht
    have hu : q (k t) ∈ U := by
      change (k ≫ q) t ∈ U
      simp only [k, q, ← Category.assoc, pullback.lift_fst]
      change f ((g ≫ (f ⁻¹ᵁ U).ι) t) ∈ U
      exact (g t).property
    exact hu ⟨k t, ht, rfl⟩
  let l := IsOpenImmersion.lift d k hk
  have hl : l ≫ d = k := IsOpenImmersion.lift_fac d k hk
  change a = b
  calc
    a = (l ≫ d) ≫ pullback.fst f f := by rw [hl, pullback.lift_fst]
    _ = l := by simp [d]
    _ = (l ≫ d) ≫ pullback.snd f f := by simp [d]
    _ = b := by rw [hl, pullback.lift_snd]

end AlgebraicGeometry.Unramified
