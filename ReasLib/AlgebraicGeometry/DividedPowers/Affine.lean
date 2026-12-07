module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import ReasLib.RingTheory.DividedPowers.Localization

@[expose] public section

open AlgebraicGeometry

namespace DividedPowers

universe u

variable {R : Type u} [CommRing R] {I : Ideal R} (γ : DividedPowers I)

/-- The quasi-coherent ideal on the affine spectrum associated to `I`. -/
noncomputable def affineIdeal : (Spec (.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.comap (Scheme.ΓSpecIso (.of R)).hom.hom)

/-- An affine ideal section evaluates into the localized ideal at every point. -/
theorem affineIdeal_eval_mem (U : (Spec (.of R)).affineOpens)
    (f : Γ(Spec (.of R), U)) (hf : f ∈ (affineIdeal (I := I)).ideal U)
    (x : U.1) : f.1 x ∈ I.map (algebraMap R (StructureSheaf.Localizations R x.1)) := by
  let ev : Γ(Spec (.of R), U) →+* StructureSheaf.Localizations R x.1 :=
    { toFun := fun g ↦ g.1 x
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  change f ∈ (I.map (algebraMap R (StructureSheaf.Localizations R x.1))).comap ev
  apply (Ideal.map_le_iff_le_comap.mpr ?_) hf
  intro a ha
  change ev (((Spec (.of R)).presheaf.map
    (CategoryTheory.homOfLE le_top).op).hom a) ∈
      I.map (algebraMap R (StructureSheaf.Localizations R x.1))
  have heq : a = (Scheme.ΓSpecIso (.of R)).inv.hom
      ((Scheme.ΓSpecIso (.of R)).hom.hom a) := by
    simp
  rw [heq]
  exact Ideal.mem_map_of_mem _ ha

/-- Applying divided powers pointwise to a section of the affine ideal is
locally a fraction, so defines a section of the structure sheaf. -/
theorem affineDpow_isLocallyFraction (U : (Spec (.of R)).affineOpens)
    (n : ℕ) (f : Γ(Spec (.of R), U)) (hf : f ∈ (affineIdeal (I := I)).ideal U) :
    (StructureSheaf.isLocallyFraction R R).pred
      (fun x : U.1 ↦ localizationDpow γ x.1.asIdeal.primeCompl
        (StructureSheaf.Localizations R x.1) n (f.1 x)) := sorry

/-- The actual divided-power operation on affine sections: apply the fraction
formula in each local ring. Only local representability is proof data. -/
noncomputable def affineDpow (U : (Spec (.of R)).affineOpens)
    (n : ℕ) (f : Γ(Spec (.of R), U)) : Γ(Spec (.of R), U) :=
  open scoped Classical in
  if hf : f ∈ (affineIdeal (I := I)).ideal U then
    ⟨fun x ↦ localizationDpow γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1) n (f.1 x),
      affineDpow_isLocallyFraction γ U n f hf⟩
  else 0

/-- On an ideal section the construction has exactly the localized pointwise
formula, independently of the proof that it is locally representable. -/
theorem affineDpow_apply (U : (Spec (.of R)).affineOpens) (n : ℕ)
    (f : Γ(Spec (.of R), U)) (hf : f ∈ (affineIdeal (I := I)).ideal U)
    (x : U.1) :
    (affineDpow γ U n f).1 x =
      localizationDpow γ x.1.asIdeal.primeCompl
        (StructureSheaf.Localizations R x.1) n (f.1 x) := by
  classical
  simp only [affineDpow, dif_pos hf]

/-- Positive divided powers of an affine ideal section remain in that ideal. -/
theorem affineDpow_mem (U : (Spec (.of R)).affineOpens) (n : ℕ)
    (f : Γ(Spec (.of R), U)) (hn : n ≠ 0)
    (hf : f ∈ (affineIdeal (I := I)).ideal U) :
    affineDpow γ U n f ∈ (affineIdeal (I := I)).ideal U := sorry

set_option backward.isDefEq.respectTransparency false in
/-- The divided-power structure on each affine open of the spectrum. -/
noncomputable def affine (U : (Spec (.of R)).affineOpens) :
    DividedPowers ((affineIdeal (I := I)).ideal U) where
  dpow := affineDpow γ U
  dpow_null := by
    classical
    intro n x hx
    simp only [affineDpow, dif_neg hx]
  dpow_zero := by
    intro f hf
    apply Subtype.ext
    funext x
    rw [affineDpow_apply γ U 0 f hf]
    exact (localization γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1)).dpow_zero (affineIdeal_eval_mem U f hf x)
  dpow_one := by
    intro f hf
    apply Subtype.ext
    funext x
    rw [affineDpow_apply γ U 1 f hf]
    exact (localization γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1)).dpow_one (affineIdeal_eval_mem U f hf x)
  dpow_mem := fun hn hf ↦ affineDpow_mem γ U _ _ hn hf
  dpow_add := by
    intro n f g hf hg
    apply Subtype.ext
    funext x
    rw [affineDpow_apply γ U n (f + g) ((affineIdeal (I := I)).ideal U |>.add_mem hf hg)]
    change (localization γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1)).dpow n (f.1 x + g.1 x) = _
    rw [(localization γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1)).dpow_add
        (affineIdeal_eval_mem U f hf x) (affineIdeal_eval_mem U g hg x)]
    let ev : Γ(Spec (.of R), U) →+* StructureSheaf.Localizations R x.1 :=
      { toFun := fun g ↦ g.1 x
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    change _ = ev (∑ k ∈ Finset.antidiagonal n,
      affineDpow γ U k.1 f * affineDpow γ U k.2 g)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    change _ = (affineDpow γ U k.1 f).1 x * (affineDpow γ U k.2 g).1 x
    rw [affineDpow_apply γ U k.1 f hf x, affineDpow_apply γ U k.2 g hg x]
    rfl

  dpow_mul := by
    intro n a f hf
    apply Subtype.ext
    funext x
    rw [affineDpow_apply γ U n (a * f) ((affineIdeal (I := I)).ideal U |>.mul_mem_left a hf)]
    change (localization γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1)).dpow n (a.1 x * f.1 x) = _
    rw [(localization γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1)).dpow_mul (affineIdeal_eval_mem U f hf x)]
    change _ = (a.1 x) ^ n * (affineDpow γ U n f).1 x
    rw [affineDpow_apply γ U n f hf]
    rfl

  mul_dpow := by
    intro m n f hf
    apply Subtype.ext
    funext x
    change (affineDpow γ U m f).1 x * (affineDpow γ U n f).1 x =
      (Nat.choose (m + n) m : StructureSheaf.Localizations R x.1) *
        (affineDpow γ U (m + n) f).1 x
    simp only [affineDpow_apply γ U _ f hf]
    exact (localization γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1)).mul_dpow (affineIdeal_eval_mem U f hf x)

  dpow_comp := by
    intro m n f hn hf
    apply Subtype.ext
    funext x
    rw [affineDpow_apply γ U m (affineDpow γ U n f)
      (affineDpow_mem γ U n f hn hf)]
    change _ = (Nat.uniformBell m n : StructureSheaf.Localizations R x.1) *
      (affineDpow γ U (m * n) f).1 x
    simp only [affineDpow_apply γ U _ f hf]
    exact (localization γ x.1.asIdeal.primeCompl
      (StructureSheaf.Localizations R x.1)).dpow_comp hn (affineIdeal_eval_mem U f hf x)


set_option backward.isDefEq.respectTransparency false in
/-- Restriction to an affine basic open preserves the pointwise divided powers. -/
theorem affine_compatible (U : (Spec (.of R)).affineOpens)
    (f : Γ(Spec (.of R), U)) :
    IsDPMorphism (affine γ U) (affine γ ((Spec (.of R)).affineBasicOpen f))
      ((Spec (.of R)).presheaf.map
        (CategoryTheory.homOfLE ((Spec (.of R)).basicOpen_le f)).op).hom := by
  refine ⟨((affineIdeal (I := I)).map_ideal_basicOpen U f).le, ?_⟩
  intro n g hg
  have hres := (affineIdeal (I := I)).ideal_le_comap_ideal
    (U := (Spec (.of R)).affineBasicOpen f) (V := U)
    ((Spec (.of R)).basicOpen_le f) hg
  apply Subtype.ext
  funext x
  change (affineDpow γ ((Spec (.of R)).affineBasicOpen f) n
    (((Spec (.of R)).presheaf.map
      (CategoryTheory.homOfLE ((Spec (.of R)).basicOpen_le f)).op).hom g)).1 x = _
  exact (affineDpow_apply γ _ n _ hres x).trans
    (affineDpow_apply γ U n g hg
      ⟨x.1, (Spec (.of R)).basicOpen_le f x.2⟩).symm

end DividedPowers
