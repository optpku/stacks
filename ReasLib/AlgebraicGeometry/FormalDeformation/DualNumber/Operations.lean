module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.DualNumberPullback

@[expose] public section

open CategoryTheory Functor
open ArtinianLocalAlgCat
open TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (Λ)


namespace ArtinianLocalAlgCat

noncomputable section

/-- Dual-number scaling `a + v ε ↦ a + (c v) ε` as a morphism of `C_Λ`. -/
def dualNumberScaleHom (c : k) : dualNumber Λ k ⟶ dualNumber Λ k := by
  let scale : DualNumber k → DualNumber k := fun value ↦ ⟨value.fst, c * value.snd⟩
  have laws :
      scale 1 = 1 ∧ (∀ left right, scale (left * right) = scale left * scale right) ∧
      scale 0 = 0 ∧ (∀ left right, scale (left + right) = scale left + scale right) ∧
      (∀ scalar : Λ, scale (algebraMap Λ (DualNumber k) scalar) = algebraMap Λ (DualNumber k) scalar) ∧
      (∀ hom : (dualNumber Λ k).carrier →ₐ[Λ] (dualNumber Λ k).carrier,
        (∀ value, hom value = scale value) →
        IsLocalHom hom ∧ ∀ localness : IsLocalHom hom,
          residueCompat hom localness = residueIsoHom (dualNumber Λ k)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply TrivSqZeroExt.ext <;> simp [scale]
    · intro x y
      apply TrivSqZeroExt.ext
      · rfl
      · change c * (x.fst * y.snd + x.snd * y.fst) =
          x.fst * (c * y.snd) + (c * x.snd) * y.fst
        ring
    · apply TrivSqZeroExt.ext <;> simp [scale]
    · intro x y
      apply TrivSqZeroExt.ext
      · rfl
      · exact mul_add c x.snd y.snd
    · intro a
      apply TrivSqZeroExt.ext
      · rfl
      · change c * 0 = 0
        exact mul_zero c
    · intro hom hhom
      refine ⟨⟨fun x hx => ?_⟩, ?_⟩
      · apply isUnit_iff_isUnit_fst.mpr
        rw [hhom x] at hx
        exact (isUnit_iff_isUnit_fst (x := scale x)).mp hx
      · intro localness
        apply AlgHom.ext
        intro x
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
        change (hom a).fst = a.fst
        rw [hhom a]
        rfl
  let hom : (dualNumber Λ k).carrier →ₐ[Λ] (dualNumber Λ k).carrier :=
    { toFun := scale
      map_one' := laws.1
      map_mul' := laws.2.1
      map_zero' := laws.2.2.1
      map_add' := laws.2.2.2.1
      commutes' := laws.2.2.2.2.1 }
  have compatibility := laws.2.2.2.2.2 hom (fun _ ↦ rfl)
  exact Hom.of hom compatibility.1 (compatibility.2 compatibility.1)

/-- Dual-number scaling evaluates to `(x.fst, c * x.snd)`. -/
theorem dualNumberScaleHom_apply (c : k) (x : (dualNumber Λ k).carrier) :
    (dualNumberScaleHom Λ c).hom x = ⟨x.fst, c * x.snd⟩ := rfl

/-- The coefficient projection is a local homomorphism. -/
instance instIsLocalHom_dualNumberToResidue :
    IsLocalHom
      ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier) :=
  (dualNumberToResidue Λ k).isLocalHom

/-- The fibre product `k[ε] ×_k k[ε]` is a local ring. -/
instance instIsLocalRing_dualNumberSelfPullback :
    IsLocalRing
      (AlgHom.pullback
        ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
        ((dualNumberToResidue Λ k).hom)) :=
  instIsLocalRing_dualNumberPullback (dualNumber Λ k)

/-- The fibre product `k[ε] ×_k k[ε]` is Artinian. -/
instance instIsArtinianRing_dualNumberSelfPullback :
    IsArtinianRing
      (AlgHom.pullback
        ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
        ((dualNumberToResidue Λ k).hom)) :=
  instIsArtinianRing_dualNumberPullback (dualNumber Λ k)

/-- The canonical section of the first projection `k[ε] → k[ε] ×_k k[ε]`,
sending `a + b ε` to `(a + b ε, a)`. -/
abbrev dualNumberSelfPullbackSectionHom :=
  dualNumberPullbackSectionHom (dualNumber Λ k)

/-- The first projection of `k[ε] ×_k k[ε]` is a local homomorphism. -/
instance instIsLocalHom_dualNumberSelfPullbackFst :
    IsLocalHom
      (AlgHom.pullbackFst
        ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
        ((dualNumberToResidue Λ k).hom)) :=
  instIsLocalHom_dualNumberPullbackFst (dualNumber Λ k)

/-- The canonical section of `k[ε] ×_k k[ε]` is a local homomorphism. -/
instance instIsLocalHom_dualNumberSelfPullbackSectionHom :
    IsLocalHom (dualNumberSelfPullbackSectionHom Λ (k := k)) :=
  instIsLocalHom_dualNumberPullbackSectionHom (dualNumber Λ k)

/-- Residue-field identification of `k[ε] ×_k k[ε]` with `k`. -/
abbrev dualNumberSelfPullbackResidueFieldIso :=
  dualNumberPullbackResidueFieldIso (dualNumber Λ k)

/-- The fibre product `k[ε] ×_k k[ε]` as an object of `C_Λ`. -/
abbrev dualNumberSelfPullback : ArtinianLocalAlgCat Λ k :=
  dualNumberPullback (dualNumber Λ k)

/-- The bundled self-pullback has the algebra-pullback carrier. -/
theorem dualNumberSelfPullback_carrier :
    ((dualNumberSelfPullback Λ : ArtinianLocalAlgCat Λ k).carrier : Type u) =
      (AlgHom.pullback
        ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
        ((dualNumberToResidue Λ k).hom) : Type u) := rfl

/-- Dual-number addition on the algebra pullback `k[ε] ×_k k[ε]`. -/
def dualNumberAddAlgHom :
    AlgHom.pullback
        ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
        ((dualNumberToResidue Λ k).hom) →ₐ[Λ]
      (dualNumber Λ k).carrier := by
  let addition : AlgHom.pullback (dualNumberToResidue Λ k).hom (dualNumberToResidue Λ k).hom →
      (dualNumber Λ k).carrier := fun pair ↦ ⟨pair.val.1.fst, pair.val.1.snd + pair.val.2.snd⟩
  have laws : addition 1 = 1 ∧
      (∀ left right, addition (left * right) = addition left * addition right) ∧
      addition 0 = 0 ∧ (∀ left right, addition (left + right) = addition left + addition right) ∧
      (∀ scalar : Λ, addition (algebraMap Λ _ scalar) = algebraMap Λ _ scalar) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · apply TrivSqZeroExt.ext
      · rfl
      · exact add_zero (0 : k)
    · intro x y
      have hx : x.val.1.fst = x.val.2.fst := x.property
      have hy : y.val.1.fst = y.val.2.fst := y.property
      apply TrivSqZeroExt.ext
      · rfl
      · change (x.val.1.fst * y.val.1.snd + x.val.1.snd * y.val.1.fst) +
            (x.val.2.fst * y.val.2.snd + x.val.2.snd * y.val.2.fst) =
          x.val.1.fst * (y.val.1.snd + y.val.2.snd) +
            (x.val.1.snd + x.val.2.snd) * y.val.1.fst
        rw [← hx, ← hy]
        ring
    · apply TrivSqZeroExt.ext
      · rfl
      · exact add_zero (0 : k)
    · intro x y
      apply TrivSqZeroExt.ext
      · rfl
      · change (x.val.1.snd + y.val.1.snd) + (x.val.2.snd + y.val.2.snd) =
          (x.val.1.snd + x.val.2.snd) + (y.val.1.snd + y.val.2.snd)
        ring
    · intro a
      apply TrivSqZeroExt.ext
      · rfl
      · exact add_zero (0 : k)
  exact
    { toFun := addition
      map_one' := laws.1
      map_mul' := laws.2.1
      map_zero' := laws.2.2.1
      map_add' := laws.2.2.2.1
      commutes' := laws.2.2.2.2 }

/-- Dual-number addition `k[ε] ×_k k[ε] ⟶ k[ε]`. -/
def dualNumberAddHom : dualNumberSelfPullback Λ ⟶ dualNumber Λ k := by
  let hom : (dualNumberSelfPullback Λ).carrier →ₐ[Λ] (dualNumber Λ k).carrier :=
    dualNumberAddAlgHom Λ
  have laws : IsLocalHom hom ∧ ∀ localness : IsLocalHom hom,
      residueCompat hom localness = residueIsoHom (dualNumberSelfPullback Λ) := by
    refine ⟨⟨fun x hx => ?_⟩, ?_⟩
    · have hfst : IsUnit x.val.1 :=
        isUnit_iff_isUnit_fst.mpr ((isUnit_iff_isUnit_fst (x := hom x)).mp hx)
      exact (instIsLocalHom_dualNumberSelfPullbackFst Λ (k := k)).map_nonunit x hfst
    · intro localness
      apply AlgHom.ext
      intro x
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
      rfl
  exact Hom.of hom laws.1 (laws.2 laws.1)

/-- Dual-number addition on a pair `(a + b ε, a + c ε)` is `a + (b + c) ε`. -/
theorem dualNumberAddHom_apply
    (p : AlgHom.pullback
      ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
      ((dualNumberToResidue Λ k).hom)) :
    dualNumberAddAlgHom Λ p =
      ⟨(AlgHom.pullbackFst
          ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
          ((dualNumberToResidue Λ k).hom) p).fst,
        (AlgHom.pullbackFst
            ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
            ((dualNumberToResidue Λ k).hom) p).snd +
          (AlgHom.pullbackSnd
            ((dualNumberToResidue Λ k).hom : (dualNumber Λ k).carrier →ₐ[Λ] (residue Λ k).carrier)
            ((dualNumberToResidue Λ k).hom) p).snd⟩ := rfl

/-- The first projection `k[ε] ×_k k[ε] ⟶ k[ε]` in `C_Λ`. -/
abbrev dualNumberSelfPullbackFst : dualNumberSelfPullback Λ ⟶ dualNumber Λ k :=
  dualNumberPullbackFst (dualNumber Λ k)

/-- The second projection `k[ε] ×_k k[ε] ⟶ k[ε]` in `C_Λ`. -/
abbrev dualNumberSelfPullbackSnd : dualNumberSelfPullback Λ ⟶ dualNumber Λ k :=
  dualNumberPullbackSnd (dualNumber Λ k)

/-- The two projections of `k[ε] ×_k k[ε]` agree after reducing to `k`. -/
theorem dualNumberSelfPullbackFst_comp_proj :
    (dualNumberSelfPullbackFst Λ ≫ dualNumberToResidue Λ k :
        dualNumberSelfPullback Λ ⟶ residue Λ k) =
      dualNumberSelfPullbackSnd Λ ≫ dualNumberToResidue Λ k := by
  apply Hom.ext
  exact AlgHom.pullback_comm_sq _ _


/-- The composite projection `k[ε] ×_k k[ε] ⟶ k` through the first factor. -/
abbrev dualNumberSelfPullbackToResidue : dualNumberSelfPullback Λ ⟶ residue Λ k :=
  toResidue (dualNumberPullback (dualNumber Λ k))

/-- `dualNumberSelfPullbackToResidue` is the first projection followed by `dualNumberProj`. -/
theorem dualNumberSelfPullbackToResidue_eq :
    dualNumberSelfPullbackToResidue Λ =
      (dualNumberSelfPullbackFst Λ ≫ dualNumberToResidue Λ k :
        dualNumberSelfPullback Λ ⟶ residue Λ k) :=
  hom_toResidue_eq _ _


end

end ArtinianLocalAlgCat
