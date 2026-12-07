module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SelfPullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Kernel
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroPullback

/-!
# Comparison isomorphism `A' ×_A A' ≅ A' ×_k k[I]`

For a surjection `f : A' ⟶ A` whose kernel `I` is annihilated by `m_{A'}`, the map
`g(a1, a2) = residue(a1) ⊕ (a2 - a1)` induces an isomorphism of objects of `C_Λ`
sending `(a1, a2)` to `(a1, g(a1, a2))` and commuting with first projections to `A'`.
-/

@[expose] public section

open scoped Module.CommOpposite

open CategoryTheory IsLocalRing TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

set_option backward.isDefEq.respectTransparency false

namespace ArtinianLocalAlgCat

variable {A A' : ArtinianLocalAlgCat Λ k}

/-- The difference `a2 - a1` of a pair in `A' ×_A A'` as an element of `kerModule f`. -/
noncomputable def selfPullbackKerDiff (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    (z : (selfPullback f).carrier) : kerModule f hI :=
  ⟨AlgHom.pullbackSnd f.hom f.hom z - AlgHom.pullbackFst f.hom f.hom z, by
    apply RingHom.mem_ker.mpr
    change f.hom.toRingHom
      (AlgHom.pullbackSnd f.hom f.hom z - AlgHom.pullbackFst f.hom f.hom z) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr z.property.symm⟩

/-- Products of two kernel elements vanish when the maximal ideal annihilates the kernel. -/
theorem selfPullback_kernel_mul_zero (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    (i j : kerModule f hI) : i.val * j.val = 0 := by
  have hi : i.val ∈ IsLocalRing.maximalIdeal A'.carrier := by
    change ¬ IsUnit i.val
    intro h
    have h' := h.map f.hom
    have hi0 : f.hom i.val = 0 := RingHom.mem_ker.mp i.property
    rw [hi0] at h'
    exact not_isUnit_zero h'
  apply Ideal.mem_bot.mp
  rw [← hI]
  exact Ideal.mul_mem_mul hi j.property

/-- The map `g : A' ×_A A' ⟶ k[I]` given by `g(a1, a2) = residue(a1) ⊕ (a2 - a1)`. -/
noncomputable def selfPullbackDiff (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥) :
    selfPullback f ⟶ squareZero Λ k (kerModule f hI) :=
  Hom.of
    { toFun := fun z =>
        (inl ((toResidue A').hom (AlgHom.pullbackFst f.hom f.hom z)) :
            TrivSqZeroExt k (kerModule f hI)) +
          inr (selfPullbackKerDiff f hI z)
      map_one' := by
        apply TrivSqZeroExt.ext
        · change (toResidue A').hom 1 + 0 = 1
          simp
        · apply Subtype.ext
          change (0 : A'.carrier) + (1 - 1) = 0
          simp
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · change (toResidue A').hom (x.val.1 * y.val.1) + 0 =
            ((toResidue A').hom x.val.1 + 0) * ((toResidue A').hom y.val.1 + 0)
          simp
        · change (0 + selfPullbackKerDiff f hI (x * y) : kerModule f hI) =
            ((toResidue A').hom x.val.1 + 0) • (0 + selfPullbackKerDiff f hI y) +
              MulOpposite.op ((toResidue A').hom y.val.1 + 0) •
                (0 + selfPullbackKerDiff f hI x)
          simp only [zero_add, add_zero, op_smul_eq_smul]
          apply Subtype.ext
          simp only [Submodule.coe_add]
          erw [kerModule_smul_eq f hI _ (AlgHom.pullbackFst f.hom f.hom x) rfl,
            kerModule_smul_eq f hI _ (AlgHom.pullbackFst f.hom f.hom y) rfl]
          change x.val.2 * y.val.2 - x.val.1 * y.val.1 =
            x.val.1 * (y.val.2 - y.val.1) + y.val.1 * (x.val.2 - x.val.1)
          have hz := selfPullback_kernel_mul_zero f hI
            (selfPullbackKerDiff f hI x) (selfPullbackKerDiff f hI y)
          change (x.val.2 - x.val.1) * (y.val.2 - y.val.1) = 0 at hz
          calc
            _ = x.val.1 * (y.val.2 - y.val.1) + y.val.1 * (x.val.2 - x.val.1) +
                (x.val.2 - x.val.1) * (y.val.2 - y.val.1) := by ring
            _ = _ := by rw [hz, add_zero]
      map_zero' := by
        apply TrivSqZeroExt.ext
        · change (toResidue A').hom 0 + 0 = 0
          simp
        · apply Subtype.ext
          change (0 : A'.carrier) + (0 - 0) = 0
          simp
      map_add' := by
        intro x y
        apply TrivSqZeroExt.ext
        · change (toResidue A').hom (x.val.1 + y.val.1) + 0 =
            ((toResidue A').hom x.val.1 + 0) + ((toResidue A').hom y.val.1 + 0)
          simp
        · apply Subtype.ext
          change (0 : A'.carrier) + (x.val.2 + y.val.2 - (x.val.1 + y.val.1)) =
            (0 + (x.val.2 - x.val.1)) + (0 + (y.val.2 - y.val.1))
          ring
      commutes' := by
        intro r
        apply TrivSqZeroExt.ext
        · change (toResidue A').hom (algebraMap Λ A'.carrier r) + 0 = algebraMap Λ k r
          have h := (toResidue A').hom.commutes r
          change (toResidue A').hom (algebraMap Λ A'.carrier r) = algebraMap Λ k r at h
          simpa only [add_zero] using h
        · apply Subtype.ext
          change (0 : A'.carrier) + (algebraMap Λ A'.carrier r - algebraMap Λ A'.carrier r) = 0
          simp }
    (by
      refine ⟨fun x hx => ?_⟩
      apply (selfPullbackFst f).isLocalHom.map_nonunit x
      apply (toResidue A').isLocalHom.map_nonunit
      convert hx.map (squareZeroToResidue Λ k (kerModule f hI)).hom using 1
      change (toResidue A').hom x.val.1 = (toResidue A').hom x.val.1 + 0
      exact (add_zero _).symm)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      change ((inl ((toResidue A').hom (AlgHom.pullbackFst f.hom f.hom x)) :
        TrivSqZeroExt k (kerModule f hI)) + inr (selfPullbackKerDiff f hI x)).fst = _
      simp only [fst_add, fst_inl, fst_inr, add_zero]
      rfl)

/-- `selfPullbackDiff` evaluates to `inl (toResidue a1) + inr (a2 - a1)`. -/
theorem selfPullbackDiff_apply (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥)
    (z : (selfPullback f).carrier) :
    (selfPullbackDiff f hI).hom z =
      (inl ((toResidue A').hom (AlgHom.pullbackFst f.hom f.hom z)) :
          TrivSqZeroExt k (kerModule f hI)) +
        inr (selfPullbackKerDiff f hI z) := rfl

/-- The underlying algebra map of the comparison `(a1, a2) ↦ (a1, g(a1, a2))`. -/
noncomputable def selfPullbackIsoHom (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥) :
    selfPullback f ⟶ squareZeroPullback A' (kerModule f hI) :=
  Hom.of
    (AlgHom.codRestrict
      (AlgHom.prod (selfPullbackFst f).hom (selfPullbackDiff f hI).hom)
      (AlgHom.pullback (toResidue A').hom (squareZeroToResidue Λ k (kerModule f hI)).hom)
      (by
        intro x
        change (toResidue A').hom x.val.1 =
          ((inl ((toResidue A').hom x.val.1) : TrivSqZeroExt k (kerModule f hI)) +
            inr (selfPullbackKerDiff f hI x)).fst
        simp))
    (by
      refine ⟨fun x hx => ?_⟩
      apply (selfPullbackFst f).isLocalHom.map_nonunit x
      exact hx.map (AlgHom.pullbackFst (toResidue A').hom
        (squareZeroToResidue Λ k (kerModule f hI)).hom))
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      rfl)

/-- The inverse comparison `(a, residue ⊕ i) ↦ (a, a + i)`. -/
noncomputable def selfPullbackIsoInv (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥) :
    squareZeroPullback A' (kerModule f hI) ⟶ selfPullback f :=
  Hom.of
    { toFun := fun z =>
        let a :=
          AlgHom.pullbackFst (toResidue A').hom
            (squareZeroToResidue Λ k (kerModule f hI)).hom z
        let t :=
          AlgHom.pullbackSnd (toResidue A').hom
            (squareZeroToResidue Λ k (kerModule f hI)).hom z
        ⟨(a, a + t.snd.1), by
          change f.hom a = f.hom (a + t.snd.1)
          have ht : f.hom t.snd.val = 0 := RingHom.mem_ker.mp t.snd.property
          rw [map_add, ht, add_zero]⟩
      map_one' := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (1 : A'.carrier) + 0 = 1
          exact add_zero _
      map_mul' := by
        intro x y
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change x.val.1 * y.val.1 +
            ((x.val.2.fst • y.val.2.snd + MulOpposite.op y.val.2.fst • x.val.2.snd :
              kerModule f hI).val) =
            (x.val.1 + x.val.2.snd.val) * (y.val.1 + y.val.2.snd.val)
          simp only [op_smul_eq_smul, Submodule.coe_add]
          erw [kerModule_smul_eq f hI _ x.val.1 x.property,
            kerModule_smul_eq f hI _ y.val.1 y.property]
          have hz := selfPullback_kernel_mul_zero f hI x.val.2.snd y.val.2.snd
          calc
            _ = (x.val.1 + x.val.2.snd.val) * (y.val.1 + y.val.2.snd.val) -
                x.val.2.snd.val * y.val.2.snd.val := by ring
            _ = _ := by rw [hz, sub_zero]
      map_zero' := by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (0 : A'.carrier) + 0 = 0
          exact add_zero _
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change (x.val.1 + y.val.1) + (x.val.2.snd.val + y.val.2.snd.val) =
            (x.val.1 + x.val.2.snd.val) + (y.val.1 + y.val.2.snd.val)
          ring
      commutes' := by
        intro r
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change algebraMap Λ A'.carrier r + 0 = algebraMap Λ A'.carrier r
          exact add_zero _ }
    (by
      refine ⟨fun x hx => ?_⟩
      apply (squareZeroPullbackFst A' (kerModule f hI)).isLocalHom.map_nonunit x
      exact hx.map (AlgHom.pullbackFst f.hom f.hom))
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      rfl)

/-- The isomorphism `A' ×_A A' ≅ A' ×_k k[I]` given by `(a1, a2) ↦ (a1, g(a1, a2))`. -/
noncomputable def selfPullbackIso (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥) :
    selfPullback f ≅ squareZeroPullback A' (kerModule f hI) where
  hom := selfPullbackIsoHom f hI
  inv := selfPullbackIsoInv f hI
  hom_inv_id := by
    apply Hom.ext
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change x.val.1 + (0 + (x.val.2 - x.val.1)) = x.val.2
      abel
  inv_hom_id := by
    apply Hom.ext
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply TrivSqZeroExt.ext
      · change (toResidue A').hom x.val.1 + 0 = x.val.2.fst
        have hx := x.property
        change (toResidue A').hom x.val.1 = x.val.2.fst at hx
        simpa only [add_zero] using hx
      · apply Subtype.ext
        change (0 : A'.carrier) + (x.val.1 + x.val.2.snd.val - x.val.1) = x.val.2.snd.val
        simp

/-- The comparison isomorphism commutes with first projections to `A'`. -/
theorem selfPullbackIso_hom_fst (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥) :
    (selfPullbackIso f hI).hom ≫ squareZeroPullbackFst A' (kerModule f hI) =
      selfPullbackFst f := by
  apply ArtinianLocalAlgCat.hom_ext
  rfl

/-- The comparison isomorphism commutes with the structure maps to `A`. -/
theorem selfPullbackIso_comp_toA (f : A' ⟶ A)
    (hI : IsLocalRing.maximalIdeal A'.carrier * RingHom.ker f.hom.toRingHom = ⊥) :
    (selfPullbackIso f hI).hom ≫ squareZeroPullbackToBase A' (kerModule f hI) f =
      selfPullbackToBase f := by
  apply hom_ext
  rfl

end ArtinianLocalAlgCat
