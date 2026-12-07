module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZero

/-!
# Square-zero fibre products in `ArtinianLocalAlgCat`

The fibre product `A ×_k k[I]` is the algebra pullback of `toResidue A` and
`squareZeroToResidue Λ k I`, bundled as an object of `C_Λ`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TrivSqZeroExt

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

-- Use the algebra stored by `squareZero` when restricting scalars on the explicit carrier.
local instance (priority := 80) squareZeroPullbackCompositeAlgebra {I : Type u} [AddCommGroup I]
    [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] : Algebra Λ (TrivSqZeroExt k I) :=
  instAlgebra_squareZero

variable (A : ArtinianLocalAlgCat Λ k)
variable (I : Type u) [AddCommGroup I] [Module k I] [Module kᵐᵒᵖ I] [IsCentralScalar k I] [Module.Finite k I]

/-- The fibre product `A ×_k TrivSqZeroExt k I` is a local ring. -/
instance instIsLocalRing_squareZeroPullback :
    IsLocalRing (AlgHom.pullback (toResidue A).hom (squareZeroToResidue Λ k I).hom) :=
  @AlgHom.isLocalRing_pullback _ _ _ _ _ _ _ _ _ _ _ _
    (toResidue A).hom (squareZeroToResidue Λ k I).hom (squareZeroToResidue Λ k I).isLocalHom

/-- The fibre product `A ×_k TrivSqZeroExt k I` is Artinian. -/
instance instIsArtinianRing_squareZeroPullback :
    IsArtinianRing (AlgHom.pullback (toResidue A).hom (squareZeroToResidue Λ k I).hom) := by
  letI : IsArtinian Λ A.carrier := isArtinian_base_algebra A
  letI : IsArtinian Λ (squareZero Λ k I).carrier := isArtinian_base_algebra (squareZero Λ k I)
  let S := AlgHom.pullback (toResidue A).hom (squareZeroToResidue Λ k I).hom
  letI : IsArtinian Λ S := isArtinian_of_injective S.val.toLinearMap Subtype.val_injective
  exact isArtinian_of_tower Λ inferInstance

/-- The first algebra projection of `A ×_k TrivSqZeroExt k I` is local. -/
instance instIsLocalHom_squareZeroPullbackFst :
    IsLocalHom (AlgHom.pullbackFst (toResidue A).hom (squareZeroToResidue Λ k I).hom) := by
  letI : IsLocalHom (squareZeroToResidue Λ k I).hom.toRingHom :=
    ⟨fun x hx => (squareZeroToResidue Λ k I).isLocalHom.map_nonunit x hx⟩
  let h : IsLocalHom (RingHom.pullbackFst (toResidue A).hom.toRingHom
      (squareZeroToResidue Λ k I).hom.toRingHom) := inferInstance
  exact ⟨fun x hx => h.map_nonunit x hx⟩

/-- The second algebra projection of `A ×_k TrivSqZeroExt k I` is local. -/
instance instIsLocalHom_squareZeroPullbackSnd :
    IsLocalHom (AlgHom.pullbackSnd (toResidue A).hom (squareZeroToResidue Λ k I).hom) := by
  letI : IsLocalHom (toResidue A).hom.toRingHom :=
    ⟨fun x hx => (toResidue A).isLocalHom.map_nonunit x hx⟩
  let h : IsLocalHom (RingHom.pullbackSnd (toResidue A).hom.toRingHom
      (squareZeroToResidue Λ k I).hom.toRingHom) := inferInstance
  exact ⟨fun x hx => h.map_nonunit x hx⟩

/-- The canonical section `A → A × TrivSqZeroExt k I` of the first projection, sending `a` to
`(a, inl (toResidue a))`. -/
noncomputable def squareZeroPullbackSectionHom :
    A.carrier →ₐ[Λ] AlgHom.pullback (toResidue A).hom (squareZeroToResidue Λ k I).hom :=
  AlgHom.codRestrict
    (AlgHom.prod (AlgHom.id Λ A.carrier)
      (((inlAlgHom k k I).restrictScalars Λ).comp (toResidue A).hom))
    (AlgHom.pullback (toResidue A).hom (squareZeroToResidue Λ k I).hom) (fun _ => rfl)

/-- The canonical section of the first projection is a local homomorphism. -/
instance instIsLocalHom_squareZeroPullbackSectionHom :
    IsLocalHom (squareZeroPullbackSectionHom A I) := by
  refine ⟨fun x hx => ?_⟩
  exact hx.map (AlgHom.pullbackFst (toResidue A).hom (squareZeroToResidue Λ k I).hom)

/-- Residue-field identification of `A ×_k TrivSqZeroExt k I` with `k`, via the first
projection and the residue identification of `A`. -/
noncomputable def squareZeroPullbackResidueFieldIso :
    ResidueField (AlgHom.pullback (toResidue A).hom (squareZeroToResidue Λ k I).hom) ≃ₐ[Λ] k :=
  AlgEquiv.ofAlgHom
    (A.residueFieldIso.toAlgHom.comp
      (ResidueField.mapAlgHom
        (AlgHom.pullbackFst (toResidue A).hom (squareZeroToResidue Λ k I).hom)))
    ((ResidueField.mapAlgHom (squareZeroPullbackSectionHom A I)).comp
      A.residueFieldIso.symm.toAlgHom)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨a, rfl⟩ := toResidueHom_surjective A x
      change A.residueFieldIso
        (ResidueField.mapAlgHom
          (AlgHom.pullbackFst (toResidue A).hom (squareZeroToResidue Λ k I).hom)
          (ResidueField.mapAlgHom (squareZeroPullbackSectionHom A I)
            (A.residueFieldIso.symm (A.residueFieldIso (IsLocalRing.residue A.carrier a))))) = _
      rw [AlgEquiv.symm_apply_apply, ResidueField.mapAlgHom_residue,
        ResidueField.mapAlgHom_residue]
      rfl)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      change ResidueField.mapAlgHom (squareZeroPullbackSectionHom A I)
        (A.residueFieldIso.symm (A.residueFieldIso
          (IsLocalRing.residue A.carrier x.val.1))) = IsLocalRing.residue _ x
      rw [AlgEquiv.symm_apply_apply, ResidueField.mapAlgHom_residue]
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      change ¬ IsUnit (squareZeroPullbackSectionHom A I x.val.1 - x)
      intro h
      have h' := h.map
        (AlgHom.pullbackFst (toResidue A).hom (squareZeroToResidue Λ k I).hom)
      change IsUnit (x.val.1 - x.val.1) at h'
      simpa only [sub_self, map_zero, not_isUnit_zero] using h'.map (toResidue A).hom)

/-- The fibre product `A ×_k TrivSqZeroExt k I`, viewed as an object of
`ArtinianLocalAlgCat`. -/
noncomputable def squareZeroPullback : ArtinianLocalAlgCat Λ k :=
  of (AlgHom.pullback (toResidue A).hom (squareZeroToResidue Λ k I).hom)
    (squareZeroPullbackResidueFieldIso A I)

/-- The bundled square-zero fibre product has the algebra-pullback carrier. -/
theorem squareZeroPullback_carrier :
    (squareZeroPullback A I).carrier =
      (AlgHom.pullback (toResidue A).hom (squareZeroToResidue Λ k I).hom : Type u) := rfl

/-- The first projection `A ×_k k[I] ⟶ A`. -/
noncomputable def squareZeroPullbackFst : squareZeroPullback A I ⟶ A :=
  Hom.of (AlgHom.pullbackFst (toResidue A).hom (squareZeroToResidue Λ k I).hom)
    (instIsLocalHom_squareZeroPullbackFst A I) (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      rfl)

/-- The second projection `A ×_k k[I] ⟶ k[I]`. -/
noncomputable def squareZeroPullbackSnd : squareZeroPullback A I ⟶ squareZero Λ k I :=
  Hom.of (AlgHom.pullbackSnd (toResidue A).hom (squareZeroToResidue Λ k I).hom)
    (instIsLocalHom_squareZeroPullbackSnd A I) (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      exact x.property.symm)

/-- The canonical section `A ⟶ A ×_k k[I]` of the first projection. -/
noncomputable def squareZeroPullbackSection : A ⟶ squareZeroPullback A I :=
  Hom.of (squareZeroPullbackSectionHom A I) (instIsLocalHom_squareZeroPullbackSectionHom A I)
    (by
      apply AlgHom.ext
      intro x
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      rfl)

/-- The composite `A ×_k k[I] ⟶ B` of the first projection with a further map `A ⟶ B`. -/
noncomputable abbrev squareZeroPullbackToBase {B : ArtinianLocalAlgCat Λ k} (f : A ⟶ B) :
    squareZeroPullback A I ⟶ B :=
  squareZeroPullbackFst A I ≫ f

/-- The composite `A ×_k k[I] ⟶ k` of the second projection with `k[I] ⟶ k`. -/
noncomputable abbrev squareZeroPullbackSndToResidue :
    squareZeroPullback A I ⟶ residue Λ k :=
  squareZeroPullbackSnd A I ≫ squareZeroToResidue Λ k I

/-- The underlying algebra map of `squareZeroPullbackFst` is the first algebra projection. -/
theorem squareZeroPullbackFst_hom :
    (squareZeroPullbackFst A I).hom =
      AlgHom.pullbackFst (toResidue A).hom (squareZeroToResidue Λ k I).hom := rfl

/-- The underlying algebra map of `squareZeroPullbackSnd` is the second algebra projection. -/
theorem squareZeroPullbackSnd_hom :
    (squareZeroPullbackSnd A I).hom =
      AlgHom.pullbackSnd (toResidue A).hom (squareZeroToResidue Λ k I).hom := rfl

/-- The canonical section is a section of the first projection. -/
theorem squareZeroPullbackSection_comp_fst :
    squareZeroPullbackSection A I ≫ squareZeroPullbackFst A I = 𝟙 A := by
  apply Hom.ext
  rfl

/-- The square-zero cospan square is a pullback in `ArtinianLocalAlgCat`. -/
theorem isPullback_squareZeroPullback :
    IsPullback (squareZeroPullbackFst A I) (squareZeroPullbackSnd A I)
      (toResidue A) (squareZeroToResidue Λ k I) := by
  have w : squareZeroPullbackFst A I ≫ toResidue A =
      squareZeroPullbackSnd A I ≫ squareZeroToResidue Λ k I := by
    apply Hom.ext
    apply AlgHom.ext
    intro x
    exact x.property
  let lift (s : Limits.PullbackCone (toResidue A) (squareZeroToResidue Λ k I)) :
      s.pt ⟶ squareZeroPullback A I := by
    let hom : s.pt.carrier →ₐ[Λ] (squareZeroPullback A I).carrier :=
      AlgHom.codRestrict (s.fst.hom.prod s.snd.hom) _
        (fun x => congrArg (fun (f : s.pt ⟶ residue Λ k) => f.hom x) s.condition)
    have hlocal : IsLocalHom hom := by
      refine ⟨fun x hx => ?_⟩
      apply s.fst.isLocalHom.map_nonunit x
      exact hx.map (AlgHom.pullbackFst (toResidue A).hom (squareZeroToResidue Λ k I).hom)
    refine Hom.of hom hlocal ?_
    apply AlgHom.ext
    intro x
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    exact congrArg (fun h => h (IsLocalRing.residue s.pt.carrier x)) s.fst.residue_compat
  refine { w := w, isLimit' := ⟨Limits.PullbackCone.IsLimit.mk w lift ?_ ?_ ?_⟩ }
  · intro s
    apply Hom.ext
    apply AlgHom.ext
    intro x
    rfl
  · intro s
    apply Hom.ext
    apply AlgHom.ext
    intro x
    rfl
  · intro s m hm1 hm2
    apply Hom.ext
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    exact Prod.ext (congrArg (fun f => f.hom x) hm1)
      (congrArg (fun f => f.hom x) hm2)

/-- The two projections of `A ×_k k[I]` agree after composing to the residue field. -/
theorem squareZeroPullbackFst_comp_toResidue :
    squareZeroPullbackFst A I ≫ toResidue A =
      squareZeroPullbackSnd A I ≫ squareZeroToResidue Λ k I :=
  (isPullback_squareZeroPullback A I).w

end ArtinianLocalAlgCat
