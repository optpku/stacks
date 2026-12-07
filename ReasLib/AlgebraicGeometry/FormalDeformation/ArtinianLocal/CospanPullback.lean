module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.LocalRing.Pullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Instances
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmallExtension
public import ReasLib.RingTheory.LocalRing.Length.ResidueImage
public import ReasLib.RingTheory.LocalRing.ResidueField.Surjective
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Henselian

/-!
# Fibre products of cospans in `ArtinianLocalAlgCat`

The fibre product of a cospan of residue-identified Artinian local algebras is
the algebra pullback of its underlying maps, with the induced residue-field
identification.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

variable {A A1 A2 : ArtinianLocalAlgCat Λ k}

private theorem cospanPullback_hom_ext {B C : ArtinianLocalAlgCat Λ k}
    {f g : B ⟶ C} (h : f.hom = g.hom) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      change f = g at h
      subst g
      cases hf
      cases hg
      rfl

/-- The pullback of a local algebra map has a local carrier. -/
instance instIsLocalRing_cospanPullback (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) :
    IsLocalRing (AlgHom.pullback f1.hom f2.hom) :=
  @AlgHom.isLocalRing_pullback _ _ _ _ _ _ _ _ _ _ _ _ f1.hom f2.hom f2.isLocalHom

/-- The algebra pullback is Artinian. -/
instance instIsArtinianRing_cospanPullback (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) :
    IsArtinianRing (AlgHom.pullback f1.hom f2.hom) := by
  have art (B : ArtinianLocalAlgCat Λ k) : IsArtinian Λ B.carrier := by
    have hl : Module.length Λ B.carrier ≠ ⊤ := by
      rw [← IsLocalRing.length_mul_finrank_eq_length B.residueFieldIso]
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
        (Module.length_ne_top (R := B.carrier) (M := B.carrier))
      rw [← hn, ← Nat.cast_mul]
      exact ENat.coe_ne_top _
    exact (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (Module.length_ne_top_iff.mp hl)).2
  letI := art A1
  letI := art A2
  have hp : IsArtinian Λ (AlgHom.pullback f1.hom f2.hom) :=
    isArtinian_of_injective (AlgHom.pullback f1.hom f2.hom).val.toLinearMap
      Subtype.val_injective
  exact isArtinian_of_tower Λ hp

/-- The first algebra projection is local. -/
instance instIsLocalHom_cospanPullbackFst (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) :
    IsLocalHom (AlgHom.pullbackFst f1.hom f2.hom) := by
  let h : IsLocalHom (f1.hom.toRingHom.pullbackFst f2.hom.toRingHom) :=
    @RingHom.isLocalHom_pullbackFst _ _ _ _ _ _ f1.hom.toRingHom f2.hom.toRingHom
      ⟨fun x hx => f2.isLocalHom.map_nonunit x hx⟩
  exact ⟨fun x hx => h.map_nonunit x hx⟩

/-- The second algebra projection is local. -/
instance instIsLocalHom_cospanPullbackSnd (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) :
    IsLocalHom (AlgHom.pullbackSnd f1.hom f2.hom) := by
  let h : IsLocalHom (f1.hom.toRingHom.pullbackSnd f2.hom.toRingHom) :=
    @RingHom.isLocalHom_pullbackSnd _ _ _ _ _ _ f1.hom.toRingHom f2.hom.toRingHom
      ⟨fun x hx => f1.isLocalHom.map_nonunit x hx⟩
  exact ⟨fun x hx => h.map_nonunit x hx⟩

/-- The section algebra map has image in the pullback. -/
theorem cospanPullbackSectionHom_mem (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) (u : A1.carrier) :
    (AlgHom.prod (AlgHom.id Λ A1.carrier) h.hom u) ∈
      AlgHom.pullback f1.hom f2.hom := by
  change f1.hom u = f2.hom (h.hom u)
  exact (DFunLike.congr_fun (congrArg Hom.hom hh) u).symm

/-- The section algebra map sends `u` to `(u, h(u))`. -/
noncomputable def cospanPullbackSectionHom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    A1.carrier →ₐ[Λ] AlgHom.pullback f1.hom f2.hom :=
  AlgHom.codRestrict
    (AlgHom.prod (AlgHom.id Λ A1.carrier) h.hom)
    (AlgHom.pullback f1.hom f2.hom)
    (cospanPullbackSectionHom_mem f1 f2 h hh)

/-- The section algebra map is local. -/
theorem cospanPullbackSectionHom_isLocalHom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    IsLocalHom (cospanPullbackSectionHom f1 f2 h hh) := by
  refine ⟨fun x hx => ?_⟩
  exact hx.map (AlgHom.pullbackFst f1.hom f2.hom).toRingHom

/-- The section algebra map is local as a ring homomorphism. -/
instance instIsLocalHom_cospanPullbackSectionHom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    IsLocalHom (cospanPullbackSectionHom f1 f2 h hh) :=
  cospanPullbackSectionHom_isLocalHom f1 f2 h hh

/-- The first residue-field map is inverse to the section-induced map. -/
theorem cospanPullbackResidueFieldIso_left_inv (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    Function.LeftInverse
      (A1.residueFieldIso.toAlgHom.comp
        (ResidueField.mapAlgHom (AlgHom.pullbackFst f1.hom f2.hom)))
      ((ResidueField.mapAlgHom (cospanPullbackSectionHom f1 f2 h hh)).comp
        A1.residueFieldIso.symm.toAlgHom) := by
  intro x
  change A1.residueFieldIso
    (ResidueField.mapAlgHom (AlgHom.pullbackFst f1.hom f2.hom)
      (ResidueField.mapAlgHom (cospanPullbackSectionHom f1 f2 h hh)
        (A1.residueFieldIso.symm x))) = x
  obtain ⟨a, ha⟩ := residue_surjective (A1.residueFieldIso.symm x)
  rw [← ha, ResidueField.mapAlgHom_residue, ResidueField.mapAlgHom_residue]
  change A1.residueFieldIso (residue _ a) = x
  rw [ha]
  exact A1.residueFieldIso.apply_symm_apply x

/-- The section-induced residue-field map is inverse to the first projection map. -/
theorem cospanPullbackResidueFieldIso_right_inv (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    Function.RightInverse
      (A1.residueFieldIso.toAlgHom.comp
        (ResidueField.mapAlgHom (AlgHom.pullbackFst f1.hom f2.hom)))
      ((ResidueField.mapAlgHom (cospanPullbackSectionHom f1 f2 h hh)).comp
        A1.residueFieldIso.symm.toAlgHom) := by
  intro x
  apply (RingHom.injective (A1.residueFieldIso.toAlgHom.comp
    (ResidueField.mapAlgHom (AlgHom.pullbackFst f1.hom f2.hom))).toRingHom)
  exact cospanPullbackResidueFieldIso_left_inv f1 f2 h hh _

/-- The pullback residue field is identified with `k` through its first projection. -/
noncomputable def cospanPullbackResidueFieldIso (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    ResidueField (AlgHom.pullback f1.hom f2.hom) ≃ₐ[Λ] k :=
  AlgEquiv.ofAlgHom
    (A1.residueFieldIso.toAlgHom.comp
      (ResidueField.mapAlgHom (AlgHom.pullbackFst f1.hom f2.hom)))
    ((ResidueField.mapAlgHom (cospanPullbackSectionHom f1 f2 h hh)).comp
      A1.residueFieldIso.symm.toAlgHom)
    (AlgHom.ext (cospanPullbackResidueFieldIso_left_inv f1 f2 h hh))
    (AlgHom.ext (cospanPullbackResidueFieldIso_right_inv f1 f2 h hh))

/-- The cospan pullback is bundled as an Artinian local algebra. -/
noncomputable def cospanPullback (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) : ArtinianLocalAlgCat Λ k :=
  of (AlgHom.pullback f1.hom f2.hom) (cospanPullbackResidueFieldIso f1 f2 h hh)

/-- The bundled cospan pullback has the algebra-pullback carrier. -/
theorem cospanPullback_carrier (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    (cospanPullback f1 f2 h hh).carrier = CommRingCat.of (AlgHom.pullback f1.hom f2.hom) := rfl

/-- Residue compatibility for the first projection. -/
theorem cospanPullbackFst_residue_compat (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    residueCompat (AlgHom.pullbackFst f1.hom f2.hom)
      (instIsLocalHom_cospanPullbackFst f1 f2) =
      residueIsoHom (cospanPullback f1 f2 h hh) := rfl

/-- Residue compatibility for the second projection. -/
theorem cospanPullbackSnd_residue_compat (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    residueCompat (AlgHom.pullbackSnd f1.hom f2.hom)
      (instIsLocalHom_cospanPullbackSnd f1 f2) =
      residueIsoHom (cospanPullback f1 f2 h hh) := by
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  change A2.residueFieldIso (residue _ x.1.2) = A1.residueFieldIso (residue _ x.1.1)
  calc
    _ = A.residueFieldIso (residue _ (f2.hom x.1.2)) :=
      (DFunLike.congr_fun (Hom.residue_compat f2) (residue _ x.1.2)).symm
    _ = A.residueFieldIso (residue _ (f1.hom x.1.1)) :=
      congrArg (fun a => A.residueFieldIso (residue _ a)) x.2.symm
    _ = _ := DFunLike.congr_fun (Hom.residue_compat f1) (residue _ x.1.1)

/-- The first projection of the bundled cospan pullback. -/
noncomputable def cospanPullbackFst (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) : cospanPullback f1 f2 h hh ⟶ A1 :=
  Hom.of (AlgHom.pullbackFst f1.hom f2.hom)
    (instIsLocalHom_cospanPullbackFst f1 f2)
    (cospanPullbackFst_residue_compat f1 f2 h hh)

/-- The second projection of the bundled cospan pullback. -/
noncomputable def cospanPullbackSnd (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) : cospanPullback f1 f2 h hh ⟶ A2 :=
  Hom.of (AlgHom.pullbackSnd f1.hom f2.hom)
    (instIsLocalHom_cospanPullbackSnd f1 f2)
    (cospanPullbackSnd_residue_compat f1 f2 h hh)

/-- The canonical section preserves the chosen residue identifications. -/
theorem cospanPullbackSection_residue_compat (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    residueCompat (B := cospanPullback f1 f2 h hh) (cospanPullbackSectionHom f1 f2 h hh)
      (instIsLocalHom_cospanPullbackSectionHom f1 f2 h hh) = residueIsoHom A1 := by
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  rfl

/-- The section is a morphism into the bundled pullback. -/
noncomputable def cospanPullbackSection (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) : A1 ⟶ cospanPullback f1 f2 h hh :=
  Hom.of (cospanPullbackSectionHom f1 f2 h hh)
    (instIsLocalHom_cospanPullbackSectionHom f1 f2 h hh)
    (cospanPullbackSection_residue_compat f1 f2 h hh)

/-- The lift algebra map has image in the pullback. -/
theorem cospanPullbackLiftHom_mem {B : ArtinianLocalAlgCat Λ k}
  (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) (h : A1 ⟶ A2) (hh : h ≫ f2 = f1)
    (g₁ : B ⟶ A1) (g₂ : B ⟶ A2) (hg : g₁ ≫ f1 = g₂ ≫ f2) (z : B.carrier) :
    (AlgHom.prod g₁.hom g₂.hom z) ∈ AlgHom.pullback f1.hom f2.hom := by
  exact DFunLike.congr_fun (congrArg Hom.hom hg) z

/-- The underlying algebra map induced by two compatible cospan legs. -/
noncomputable def cospanPullbackLiftHom {B : ArtinianLocalAlgCat Λ k}
    (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) (h : A1 ⟶ A2) (hh : h ≫ f2 = f1)
    (g₁ : B ⟶ A1) (g₂ : B ⟶ A2) (hg : g₁ ≫ f1 = g₂ ≫ f2) :
    B.carrier →ₐ[Λ] (cospanPullback f1 f2 h hh).carrier :=
  AlgHom.codRestrict (AlgHom.prod g₁.hom g₂.hom) (AlgHom.pullback f1.hom f2.hom)
    (cospanPullbackLiftHom_mem f1 f2 h hh g₁ g₂ hg)

/-- The algebra map induced by compatible cospan legs is local. -/
theorem cospanPullbackLiftHom_isLocalHom {B : ArtinianLocalAlgCat Λ k}
    (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) (h : A1 ⟶ A2) (hh : h ≫ f2 = f1)
    (g₁ : B ⟶ A1) (g₂ : B ⟶ A2) (hg : g₁ ≫ f1 = g₂ ≫ f2) :
    IsLocalHom (cospanPullbackLiftHom f1 f2 h hh g₁ g₂ hg) := by
  refine ⟨fun x hx => ?_⟩
  exact g₁.isLocalHom.map_nonunit x
    (hx.map (AlgHom.pullbackFst f1.hom f2.hom).toRingHom)

/-- The induced lift algebra map has a reusable localness instance. -/
instance instIsLocalHom_cospanPullbackLiftHom {B : ArtinianLocalAlgCat Λ k}
    (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) (h : A1 ⟶ A2) (hh : h ≫ f2 = f1)
    (g₁ : B ⟶ A1) (g₂ : B ⟶ A2) (hg : g₁ ≫ f1 = g₂ ≫ f2) :
    IsLocalHom (cospanPullbackLiftHom f1 f2 h hh g₁ g₂ hg) :=
  cospanPullbackLiftHom_isLocalHom f1 f2 h hh g₁ g₂ hg

/-- The induced lift algebra map preserves the chosen residue identifications. -/
theorem cospanPullbackLiftHom_residue_compat {B : ArtinianLocalAlgCat Λ k}
    (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) (h : A1 ⟶ A2) (hh : h ≫ f2 = f1)
    (g₁ : B ⟶ A1) (g₂ : B ⟶ A2) (hg : g₁ ≫ f1 = g₂ ≫ f2) :
    residueCompat (cospanPullbackLiftHom f1 f2 h hh g₁ g₂ hg)
      (instIsLocalHom_cospanPullbackLiftHom f1 f2 h hh g₁ g₂ hg) =
      residueIsoHom B := by
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  exact DFunLike.congr_fun (Hom.residue_compat g₁) (residue _ x)

/-- The induced map into the cospan pullback. -/
noncomputable def cospanPullbackLift {B : ArtinianLocalAlgCat Λ k}
    (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) (h : A1 ⟶ A2) (hh : h ≫ f2 = f1)
    (g₁ : B ⟶ A1) (g₂ : B ⟶ A2) (hg : g₁ ≫ f1 = g₂ ≫ f2) :
    B ⟶ cospanPullback f1 f2 h hh :=
  Hom.of (cospanPullbackLiftHom f1 f2 h hh g₁ g₂ hg)
    (instIsLocalHom_cospanPullbackLiftHom f1 f2 h hh g₁ g₂ hg)
    (cospanPullbackLiftHom_residue_compat f1 f2 h hh g₁ g₂ hg)

/-- The underlying algebra map of the first cospan-pullback projection. -/
theorem cospanPullbackFst_hom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    (cospanPullbackFst f1 f2 h hh).hom = AlgHom.pullbackFst f1.hom f2.hom := rfl

/-- The underlying algebra map of the second cospan-pullback projection. -/
theorem cospanPullbackSnd_hom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    (cospanPullbackSnd f1 f2 h hh).hom = AlgHom.pullbackSnd f1.hom f2.hom := rfl

/-- The two cospan-pullback projections agree after mapping to the base. -/
theorem cospanPullbackFst_comp_eq_snd_comp (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    cospanPullbackFst f1 f2 h hh ≫ f1 = cospanPullbackSnd f1 f2 h hh ≫ f2 := by
  apply cospanPullback_hom_ext
  exact AlgHom.pullback_comm_sq f1.hom f2.hom

/-- The canonical section is a section of the first projection. -/
theorem cospanPullbackSection_comp_fst (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    cospanPullbackSection f1 f2 h hh ≫ cospanPullbackFst f1 f2 h hh = 𝟙 A1 := by
  apply cospanPullback_hom_ext
  rfl

/-- The cospan-pullback lift projects to its first prescribed map. -/
theorem cospanPullbackLift_comp_fst {B : ArtinianLocalAlgCat Λ k}
    (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) (h : A1 ⟶ A2) (hh : h ≫ f2 = f1)
    (g₁ : B ⟶ A1) (g₂ : B ⟶ A2) (hg : g₁ ≫ f1 = g₂ ≫ f2) :
    cospanPullbackLift f1 f2 h hh g₁ g₂ hg ≫ cospanPullbackFst f1 f2 h hh = g₁ := by
  apply cospanPullback_hom_ext
  rfl

/-- The cospan-pullback lift projects to its second prescribed map. -/
theorem cospanPullbackLift_comp_snd {B : ArtinianLocalAlgCat Λ k}
    (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) (h : A1 ⟶ A2) (hh : h ≫ f2 = f1)
    (g₁ : B ⟶ A1) (g₂ : B ⟶ A2) (hg : g₁ ≫ f1 = g₂ ≫ f2) :
    cospanPullbackLift f1 f2 h hh g₁ g₂ hg ≫ cospanPullbackSnd f1 f2 h hh = g₂ := by
  apply cospanPullback_hom_ext
  rfl

/-- The cospan-pullback square satisfies the categorical universal property. -/
theorem isPullback_cospanPullback (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : A1 ⟶ A2) (hh : h ≫ f2 = f1) :
    IsPullback (cospanPullbackFst f1 f2 h hh) (cospanPullbackSnd f1 f2 h hh) f1 f2 := by
  apply IsPullback.of_isLimit
    (c := Limits.PullbackCone.mk _ _ (cospanPullbackFst_comp_eq_snd_comp f1 f2 h hh))
  apply Limits.PullbackCone.IsLimit.mk _
    (fun s => cospanPullbackLift f1 f2 h hh s.fst s.snd s.condition)
  · intro s
    exact cospanPullbackLift_comp_fst f1 f2 h hh s.fst s.snd s.condition
  · intro s
    exact cospanPullbackLift_comp_snd f1 f2 h hh s.fst s.snd s.condition
  · intro s m hm₁ hm₂
    apply cospanPullback_hom_ext
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact DFunLike.congr_fun (congrArg Hom.hom hm₁) x
    · exact DFunLike.congr_fun (congrArg Hom.hom hm₂) x

/-- The residue comparison of an algebra pullback with `k` through its first projection. -/
noncomputable def pullbackResidueFieldHom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) :
    ResidueField (AlgHom.pullback f1.hom f2.hom) →ₐ[Λ] k :=
  A1.residueFieldIso.toAlgHom.comp
    (ResidueField.mapAlgHom (AlgHom.pullbackFst f1.hom f2.hom))

/-- The residue comparison sends the residue of a pair to that of its first component. -/
theorem pullbackResidueFieldHom_apply (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (x : AlgHom.pullback f1.hom f2.hom) :
    pullbackResidueFieldHom f1 f2 (residue _ x) =
      A1.residueFieldIso (residue _ (AlgHom.pullbackFst f1.hom f2.hom x)) := rfl

private theorem residueFieldIso_hom_apply (f : A1 ⟶ A) (x : A1.carrier) :
    A.residueFieldIso (residue _ (f.hom x)) = A1.residueFieldIso (residue _ x) :=
  DFunLike.congr_fun (Hom.residue_compat f) (residue _ x)

/-- The residue comparisons through the two projections agree. -/
theorem pullbackResidueFieldHom_eq_snd (f1 : A1 ⟶ A) (f2 : A2 ⟶ A) :
    pullbackResidueFieldHom f1 f2 =
      A2.residueFieldIso.toAlgHom.comp
        (ResidueField.mapAlgHom (AlgHom.pullbackSnd f1.hom f2.hom)) := by
  ext x
  obtain ⟨x, rfl⟩ := residue_surjective x
  change A1.residueFieldIso (residue _ x.1.1) = A2.residueFieldIso (residue _ x.1.2)
  calc
    _ = A.residueFieldIso (residue _ (f1.hom x.1.1)) :=
      (residueFieldIso_hom_apply f1 _).symm
    _ = A.residueFieldIso (residue _ (f2.hom x.1.2)) :=
      congrArg (fun a => A.residueFieldIso (residue _ a)) x.2
    _ = _ := residueFieldIso_hom_apply f2 _

/-- A surjective leg makes the canonical pullback residue comparison surjective. -/
theorem surjective_pullbackResidueFieldHom_of_surjective (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    Function.Surjective (pullbackResidueFieldHom f1 f2) := by
  rcases h with h | h
  · letI : IsLocalHom (AlgHom.pullbackSnd f1.hom f2.hom).toRingHom :=
      ⟨fun x hx => (instIsLocalHom_cospanPullbackSnd f1 f2).map_nonunit x hx⟩
    rw [pullbackResidueFieldHom_eq_snd]
    exact A2.residueFieldIso.surjective.comp
      (RingHom.ResidueField.map_bijective_of_surjective
        (AlgHom.pullbackSnd f1.hom f2.hom).toRingHom
        (AlgHom.surjective_pullbackSnd_of_surjective f1.hom f2.hom h)).2
  · letI : IsLocalHom (AlgHom.pullbackFst f1.hom f2.hom).toRingHom :=
      ⟨fun x hx => (instIsLocalHom_cospanPullbackFst f1 f2).map_nonunit x hx⟩
    exact A1.residueFieldIso.surjective.comp
      (RingHom.ResidueField.map_bijective_of_surjective
        (AlgHom.pullbackFst f1.hom f2.hom).toRingHom
        (AlgHom.surjective_pullbackFst_of_surjective f1.hom f2.hom h)).2

/-- A pullback with a surjective leg has its residue field canonically identified with `k`. -/
noncomputable def pullbackResidueFieldIso (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    ResidueField (AlgHom.pullback f1.hom f2.hom) ≃ₐ[Λ] k :=
  AlgEquiv.ofBijective (pullbackResidueFieldHom f1 f2)
    ⟨RingHom.injective (pullbackResidueFieldHom f1 f2).toRingHom,
      surjective_pullbackResidueFieldHom_of_surjective f1 f2 h⟩

/-- The residue equivalence for a surjective leg has the canonical comparison as forward map. -/
theorem pullbackResidueFieldIso_toAlgHom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    (pullbackResidueFieldIso f1 f2 h).toAlgHom = pullbackResidueFieldHom f1 f2 := rfl

/-- The algebra pullback with a surjective leg is a residue-identified Artinian local algebra. -/
noncomputable def pullback (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    ArtinianLocalAlgCat Λ k :=
  of (AlgHom.pullback f1.hom f2.hom) (pullbackResidueFieldIso f1 f2 h)

/-- The bundled pullback has the concrete algebra-pullback carrier. -/
theorem pullback_carrier (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    ((pullback f1 f2 h).carrier : Type u) = AlgHom.pullback f1.hom f2.hom := rfl

/-- The first projection preserves the chosen residue identifications. -/
theorem pullbackFst_residue_compat (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    residueCompat (AlgHom.pullbackFst f1.hom f2.hom)
      (instIsLocalHom_cospanPullbackFst f1 f2) = residueIsoHom (pullback f1 f2 h) := rfl

/-- The second projection preserves the chosen residue identifications. -/
theorem pullbackSnd_residue_compat (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    residueCompat (AlgHom.pullbackSnd f1.hom f2.hom)
      (instIsLocalHom_cospanPullbackSnd f1 f2) = residueIsoHom (pullback f1 f2 h) := by
  exact (pullbackResidueFieldHom_eq_snd f1 f2).symm

/-- The first projection of the bundled pullback. -/
noncomputable def pullbackFst (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    pullback f1 f2 h ⟶ A1 :=
  Hom.of (AlgHom.pullbackFst f1.hom f2.hom) (instIsLocalHom_cospanPullbackFst f1 f2)
    (pullbackFst_residue_compat f1 f2 h)

/-- The second projection of the bundled pullback. -/
noncomputable def pullbackSnd (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    pullback f1 f2 h ⟶ A2 :=
  Hom.of (AlgHom.pullbackSnd f1.hom f2.hom) (instIsLocalHom_cospanPullbackSnd f1 f2)
    (pullbackSnd_residue_compat f1 f2 h)

/-- The underlying algebra map of the first projection is the algebra-pullback projection. -/
theorem pullbackFst_hom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    (pullbackFst f1 f2 h).hom = AlgHom.pullbackFst f1.hom f2.hom := rfl

/-- The underlying algebra map of the second projection is the algebra-pullback projection. -/
theorem pullbackSnd_hom (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    (pullbackSnd f1 f2 h).hom = AlgHom.pullbackSnd f1.hom f2.hom := rfl

/-- A pullback with a surjective leg satisfies the categorical universal property. -/
theorem isPullback_pullback (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective f1.hom ∨ Function.Surjective f2.hom) :
    IsPullback (pullbackFst f1 f2 h) (pullbackSnd f1 f2 h) f1 f2 := by
  let liftHom (s : Limits.PullbackCone f1 f2) :
      s.pt.carrier →ₐ[Λ] (pullback f1 f2 h).carrier :=
    AlgHom.codRestrict (AlgHom.prod s.fst.hom s.snd.hom)
      (AlgHom.pullback f1.hom f2.hom)
      (fun x => DFunLike.congr_fun (congrArg Hom.hom s.condition) x)
  have liftLocal (s : Limits.PullbackCone f1 f2) : IsLocalHom (liftHom s) :=
    ⟨fun x hx => s.fst.isLocalHom.map_nonunit x
      (hx.map (AlgHom.pullbackFst f1.hom f2.hom).toRingHom)⟩
  have liftCompat (s : Limits.PullbackCone f1 f2) :
      residueCompat (liftHom s) (liftLocal s) = residueIsoHom s.pt := by
    ext x
    obtain ⟨x, rfl⟩ := residue_surjective x
    exact DFunLike.congr_fun (Hom.residue_compat s.fst) (residue _ x)
  let lift (s : Limits.PullbackCone f1 f2) : s.pt ⟶ pullback f1 f2 h :=
    Hom.of (liftHom s) (liftLocal s) (liftCompat s)
  have comm : pullbackFst f1 f2 h ≫ f1 = pullbackSnd f1 f2 h ≫ f2 := by
    apply cospanPullback_hom_ext
    exact AlgHom.pullback_comm_sq f1.hom f2.hom
  apply IsPullback.of_isLimit (c := Limits.PullbackCone.mk _ _ comm)
  apply Limits.PullbackCone.IsLimit.mk _ lift
  · intro s
    apply cospanPullback_hom_ext
    rfl
  · intro s
    apply cospanPullback_hom_ext
    rfl
  · intro s m hm₁ hm₂
    apply cospanPullback_hom_ext
    apply AlgHom.ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact DFunLike.congr_fun (congrArg Hom.hom hm₁) x
    · exact DFunLike.congr_fun (congrArg Hom.hom hm₂) x

/-- A residue-surjective algebra pullback is a residue-identified Artinian local algebra. -/
noncomputable def pullbackOfResidueSurjective (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective (pullbackResidueFieldHom f1 f2)) : ArtinianLocalAlgCat Λ k :=
  of (AlgHom.pullback f1.hom f2.hom)
    (AlgEquiv.ofBijective (pullbackResidueFieldHom f1 f2)
      ⟨RingHom.injective (pullbackResidueFieldHom f1 f2).toRingHom, h⟩)

/-- A residue-surjective pullback has the concrete carrier and canonical residue comparison. -/
theorem pullbackOfResidueSurjective_spec (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    (h : Function.Surjective (pullbackResidueFieldHom f1 f2)) :
    ((pullbackOfResidueSurjective f1 f2 h).carrier : Type u) = AlgHom.pullback f1.hom f2.hom ∧
      (pullbackOfResidueSurjective f1 f2 h).residueFieldIso.toAlgHom =
        pullbackResidueFieldHom f1 f2 := ⟨rfl, rfl⟩

/-- Pulling back a small second leg gives a small first projection. -/
instance instIsSmallExtension_pullbackFst (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    [IsSmallExtension f2] :
    IsSmallExtension (pullbackFst f1 f2 (Or.inr IsSmallExtension.surjective)) := by
  let P := pullback f1 f2 (Or.inr IsSmallExtension.surjective)
  let π := pullbackFst f1 f2 (Or.inr IsSmallExtension.surjective)
  obtain ⟨x, hx, hxspan, hann⟩ := IsSmallExtension.exists_generator f2
  have hxker : f2.hom x = 0 := by
    change x ∈ RingHom.ker f2.toRingHom
    rw [hxspan]
    exact Ideal.mem_span_singleton_self x
  let t : P.carrier := ⟨(0, x), by
    change f1.hom 0 = f2.hom x
    rw [map_zero, hxker]⟩
  have ht : t ∈ RingHom.ker π.toRingHom := rfl
  have hgen : RingHom.ker π.toRingHom = Ideal.span {t} := by
    apply le_antisymm
    · intro z hz
      have hz₁ : z.1.1 = 0 := hz
      have hz₂ : z.1.2 ∈ RingHom.ker f2.toRingHom := by
        change f2.hom z.1.2 = 0
        exact z.2.symm.trans ((congrArg f1.hom hz₁).trans (map_zero _))
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hxspan ▸ hz₂)
      obtain ⟨q, hq⟩ := surjective_pullbackResidueFieldHom_of_surjective f1 f2
        (Or.inr IsSmallExtension.surjective) (A2.residueFieldIso (residue _ a))
      obtain ⟨b, rfl⟩ := residue_surjective q
      have hb : residue _ b.1.2 = residue _ a := A2.residueFieldIso.injective
        ((DFunLike.congr_fun (pullbackResidueFieldHom_eq_snd f1 f2)
          (residue _ b)).symm.trans hq)
      have hba : b.1.2 - a ∈ maximalIdeal A2 := by
        change b.1.2 - a ∈ IsLocalRing.maximalIdeal A2.carrier
        rw [← residue_eq_zero_iff, map_sub, hb, sub_self]
      have hbmul : b.1.2 * x = a * x :=
        sub_eq_zero.mp (by simpa only [sub_mul] using hann (b.1.2 - a) hba)
      apply Ideal.mem_span_singleton'.mpr
      refine ⟨b, Subtype.ext (Prod.ext ?_ ?_)⟩
      · change b.1.1 * 0 = z.1.1
        simp [hz₁]
      · exact hbmul.trans ha
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  apply (isSmallExtension_iff π).mpr
  refine ⟨AlgHom.surjective_pullbackFst_of_surjective f1.hom f2.hom
    IsSmallExtension.surjective, ?_, ?_, ?_⟩
  · rw [hgen]
    infer_instance
  · intro hzero
    have htzero : t = 0 := Ideal.mem_bot.mp (hzero ▸ ht)
    exact hx (congrArg (fun z : P.carrier => z.1.2) htzero)
  · apply le_antisymm ?_ bot_le
    apply Ideal.mul_le.mpr
    intro m hm z hz
    apply Ideal.mem_bot.mpr
    apply Subtype.ext
    apply Prod.ext
    · change m.1.1 * z.1.1 = 0
      change z.1.1 = 0 at hz
      rw [hz, mul_zero]
    · have hm₂ : m.1.2 ∈ maximalIdeal A2 := by
        change ¬ IsUnit m.1.2
        change ¬ IsUnit m at hm
        exact fun hu => hm ((instIsLocalHom_cospanPullbackSnd f1 f2).map_nonunit m hu)
      have hz₂ : z.1.2 ∈ RingHom.ker f2.toRingHom := by
        change f2.hom z.1.2 = 0
        change z.1.1 = 0 at hz
        exact z.2.symm.trans ((congrArg f1.hom hz).trans (map_zero _))
      exact Ideal.mem_bot.mp ((IsSmallExtension.ker_annihilated (f := f2)) ▸
        Ideal.mul_mem_mul hm₂ hz₂)

private theorem exists_root_with_residue (B : ArtinianLocalAlgCat Λ k)
    (p : Polynomial Λ) (hp : p.Monic) (x : k)
    (hx : Polynomial.aeval x p = 0) (hx' : Polynomial.aeval x p.derivative ≠ 0) :
    ∃ b : B.carrier, Polynomial.aeval b p = 0 ∧
      B.residueFieldIso (residue _ b) = x := by
  letI : HenselianLocalRing B.carrier :=
    { toIsLocalRing := inferInstance
      is_henselian := fun f hf a₀ h₀ h' =>
        HenselianRing.is_henselian f hf a₀ h₀ (h'.map (residue B.carrier)) }
  let r : B.carrier →ₐ[Λ] k :=
    B.residueFieldIso.toAlgHom.comp (Ideal.Quotient.mkₐ Λ (IsLocalRing.maximalIdeal B.carrier))
  have hr : Function.Surjective r := B.residueFieldIso.surjective.comp residue_surjective
  obtain ⟨b, hb, hbx⟩ := ((HenselianLocalRing.TFAE B.carrier).out 0 2 rfl rfl).mp
    (inferInstance : HenselianLocalRing B.carrier)
    r.toRingHom hr (p.map (algebraMap Λ B.carrier)) (hp.map _) x
    (by simpa [Polynomial.eval₂_map, Polynomial.aeval_def] using hx)
    (by simpa [Polynomial.derivative_map, Polynomial.eval₂_map, Polynomial.aeval_def] using hx')
  exact ⟨b, by simpa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using hb, hbx⟩

/-- Separability over the base image makes the canonical pullback residue comparison surjective. -/
theorem surjective_pullbackResidueFieldHom_of_separable (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    [Algebra.IsSeparable (Algebra.residueImage Λ k) k] :
    Function.Surjective (pullbackResidueFieldHom f1 f2) := by
  intro x
  have hs := Algebra.IsSeparable.isSeparable (Algebra.residueImage Λ k) x
  obtain ⟨p, hp, -, hpm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective
      (f := algebraMap Λ (Algebra.residueImage Λ k))
      Ideal.Quotient.mk_surjective (minpoly (Algebra.residueImage Λ k) x))
    (minpoly.monic hs.isIntegral)
  have heval (q : Polynomial Λ) : Polynomial.aeval x q =
      Polynomial.aeval x (q.map (algebraMap Λ (Algebra.residueImage Λ k))) :=
    Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq Λ (Algebra.residueImage Λ k) k)
      q x
  have hx : Polynomial.aeval x p = 0 := by
    rw [heval, hp, minpoly.aeval]
  have hx' : Polynomial.aeval x p.derivative ≠ 0 := by
    rw [heval, ← Polynomial.derivative_map, hp]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval _ _)
  obtain ⟨b₁, hb₁, hx₁⟩ := exists_root_with_residue A1 p hpm x hx hx'
  obtain ⟨b₂, hb₂, hx₂⟩ := exists_root_with_residue A2 p hpm x hx hx'
  have hres₁ : A.residueFieldIso (residue _ (f1.hom b₁)) = x :=
    (residueFieldIso_hom_apply f1 b₁).trans hx₁
  have hres₂ : A.residueFieldIso (residue _ (f2.hom b₂)) = x :=
    (residueFieldIso_hom_apply f2 b₂).trans hx₂
  have hroot₁ : Polynomial.aeval (f1.hom b₁) p = 0 := by
    rw [Polynomial.aeval_algHom_apply, hb₁, map_zero]
  have hroot₂ : Polynomial.aeval (f2.hom b₂) p = 0 := by
    rw [Polynomial.aeval_algHom_apply, hb₂, map_zero]
  have heq : f1.hom b₁ = f2.hom b₂ := by
    apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub
      (f := p.map (algebraMap Λ A.carrier))
    · simpa [Polynomial.eval_map_algebraMap] using hroot₁
    · simpa [Polynomial.eval_map_algebraMap] using hroot₂
    · change (f1.hom b₁ - f2.hom b₂) ∈ IsLocalRing.maximalIdeal A.carrier
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact A.residueFieldIso.injective (hres₁.trans hres₂.symm)
    · rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap,
        ← residue_ne_zero_iff_isUnit]
      intro hzero
      let r : A.carrier →ₐ[Λ] k :=
        A.residueFieldIso.toAlgHom.comp (Ideal.Quotient.mkₐ Λ (IsLocalRing.maximalIdeal A.carrier))
      have hz : r (Polynomial.aeval (f1.hom b₁) p.derivative) = 0 := by
        change A.residueFieldIso (residue _ (Polynomial.aeval (f1.hom b₁) p.derivative)) = 0
        exact (congrArg A.residueFieldIso hzero).trans (map_zero _)
      rw [← Polynomial.aeval_algHom_apply, show r (f1.hom b₁) = x from hres₁] at hz
      exact hx' hz
  exact ⟨residue _ (⟨(b₁, b₂), heq⟩ : AlgHom.pullback f1.hom f2.hom), hx₁⟩

/-- The pullback over a separable residue extension is a residue-identified Artinian local algebra. -/
noncomputable def pullbackOfSeparable (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    [Algebra.IsSeparable (Algebra.residueImage Λ k) k] : ArtinianLocalAlgCat Λ k :=
  pullbackOfResidueSurjective f1 f2 (surjective_pullbackResidueFieldHom_of_separable f1 f2)

/-- The separable pullback has the concrete carrier and canonical residue comparison. -/
theorem pullbackOfSeparable_spec (f1 : A1 ⟶ A) (f2 : A2 ⟶ A)
    [Algebra.IsSeparable (Algebra.residueImage Λ k) k] :
    ((pullbackOfSeparable f1 f2).carrier : Type u) = AlgHom.pullback f1.hom f2.hom ∧
      (pullbackOfSeparable f1 f2).residueFieldIso.toAlgHom =
        pullbackResidueFieldHom f1 f2 := ⟨rfl, rfl⟩

end ArtinianLocalAlgCat
