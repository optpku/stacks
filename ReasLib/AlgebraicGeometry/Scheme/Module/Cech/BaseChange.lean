module

public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.AffineBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback

/-!
# Base change for pushed-forward Čech complexes

Pushed-forward Čech complexes associated to finite affine open covers commute with scheme base
change and represent the bounded-below derived pushforward after base change.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.OpenCoverCech

variable {X S S' : Scheme.{u}} {ι : Type u}

/-- Inverse image commutes with the finite intersections indexing Čech terms. -/
theorem baseChange_intersection
    (f : X ⟶ S) (g : S' ⟶ S) (𝒰 : ι → X.Opens)
    {n : ℕ} (σ : Fin n → ι) :
    RingedSpace.preimageOpen (pullback.fst f g).toShHom
        (TopCat.Presheaf.Cech.intersection 𝒰 σ) =
      TopCat.Presheaf.Cech.intersection (baseChangeOpenFamily f g 𝒰) σ := by
  ext x
  simp [TopCat.Presheaf.Cech.intersection, RingedSpace.preimageOpen,
    baseChangeOpenFamily, Opens.coe_iInf]

/-- Pull back the product projections and apply the existing canonical open-summand map.
No preservation of infinite products by pullback is used in this construction. -/
noncomputable def baseChangeResolutionTermMap
    (f : X ⟶ S) (g : S' ⟶ S) (𝒰 : ι → X.Opens)
    (ℱ : X.Modules) (p : ℕ) :
    (Scheme.Modules.pullback (pullback.fst f g)).obj
        (openCoverModuleCechTerm 𝒰 ℱ p) ⟶
      openCoverModuleCechTerm (baseChangeOpenFamily f g 𝒰)
        (Scheme.Modules.baseChangeModule f g ℱ) p :=
  Pi.lift fun σ ↦
    (Scheme.Modules.pullback (pullback.fst f g)).map
        (Pi.π (openCoverModuleCechSummand 𝒰 ℱ p) σ) ≫
      ModuleCech.BaseChange.openSummandMap (pullback.fst f g)
        (TopCat.Presheaf.Cech.intersection 𝒰 σ) ℱ ≫
      eqToHom (congrArg
        (fun U ↦ (RingedSpace.modulePushforwardFromOpen U).obj
          ((RingedSpace.moduleRestrictionToOpen (pullback f g : Scheme.{u}).toRingedSpace
            U).obj (Scheme.Modules.baseChangeModule f g ℱ)))
        (baseChange_intersection f g 𝒰 σ))

/-- The canonical commutative square underlying scheme base change, viewed as ringed spaces. -/
theorem baseChangeSquare (f : X ⟶ S) (g : S' ⟶ S) :
    CommSq (pullback.fst f g).toShHom (pullback.snd f g).toShHom
      f.toShHom g.toShHom :=
  (show CommSq (pullback.fst f g) (pullback.snd f g) f g from
    ⟨pullback.condition⟩).map
      (Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace)

/-- The degreewise canonical comparison: the base-change mate followed by the map on the
Čech resolution. -/
noncomputable def baseChangeTermMap
    (f : X ⟶ S) (g : S' ⟶ S) (𝒰 : ι → X.Opens)
    (ℱ : X.Modules) (p : ℕ) :
    (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (pushforward f 𝒰 ℱ)).X p ⟶
      (pushforward (pullback.snd f g) (baseChangeOpenFamily f g 𝒰)
        (Scheme.Modules.baseChangeModule f g ℱ)).X p :=
  (RingedSpace.Hom.BaseChange.map (baseChangeSquare f g)).app
      (openCoverModuleCechTerm 𝒰 ℱ p) ≫
    (Scheme.Modules.pushforward (pullback.snd f g)).map
      (baseChangeResolutionTermMap f g 𝒰 ℱ p)

/-- The canonical degreewise comparisons commute with Čech differentials. -/
theorem baseChangeTermMap_comm
    (f : X ⟶ S) (g : S' ⟶ S) (𝒰 : ι → X.Opens) (ℱ : X.Modules)
    (p q : ℕ) (hpq : (ComplexShape.up ℕ).Rel p q) :
    baseChangeTermMap f g 𝒰 ℱ p ≫
        (pushforward (pullback.snd f g) (baseChangeOpenFamily f g 𝒰)
          (Scheme.Modules.baseChangeModule f g ℱ)).d p q =
      (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (pushforward f 𝒰 ℱ)).d p q ≫ baseChangeTermMap f g 𝒰 ℱ q := sorry

/-- The canonical termwise map from the pulled-back pushed-forward Čech complex to the
pushed-forward Čech complex of the inverse-image open family. -/
noncomputable def baseChangeMap
    (f : X ⟶ S) (g : S' ⟶ S) (𝒰 : ι → X.Opens) (ℱ : X.Modules) :
    ((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (pushforward f 𝒰 ℱ) ⟶
      pushforward (pullback.snd f g) (baseChangeOpenFamily f g 𝒰)
        (Scheme.Modules.baseChangeModule f g ℱ) :=
  HomologicalComplex.Hom.mk (baseChangeTermMap f g 𝒰 ℱ)
    (baseChangeTermMap_comm f g 𝒰 ℱ)

/-- The components of the canonical complex map are the specified degreewise comparisons. -/
@[simp]
theorem baseChangeMap_f
    (f : X ⟶ S) (g : S' ⟶ S) (𝒰 : ι → X.Opens) (ℱ : X.Modules) (p : ℕ) :
    (baseChangeMap f g 𝒰 ℱ).f p = baseChangeTermMap f g 𝒰 ℱ p := rfl

/-- Extend the specified termwise map to bounded-below integer complexes. -/
noncomputable def baseChangeMapPlus
    (f : X ⟶ S) (g : S' ⟶ S) (𝒰 : ι → X.Opens) (ℱ : X.Modules) :
    ((Scheme.Modules.pullback g).mapCochainComplexPlus).obj
        ((CochainComplex.Plus.extendNat S.Modules).obj (pushforward f 𝒰 ℱ)) ⟶
      (CochainComplex.Plus.extendNat S'.Modules).obj
        (pushforward (pullback.snd f g) (baseChangeOpenFamily f g 𝒰)
          (Scheme.Modules.baseChangeModule f g ℱ)) := by
  apply ObjectProperty.homMk
  change ((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((CochainComplex.Plus.extendNat S.Modules).obj (pushforward f 𝒰 ℱ)).obj) ⟶ _
  rw [CochainComplex.Plus.extendNat_obj, CochainComplex.Plus.extendNat_obj]
  exact (ComplexShape.Embedding.mapAppIso ComplexShape.embeddingUpNat
      (Scheme.Modules.pullback g) (pushforward f 𝒰 ℱ)).hom ≫
    HomologicalComplex.extendMap (baseChangeMap f g 𝒰 ℱ) ComplexShape.embeddingUpNat

/-- The canonical identification between extending a pushed-forward Čech complex and pushing
forward its extension, in the direction needed by `comparisonApp`. -/
noncomputable def pushforwardExtendNatComparison
    (f : X ⟶ S) (𝒰 : ι → X.Opens) (ℱ : X.Modules) :
    (CochainComplex.Plus.extendNat S.Modules).obj (pushforward f 𝒰 ℱ) ⟶
      ((Scheme.Modules.pushforward f).mapCochainComplexPlus).obj
        ((plusFunctor 𝒰).obj ℱ) := by
  apply ObjectProperty.homMk
  change ((CochainComplex.Plus.extendNat S.Modules).obj (pushforward f 𝒰 ℱ)).obj ⟶
    ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((CochainComplex.Plus.extendNat X.Modules).obj
        (openCoverModuleCechComplex 𝒰 ℱ)).obj)
  rw [CochainComplex.Plus.extendNat_obj, CochainComplex.Plus.extendNat_obj]
  exact (ComplexShape.Embedding.mapAppIso ComplexShape.embeddingUpNat
    (Scheme.Modules.pushforward f) (openCoverModuleCechComplex 𝒰 ℱ)).inv

/-- Stacks Project, Lemma 30.7.2 (tag 01XM): the specified termwise comparison and its
composite with the Čech-to-derived comparison are invertible. For arbitrary `g`, the pulled-back
opens need not be affine, but their maps to `S'` are base changes of affine morphisms. -/
@[stacks 01XM]
theorem baseChange_spec
    (f : X ⟶ S) (g : S' ⟶ S)
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from S))]
    [Finite ι]
    (𝒰 : ι → X.Opens) (h𝒰 : IsOpenCover 𝒰)
    (h𝒰_affine : ∀ i, IsAffineOpen (𝒰 i))
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso (baseChangeMap f g 𝒰 ℱ) ∧ IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient S'.Modules).map
        (baseChangeMapPlus f g 𝒰 ℱ ≫
          pushforwardExtendNatComparison (pullback.snd f g)
            (baseChangeOpenFamily f g 𝒰) (Scheme.Modules.baseChangeModule f g ℱ))) ≫
    comparisonApp (pullback.snd f g) (baseChangeOpenFamily f g 𝒰)
      (isOpenCover_baseChangeOpenFamily f g 𝒰 h𝒰)
      ⟨Scheme.Modules.baseChangeModule f g ℱ, inferInstance⟩) := sorry

/-- The canonical termwise Čech base-change comparison is invertible. -/
theorem baseChangeMap_isIso
    (f : X ⟶ S) (g : S' ⟶ S)
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from S))]
    [Finite ι]
    (𝒰 : ι → X.Opens) (h𝒰 : IsOpenCover 𝒰)
    (h𝒰_affine : ∀ i, IsAffineOpen (𝒰 i))
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso (baseChangeMap f g 𝒰 ℱ) :=
  (baseChange_spec f g 𝒰 h𝒰 h𝒰_affine ℱ).1

/-- The specified canonical composite in the bounded-below derived category is invertible.
Its source is the termwise pullback of the original Čech complex, extended to integer degrees;
the canonical extension comparison is followed by the existing `comparisonApp`. -/
theorem derivedBaseChangeMap_isIso
    (f : X ⟶ S) (g : S' ⟶ S)
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from S))]
    [Finite ι]
    (𝒰 : ι → X.Opens) (h𝒰 : IsOpenCover 𝒰)
    (h𝒰_affine : ∀ i, IsAffineOpen (𝒰 i))
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIso (DerivedCategory.Plus.Qh.map
      ((HomotopyCategory.Plus.quotient S'.Modules).map
        (baseChangeMapPlus f g 𝒰 ℱ ≫
          pushforwardExtendNatComparison (pullback.snd f g)
            (baseChangeOpenFamily f g 𝒰) (Scheme.Modules.baseChangeModule f g ℱ))) ≫
    comparisonApp (pullback.snd f g) (baseChangeOpenFamily f g 𝒰)
      (isOpenCover_baseChangeOpenFamily f g 𝒰 h𝒰)
      ⟨Scheme.Modules.baseChangeModule f g ℱ, inferInstance⟩) :=
  (baseChange_spec f g 𝒰 h𝒰 h𝒰_affine ℱ).2

/-- Stacks Project, Lemma 30.7.2 (tag 01XM): termwise base change for a pushed-forward Čech
complex. -/
@[stacks 01XM]
theorem baseChange_isomorphic
    (f : X ⟶ S) (g : S' ⟶ S)
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from S))]
    [Finite ι]
    (𝒰 : ι → X.Opens) (h𝒰 : IsOpenCover 𝒰)
    (h𝒰_affine : ∀ i, IsAffineOpen (𝒰 i))
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIsomorphic
      (((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (OpenCoverCech.pushforward f 𝒰 ℱ))
      (OpenCoverCech.pushforward (pullback.snd f g)
        (baseChangeOpenFamily f g 𝒰)
        (Scheme.Modules.baseChangeModule f g ℱ)) := by
  letI := baseChangeMap_isIso f g 𝒰 h𝒰 h𝒰_affine ℱ
  exact ⟨asIso (baseChangeMap f g 𝒰 ℱ)⟩

/-- Stacks Project, Lemma 30.7.2 (tag 01XM): derived base change for a pushed-forward Čech
complex. -/
@[stacks 01XM]
theorem derivedBaseChange_isomorphic
    (f : X ⟶ S) (g : S' ⟶ S)
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAffineHom (pullback.diagonal (terminal.from S))]
    [Finite ι]
    (𝒰 : ι → X.Opens) (h𝒰 : IsOpenCover 𝒰)
    (h𝒰_affine : ∀ i, IsAffineOpen (𝒰 i))
    (ℱ : X.Modules) [ℱ.IsQuasicoherent] :
    IsIsomorphic
      (DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.quotient S'.Modules).obj
          (((Scheme.Modules.pullback g).mapCochainComplexPlus).obj
            ((CochainComplex.Plus.extendNat S.Modules).obj
              (OpenCoverCech.pushforward f 𝒰 ℱ)))))
      ((Scheme.Modules.pushforward (pullback.snd f g)).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor (pullback f g : Scheme.{u}).Modules 0).obj
          (Scheme.Modules.baseChangeModule f g ℱ))) := by
  exact ⟨@asIso _ _ _ _ _ (derivedBaseChangeMap_isIso f g 𝒰 h𝒰 h𝒰_affine ℱ)⟩

end AlgebraicGeometry.Scheme.OpenCoverCech
