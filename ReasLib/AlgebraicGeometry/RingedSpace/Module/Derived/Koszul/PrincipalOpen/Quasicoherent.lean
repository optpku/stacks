module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RHom.Cohomology

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open KoszulComplex.PowerTower

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- The retained term of the actual ideal stage is the corresponding exterior
power. The shift by `-1` sends degree `p` to Koszul degree `1-p`. -/
noncomputable def idealStageTermIso
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : p ≤ 0) :
    (idealStage f n).X p ≅ (KoszulComplex.powerComplex f n).X (1 - p).toNat :=
  CochainComplex.shiftFunctorObjXIso _ (-1) p (p - 1) (by omega) ≪≫
    (cochainStage f n).stupidTruncXIso (ComplexShape.embeddingUpIntLE (-1))
      (i := (-(p : ℤ)).toNat) (by simp; omega) ≪≫
    (KoszulComplex.powerComplex f n).extendXIso ComplexShape.embeddingDownNat
      (i := (1 - p).toNat) (by simp; omega)

/-- Discarded positive degrees of the actual powered ideal complex vanish. -/
theorem idealStage_isZero_of_pos
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : 0 < p) : IsZero ((idealStage f n).X p) := by
  apply IsZero.of_iso _ (CochainComplex.shiftFunctorObjXIso _ (-1) p (p - 1) (by omega))
  apply HomologicalComplex.isZero_stupidTrunc_X
  intro i hi
  simp only [ComplexShape.embeddingUpIntLE_f] at hi
  omega

/-- Terms below `1-r` vanish because an exterior power above rank `r` is zero.
This argument also proves that every term vanishes when the family is empty. -/
theorem idealStage_isZero_of_lt
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ)
    (p : ℤ) (hp : p < 1 - (r : ℤ)) : IsZero ((idealStage f n).X p) := by
  classical
  by_cases hpos : 0 < p
  · exact idealStage_isZero_of_pos f n p hpos
  · have hcard : r < (1 - p).toNat := by omega
    let k := (1 - p).toNat
    have hid : (LinearMap.id : ⋀[A]^k (Fin r → A) →ₗ[A] ⋀[A]^k (Fin r → A)) = 0 := by
      apply exteriorPower.linearMap_ext
      apply (Pi.basisFun A (Fin r)).ext_alternating
      intro v hv
      have hle := Fintype.card_le_of_injective v hv
      simp only [Fintype.card_fin] at hle
      omega
    letI : Subsingleton (⋀[A]^k (Fin r → A)) := by
      have hz (x : ⋀[A]^k (Fin r → A)) : x = 0 := DFunLike.congr_fun hid x
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
    exact (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of A (⋀[A]^k (Fin r → A)))).of_iso
        (idealStageTermIso f n p (by omega))

/-- The actual powered ideal stage, including for an empty family, is a bounded
complex of finite projective modules, supported in `[1-r, 0]`. -/
theorem idealStage_isBoundedFiniteProjective
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    CochainComplex.IsBoundedFiniteProjective (idealStage f n) := by
  have hterm (p : ℤ) : Module.Finite A ((idealStage f n).X p) ∧
      Module.Projective A ((idealStage f n).X p) := by
    by_cases hp : p ≤ 0
    · let e := (idealStageTermIso f n p hp).symm.toLinearEquiv
      haveI : Module.Finite A ((KoszulComplex.powerComplex f n).X (1 - p).toNat) :=
        inferInstanceAs (Module.Finite A (⋀[A]^((1 - p).toNat) (Fin r → A)))
      haveI : Module.Projective A ((KoszulComplex.powerComplex f n).X (1 - p).toNat) :=
        inferInstanceAs (Module.Projective A (⋀[A]^((1 - p).toNat) (Fin r → A)))
      exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩
    · haveI := (ModuleCat.isZero_iff_subsingleton.mp
        (idealStage_isZero_of_pos f n p (by omega)))
      exact ⟨inferInstance, inferInstance⟩
  refine ⟨⟨1 - (r : ℤ), 0, ?_, ?_⟩, fun p => (hterm p).1, fun p => (hterm p).2⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    exact fun p hp => idealStage_isZero_of_lt f n p hp
  · rw [CochainComplex.isStrictlyLE_iff]
    exact fun p hp => idealStage_isZero_of_pos f n p hp

/-- Perfectness concerns the actual sheafified powered ideal stage, rather than
an unspecified perfect replacement. -/
theorem poweredIdealStage_isPerfect
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    IsPerfect ((derivedIdealSystem f ⋙ affineDerivedTilde A).obj (Opposite.op n)) := by
  let F : ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  letI : F.obj.Additive := ExactFunctor.additive F
  letI : PreservesFiniteLimits F.obj := F.property.1
  letI : PreservesFiniteColimits F.obj := F.property.2
  have h := (tilde.isPerfect_iff (CommRingCat.of A) (idealStage f n)).mpr
    ⟨idealStage f n, Iso.refl _, idealStage_isBoundedFiniteProjective f n⟩
  exact h.of_iso (F.obj.mapDerivedCategoryFactors.app (idealStage f n)).symm

/-- The actual sheafified ideal stage has quasi-coherent cohomology. -/
theorem poweredIdealStage_quasicoherent
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) (n : ℕ) :
    DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace)
      ((derivedIdealSystem f ⋙ affineDerivedTilde A).obj (Opposite.op n)) :=
  Scheme.ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty
    (IsPerfect.isPseudoCoherent (poweredIdealStage_isPerfect f n))

/-- For a derived module on an affine scheme with quasi-coherent cohomology, the
powered-Koszul colimit comparison with degree-zero cohomology on the associated
finite union of principal opens is an isomorphism. -/
instance homColimitToOpenH0_isIso {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace)) :
    IsIso (homColimitToOpenH0 f E.obj) := sorry


/-- Every specified restriction morphism is represented at a powered ideal stage.
The representative is used only in this existential proposition: no choice of a
stage or a morphism is installed as library data. -/
theorem exists_poweredIdealStage_representative
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (s : restrictionHomH0 f E.obj) :
    ∃ (n : ℕ) (g : (KoszulComplex.PowerTower.derivedIdealSystem f ⋙
        affineDerivedTilde A).obj (Opposite.op n) ⟶ E.obj),
      poweredIdealStageComparison f E.obj n g = s := by
  letI : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u + 1}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  let F := homDiagram (KoszulComplex.PowerTower.derivedIdealSystem f ⋙
    affineDerivedTilde A) E.obj
  let c := homColimitToOpenH0 f E.obj
  obtain ⟨e, g, hg⟩ := Concrete.colimit_exists_rep F ((inv c) s)
  refine ⟨e.unop.unop, g, ?_⟩
  have h := congrArg (fun x => c x) hg
  rw [← ConcreteCategory.comp_apply, homColimitToOpenH0_ι] at h
  simp only [← ConcreteCategory.comp_apply, IsIso.inv_hom_id,
    ConcreteCategory.id_apply] at h
  exact h

/-- A representative gives the actual restriction square for the specified
ideal-to-unit map, rather than just an unspecified colimit class. -/
theorem exists_poweredIdealStage_lift
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (s : restrictionHomH0 f E.obj) :
    ∃ (n : ℕ) (g : (KoszulComplex.PowerTower.derivedIdealSystem f ⋙
        affineDerivedTilde A).obj (Opposite.op n) ⟶ E.obj),
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).map (poweredIdealToUnit f n) ≫ s =
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).map g := by
  obtain ⟨n, g, hg⟩ := exists_poweredIdealStage_representative f E s
  refine ⟨n, g, ?_⟩
  let R := moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
    (Scheme.PrincipalOpenCech.openSubset f)
  change inv (R.map (poweredIdealToUnit f n)) ≫ R.map g = s at hg
  change R.map (poweredIdealToUnit f n) ≫ s = R.map g
  rw [← hg]
  simp

/-- Every specified restricted unit morphism is represented by an actual
powered ideal stage. The equality retains the fixed augmentation and restriction. -/
theorem exists_poweredIdealStage_restriction_lift
    {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    (E : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty (Spec (CommRingCat.of A)).toRingedSpace))
    (s : restrictionHomH0 f E.obj) :
    ∃ (n : ℕ) (g : (derivedIdealSystem f ⋙ affineDerivedTilde A).obj
      (Opposite.op n) ⟶ E.obj),
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).map g =
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
        (Scheme.PrincipalOpenCech.openSubset f)).map (poweredIdealToUnit f n) ≫ s := by
  obtain ⟨n, g, hg⟩ := exists_poweredIdealStage_lift f E s
  exact ⟨n, g, hg.symm⟩

section SpecifiedTensorEvaluation

open CategoryTheory.MonoidalCategory
open InternalHom

variable {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
variable [KFlat.HomotopyTensorDescends (Spec (CommRingCat.of A)).toRingedSpace]
variable [KFlat.TensorDescends (Spec (CommRingCat.of A)).toRingedSpace]
variable [KFlat.IsLocalization (Spec (CommRingCat.of A)).toRingedSpace]
variable [KFlat.HomotopyTensorDescends
  ((Spec (CommRingCat.of A)).toRingedSpace.restrict
    (Scheme.PrincipalOpenCech.openSubset f).isOpenEmbedding)]
variable [KFlat.TensorDescends
  ((Spec (CommRingCat.of A)).toRingedSpace.restrict
    (Scheme.PrincipalOpenCech.openSubset f).isOpenEmbedding)]
variable [KFlat.IsLocalization
  ((Spec (CommRingCat.of A)).toRingedSpace.restrict
    (Scheme.PrincipalOpenCech.openSubset f).isOpenEmbedding)]

/-- The tower's actual affine unit is identified with the fixed tensor unit by
extension of the single complex and the tilde identification of the regular module. -/
noncomputable def affineUnitDerivedTensorUnitIso :
    affineUnitDerived A ≅ 𝟙_ (ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace) := by
  let F : ModuleCat.{u, u} A ⥤ₑ (Spec (CommRingCat.of A)).Modules :=
    ⟨tilde.functor (CommRingCat.of A), tilde.exact (CommRingCat.of A)⟩
  letI : F.obj.Additive := ExactFunctor.additive F
  letI : PreservesFiniteLimits F.obj := F.property.1
  letI : PreservesFiniteColimits F.obj := F.property.2
  exact (affineDerivedTilde A).mapIso (DerivedCategory.Q.mapIso
    (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
      (ModuleCat.of A A) 0 0 rfl)) ≪≫
    ((tilde.functor (CommRingCat.of A)).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of A A) ≪≫
    (DerivedCategory.singleFunctor (Spec (CommRingCat.of A)).Modules 0).mapIso
      (tildeSelf (R := CommRingCat.of A)) ≪≫
    singleStructureModuleIsoTensorUnit (Spec (CommRingCat.of A)).toRingedSpace

/-- The specified open morphism gives a class in precisely the restriction-Hom
model used by the powered ideal colimit. Both unit identifications are fixed. -/
noncomputable def poweredIdealRHomSection (K M : ModuleDerived
    (Spec (CommRingCat.of A)).toRingedSpace) (hK : IsPerfect K)
    (α : (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).obj K ⟶
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).obj M) :
    restrictionHomH0 f ((targetFunctor _ K).obj M) := by
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let U : TopologicalSpace.Opens X.carrier := Scheme.PrincipalOpenCech.openSubset f
  let R := moduleRestrictionToOpenDerived X U
  letI := restrictionMonoidal X U
  exact R.map (affineUnitDerivedTensorUnitIso (A := A)).hom ≫
    (Functor.Monoidal.εIso R).inv ≫ restrictionHomToUnit X U K M hK α

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified section evaluates to the original open morphism, after the
two fixed unit identifications. -/
theorem poweredIdealRHomSection_evaluation
    (K M : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace) (hK : IsPerfect K)
    (α : (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).obj K ⟶
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).obj M) :
    let X := (Spec (CommRingCat.of A)).toRingedSpace
    let U : TopologicalSpace.Opens X.carrier := Scheme.PrincipalOpenCech.openSubset f
    let R := moduleRestrictionToOpenDerived X U
    letI := restrictionMonoidal X U
    tensorUncurry (X.restrict U.isOpenEmbedding) (R.obj K) _ (R.obj M)
      (poweredIdealRHomSection f K M hK α ≫ restrictionInternalHomComparison X U K M) =
      R.obj K ◁ (R.map (affineUnitDerivedTensorUnitIso (A := A)).hom ≫
        (Functor.Monoidal.εIso R).inv) ≫ (ρ_ (R.obj K)).hom ≫ α := by
  dsimp only
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let U : TopologicalSpace.Opens X.carrier := Scheme.PrincipalOpenCech.openSubset f
  let R := moduleRestrictionToOpenDerived X U
  letI := restrictionMonoidal X U
  simp only [poweredIdealRHomSection, Category.assoc]
  change (tensorHomEquiv (X.restrict U.isOpenEmbedding) (R.obj K) _ (R.obj M)).symm
    (R.map (affineUnitDerivedTensorUnitIso (A := A)).hom ≫
      (Functor.Monoidal.εIso R).inv ≫
      (restrictionHomToUnit X U K M hK α ≫ restrictionInternalHomComparison X U K M)) = _
  rw [tensorHomEquiv_naturality_left, tensorHomEquiv_naturality_left]
  change R.obj K ◁ _ ≫ (R.obj K ◁ _ ≫ tensorUncurry _ _ _ _ _) = _
  rw [restrictionHomToUnit_evaluation]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- A stage lifting a specified RHom section retains the augmentation square
after actual tensor uncurrying and evaluation. This is a morphism equality, not
an existential choice of comparison isomorphisms. -/
theorem poweredIdealStage_tensorUncurry_restriction
    (K M : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace)
    (n : ℕ)
    (g : (derivedIdealSystem f ⋙ affineDerivedTilde A).obj (Opposite.op n) ⟶
      (targetFunctor _ K).obj M)
    (s : restrictionHomH0 f ((targetFunctor _ K).obj M))
    (hg : (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).map g =
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).map (poweredIdealToUnit f n) ≫ s) :
    let X := (Spec (CommRingCat.of A)).toRingedSpace
    let U : TopologicalSpace.Opens X.carrier := Scheme.PrincipalOpenCech.openSubset f
    let R := moduleRestrictionToOpenDerived X U
    letI := restrictionMonoidal X U
    Functor.LaxMonoidal.μ R K _ ≫ R.map (tensorUncurry X K _ M g) =
      tensorUncurry (X.restrict U.isOpenEmbedding) (R.obj K) _ (R.obj M)
        (R.map (poweredIdealToUnit f n) ≫ s ≫ restrictionInternalHomComparison X U K M) := by
  dsimp only
  rw [restriction_tensorUncurry, hg, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two actual tensor maps retain the prescribed open square: the map to
`K` uses the actual augmentation, and the map to `M` uses actual evaluation. -/
theorem poweredIdealStage_tensorFactorization_restriction
    (K M : ModuleDerived (Spec (CommRingCat.of A)).toRingedSpace) (hK : IsPerfect K)
    (α : (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).obj K ⟶
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).obj M)
    (n : ℕ)
    (g : (derivedIdealSystem f ⋙ affineDerivedTilde A).obj (Opposite.op n) ⟶
      (targetFunctor _ K).obj M)
    (hg : (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).map g =
      (moduleRestrictionToOpenDerived (Spec (CommRingCat.of A)).toRingedSpace
      (Scheme.PrincipalOpenCech.openSubset f)).map (poweredIdealToUnit f n) ≫
        poweredIdealRHomSection f K M hK α) :
    let X := (Spec (CommRingCat.of A)).toRingedSpace
    let U : TopologicalSpace.Opens X.carrier := Scheme.PrincipalOpenCech.openSubset f
    let R := moduleRestrictionToOpenDerived X U
    R.map (K ◁ poweredIdealToUnit f n ≫
      K ◁ (affineUnitDerivedTensorUnitIso (A := A)).hom ≫ (ρ_ K).hom) ≫ α =
      R.map (tensorUncurry X K _ M g) := by
  dsimp only
  let X := (Spec (CommRingCat.of A)).toRingedSpace
  let U : TopologicalSpace.Opens X.carrier := Scheme.PrincipalOpenCech.openSubset f
  let R := moduleRestrictionToOpenDerived X U
  letI := restrictionMonoidal X U
  have hu : Functor.LaxMonoidal.μ R K (𝟙_ (ModuleDerived X)) ≫ R.map (ρ_ K).hom =
      R.obj K ◁ (Functor.Monoidal.εIso R).inv ≫ (ρ_ (R.obj K)).hom := by
    apply (cancel_epi (R.obj K ◁ (Functor.Monoidal.εIso R).hom)).mp
    simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rw [Category.assoc]
    exact (Functor.LaxMonoidal.right_unitality R K).symm
  apply (cancel_epi (Functor.LaxMonoidal.μ R K
    ((derivedIdealSystem f ⋙ affineDerivedTilde A).obj (Opposite.op n)))).mp
  rw [poweredIdealStage_tensorUncurry_restriction f K M n g _ hg]
  change _ = (tensorHomEquiv (X.restrict U.isOpenEmbedding) (R.obj K) _
    (R.obj M)).symm (R.map (poweredIdealToUnit f n) ≫ _)
  rw [tensorHomEquiv_naturality_left]
  change _ = R.obj K ◁ R.map (poweredIdealToUnit f n) ≫ tensorUncurry _ _ _ _ _
  rw [poweredIdealRHomSection_evaluation]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [← Category.assoc (Functor.LaxMonoidal.μ R K (𝟙_ (ModuleDerived X)))
    (R.map (ρ_ K).hom) α, hu]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

end SpecifiedTensorEvaluation

end AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
