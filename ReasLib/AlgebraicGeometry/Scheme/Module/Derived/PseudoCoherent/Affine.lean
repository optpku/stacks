module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.ChangeOfRings.Pullback
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import Mathlib.RingTheory.Localization.BaseChange
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.Exact
public import ReasLib.Algebra.Homology.HomologicalComplex.PreservesHomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.RingedSpace

@[expose] public section

open CategoryTheory ComplexShape
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.tilde

open scoped ModuleCat.Algebra

/-- The affine tilde functor preserves zero morphisms in its scheme-module presentation. -/
theorem tilde_preservesZeroMorphisms (R : CommRingCat.{u}) :
    (AlgebraicGeometry.tilde.functor R).PreservesZeroMorphisms := inferInstance

attribute [local instance] tilde_preservesZeroMorphisms

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The scalar-extension and shrunken-localization models are identified by the
canonical base-change map. This comparison uses the proved module-localization
universal property, including its actual inverse. -/
noncomputable def localizedModuleScalarExtensionIso (R : CommRingCat.{u}) (f : R) :
    ModuleCat.extendScalars (algebraMap R (Localization.Away f)) ≅
      ModuleCat.localizedModuleFunctor (Submonoid.powers f) :=
  NatIso.ofComponents
    (fun M => ModuleCat.ExtendScalars.tensorIso M ≪≫
      (IsLocalizedModule.isBaseChange (Submonoid.powers f) (Localization.Away f)
        (M.localizedModuleMkLinearMap (Submonoid.powers f))).equiv.toModuleIso)
    (by
      intro M N a
      rw [← cancel_epi (ModuleCat.ExtendScalars.tensorIso M).inv]
      simp only [Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
      rw [ModuleCat.ExtendScalars.tensorIso_naturality_assoc a]
      simp only [Iso.inv_hom_id_assoc]
      apply ModuleCat.hom_ext
      apply TensorProduct.AlgebraTensorModule.ext
      intro s m
      change (IsLocalizedModule.isBaseChange (Submonoid.powers f) (Localization.Away f)
          (N.localizedModuleMkLinearMap (Submonoid.powers f))).equiv (s ⊗ₜ[R] a.hom m) =
        (ModuleCat.localizedModuleMap (Submonoid.powers f) a).hom
          ((IsLocalizedModule.isBaseChange (Submonoid.powers f) (Localization.Away f)
            (M.localizedModuleMkLinearMap (Submonoid.powers f))).equiv (s ⊗ₜ[R] m))
      rw [IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, map_smul]
      congr 1
      change _ = IsLocalizedModule.map (Submonoid.powers f)
        (M.localizedModuleMkLinearMap (Submonoid.powers f))
        (N.localizedModuleMkLinearMap (Submonoid.powers f)) a.hom
        (M.localizedModuleMkLinearMap (Submonoid.powers f) m)
      exact (IsLocalizedModule.map_apply _ _ _ a.hom m).symm)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On pure tensors the comparison is the canonical localization map, extended
linearly over the localized ring. -/
theorem localizedModuleScalarExtensionIso_hom_tmul (R : CommRingCat.{u}) (f : R)
    (M : ModuleCat R) (s : Localization.Away f) (m : M) :
    ((localizedModuleScalarExtensionIso R f).hom.app M)
        ((ModuleCat.ExtendScalars.tensorIso M).inv (s ⊗ₜ[R] m)) =
      s • M.localizedModuleMkLinearMap (Submonoid.powers f) m := by
  simp only [localizedModuleScalarExtensionIso, NatIso.ofComponents_hom_app,
    Iso.trans_hom, ModuleCat.comp_apply, Iso.inv_hom_id_apply]
  change (IsLocalizedModule.isBaseChange (Submonoid.powers f) (Localization.Away f)
    (M.localizedModuleMkLinearMap (Submonoid.powers f))).equiv (s ⊗ₜ[R] m) = _
  exact IsBaseChange.equiv_tmul _ s m

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison sends the specified localization generator to
`1 ⊗ m`. Thus its inverse is anchored to the same base-change map as its
forward direction, rather than to an unspecified module isomorphism. -/
theorem localizedModuleScalarExtensionIso_inv_mk (R : CommRingCat.{u}) (f : R)
    (M : ModuleCat R) (m : M) :
    ((localizedModuleScalarExtensionIso R f).inv.app M)
        (M.localizedModuleMkLinearMap (Submonoid.powers f) m) =
      (ModuleCat.ExtendScalars.tensorIso M).inv (1 ⊗ₜ[R] m) := by
  have h := localizedModuleScalarExtensionIso_hom_tmul R f M 1 m
  simp only [one_smul] at h
  rw [← h]
  exact ((localizedModuleScalarExtensionIso R f).app M).hom_inv_id_apply _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The ordinary principal-open comparison. It is the composition law for
pullback, the canonical affine tilde change-of-rings map, and module localization.
The map to `U` is the specified principal-open inclusion. -/
noncomputable def localizedTildeRestrictionIso (R : CommRingCat.{u})
    (U : (Spec R).Opens) (f : R) (hf : PrimeSpectrum.basicOpen f ≤ U) :
    AlgebraicGeometry.tilde.functor R ⋙
        (Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback
          ((basicOpenIsoSpecAway f).inv ≫ (Spec R).homOfLE hf)) ≅
      ModuleCat.localizedModuleFunctor (Submonoid.powers f) ⋙
        AlgebraicGeometry.tilde.functor (CommRingCat.of (Localization.Away f)) := by
  let g := (basicOpenIsoSpecAway f).inv ≫ (Spec R).homOfLE hf
  let φ : R ⟶ CommRingCat.of (Localization.Away f) := CommRingCat.ofHom (algebraMap R _)
  have hg : g ≫ U.ι = Spec.map φ := by simp [g, basicOpenIsoSpecAway, φ]
  exact Functor.isoWhiskerLeft _
      (Scheme.Modules.pullbackComp g U.ι ≪≫ Scheme.Modules.pullbackCongr hg) ≪≫
    AlgebraicGeometry.tilde.ChangeOfRings.Pullback.iso φ ≪≫
    Functor.isoWhiskerRight (localizedModuleScalarExtensionIso R f) _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The principal-open comparison on derived objects of complexes. The ordinary
comparison is first applied degreewise and then localized; exact pullback is
computed using its canonical derived factorization. -/
noncomputable def localizedTildeRestrictionDerivedIso (R : CommRingCat.{u})
    (U : (Spec R).Opens) (f : R) (hf : PrimeSpectrum.basicOpen f ≤ U)
    (M : CochainComplex (ModuleCat R) ℤ) :
    letI := tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away f))
    (RingedSpace.Hom.IsFlat.exactPullback
      (((basicOpenIsoSpecAway f).inv ≫ (Spec R).homOfLE hf).toShHom)).mapDerivedCategory.obj
      ((RingedSpace.moduleRestrictionToOpenDerived (Spec R).toRingedSpace U).obj
        (DerivedCategory.Q.obj
          (((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (up ℤ)).obj M))) ≅
      DerivedCategory.Q.obj
        (((AlgebraicGeometry.tilde.functor (CommRingCat.of (Localization.Away f))).mapHomologicalComplex
          (up ℤ)).obj
            (((ModuleCat.localizedModuleFunctor (Submonoid.powers f)).mapHomologicalComplex
              (up ℤ)).obj M)) := by
  let g := (basicOpenIsoSpecAway f).inv ≫ (Spec R).homOfLE hf
  let F := RingedSpace.Hom.IsFlat.exactPullback g.toShHom
  let T := RingedSpace.OpenSubspace.Restriction.exact (Spec R).toRingedSpace U
  let K := ((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (up ℤ)).obj M
  let Rf : CommRingCat.{u} := CommRingCat.of (Localization.Away f)
  letI := tilde_preservesZeroMorphisms Rf
  letI : (Scheme.Modules.toRingedSpace (Spec Rf)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let eC := NatIso.mapHomologicalComplex (localizedTildeRestrictionIso R U f hf) (up ℤ)
  exact ((ExactFunctor.MapDerivedCategory.compFunctorIso T F).app
      (DerivedCategory.Q.obj K)).symm ≪≫
    (T.comp F).obj.mapDerivedCategoryFactors.app K ≪≫
    DerivedCategory.Q.mapIso
      (((Scheme.Modules.toRingedSpace (Spec Rf)).mapHomologicalComplex (up ℤ)).mapIso
        (eC.app M))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Naturality retains the same localized chain map on the right. -/
theorem localizedTildeRestrictionDerivedIso_naturality (R : CommRingCat.{u})
    (U : (Spec R).Opens) (f : R) (hf : PrimeSpectrum.basicOpen f ≤ U)
    {M N : CochainComplex (ModuleCat R) ℤ} (α : M ⟶ N) :
    letI := tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away f))
    (RingedSpace.Hom.IsFlat.exactPullback
      (((basicOpenIsoSpecAway f).inv ≫ (Spec R).homOfLE hf).toShHom)).mapDerivedCategory.map
      ((RingedSpace.moduleRestrictionToOpenDerived (Spec R).toRingedSpace U).map
        (DerivedCategory.Q.map
          (((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (up ℤ)).map α))) ≫
      (localizedTildeRestrictionDerivedIso R U f hf N).hom =
    (localizedTildeRestrictionDerivedIso R U f hf M).hom ≫
      DerivedCategory.Q.map
        (((AlgebraicGeometry.tilde.functor (CommRingCat.of (Localization.Away f))).mapHomologicalComplex
          (up ℤ)).map
            (((ModuleCat.localizedModuleFunctor (Submonoid.powers f)).mapHomologicalComplex
              (up ℤ)).map α)) := by
  letI := tilde_preservesZeroMorphisms (CommRingCat.of (Localization.Away f))
  let g := (basicOpenIsoSpecAway f).inv ≫ (Spec R).homOfLE hf
  let F := RingedSpace.Hom.IsFlat.exactPullback g.toShHom
  let T := RingedSpace.OpenSubspace.Restriction.exact (Spec R).toRingedSpace U
  let Rf : CommRingCat.{u} := CommRingCat.of (Localization.Away f)
  letI : (Scheme.Modules.toRingedSpace (Spec R)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : (Scheme.Modules.toRingedSpace (Spec Rf)).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  let K := (AlgebraicGeometry.tilde.functor R ⋙
    Scheme.Modules.toRingedSpace (Spec R)).mapHomologicalComplex (up ℤ)
  let C := NatIso.mapHomologicalComplex (localizedTildeRestrictionIso R U f hf) (up ℤ)
  let H := (Scheme.Modules.toRingedSpace (Spec Rf)).mapHomologicalComplex (up ℤ)
  let c := ExactFunctor.MapDerivedCategory.compFunctorIso T F
  let b := (T.comp F).obj.mapDerivedCategoryFactors
  let q := DerivedCategory.Q (C := (Spec R).toRingedSpace.Modules)
  let qf := DerivedCategory.Q (C := (Spec Rf).toRingedSpace.Modules)
  let L := (ModuleCat.localizedModuleFunctor (Submonoid.powers f) ⋙
    AlgebraicGeometry.tilde.functor Rf).mapHomologicalComplex (up ℤ)
  dsimp only [localizedTildeRestrictionDerivedIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
  simp only [Category.assoc]
  change (T.mapDerivedCategory ⋙ F.mapDerivedCategory).map (q.map (K.map α)) ≫
      c.inv.app (q.obj (K.obj N)) ≫ b.hom.app (K.obj N) ≫ qf.map (H.map (C.hom.app N)) =
    c.inv.app (q.obj (K.obj M)) ≫ b.hom.app (K.obj M) ≫
      qf.map (H.map (C.hom.app M)) ≫ qf.map (H.map (L.map α))
  have h₁ := c.inv.naturality (q.map (K.map α))
  have hmap : ((T.comp F).obj.mapHomologicalComplex (up ℤ)).map (K.map α) =
      H.map (((AlgebraicGeometry.tilde.functor R ⋙
        (Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback g)).mapHomologicalComplex
          (up ℤ)).map α) := by
    ext i
    rfl
  have h₂ := b.hom.naturality (K.map α)
  change (T.comp F).mapDerivedCategory.map (q.map (K.map α)) ≫ b.hom.app (K.obj N) =
    b.hom.app (K.obj M) ≫ qf.map
      (((T.comp F).obj.mapHomologicalComplex (up ℤ)).map (K.map α)) at h₂
  rw [hmap] at h₂
  have h₃ := congrArg (fun z => qf.map (H.map z)) (C.hom.naturality α)
  calc
    _ = c.inv.app (q.obj (K.obj M)) ≫
        (T.comp F).mapDerivedCategory.map (q.map (K.map α)) ≫
        b.hom.app (K.obj N) ≫ qf.map (H.map (C.hom.app N)) := by
      simpa only [Category.assoc] using congrArg (fun z => z ≫ b.hom.app (K.obj N) ≫
        qf.map (H.map (C.hom.app N))) h₁
    _ = c.inv.app (q.obj (K.obj M)) ≫ b.hom.app (K.obj M) ≫
        qf.map (H.map (((AlgebraicGeometry.tilde.functor R ⋙
          (Scheme.Modules.pullback U.ι ⋙ Scheme.Modules.pullback g)).mapHomologicalComplex (up ℤ)).map α)) ≫ qf.map (H.map (C.hom.app N)) := by
      simpa only [Category.assoc] using congrArg (fun z =>
        c.inv.app (q.obj (K.obj M)) ≫ z ≫ qf.map (H.map (C.hom.app N))) h₂
    _ = _ := by
      simpa only [Functor.map_comp, Category.assoc] using congrArg (fun z =>
        c.inv.app (q.obj (K.obj M)) ≫ b.hom.app (K.obj M) ≫ z) h₃

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Open immersions whose images cover the target jointly detect isomorphisms
of module sheaves. This also handles an empty cover of the empty scheme. -/
theorem isIso_of_openImmersion_cover {Y : Scheme.{u}} {ι : Type*}
    {V : ι → Scheme.{u}} (g : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hcover : ∀ x : Y, ∃ i y, g i y = x)
    {M N : Y.toRingedSpace.Modules} (α : M ⟶ N)
    (hα : ∀ i, IsIso ((RingedSpace.Hom.pullback (g i).toShHom).map α)) :
    IsIso α := by
  apply (RingedSpace.isIso_iff_moduleStalkHom_iso α).2
  intro x
  obtain ⟨i, y, rfl⟩ := hcover x
  let F := ModuleCat.extendScalars (((g i).toShHom.hom.stalkMap y).hom)
  let S := RingedSpace.stalkModuleFunctor (X := Y.toRingedSpace) (g i y)
  let T := RingedSpace.stalkModuleFunctor (X := (V i).toRingedSpace) y
  letI : IsIso ((g i).toShHom.hom.stalkMap y) :=
    inferInstanceAs (IsIso ((g i).stalkMap y))
  letI : F.ReflectsIsomorphisms :=
    ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat
      (RingHom.FaithfullyFlat.of_bijective
        (ConcreteCategory.bijective_of_isIso ((g i).toShHom.hom.stalkMap y)))
  letI := hα i
  have heq : F.map (S.map α) =
      (RingedSpace.Hom.pullbackStalkIso (g i).toShHom M y).hom ≫
        T.map ((RingedSpace.Hom.pullback (g i).toShHom).map α) ≫
        (RingedSpace.Hom.pullbackStalkIso (g i).toShHom N y).inv := by
    rw [← Category.assoc, ← RingedSpace.Hom.pullbackStalkIso_naturality]
    simp [F, S, T]
  haveI : IsIso (F.map (S.map α)) := by rw [heq]; infer_instance
  exact isIso_of_reflects_iso (S.map α) F

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Quasi-isomorphisms of complexes are detected on an open immersion cover,
by applying the preceding result to every homology sheaf. -/
theorem quasiIso_of_openImmersion_cover {Y : Scheme.{u}} {ι : Type*}
    {V : ι → Scheme.{u}} (g : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (g i)]
    (hcover : ∀ x : Y, ∃ i y, g i y = x)
    {M N : CochainComplex Y.toRingedSpace.Modules ℤ} (α : M ⟶ N)
    (hα : ∀ i, QuasiIso
      (((RingedSpace.Hom.IsFlat.exactPullback (g i).toShHom).obj.mapHomologicalComplex
        (up ℤ)).map α)) :
    QuasiIso α := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply isIso_of_openImmersion_cover g hcover
  intro i
  let F := (RingedSpace.Hom.IsFlat.exactPullback (g i).toShHom).obj
  letI := hα i
  have heq : F.map (HomologicalComplex.homologyMap α n) =
      (M.mapHomologyIso F n).inv ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (up ℤ)).map α) n ≫
        (N.mapHomologyIso F n).hom := by
    rw [HomologicalComplex.mapHomologyIso_hom_naturality]
    simp
  change IsIso (F.map (HomologicalComplex.homologyMap α n))
  rw [heq]
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Exact flat pullback preserves pseudo-coherence, with its specified
comparison to total derived pullback. -/
theorem isPseudoCoherent_exactPullback
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) [RingedSpace.Hom.IsFlat f]
    (K : RingedSpace.ModuleDerived Y) (hK : RingedSpace.ModuleDerived.IsPseudoCoherent K) :
    RingedSpace.ModuleDerived.IsPseudoCoherent
      ((RingedSpace.Hom.IsFlat.exactPullback f).mapDerivedCategory.obj K) := by
  let F := RingedSpace.Hom.IsFlat.exactPullback f
  let L := RingedSpace.modulePullbackDerived f
  let ε := (RingedSpace.modulePullbackToDerived f).totalLeftDerivedCounit
    DerivedCategory.Qh (RingedSpace.ModuleQis Y)
  let hL := RingedSpace.modulePullbackDerived.isLeftDerivedFunctor f
  let e := ExactFunctor.LeftDerived.comparisonIso F L ε hL
    (ExactFunctor.LeftDerived.comparison_isIso F L ε hL)
  apply (RingedSpace.ModuleDerived.isPseudoCoherent_iff_forall_isMPseudoCoherent _).mpr
  intro m
  have h := RingedSpace.ModuleDerived.IsMPseudoCoherent.pullback f
    ((RingedSpace.ModuleDerived.isPseudoCoherent_iff_forall_isMPseudoCoherent K).mp hK m)
  rcases h with ⟨P, eP, hP⟩
  exact ⟨P, e.app K ≪≫ eP, hP⟩

/-- For an affine scheme, degreewise tilde sheafification preserves and reflects
`m`-pseudo-coherence of a cochain complex. -/
theorem isMPseudoCoherent_iff
    (R : CommRingCat.{u}) (M : CochainComplex (ModuleCat R) ℤ) (m : ℤ) :
    AlgebraicGeometry.RingedSpace.ModuleDerived.IsMPseudoCoherent
        (DerivedCategory.Q.obj
          (((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (up ℤ)).obj M)) m ↔
      CategoryTheory.CochainComplex.IsMPseudoCoherent M m := sorry

/-- For an affine scheme, degreewise tilde sheafification preserves and reflects
pseudo-coherence of a cochain complex. -/
theorem isPseudoCoherent_iff
    (R : CommRingCat.{u}) (M : CochainComplex (ModuleCat R) ℤ) :
    AlgebraicGeometry.RingedSpace.ModuleDerived.IsPseudoCoherent
        (DerivedCategory.Q.obj
          (((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (up ℤ)).obj M)) ↔
      CategoryTheory.CochainComplex.IsPseudoCoherent M := sorry

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The principal-open step of Stacks 08EE: if the tilde complex is pseudo-coherent
on `U`, its localization at any principal open contained in `U` is pseudo-coherent.
This is a property comparison, not a choice of a local model or an isomorphism.
The comparison to be verified is the degreewise canonical tilde localization map. -/
theorem isPseudoCoherent_localized_of_restriction
    (R : CommRingCat.{u}) (M : CochainComplex (ModuleCat R) ℤ)
    (U : TopologicalSpace.Opens (Spec R))
    (hM : RingedSpace.ModuleDerived.IsPseudoCoherent
      ((RingedSpace.moduleRestrictionToOpenDerived (Spec R).toRingedSpace U).obj
        (DerivedCategory.Q.obj
          (((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (up ℤ)).obj M))))
    (f : R) (hf : PrimeSpectrum.basicOpen f ≤ U) :
    CategoryTheory.CochainComplex.IsPseudoCoherent
      (((ModuleCat.localizedModuleFunctor (Submonoid.powers f)).mapHomologicalComplex
        (up ℤ)).obj M) := by
  let g := (basicOpenIsoSpecAway f).inv ≫ (Spec R).homOfLE hf
  letI : IsOpenImmersion g := by dsimp [g]; infer_instance
  let F := RingedSpace.Hom.IsFlat.exactPullback g.toShHom
  let T := RingedSpace.OpenSubspace.Restriction.exact (Spec R).toRingedSpace U
  let K := ((AlgebraicGeometry.tilde.functor R).mapHomologicalComplex (up ℤ)).obj M
  have hK := isPseudoCoherent_exactPullback g.toShHom _ hM
  let Mf := ((ModuleCat.localizedModuleFunctor (Submonoid.powers f)).mapHomologicalComplex
    (up ℤ)).obj M
  let Rf : CommRingCat.{u} := CommRingCat.of (Localization.Away f)
  letI := tilde_preservesZeroMorphisms Rf
  let Kf : CochainComplex (Spec Rf).Modules ℤ :=
    ((AlgebraicGeometry.tilde.functor Rf).mapHomologicalComplex
      (up ℤ)).obj Mf
  let e := localizedTildeRestrictionDerivedIso R U f hf M
  apply (isPseudoCoherent_iff (CommRingCat.of (Localization.Away f)) Mf).mp
  rcases hK with ⟨P, eP, hP⟩
  exact ⟨P, e.symm ≪≫ eP, hP⟩

end AlgebraicGeometry.tilde
