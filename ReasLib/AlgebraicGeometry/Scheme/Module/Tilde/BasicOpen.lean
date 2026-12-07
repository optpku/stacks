module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Spec.BasicOpen.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Spec.Stalk

/-!
# The tilde sheaf on principal opens and stalks

This file exposes concrete localization equivalences for an affine tilde
module and the compatibility of the principal-open equivalences with
restriction.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.tilde

variable {R : CommRingCat.{u}}

/-- The canonical localization comparison on `D(f)` is semilinear over the principal-open
sections isomorphism. -/
theorem basicOpenComparison_smul (M : ModuleCat R) (f : R)
    (r : Localization.Away f) (x : LocalizedModule.Away f M) :
    IsLocalizedModule.iso (.powers f) (toOpen M (PrimeSpectrum.basicOpen f)).hom (r • x) =
      ((tilde M).smul ((Spec.BasicOpen.sectionsIso f) r)).hom
        (IsLocalizedModule.iso (.powers f)
          (toOpen M (PrimeSpectrum.basicOpen f)).hom x) := by
  letI : Module (Localization.Away f) Γ(tilde M, PrimeSpectrum.basicOpen f) :=
    Module.compHom _ (Spec.BasicOpen.sectionsIso f).toRingHom
  haveI : IsScalarTower R (Localization.Away f)
      Γ(tilde M, PrimeSpectrum.basicOpen f) :=
    .of_algebraMap_smul fun a m ↦ by
      change Spec.BasicOpen.sectionsIso f (algebraMap R _ a) • m = a • m
      rw [AlgEquiv.commutes, IsScalarTower.algebraMap_smul]
  exact (IsLocalization.linearMap_compatibleSMul (.powers f) (Localization.Away f)
    (LocalizedModule.Away f M) Γ(tilde M, PrimeSpectrum.basicOpen f)).map_smul
      (IsLocalizedModule.iso (.powers f)
        (toOpen M (PrimeSpectrum.basicOpen f)).hom).toLinearMap r x

/-- Lemma 26.5.4: sections of `M̃` on `D(f)` identify with `M_f`, as modules over the
canonical ring isomorphism `R_f ≃ Γ(D(f), 𝒪)`. -/
@[stacks 01HV]
noncomputable def basicOpenIso (M : ModuleCat R) (f : R) :
    LocalizedModule.Away f M ≃ₛₗ[
      (Spec.BasicOpen.sectionsIso f).toRingEquiv.toRingHom]
      Γ(tilde M, PrimeSpectrum.basicOpen f) :=
  { (IsLocalizedModule.iso (.powers f)
      (toOpen M (PrimeSpectrum.basicOpen f)).hom).toAddEquiv with
    map_smul' := basicOpenComparison_smul M f }

/-- The basic-open equivalence carries the canonical localized image of a module element to its
canonical tilde section. -/
@[simp, stacks 01HV "principal-open localization element"]
theorem basicOpenIso_mkLinearMap (M : ModuleCat R) (f : R) (m : M) :
    basicOpenIso M f (LocalizedModule.mkLinearMap (Submonoid.powers f) M m) =
      toOpen M (PrimeSpectrum.basicOpen f) m := by
  exact IsLocalizedModule.iso_mk_one (.powers f)
    (toOpen M (PrimeSpectrum.basicOpen f)).hom m

set_option backward.isDefEq.respectTransparency false in
/-- Under `basicOpenIso`, restriction of `M̃` is the canonical semilinear localization
comparison. This pointwise form avoids exposing scalar-transport casts. -/
@[stacks 01HV]
theorem basicOpenIso_restriction (M : ModuleCat R) {f g : R}
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (x : LocalizedModule.Away f M) :
    (tilde M).val.restrictₛₗ (homOfLE h).op (basicOpenIso M f x) =
      basicOpenIso M g (PrimeSpectrum.awayToAwayModuleMap M f g h x) := by
  let res := ((modulesSpecToSheaf.obj (tilde M)).presheaf.map (homOfLE h).op).hom
  let j := (IsLocalizedModule.iso (.powers f)
    (toOpen M (PrimeSpectrum.basicOpen f)).hom).toLinearMap
  let k := (IsLocalizedModule.iso (.powers g)
    (toOpen M (PrimeSpectrum.basicOpen g)).hom).toLinearMap
  have heq : res.comp j = k.comp (PrimeSpectrum.awayToAwayModuleLinearMap M f g h) := by
    apply IsLocalizedModule.ext (.powers f) (LocalizedModule.mkLinearMap (.powers f) M)
    · let L := (modulesSpecToSheaf.obj (tilde M)).presheaf.obj
        (.op (PrimeSpectrum.basicOpen g))
      letI : Module (Localization.Away g) L :=
        IsLocalizedModule.module (.powers g) (toOpen M (PrimeSpectrum.basicOpen g)).hom
      letI : IsScalarTower R (Localization.Away g) L :=
        IsLocalizedModule.isScalarTower_module (.powers g)
          (toOpen M (PrimeSpectrum.basicOpen g)).hom
      rintro ⟨_, ⟨n, rfl⟩⟩
      rw [← (Algebra.lsmul R (A := Localization.Away g) R L).commutes]
      simpa only [map_pow] using
        ((PrimeSpectrum.algebraMap_isUnit_of_basicOpen_le f g h).pow n).map
          (Algebra.lsmul R (A := Localization.Away g) R L)
    · ext m
      change res (j (LocalizedModule.mk m 1)) =
        k (PrimeSpectrum.awayToAwayModuleMap M f g h
          (LocalizedModule.mkLinearMap (.powers f) M m))
      rw [PrimeSpectrum.awayToAwayModuleMap_mkLinearMap]
      simp only [j, k, LocalizedModule.mkLinearMap_apply, LinearEquiv.coe_coe,
        IsLocalizedModule.iso_mk_one]
      exact congr($(toOpen_res M _ _ (homOfLE h)) m)
  exact LinearMap.congr_fun heq x

set_option backward.isDefEq.respectTransparency false in
/-- The inverse principal-open comparison carries the actual sheaf restriction
back to the specified localization map, rather than to an arbitrary isomorphism. -/
theorem basicOpenIso_symm_restriction (M : ModuleCat R) {f g : R}
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (s : Γ(tilde M, PrimeSpectrum.basicOpen f)) :
    (basicOpenIso M g).symm ((tilde M).val.restrictₛₗ (homOfLE h).op s) =
      PrimeSpectrum.awayToAwayModuleMap M f g h ((basicOpenIso M f).symm s) := by
  apply (basicOpenIso M g).injective
  simpa only [LinearEquiv.apply_symm_apply] using
    basicOpenIso_restriction M h ((basicOpenIso M f).symm s)

set_option backward.isDefEq.respectTransparency false in
/-- For three nested principal opens the two restrictions correspond to the
single canonical localization map from the largest to the smallest open. -/
theorem basicOpenIso_restriction_trans (M : ModuleCat R) {f g q : R}
    (hfg : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (hgq : PrimeSpectrum.basicOpen q ≤ PrimeSpectrum.basicOpen g)
    (x : LocalizedModule.Away f M) :
    (tilde M).val.restrictₛₗ (homOfLE hgq).op
        ((tilde M).val.restrictₛₗ (homOfLE hfg).op (basicOpenIso M f x)) =
      basicOpenIso M q
        (PrimeSpectrum.awayToAwayModuleMap M f q (hgq.trans hfg) x) := by
  rw [basicOpenIso_restriction, basicOpenIso_restriction,
    PrimeSpectrum.awayToAwayModuleMap_comp_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The principal-open localization equivalence is natural in the module. -/
@[simp, stacks 01HV "principal-open localization naturality"]
theorem basicOpenIso_naturality {M N : ModuleCat R} (phi : M ⟶ N) (f : R)
    (x : LocalizedModule.Away f M) :
    basicOpenIso N f (LocalizedModule.map (Submonoid.powers f) phi.hom x) =
      ((tilde.map phi).app (PrimeSpectrum.basicOpen f)).hom (basicOpenIso M f x) := by
  let j := (IsLocalizedModule.iso (.powers f)
    (toOpen N (PrimeSpectrum.basicOpen f)).hom).toLinearMap
  let k := (IsLocalizedModule.iso (.powers f)
    (toOpen M (PrimeSpectrum.basicOpen f)).hom).toLinearMap
  let F := ((modulesSpecToSheaf.map (tilde.map phi)).1.app
    (.op (PrimeSpectrum.basicOpen f))).hom
  have heq : j.comp ((LocalizedModule.map (.powers f) phi.hom).restrictScalars R) =
      F.comp k := by
    apply IsLocalizedModule.linearMap_ext (.powers f)
      (LocalizedModule.mkLinearMap (.powers f) M)
      (toOpen N (PrimeSpectrum.basicOpen f)).hom
    ext m
    change j (IsLocalizedModule.map (.powers f)
      (LocalizedModule.mkLinearMap (.powers f) M)
      (LocalizedModule.mkLinearMap (.powers f) N) phi.hom (LocalizedModule.mk m 1)) =
        F (k (LocalizedModule.mk m 1))
    simp only [IsLocalizedModule.map_LocalizedModules, j, k, LinearEquiv.coe_coe,
      IsLocalizedModule.iso_mk_one]
    exact congr($(toOpen_map_app phi (PrimeSpectrum.basicOpen f)) m).symm
  exact LinearMap.congr_fun heq x

/-- Actual localization away from `f`, viewed as an `R`-module functor.
Keeping the original scalars allows comparison with sections without scalar casts. -/
noncomputable def basicOpenLocalizationFunctor (f : R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (LocalizedModule.Away f M)
  map {M N} phi := ModuleCat.ofHom
    (IsLocalizedModule.map (.powers f)
      (LocalizedModule.mkLinearMap (.powers f) M)
      (LocalizedModule.mkLinearMap (.powers f) N) phi.hom)
  map_id M := by
    apply ModuleCat.hom_ext
    exact IsLocalizedModule.map_id _ _
  map_comp {M N P} phi psi := by
    apply ModuleCat.hom_ext
    exact IsLocalizedModule.map_comp' _ _ _ _ phi.hom psi.hom

instance (f : R) : (basicOpenLocalizationFunctor f).Additive where
  map_add {M N} phi psi := by
    apply ModuleCat.hom_ext
    exact (IsLocalizedModule.map (.powers f)
      (LocalizedModule.mkLinearMap (.powers f) M)
      (LocalizedModule.mkLinearMap (.powers f) N)).map_add phi.hom psi.hom

/-- Sections on the actual principal open, after affine tilde sheafification. -/
noncomputable def basicOpenSectionsFunctor (f : R) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  tilde.functor R ⋙ modulesSpecToSheaf ⋙ TopCat.Sheaf.forget _ _ ⋙
    (CategoryTheory.evaluation _ _).obj (.op (PrimeSpectrum.basicOpen f))

set_option backward.isDefEq.respectTransparency false in
/-- The `R`-linear form of `basicOpenIso`, natural in the module.
Both directions come from the proved localization universal property. -/
noncomputable def basicOpenSectionsIso (f : R) :
    basicOpenLocalizationFunctor f ≅ basicOpenSectionsFunctor f :=
  NatIso.ofComponents (fun M =>
    (IsLocalizedModule.iso (.powers f)
      (toOpen M (PrimeSpectrum.basicOpen f)).hom).toModuleIso) (by
    intro M N phi
    apply ModuleCat.hom_ext
    apply IsLocalizedModule.linearMap_ext (.powers f)
      (LocalizedModule.mkLinearMap (.powers f) M)
      (toOpen N (PrimeSpectrum.basicOpen f)).hom
    ext m
    change IsLocalizedModule.iso (.powers f)
        (toOpen N (PrimeSpectrum.basicOpen f)).hom
        (IsLocalizedModule.map (.powers f)
          (LocalizedModule.mkLinearMap (.powers f) M)
          (LocalizedModule.mkLinearMap (.powers f) N) phi.hom
          (LocalizedModule.mkLinearMap (.powers f) M m)) =
      ((modulesSpecToSheaf.map (tilde.map phi)).1.app
        (.op (PrimeSpectrum.basicOpen f))).hom
        (IsLocalizedModule.iso (.powers f)
          (toOpen M (PrimeSpectrum.basicOpen f)).hom
          (LocalizedModule.mkLinearMap (.powers f) M m))
    simp only [LocalizedModule.mkLinearMap_apply, IsLocalizedModule.map_LocalizedModules,
      IsLocalizedModule.iso_mk_one]
    exact congr($(toOpen_map_app phi (PrimeSpectrum.basicOpen f)) m).symm)

/-- Principal-open sections preserve addition and zero, as actual localization does. -/
instance (f : R) : (basicOpenSectionsFunctor f).Additive :=
  Functor.additive_of_iso (basicOpenSectionsIso f)

/-- Degreewise actual localization, with its canonical zero-preserving structure. -/
noncomputable abbrev basicOpenLocalizationComplexFunctor (f : R) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  (basicOpenLocalizationFunctor f).mapHomologicalComplex (.up ℤ)

/-- Degreewise principal-open sections, with its canonical zero-preserving structure. -/
noncomputable abbrev basicOpenSectionsComplexFunctor (f : R) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  (basicOpenSectionsFunctor f).mapHomologicalComplex (.up ℤ)

/-- The specified comparison for any cochain complex, with the original localized
modules and localized differentials on the left and actual sections on the right. -/
noncomputable def basicOpenComplexIso (K : CochainComplex (ModuleCat.{u} R) ℤ) (f : R) :
    ((basicOpenLocalizationFunctor f).mapHomologicalComplex (.up ℤ)).obj K ≅
      ((basicOpenSectionsFunctor f).mapHomologicalComplex (.up ℤ)).obj K :=
  (NatIso.mapHomologicalComplex (basicOpenSectionsIso f) (.up ℤ)).app K

/-- Every component is precisely the existing semilinear localization comparison,
viewed over `R`. -/
@[simp]
theorem basicOpenComplexIso_hom_apply (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (f : R) (p : ℤ) (x : LocalizedModule.Away f (K.X p)) :
    (basicOpenComplexIso K f).hom.f p x = basicOpenIso (K.X p) f x := rfl

/-- The complex comparison also respects restriction between principal opens. -/
theorem basicOpenComplexIso_restriction (K : CochainComplex (ModuleCat.{u} R) ℤ)
    {f g : R} (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (p : ℤ) (x : LocalizedModule.Away f (K.X p)) :
    (tilde (K.X p)).val.restrictₛₗ (homOfLE h).op
        ((basicOpenComplexIso K f).hom.f p x) =
      (basicOpenComplexIso K g).hom.f p
        (PrimeSpectrum.awayToAwayModuleMap (K.X p) f g h x) :=
  basicOpenIso_restriction (K.X p) h x

/-- The comparison intertwines the actual differentials in every pair of degrees. -/
theorem basicOpenComplexIso_d (K : CochainComplex (ModuleCat.{u} R) ℤ) (f : R)
    (p q : ℤ) :
    (basicOpenLocalizationFunctor f).map (K.d p q) ≫
        (basicOpenComplexIso K f).hom.f q =
      (basicOpenComplexIso K f).hom.f p ≫
        (basicOpenSectionsFunctor f).map (K.d p q) := by
  exact (basicOpenSectionsIso f).hom.naturality (K.d p q)

/-- Naturality for a specified map of complexes, including augmentations. -/
theorem basicOpenComplexIso_naturality {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    (phi : K ⟶ L) (f : R) :
    ((basicOpenLocalizationFunctor f).mapHomologicalComplex (.up ℤ)).map phi ≫
        (basicOpenComplexIso L f).hom =
      (basicOpenComplexIso K f).hom ≫
        ((basicOpenSectionsFunctor f).mapHomologicalComplex (.up ℤ)).map phi := by
  exact ((NatIso.mapHomologicalComplex (basicOpenSectionsIso f) (.up ℤ)).hom.naturality phi)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical localization comparison at a prime is semilinear over the affine
structure-sheaf stalk isomorphism. -/
theorem stalkComparison_smul (M : ModuleCat R) (x : PrimeSpectrum R)
    (r : Localization.AtPrime x.asIdeal)
    (m : LocalizedModule x.asIdeal.primeCompl M) :
    IsLocalizedModule.iso x.asIdeal.primeCompl (toStalk M x).hom (r • m) =
      (((SheafOfModules.stalkFunctorOfCommRing
        (Spec.structureSheaf R) x).obj (tilde M)).smul
          ((StructureSheaf.stalkIso R x) r)).hom
        (IsLocalizedModule.iso x.asIdeal.primeCompl (toStalk M x).hom m) := by
  let N := PresheafOfModules.stalkModuleCatOfCommRing
    (𝒪c := (Spec.structureSheaf R).presheaf) (tilde M).val x
  letI : Module R N := inferInstanceAs (Module R ((tilde M).presheaf.stalk x))
  letI : Module (Localization.AtPrime x.asIdeal) N :=
    Module.compHom _ (StructureSheaf.stalkIso R x).toRingHom
  haveI : IsScalarTower R (Localization.AtPrime x.asIdeal) N :=
    .of_algebraMap_smul fun a n ↦ by
      change StructureSheaf.stalkIso R x (algebraMap R _ a) • n = a • n
      rw [AlgEquiv.commutes]
      rfl
  exact (IsLocalization.linearMap_compatibleSMul x.asIdeal.primeCompl
    (Localization.AtPrime x.asIdeal) (LocalizedModule x.asIdeal.primeCompl M) N).map_smul
      (IsLocalizedModule.iso x.asIdeal.primeCompl (toStalk M x).hom).toLinearMap r m

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 26.5.4: the stalk of `M̃` at `x` identifies with localization at the corresponding
prime, as modules over the canonical ring isomorphism `R_p ≃ 𝒪_p`. -/
@[stacks 01HV]
noncomputable def stalkIso (M : ModuleCat R) (x : PrimeSpectrum R) :
    LocalizedModule x.asIdeal.primeCompl M ≃ₛₗ[
      (StructureSheaf.stalkIso R x).toRingEquiv.toRingHom]
      (SheafOfModules.stalkFunctorOfCommRing
        (Spec.structureSheaf R) x).obj (tilde M) :=
  { (IsLocalizedModule.iso x.asIdeal.primeCompl (toStalk M x).hom).toAddEquiv with
    map_smul' := stalkComparison_smul M x }

/-- The stalk equivalence carries the canonical localized image of a module element to its germ
in the tilde stalk. -/
@[simp, stacks 01HV "stalk localization element"]
theorem stalkIso_mkLinearMap (M : ModuleCat R) (x : PrimeSpectrum R) (m : M) :
    stalkIso M x (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M m) =
      toStalk M x m := by
  exact IsLocalizedModule.iso_mk_one x.asIdeal.primeCompl (toStalk M x).hom m

set_option backward.isDefEq.respectTransparency false in
/-- The stalk localization equivalence is natural in the module. -/
@[simp, stacks 01HV "stalk localization naturality"]
theorem stalkIso_naturality {M N : ModuleCat R} (phi : M ⟶ N)
    (x : PrimeSpectrum R) (m : LocalizedModule x.asIdeal.primeCompl M) :
    stalkIso N x (LocalizedModule.map x.asIdeal.primeCompl phi.hom m) =
      ((SheafOfModules.stalkFunctorOfCommRing
        (Spec.structureSheaf R) x).map (tilde.map phi)).hom (stalkIso M x m) := by
  have hgerm (P : ModuleCat R) (U : Opens (PrimeSpectrum R)) (hx : x ∈ U)
      (r : R) (s : Γ(tilde P, U)) :
      TopCat.Presheaf.germ (tilde P).presheaf U x hx (r • s) =
        r • TopCat.Presheaf.germ (tilde P).presheaf U x hx s := by
    letI : Module ((Spec.structureSheaf R).presheaf.stalk x) ((tilde P).presheaf.stalk x) :=
      inferInstanceAs (Module ((Spec.structureSheaf R).presheaf.stalk x)
        (PresheafOfModules.stalkModuleCatOfCommRing
          (𝒪c := (Spec.structureSheaf R).presheaf) (tilde P).val x))
    change TopCat.Presheaf.germ (tilde P).presheaf U x hx (r • s) =
      (algebraMap R ((Spec.structureSheaf R).presheaf.stalk x) r) •
        TopCat.Presheaf.germ (tilde P).presheaf U x hx s
    rw [StructureSheaf.stalkAlgebra_map, ← StructureSheaf.algebraMap_germ_apply U x hx]
    have hs := PresheafOfModules.germ_smul
      (R := (Spec.structureSheaf R).presheaf) (tilde P).val x U hx
      (algebraMap R ((structureSheafInType R R).obj.obj (.op U)) r) s
    exact hs
  let F₀ : (tilde M).presheaf.stalk x ⟶ (tilde N).presheaf.stalk x :=
    (TopCat.Presheaf.stalkFunctor (X := Spec R) AddCommGrpCat.{u} x).map (tilde.map phi).mapPresheaf
  have hF₀ (U : Opens (PrimeSpectrum R)) (hx : x ∈ U) (s : Γ(tilde M, U)) :
      F₀ (TopCat.Presheaf.germ (tilde M).presheaf U x hx s) =
        TopCat.Presheaf.germ (tilde N).presheaf U x hx ((tilde.map phi).app U s) := by
    exact congr($(TopCat.Presheaf.stalkFunctor_map_germ U x hx
      (tilde.map phi).mapPresheaf) s)
  let F : ((tilde M).presheaf.stalk x) →ₗ[R] ((tilde N).presheaf.stalk x) :=
    { toFun := F₀
      map_add' := F₀.hom.map_add
      map_smul' := fun r n ↦ by
        obtain ⟨U, hx, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (tilde M).presheaf n
        rw [← hgerm M U hx r s]
        change F₀ (TopCat.Presheaf.germ (tilde M).presheaf U x hx (r • s)) =
          r • F₀ (TopCat.Presheaf.germ (tilde M).presheaf U x hx s)
        rw [hF₀ U hx, hF₀ U hx]
        let P := ((modulesSpecToSheaf.map (tilde.map phi)).1.app (.op U)).hom
        change TopCat.Presheaf.germ (tilde N).presheaf U x hx (P (r • s)) =
          r • TopCat.Presheaf.germ (tilde N).presheaf U x hx (P s)
        rw [P.map_smul r s, hgerm N U hx] }
  let j := (IsLocalizedModule.iso x.asIdeal.primeCompl (tilde.toStalk N x).hom).toLinearMap
  let k := (IsLocalizedModule.iso x.asIdeal.primeCompl (tilde.toStalk M x).hom).toLinearMap
  have heq : j.comp ((LocalizedModule.map x.asIdeal.primeCompl phi.hom).restrictScalars R) =
      F.comp k := by
    apply IsLocalizedModule.linearMap_ext x.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M) (tilde.toStalk N x).hom
    ext n
    change j (IsLocalizedModule.map x.asIdeal.primeCompl
      (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M)
      (LocalizedModule.mkLinearMap x.asIdeal.primeCompl N) phi.hom (LocalizedModule.mk n 1)) =
        F (k (LocalizedModule.mk n 1))
    simp only [IsLocalizedModule.map_LocalizedModules, j, k, LinearEquiv.coe_coe,
      IsLocalizedModule.iso_mk_one]
    change TopCat.Presheaf.germ (tilde N).presheaf ⊤ x trivial
        (tilde.toOpen N ⊤ (phi n)) =
      F₀ (TopCat.Presheaf.germ (tilde M).presheaf ⊤ x trivial (tilde.toOpen M ⊤ n))
    rw [hF₀ ⊤ trivial]
    exact congrArg (TopCat.Presheaf.germ (tilde N).presheaf ⊤ x trivial)
      congr($(tilde.toOpen_map_app phi ⊤) n).symm
  change j ((LocalizedModule.map x.asIdeal.primeCompl phi.hom) m) = F (k m)
  exact LinearMap.congr_fun heq m

end AlgebraicGeometry.tilde
