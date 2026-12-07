module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import ReasLib.RingTheory.Ideal.Cotangent.Equiv

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The pullback unit and inverse-image structure map for an affine scheme morphism
recover the ring map under the canonical global-section identifications. -/
theorem specMap_pullbackStructureSheaf_comp {R S : CommRingCat.{u}} (f : R ⟶ S) :
    let q := Spec.map f
    ((Scheme.ΓSpecIso R).inv ≫
        (((TopCat.Sheaf.pullbackPushforwardAdjunction
          CommRingCat.{u} q.toShHom.hom.base).unit.app (Spec R).sheaf).hom.app
          (Opposite.op ⊤))) ≫
        (RingedSpace.Hom.inverseImageStructureSheafHomComm q.toShHom).hom.app
          (Opposite.op ⊤) =
      f ≫ (Scheme.ΓSpecIso S).inv := by
  let q := Spec.map f
  let α := RingedSpace.Hom.inverseImageStructureSheafHomComm q.toShHom
  let W : (Opens (Spec R))ᵒᵖ := Opposite.op ⊤
  let V : (Opens (Spec S))ᵒᵖ := Opposite.op ⊤
  let F : R ⟶
      ((TopCat.Sheaf.pullback CommRingCat.{u} q.toShHom.hom.base).obj
        (Spec R).sheaf).obj.obj V :=
    (Scheme.ΓSpecIso R).inv ≫
      (((TopCat.Sheaf.pullbackPushforwardAdjunction
        CommRingCat.{u} q.toShHom.hom.base).unit.app (Spec R).sheaf).hom.app W)
  let G := (Scheme.ΓSpecIso S).inv
  change F ≫ α.hom.app V = f ≫ G
  have hs :
      (TopCat.Sheaf.pullbackPushforwardAdjunction
            CommRingCat.{u} q.toShHom.hom.base).unit.app
            (Spec R).sheaf ≫
          (TopCat.Sheaf.pushforward CommRingCat.{u} q.toShHom.hom.base).map α =
        RingedSpace.Hom.commRingSheafPushforwardMap q.toShHom := by
    simpa only [Functor.id_obj, Adjunction.homEquiv_unit,
      RingedSpace.Hom.inverseImageStructureSheafHomComm, α] using
      (Equiv.apply_symm_apply
        ((TopCat.Sheaf.pullbackPushforwardAdjunction
          CommRingCat.{u} q.toShHom.hom.base).homEquiv
          (Spec R).sheaf
          (Spec S).sheaf)
        (RingedSpace.Hom.commRingSheafPushforwardMap q.toShHom))
  have hsW := congrArg (fun f ↦ f.hom.app W) hs
  change
    (((TopCat.Sheaf.pullbackPushforwardAdjunction
      CommRingCat.{u} q.toShHom.hom.base).unit.app
      (Spec R).sheaf).hom.app W) ≫ α.hom.app V = q.appTop at hsW
  dsimp only [F, G]
  rw [Category.assoc, hsW]
  exact (Scheme.ΓSpecIso_inv_naturality f).symm

/-- Elementwise compatibility of the affine pullback unit with the structure-sheaf map. -/
theorem specMap_pullbackStructureSheaf_apply {R S : CommRingCat.{u}}
    (f : R ⟶ S) (r : R) :
    let q := Spec.map f
    (RingedSpace.Hom.inverseImageStructureSheafHomComm q.toShHom).hom.app
        (Opposite.op ⊤)
        (((Scheme.ΓSpecIso R).inv ≫
          (((TopCat.Sheaf.pullbackPushforwardAdjunction
            CommRingCat.{u} q.toShHom.hom.base).unit.app (Spec R).sheaf).hom.app
            (Opposite.op ⊤))) r) =
      (Scheme.ΓSpecIso S).inv (f r) := by
  exact ConcreteCategory.congr_hom (specMap_pullbackStructureSheaf_comp f) r

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Hom.Conormal

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Elements of the quotient ideal map into the kernel ideal that defines the conormal sheaf
of the affine quotient morphism. -/
theorem quotientMapIdeal_le_conormalIdeal :
    I ≤ (conormalIdeal
      (RingedSpace.Hom.inverseImageStructureSheafHomComm
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toShHom)
      (Opposite.op ⊤)).comap
        (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
            (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).base).unit.app
              (Spec (CommRingCat.of R)).sheaf).hom.app (Opposite.op ⊤))).hom) := by
  intro x hx
  change (RingedSpace.Hom.inverseImageStructureSheafHomComm
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toShHom).hom.app
    (Opposite.op ⊤)
      (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).base).unit.app
            (Spec (CommRingCat.of R)).sheaf).hom.app (Opposite.op ⊤))) x) = 0
  exact (Scheme.Hom.specMap_pullbackStructureSheaf_apply
    (CommRingCat.ofHom (Ideal.Quotient.mk I)) x).trans ((congrArg
      (fun t : R ⧸ I => (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv t)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero _))

set_option maxHeartbeats 4000000 in
/-- The canonical map from `I / I²` to the global sections of the conormal sheaf of
`Spec (R ⧸ I) ⟶ Spec R`. -/
noncomputable def quotientMapCotangentToSections :
    ModuleCat.of (R ⧸ I) I.Cotangent ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of (R ⧸ I))).obj
        (Scheme.Hom.conormalSheaf
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let α := RingedSpace.Hom.inverseImageStructureSheafHomComm q.toShHom
  let W : (Opens (Spec (CommRingCat.of R)))ᵒᵖ := Opposite.op ⊤
  let V : (Opens (Spec (CommRingCat.of (R ⧸ I))))ᵒᵖ := Opposite.op ⊤
  let F : CommRingCat.of R ⟶
      ((TopCat.Sheaf.pullback CommRingCat.{u} q.toShHom.hom.base).obj
        (Spec (CommRingCat.of R)).sheaf).obj.obj V :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (((TopCat.Sheaf.pullbackPushforwardAdjunction
        CommRingCat.{u} q.toShHom.hom.base).unit.app
        (Spec (CommRingCat.of R)).sheaf).hom.app W)
  let G : CommRingCat.of (R ⧸ I) ⟶
      (Spec (CommRingCat.of (R ⧸ I))).sheaf.obj.obj V :=
    (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv
  let J := conormalIdeal α V
  let η := (conormalSourcePresheafUnit α).app V
  let source : ModuleCat (R ⧸ I) := ModuleCat.of (R ⧸ I) I.Cotangent
  let target : ModuleCat (R ⧸ I) :=
    (moduleSpecΓFunctor (R := CommRingCat.of (R ⧸ I))).obj
      (Scheme.Hom.conormalSheaf q)
  let targetR : ModuleCat R :=
    (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj target
  have hF (r : R) : α.hom.app V (F r) = G (Ideal.Quotient.mk I r) :=
    Scheme.Hom.specMap_pullbackStructureSheaf_apply
      (CommRingCat.ofHom (Ideal.Quotient.mk I)) r
  let conormalNative := (conormalPresheaf α).obj V
  let sectionsNative :=
    ((restrictionAlong α).obj
      (conormalSource
        (J := Opens.grothendieckTopology (Spec (CommRingCat.of (R ⧸ I))))
        (O₂ := (TopCat.Sheaf.pullback CommRingCat.{u} q.toShHom.hom.base).obj
          (Spec (CommRingCat.of R)).sheaf)
        (O₃ := (Spec (CommRingCat.of (R ⧸ I))).sheaf) α)).val.obj V
  let conormalR : ModuleCat R :=
    (ModuleCat.restrictScalars F.hom).obj conormalNative
  let sectionsR : ModuleCat R :=
    (ModuleCat.restrictScalars F.hom).obj sectionsNative
  let ηR : conormalR ⟶ sectionsR := (ModuleCat.restrictScalars F.hom).map η
  let sectionsToTarget : sectionsR ⟶ targetR :=
    ModuleCat.homMk (𝟙 _) (fun r ↦ by
      have hr : target.smul (Ideal.Quotient.mk I r) =
          sectionsNative.smul (F.hom r) := by
        change ((conormalSource α).val.obj V).smul
            (G.hom (Ideal.Quotient.mk I r)) =
          ((conormalSource α).val.obj V).smul (α.hom.app V (F.hom r))
        rw [hF]
      rw [Category.id_comp, Category.comp_id]
      change target.smul (Ideal.Quotient.mk I r) =
        sectionsNative.smul (F.hom r)
      exact hr)
  let idealToJ : I →+ J := {
    toFun x :=
      ⟨F.hom x, quotientMapIdeal_le_conormalIdeal I x.2⟩
    map_zero' := by
      ext
      exact map_zero F.hom
    map_add' x y := by
      ext
      simpa only [Submodule.coe_add] using map_add F.hom (x : R) (y : R) }
  let idealGenerator : ModuleCat.of R I ⟶ conormalR :=
    ModuleCat.homMk
      (AddCommGrpCat.ofHom (J.toCotangent.toAddMonoidHom.comp idealToJ))
      (fun r ↦ by
        ext x
        change (conormalR.smul r).hom (J.toCotangent (idealToJ x)) =
          J.toCotangent
            (idealToJ (((ModuleCat.of R I).smul r).hom x))
        have hx : idealToJ (((ModuleCat.of R I).smul r).hom x) =
            F.hom r • idealToJ x := by
          change idealToJ (r • (show I from x)) = F.hom r • idealToJ x
          apply Subtype.ext
          change F.hom (r * ((show I from x) : R)) =
            F.hom r * F.hom ((show I from x) : R)
          exact map_mul F.hom r ((show I from x) : R)
        rw [hx, map_smul]
        change (conormalR.smul r).hom (J.toCotangent (idealToJ x)) =
          (conormalNative.smul (F.hom r)).hom (J.toCotangent (idealToJ x))
        rfl)
  let generator : I →ₗ[R] targetR :=
    (idealGenerator ≫ ηR ≫ sectionsToTarget).hom
  let liftedR : I.Cotangent →ₗ[R] targetR :=
    Ideal.Cotangent.lift generator (fun x y ↦ by
      change sectionsToTarget.hom (ηR.hom (J.toCotangent
        ⟨F.hom (x * y), quotientMapIdeal_le_conormalIdeal I (x * y).2⟩)) = 0
      have hz : J.toCotangent
          ⟨F.hom (x * y), quotientMapIdeal_le_conormalIdeal I (x * y).2⟩ = 0 := by
        apply (Ideal.toCotangent_eq_zero J _).2
        change F.hom (x * y) ∈ J ^ 2
        rw [map_mul, pow_two]
        exact Ideal.mul_mem_mul
          (quotientMapIdeal_le_conormalIdeal I x.2)
          (quotientMapIdeal_le_conormalIdeal I y.2)
      rw [hz, map_zero, map_zero])
  exact ModuleCat.homMk (AddCommGrpCat.ofHom liftedR.toAddMonoidHom) (fun s ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    ext x
    change (target.smul (Ideal.Quotient.mk I r)).hom (liftedR x) =
      liftedR ((source.smul (Ideal.Quotient.mk I r)).hom x)
    exact (liftedR.map_smul r x).symm)

/-- On a cotangent generator, the affine comparison applies the canonical map from the ideal
to the sectionwise conormal ideal and then the conormal sheafification unit. -/
theorem quotientMapCotangentToSections_toCotangent (x : I) :
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let α := RingedSpace.Hom.inverseImageStructureSheafHomComm q.toShHom
    let W : (Opens (Spec (CommRingCat.of R)))ᵒᵖ := Opposite.op ⊤
    let V : (Opens (Spec (CommRingCat.of (R ⧸ I))))ᵒᵖ := Opposite.op ⊤
    let F : CommRingCat.of R ⟶
        ((TopCat.Sheaf.pullback CommRingCat.{u} q.toShHom.hom.base).obj
          (Spec (CommRingCat.of R)).sheaf).obj.obj V :=
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (((TopCat.Sheaf.pullbackPushforwardAdjunction
          CommRingCat.{u} q.toShHom.hom.base).unit.app
          (Spec (CommRingCat.of R)).sheaf).hom.app W)
    quotientMapCotangentToSections I (I.toCotangent x) =
      (conormalSourcePresheafUnit α).app V
        ((conormalIdeal α V).toCotangent
          ⟨F.hom x, quotientMapIdeal_le_conormalIdeal I x.2⟩) := by
  rfl

open scoped TensorProduct

set_option maxHeartbeats 4000000 in
/-- The specified comparison from the associated sheaf of `I/I²` to the actual conormal
sheaf. Its construction uses the canonical section map and the tilde counit, and does not
use the assertion that the section map is invertible. -/
noncomputable def quotientMapCotangentComparison :
    tilde (R := CommRingCat.of (R ⧸ I)) (ModuleCat.of (R ⧸ I) I.Cotangent) ⟶
      Scheme.Hom.conormalSheaf
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  ((tilde.adjunction (R := CommRingCat.of (R ⧸ I))).homEquiv _ _).symm
    (quotientMapCotangentToSections I)

set_option maxHeartbeats 4000000 in
/-- On any open, the comparison sends the localization of a module element to the
restriction of its canonical conormal section. -/
theorem quotientMapCotangentComparison_toOpen
    (U : (Spec (CommRingCat.of (R ⧸ I))).Opens) :
    tilde.toOpen (R := CommRingCat.of (R ⧸ I)) (ModuleCat.of (R ⧸ I) I.Cotangent) U ≫
        ((modulesSpecToSheaf (R := CommRingCat.of (R ⧸ I))).map (quotientMapCotangentComparison I)).hom.app
          (Opposite.op U) =
      quotientMapCotangentToSections I ≫
        ((modulesSpecToSheaf (R := CommRingCat.of (R ⧸ I))).obj (Scheme.Hom.conormalSheaf
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))).presheaf.map
            (homOfLE (show U ≤ ⊤ from le_top)).op := by
  rw [quotientMapCotangentComparison, Adjunction.homEquiv_counit, Functor.map_comp]
  change tilde.toOpen (R := CommRingCat.of (R ⧸ I)) (ModuleCat.of (R ⧸ I) I.Cotangent) U ≫
      (((modulesSpecToSheaf (R := CommRingCat.of (R ⧸ I))).map (tilde.map (R := CommRingCat.of (R ⧸ I)) (quotientMapCotangentToSections I))).hom.app
        (Opposite.op U) ≫ _) = _
  erw [← Category.assoc,
    tilde.toOpen_map_app (R := CommRingCat.of (R ⧸ I))
      (quotientMapCotangentToSections I) U, Category.assoc,
    Scheme.Modules.toOpen_fromTildeΓ_app (R := CommRingCat.of (R ⧸ I)) _ U]

set_option maxHeartbeats 4000000 in
/-- On local cotangent generators, the comparison is the restriction of the kernel-class
section computed by `quotientMapCotangentToSections_toCotangent`. -/
theorem quotientMapCotangentComparison_toOpen_toCotangent
    (U : (Spec (CommRingCat.of (R ⧸ I))).Opens) (x : I) :
    ((modulesSpecToSheaf (R := CommRingCat.of (R ⧸ I))).map (quotientMapCotangentComparison I)).hom.app (Opposite.op U)
        (tilde.toOpen (R := CommRingCat.of (R ⧸ I)) (ModuleCat.of (R ⧸ I) I.Cotangent) U (I.toCotangent x)) =
      ((modulesSpecToSheaf (R := CommRingCat.of (R ⧸ I))).obj (Scheme.Hom.conormalSheaf
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))).presheaf.map
          (homOfLE (show U ≤ ⊤ from le_top)).op
            (quotientMapCotangentToSections I (I.toCotangent x)) := by
  exact ConcreteCategory.congr_hom (quotientMapCotangentComparison_toOpen I U)
    (I.toCotangent x)

set_option maxHeartbeats 4000000 in
/-- The comparison is normalized by the previously specified global-section map. -/
theorem quotientMapCotangentComparison_adj :
    (tilde.adjunction (R := CommRingCat.of (R ⧸ I))).homEquiv _ _
        (quotientMapCotangentComparison I) = quotientMapCotangentToSections I := by
  exact ((tilde.adjunction (R := CommRingCat.of (R ⧸ I))).homEquiv _ _).apply_symm_apply
    (quotientMapCotangentToSections I)

set_option maxHeartbeats 4000000 in
/-- The global-section normalization uniquely specifies the affine comparison. -/
theorem quotientMapCotangentComparison_unique
    (f : tilde (R := CommRingCat.of (R ⧸ I)) (ModuleCat.of (R ⧸ I) I.Cotangent) ⟶
      Scheme.Hom.conormalSheaf
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))))
    (hf : (tilde.adjunction (R := CommRingCat.of (R ⧸ I))).homEquiv _ _ f =
      quotientMapCotangentToSections I) :
    f = quotientMapCotangentComparison I := by
  apply ((tilde.adjunction (R := CommRingCat.of (R ⧸ I))).homEquiv _ _).injective
  exact hf.trans (quotientMapCotangentComparison_adj I).symm

/-- Collapsing the right tensor factor identifies the extended ideal with the ordinary
extension of scalars. No finiteness hypothesis is needed. -/
theorem map_rid_tensorConormalIdeal (A : Type u) [CommRing A] [Algebra R A] :
    Ideal.map (Algebra.TensorProduct.rid R A A).toRingHom
      (I.map (Algebra.TensorProduct.includeRight.toRingHom : R →+* A ⊗[R] R)) =
      I.map (algebraMap R A) := by
  rw [Ideal.map_map]
  congr 1
  ext r
  simp [Algebra.smul_def]

/-- Flat base change commutes with the conormal module. This also supplies the
localization comparison, without Noetherian or finite generation assumptions. -/
def flatConormalEquiv (A : Type u) [CommRing A] [Algebra R A] [Module.Flat R A] :
    A ⊗[R] I.Cotangent ≃ₗ[A] (I.map (algebraMap R A)).Cotangent :=
  (I.tensorCotangentEquiv R A).trans
    ((Ideal.Cotangent.mapAlgEquiv _ (Algebra.TensorProduct.rid R A A)).trans
      (Ideal.Cotangent.equivOfEq _ _ (map_rid_tensorConormalIdeal I A)))

/-- The flat comparison sends a tensor generator to the class of the corresponding
extended ideal element. -/
theorem flatConormalEquiv_tmul (A : Type u) [CommRing A] [Algebra R A]
    [Module.Flat R A] (a : A) (x : I) :
    flatConormalEquiv I A (a ⊗ₜ[R] I.toCotangent x) =
      a • (I.map (algebraMap R A)).toCotangent
        ⟨algebraMap R A x, Ideal.mem_map_of_mem _ x.2⟩ := by
  rw [flatConormalEquiv, LinearEquiv.trans_apply, Ideal.tensorCotangentEquiv_tmul,
    map_smul, LinearEquiv.trans_apply, Ideal.Cotangent.mapAlgEquiv_toCotangent,
    Ideal.Cotangent.equivOfEq_toCotangent]
  congr 2
  apply Subtype.ext
  simp [Algebra.smul_def]

/-- Localization of `I/I²` is the conormal module of the localized ideal.
The tensor product here is the canonical model of localization of an `R`-module. -/
def localizationConormalEquiv (M : Submonoid R) (A : Type u) [CommRing A]
    [Algebra R A] [IsLocalization M A] :
    A ⊗[R] I.Cotangent ≃ₗ[A] (I.map (algebraMap R A)).Cotangent :=
  letI := IsLocalization.flat A M
  flatConormalEquiv I A

/-- The localization comparison is normalized on every tensor generator. -/
theorem localizationConormalEquiv_tmul (M : Submonoid R) (A : Type u) [CommRing A]
    [Algebra R A] [IsLocalization M A] (a : A) (x : I) :
    localizationConormalEquiv I M A (a ⊗ₜ[R] I.toCotangent x) =
      a • (I.map (algebraMap R A)).toCotangent
        ⟨algebraMap R A x, Ideal.mem_map_of_mem _ x.2⟩ :=
  letI := IsLocalization.flat A M
  flatConormalEquiv_tmul I A a x

/-- The canonical affine comparison identifies `I / I²` with the global sections of the
conormal sheaf of `Spec (R ⧸ I) ⟶ Spec R`. -/
theorem quotientMapCotangentToSections_isIso :
    IsIso (quotientMapCotangentToSections I) := sorry

end AlgebraicGeometry.Scheme.Hom.Conormal
