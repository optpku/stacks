module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Total
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Affine
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Functoriality

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry

/-- The kernel of the section map from an affine open of a scheme to its inverse image along
a scheme morphism.  For a closed affine immersion chart, this is its defining ideal. -/
abbrev immersionAffineConormalIdeal
    {X Z : Scheme.{u}} (i : Z ⟶ X) (U : X.Opens) : Ideal (Γ(X, U)) :=
  RingHom.ker (i.app U).hom

/-- The associated graded ring of the sectionwise kernel ideal on an affine chart. -/
abbrev immersionAffineConormalAlgebra
    {X Z : Scheme.{u}} (i : Z ⟶ X) (U : X.Opens) : Type u :=
  Ideal.AssociatedGraded.ring (immersionAffineConormalIdeal i U)

namespace Scheme.ConormalAlgebra

open CategoryTheory.MonoidalCategory
open scoped TensorProduct

variable (Z : Scheme.{u})

set_option maxHeartbeats 4000000 in
private theorem sheafificationUnit_naturality_aux {P Q : _root_.PresheafOfModules (ringSheaf (Opens.grothendieckTopology Z) Z.sheaf).obj}
    (f : P ⟶ Q) :
    f ≫ moduleSheafificationUnitToVal Z.sheaf Q =
      moduleSheafificationUnitToVal Z.sheaf P ≫
        ((moduleSheafification Z.sheaf).map f).val := by
  have hu := (moduleSheafificationUnit Z.sheaf).naturality f
  have hv := ValRestriction.natTransInv_naturality Z.sheaf
    ((moduleSheafification Z.sheaf).map f)
  calc
    _ = (moduleSheafificationUnit Z.sheaf).app P ≫
        (moduleSheafificationRightAdjoint Z.sheaf).map
          ((moduleSheafification Z.sheaf).map f) ≫
        (valRestrictionIso Z.sheaf ((moduleSheafification Z.sheaf).obj Q)).inv := by
      simpa only [moduleSheafificationUnitToVal, Functor.id_map,
        Functor.comp_map, Category.assoc] using congrArg
          (fun k => k ≫ (valRestrictionIso Z.sheaf
            ((moduleSheafification Z.sheaf).obj Q)).inv) hu
    _ = _ := by
      simpa only [moduleSheafificationUnitToVal, ValRestriction.natTransInv_app,
        Category.assoc] using congrArg
          (fun k => (moduleSheafificationUnit Z.sheaf).app P ≫ k) hv

set_option maxHeartbeats 4000000 in
private theorem sheafificationUnit_valIso_aux (F : Z.Modules) :
    moduleSheafificationUnitToVal Z.sheaf F.val ≫
      (moduleSheafificationValIso Z.sheaf F).hom.val = 𝟙 F.val := by
  let v := valRestrictionIso Z.sheaf F
  let c := (moduleSheafificationCounit Z.sheaf).app F
  have hn := sheafificationUnit_naturality_aux Z v.hom
  have hc := ValRestriction.natTransInv_naturality Z.sheaf c
  calc
    _ = v.hom ≫ moduleSheafificationUnitToVal Z.sheaf
        ((moduleSheafificationRightAdjoint Z.sheaf).obj F) ≫ c.val := by
      simpa only [moduleSheafificationValIso, Iso.trans_hom, Functor.mapIso_hom,
        SheafOfModules.comp_val, Category.assoc] using!
          congrArg (fun k => k ≫ c.val) hn.symm
    _ = v.hom ≫ (moduleSheafificationUnit Z.sheaf).app
        ((moduleSheafificationRightAdjoint Z.sheaf).obj F) ≫
        (moduleSheafificationRightAdjoint Z.sheaf).map c ≫ v.inv := by
      simpa only [moduleSheafificationUnitToVal, ValRestriction.natTransInv_app,
        Category.assoc, Functor.comp_obj, Functor.id_obj, v] using! congrArg (fun k => v.hom ≫
          (moduleSheafificationUnit Z.sheaf).app
            ((moduleSheafificationRightAdjoint Z.sheaf).obj F) ≫ k) hc.symm
    _ = _ := by
      rw [← Category.assoc ((moduleSheafificationUnit Z.sheaf).app _) _ _,
        (moduleSheafificationAdjunction Z.sheaf).right_triangle_components]
      exact (congrArg (fun k => v.hom ≫ k) (Category.id_comp v.inv)).trans v.hom_inv_id

set_option maxHeartbeats 4000000 in
private theorem kernelGradeToSections_one_aux {A : Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}}
    (α : A ⟶ Z.sheaf) (U : Z.Opensᵒᵖ) :
    (moduleSheafificationUnitToVal Z.sheaf
      (KernelIdeal.AssociatedGraded.presheaf.{u, u} α 0)).app U
        ((ModuleCat.extendRestrictScalarsAdj (α.hom.app U).hom).unit.app
          (KernelIdeal.AssociatedGraded.gradeObj α 0 U)
          (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade
            (KernelIdeal.sectionIdeal α U))⟩ : _)) =
      KernelIdeal.AssociatedGraded.oneSection α U := by
  let F := unitModule (Opens.grothendieckTopology Z) Z.sheaf
  let c := moduleSheafificationValIso Z.sheaf F
  have hc : moduleSheafificationUnitToVal Z.sheaf F.val = c.inv.val := by
    exact (((SheafOfModules.forget (ringSheaf (Opens.grothendieckTopology Z)
      Z.sheaf)).mapIso c).comp_hom_eq_id).mp (sheafificationUnit_valIso_aux Z F)
  have hn := sheafificationUnit_naturality_aux Z (KernelIdeal.AssociatedGraded.oneHom.{u, u} α)
  have hn' := congrArg (fun f => f.app U (1 : Z.presheaf.obj U)) hn
  change _ = ((moduleSheafification Z.sheaf).map
    (KernelIdeal.AssociatedGraded.oneHom.{u, u} α)).val.app U (c.inv.val.app U (1 : Z.presheaf.obj U))
  rw [← hc]
  change (moduleSheafificationUnitToVal Z.sheaf
    (KernelIdeal.AssociatedGraded.presheaf.{u,u} α 0)).app U
      ((KernelIdeal.AssociatedGraded.oneObj α U) (1 : Z.presheaf.obj U)) =
    ((moduleSheafification Z.sheaf).map
      (KernelIdeal.AssociatedGraded.oneHom.{u,u} α)).val.app U
      ((moduleSheafificationUnitToVal Z.sheaf F.val).app U
        (1 : Z.presheaf.obj U)) at hn'
  rw (config := { transparency := .all }) [← hn']
  congr 1
  simp [KernelIdeal.AssociatedGraded.oneHom,
    KernelIdeal.AssociatedGraded.oneObj,
    ModuleCat.extendScalars_ε,
    KernelIdeal.AssociatedGraded.gradeOneHom,
    KernelIdeal.AssociatedGraded.gradeOneLinear,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply,
    ModuleCat.ExtendScalars.map_tmul, TensorProduct.AlgebraTensorModule.rid_symm_apply]
  letI := (α.hom.app U).hom.toAlgebra
  change (1 : Z.sheaf.obj.obj U) ⊗ₜ[A.obj.obj U]
      (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade
        (KernelIdeal.sectionIdeal α U))⟩ : Ideal.AssociatedGraded.grade
          (KernelIdeal.sectionIdeal α U) 0) =
    (1 : Z.sheaf.obj.obj U) ⊗ₜ[A.obj.obj U]
      ((1 : A.obj.obj U) • (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade
        (KernelIdeal.sectionIdeal α U))⟩ : Ideal.AssociatedGraded.grade
          (KernelIdeal.sectionIdeal α U) 0))
  rw [one_smul]

set_option maxHeartbeats 4000000 in
private theorem sheafificationUnit_left_aux (P : _root_.PresheafOfModules
    (ringSheaf (Opens.grothendieckTopology Z) Z.sheaf).obj) :
    (moduleSheafification Z.sheaf).map (moduleSheafificationUnitToVal Z.sheaf P) ≫
      (moduleSheafificationValIso Z.sheaf ((moduleSheafification Z.sheaf).obj P)).hom =
        𝟙 _ := by
  let v := valRestrictionIso Z.sheaf ((moduleSheafification Z.sheaf).obj P)
  change (moduleSheafification Z.sheaf).map
      ((moduleSheafificationUnit Z.sheaf).app P ≫ v.inv) ≫
      (moduleSheafification Z.sheaf).map v.hom ≫
      (moduleSheafificationCounit Z.sheaf).app _ = _
  let L := moduleSheafification Z.sheaf
  have he : L.map v.inv ≫ L.map v.hom = 𝟙 _ :=
    (L.map_comp v.inv v.hom).symm.trans
      ((congrArg L.map v.inv_hom_id).trans (L.map_id _))
  calc
    _ = L.map ((moduleSheafificationUnit Z.sheaf).app P) ≫
        (L.map v.inv ≫ L.map v.hom) ≫
        (moduleSheafificationCounit Z.sheaf).app _ := by
      simp only [L, Functor.map_comp, Category.assoc]
    _ = L.map ((moduleSheafificationUnit Z.sheaf).app P) ≫
        (moduleSheafificationCounit Z.sheaf).app _ := by
      rw (config := { transparency := .all }) [he, Category.id_comp]
    _ = _ := (moduleSheafificationAdjunction Z.sheaf).left_triangle_components P

set_option maxHeartbeats 4000000 in
private theorem sheafificationUnit_tensor_aux (P Q : _root_.PresheafOfModules
    (ringSheaf (Opens.grothendieckTopology Z) Z.sheaf).obj)
    (U : Z.Opensᵒᵖ) (x : P.obj U) (y : Q.obj U) :
    ((ModuleSheafification.tensorIso Z.sheaf P Q).hom.val.app U)
      (tensorSection Z.sheaf U
        ((moduleSheafificationUnitToVal Z.sheaf P).app U x)
        ((moduleSheafificationUnitToVal Z.sheaf Q).app U y)) =
      (moduleSheafificationUnitToVal Z.sheaf (tensorObj P Q)).app U (x ⊗ₜ y) := by
  let L := moduleSheafification Z.sheaf
  let p := moduleSheafificationUnitToVal Z.sheaf P
  let q := moduleSheafificationUnitToVal Z.sheaf Q
  let c := (ModuleSheafification.tensorObjIso Z.sheaf (L.obj P) (L.obj Q)).inv
  let μ := (ModuleSheafification.tensorIso Z.sheaf P Q).hom
  have ht : L.map (tensorHom p q) ≫ c ≫ μ = 𝟙 _ := by
    change L.map (tensorHom p q) ≫
      Functor.OplaxMonoidal.δ L _ _ ≫
      tensorHom (moduleSheafificationValIso Z.sheaf (L.obj P)).hom
        (moduleSheafificationValIso Z.sheaf (L.obj Q)).hom ≫
      Functor.LaxMonoidal.μ L P Q = _
    rw [← Functor.OplaxMonoidal.δ_natural_assoc]
    dsimp only [L, p, q]
    simp only [tensorHom_comp_tensorHom_assoc, sheafificationUnit_left_aux,
      id_tensorHom_id, Category.id_comp, Functor.Monoidal.δ_μ]
  have hn := sheafificationUnit_naturality_aux Z (tensorHom p q)
  have he : tensorHom p q ≫
      moduleSheafificationUnitToVal Z.sheaf (tensorObj (L.obj P).val (L.obj Q).val) ≫
      c.val ≫ μ.val = moduleSheafificationUnitToVal Z.sheaf (tensorObj P Q) := by
    calc
      _ = moduleSheafificationUnitToVal Z.sheaf (tensorObj P Q) ≫
          (L.map (tensorHom p q) ≫ c ≫ μ).val := by
        simpa only [Category.assoc, SheafOfModules.comp_val] using
          congrArg (fun f => f ≫ c.val ≫ μ.val) hn
      _ = _ := by
        rw [ht]
        change moduleSheafificationUnitToVal Z.sheaf (tensorObj P Q) ≫ 𝟙 _ = _
        exact Category.comp_id _
  have hx := congrArg (fun f => f.app U (x ⊗ₜ y)) he
  exact hx

variable {Z : Scheme.{u}}

set_option maxHeartbeats 4000000 in
private theorem kernelGradeToSections_mul_aux {A : Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}}
    (α : A ⟶ Z.sheaf) (U : Z.Opensᵒᵖ) (n m : ℕ)
    (x : KernelIdeal.AssociatedGraded.gradeObj α n U)
    (y : KernelIdeal.AssociatedGraded.gradeObj α m U) :
    (moduleSheafificationUnitToVal Z.sheaf
      (KernelIdeal.AssociatedGraded.presheaf.{u,u} α (n + m))).app U
      ((ModuleCat.extendRestrictScalarsAdj (α.hom.app U).hom).unit.app
        (KernelIdeal.AssociatedGraded.gradeObj α (n + m) U)
        ⟨(x : Ideal.AssociatedGraded.ring (KernelIdeal.sectionIdeal α U)) * y,
          SetLike.mul_mem_graded x.2 y.2⟩) =
    KernelIdeal.AssociatedGraded.mulSection α U n m
      ((moduleSheafificationUnitToVal Z.sheaf
        (KernelIdeal.AssociatedGraded.presheaf.{u,u} α n)).app U
        ((ModuleCat.extendRestrictScalarsAdj (α.hom.app U).hom).unit.app
          (KernelIdeal.AssociatedGraded.gradeObj α n U) x))
      ((moduleSheafificationUnitToVal Z.sheaf
        (KernelIdeal.AssociatedGraded.presheaf.{u,u} α m)).app U
        ((ModuleCat.extendRestrictScalarsAdj (α.hom.app U).hom).unit.app
          (KernelIdeal.AssociatedGraded.gradeObj α m U) y)) := by
  let P := KernelIdeal.AssociatedGraded.presheaf.{u,u} α n
  let Q := KernelIdeal.AssociatedGraded.presheaf.{u,u} α m
  let e := fun k => (ModuleCat.extendRestrictScalarsAdj (α.hom.app U).hom).unit.app
    (KernelIdeal.AssociatedGraded.gradeObj α k U)
  have hn := sheafificationUnit_naturality_aux Z (KernelIdeal.AssociatedGraded.mulHom.{u,u} α n m)
  have hx := congrArg (fun f => f.app U (e n x ⊗ₜ e m y)) hn
  change _ = (((moduleSheafification Z.sheaf).map
    (KernelIdeal.AssociatedGraded.mulHom.{u,u} α n m)).val.app U)
    (((ModuleSheafification.tensorIso Z.sheaf P Q).hom.val.app U)
      (tensorSection Z.sheaf U _ _))
  rw [sheafificationUnit_tensor_aux]
  change (moduleSheafificationUnitToVal Z.sheaf
    (KernelIdeal.AssociatedGraded.presheaf.{u,u} α (n + m))).app U
      ((KernelIdeal.AssociatedGraded.mulObj α U n m) (e n x ⊗ₜ e m y)) =
    (((moduleSheafification Z.sheaf).map
      (KernelIdeal.AssociatedGraded.mulHom.{u,u} α n m)).val.app U)
      ((moduleSheafificationUnitToVal Z.sheaf (tensorObj P Q)).app U
        (e n x ⊗ₜ e m y)) at hx
  rw (config := { transparency := .all }) [← hx]
  congr 1
  simp [KernelIdeal.AssociatedGraded.mulObj,
    ModuleCat.extendScalars_μ, e,
    ModuleCat.extendRestrictScalarsAdj_unit_app_apply,
    KernelIdeal.AssociatedGraded.gradeMulHom,
    KernelIdeal.AssociatedGraded.gradeMulLinear,
    ModuleCat.ExtendScalars.map_tmul,
    TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
  letI := (α.hom.app U).hom.toAlgebra
  change (1 : Z.sheaf.obj.obj U) ⊗ₜ[A.obj.obj U]
      (⟨(x : Ideal.AssociatedGraded.ring (KernelIdeal.sectionIdeal α U)) * y,
        SetLike.mul_mem_graded x.2 y.2⟩ : _) =
    ((ModuleCat.extendScalars (α.hom.app U).hom).map
      (KernelIdeal.AssociatedGraded.gradeMulHom (KernelIdeal.sectionIdeal α U) n m))
      ((TensorProduct.AlgebraTensorModule.distribBaseChange
        (A.obj.obj U) (Z.sheaf.obj.obj U)
        (Ideal.AssociatedGraded.grade (KernelIdeal.sectionIdeal α U) n)
        (Ideal.AssociatedGraded.grade (KernelIdeal.sectionIdeal α U) m)).symm
        (((1 : Z.sheaf.obj.obj U) ⊗ₜ[A.obj.obj U] x) ⊗ₜ[Z.sheaf.obj.obj U]
          ((1 : Z.sheaf.obj.obj U) ⊗ₜ[A.obj.obj U] y)))
  erw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
    ModuleCat.ExtendScalars.map_tmul]
  rw [one_mul]
  rfl

set_option maxHeartbeats 4000000 in
private theorem kernelGradeToSections_restrict_aux {A : Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u}}
    (α : A ⟶ Z.sheaf) {U V : Z.Opensᵒᵖ} (f : U ⟶ V) (n : ℕ)
    (x : KernelIdeal.AssociatedGraded.gradeObj α n U) :
    (KernelIdeal.AssociatedGraded.presheaf.{u, u} α n).map f
        ((ModuleCat.extendRestrictScalarsAdj (α.hom.app U).hom).unit.app
          (KernelIdeal.AssociatedGraded.gradeObj α n U) x) =
      (ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
        (KernelIdeal.AssociatedGraded.gradeObj α n V)
        (KernelIdeal.AssociatedGraded.mapGrade.{u,u,u} α f n x) := by
  have hs := Equiv.apply_symm_apply
    ((ModuleCat.extendRestrictScalarsAdj (α.hom.app U).hom).homEquiv _ _)
    (KernelIdeal.AssociatedGraded.restrictionAdjoint.{u,u,u} α f n)
  have hx := ConcreteCategory.congr_hom hs x
  exact hx

end Scheme.ConormalAlgebra

namespace Scheme.Hom.Conormal

section
variable {R S : Type u} [CommRing R] [CommRing S]

private theorem associatedGraded_map_congr_aux (I : Ideal R) (J : Ideal S)
    (f g : R →+* S) (hf : I ≤ Ideal.comap f J) (hg : I ≤ Ideal.comap g J)
    (h : f = g) : Ideal.AssociatedGraded.map f hf = Ideal.AssociatedGraded.map g hg := by
  subst g
  rfl

set_option maxHeartbeats 4000000 in
private theorem mapGradeLinear_stageClass_aux (I : Ideal R) (J : Ideal S) (f : R →+* S) (hIJ : I ≤ Ideal.comap f J)
    (n : ℕ) (x : Ideal.AssociatedGraded.stage I R n)
    (hx : f x ∈ Ideal.AssociatedGraded.stage J S n) :
    Ideal.AssociatedGraded.mapGradeLinear f hIJ n
      (Ideal.AssociatedGraded.stageClassLinear I n x) =
      Ideal.AssociatedGraded.stageClassLinear J n ⟨f x, hx⟩ := by
  apply Subtype.ext
  simp only [Ideal.AssociatedGraded.mapGradeLinear_apply,
    Ideal.AssociatedGraded.mapGrade_coe,
    Ideal.AssociatedGraded.stageClassLinear_coe,
    Ideal.AssociatedGraded.stageClass, Ideal.AssociatedGraded.map_mk]
  apply congrArg (Ideal.Quotient.mk (Ideal.AssociatedGraded.definingIdeal J))
  apply Subtype.ext
  exact Polynomial.map_monomial _

set_option maxHeartbeats 4000000 in
private theorem mapGradeLinear_one_aux (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hIJ : I ≤ Ideal.comap f J) :
    Ideal.AssociatedGraded.mapGradeLinear f hIJ 0
      (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade I)⟩ : _) =
      (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade J)⟩ : _) := by
  apply Subtype.ext
  exact map_one (Ideal.AssociatedGraded.map f hIJ)

set_option maxHeartbeats 4000000 in
private theorem mapGradeLinear_mul_aux (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (hIJ : I ≤ Ideal.comap f J) (n m : ℕ)
    (x : Ideal.AssociatedGraded.grade I n) (y : Ideal.AssociatedGraded.grade I m) :
    Ideal.AssociatedGraded.mapGradeLinear f hIJ (n + m)
      ⟨(x : Ideal.AssociatedGraded.ring I) * y, SetLike.mul_mem_graded x.2 y.2⟩ =
      (⟨(Ideal.AssociatedGraded.mapGradeLinear f hIJ n x : Ideal.AssociatedGraded.ring J) *
        Ideal.AssociatedGraded.mapGradeLinear f hIJ m y,
        SetLike.mul_mem_graded (Ideal.AssociatedGraded.mapGradeLinear f hIJ n x).2
          (Ideal.AssociatedGraded.mapGradeLinear f hIJ m y).2⟩ : _) := by
  apply Subtype.ext
  exact map_mul (Ideal.AssociatedGraded.map f hIJ) _ _

end

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The map from the coefficient ring to sections of the pulled-back structure sheaf,
normalized by the canonical `ΓSpec` isomorphism. -/
noncomputable def quotientMapPullbackRingMap :
    R →+* (((TopCat.Sheaf.pullback CommRingCat.{u}
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toShHom.hom.base).obj
        (Spec (CommRingCat.of R)).sheaf).obj.obj (Opposite.op ⊤)) :=
  (((Scheme.ΓSpecIso (CommRingCat.of R)).inv) ≫
    (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toShHom.hom.base).unit.app
        (Spec (CommRingCat.of R)).sheaf).hom.app (Opposite.op ⊤))).hom

/-- The normalized pullback map and the inverse-image structure map recover the
quotient homomorphism under `ΓSpec`. -/
theorem quotientMapPullbackRingMap_comp :
    ((RingedSpace.Hom.inverseImageStructureSheafHomComm
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toShHom).hom.app
        (Opposite.op ⊤)).hom.comp (quotientMapPullbackRingMap I) =
      (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv.hom.comp (Ideal.Quotient.mk I) := by
  ext r
  exact Scheme.Hom.specMap_pullbackStructureSheaf_apply
    (CommRingCat.ofHom (Ideal.Quotient.mk I)) r

/-- The normalized coefficient map carries the defining ideal into the actual
inverse-image kernel; this follows from the `ΓSpec` square. -/
theorem quotientMapPullbackIdeal_le_comap :
    I ≤ Ideal.comap (quotientMapPullbackRingMap I)
      (KernelIdeal.sectionIdeal
        (RingedSpace.Hom.inverseImageStructureSheafHomComm
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toShHom)
        (Opposite.op ⊤)) := by
  intro r hr
  have h := congrArg (fun f => f r) (quotientMapPullbackRingMap_comp I)
  change (RingedSpace.Hom.inverseImageStructureSheafHomComm
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toShHom).hom.app
      (Opposite.op ⊤) (quotientMapPullbackRingMap I r) = 0
  apply h.trans
  change (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv
    (Ideal.Quotient.mk I r) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- A coefficient in `I ^ n` maps into the `n`-th power of the actual inverse-image
kernel ideal, before scalar extension or sheafification. -/
theorem quotientMapPullback_mem_stage (n : ℕ)
    (x : Ideal.AssociatedGraded.stage I R n) :
    quotientMapPullbackRingMap I x ∈ Ideal.AssociatedGraded.stage
      (KernelIdeal.sectionIdeal
        (RingedSpace.Hom.inverseImageStructureSheafHomComm
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toShHom)
        (Opposite.op ⊤)) _ n := by
  have hx := x.property
  change (x : R) ∈ Ideal.PowerSubmodule.stage I R n at hx
  change quotientMapPullbackRingMap I x ∈ Ideal.PowerSubmodule.stage _ _ n
  rw [Ideal.PowerSubmodule.stage_regular] at hx ⊢
  have hm := Ideal.mem_map_of_mem (quotientMapPullbackRingMap I) hx
  rw [Ideal.map_pow] at hm
  exact (pow_le_pow_left'
    ((Ideal.map_le_iff_le_comap).2 (quotientMapPullbackIdeal_le_comap I)) n) hm

set_option maxHeartbeats 4000000 in
/-- The canonical degreewise map from the associated graded ring of an ideal to the global
sections of the conormal algebra of the corresponding quotient morphism. -/
noncomputable def quotientMapAssociatedGradedToSections (n : ℕ) :
    ModuleCat.of (R ⧸ I) (Ideal.AssociatedGraded.grade I n) ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of (R ⧸ I))).obj
        ((Scheme.ConormalAlgebra
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj n) := by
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
  let A := (TopCat.Sheaf.pullback CommRingCat.{u} q.toShHom.hom.base).obj
    (Spec (CommRingCat.of R)).sheaf
  let J := KernelIdeal.sectionIdeal α V
  let source : ModuleCat (R ⧸ I) :=
    ModuleCat.of (R ⧸ I) (Ideal.AssociatedGraded.grade I n)
  let target : ModuleCat (R ⧸ I) :=
    (moduleSpecΓFunctor (R := CommRingCat.of (R ⧸ I))).obj
      ((Scheme.ConormalAlgebra q).obj n)
  let targetR : ModuleCat R :=
    (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj target
  let P := KernelIdeal.AssociatedGraded.presheaf.{u, u} α n
  let sectionsNative : ModuleCat
      ((Spec (CommRingCat.of (R ⧸ I))).sheaf.obj.obj V) :=
    ((Scheme.ConormalAlgebra q).obj n).val.obj V
  let AF : R →+* (Spec (CommRingCat.of (R ⧸ I))).sheaf.obj.obj V :=
    (α.hom.app V).hom.comp F.hom
  let sectionsR : ModuleCat R :=
    (ModuleCat.restrictScalars AF).obj sectionsNative
  have hF (r : R) : α.hom.app V (F r) = G (Ideal.Quotient.mk I r) :=
    Scheme.Hom.specMap_pullbackStructureSheaf_apply
      (CommRingCat.ofHom (Ideal.Quotient.mk I)) r
  have map_mem_pow (k : ℕ) {x : R} (hx : x ∈ I ^ k) : F.hom x ∈ J ^ k := by
    have hx' : F.hom x ∈ Ideal.map F.hom (I ^ k) :=
      Ideal.mem_map_of_mem F.hom hx
    rw [Ideal.map_pow] at hx'
    exact (pow_le_pow_left'
      ((Ideal.map_le_iff_le_comap).2 (quotientMapPullbackIdeal_le_comap I)) k) hx'
  have map_mem_stage (k : ℕ) {x : R}
      (hx : x ∈ Ideal.AssociatedGraded.stage I R k) :
      F.hom x ∈ Ideal.AssociatedGraded.stage J (A.obj.obj V) k := by
    change x ∈ Ideal.PowerSubmodule.stage I R k at hx
    change F.hom x ∈ Ideal.PowerSubmodule.stage J (A.obj.obj V) k
    rw [Ideal.PowerSubmodule.stage_regular] at hx ⊢
    exact map_mem_pow k hx
  let stageMap : Ideal.AssociatedGraded.stage I R n →ₛₗ[F.hom]
      Ideal.AssociatedGraded.stage J (A.obj.obj V) n :=
    { toFun := fun x ↦
        ⟨F.hom (x : R), map_mem_stage n x.2⟩
      map_add' := fun (x y : Ideal.AssociatedGraded.stage I R n) ↦
        Subtype.ext (map_add F.hom (x : R) (y : R))
      map_smul' := fun (r : R) (x : Ideal.AssociatedGraded.stage I R n) ↦
        Subtype.ext (map_mul F.hom r (x : R)) }
  let pieceMap : Ideal.AssociatedGraded.piece I R n →ₛₗ[F.hom]
      Ideal.AssociatedGraded.piece J (A.obj.obj V) n :=
    (Ideal.AssociatedGraded.denominator I R n).mapQ
      (Ideal.AssociatedGraded.denominator J (A.obj.obj V) n) stageMap (by
        intro x hx
        change F.hom (x : R) ∈
          Ideal.AssociatedGraded.stage J (A.obj.obj V) (n + 1)
        exact map_mem_stage (n + 1) hx)
  let mapped : Ideal.AssociatedGraded.grade I n →ₛₗ[F.hom]
      Ideal.AssociatedGraded.grade J n :=
    { toFun := fun x ↦ (Ideal.AssociatedGraded.gradeEquivPiece J n).symm
        (pieceMap (Ideal.AssociatedGraded.gradeEquivPiece I n x))
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro r x
        simp only [map_smul, map_smulₛₗ] }
  let extendUnit :
      ModuleCat.of (A.obj.obj V) (Ideal.AssociatedGraded.grade J n) ⟶
        (ModuleCat.restrictScalars (α.hom.app V).hom).obj (P.obj V) :=
    (ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
      (ModuleCat.of (A.obj.obj V) (Ideal.AssociatedGraded.grade J n))
  let η : P.obj V ⟶ sectionsNative :=
    (moduleSheafificationUnitToVal
      (Spec (CommRingCat.of (R ⧸ I))).sheaf P).app V
  let liftedR : Ideal.AssociatedGraded.grade I n →ₗ[R] sectionsR :=
    { toFun := fun x ↦ η.hom (extendUnit.hom (mapped x))
      map_add' := by
        intro x y
        simp only [map_add]
      map_smul' := by
        intro r x
        change η.hom (extendUnit.hom (mapped (r • x))) =
          AF r • η.hom (extendUnit.hom (mapped x))
        rw [map_smulₛₗ, map_smul]
        change η.hom (α.hom.app V (F r) • extendUnit.hom (mapped x)) =
          AF r • η.hom (extendUnit.hom (mapped x))
        rw [map_smul]
        rfl }
  let sectionsToTarget : sectionsR ⟶ targetR :=
    ModuleCat.homMk (𝟙 _) (fun r ↦ by
      have hr : target.smul (Ideal.Quotient.mk I r) =
          sectionsNative.smul (AF r) := by
        change sectionsNative.smul (G (Ideal.Quotient.mk I r)) =
          sectionsNative.smul (α.hom.app V (F r))
        rw [hF]
      rw [Category.id_comp, Category.comp_id]
      exact hr)
  let liftedTargetR : Ideal.AssociatedGraded.grade I n →ₗ[R] targetR :=
    sectionsToTarget.hom.comp liftedR
  exact ModuleCat.homMk
    (AddCommGrpCat.ofHom liftedTargetR.toAddMonoidHom) (fun s ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      ext x
      change (target.smul (Ideal.Quotient.mk I r)).hom (liftedTargetR x) =
        liftedTargetR ((source.smul (Ideal.Quotient.mk I r)).hom x)
      rw [show (source.smul (Ideal.Quotient.mk I r)).hom x =
          r • (show Ideal.AssociatedGraded.grade I n from x) by
        change (Ideal.Quotient.mk I r) •
            (show Ideal.AssociatedGraded.grade I n from x) =
          r • (show Ideal.AssociatedGraded.grade I n from x)
        exact IsScalarTower.algebraMap_smul (A := R ⧸ I) r
          (show Ideal.AssociatedGraded.grade I n from x)]
      exact (liftedTargetR.map_smul r x).symm)

/-- On a homogeneous stage representative, the affine comparison agrees with the canonical
successive-quotient presentation of that homogeneous class. -/
theorem quotientMapAssociatedGradedToSections_stageClass (n : ℕ)
    (x : Ideal.AssociatedGraded.stage I R n) :
    quotientMapAssociatedGradedToSections I n
        (Ideal.AssociatedGraded.stageClassLinear I n x) =
      quotientMapAssociatedGradedToSections I n
        ((Ideal.AssociatedGraded.gradeEquivPiece I n).symm
          (Submodule.Quotient.mk x)) := rfl

set_option maxHeartbeats 4000000 in
/-- On a representative in `I ^ n`, the comparison applies the `ΓSpec`-normalized
pullback map, takes its class modulo the next kernel power, extends scalars, and
then applies the sheafification unit. -/
theorem quotientMapAssociatedGradedToSections_stageClass_apply (n : ℕ)
    (x : Ideal.AssociatedGraded.stage I R n) :
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let α := RingedSpace.Hom.inverseImageStructureSheafHomComm q.toShHom
    let V := Opposite.op (⊤ : (Spec (CommRingCat.of (R ⧸ I))).Opens)
    let J := KernelIdeal.sectionIdeal α V
    quotientMapAssociatedGradedToSections I n
        (Ideal.AssociatedGraded.stageClassLinear I n x) =
      (moduleSheafificationUnitToVal (Spec (CommRingCat.of (R ⧸ I))).sheaf
        (KernelIdeal.AssociatedGraded.presheaf.{u, u} α n)).app V
        ((ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
          (KernelIdeal.AssociatedGraded.gradeObj α n V)
          (Ideal.AssociatedGraded.stageClassLinear J n
            ⟨quotientMapPullbackRingMap I x, quotientMapPullback_mem_stage I n x⟩)) := by
  dsimp only
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let α := RingedSpace.Hom.inverseImageStructureSheafHomComm q.toShHom
  let V := Opposite.op (⊤ : (Spec (CommRingCat.of (R ⧸ I))).Opens)
  let J := KernelIdeal.sectionIdeal α V
  let B := ((TopCat.Sheaf.pullback CommRingCat.{u} q.toShHom.hom.base).obj
    (Spec (CommRingCat.of R)).sheaf).obj.obj V
  let stageMap : Ideal.AssociatedGraded.stage I R n →ₛₗ[quotientMapPullbackRingMap I]
      Ideal.AssociatedGraded.stage J B n :=
    { toFun := fun y => ⟨quotientMapPullbackRingMap I y,
        quotientMapPullback_mem_stage I n y⟩
      map_add' := fun y z => Subtype.ext (map_add (quotientMapPullbackRingMap I) (y : R) (z : R))
      map_smul' := fun r y => Subtype.ext (map_mul (quotientMapPullbackRingMap I) r (y : R)) }
  let pieceMap := (Ideal.AssociatedGraded.denominator I R n).mapQ
    (Ideal.AssociatedGraded.denominator J B n) stageMap (by
      intro y hy
      exact quotientMapPullback_mem_stage I (n + 1) ⟨y.1, hy⟩)
  let η := (moduleSheafificationUnitToVal (Spec (CommRingCat.of (R ⧸ I))).sheaf
    (KernelIdeal.AssociatedGraded.presheaf.{u, u} α n)).app V
  let e := (ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
    (KernelIdeal.AssociatedGraded.gradeObj α n V)
  change η (e ((Ideal.AssociatedGraded.gradeEquivPiece J n).symm
    (pieceMap ((Ideal.AssociatedGraded.gradeEquivPiece I n)
      (Ideal.AssociatedGraded.stageClassLinear I n x))))) = _
  rw [Ideal.AssociatedGraded.gradeEquivPiece_stageClassLinear]
  rfl

/-- The coefficient action on sections is transported through `ΓSpec` of the quotient
ring, as required by the affine module comparison. -/
theorem quotientMapAssociatedGradedToSections_smul (n : ℕ) (s : R ⧸ I)
    (x : Ideal.AssociatedGraded.grade I n) :
    quotientMapAssociatedGradedToSections I n (s • x) =
      (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).inv s •
        (show ((Scheme.ConormalAlgebra
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj n).val.obj
            (Opposite.op ⊤) from quotientMapAssociatedGradedToSections I n x) :=
  (quotientMapAssociatedGradedToSections I n).hom.map_smul s x

set_option maxHeartbeats 4000000 in
/-- The quotient comparison applies the normalized pullback on grades, then scalar extension
and sheafification. This agrees with the explicit successive-power quotient construction. -/
theorem quotientMapAssociatedGradedToSections_apply (n : ℕ) (x : Ideal.AssociatedGraded.grade I n) :
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let α := RingedSpace.Hom.inverseImageStructureSheafHomComm q.toShHom
    let V := Opposite.op (⊤ : (Spec (CommRingCat.of (R ⧸ I))).Opens)
    quotientMapAssociatedGradedToSections I n x =
      (moduleSheafificationUnitToVal (Spec (CommRingCat.of (R ⧸ I))).sheaf
        (KernelIdeal.AssociatedGraded.presheaf.{u, u} α n)).app V
        ((ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
          (KernelIdeal.AssociatedGraded.gradeObj α n V)
          (Ideal.AssociatedGraded.mapGradeLinear (quotientMapPullbackRingMap I)
            (quotientMapPullbackIdeal_le_comap I) n x)) := by
  obtain ⟨a, rfl⟩ := Ideal.AssociatedGraded.stageClassLinear_surjective I n x
  dsimp only
  rw [mapGradeLinear_stageClass_aux I _ (quotientMapPullbackRingMap I)
    (quotientMapPullbackIdeal_le_comap I) n a (quotientMapPullback_mem_stage I n a)]
  exact quotientMapAssociatedGradedToSections_stageClass_apply I n a

set_option maxHeartbeats 4000000 in
/-- The affine comparison carries the degree-zero unit of the associated graded ring to the
degree-zero unit section of the conormal algebra. -/
theorem quotientMapAssociatedGradedToSections_one :
    quotientMapAssociatedGradedToSections I 0
        (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade I)⟩ :
          Ideal.AssociatedGraded.grade I 0) =
      (Scheme.ConormalAlgebra
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).one
          (Opposite.op ⊤) := by
  rw (config := { transparency := .all }) [quotientMapAssociatedGradedToSections_apply, mapGradeLinear_one_aux]
  exact AlgebraicGeometry.Scheme.ConormalAlgebra.kernelGradeToSections_one_aux _ _ _

set_option maxHeartbeats 4000000 in
/-- The affine comparison preserves multiplication of homogeneous associated-graded
classes. -/
theorem quotientMapAssociatedGradedToSections_mul (n m : ℕ)
    (x : Ideal.AssociatedGraded.grade I n)
    (y : Ideal.AssociatedGraded.grade I m) :
    quotientMapAssociatedGradedToSections I (n + m)
        ⟨(x : Ideal.AssociatedGraded.ring I) *
            (y : Ideal.AssociatedGraded.ring I),
          SetLike.mul_mem_graded x.2 y.2⟩ =
      (Scheme.ConormalAlgebra
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).mul
          (Opposite.op ⊤) n m
          (quotientMapAssociatedGradedToSections I n x)
          (quotientMapAssociatedGradedToSections I m y) := by
  rw (config := { transparency := .all }) [quotientMapAssociatedGradedToSections_apply, quotientMapAssociatedGradedToSections_apply,
    quotientMapAssociatedGradedToSections_apply, mapGradeLinear_mul_aux]
  exact AlgebraicGeometry.Scheme.ConormalAlgebra.kernelGradeToSections_mul_aux _ _ _ _ _ _

/-- In every degree, the canonical affine comparison from an ideal's associated graded ring
to the global sections of the quotient conormal algebra is an isomorphism. -/
theorem quotientMapAssociatedGradedToSections_isIso (n : ℕ) :
    IsIso (quotientMapAssociatedGradedToSections I n) := sorry

/-- The inverse is the unique inverse of the specified affine comparison.
Its invertibility certificate is `quotientMapAssociatedGradedToSections_isIso`. -/
noncomputable def quotientMapAssociatedGradedSectionsIso (n : ℕ) :
    ModuleCat.of (R ⧸ I) (Ideal.AssociatedGraded.grade I n) ≅
      (moduleSpecΓFunctor (R := CommRingCat.of (R ⧸ I))).obj
        ((Scheme.ConormalAlgebra
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj n) := by
  letI := quotientMapAssociatedGradedToSections_isIso I n
  exact asIso (quotientMapAssociatedGradedToSections I n)

@[simp] theorem quotientMapAssociatedGradedSectionsIso_hom (n : ℕ) :
    (quotientMapAssociatedGradedSectionsIso I n).hom =
      quotientMapAssociatedGradedToSections I n := rfl

/-- The successive-power quotient maps to sections by its explicit monomial-to-grade map,
followed by the specified affine comparison. -/
noncomputable def quotientMapPieceToSections (n : ℕ) :
    ModuleCat.of (R ⧸ I) (Ideal.AssociatedGraded.piece I R n) ⟶
      (moduleSpecΓFunctor (R := CommRingCat.of (R ⧸ I))).obj
        ((Scheme.ConormalAlgebra
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj n) :=
  (Ideal.AssociatedGraded.gradeEquivPieceQuotient I n).toModuleIso.inv ≫
    quotientMapAssociatedGradedToSections I n

/-- The quotient comparison retains the stage representative formula. -/
@[simp] theorem quotientMapPieceToSections_mk (n : ℕ)
    (x : Ideal.AssociatedGraded.stage I R n) :
    quotientMapPieceToSections I n (Submodule.Quotient.mk x) =
      quotientMapAssociatedGradedToSections I n
        (Ideal.AssociatedGraded.stageClassLinear I n x) := rfl

/-- The affine degree-piece identification uses the same specified forward comparison. -/
noncomputable def quotientMapPieceSectionsIso (n : ℕ) :
    ModuleCat.of (R ⧸ I) (Ideal.AssociatedGraded.piece I R n) ≅
      (moduleSpecΓFunctor (R := CommRingCat.of (R ⧸ I))).obj
        ((Scheme.ConormalAlgebra
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj n) :=
  (Ideal.AssociatedGraded.gradeEquivPieceQuotient I n).toModuleIso.symm ≪≫
    quotientMapAssociatedGradedSectionsIso I n

@[simp] theorem quotientMapPieceSectionsIso_hom (n : ℕ) :
    (quotientMapPieceSectionsIso I n).hom = quotientMapPieceToSections I n := rfl

end Scheme.Hom.Conormal

namespace Scheme.ConormalAlgebra

open CategoryTheory.MonoidalCategory CategoryTheory.Limits

variable {X Z : Scheme.{u}}

/-- An affine chart for a morphism has affine inverse image and a surjective map on sections. -/
def IsAffineChart (i : Z ⟶ X) (U : X.affineOpens) : Prop :=
  IsAffineOpen (i ⁻¹ᵁ (U : X.Opens)) ∧
    Function.Surjective (i.app (U : X.Opens))

/-- Every ambient affine open gives a closed affine chart for a closed immersion. -/
theorem isAffineChart_of_isClosedImmersion (i : Z ⟶ X) [IsClosedImmersion i]
    (U : X.affineOpens) : IsAffineChart i U :=
  ⟨U.2.preimage i, i.app_surjective (U : X.Opens) U.2⟩

/-- The ring homomorphism from sections on an open to sections of the pulled-back structure
sheaf on its inverse image. -/
noncomputable def affinePullbackRingMap (i : Z ⟶ X) (U : X.affineOpens) :=
  (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
    X.sheaf).hom.app (Opposite.op (U : X.Opens))).hom

/-- Composing the pullback unit on sections with the inverse-image structure map recovers the
usual map on sections induced by the scheme morphism. -/
theorem affinePullbackRingMap_comp (i : Z ⟶ X) (U : X.affineOpens) :
    ((RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom).hom.app
      (Opposite.op (i ⁻¹ᵁ (U : X.Opens)))).hom.comp
        (affinePullbackRingMap i U) =
      (i.app (U : X.Opens)).hom := by
  have hs :
      (TopCat.Sheaf.pullbackPushforwardAdjunction
          CommRingCat.{u} i.base).unit.app X.sheaf ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).map
          (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom) =
        RingedSpace.Hom.commRingSheafPushforwardMap i.toShHom := by
    simpa only [Functor.id_obj, Adjunction.homEquiv_unit,
      RingedSpace.Hom.inverseImageStructureSheafHomComm] using!
      (Equiv.apply_symm_apply
        ((TopCat.Sheaf.pullbackPushforwardAdjunction
          CommRingCat.{u} i.base).homEquiv X.sheaf Z.sheaf)
        (RingedSpace.Hom.commRingSheafPushforwardMap i.toShHom))
  exact congrArg (fun f ↦ (f.hom.app (Opposite.op (U : X.Opens))).hom) hs

/-- The pullback-unit ring map carries the affine kernel ideal into the sectionwise kernel ideal
of the inverse-image structure morphism. -/
theorem affinePullbackConormalIdeal_le_comap (i : Z ⟶ X) (U : X.affineOpens) :
    immersionAffineConormalIdeal i (U : X.Opens) ≤
      Ideal.comap (affinePullbackRingMap i U)
        (KernelIdeal.sectionIdeal
          (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom)
          (Opposite.op (i ⁻¹ᵁ (U : X.Opens)))) := by
  intro x hx
  change ((RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom).hom.app
    (Opposite.op (i ⁻¹ᵁ (U : X.Opens)))).hom
      (affinePullbackRingMap i U x) = 0
  change (i.app (U : X.Opens)).hom x = 0 at hx
  exact (congrArg (fun f ↦ f x) (affinePullbackRingMap_comp i U)).trans hx

/-- The actual inverse-image kernel's successive-power quotient, after scalar extension,
maps to conormal-algebra sections by the monomial-to-grade comparison and sheafification.
This construction is available on every source open; no affineness certificate is used. -/
noncomputable def kernelPieceToSections (i : Z ⟶ X) (V : Z.Opens) (n : ℕ) :
    KernelIdeal.AssociatedGraded.pieceObj
        (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom) n
        (Opposite.op V) ⟶
      ((Scheme.ConormalAlgebra i).obj n).val.obj (Opposite.op V) :=
  (KernelIdeal.AssociatedGraded.gradePieceObjIso
      (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom) n
      (Opposite.op V)).inv ≫
    (moduleSheafificationUnitToVal Z.sheaf
      (KernelIdeal.AssociatedGraded.presheaf.{u, u}
        (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom) n)).app
          (Opposite.op V)

/-- Changing from grades to successive-power quotients does not change the
sheafification map. -/
@[reassoc] theorem kernelPieceToSections_gradePiece (i : Z ⟶ X)
    (V : Z.Opens) (n : ℕ) :
    (KernelIdeal.AssociatedGraded.gradePieceObjIso
        (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom) n
        (Opposite.op V)).hom ≫ kernelPieceToSections i V n =
      (moduleSheafificationUnitToVal Z.sheaf
        (KernelIdeal.AssociatedGraded.presheaf.{u, u}
          (RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom) n)).app
            (Opposite.op V) := by
  simp only [kernelPieceToSections, Iso.hom_inv_id_assoc]

/-- The canonical degreewise map from an affine associated-graded class to the corresponding
section of the conormal algebra on the inverse-image open. -/
noncomputable def affineGradeToSections (i : Z ⟶ X) (U : X.affineOpens) (n : ℕ) :
    Ideal.AssociatedGraded.grade
        (immersionAffineConormalIdeal i (U : X.Opens)) n →+
      ((Scheme.ConormalAlgebra i).obj n).val.obj
        (Opposite.op (i ⁻¹ᵁ (U : X.Opens))) := by
  let α := RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom
  let V : (Z.Opens)ᵒᵖ := Opposite.op (i ⁻¹ᵁ (U : X.Opens))
  let source : ModuleCat (X.presheaf.obj (Opposite.op (U : X.Opens))) :=
    ModuleCat.of (X.presheaf.obj (Opposite.op (U : X.Opens)))
      (Ideal.AssociatedGraded.grade
        (immersionAffineConormalIdeal i (U : X.Opens)) n)
  let target : ModuleCat
      (((TopCat.Sheaf.pullback CommRingCat.{u} i.base).obj X.sheaf).obj.obj V) :=
    KernelIdeal.AssociatedGraded.gradeObj α n V
  let gradeLinear : source →ₛₗ[affinePullbackRingMap i U] target :=
    Ideal.AssociatedGraded.mapGradeLinear (affinePullbackRingMap i U)
      (affinePullbackConormalIdeal_le_comap i U) n
  let gradeMap := ModuleCat.semilinearMapAddEquiv
    (affinePullbackRingMap i U) source target gradeLinear
  let extendUnit :=
    (ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
      target
  let sheafificationUnit :=
    (moduleSheafificationUnitToVal Z.sheaf
      (KernelIdeal.AssociatedGraded.presheaf.{u, u} α n)).app V
  exact sheafificationUnit.hom.toAddMonoidHom.comp
    (extendUnit.hom.toAddMonoidHom.comp gradeMap.hom.toAddMonoidHom)

set_option maxHeartbeats 4000000 in
/-- The affine comparison factors through the successive-power quotient of the actual
inverse-image kernel, scalar extension, and the canonical sheafification unit. -/
theorem affineGradeToSections_kernelPiece (i : Z ⟶ X) (U : X.affineOpens)
    (n : ℕ) (x : Ideal.AssociatedGraded.grade
      (immersionAffineConormalIdeal i (U : X.Opens)) n) :
    let α := RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom
    let V := Opposite.op (i ⁻¹ᵁ (U : X.Opens))
    let gradeMap := Ideal.AssociatedGraded.mapGradeLinear (affinePullbackRingMap i U)
      (affinePullbackConormalIdeal_le_comap i U) n
    let extendUnit := (ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
      (KernelIdeal.AssociatedGraded.gradeObj α n V)
    affineGradeToSections i U n x =
      kernelPieceToSections i (i ⁻¹ᵁ (U : X.Opens)) n
        ((KernelIdeal.AssociatedGraded.gradePieceObjIso α n V).hom
          (extendUnit (gradeMap x))) := by
  dsimp only
  let α := RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom
  let V := Opposite.op (i ⁻¹ᵁ (U : X.Opens))
  let gradeMap := Ideal.AssociatedGraded.mapGradeLinear (affinePullbackRingMap i U)
    (affinePullbackConormalIdeal_le_comap i U) n
  let extendUnit := (ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
    (KernelIdeal.AssociatedGraded.gradeObj α n V)
  exact (ConcreteCategory.congr_hom
    (kernelPieceToSections_gradePiece i (i ⁻¹ᵁ (U : X.Opens)) n)
    (extendUnit (gradeMap x))).symm

set_option maxHeartbeats 4000000 in
/-- The affine grade comparison is the kernel-grade map followed by scalar extension and
the sheafification unit. -/
theorem affineGradeToSections_apply (i : Z ⟶ X) (U : X.affineOpens) (n : ℕ)
    (x : Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) n) :
    let α := RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom
    let V := Opposite.op (i ⁻¹ᵁ (U : X.Opens))
    affineGradeToSections i U n x =
      (moduleSheafificationUnitToVal Z.sheaf
        (KernelIdeal.AssociatedGraded.presheaf.{u,u} α n)).app V
      ((ModuleCat.extendRestrictScalarsAdj (α.hom.app V).hom).unit.app
        (KernelIdeal.AssociatedGraded.gradeObj α n V)
        (Ideal.AssociatedGraded.mapGradeLinear (affinePullbackRingMap i U)
          (affinePullbackConormalIdeal_le_comap i U) n x)) := rfl

set_option maxHeartbeats 4000000 in
/-- The affine grade comparison preserves the degree-zero unit. -/
theorem affineGradeToSections_one (i : Z ⟶ X) (U : X.affineOpens) :
    affineGradeToSections i U 0
      (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade
        (immersionAffineConormalIdeal i (U : X.Opens)))⟩ : _) =
      (Scheme.ConormalAlgebra i).one (Opposite.op (i ⁻¹ᵁ (U : X.Opens))) := by
  let α := RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom
  let v := Opposite.op (i ⁻¹ᵁ (U : X.Opens))
  let J := KernelIdeal.sectionIdeal α v
  have h : Ideal.AssociatedGraded.mapGradeLinear (affinePullbackRingMap i U)
      (affinePullbackConormalIdeal_le_comap i U) 0
      (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade
        (immersionAffineConormalIdeal i (U : X.Opens)))⟩ : _) =
      (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade J)⟩ : _) := by
    apply Subtype.ext
    exact map_one (Ideal.AssociatedGraded.map.{u,u} (affinePullbackRingMap i U)
      (affinePullbackConormalIdeal_le_comap i U))
  change (moduleSheafificationUnitToVal Z.sheaf
    (KernelIdeal.AssociatedGraded.presheaf.{u,u} α 0)).app v
    ((ModuleCat.extendRestrictScalarsAdj (α.hom.app v).hom).unit.app
      (KernelIdeal.AssociatedGraded.gradeObj α 0 v)
      (Ideal.AssociatedGraded.mapGradeLinear (affinePullbackRingMap i U)
        (affinePullbackConormalIdeal_le_comap i U) 0
        (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade
          (immersionAffineConormalIdeal i (U : X.Opens)))⟩ : _))) = _
  rw [h]
  exact kernelGradeToSections_one_aux Z α v

set_option maxHeartbeats 4000000 in
/-- The affine grade comparison preserves homogeneous multiplication. -/
theorem affineGradeToSections_mul (i : Z ⟶ X) (U : X.affineOpens) (n m : ℕ)
    (x : Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) n)
    (y : Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) m) :
    affineGradeToSections i U (n + m)
      ⟨(x : immersionAffineConormalAlgebra i (U : X.Opens)) * y,
        SetLike.mul_mem_graded x.2 y.2⟩ =
      (Scheme.ConormalAlgebra i).mul (Opposite.op (i ⁻¹ᵁ (U : X.Opens))) n m
        (affineGradeToSections i U n x) (affineGradeToSections i U m y) := by
  simp only [affineGradeToSections_apply, AlgebraicGeometry.Scheme.Hom.Conormal.mapGradeLinear_mul_aux]
  exact kernelGradeToSections_mul_aux _ _ _ _ _ _

/-- On an affine closed chart, the canonical degreewise map identifies the associated graded
piece with the sections of the conormal algebra. -/
theorem affineGradeToSections_bijective (i : Z ⟶ X) (U : X.affineOpens)
    (hU : IsAffineChart i U) (n : ℕ) :
    Function.Bijective (affineGradeToSections i U n) := sorry

/-- The specified additive comparison as a morphism of additive commutative groups. -/
def affineGradeToSectionsHom (i : Z ⟶ X) (U : X.affineOpens) (n : ℕ) :
    AddCommGrpCat.of (Ideal.AssociatedGraded.grade
      (immersionAffineConormalIdeal i (U : X.Opens)) n) ⟶
    AddCommGrpCat.of (((Scheme.ConormalAlgebra i).obj n).val.obj
      (Opposite.op (i ⁻¹ᵁ (U : X.Opens)))) :=
  AddCommGrpCat.ofHom (affineGradeToSections i U n)

/-- Invertibility of the specified morphism, with both affine-chart hypotheses explicit. -/
theorem affineGradeToSectionsHom_isIso (i : Z ⟶ X) (U : X.affineOpens)
    (hU : IsAffineChart i U) (n : ℕ) :
    IsIso (affineGradeToSectionsHom i U n) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (affineGradeToSections_bijective i U hU n)

/-- The affine-chart comparison with the unique inverse of its specified forward map.
The certificate is `affineGradeToSections_bijective`; no arbitrary isomorphism is supplied. -/
noncomputable def affineGradeSectionsIso (i : Z ⟶ X) (U : X.affineOpens)
    (hU : IsAffineChart i U) (n : ℕ) :
    AddCommGrpCat.of (Ideal.AssociatedGraded.grade
      (immersionAffineConormalIdeal i (U : X.Opens)) n) ≅
    AddCommGrpCat.of (((Scheme.ConormalAlgebra i).obj n).val.obj
      (Opposite.op (i ⁻¹ᵁ (U : X.Opens)))) := by
  letI := affineGradeToSectionsHom_isIso i U hU n
  exact asIso (affineGradeToSectionsHom i U n)

@[simp] theorem affineGradeSectionsIso_hom (i : Z ⟶ X) (U : X.affineOpens)
    (hU : IsAffineChart i U) (n : ℕ) :
    (affineGradeSectionsIso i U hU n).hom = affineGradeToSectionsHom i U n := rfl

/-- The homogeneous inclusion into the existing total conormal algebra, evaluated on an open. -/
def totalGradeInclusion (i : Z ⟶ X) [IsImmersion i] (n : ℕ) (V : Z.Opens) :
    ((Scheme.ConormalAlgebra i).obj n).val.obj (Opposite.op V) →+
      (total i).obj.right.obj.obj (Opposite.op V) :=
  (((CategoryTheory.Limits.Sigma.ι (Scheme.ConormalAlgebra i).toGradedObject n ≫
    (totalUnderlyingModuleIso i).hom).val.app (Opposite.op V)).hom).toAddMonoidHom

set_option maxHeartbeats 4000000 in
/-- The degree-zero unit maps to the unit of the actual total conormal algebra. -/
theorem totalGradeInclusion_one (i : Z ⟶ X) [IsImmersion i] (V : Z.Opens) :
    totalGradeInclusion i 0 V ((Scheme.ConormalAlgebra i).one (Opposite.op V)) =
      (1 : (total i).obj.right.obj.obj (Opposite.op V)) := by
  let A := Scheme.ConormalAlgebra i
  let s : (A 0).val.sections :=
    PresheafOfModules.sectionsMk (fun U => A.one U) (fun {_ _} f => A.map_one f)
  let one0 : unitModule (Opens.grothendieckTopology Z) Z.sheaf ⟶ A 0 :=
    (A 0).unitHomEquiv.symm s
  let one : 𝟙_ (ringedSiteModuleCategory (Opens.grothendieckTopology Z) Z.sheaf) ⟶ A 0 := (unitIsoTensorUnit (J := Opens.grothendieckTopology Z) (𝒪 := Z.sheaf)).inv ≫ one0
  let F := GradedObject.Total.functor (I := ℕ) (C := ringedSiteModuleCategory (Opens.grothendieckTopology Z) Z.sheaf)
  letI : F.LaxMonoidal :=
    (GradedObject.Total.monoidal
      (C := ringedSiteModuleCategory (Opens.grothendieckTopology Z) Z.sheaf)).toLaxMonoidal
  let g := GradedObject.Monoidal.oneHom A.toGradedObject one
  have he : Functor.LaxMonoidal.ε F ≫ F.map g =
      one ≫ Sigma.ι A.toGradedObject 0 := by
    change (GradedObject.Total.unitIso (I := ℕ) (C := ringedSiteModuleCategory (Opens.grothendieckTopology Z) Z.sheaf)).hom ≫
      CategoryTheory.Limits.Sigma.map g = _
    rw [GradedObject.Total.unitIso_hom, Category.assoc, Sigma.ι_map]
    dsimp only [g]
    rw (config := { transparency := .all }) [GradedObject.Monoidal.oneHom_zero, Category.assoc,
      Iso.inv_hom_id_assoc]
  have hs : (one0.val.app (Opposite.op V)) (1 : Z.presheaf.obj (Opposite.op V)) = A.one (Opposite.op V) := by
    exact congrArg (fun t => t.val (Opposite.op V))
      ((A 0).unitHomEquiv.apply_symm_apply s)
  change (((Sigma.ι A.toGradedObject 0).val.app
      (Opposite.op V)).hom (A.one (Opposite.op V))) =
    (((Functor.LaxMonoidal.ε F ≫ F.map g).val.app (Opposite.op V)).hom
      (((unitIsoTensorUnit (J := Opens.grothendieckTopology Z) (𝒪 := Z.sheaf)).hom.val.app (Opposite.op V)).hom
        (1 : Z.presheaf.obj (Opposite.op V))))
  rw [he]
  have hu := congrArg (fun f => (f.val.app (Opposite.op V)).hom
    (1 : Z.presheaf.obj (Opposite.op V)))
      (unitIsoTensorUnit (J := Opens.grothendieckTopology Z)
        (𝒪 := Z.sheaf)).hom_inv_id
  change (unitIsoTensorUnit (J := Opens.grothendieckTopology Z) (𝒪 := Z.sheaf)).inv.val.app
    (Opposite.op V) ((unitIsoTensorUnit (J := Opens.grothendieckTopology Z) (𝒪 := Z.sheaf)).hom.val.app
      (Opposite.op V) (1 : Z.presheaf.obj (Opposite.op V))) =
    (1 : Z.presheaf.obj (Opposite.op V)) at hu
  change _ = (Sigma.ι A.toGradedObject 0).val.app (Opposite.op V)
    (one0.val.app (Opposite.op V)
      ((unitIsoTensorUnit (J := Opens.grothendieckTopology Z) (𝒪 := Z.sheaf)).inv.val.app (Opposite.op V)
        ((unitIsoTensorUnit (J := Opens.grothendieckTopology Z) (𝒪 := Z.sheaf)).hom.val.app (Opposite.op V)
          (1 : Z.presheaf.obj (Opposite.op V)))))
  rw (config := { transparency := .all }) [hu, hs]

set_option maxHeartbeats 4000000 in
/-- Homogeneous inclusions into the actual total conormal algebra preserve the graded product. -/
theorem totalGradeInclusion_mul (i : Z ⟶ X) [IsImmersion i] (V : Z.Opens) (n m : ℕ)
    (x : ((Scheme.ConormalAlgebra i).obj n).val.obj (Opposite.op V))
    (y : ((Scheme.ConormalAlgebra i).obj m).val.obj (Opposite.op V)) :
    totalGradeInclusion i (n + m) V
        ((Scheme.ConormalAlgebra i).mul (Opposite.op V) n m x y) =
      totalGradeInclusion i n V x * totalGradeInclusion i m V y := by
  let A := Scheme.ConormalAlgebra i
  let F := GradedObject.Total.functor (I := ℕ) (C := ringedSiteModuleCategory (Opens.grothendieckTopology Z) Z.sheaf)
  letI : F.LaxMonoidal :=
    (GradedObject.Total.monoidal
      (C := ringedSiteModuleCategory (Opens.grothendieckTopology Z) Z.sheaf)).toLaxMonoidal
  let g := GradedObject.Monoidal.mulHom A.toGradedObject
    (GradedAlgebraSheaf.mulHom A)
  have he : tensorHom (Sigma.ι A.toGradedObject n) (Sigma.ι A.toGradedObject m) ≫
      Functor.LaxMonoidal.μ F _ _ ≫ F.map g =
      GradedAlgebraSheaf.mulHom A n m ≫ Sigma.ι A.toGradedObject (n + m) := by
    change tensorHom (Sigma.ι A.toGradedObject n) (Sigma.ι A.toGradedObject m) ≫
      (GradedObject.Total.tensorIso A.toGradedObject A.toGradedObject).hom ≫
      CategoryTheory.Limits.Sigma.map g = _
    rw [← Category.assoc, GradedObject.Total.ι_tensorIso_hom, Category.assoc,
      Sigma.ι_map, ← Category.assoc, GradedObject.Monoidal.ι_mulHom_add]
  have ht := tensorSection_naturality Z.sheaf
    (Sigma.ι A.toGradedObject n) (Sigma.ι A.toGradedObject m)
    (Opposite.op V) x y
  have hx := congrArg (fun f => (f.val.app (Opposite.op V)).hom
    (tensorSection Z.sheaf (Opposite.op V) x y)) he
  change (((Sigma.ι A.toGradedObject (n + m)).val.app (Opposite.op V)).hom
      (A.mul (Opposite.op V) n m x y)) =
    (((Functor.LaxMonoidal.μ F _ _ ≫ F.map g).val.app (Opposite.op V)).hom
      (tensorSection Z.sheaf (Opposite.op V)
        (((Sigma.ι A.toGradedObject n).val.app
          (Opposite.op V)).hom x)
        (((Sigma.ι A.toGradedObject m).val.app
          (Opposite.op V)).hom y)))
  rw [← ht]
  have hx' :
      ((Sigma.ι A.toGradedObject (n + m)).val.app (Opposite.op V)).hom
        (((GradedAlgebraSheaf.mulHom A n m).val.app (Opposite.op V)).hom
          (tensorSection Z.sheaf (Opposite.op V) x y)) =
      ((Functor.LaxMonoidal.μ F _ _ ≫ F.map g).val.app (Opposite.op V)).hom
        (((tensorHom (Sigma.ι A.toGradedObject n)
          (Sigma.ι A.toGradedObject m)).val.app (Opposite.op V)).hom
          (tensorSection Z.sheaf (Opposite.op V) x y)) := hx.symm
  have hm := GradedAlgebraSheaf.mulHom_tensorSection.{u,u,u} A n m (Opposite.op V) x y
  exact (congrArg (fun z =>
    ((Sigma.ι A.toGradedObject (n + m)).val.app (Opposite.op V)).hom z) hm).symm.trans hx'

set_option maxHeartbeats 4000000 in
/-- Homogeneous inclusions into the total conormal algebra commute with open restriction. -/
theorem totalGradeInclusion_restriction (i : Z ⟶ X) [IsImmersion i] (n : ℕ) {U V : Z.Opens} (h : U ≤ V)
    (x : ((Scheme.ConormalAlgebra i).obj n).val.obj (Opposite.op V)) :
    (total i).obj.right.obj.map (homOfLE h).op (totalGradeInclusion i n V x) =
      totalGradeInclusion i n U
        (((Scheme.ConormalAlgebra i).obj n).val.map (homOfLE h).op x) := by
  exact (PresheafOfModules.naturality_apply
    ((CategoryTheory.Limits.Sigma.ι (Scheme.ConormalAlgebra i).toGradedObject n ≫
      (totalUnderlyingModuleIso i).hom).val) (homOfLE h).op x).symm

/-- The affine degreewise comparison followed by the actual homogeneous inclusion. -/
def affineTotalComponentToSections (i : Z ⟶ X) [IsImmersion i]
    (U : X.affineOpens) (n : ℕ) :
    Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) n →+
      (total i).obj.right.obj.obj (Opposite.op (i ⁻¹ᵁ (U : X.Opens))) :=
  (totalGradeInclusion i n (i ⁻¹ᵁ (U : X.Opens))).comp (affineGradeToSections i U n)

/-- Sum the actual degreewise maps using the canonical quotient-Rees decomposition.
No inverse of the affine degreewise comparison is used. -/
def affineTotalToSectionsAdd (i : Z ⟶ X) [IsImmersion i] (U : X.affineOpens) :
    immersionAffineConormalAlgebra i (U : X.Opens) →+
      (total i).obj.right.obj.obj (Opposite.op (i ⁻¹ᵁ (U : X.Opens))) :=
  (DirectSum.toAddMonoid (affineTotalComponentToSections i U)).comp
    (DirectSum.decomposeAddEquiv
      (Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)))).toAddMonoidHom

set_option maxHeartbeats 4000000 in
/-- The additive total comparison computes on a homogeneous class by its degreewise component. -/
theorem affineTotalToSectionsAdd_homogeneous (i : Z ⟶ X) [IsImmersion i] (U : X.affineOpens)
    (n : ℕ) (x : Ideal.AssociatedGraded.grade
      (immersionAffineConormalIdeal i (U : X.Opens)) n) :
    affineTotalToSectionsAdd i U x = affineTotalComponentToSections i U n x := by
  change DirectSum.toAddMonoid (affineTotalComponentToSections i U)
    (DirectSum.decompose
      (Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens))) x.1) = _
  rw [DirectSum.decompose_of_mem _ x.2, DirectSum.toAddMonoid_of]

set_option maxHeartbeats 4000000 in
/-- The specified homogeneous components multiply in the actual total conormal algebra.
This follows from the degreewise comparison and coproduct multiplication, before bundling
the total comparison as a ring homomorphism. -/
theorem affineTotalComponentToSections_mul (i : Z ⟶ X) [IsImmersion i] (U : X.affineOpens) (n m : ℕ)
    (x : Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) n)
    (y : Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) m) :
    affineTotalComponentToSections i U (n + m)
      ⟨(x : immersionAffineConormalAlgebra i (U : X.Opens)) * y,
        SetLike.mul_mem_graded x.2 y.2⟩ =
      affineTotalComponentToSections i U n x * affineTotalComponentToSections i U m y := by
  change totalGradeInclusion i (n + m) (i ⁻¹ᵁ (U : X.Opens))
    (affineGradeToSections i U (n + m) _) = _
  rw [affineGradeToSections_mul]
  exact totalGradeInclusion_mul i _ n m _ _

set_option maxHeartbeats 4000000 in
/-- The summed affine comparison preserves the unit. -/
theorem affineTotalToSectionsAdd_one (i : Z ⟶ X) [IsImmersion i] (U : X.affineOpens) :
    affineTotalToSectionsAdd i U 1 = 1 := by
  have h := affineTotalToSectionsAdd_homogeneous i U 0
    (⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade
      (immersionAffineConormalIdeal i (U : X.Opens)))⟩ : _)
  rw [h]
  change totalGradeInclusion i 0 (i ⁻¹ᵁ (U : X.Opens))
    (affineGradeToSections i U 0 _) = _
  rw [affineGradeToSections_one]
  exact totalGradeInclusion_one i _

set_option maxHeartbeats 4000000 in
/-- The summed affine comparison preserves multiplication. -/
theorem affineTotalToSectionsAdd_mul (i : Z ⟶ X) [IsImmersion i] (U : X.affineOpens)
    (a b : immersionAffineConormalAlgebra i (U : X.Opens)) :
    affineTotalToSectionsAdd i U (a * b) =
      affineTotalToSectionsAdd i U a * affineTotalToSectionsAdd i U b := by
  refine DirectSum.Decomposition.inductionOn
    (Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)))
    (motive := fun a => ∀ b, affineTotalToSectionsAdd i U (a * b) =
      affineTotalToSectionsAdd i U a * affineTotalToSectionsAdd i U b) ?_ ?_ ?_ a b
  · intro b
    simp only [zero_mul, map_zero]
  · intro n x b
    refine DirectSum.Decomposition.inductionOn
      (Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)))
      (motive := fun b => affineTotalToSectionsAdd i U (x.1 * b) =
        affineTotalToSectionsAdd i U x.1 * affineTotalToSectionsAdd i U b) ?_ ?_ ?_ b
    · simp only [mul_zero, map_zero]
    · intro m y
      change affineTotalToSectionsAdd i U
        ((⟨x.1 * y.1, SetLike.mul_mem_graded x.2 y.2⟩ :
          Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) (n + m)) :
          immersionAffineConormalAlgebra i (U : X.Opens)) = _
      rw [affineTotalToSectionsAdd_homogeneous, affineTotalToSectionsAdd_homogeneous, affineTotalToSectionsAdd_homogeneous]
      exact affineTotalComponentToSections_mul i U n m x y
    · intro b c hb hc
      simp only [mul_add, map_add, hb, hc]
  · intro a c ha hc b
    simp only [add_mul, map_add, ha b, hc b]

/-- The canonical affine comparison into sections of the actual total conormal algebra. -/
def affineTotalToSections (i : Z ⟶ X) [IsImmersion i] (U : X.affineOpens) :
    immersionAffineConormalAlgebra i (U : X.Opens) →+*
      (total i).obj.right.obj.obj (Opposite.op (i ⁻¹ᵁ (U : X.Opens))) :=
  { affineTotalToSectionsAdd i U with
    map_one' := affineTotalToSectionsAdd_one i U
    map_mul' := affineTotalToSectionsAdd_mul i U }

/-- The total affine map computes on every homogeneous class by the specified degreewise map. -/
theorem affineTotalToSections_homogeneous (i : Z ⟶ X) [IsImmersion i]
    (U : X.affineOpens) (n : ℕ)
    (x : Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) n) :
    affineTotalToSections i U x = affineTotalComponentToSections i U n x := by
  change DirectSum.toAddMonoid (affineTotalComponentToSections i U)
    (DirectSum.decompose
      (Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens))) x.1) = _
  rw [DirectSum.decompose_of_mem _ x.2, DirectSum.toAddMonoid_of]

/-- Restriction carries the kernel ideal into the kernel ideal on a smaller affine open. -/
theorem affineConormalIdeal_restriction (i : Z ⟶ X) {U V : X.affineOpens} (h : U ≤ V) :
    immersionAffineConormalIdeal i (V : X.Opens) ≤
      Ideal.comap (X.presheaf.map (homOfLE h).op).hom
        (immersionAffineConormalIdeal i (U : X.Opens)) := by
  intro r hr
  change (i.app (U : X.Opens)) ((X.presheaf.map (homOfLE h).op) r) = 0
  have hn := congrArg (fun f => f r) (i.naturality (homOfLE h).op)
  change (i.app (V : X.Opens)) r = 0 at hr
  simpa only [CommRingCat.comp_apply, hr, map_zero] using hn

set_option maxHeartbeats 4000000 in
/-- The pullback-unit ring map commutes with restriction to a smaller affine open. -/
theorem affinePullbackRingMap_naturality (i : Z ⟶ X) {U V : X.affineOpens} (h : U ≤ V) :
    let A : Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u} :=
    (TopCat.Sheaf.pullback CommRingCat.{u} i.toShHom.hom.base).obj X.sheaf
    let f := (homOfLE (show i ⁻¹ᵁ (U : X.Opens) ≤ i ⁻¹ᵁ (V : X.Opens) from
      fun _ hx => h hx)).op
    (A.obj.map f).hom.comp (affinePullbackRingMap i V) =
      (affinePullbackRingMap i U).comp (X.presheaf.map (show Opposite.op (V : X.Opens) ⟶ Opposite.op (U : X.Opens) from (homOfLE h).op)).hom := by
  exact (congrArg CommRingCat.Hom.hom
    (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} i.base).unit.app
      X.sheaf).hom.naturality (show Opposite.op (V : X.Opens) ⟶ Opposite.op (U : X.Opens) from (homOfLE h).op))).symm

set_option maxHeartbeats 4000000 in
/-- The affine grade comparison commutes with restriction to a smaller affine open. -/
theorem affineGradeToSections_restriction (i : Z ⟶ X) {U V : X.affineOpens} (h : U ≤ V)
    (n : ℕ) (x : Ideal.AssociatedGraded.grade
      (immersionAffineConormalIdeal i (V : X.Opens)) n) :
    let f := (homOfLE (show i ⁻¹ᵁ (U : X.Opens) ≤ i ⁻¹ᵁ (V : X.Opens) from
      fun _ hx => h hx)).op
    ((Scheme.ConormalAlgebra i).obj n).val.map f (affineGradeToSections i V n x) =
      affineGradeToSections i U n
        (Ideal.AssociatedGraded.mapGradeLinear (X.presheaf.map (show Opposite.op (V : X.Opens) ⟶ Opposite.op (U : X.Opens) from (homOfLE h).op)).hom
          (affineConormalIdeal_restriction i h) n x) := by
  let α := RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom
  let A : Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u} :=
    (TopCat.Sheaf.pullback CommRingCat.{u} i.toShHom.hom.base).obj X.sheaf
  let u := Opposite.op (i ⁻¹ᵁ (U : X.Opens))
  let v := Opposite.op (i ⁻¹ᵁ (V : X.Opens))
  let f : v ⟶ u := (homOfLE (show i ⁻¹ᵁ (U : X.Opens) ≤ i ⁻¹ᵁ (V : X.Opens) from
    fun _ hx => h hx)).op
  let P := KernelIdeal.AssociatedGraded.presheaf.{u, u} α n
  let η := moduleSheafificationUnitToVal Z.sheaf P
  let eU := (ModuleCat.extendRestrictScalarsAdj (α.hom.app u).hom).unit.app
    (KernelIdeal.AssociatedGraded.gradeObj α n u)
  let eV := (ModuleCat.extendRestrictScalarsAdj (α.hom.app v).hom).unit.app
    (KernelIdeal.AssociatedGraded.gradeObj α n v)
  let gV := Ideal.AssociatedGraded.mapGradeLinear (affinePullbackRingMap i V)
    (affinePullbackConormalIdeal_le_comap i V) n
  let gU := Ideal.AssociatedGraded.mapGradeLinear (affinePullbackRingMap i U)
    (affinePullbackConormalIdeal_le_comap i U) n
  let g := Ideal.AssociatedGraded.mapGradeLinear (X.presheaf.map (show Opposite.op (V : X.Opens) ⟶ Opposite.op (U : X.Opens) from (homOfLE h).op)).hom
    (affineConormalIdeal_restriction i h) n
  change ((Scheme.ConormalAlgebra i).obj n).val.map f (η.app v (eV (gV x))) =
    η.app u (eU (gU (g x)))
  rw (config := { transparency := .all }) [← PresheafOfModules.naturality_apply η f,
    kernelGradeToSections_restrict_aux α f n (gV x)]
  apply congrArg (fun y => η.app u (eU y))
  apply Subtype.ext
  change
    ((Ideal.AssociatedGraded.map.{u,u} (A.obj.map f).hom
      (KernelIdeal.AssociatedGraded.sectionIdeal_le_comap.{u,u,u} α f)).comp
        (Ideal.AssociatedGraded.map.{u,u} (affinePullbackRingMap i V)
          (affinePullbackConormalIdeal_le_comap i V))) x.1 =
    ((Ideal.AssociatedGraded.map.{u,u} (affinePullbackRingMap i U)
      (affinePullbackConormalIdeal_le_comap i U)).comp
        (Ideal.AssociatedGraded.map.{u,u}
          (X.presheaf.map (show Opposite.op (V : X.Opens) ⟶ Opposite.op (U : X.Opens)
            from (homOfLE h).op)).hom (affineConormalIdeal_restriction i h))) x.1
  rw (config := { transparency := .all })
    [Ideal.AssociatedGraded.map_comp, Ideal.AssociatedGraded.map_comp]
  apply congrArg (fun k : Ideal.AssociatedGraded.ring
      (immersionAffineConormalIdeal i (V : X.Opens)) →+*
      Ideal.AssociatedGraded.ring (KernelIdeal.sectionIdeal α u) => k x.1)
  apply Scheme.Hom.Conormal.associatedGraded_map_congr_aux
  exact affinePullbackRingMap_naturality i h

set_option maxHeartbeats 4000000 in
/-- The total affine comparison commutes with coefficient restriction on any affine overlap. -/
theorem affineTotalToSections_restriction (i : Z ⟶ X) [IsImmersion i]
    {U V : X.affineOpens} (h : U ≤ V) :
    ((total i).obj.right.obj.map
        (homOfLE (show i ⁻¹ᵁ (U : X.Opens) ≤ i ⁻¹ᵁ (V : X.Opens) from
          fun _ hx => h hx)).op).hom.comp (affineTotalToSections i V) =
      (affineTotalToSections i U).comp
        (Ideal.AssociatedGraded.map (X.presheaf.map (homOfLE h).op).hom
          (affineConormalIdeal_restriction i h)) := by
  ext a
  refine DirectSum.Decomposition.inductionOn
    (Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (V : X.Opens)))
    (motive := fun a =>
      ((total i).obj.right.obj.map
        (homOfLE (show i ⁻¹ᵁ (U : X.Opens) ≤ i ⁻¹ᵁ (V : X.Opens) from
          fun _ hx => h hx)).op) (affineTotalToSections i V a) =
      affineTotalToSections i U
        (Ideal.AssociatedGraded.map.{u,u} (X.presheaf.map (homOfLE h).op).hom
          (affineConormalIdeal_restriction i h) a)) ?_ ?_ ?_ a
  · simp only [map_zero]
  · intro n x
    let y := Ideal.AssociatedGraded.mapGradeLinear
      (X.presheaf.map (show Opposite.op (V : X.Opens) ⟶ Opposite.op (U : X.Opens)
        from (homOfLE h).op)).hom (affineConormalIdeal_restriction i h) n x
    change _ = affineTotalToSections i U y.1
    rw [affineTotalToSections_homogeneous, affineTotalToSections_homogeneous]
    change _ = totalGradeInclusion i n (i ⁻¹ᵁ (U : X.Opens))
      (affineGradeToSections i U n y)
    exact (totalGradeInclusion_restriction i n
      (show i ⁻¹ᵁ (U : X.Opens) ≤ i ⁻¹ᵁ (V : X.Opens) from fun _ hx => h hx)
      (affineGradeToSections i V n x)).trans
      (congrArg (totalGradeInclusion i n (i ⁻¹ᵁ (U : X.Opens)))
        (affineGradeToSections_restriction i h n x))
  · intro a b ha hb
    simp only [map_add, ha, hb]

end Scheme.ConormalAlgebra

end AlgebraicGeometry
