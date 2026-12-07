module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-!
# Pullback of graded algebra sheaves on schemes

The strong-monoidal pullback of module sheaves transports the unit and multiplication of a
graded algebra sheaf degreewise.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.Scheme.Modules.GradedAlgebra

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable {ι : Type} [AddMonoid ι] (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf ι)

/-- The existing canonical pullback owner, supplied with proved presheaf
comparison certificates on the small category of scheme opens. No new monoidal
structure is chosen: this value is definitionally the original canonical one. -/
@[implicit_reducible]
noncomputable def pullbackMonoidalCertified :
    (Scheme.Modules.pullback f).Monoidal := by
  let g := f.toLRSHom.toShHom
  let F := TopologicalSpace.Opens.map g.hom.base
  let b := RingedSpace.Hom.commRingSheafPushforwardMap g
  let m : RingedSpace.Hom.presheafCore g :=
    PresheafOfModules.Pullback.pullbackCoreMonoidalOfLocallySmall F b.hom
  exact (RingedSpace.Hom.pullbackCoreMonoidalOf g m).toMonoidal

/-- Replacing a comparison certificate preserves the canonical monoidal data
by proof irrelevance. The certified data do not use this equality for transport. -/
theorem pullbackMonoidalCertified_eq :
    pullbackMonoidalCertified f = Scheme.Modules.pullbackMonoidal f := rfl

-- All proof and data declarations below use the same canonical structure with proved certificates.
attribute [local instance] pullbackMonoidalCertified

/-- The unit section in degree zero of the pullback of a graded algebra sheaf. -/
noncomputable def pullbackOne (U : (X.Opens)ᵒᵖ) :
    ((Scheme.Modules.pullback f).obj (𝒜 0)).val.obj U :=
  (((Scheme.Modules.pullback f).obj (𝒜 0)).unitHomEquiv
    ((RingedSpace.unitIsoTensorUnit X.toRingedSpace).hom ≫
      (@Functor.Monoidal.εIso _ _ _ _ _ _ (Scheme.Modules.pullback f)
        (pullbackMonoidalCertified f)).hom ≫
      (Scheme.Modules.pullback f).map
        (RingedSpace.unitIsoTensorUnit Y.toRingedSpace).inv ≫
      (Scheme.Modules.pullback f).map
        ((𝒜 0).unitHomEquiv.symm
          ((𝒜 0).val.sectionsMk 𝒜.one (fun _ _ g ↦ 𝒜.map_one g))))).1 U

/-- The multiplication morphism between two degrees of the pulled-back graded algebra. -/
noncomputable def pullbackMulHom (n m : ι) :
    (Scheme.Modules.pullback f).obj (𝒜 n) ⊗
        (Scheme.Modules.pullback f).obj (𝒜 m) ⟶
      (Scheme.Modules.pullback f).obj (𝒜 (n + m)) :=
  @Functor.LaxMonoidal.μ _ _ _ _ _ _ (Scheme.Modules.pullback f)
      (pullbackMonoidalCertified f).toLaxMonoidal (𝒜 n) (𝒜 m) ≫
    (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.mulHom 𝒜 n m)

/-- Multiplication of local sections in the pullback of a graded algebra sheaf. -/
noncomputable def pullbackMul (U : (X.Opens)ᵒᵖ) (n m : ι) :
    ((Scheme.Modules.pullback f).obj (𝒜 n)).val.obj U →ₗ[X.sheaf.obj.obj U]
      ((Scheme.Modules.pullback f).obj (𝒜 m)).val.obj U →ₗ[X.sheaf.obj.obj U]
        ((Scheme.Modules.pullback f).obj (𝒜 (n + m))).val.obj U :=
  (tensorSectionLinear X.sheaf
      ((Scheme.Modules.pullback f).obj (𝒜 n))
      ((Scheme.Modules.pullback f).obj (𝒜 m)) U).compr₂
    (((pullbackMulHom f 𝒜 n m).val.app U).hom)

@[simp]
theorem pullbackMul_apply (U : (X.Opens)ᵒᵖ) (n m : ι)
    (a : ((Scheme.Modules.pullback f).obj (𝒜 n)).val.obj U)
    (b : ((Scheme.Modules.pullback f).obj (𝒜 m)).val.obj U) :
    pullbackMul f 𝒜 U n m a b =
      ((pullbackMulHom f 𝒜 n m).val.app U).hom
        (tensorSection X.sheaf U a b) :=
  rfl

/-- The pulled-back unit section commutes with restriction maps. -/
theorem pullback_one_map {U V : (X.Opens)ᵒᵖ} (g : U ⟶ V) :
    (((Scheme.Modules.pullback f).obj (𝒜 0)).val.map g).hom
        (pullbackOne f 𝒜 U) =
      pullbackOne f 𝒜 V := by
  unfold pullbackOne
  exact PresheafOfModules.sections_property _ g

/-- Multiplication of pulled-back homogeneous sections commutes with restriction maps. -/
theorem pullback_mul_map {U V : (X.Opens)ᵒᵖ} (g : U ⟶ V) (n m : ι)
    (a : ((Scheme.Modules.pullback f).obj (𝒜 n)).val.obj U)
    (b : ((Scheme.Modules.pullback f).obj (𝒜 m)).val.obj U) :
    (((Scheme.Modules.pullback f).obj (𝒜 (n + m))).val.map g).hom
        (pullbackMul f 𝒜 U n m a b) =
      pullbackMul f 𝒜 V n m
        ((((Scheme.Modules.pullback f).obj (𝒜 n)).val.map g).hom a)
        ((((Scheme.Modules.pullback f).obj (𝒜 m)).val.map g).hom b) := by
  simp only [pullbackMul_apply]
  rw (config := { transparency := .all }) [← PresheafOfModules.naturality_apply, tensorSection_map.{u, u, u} X.sheaf]

/-- Reindexing after pullback preserves the underlying homogeneous section. -/
theorem pullback_degreeCast_heq {p q : ι} (hpq : p = q) (U : (X.Opens)ᵒᵖ)
    (x : ((Scheme.Modules.pullback f).obj (𝒜 p)).val.obj U) :
    HEq (((Scheme.Modules.pullback f).map (eqToHom (congrArg 𝒜.obj hpq))).val.app U x) x := by
  cases hpq
  rw (config := { transparency := .all }) [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- The canonical tensor pullback uses the lax tensorator of the monoidal owner. -/
theorem pullbackMulHom_eq_μ (i j : ι) :
    pullbackMulHom f 𝒜 i j =
      Functor.LaxMonoidal.μ (Scheme.Modules.pullback f) (𝒜 i) (𝒜 j) ≫
        (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.mulHom 𝒜 i j) := rfl

/-- The associativity square transported by the canonical monoidal pullback. -/
theorem pullbackMulHom_assoc (i j k : ι) :
    (pullbackMulHom f 𝒜 i j ▷ (Scheme.Modules.pullback f).obj (𝒜 k)) ≫
        pullbackMulHom f 𝒜 (i + j) k ≫
        (Scheme.Modules.pullback f).map
          (eqToHom (congrArg 𝒜.obj (add_assoc i j k))) =
      (α_ ((Scheme.Modules.pullback f).obj (𝒜 i))
        ((Scheme.Modules.pullback f).obj (𝒜 j))
        ((Scheme.Modules.pullback f).obj (𝒜 k))).hom ≫
        (Scheme.Modules.pullback f).obj (𝒜 i) ◁ pullbackMulHom f 𝒜 j k ≫
        pullbackMulHom f 𝒜 i (j + k) := by
  simpa only [pullbackMulHom_eq_μ] using
    (GradedAlgebraSheaf.map_mulHom_assoc (Scheme.Modules.pullback f)
      (hF := (pullbackMonoidalCertified f).toLaxMonoidal) 𝒜 i j k)

/-- Multiplication in the pulled-back graded algebra is associative. -/
theorem pullback_mul_assoc (U : (X.Opens)ᵒᵖ) (i j k : ι)
    (a : ((Scheme.Modules.pullback f).obj (𝒜 i)).val.obj U)
    (b : ((Scheme.Modules.pullback f).obj (𝒜 j)).val.obj U)
    (c : ((Scheme.Modules.pullback f).obj (𝒜 k)).val.obj U) :
    HEq
      (pullbackMul f 𝒜 U (i + j) k (pullbackMul f 𝒜 U i j a b) c)
      (pullbackMul f 𝒜 U i (j + k) a (pullbackMul f 𝒜 U j k b c)) := by
  have h := congrArg
    (fun φ ↦ φ.val.app U
      (tensorSection X.sheaf U (tensorSection X.sheaf U a b) c))
    (pullbackMulHom_assoc f 𝒜 i j k)
  simp only [← tensorHom_id, ← id_tensorHom] at h
  change ((Scheme.Modules.pullback f).map
      (eqToHom (congrArg 𝒜.obj (add_assoc i j k)))).val.app U
      ((pullbackMulHom f 𝒜 (i + j) k).val.app U
        ((pullbackMulHom f 𝒜 i j ⊗ₘ 𝟙 _).val.app U
          (tensorSection X.sheaf U (tensorSection X.sheaf U a b) c))) =
    (pullbackMulHom f 𝒜 i (j + k)).val.app U
      ((𝟙 _ ⊗ₘ pullbackMulHom f 𝒜 j k).val.app U
        ((α_ ((Scheme.Modules.pullback f).obj (𝒜 i))
          ((Scheme.Modules.pullback f).obj (𝒜 j))
          ((Scheme.Modules.pullback f).obj (𝒜 k))).hom.val.app U
          (tensorSection X.sheaf U (tensorSection X.sheaf U a b) c))) at h
  have hl := tensorSection_naturality.{u, u, u} X.sheaf
    (pullbackMulHom f 𝒜 i j) (𝟙 ((Scheme.Modules.pullback f).obj (𝒜 k))) U
    (tensorSection X.sheaf U a b) c
  have ha := tensorSection_assoc.{u, u, u} X.sheaf U a b c
  have hr := tensorSection_naturality.{u, u, u} X.sheaf
    (𝟙 ((Scheme.Modules.pullback f).obj (𝒜 i))) (pullbackMulHom f 𝒜 j k) U a
    (tensorSection X.sheaf U b c)
  rw [hl, ha, hr] at h
  simp only [pullbackMul_apply]
  exact (pullback_degreeCast_heq f 𝒜 (add_assoc i j k) U _).symm.trans (heq_of_eq h)

/-- The section-level unit is the monoidal transport of the source unit morphism. -/
theorem pullbackOne_eq_unitHom (U : (X.Opens)ᵒᵖ) :
    pullbackOne f 𝒜 U =
      (Functor.LaxMonoidal.ε (Scheme.Modules.pullback f) ≫
        (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.unitHom 𝒜)).val.app U
        ((unitIsoTensorUnit (𝒪 := X.sheaf)).hom.val.app U (1 : X.sheaf.obj.obj U)) := by
  simp only [GradedAlgebraSheaf.unitHom, CategoryTheory.Functor.map_comp]
  rfl

/-- The left unit square transported by the canonical monoidal pullback. -/
theorem pullbackMulHom_left_unit (n : ι) :
    ((Functor.LaxMonoidal.ε (Scheme.Modules.pullback f) ≫
        (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.unitHom 𝒜)) ▷
        (Scheme.Modules.pullback f).obj (𝒜 n)) ≫
        pullbackMulHom f 𝒜 0 n ≫
        (Scheme.Modules.pullback f).map (eqToHom (congrArg 𝒜.obj (zero_add n))) =
      (λ_ ((Scheme.Modules.pullback f).obj (𝒜 n))).hom := by
  let F := Scheme.Modules.pullback f
  simp only [pullbackMulHom_eq_μ, comp_whiskerRight, Category.assoc]
  rw (config := { transparency := .all }) [Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp, ← F.map_comp,
    show (GradedAlgebraSheaf.unitHom 𝒜 ▷ 𝒜 n) ≫
        GradedAlgebraSheaf.mulHom 𝒜 0 n ≫
        eqToHom (congrArg 𝒜.obj (zero_add n)) = (λ_ (𝒜 n)).hom from
      by simpa only [tensorHom_id] using GradedAlgebraSheaf.unitHom_mulHom.{u, u, u} 𝒜 n,
    ← Functor.LaxMonoidal.left_unitality]

/-- The right unit square transported by the canonical monoidal pullback. -/
theorem pullbackMulHom_right_unit (n : ι) :
    ((Scheme.Modules.pullback f).obj (𝒜 n) ◁
      (Functor.LaxMonoidal.ε (Scheme.Modules.pullback f) ≫
        (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.unitHom 𝒜))) ≫
        pullbackMulHom f 𝒜 n 0 ≫
        (Scheme.Modules.pullback f).map (eqToHom (congrArg 𝒜.obj (add_zero n))) =
      (ρ_ ((Scheme.Modules.pullback f).obj (𝒜 n))).hom := by
  let F := Scheme.Modules.pullback f
  simp only [pullbackMulHom_eq_μ, whiskerLeft_comp, Category.assoc]
  rw (config := { transparency := .all }) [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp, ← F.map_comp,
    show (𝒜 n ◁ GradedAlgebraSheaf.unitHom 𝒜) ≫
        GradedAlgebraSheaf.mulHom 𝒜 n 0 ≫
        eqToHom (congrArg 𝒜.obj (add_zero n)) = (ρ_ (𝒜 n)).hom from
      by simpa only [id_tensorHom] using GradedAlgebraSheaf.mulHom_unitHom.{u, u, u} 𝒜 n,
    ← Functor.LaxMonoidal.right_unitality]

/-- The degree-zero unit of the pulled-back graded algebra is a left identity. -/
theorem pullback_one_mul (U : (X.Opens)ᵒᵖ) (n : ι)
    (a : ((Scheme.Modules.pullback f).obj (𝒜 n)).val.obj U) :
    HEq (pullbackMul f 𝒜 U 0 n (pullbackOne f 𝒜 U) a) a := by
  have h := congrArg (fun φ ↦ φ.val.app U
    (tensorSection X.sheaf U
      ((unitIsoTensorUnit (𝒪 := X.sheaf)).hom.val.app U (1 : X.sheaf.obj.obj U)) a))
    (pullbackMulHom_left_unit f 𝒜 n)
  simp only [← tensorHom_id] at h
  change ((Scheme.Modules.pullback f).map (eqToHom (congrArg 𝒜.obj (zero_add n)))).val.app U
    ((pullbackMulHom f 𝒜 0 n).val.app U
      (((Functor.LaxMonoidal.ε (Scheme.Modules.pullback f) ≫
          (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.unitHom 𝒜)) ⊗ₘ
        𝟙 ((Scheme.Modules.pullback f).obj (𝒜 n))).val.app U
          (tensorSection X.sheaf U _ a))) = _ at h
  have ht := tensorSection_naturality.{u, u, u} X.sheaf
    (Functor.LaxMonoidal.ε (Scheme.Modules.pullback f) ≫
      (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.unitHom 𝒜))
    (𝟙 ((Scheme.Modules.pullback f).obj (𝒜 n))) U
    ((unitIsoTensorUnit (𝒪 := X.sheaf)).hom.val.app U (1 : X.sheaf.obj.obj U)) a
  have hu := tensorSection_leftUnitor.{u, u, u} X.sheaf U (1 : X.sheaf.obj.obj U) a
  rw [ht] at h
  have h' := h.trans (hu.trans (one_smul (X.sheaf.obj.obj U) a))
  rw (config := { transparency := .all }) [← pullbackOne_eq_unitHom f 𝒜 U] at h' 
  rw (config := { transparency := .all }) [pullbackMul_apply]
  exact (pullback_degreeCast_heq f 𝒜 (zero_add n) U _).symm.trans (heq_of_eq h')

/-- The degree-zero unit of the pulled-back graded algebra is a right identity. -/
theorem pullback_mul_one (U : (X.Opens)ᵒᵖ) (n : ι)
    (a : ((Scheme.Modules.pullback f).obj (𝒜 n)).val.obj U) :
    HEq (pullbackMul f 𝒜 U n 0 a (pullbackOne f 𝒜 U)) a := by
  have h := congrArg (fun φ ↦ φ.val.app U
    (tensorSection X.sheaf U a
      ((unitIsoTensorUnit (𝒪 := X.sheaf)).hom.val.app U (1 : X.sheaf.obj.obj U))))
    (pullbackMulHom_right_unit f 𝒜 n)
  simp only [← id_tensorHom] at h
  change ((Scheme.Modules.pullback f).map (eqToHom (congrArg 𝒜.obj (add_zero n)))).val.app U
    ((pullbackMulHom f 𝒜 n 0).val.app U
      ((𝟙 ((Scheme.Modules.pullback f).obj (𝒜 n)) ⊗ₘ
        (Functor.LaxMonoidal.ε (Scheme.Modules.pullback f) ≫
          (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.unitHom 𝒜))).val.app U
            (tensorSection X.sheaf U a _))) = _ at h
  have ht := tensorSection_naturality.{u, u, u} X.sheaf
    (𝟙 ((Scheme.Modules.pullback f).obj (𝒜 n)))
    (Functor.LaxMonoidal.ε (Scheme.Modules.pullback f) ≫
      (Scheme.Modules.pullback f).map (GradedAlgebraSheaf.unitHom 𝒜)) U a
    ((unitIsoTensorUnit (𝒪 := X.sheaf)).hom.val.app U (1 : X.sheaf.obj.obj U))
  have hu := tensorSection_rightUnitor.{u, u, u} X.sheaf U a (1 : X.sheaf.obj.obj U)
  rw [ht] at h
  have h' := h.trans (hu.trans (one_smul (X.sheaf.obj.obj U) a))
  rw (config := { transparency := .all }) [← pullbackOne_eq_unitHom f 𝒜 U] at h' 
  rw (config := { transparency := .all }) [pullbackMul_apply]
  exact (pullback_degreeCast_heq f 𝒜 (add_zero n) U _).symm.trans (heq_of_eq h')

/-- Pullback of a graded algebra sheaf along a scheme morphism. -/
noncomputable def pullback : GradedAlgebraSheaf.{u, u} X.sheaf ι where
  obj n := (Scheme.Modules.pullback f).obj (𝒜 n)
  one := pullbackOne f 𝒜
  mul := pullbackMul f 𝒜
  map_one := pullback_one_map f 𝒜
  map_mul := pullback_mul_map f 𝒜
  mul_assoc := pullback_mul_assoc f 𝒜
  one_mul := pullback_one_mul f 𝒜
  mul_one := pullback_mul_one f 𝒜

/-- Pullback preserves the grading component by component. -/
@[simp] theorem pullback_obj (n : ι) :
    (pullback f 𝒜).obj n = (Scheme.Modules.pullback f).obj (𝒜 n) := rfl

/-- The multiplication of the bundled pullback is the specified tensor pullback. -/
theorem pullback_mul (U : (X.Opens)ᵒᵖ) (n m : ι) :
    (pullback f 𝒜).mul U n m = pullbackMul f 𝒜 U n m := rfl

end AlgebraicGeometry.Scheme.Modules.GradedAlgebra
