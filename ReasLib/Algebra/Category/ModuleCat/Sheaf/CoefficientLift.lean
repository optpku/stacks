module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import Mathlib.RingTheory.FreeRing
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-! # Coefficient lifting with unchanged module carriers -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ZeroObject

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

universe c v u z c₁ v₁

namespace SheafOfModules.CoefficientLift

/-- A ring element is the image of the generator of the free ring on one generator. -/
private def ringForgetIso :
    coyoneda.obj (op (RingCat.of (FreeRing PUnit.{u + 1}))) ≅
      CategoryTheory.forget RingCat.{u} :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso
    { toFun := fun f ↦ f.hom (FreeRing.of PUnit.unit)
      invFun := fun r ↦ RingCat.ofHom (FreeRing.lift (fun _ ↦ r))
      left_inv := fun f ↦ by
        apply RingCat.hom_ext
        apply FreeRing.hom_ext
        intro x
        cases x
        exact FreeRing.lift_of _ _
      right_inv := fun r ↦ FreeRing.lift_of _ _ })
    (fun f ↦ by ext g; rfl)

/-- The underlying set functor preserves limits of every specified size. -/
private instance ringForgetPreservesLimits :
    PreservesLimitsOfSize.{v, c} (CategoryTheory.forget RingCat.{u}) :=
  preservesLimits_of_natIso ringForgetIso

/-- A limiting cone of underlying sets gives the original ring cone its limit law. -/
private theorem ringForgetReflectsLimit {D : Type c} [Category.{v} D]
    (F : D ⥤ RingCat.{u}) : ReflectsLimit F (CategoryTheory.forget RingCat.{u}) where
  reflects {s} hs := by
    -- Local instance justification (proof-local temporary data): the supplied limiting cone makes its section type small, enabling the explicit ring limit for this diagram.
    letI : HasLimit (F ⋙ CategoryTheory.forget RingCat.{u}) := ⟨_, hs⟩
    -- Local instance justification (proof-local temporary data): this smallness comes from the supplied cone and is needed only to construct the same diagram's ring limit.
    letI : Small.{u} (F ⋙ CategoryTheory.forget RingCat.{u}).sections :=
      (Types.hasLimit_iff_small_sections _).mp inferInstance
    exact (reflectsLimit_of_reflectsIsomorphisms F
      (CategoryTheory.forget RingCat.{u})).reflects hs

/-- Underlying sets reflect ring limits without a bound on the diagram universe. -/
private instance ringForgetReflectsLimits :
    ReflectsLimitsOfSize.{v, c} (CategoryTheory.forget RingCat.{u}) where
  reflectsLimitsOfShape := { reflectsLimit := ringForgetReflectsLimit _ }

/-- A limiting cone of underlying sets gives the original commutative-ring cone its limit law. -/
private theorem commRingForgetReflectsLimit {D : Type c} [Category.{v} D]
    (F : D ⥤ CommRingCat.{u}) : ReflectsLimit F (CategoryTheory.forget CommRingCat.{u}) where
  reflects {s} hs := by
    -- Local instance justification (proof-local temporary data): the supplied cone determines smallness of its own section type before constructing the commutative-ring limit.
    letI : HasLimit (F ⋙ CategoryTheory.forget CommRingCat.{u}) := ⟨_, hs⟩
    -- Local instance justification (proof-local temporary data): the section-type bound is obtained from this cone alone and supplies the actual commutative-ring limit.
    letI : Small.{u} (F ⋙ CategoryTheory.forget CommRingCat.{u}).sections :=
      (Types.hasLimit_iff_small_sections _).mp inferInstance
    exact (reflectsLimit_of_reflectsIsomorphisms F
      (CategoryTheory.forget CommRingCat.{u})).reflects hs

/-- Underlying sets reflect commutative-ring limits of every diagram size. -/
private instance commRingForgetReflectsLimits :
    ReflectsLimitsOfSize.{v, c} (CategoryTheory.forget CommRingCat.{u}) where
  reflectsLimitsOfShape := { reflectsLimit := commRingForgetReflectsLimit _ }

/-- Forgetting commutativity preserves limits without a bound on the diagram universe. -/
private instance commRingForgetPreservesLimits :
    PreservesLimitsOfSize.{v, c} (forget₂ CommRingCat.{u} RingCat.{u}) := by
  -- Local instance justification (defeq pin): identify the composite forgetful functor with the underlying-set right adjoint while transferring its limit-preservation law.
  letI : PreservesLimitsOfSize.{v, c}
      (forget₂ CommRingCat.{u} RingCat.{u} ⋙ CategoryTheory.forget RingCat.{u}) :=
    inferInstanceAs (PreservesLimitsOfSize.{v, c} (CategoryTheory.forget CommRingCat.{u}))
  exact preservesLimits_of_reflects_of_preserves _ (CategoryTheory.forget RingCat.{u})

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}

/-- Lift ring scalars to a specified universe, using the actual `ULift` maps. -/
def ringFunctor : RingCat.{u} ⥤ RingCat.{max u z} where
  obj R := RingCat.of (ULift.{z} R)
  map f := RingCat.ofHom
    { toFun := fun x ↦ ULift.up (f.hom x.down)
      map_zero' := congrArg ULift.up f.hom.map_zero
      map_one' := congrArg ULift.up f.hom.map_one
      map_add' := fun x y ↦ congrArg ULift.up (f.hom.map_add x.down y.down)
      map_mul' := fun x y ↦ congrArg ULift.up (f.hom.map_mul x.down y.down) }
  map_id R := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- Lift commutative rings to a specified universe, using the actual `ULift` maps.

This is kept local to the coefficient-lift owner so the coefficient data does not
depend on the separate `CommRingCat.universeLift` functor laws. -/
def commRingFunctor : CommRingCat.{u} ⥤ CommRingCat.{max u z} where
  obj R := CommRingCat.of (ULift.{z} R)
  map f := CommRingCat.ofHom
    { toFun := fun x ↦ ULift.up (f.hom x.down)
      map_zero' := congrArg ULift.up f.hom.map_zero
      map_one' := congrArg ULift.up f.hom.map_one
      map_add' := fun x y ↦ congrArg ULift.up (f.hom.map_add x.down y.down)
      map_mul' := fun x y ↦ congrArg ULift.up (f.hom.map_mul x.down y.down) }
  map_id R := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- At the successor universe this is the existing universe-lift functor, definitionally. -/
theorem ringFunctor_succ :
    ringFunctor.{u, u + 1} = UniverseLift.ringFunctor.{u} := rfl

/-- Lifting the coefficient rings preserves the sheaf condition on an arbitrary site. -/
private theorem ring_isSheaf (R : Sheaf J RingCat.{u}) :
    Presheaf.IsSheaf J (R.obj ⋙ ringFunctor.{u, z}) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget RingCat.{max u z})
  change Presheaf.IsSheaf J ((R.obj ⋙ CategoryTheory.forget RingCat.{u}) ⋙ uliftFunctor.{z})
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_comp_uliftFunctor J
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf J R.obj (CategoryTheory.forget RingCat.{u}) R.property))

/-- The coefficient sheaf obtained by applying `ULift` to every ring of sections. -/
def ring (R : Sheaf J RingCat.{u}) : Sheaf J RingCat.{max u z} :=
  ⟨R.obj ⋙ ringFunctor.{u, z}, ring_isSheaf.{c, v, u, z} R⟩

/-- Lifting commutative coefficient rings preserves the sheaf condition. -/
private theorem commRing_isSheaf (O : Sheaf J CommRingCat.{u}) :
    Presheaf.IsSheaf J (O.obj ⋙ commRingFunctor.{u, z}) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget CommRingCat.{max u z})
  change Presheaf.IsSheaf J ((O.obj ⋙ CategoryTheory.forget CommRingCat.{u}) ⋙ uliftFunctor.{z})
  rw [isSheaf_iff_isSheaf_of_type]
  exact Presieve.isSheaf_comp_uliftFunctor J
    ((isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf J O.obj (CategoryTheory.forget CommRingCat.{u}) O.property))

/-- The commutative coefficient sheaf with section rings lifted by `ULift`. -/
def commRing (O : Sheaf J CommRingCat.{u}) : Sheaf J CommRingCat.{max u z} :=
  ⟨O.obj ⋙ commRingFunctor.{u, z}, commRing_isSheaf.{c, v, u, z} O⟩

/-- Forgetting commutativity before or after lifting gives the same coefficient sheaf. -/
def commRingForgetIso (O : Sheaf J CommRingCat.{u}) :
    (sheafCompose J (forget₂ CommRingCat.{max u z} RingCat.{max u z})).obj (commRing.{c, v, u, z} O) ≅
      ring.{c, v, u, z} ((sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).obj O) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ by ext x; rfl))

/-- A module's original additive presheaf with scalars acting through `ULift.down`. -/
private def forwardPresheaf (R : Sheaf J RingCat.{u}) (M : SheafOfModules.{max u z} R) :
    PresheafOfModules.{max u z} (ring.{c, v, u, z} R).obj where
  obj V := (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).toRingHom).obj (M.val.obj V)
  map {V W} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).toRingHom).obj (M.val.obj V))
    (Y := (ModuleCat.restrictScalars ((ring.{c, v, u, z} R).obj.map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{z} (R.obj.obj W) ≃+* R.obj.obj W).toRingHom).obj (M.val.obj W)))
    { toFun := M.val.map f
      map_add' := (M.val.map f).hom.map_add
      map_smul' := fun r m ↦ M.val.map_smul f r.down m }
  map_id V := by
    ext m
    exact ConcreteCategory.congr_hom (M.val.presheaf.map_id V) m
  map_comp f g := by
    ext m
    exact M.val.map_comp_apply f g m

/-- Coefficient lifting retains the module carriers, restrictions, and morphism functions. -/
private def forward (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{max u z} R ⥤ SheafOfModules.{max u z} (ring.{c, v, u, z} R) where
  obj M := ⟨forwardPresheaf.{c, v, u, z} R M, M.isSheaf⟩
  map {M N} f :=
    { val :=
        { app V := ModuleCat.ofHom
            (X := (forwardPresheaf.{c, v, u, z} R M).obj V) (Y := (forwardPresheaf.{c, v, u, z} R N).obj V)
            { toFun := f.val.app V
              map_add' := (f.val.app V).hom.map_add
              map_smul' := fun r m ↦ (f.val.app V).hom.map_smul r.down m }
          naturality := fun g ↦ by
            ext m
            exact PresheafOfModules.naturality_apply f.val g m } }
  map_id M := by ext V m; rfl
  map_comp f g := by ext V m; rfl

/-- A lifted-coefficient module with the original scalars acting through `ULift.up`. -/
private def inversePresheaf (R : Sheaf J RingCat.{u})
    (N : SheafOfModules.{max u z} (ring.{c, v, u, z} R)) : PresheafOfModules.{max u z} R.obj where
  obj V := (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).symm.toRingHom).obj (N.val.obj V)
  map {V W} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).symm.toRingHom).obj (N.val.obj V))
    (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{z} (R.obj.obj W) ≃+* R.obj.obj W).symm.toRingHom).obj (N.val.obj W)))
    { toFun := N.val.map f
      map_add' := (N.val.map f).hom.map_add
      map_smul' := fun r m ↦ N.val.map_smul f (ULift.up r) m }
  map_id V := by
    ext m
    exact ConcreteCategory.congr_hom (N.val.presheaf.map_id V) m
  map_comp f g := by
    ext m
    exact N.val.map_comp_apply f g m

/-- Lowering lifted coefficients retains the additive functions on restrictions and morphisms. -/
private def inverse (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{max u z} (ring.{c, v, u, z} R) ⥤ SheafOfModules.{max u z} R where
  obj N := ⟨inversePresheaf.{c, v, u, z} R N, N.isSheaf⟩
  map {M N} f :=
    { val :=
        { app V := ModuleCat.ofHom
            (X := (inversePresheaf.{c, v, u, z} R M).obj V) (Y := (inversePresheaf.{c, v, u, z} R N).obj V)
            { toFun := f.val.app V
              map_add' := (f.val.app V).hom.map_add
              map_smul' := fun r m ↦ (f.val.app V).hom.map_smul (ULift.up r) m }
          naturality := fun g ↦ by
            ext m
            exact PresheafOfModules.naturality_apply f.val g m } }
  map_id M := by ext V m; rfl
  map_comp f g := by ext V m; rfl

/-- Lifting and lowering coefficients are inverse through identity functions on sections. -/
def equivalence (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{max u z} R ≌ SheafOfModules.{max u z} (ring.{c, v, u, z} R) where
  functor := forward.{c, v, u, z} R
  inverse := inverse.{c, v, u, z} R
  unitIso := NatIso.ofComponents (fun M ↦
    (SheafOfModules.fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk (fun V ↦
        { hom := ModuleCat.ofHom (X := M.val.obj V)
            (Y := (inversePresheaf.{c, v, u, z} R ((forward.{c, v, u, z} R).obj M)).obj V)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom (Y := M.val.obj V)
            (X := (inversePresheaf.{c, v, u, z} R ((forward.{c, v, u, z} R).obj M)).obj V)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          hom_inv_id := by ext m; rfl
          inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl)))
    (fun f ↦ by ext V m; rfl)
  counitIso := NatIso.ofComponents (fun N ↦
    (SheafOfModules.fullyFaithfulForget (ring.{c, v, u, z} R)).preimageIso
      (PresheafOfModules.isoMk (fun V ↦
        { hom := ModuleCat.ofHom (Y := N.val.obj V)
            (X := (forwardPresheaf.{c, v, u, z} R ((inverse.{c, v, u, z} R).obj N)).obj V)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom (X := N.val.obj V)
            (Y := (forwardPresheaf.{c, v, u, z} R ((inverse.{c, v, u, z} R).obj N)).obj V)
            { toFun := fun m ↦ m
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          hom_inv_id := by ext m; rfl
          inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl)))
    (fun f ↦ by ext V m; rfl)
  functor_unitIso_comp M := by ext V m; rfl

/-- Coefficient transport respects addition of module morphisms componentwise. -/
instance equivalence_functor_additive (R : Sheaf J RingCat.{u}) :
    (equivalence.{c, v, u, z} R).functor.Additive where
  map_add := by intros; ext V m; rfl

/-- Lifting coefficients leaves every type of module sections unchanged. -/
theorem equivalence_obj_carrier (R : Sheaf J RingCat.{u})
    (M : SheafOfModules.{max u z} R) (V : Cᵒᵖ) :
    (((equivalence.{c, v, u, z} R).functor.obj M).val.obj V : Type (max u z)) = M.val.obj V := rfl

/-- A coefficient-lifted module morphism has the original component function. -/
theorem equivalence_map_apply (R : Sheaf J RingCat.{u})
    {M N : SheafOfModules.{max u z} R} (f : M ⟶ N) (V : Cᵒᵖ) (m : M.val.obj V) :
    (((equivalence.{c, v, u, z} R).functor.map f).val.app V) m = f.val.app V m := rfl

/-- Lowering coefficients leaves every type of module sections unchanged. -/
theorem inverse_obj_carrier (R : Sheaf J RingCat.{u})
    (N : SheafOfModules.{max u z} (ring.{c, v, u, z} R)) (V : Cᵒᵖ) :
    (((equivalence.{c, v, u, z} R).inverse.obj N).val.obj V : Type (max u z)) = N.val.obj V := rfl

/-- Lowering coefficients leaves every module-morphism component function unchanged. -/
theorem inverse_map_apply (R : Sheaf J RingCat.{u})
    {M N : SheafOfModules.{max u z} (ring.{c, v, u, z} R)} (f : M ⟶ N) (V : Cᵒᵖ) (m : M.val.obj V) :
    (((equivalence.{c, v, u, z} R).inverse.map f).val.app V) m = f.val.app V m := rfl

/-- Change only the coefficient action of a module presheaf, using `ULift.down`. -/
def presheafObj (R : Sheaf J RingCat.{u}) (M : PresheafOfModules.{max u z} R.obj) :
    PresheafOfModules.{max u z} (ring.{c, v, u, z} R).obj where
  obj V := (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).toRingHom).obj (M.obj V)
  map {V W} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).toRingHom).obj (M.obj V))
    (Y := (ModuleCat.restrictScalars ((ring.{c, v, u, z} R).obj.map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{z} (R.obj.obj W) ≃+* R.obj.obj W).toRingHom).obj (M.obj W)))
    { toFun := M.map f
      map_add' := (M.map f).hom.map_add
      map_smul' := fun r m ↦ M.map_smul f r.down m }
  map_id V := by
    ext m
    exact ConcreteCategory.congr_hom (M.presheaf.map_id V) m
  map_comp f g := by
    ext m
    exact M.map_comp_apply f g m

/-- Change only the coefficient action back, using `ULift.up`. -/
def presheafInverseObj (R : Sheaf J RingCat.{u})
    (N : PresheafOfModules.{max u z} (ring.{c, v, u, z} R).obj) : PresheafOfModules.{max u z} R.obj where
  obj V := (ModuleCat.restrictScalars
    (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).symm.toRingHom).obj (N.obj V)
  map {V W} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (ULift.ringEquiv : ULift.{z} (R.obj.obj V) ≃+* R.obj.obj V).symm.toRingHom).obj (N.obj V))
    (Y := (ModuleCat.restrictScalars (R.obj.map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : ULift.{z} (R.obj.obj W) ≃+* R.obj.obj W).symm.toRingHom).obj (N.obj W)))
    { toFun := N.map f
      map_add' := (N.map f).hom.map_add
      map_smul' := fun r m ↦ N.map_smul f (ULift.up r) m }
  map_id V := by
    ext m
    exact ConcreteCategory.congr_hom (N.presheaf.map_id V) m
  map_comp f g := by
    ext m
    exact N.map_comp_apply f g m

/-- Coefficient lifting on arbitrary module presheaves; component functions are unchanged. -/
def presheafFunctor (R : Sheaf J RingCat.{u}) :
    PresheafOfModules.{max u z} R.obj ⥤
      PresheafOfModules.{max u z} (ring.{c, v, u, z} R).obj where
  obj := presheafObj R
  map f :=
    { app V := ModuleCat.ofHom
        (X := (presheafObj R _).obj V) (Y := (presheafObj R _).obj V)
        { toFun := f.app V
          map_add' := (f.app V).hom.map_add
          map_smul' := fun r m ↦ (f.app V).hom.map_smul r.down m }
      naturality := fun g ↦ by
        ext m
        exact PresheafOfModules.naturality_apply f g m }
  map_id M := by ext V m; rfl
  map_comp f g := by ext V m; rfl

/-- The inverse coefficient change on arbitrary module presheaves. -/
def presheafInverse (R : Sheaf J RingCat.{u}) :
    PresheafOfModules.{max u z} (ring.{c, v, u, z} R).obj ⥤
      PresheafOfModules.{max u z} R.obj where
  obj := presheafInverseObj R
  map f :=
    { app V := ModuleCat.ofHom
        (X := (presheafInverseObj R _).obj V) (Y := (presheafInverseObj R _).obj V)
        { toFun := f.app V
          map_add' := (f.app V).hom.map_add
          map_smul' := fun r m ↦ (f.app V).hom.map_smul (ULift.up r) m }
      naturality := fun g ↦ by
        ext m
        exact PresheafOfModules.naturality_apply f g m }
  map_id M := by ext V m; rfl
  map_comp f g := by ext V m; rfl

/-- The presheaf coefficient equivalence has identity unit and counit on sections. -/
def presheafEquivalence (R : Sheaf J RingCat.{u}) :
    PresheafOfModules.{max u z} R.obj ≌
      PresheafOfModules.{max u z} (ring.{c, v, u, z} R).obj where
  functor := presheafFunctor R
  inverse := presheafInverse R
  unitIso := NatIso.ofComponents (fun M ↦
    PresheafOfModules.isoMk (fun V ↦
      { hom := ModuleCat.ofHom (X := M.obj V)
          (Y := ((presheafFunctor R ⋙ presheafInverse R).obj M).obj V)
          { toFun := fun m ↦ m
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        inv := ModuleCat.ofHom (Y := M.obj V)
          (X := ((presheafFunctor R ⋙ presheafInverse R).obj M).obj V)
          { toFun := fun m ↦ m
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := by ext m; rfl
        inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl))
    (fun f ↦ by ext V m; rfl)
  counitIso := NatIso.ofComponents (fun M ↦
    PresheafOfModules.isoMk (fun V ↦
      { hom := ModuleCat.ofHom (Y := M.obj V)
          (X := ((presheafInverse R ⋙ presheafFunctor R).obj M).obj V)
          { toFun := fun m ↦ m
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        inv := ModuleCat.ofHom (X := M.obj V)
          (Y := ((presheafInverse R ⋙ presheafFunctor R).obj M).obj V)
          { toFun := fun m ↦ m
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := by ext m; rfl
        inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl))
    (fun f ↦ by ext V m; rfl)
  functor_unitIso_comp M := by ext V m; rfl

/-- Lowering coefficients is additive as well as lifting them. -/
instance equivalence_inverse_additive (R : Sheaf J RingCat.{u}) :
    (equivalence.{c, v, u, z} R).inverse.Additive where
  map_add := by intros; ext V m; rfl

section Sheafification

variable [HasWeakSheafify J AddCommGrpCat.{max u z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u z}]

/-- The coefficient change commutes with module sheafification. Both maps come from
its adjunction, whose right adjoints agree on section functions and scalar actions. -/
def sheafificationIso (R : Sheaf J RingCat.{u}) :
    PresheafOfModules.sheafification (𝟙 R.obj) ⋙ (equivalence.{c, v, u, z} R).functor ≅
      (presheafEquivalence.{c, v, u, z} R).functor ⋙
        PresheafOfModules.sheafification (𝟙 (ring.{c, v, u, z} R).obj) :=
  Adjunction.leftAdjointUniq
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).comp
      (equivalence.{c, v, u, z} R).toAdjunction)
    ((presheafEquivalence.{c, v, u, z} R).toAdjunction.comp
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ring.{c, v, u, z} R).obj)))


/-- The sheafification comparison sends the original unit to the lifted unit on every section. -/
theorem sheafificationIso_hom_unit (R : Sheaf J RingCat.{u})
    (P : PresheafOfModules.{max u z} R.obj) (V : Cᵒᵖ) (m : P.obj V) :
    ((sheafificationIso.{c, v, u, z} R).hom.app P).val.app V
        (((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app P).app V m) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ring.{c, v, u, z} R).obj)).unit.app
          ((presheafFunctor R).obj P)).app V m := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).comp
      (equivalence.{c, v, u, z} R).toAdjunction)
    ((presheafEquivalence.{c, v, u, z} R).toAdjunction.comp
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ring.{c, v, u, z} R).obj))) P
  exact congrArg (fun f ↦ f.app V m) h

end Sheafification


/-- Coefficient change acts on complexes term by term, keeping every differential function. -/
def complexEquivalence (R : Sheaf J RingCat.{u}) {ι : Type*} (s : ComplexShape ι) :
    HomologicalComplex (SheafOfModules.{max u z} R) s ≌
      HomologicalComplex (SheafOfModules.{max u z} (ring.{c, v, u, z} R)) s :=
  (equivalence.{c, v, u, z} R).mapHomologicalComplex s

/-- In particular there is no change to the function underlying a differential. -/
theorem complexEquivalence_d_apply (R : Sheaf J RingCat.{u}) {ι : Type*}
    (s : ComplexShape ι) (K : HomologicalComplex (SheafOfModules.{max u z} R) s)
    (i j : ι) (V : Cᵒᵖ) (m : (K.X i).val.obj V) :
    ((((complexEquivalence.{c, v, u, z} R s).functor.obj K).d i j).val.app V) m =
      (K.d i j).val.app V m := rfl

/-- Every existing colimit, of any diagram size, is preserved by coefficient lifting. -/
instance equivalence_functor_preservesColimits (R : Sheaf J RingCat.{u}) :
    PreservesColimitsOfSize.{v₁, c₁} (equivalence.{c, v, u, z} R).functor :=
  inferInstance

/-- Lowering preserves the same colimits, including the coproducts used by total complexes. -/
instance equivalence_inverse_preservesColimits (R : Sheaf J RingCat.{u}) :
    PreservesColimitsOfSize.{v₁, c₁} (equivalence.{c, v, u, z} R).inverse :=
  inferInstance

/-- Lift sections and coefficients together. The section universe is independent of
both universes of the site and of the original coefficient universe. This is an
embedding; no essential surjectivity in different section universes is asserted. -/
def nativeFunctor (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{z} R ⥤ SheafOfModules.{max u z} (ring.{c, v, u, z} R) :=
  UniverseLift.FixedCoefficients.functor.{u, z, u} R ⋙
    (equivalence.{c, v, u, z} R).functor

@[simp]
theorem nativeFunctor_obj_carrier (R : Sheaf J RingCat.{u})
    (M : SheafOfModules.{z} R) (V : Cᵒᵖ) :
    (((nativeFunctor.{c, v, u, z} R).obj M).val.obj V : Type (max u z)) =
      ULift.{u} (M.val.obj V) := rfl

@[simp]
theorem nativeFunctor_restriction_up (R : Sheaf J RingCat.{u})
    (M : SheafOfModules.{z} R) {V W : Cᵒᵖ} (f : V ⟶ W) (m : M.val.obj V) :
    ((nativeFunctor.{c, v, u, z} R).obj M).val.map f (ULift.up m) =
      ULift.up (M.val.map f m) := rfl

@[simp]
theorem nativeFunctor_map_up (R : Sheaf J RingCat.{u})
    {M N : SheafOfModules.{z} R} (f : M ⟶ N) (V : Cᵒᵖ) (m : M.val.obj V) :
    ((nativeFunctor.{c, v, u, z} R).map f).val.app V (ULift.up m) =
      ULift.up (f.val.app V m) := rfl

/-- The simultaneous lift is additive on the actual component functions. -/
instance nativeFunctor_additive (R : Sheaf J RingCat.{u}) :
    (nativeFunctor.{c, v, u, z} R).Additive where
  map_add := by intros; ext V m; rfl

/-- When the section universe already equals the coefficient universe, the
literal section lift is an equivalence. Its inverse only changes coefficients;
the unit and counit are the explicit `up` and `down` maps. -/
def nativeSameUniverseEquivalence (R : Sheaf J RingCat.{u}) :
    SheafOfModules.{u} R ≌ SheafOfModules.{u} (ring.{c, v, u, u} R) where
  functor := nativeFunctor.{c, v, u, u} R
  inverse := (equivalence.{c, v, u, u} R).inverse
  unitIso := NatIso.ofComponents (fun M ↦
    (SheafOfModules.fullyFaithfulForget R).preimageIso
      (PresheafOfModules.isoMk (fun V ↦
        { hom := ModuleCat.ofHom (X := M.val.obj V)
            (Y := (inversePresheaf.{c, v, u, u} R
              ((nativeFunctor.{c, v, u, u} R).obj M)).obj V)
            { toFun := ULift.up
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom (Y := M.val.obj V)
            (X := (inversePresheaf.{c, v, u, u} R
              ((nativeFunctor.{c, v, u, u} R).obj M)).obj V)
            { toFun := ULift.down
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          hom_inv_id := by ext m; rfl
          inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl)))
    (fun f ↦ by ext V m; rfl)
  counitIso := NatIso.ofComponents (fun N ↦
    (SheafOfModules.fullyFaithfulForget (ring.{c, v, u, u} R)).preimageIso
      (PresheafOfModules.isoMk (fun V ↦
        { hom := ModuleCat.ofHom (Y := N.val.obj V)
            (X := ((nativeFunctor.{c, v, u, u} R).obj
              ((equivalence.{c, v, u, u} R).inverse.obj N)).val.obj V)
            { toFun := ULift.down
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom (X := N.val.obj V)
            (Y := ((nativeFunctor.{c, v, u, u} R).obj
              ((equivalence.{c, v, u, u} R).inverse.obj N)).val.obj V)
            { toFun := ULift.up
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          hom_inv_id := by ext m; rfl
          inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl)))
    (fun f ↦ by ext V m; rfl)
  functor_unitIso_comp M := by ext V m; rfl

instance nativeSameUniverseEquivalence_functor_additive (R : Sheaf J RingCat.{u}) :
    (nativeSameUniverseEquivalence R).functor.Additive where
  map_add := by intros; ext V m; rfl

instance nativeSameUniverseEquivalence_inverse_additive (R : Sheaf J RingCat.{u}) :
    (nativeSameUniverseEquivalence R).inverse.Additive where
  map_add := by intros; ext V m; rfl

/-- The native lift carries the coefficient module to the lifted coefficient
module. Both carriers are `ULift R`, and both maps are identity functions. -/
def nativeUnitIso (R : Sheaf J RingCat.{u}) :
    SheafOfModules.unit (ring.{c, v, u, u} R) ≅
      (nativeFunctor.{c, v, u, u} R).obj (SheafOfModules.unit R) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V ↦
      { hom := ModuleCat.ofHom
          (X := (SheafOfModules.unit (ring.{c, v, u, u} R)).val.obj V)
          (Y := ((nativeFunctor.{c, v, u, u} R).obj (SheafOfModules.unit R)).val.obj V)
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        inv := ModuleCat.ofHom
          (Y := (SheafOfModules.unit (ring.{c, v, u, u} R)).val.obj V)
          (X := ((nativeFunctor.{c, v, u, u} R).obj (SheafOfModules.unit R)).val.obj V)
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := by ext m; rfl
        inv_hom_id := by ext m; rfl }) (fun {_ _} f ↦ by ext m; rfl))

section Quasicoherent

variable (R : Sheaf J RingCat.{u})
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{max u z}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u z}]

/-- Native quasi-coherence for an arbitrary section universe: test the actual
ULift module over the actual lifted coefficient sheaf using mathlib's local
presentations. -/
abbrev nativeQuasicoherent : ObjectProperty (SheafOfModules.{z} R) :=
  fun M ↦ ((nativeFunctor.{c, v, u, z} R).obj M).IsQuasicoherent

end Quasicoherent

section WeakPresentationTransport

variable {R T : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The free-module comparison needs only coproducts, hence weak sheafification.
This is the same coproduct comparison as mathlib's `mapFreeIso`, without its
unnecessary strong-sheafification hypothesis on the target. -/
private def weakFreeIso (E : SheafOfModules.{u} R ≌ SheafOfModules.{u} T)
    (I : Type u) (η : SheafOfModules.unit T ≅ E.functor.obj (SheafOfModules.unit R)) :
    SheafOfModules.free (R := T) I ≅ E.functor.obj (SheafOfModules.free (R := R) I) :=
  (SheafOfModules.isColimitFreeCofan (R := T) I).coconePointsIsoOfNatIso
    (isColimitOfPreserves E.functor (SheafOfModules.isColimitFreeCofan (R := R) I))
    (Discrete.natIso fun _ ↦ η)

private def weakMapGenerators (E : SheafOfModules.{u} R ≌ SheafOfModules.{u} T)
    (η : SheafOfModules.unit T ≅ E.functor.obj (SheafOfModules.unit R))
    {M : SheafOfModules.{u} R} (g : M.GeneratingSections) :
    (E.functor.obj M).GeneratingSections where
  I := g.I
  s := (E.functor.obj M).freeHomEquiv ((weakFreeIso E g.I η).hom ≫ E.functor.map g.π)
  epi := by
    rw [Equiv.symm_apply_apply]
    infer_instance

private theorem weakMapGenerators_π (E : SheafOfModules.{u} R ≌ SheafOfModules.{u} T)
    (η : SheafOfModules.unit T ≅ E.functor.obj (SheafOfModules.unit R))
    {M : SheafOfModules.{u} R} (g : M.GeneratingSections) :
    (weakMapGenerators E η g).π = (weakFreeIso E g.I η).hom ≫ E.functor.map g.π :=
  (E.functor.obj M).freeHomEquiv.symm_apply_apply _

/-- Transport generators and relations through an additive equivalence using
only the already available weak sheafification on this site. -/
private def weakMapPresentation (E : SheafOfModules.{u} R ≌ SheafOfModules.{u} T)
    [E.functor.Additive]
    (η : SheafOfModules.unit T ≅ E.functor.obj (SheafOfModules.unit R))
    {M : SheafOfModules.{u} R} (p : M.Presentation) :
    (E.functor.obj M).Presentation where
  generators := weakMapGenerators E η p.generators
  relations := (weakMapGenerators E η p.relations).ofEpi
    ((asIso (kernelComparison p.generators.π E.functor)) ≪≫
      kernel.mapIso (E.functor.map p.generators.π) (weakMapGenerators E η p.generators).π
        (weakFreeIso E p.generators.I η).symm (Iso.refl _)
        (by simp [weakMapGenerators_π])).hom

/-- Isomorphic targets have the same presentations; only weak sheafification
is needed, since the relation module is a kernel. -/
private def weakPresentationOfIso {M N : SheafOfModules.{u} R}
    (e : M ≅ N) (p : M.Presentation) : N.Presentation where
  generators := p.generators.ofEpi e.hom
  relations := p.relations.ofEpi
    ((kernelCompMono p.generators.π e.hom).symm ≪≫
      kernelIsoOfEq (SheafOfModules.GeneratingSections.ofEpi_π p.generators e.hom).symm).hom

/-- The empty family generates a zero module. -/
def emptyGeneratingSections (M : SheafOfModules.{u} R) (hM : IsZero M) :
    M.GeneratingSections where
  I := PEmpty
  s := PEmpty.elim
  epi := hM.epi _

/-- The empty free module is zero, by its explicit Hom equivalence. -/
theorem emptyFree_isZero : IsZero (SheafOfModules.free (R := R) PEmpty.{u + 1}) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply (SheafOfModules.freeHomEquiv _).injective
  funext i
  exact PEmpty.elim i

/-- A zero module has an empty presentation, including empty relations. -/
def emptyPresentation (M : SheafOfModules.{u} R) (hM : IsZero M) : M.Presentation where
  generators := emptyGeneratingSections M hM
  relations := emptyGeneratingSections _
    (IsZero.of_mono (kernel.ι (emptyGeneratingSections M hM).π) emptyFree_isZero)

end WeakPresentationTransport

section SameUniverseQuasicoherent

variable (R : Sheaf J RingCat.{u})
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Local presentations are transported by the explicit equivalence on each
slice; its unit-module comparison is the identity on `ULift` sections. -/
theorem nativeQuasicoherent_iff (M : SheafOfModules.{u} R) :
    nativeQuasicoherent.{c, v, u, u} R M ↔ M.IsQuasicoherent := by
  constructor
  · rintro ⟨⟨q⟩⟩
    refine ⟨⟨{ I := q.I, X := q.X, coversTop := q.coversTop, presentation := ?_ }⟩⟩
    intro i
    let E := nativeSameUniverseEquivalence (R.over (q.X i))
    letI : E.symm.functor.Additive :=
      nativeSameUniverseEquivalence_inverse_additive _
    let η := (E.unitIso.app (SheafOfModules.unit (R.over (q.X i)))) ≪≫
      E.inverse.mapIso (nativeUnitIso (R.over (q.X i))).symm
    exact weakPresentationOfIso (E.unitIso.app (M.over (q.X i))).symm
      (weakMapPresentation E.symm η (q.presentation i))
  · rintro ⟨⟨q⟩⟩
    refine ⟨⟨{ I := q.I, X := q.X, coversTop := q.coversTop, presentation := ?_ }⟩⟩
    intro i
    exact weakMapPresentation (nativeSameUniverseEquivalence (R.over (q.X i)))
      (nativeUnitIso (R.over (q.X i))) (q.presentation i)

/-- Zero has local empty presentations on the identity cover. No presentation
is chosen from a nonemptiness assertion. -/
def zeroQuasicoherentData (M : SheafOfModules.{u} R) (hM : IsZero M) :
    SheafOfModules.QuasicoherentData.{c} M where
  I := C
  X := id
  coversTop X := GrothendieckTopology.covering_of_eq_top J (by
    rw [Sieve.ext_iff]
    intro Y f
    simp [Sieve.top_apply])
  presentation X := by
    letI : (SheafOfModules.overFunctor R X).Additive :=
      { map_add := by intros; rfl }
    exact emptyPresentation (M.over X)
      ((SheafOfModules.overFunctor R X).map_isZero hM)

end SameUniverseQuasicoherent

section NativeZero

variable (R : Sheaf J RingCat.{u})
  [HasZeroObject (SheafOfModules.{z} R)]
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{max u z}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{max u z}]

/-- Native quasi-coherence contains the actual zero module. -/
theorem nativeQuasicoherent_zero :
    nativeQuasicoherent.{c, v, u, z} R (0 : SheafOfModules.{z} R) :=
  ⟨⟨zeroQuasicoherentData _ _
    ((nativeFunctor.{c, v, u, z} R).map_isZero (isZero_zero _))⟩⟩

end NativeZero

end SheafOfModules.CoefficientLift

