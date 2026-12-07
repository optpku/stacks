module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.TensorExtension
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.AffineEvaluation

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

universe u v

private instance bundledZero (A : CommRingCat.{u}) :
    Category (ModuleValuedFunctor.bundled.{u, v} A) :=
  ModuleValuedFunctor.category

private instance bundledZero' (A : CommRingCat.{u}) :
    HasZeroMorphisms (ModuleValuedFunctor.bundled.{u, v} A) :=
  ModuleValuedFunctor.bundledHasZeroMorphisms A

private instance bundledKernel (A : CommRingCat.{u}) :
    HasKernels (ModuleValuedFunctor.bundled.{u, v} A) :=
  ModuleValuedFunctor.bundledHasKernels A

namespace ModuleValuedFunctor

/-- Tensor extension with its module carriers lifted by one universe. -/
noncomputable def tensorExtensionLifted (A : CommRingCat.{u}) :
    ModuleCat.{u} A ⥤ ModuleValuedFunctor.bundled.{u, u + 1} A where
  obj M :=
    { obj := fun B ↦
        (ModuleCat.uliftFunctor.{u + 1, u} B.right).obj
          (((tensorExtensionFunctor A).obj M).obj B)
      map := fun {B B'} f ↦
        (ModuleCat.uliftFunctor.{u + 1, u} B.right).map
          (((tensorExtensionFunctor A).obj M).map f)
      map_id := by
        intro B x
        apply ULift.ext
        exact ((tensorExtensionFunctor A).obj M).map_id B x.down
      map_comp := by
        intro B B' B'' f g x
        apply ULift.ext
        exact ((tensorExtensionFunctor A).obj M).map_comp f g x.down }
  map f :=
    { app := fun B ↦
        (ModuleCat.uliftFunctor.{u + 1, u} B.right).map
          (((tensorExtensionFunctor A).map f).app B)
      naturality := by
        intro B B' g x
        apply ULift.ext
        exact ((tensorExtensionFunctor A).map f).naturality g x.down }
  map_id := by
    intro M
    apply hom_ext
    intro B
    ext x
    apply ULift.ext
    exact congrArg (fun k ↦ k.app B x.down) ((tensorExtensionFunctor A).map_id M)
  map_comp := by
    intro M N P f g
    apply hom_ext
    intro B
    ext x
    apply ULift.ext
    exact congrArg (fun k ↦ k.app B x.down) ((tensorExtensionFunctor A).map_comp f g)

/-- Objectwise, `tensorExtensionLifted` is the canonical universe lift of tensor extension. -/
theorem tensorExtensionLifted_obj_obj (A : CommRingCat.{u}) (M : ModuleCat.{u} A)
    (B : Under A) :
    ((tensorExtensionLifted A).obj M).obj B =
      (ModuleCat.uliftFunctor.{u + 1, u} B.right).obj
        (((tensorExtensionFunctor A).obj M).obj B) := rfl

/-- The additive-group-valued view of lifted tensor extension. -/
noncomputable def tensorExtensionUnderlyingLifted (A : CommRingCat.{u}) :
    ModuleCat.{u} A ⥤ (Under A ⥤ AddCommGrpCat.{u + 1}) :=
  tensorExtensionLifted A ⋙ forget A

/-- The underlying view of lifted tensor extension evaluates through
`ModuleValuedFunctor.toFunctor`. -/
theorem tensorExtensionUnderlyingLifted_obj (A : CommRingCat.{u}) (M : ModuleCat.{u} A) :
    (tensorExtensionUnderlyingLifted A).obj M =
      ((tensorExtensionLifted A).obj M).toFunctor := rfl

end ModuleValuedFunctor

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

set_option backward.isDefEq.respectTransparency false in
/-- Affine evaluation of a module sheaf whose module carriers live in universe `v`. -/
noncomputable def affineEvaluationLifted
    (ℱ : RingedSite.ModuleCat.{v} (StandardTopology.Big.ringedSite τ S))
    (A : CommRingCat.{u}) (f : Scheme.Spec.obj (op A) ⟶ S) :
    ModuleValuedFunctor.bundled.{u, v} A where
  obj B :=
    (ModuleCat.restrictScalars (affineObjectRingHom f B).hom).obj
      (ℱ.val.obj (op (affineObject f B)))
  map := fun {B B'} g ↦
    ModuleCat.semilinearMapAddEquiv g.right.hom _ _
      { toFun := fun x ↦ ℱ.val.map (affineObjectMap f g).op x
        map_add' := by
          intro x y
          exact map_add (ℱ.val.map (affineObjectMap f g).op).hom x y
        map_smul' := by
          intro r x
          change ℱ.val.map (affineObjectMap f g).op
              ((affineObjectRingHom (τ := τ) f B).hom r • x) =
            (affineObjectRingHom (τ := τ) f B').hom (g.right.hom r) •
              ℱ.val.map (affineObjectMap f g).op x
          have hΓ : (StandardTopology.Big.structureSheaf τ S).obj.map
              (affineObjectMap f g).op ((affineObjectRingHom (τ := τ) f B).hom r) =
                (affineObjectRingHom (τ := τ) f B').hom (g.right.hom r) := by
            change (Spec.map g.right).appTop ((Scheme.ΓSpecIso B.right).inv r) =
              (Scheme.ΓSpecIso B'.right).inv (g.right r)
            exact (congrArg (fun k ↦ k r)
              (Scheme.ΓSpecIso_inv_naturality g.right)).symm
          exact (ℱ.val.map_smul (affineObjectMap f g).op
            ((affineObjectRingHom (τ := τ) f B).hom r) x).trans
              (congrArg (fun c ↦ c • ℱ.val.map (affineObjectMap f g).op x) hΓ) }
  map_id := by
    intro B x
    change ℱ.val.map (affineObjectMap f (𝟙 B)).op x = x
    have h : affineObjectMap f (𝟙 B) = 𝟙 (affineObject f B) := by
      apply Over.OverMorphism.ext
      change Spec.map (𝟙 B.right) = 𝟙 _
      exact Spec.map_id _
    rw [h]
    change ℱ.val.map (𝟙 (op (affineObject f B))) x = x
    rw [ℱ.val.map_id]
    rfl
  map_comp := by
    intro B B' B'' g h x
    change ℱ.val.map (affineObjectMap f (g ≫ h)).op x =
      ℱ.val.map (affineObjectMap f h).op (ℱ.val.map (affineObjectMap f g).op x)
    have hcomp : affineObjectMap f (g ≫ h) =
        affineObjectMap f h ≫ affineObjectMap f g := by
      apply Over.OverMorphism.ext
      change Spec.map (g.right ≫ h.right) = Spec.map h.right ≫ Spec.map g.right
      exact Spec.map_comp _ _
    rw [hcomp]
    exact ℱ.val.map_comp_apply _ _ x

/-- The object assigned by lifted affine evaluation is the restriction of scalars of
the value of the sheaf on the corresponding affine object. -/
theorem affineEvaluationLifted_obj
    (ℱ : RingedSite.ModuleCat.{v} (StandardTopology.Big.ringedSite τ S))
    (A : CommRingCat.{u}) (f : Scheme.Spec.obj (op A) ⟶ S) (B : Under A) :
    (affineEvaluationLifted ℱ A f).obj B =
      (ModuleCat.restrictScalars (affineObjectRingHom f B).hom).obj
        (ℱ.val.obj (op (affineObject f B))) := rfl

/-- The additive-group-valued view of affine evaluation in coefficient universe `v`. -/
noncomputable def affineEvaluationUnderlyingLifted
    (ℱ : RingedSite.ModuleCat.{v} (StandardTopology.Big.ringedSite τ S))
    (A : CommRingCat.{u}) (f : Scheme.Spec.obj (op A) ⟶ S) :
    Under A ⥤ AddCommGrpCat.{v} :=
  (ModuleValuedFunctor.forget A).obj (affineEvaluationLifted ℱ A f)

/-- The underlying lifted affine evaluation is the ordinary functor of the bundled
module-valued affine evaluation. -/
theorem affineEvaluationUnderlyingLifted_eq
    (ℱ : RingedSite.ModuleCat.{v} (StandardTopology.Big.ringedSite τ S))
    (A : CommRingCat.{u}) (f : Scheme.Spec.obj (op A) ⟶ S) :
    affineEvaluationUnderlyingLifted ℱ A f = (affineEvaluationLifted ℱ A f).toFunctor :=
  rfl

/-- Adequacy of a big-site module sheaf with coefficient universe independent of the
universe of the base scheme. -/
abbrev IsAdequateWith
    (underline : (A : CommRingCat.{u}) →
      ModuleCat.{u} A ⥤ ModuleValuedFunctor.bundled.{u, v} A)
    (affineEvaluation :
      RingedSite.ModuleCat.{v} (StandardTopology.Big.ringedSite τ S) →
        (A : CommRingCat.{u}) → (Scheme.Spec.obj (op A) ⟶ S) →
          ModuleValuedFunctor.bundled.{u, v} A)
    (ℱ : RingedSite.ModuleCat.{v} (StandardTopology.Big.ringedSite τ S)) : Prop :=
  IsAdequate underline affineEvaluation ℱ

/-- `IsAdequateWith` is characterized by adequacy on the members of one affine cover. -/
theorem isAdequateWith_iff
    (underline : (A : CommRingCat.{u}) →
      ModuleCat.{u} A ⥤ ModuleValuedFunctor.bundled.{u, v} A)
    (affineEvaluation :
      RingedSite.ModuleCat.{v} (StandardTopology.Big.ringedSite τ S) →
        (A : CommRingCat.{u}) → (Scheme.Spec.obj (op A) ⟶ S) →
          ModuleValuedFunctor.bundled.{u, v} A)
    (ℱ : RingedSite.ModuleCat.{v} (StandardTopology.Big.ringedSite τ S)) :
    IsAdequateWith underline affineEvaluation ℱ ↔
      ∃ (ι : Type u) (A : ι → CommRingCat.{u})
          (f : (i : ι) → Scheme.Spec.obj (op (A i)) ⟶ S),
        SemiRepresentableFamily.Over.IsCovering τ.precoverage
            (SemiRepresentableFamily.Over.ofArrows
              (fun i ↦ Scheme.Spec.obj (op (A i))) f) ∧
          ∀ i, @ModuleValuedFunctor.Adequate (A i)
            (ModuleValuedFunctor.category (A := A i))
            (ModuleValuedFunctor.bundledHasZeroMorphisms (A i))
            (ModuleValuedFunctor.bundledHasKernels (A i))
            (underline (A i)) (affineEvaluation ℱ (A i) (f i)) :=
  Iff.rfl

/-- In the scheme universe, `IsAdequateWith` agrees with the original adequacy predicate. -/
theorem isAdequateWith_iff_isAdequate
    (underline : (A : CommRingCat.{u}) →
      ModuleCat.{u} A ⥤ ModuleValuedFunctor.bundled.{u, u} A)
    (affineEvaluation :
      RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S) →
        (A : CommRingCat.{u}) → (Scheme.Spec.obj (op A) ⟶ S) →
          ModuleValuedFunctor.bundled.{u, u} A)
    (ℱ : RingedSite.ModuleCat.{u} (StandardTopology.Big.ringedSite τ S)) :
    IsAdequateWith underline affineEvaluation ℱ ↔
      IsAdequate underline affineEvaluation ℱ := Iff.rfl

end SheafOfModules
