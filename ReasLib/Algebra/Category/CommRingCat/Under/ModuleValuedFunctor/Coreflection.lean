module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Coreflection
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Colimits

/-!
# The tensor-adequate coreflector

These object-level accessors use the generator-colimit coreflector from
`Adequacy.Coreflection`. In Stacks, Tag 06Z6, `Q(F)` is the colimit of all finite
matrix kernels equipped with a map to `F`, with all commuting triangles as arrows.
-/

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor.TensorAdequate

variable {A : CommRingCat.{u}}

/-- The ambient generator colimit underlying the coreflector. -/
noncomputable def coreflectionAmbient (F : ModuleValuedFunctor.bundled.{u, u} A) :
    ModuleValuedFunctor.bundled.{u, u} A :=
  Q0 F

/-- The ambient colimit's specified cocone map to `F`. -/
noncomputable def coreflectionAmbientCounit
    (F : ModuleValuedFunctor.bundled.{u, u} A) :
    coreflectionAmbient F ⟶ F :=
  q0Counit F

/-- Adequacy of the actual generator colimit. -/
theorem coreflectionAmbient_adequate
    (F : ModuleValuedFunctor.bundled.{u, u} A) :
    TensorAdequate (coreflectionAmbient F) :=
  Q0_tensorAdequate F

/-- The coreflector object, with its specified adequacy certificate. -/
noncomputable def coreflectorObj (F : ModuleValuedFunctor.bundled.{u, u} A) :
    TensorAdeq A :=
  (coreflector A).obj F

@[simp] theorem coreflectorObj_obj (F : ModuleValuedFunctor.bundled.{u, u} A) :
    (coreflectorObj F).obj = Q0 F := rfl

/-- The object component of the canonical coreflector counit. -/
noncomputable def coreflectorObjCounit (F : ModuleValuedFunctor.bundled.{u, u} A) :
    (coreflectorObj F).obj ⟶ F :=
  (coreflectorCounit A).app F

@[simp] theorem coreflectorObjCounit_eq (F : ModuleValuedFunctor.bundled.{u, u} A) :
    coreflectorObjCounit F = q0Counit F := rfl

/-- The specified colimit counit is universal for tensor-adequate sources. -/
theorem coreflectorCounit_universal
    (F : ModuleValuedFunctor.bundled.{u, u} A) (G : TensorAdeq A) :
    Function.Bijective (fun f : G.obj ⟶ (coreflectorObj F).obj ↦
      f ≫ coreflectorObjCounit F) :=
  q0Counit_bijective G F

/-- The existence statement is witnessed by the specified colimit construction. -/
theorem exists_coreflection_explicit (F : ModuleValuedFunctor.bundled.{u, u} A) :
    ∃ (Q : TensorAdeq A) (q : Q.obj ⟶ F),
      ∀ G : TensorAdeq A, Function.Bijective (fun f : G.obj ⟶ Q.obj ↦ f ≫ q) :=
  ⟨coreflectorObj F, coreflectorObjCounit F, coreflectorCounit_universal F⟩

end ModuleValuedFunctor.TensorAdequate
