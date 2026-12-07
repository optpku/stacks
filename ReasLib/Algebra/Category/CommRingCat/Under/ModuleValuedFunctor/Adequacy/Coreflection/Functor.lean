module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Colimits

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleValuedFunctor.TensorAdequate

variable {A : CommRingCat.{u}}

/-- The actual generator colimit is adequate. Only the Hom types of its small
index category are shrunk; its objects and its cocone remain unchanged. -/
theorem Q0_tensorAdequate (F : ModuleValuedFunctor.bundled.{u, u} A) :
    TensorAdequate (Q0 F) := by
  letI : LocallySmall.{u} (GeneratorIndex.Obj F) :=
    ⟨fun X Y ↦ GeneratorIndex.smallHom F X Y⟩
  letI := closedUnderColimitsOfShape A (ShrinkHoms (GeneratorIndex.Obj F))
  letI : ObjectProperty.IsClosedUnderColimitsOfShape
      (TensorAdequate (A := A)) (GeneratorIndex.Obj F) :=
    ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
      (ShrinkHoms.equivalence.{u} (GeneratorIndex.Obj F)).symm
  letI := GeneratorIndex.diagram_hasColimit F
  exact ObjectProperty.prop_colimit _ (GeneratorIndex.diagram F)
    (fun X ↦ X.matrix.kernelFunctor_adequate)

/-- The canonical coreflector, with the actual generator colimit as object map
and the colimit-induced maps as morphism map. -/
noncomputable def coreflector (A : CommRingCat.{u}) :
    ModuleValuedFunctor.bundled.{u, u} A ⥤ TensorAdeq A where
  obj F := ⟨Q0 F, Q0_tensorAdequate F⟩
  map f := ObjectProperty.homMk (q0Map f)
  map_id F := ObjectProperty.hom_ext _ (q0_map_id F)
  map_comp f g := ObjectProperty.hom_ext _ (q0_map_comp f g)

@[simp] theorem coreflector_obj (F : ModuleValuedFunctor.bundled.{u, u} A) :
    ((coreflector A).obj F).obj = Q0 F := rfl

@[simp] theorem coreflector_map {F G : ModuleValuedFunctor.bundled.{u, u} A}
    (f : F ⟶ G) : ((coreflector A).map f).hom = q0Map f := rfl

/-- The counit is the specified colimit cocone map, not a map selected from an
existential coreflection assertion. -/
noncomputable def coreflectorCounit (A : CommRingCat.{u}) :
    coreflector A ⋙ ObjectProperty.ι (TensorAdequate (A := A)) ⟶ 𝟭 _ where
  app F := q0Counit F
  naturality F G f := q0Counit_naturality f

@[simp] theorem coreflectorCounit_app (F : ModuleValuedFunctor.bundled.{u, u} A) :
    (coreflectorCounit A).app F = q0Counit F := rfl

end ModuleValuedFunctor.TensorAdequate
