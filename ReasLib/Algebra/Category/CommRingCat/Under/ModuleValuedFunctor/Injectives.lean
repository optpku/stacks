module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Coreflection
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Injectives

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor.TensorAdequate

variable (A : CommRingCat.{u})

/-- The coreflector map is induced by postcomposition in the generator diagram. -/
noncomputable def coreflectorMap
    {F G : ModuleValuedFunctor.bundled.{u, u} A} (f : F ⟶ G) :
    (coreflectorObj F).obj ⟶ (coreflectorObj G).obj :=
  q0Map f

@[reassoc (attr := simp)] theorem coreflectorMap_counit
    {F G : ModuleValuedFunctor.bundled.{u, u} A} (f : F ⟶ G) :
    coreflectorMap A f ≫ coreflectorObjCounit G = coreflectorObjCounit F ≫ f :=
  q0Counit_naturality f

/-- Identity law for the map induced on the generator colimit. -/
@[simp] theorem coreflector_map_id (F : ModuleValuedFunctor.bundled.{u, u} A) :
    coreflectorMap A (𝟙 F) = 𝟙 (coreflectorObj F).obj :=
  q0_map_id F

/-- Composition law for the map induced on the generator colimit. -/
@[simp] theorem coreflector_map_comp
    {F G H : ModuleValuedFunctor.bundled.{u, u} A} (f : F ⟶ G) (g : G ⟶ H) :
    coreflectorMap A (f ≫ g) = coreflectorMap A f ≫ coreflectorMap A g :=
  q0_map_comp f g

/-- The underlying Hom equivalence uses the specified lift and counit. -/
noncomputable def coreflectorHomEquivValue
    (X : TensorAdeq A) (Y : ModuleValuedFunctor.bundled.{u, u} A) :
    (X.obj ⟶ Y) ≃ (X.obj ⟶ (coreflectorObj Y).obj) where
  toFun f := q0Lift X f
  invFun f := f ≫ coreflectorObjCounit Y
  left_inv f := q0Lift_counit X f
  right_inv f := q0Lift_comp_counit X f

/-- The canonical adjunction from the adequacy owner. -/
noncomputable def coreflectorAdjunction :
    ObjectProperty.ι (TensorAdequate (A := A)) ⊣ coreflector A :=
  inclusion_adjunction A

end ModuleValuedFunctor.TensorAdequate
