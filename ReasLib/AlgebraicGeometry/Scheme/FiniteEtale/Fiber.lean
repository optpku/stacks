module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Fiber.Lifts
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

/-- The forgetful functor from finite étale schemes over a scheme to étale schemes over it. -/
abbrev toEtale (X : Scheme.{u}) : FiniteEtale X ⥤ X.Etale :=
  MorphismProperty.Over.changeProp X inf_le_right le_rfl

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- The set-valued geometric-fiber functor at a specified geometric point. -/
noncomputable def fiber [IsAlgClosed K] (point : Spec (.of K) ⟶ X) : FiniteEtale X ⥤ Type u :=
  toEtale X ⋙ (Scheme.pointSmallEtale point).fiber

/-- The étale-point fiber is the common functor of actual lifts. -/
theorem fiber_eq_lifts [IsAlgClosed K] (point : Spec (.of K) ⟶ X) :
    fiber point = Scheme.finiteEtaleFiberType point := rfl

/-- The geometric fiber of a finite étale scheme is finite. -/
instance fiber_obj_finite [IsAlgClosed K] (point : Spec (.of K) ⟶ X) (Y : FiniteEtale X) :
    Finite ((fiber point).obj Y) :=
  Scheme.finiteEtaleFiberType_finite point Y

/-- The geometric-fiber functor lifted to the category of finite sets. -/
noncomputable def finiteFiber [IsAlgClosed K] (point : Spec (.of K) ⟶ X) :
    FiniteEtale X ⥤ FintypeCat.{u} :=
  ObjectProperty.lift Finite (fiber point) (fiber_obj_finite point)

/-- The algebraically closed facade retains the common finite-set lift. -/
theorem finiteFiber_eq_lifts [IsAlgClosed K] (point : Spec (.of K) ⟶ X) :
    finiteFiber point = Scheme.finiteEtaleLiftFiber point := rfl

/-- The finite-set lift retains the canonical étale-point fiber carrier. -/
theorem finiteFiber_obj [IsAlgClosed K] (point : Spec (.of K) ⟶ X) (Y : FiniteEtale X) :
    ((finiteFiber point).obj Y).obj =
      (Scheme.pointSmallEtale point).fiber.obj ((toEtale X).obj Y) := rfl

/-- The finite-set lift acts on geometric fibers by the canonical étale-point map. -/
theorem finiteFiber_map_apply [IsAlgClosed K] (point : Spec (.of K) ⟶ X)
    {Y Z : FiniteEtale X} (morphism : Y ⟶ Z) (element : (fiber point).obj Y) :
    ((finiteFiber point).map morphism) element =
      (Scheme.pointSmallEtale point).fiber.map ((toEtale X).map morphism) element := rfl

end AlgebraicGeometry.Scheme.FiniteEtale
