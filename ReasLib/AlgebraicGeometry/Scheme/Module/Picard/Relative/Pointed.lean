module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Graph.Cartier
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Group

/-! Pointed relative Picard functors.

The distinguished class is obtained from the actual graph of the chosen section.  Its
pullbacks are then used to normalize Picard sections by tensoring with the inverse
class; no object or inverse is selected by choice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RelativePicard

variable {S : Scheme.{u}}

/-- A pointed `S`-scheme is a scheme over `S` together with an `S`-section. -/
structure Pointed (X : Over S) where
  point : (⊤_ (Over S)) ⟶ X
  graph_cartier : IsEffectiveCartierDivisor (EffectiveCartierGraph.graph point)

namespace Pointed

variable {X : Over S} (P : Pointed X)

/-- The Picard class of the distinguished section graph over the base. -/
noncomputable def pointClass
    (P : Pointed X)
    :
    (presheaf X).obj (op (⊤_ (Over S))) :=
  EffectiveCartierGraph.graphPicardClass P.point P.graph_cartier

/-- The distinguished class pulled back to a test object. -/
noncomputable def baseSection
    (P : Pointed X)
    [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    (T : (Over S)ᵒᵖ) : (functor X).obj.obj T :=
  let u := (Scheme.fppfTopology.over S).toSheafify (presheaf X)
  let f : op (⊤_ (Over S)) ⟶ T := (terminal.from T.unop).op
  u.app T ((presheaf X).map f (pointClass P))

set_option backward.isDefEq.respectTransparency false in
/-- The distinguished section commutes with every change of test scheme. -/
theorem baseSection_naturality
    (P : Pointed X)
    [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {T U : (Over S)ᵒᵖ} (f : T ⟶ U) :
    (functor X).obj.map f (baseSection P T) = baseSection P U := by
  let η := (Scheme.fppfTopology.over S).toSheafify (presheaf X)
  change ((Scheme.fppfTopology.over S).sheafify (presheaf X)).map f
      (η.app T ((presheaf X).map (terminal.from T.unop).op (pointClass P))) =
    η.app U ((presheaf X).map (terminal.from U.unop).op (pointClass P))
  rw [← η.naturality_apply]
  have h := congrArg (fun g => g (pointClass P))
    ((presheaf X).map_comp (terminal.from T.unop).op f)
  change η.app U (_) = η.app U (_)
  have e : (terminal.from T.unop).op ≫ f = (terminal.from U.unop).op := by
    apply Quiver.Hom.unop_inj
    exact terminal.hom_ext _ _
  exact congrArg (η.app U) (by
    simpa only [CategoryTheory.comp_apply, e] using h.symm)

/-- Pointed normalization on sections of the fppf Picard functor. -/
noncomputable def normalize
    (P : Pointed X)
    [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {T : (Over S)ᵒᵖ} (x : (functor X).obj.obj T) : (functor X).obj.obj T :=
  let gx : (groupFunctor X).obj T := (groupFunctorForgetIso X).inv.app T x
  let gb : (groupFunctor X).obj T :=
    (groupFunctorForgetIso X).inv.app T (baseSection P T)
  (groupFunctorForgetIso X).hom.app T (gx * gb⁻¹)

set_option backward.isDefEq.respectTransparency false in
/-- The normalization is natural in the test scheme. -/
theorem normalize_naturality
    (P : Pointed X)
    [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {T U : (Over S)ᵒᵖ} (f : T ⟶ U)
    (x : (functor X).obj.obj T) :
    (functor X).obj.map f (normalize P x) = normalize P ((functor X).obj.map f x) := by
  unfold normalize
  rw [← (groupFunctorForgetIso X).hom.naturality_apply]
  change (groupFunctorForgetIso X).hom.app U
      (((groupFunctor X).map f).hom
        ((groupFunctorForgetIso X).inv.app T x *
          ((groupFunctorForgetIso X).inv.app T (baseSection P T))⁻¹)) = _
  rw [((groupFunctor X).map f).hom.map_mul, ((groupFunctor X).map f).hom.map_inv]
  have hx : ((groupFunctor X).map f).hom ((groupFunctorForgetIso X).inv.app T x) =
      (groupFunctorForgetIso X).inv.app U ((functor X).obj.map f x) := by
    simpa only [Functor.comp_map, ConcreteCategory.forget_map_eq_ofHom,
      TypeCat.ofHom_apply] using ((groupFunctorForgetIso X).inv.naturality_apply f x).symm
  have hb : ((groupFunctor X).map f).hom
      ((groupFunctorForgetIso X).inv.app T (baseSection P T)) =
      (groupFunctorForgetIso X).inv.app U (baseSection P U) := by
    calc
      _ = (groupFunctorForgetIso X).inv.app U
          ((functor X).obj.map f (baseSection P T)) := by
        simpa only [Functor.comp_map, ConcreteCategory.forget_map_eq_ofHom,
          TypeCat.ofHom_apply] using
          ((groupFunctorForgetIso X).inv.naturality_apply f (baseSection P T)).symm
      _ = _ := congrArg ((groupFunctorForgetIso X).inv.app U) (baseSection_naturality P f)
  rw [hx, hb]

/-- The functor-level natural transformation implementing pointed normalization. -/
noncomputable def normalizeNat
    (P : Pointed X)
    [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] :
    (functor X).obj ⟶ (functor X).obj where
  app T := TypeCat.ofHom (fun x => normalize P x)
  naturality := by
    intro U V f
    ext x
    simpa using (normalize_naturality P f x).symm

end Pointed

end AlgebraicGeometry.RelativePicard
