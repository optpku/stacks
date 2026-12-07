module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Realization of schemes as algebraic spaces

Schemes over `S` embed into algebraic spaces over `S`, with structural morphisms,
fibre-product projections, and product comparisons.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry CategoryTheory MonoidalCategory
open CartesianMonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-- The morphism of algebraic spaces represented by a morphism of schemes over `S`. -/
@[deprecated AlgebraicGeometry.AlgebraicSpace.ofOverMap (since := "2026-11-08")]
abbrev ofOverMap {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) : ofOver U ⟶ ofOver V :=
  AlgebraicGeometry.AlgebraicSpace.ofOverMap f

/-- The structural morphism from an algebraic space over `S` to `S` as an algebraic space. -/
def toBase {S : Scheme.{u}} (X : AlgebraicSpace S) : X ⟶ ofOver (Over.mk (𝟙 S)) where
  app T := ↾fun _ ↦ Over.homMk T.unop.hom
  naturality := by
    intro T T' f
    apply ConcreteCategory.hom_ext
    intro p
    exact Over.mkIdTerminal.hom_ext _ _

/-- Every morphism from an algebraic space over `S` to `S` equals `toBase`. -/
theorem eq_toBase {S : Scheme.{u}} {X : AlgebraicSpace S}
    (f : X ⟶ ofOver (Over.mk (𝟙 S))) : f = toBase X :=
  by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro p
    exact Over.mkIdTerminal.hom_ext _ _

/-- The functor sending a scheme over `S` to its associated algebraic space over `S`. -/
def ofOverSlice (S : Scheme.{u}) : Over S ⥤ Over (ofOver (Over.mk (𝟙 S))) where
  obj T := Over.mk (toBase (ofOver T))
  map f := Over.homMk (AlgebraicGeometry.AlgebraicSpace.ofOverMap f) (eq_toBase _)
  map_id T := by
    apply Over.OverMorphism.ext
    exact yoneda.map_id T
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact yoneda.map_comp f g

/-- The object map of `ofOverSlice S` is `Over.mk` of `toBase (ofOver T)`. -/
theorem ofOverSlice_obj (S : Scheme.{u}) (T : Over S) :
    (ofOverSlice S).obj T = Over.mk (toBase (ofOver T)) :=
  rfl

/-- The fibre product of `ofOver X` and `ofOver Y` over `S`, as an algebraic space over `S`. -/
def ofOverPullback {S : Scheme.{u}} (X Y : Over S) : AlgebraicSpace S :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOver
    (toBase (ofOver X)) (toBase (ofOver Y))
    (ofOver (Over.mk (𝟙 S))).isSheaf (ofOver (Over.mk (𝟙 S))).representableDiagonal

/-- `ofOverPullback X Y` is the sheaf fibre product of the `toBase` morphisms. -/
theorem ofOverPullback_eq {S : Scheme.{u}} (X Y : Over S) :
    ofOverPullback X Y =
      AlgebraicGeometry.AlgebraicSpace.pullbackOver
        (toBase (ofOver X)) (toBase (ofOver Y))
        (ofOver (Over.mk (𝟙 S))).isSheaf (ofOver (Over.mk (𝟙 S))).representableDiagonal :=
  rfl

/-- The comparison from the chosen fibre product of `toBase` maps to `ofOverPullback`. -/
def ofOverPullbackHom {S : Scheme.{u}} (X Y : Over S) :
    Limits.pullback (toBase (ofOver X)) (toBase (ofOver Y)) ⟶ ofOverPullback X Y :=
  AlgebraicGeometry.AlgebraicSpace.pullbackLift
    (toBase (ofOver X)) (toBase (ofOver Y))
    (pullback.fst _ _) (pullback.snd _ _) pullback.condition

/-- `ofOverPullbackHom X Y` is the mediating map induced by the chosen pullback projections. -/
theorem ofOverPullbackHom_eq {S : Scheme.{u}} (X Y : Over S) :
    ofOverPullbackHom X Y =
      AlgebraicGeometry.AlgebraicSpace.pullbackLift
        (toBase (ofOver X)) (toBase (ofOver Y))
        (pullback.fst _ _) (pullback.snd _ _) pullback.condition :=
  rfl

/-- The first projection of `ofOverPullback X Y`. -/
def ofOverPullbackFst {S : Scheme.{u}} (X Y : Over S) :
    ofOverPullback X Y ⟶ ofOver X :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverFst
    (toBase (ofOver X)) (toBase (ofOver Y))
    (ofOver (Over.mk (𝟙 S))).isSheaf (ofOver (Over.mk (𝟙 S))).representableDiagonal

/-- The second projection of `ofOverPullback X Y`. -/
def ofOverPullbackSnd {S : Scheme.{u}} (X Y : Over S) :
    ofOverPullback X Y ⟶ ofOver Y :=
  AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd
    (toBase (ofOver X)) (toBase (ofOver Y))
    (ofOver (Over.mk (𝟙 S))).isSheaf (ofOver (Over.mk (𝟙 S))).representableDiagonal

/-- The morphism `T ⟶ U` associated to a `T`-point of `ofOver U`. -/
def ofOverPoint {S : Scheme.{u}} {U : Over S} {T : (Over S)ᵒᵖ}
    (p : (ofOver U).functorOfPoints.obj T) : T.unop ⟶ U :=
  (yonedaEquiv.symm p).app (op T.unop) (𝟙 _)

/-- The identity `T`-point of `ofOver T`. -/
def ofOverIdPoint {S : Scheme.{u}} (T : Over S) :
    (ofOver T).functorOfPoints.obj (op T) :=
  yonedaEquiv (𝟙 (yoneda.obj T))

set_option backward.isDefEq.respectTransparency false in
/-- The comparison from the algebraic-space fibre product to `ofOver (X ⊗ Y)`. -/
def tensorComparison {S : Scheme.{u}} (X Y : Over S) :
    ofOverPullback X Y ⟶ ofOver (X ⊗ Y) where
  app T := ↾fun p ↦
    (AlgebraicGeometry.AlgebraicSpace.ofOverMap
      (lift (ofOverPoint ((ofOverPullbackFst X Y).app T p))
        (ofOverPoint ((ofOverPullbackSnd X Y).app T p)))).app T
      (ofOverIdPoint T.unop)
  naturality := by
    intro T T' f
    apply ConcreteCategory.hom_ext
    intro p
    simpa [ofOverPoint, ofOverIdPoint, AlgebraicGeometry.AlgebraicSpace.ofOverMap,
      yonedaEquiv, comp_lift] using
      congrArg₂ (fun (a : T'.unop ⟶ X) (b : T'.unop ⟶ Y) ↦ lift a b)
        ((ofOverPullbackFst X Y).naturality_apply f p)
        ((ofOverPullbackSnd X Y).naturality_apply f p)

/-- The component of `tensorComparison X Y` at a test scheme. -/
theorem tensorComparison_app {S : Scheme.{u}} (X Y : Over S) (T : (Over S)ᵒᵖ)
    (p : (ofOverPullback X Y).functorOfPoints.obj T) :
    (tensorComparison X Y).app T p =
      (AlgebraicGeometry.AlgebraicSpace.ofOverMap
        (lift (ofOverPoint ((ofOverPullbackFst X Y).app T p))
          (ofOverPoint ((ofOverPullbackSnd X Y).app T p)))).app T
        (ofOverIdPoint T.unop) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.SchemeRealization
