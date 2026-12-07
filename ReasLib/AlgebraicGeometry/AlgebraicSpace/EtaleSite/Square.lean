module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
import Mathlib.Tactic.CrossRefAttribute

/-!
# Commutative squares of étale schemes over a morphism of algebraic spaces

An object of the small étale site of an algebraic space is a scheme étale over that space. An
`f`-square records a morphism of schemes `g : U ⟶ V` making the evident square over `f` commute.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A commutative square of schemes étale over a morphism `f : X ⟶ Y` of algebraic spaces: the
left edge is an object of `smallEtaleSite X`, the right edge is an object of `smallEtaleSite Y`,
and `map` is a morphism of schemes over `S` making the square commute. -/
@[stacks 03G3 "commutative squares indexing an f-map"]
structure EtaleSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) where
  /-- The object `U` of the small étale site of `X`. -/
  left : smallEtaleSite X
  /-- The object `V` of the small étale site of `Y`. -/
  right : smallEtaleSite Y
  /-- The morphism of schemes over `S` from `U` to `V`. -/
  map : left.left ⟶ right.left
  /-- The square `U ⟶ X`, `V ⟶ Y`, `U ⟶ V` commutes with `f`. -/
  w : left.hom ≫ f = ofOverMap map ≫ right.hom

namespace EtaleSquare

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}

/-- A geometric square is determined by its charts and its underlying scheme morphism. -/
@[ext]
theorem ext {sq sq' : EtaleSquare f} (hleft : sq.left = sq'.left)
    (hright : sq.right = sq'.right) (hmap : HEq sq.map sq'.map) : sq = sq' :=
  by
  cases sq
  cases sq'
  cases hleft
  cases hright
  cases hmap
  rfl

/-- Construct the geometric square from charts in the representably étale site. The chart
comparison changes only the étaleness proof and preserves the schemes and their map. -/
def ofCanonicalCharts (U : SmallEtale.site X) (V : SmallEtale.site Y)
    (g : U.left ⟶ V.left) (comm : yoneda.map g ≫ V.hom = U.hom ≫ f) :
    EtaleSquare f where
  left := (SmallEtale.toPresentation X).obj U
  right := (SmallEtale.toPresentation Y).obj V
  map := g
  w := comm.symm

/-- The source chart of a square constructed from canonical-site charts is its presentation. -/
@[simp]
theorem ofCanonicalCharts_left (U : SmallEtale.site X) (V : SmallEtale.site Y)
    (g : U.left ⟶ V.left) (comm : yoneda.map g ≫ V.hom = U.hom ≫ f) :
    (ofCanonicalCharts U V g comm).left = (SmallEtale.toPresentation X).obj U := rfl

/-- The target chart of a square constructed from canonical-site charts is its presentation. -/
@[simp]
theorem ofCanonicalCharts_right (U : SmallEtale.site X) (V : SmallEtale.site Y)
    (g : U.left ⟶ V.left) (comm : yoneda.map g ≫ V.hom = U.hom ≫ f) :
    (ofCanonicalCharts U V g comm).right = (SmallEtale.toPresentation Y).obj V := rfl

/-- Passing to the presentation preserves the scheme morphism of the square. -/
@[simp]
theorem ofCanonicalCharts_map (U : SmallEtale.site X) (V : SmallEtale.site Y)
    (g : U.left ⟶ V.left) (comm : yoneda.map g ≫ V.hom = U.hom ≫ f) :
    (ofCanonicalCharts U V g comm).map = g := rfl

/-- Returning the source chart to the representably étale site recovers the original chart. -/
@[simp]
theorem ofCanonicalCharts_fromPresentation_left (U : SmallEtale.site X)
    (V : SmallEtale.site Y) (g : U.left ⟶ V.left)
    (comm : yoneda.map g ≫ V.hom = U.hom ≫ f) :
    (SmallEtale.fromPresentation X).obj (ofCanonicalCharts U V g comm).left = U :=
  SmallEtale.fromPresentation_obj_toPresentation_obj U

/-- Returning the target chart to the representably étale site recovers the original chart. -/
@[simp]
theorem ofCanonicalCharts_fromPresentation_right (U : SmallEtale.site X)
    (V : SmallEtale.site Y) (g : U.left ⟶ V.left)
    (comm : yoneda.map g ≫ V.hom = U.hom ≫ f) :
    (SmallEtale.fromPresentation Y).obj (ofCanonicalCharts U V g comm).right = V :=
  SmallEtale.fromPresentation_obj_toPresentation_obj V

/-- Reconstruct an `f`-square from a pair of étale scheme objects and a commuting morphism of
schemes over `S`. -/
def ofSchemeMap (U : smallEtaleSite X) (V : smallEtaleSite Y) (g : U.left ⟶ V.left)
    (w : U.hom ≫ f = ofOverMap g ≫ V.hom) : EtaleSquare f where
  left := U
  right := V
  map := g
  w := w

/-- The left object of `ofSchemeMap U V g w` is `U`. -/
@[simp]
theorem ofSchemeMap_left (U : smallEtaleSite X) (V : smallEtaleSite Y) (g : U.left ⟶ V.left)
    (w : U.hom ≫ f = ofOverMap g ≫ V.hom) : (ofSchemeMap U V g w).left = U :=
  rfl

/-- The right object of `ofSchemeMap U V g w` is `V`. -/
@[simp]
theorem ofSchemeMap_right (U : smallEtaleSite X) (V : smallEtaleSite Y) (g : U.left ⟶ V.left)
    (w : U.hom ≫ f = ofOverMap g ≫ V.hom) : (ofSchemeMap U V g w).right = V :=
  rfl

/-- The underlying scheme morphism of `ofSchemeMap U V g w` is `g`. -/
@[simp]
theorem ofSchemeMap_map (U : smallEtaleSite X) (V : smallEtaleSite Y) (g : U.left ⟶ V.left)
    (w : U.hom ≫ f = ofOverMap g ≫ V.hom) : (ofSchemeMap U V g w).map = g :=
  rfl

/-- `ofSchemeMap U V g w` has charts `U`, `V`, scheme morphism `g`, and commutes over `f`. -/
theorem ofSchemeMap_spec (U : smallEtaleSite X) (V : smallEtaleSite Y) (g : U.left ⟶ V.left)
    (w : U.hom ≫ f = ofOverMap g ≫ V.hom) :
    (ofSchemeMap U V g w).left = U ∧ (ofSchemeMap U V g w).right = V ∧
      (ofSchemeMap U V g w).map = g ∧
        (ofSchemeMap U V g w).left.hom ≫ f =
          ofOverMap (ofSchemeMap U V g w).map ≫ (ofSchemeMap U V g w).right.hom :=
  ⟨rfl, rfl, rfl, w⟩

set_option backward.isDefEq.respectTransparency false in
/-- The restricted square over `f` obtained from an extended étale diagram still commutes. -/
theorem restrict_w {U' : smallEtaleSite X} {V' : smallEtaleSite Y} (sq : EtaleSquare f)
    (i : U' ⟶ sq.left) (j : V' ⟶ sq.right) (g' : U'.left ⟶ V'.left)
    (hij : i.left ≫ sq.map = g' ≫ j.left) :
    U'.hom ≫ f = ofOverMap g' ≫ V'.hom :=
  by
  have hi : yoneda.map i.left ≫ sq.left.hom = U'.hom := smallEtaleSite.w i
  have hj : yoneda.map j.left ≫ sq.right.hom = V'.hom := smallEtaleSite.w j
  have h₁ := congrArg (fun k => k ≫ f) hi.symm
  have h₂ := Category.assoc (yoneda.map i.left) sq.left.hom f
  have h₃ := congrArg (fun k => yoneda.map i.left ≫ k) sq.w
  have h₄ := (Category.assoc (yoneda.map i.left) (yoneda.map sq.map) sq.right.hom).symm
  have h₅ := congrArg (fun (k : ofOver U'.left ⟶ ofOver sq.right.left) => k ≫ sq.right.hom)
    (yoneda.map_comp i.left sq.map).symm
  have h₆ := congrArg (fun k => yoneda.map k ≫ sq.right.hom) hij
  have h₇ := congrArg (fun (k : ofOver U'.left ⟶ ofOver sq.right.left) => k ≫ sq.right.hom)
    (yoneda.map_comp g' j.left)
  have h₈ := Category.assoc (yoneda.map g') (yoneda.map j.left) sq.right.hom
  have h₉ := congrArg (fun k => yoneda.map g' ≫ k) hj
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans (h₆.trans (h₇.trans
    (h₈.trans h₉)))))))

/-- The `f`-square obtained by restricting along morphisms `U' ⟶ U` and `V' ⟶ V` in the small
étale sites, using a compatible scheme morphism `g' : U' ⟶ V'`. -/
def restrict {U' : smallEtaleSite X} {V' : smallEtaleSite Y} (sq : EtaleSquare f)
    (i : U' ⟶ sq.left) (j : V' ⟶ sq.right) (g' : U'.left ⟶ V'.left)
    (hij : i.left ≫ sq.map = g' ≫ j.left) : EtaleSquare f :=
  ofSchemeMap U' V' g' (restrict_w sq i j g' hij)

/-- The left object of a restricted square is the source of the restriction morphism into `U`. -/
@[simp]
theorem restrict_left {U' : smallEtaleSite X} {V' : smallEtaleSite Y} (sq : EtaleSquare f)
    (i : U' ⟶ sq.left) (j : V' ⟶ sq.right) (g' : U'.left ⟶ V'.left)
    (hij : i.left ≫ sq.map = g' ≫ j.left) : (sq.restrict i j g' hij).left = U' :=
  rfl

/-- The right object of a restricted square is the source of the restriction morphism into `V`. -/
@[simp]
theorem restrict_right {U' : smallEtaleSite X} {V' : smallEtaleSite Y} (sq : EtaleSquare f)
    (i : U' ⟶ sq.left) (j : V' ⟶ sq.right) (g' : U'.left ⟶ V'.left)
    (hij : i.left ≫ sq.map = g' ≫ j.left) : (sq.restrict i j g' hij).right = V' :=
  rfl

/-- The scheme morphism of a restricted square is the given compatible map `g'`. -/
@[simp]
theorem restrict_map {U' : smallEtaleSite X} {V' : smallEtaleSite Y} (sq : EtaleSquare f)
    (i : U' ⟶ sq.left) (j : V' ⟶ sq.right) (g' : U'.left ⟶ V'.left)
    (hij : i.left ≫ sq.map = g' ≫ j.left) : (sq.restrict i j g' hij).map = g' :=
  rfl

/-- For a square over the identity of `X`, the scheme morphism `U ⟶ V` is a triangle over `X`. -/
theorem homMk_w {X : AlgebraicSpace S} (sq : EtaleSquare (𝟙 X)) :
    ofOverMap sq.map ≫ sq.right.hom = sq.left.hom :=
  sq.w.symm.trans (Category.comp_id sq.left.hom)

/-- The morphism in `smallEtaleSite X` from the left object of an identity square to the right
object, with underlying scheme map `sq.map`. -/
def homMk {X : AlgebraicSpace S} (sq : EtaleSquare (𝟙 X)) : sq.left ⟶ sq.right :=
  MorphismProperty.CostructuredArrow.homMk sq.map trivial (homMk_w sq)

/-- The underlying morphism of schemes of `homMk sq` is `sq.map`. -/
@[simp]
theorem homMk_left {X : AlgebraicSpace S} (sq : EtaleSquare (𝟙 X)) :
    (homMk sq).left = sq.map :=
  rfl

end EtaleSquare

end AlgebraicGeometry.AlgebraicSpace
