import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.SpaceRestriction

@[expose] public section
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Opposite
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.AlgebraicSpace
open scoped Bicategory

noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver.LQCohFbc

variable {S : Scheme.{u}} {X : GroupoidsOver S} [AlgebraicStack X]
variable {A B : AlgebraicSpace S} (h : A ⟶ B) (g : B.toGroupoids ⟶ X)

section ActualChartSquare
variable (V : smallEtaleSite B)
  (a : StructuredArrow (op ((etaleBaseChange h).obj V))
    (SpacesEtale.AtlasCharts.inclusion A).op)

/-- The reverse direct-image path of the actual geometric square. -/
def restrictionComparisonChartPushforwardIso
    (N : Modules (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)) :
    (Modules.pushforward h).obj ((Modules.pushforward
      (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
      (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj N) ≅
      (Modules.pushforward (X := ofOver V.left) (Y := B) V.hom).obj
        ((Modules.pushforward
          (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
          (Y := ofOver V.left)
          (ofOverMap (EtaleRingedTopos.schemeMap h V a))).obj N) :=
  (Modules.pushforwardComp
      (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
      (Y := A) (Z := B) (SmallEtale.AtlasCharts.object A a.right.unop).hom h).app N ≪≫
    (eqToIso (congrArg
      (fun t : ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left ⟶ B ↦
        Modules.pushforward t) (restrictionComparisonChartSquare h V a).symm)).app N ≪≫
    ((Modules.pushforwardComp
      (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
      (Y := ofOver V.left) (Z := B)
      (ofOverMap (EtaleRingedTopos.schemeMap h V a)) V.hom).app N).symm

/-- The square turns two atlas coordinates into one coordinate over the
other composite, using the actual geometric square for equality transport. -/
def restrictionComparisonChartRanCoordinate (W : smallEtaleSite B)
    (b : StructuredArrow (op ((etaleBaseChange h).obj W))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (c : StructuredArrow
      (op ((etaleBaseChange
        (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
        (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
          (SmallEtale.AtlasCharts.object A b.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op) :
    StructuredArrow
      (op ((etaleBaseChange
        (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
        (Y := B) (ofOverMap (EtaleRingedTopos.schemeMap h V a) ≫ V.hom)).obj W))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op :=
  StructuredArrow.mk (Y := c.right)
    (Modules.pushforwardCompositeChart
      (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
      (Y := A) (Z := B) (SmallEtale.AtlasCharts.object A a.right.unop).hom h
      (W := W) (P := SmallEtale.AtlasCharts.object A b.right.unop)
      (R := SmallEtale.AtlasCharts.object
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) c.right.unop)
      b.hom.unop c.hom.unop ≫
      eqToHom (congrArg
        (fun t : ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left ⟶ B ↦
          (etaleBaseChange t).obj W)
        (restrictionComparisonChartSquare h V a).symm)).op

/-- The same coordinate presented in the all-scheme-chart comma category. -/
def restrictionComparisonChartSectionCoordinate (W : smallEtaleSite B)
    (b : StructuredArrow (op ((etaleBaseChange h).obj W))
      (SpacesEtale.AtlasCharts.inclusion A).op)
    (c : StructuredArrow
      (op ((etaleBaseChange
        (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
        (Y := A) (SmallEtale.AtlasCharts.object A a.right.unop).hom).obj
          (SmallEtale.AtlasCharts.object A b.right.unop)))
      (SpacesEtale.AtlasCharts.inclusion
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op) :
    StructuredArrow
      (op ((etaleBaseChange
        (X := ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)
        (Y := B) (ofOverMap (EtaleRingedTopos.schemeMap h V a) ≫ V.hom)).obj W))
      (smallEtaleToSpaces
        (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left)).op :=
  StructuredArrow.mk
    (Y := op (SmallEtale.AtlasCharts.object
      (ofOver (SmallEtale.AtlasCharts.object A a.right.unop).left) c.right.unop))
    (restrictionComparisonChartRanCoordinate h V a W b c).hom

end ActualChartSquare
end AlgebraicGeometry.GroupoidsOver.LQCohFbc
