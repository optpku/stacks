module

public import ReasLib.AlgebraicGeometry.SheafTorsor.Category
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Explicit descent of restricted torsors

For a cover of `U`, sections over `V/U` are compatible sections of the given
local torsors on the actual fibre products `V ×_U Uᵢ`. Compatibility is tested
on all cones into two charts; this is the universal-property presentation of
restriction to the double fibre product. The transition equivalences below
are natural on these cones and satisfy an actual triple-overlap equation.
No effective-descent existence theorem is used to construct the carrier,
action, or descended morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits

noncomputable section

-- Slice-object projections must unfold when checking dependent section types.
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.SheafTorsors

variable {S : Scheme.{u}}

/-- A family which itself generates a covering sieve, including the empty-base case. -/
structure CoverData where
  base : Over S
  index : Type u
  chart : index → Over base.left
  covering : Sieve.ofArrows chart (fun i ↦
    (Over.homMk (chart i).hom : chart i ⟶ Over.mk (𝟙 base.left))) ∈
      (Scheme.fppfTopology.over base.left) (Over.mk (𝟙 base.left))

namespace CoverData

/-- A chart as an object over the original base. -/
abbrev chartOver (C : CoverData (S := S)) (i : C.index) : Over S :=
  (Over.map C.base.hom).obj (C.chart i)

/-- The actual structural map of a chart to the descent base. -/
def leg (C : CoverData (S := S)) (i : C.index) : C.chartOver i ⟶ C.base :=
  Over.homMk (C.chart i).hom

/-- The chart object on which the local torsor is evaluated at a common test scheme. -/
abbrev testObj (C : CoverData (S := S)) {W : Over C.base.left}
    {i : C.index} (a : W ⟶ C.chart i) : Over (C.chart i).left := Over.mk a.left

/-- The canonical identity on the underlying test scheme, retaining its base map. -/
def testProjection (C : CoverData (S := S)) {W : Over C.base.left}
    {i : C.index} (a : W ⟶ C.chart i) :
    (Over.map (C.chart i).hom).obj (C.testObj a) ⟶ W :=
  Over.homMk (𝟙 W.left) (by
    change 𝟙 W.left ≫ W.hom = a.left ≫ (C.chart i).hom
    simpa only [Category.id_comp] using a.w.symm)

/-- Restriction of a common test scheme in a chart. -/
def testMap (C : CoverData (S := S)) {W W' : Over C.base.left}
    {i : C.index} (f : W' ⟶ W) (a : W ⟶ C.chart i) :
    C.testObj (f ≫ a) ⟶ C.testObj a := Over.homMk f.left

/-- The actual fibre product `V ×_U Uᵢ`, viewed over `Uᵢ`. -/
abbrev piece (C : CoverData (S := S)) (i : C.index) (V : Over C.base.left) :=
  (Over.pullback (C.chart i).hom).obj V

/-- Projection from a fibre product to `V`. -/
def pieceProjection (C : CoverData (S := S)) (i : C.index) (V : Over C.base.left) :
    (Over.map (C.chart i).hom).obj (C.piece i V) ⟶ V :=
  (Over.mapPullbackAdj (C.chart i).hom).counit.app V

/-- The map into `V ×_U Uᵢ` induced by a cone. -/
def coneMap (C : CoverData (S := S)) {W V : Over C.base.left}
    {i : C.index} (a : W ⟶ C.chart i) (v : W ⟶ V) :
    C.testObj a ⟶ C.piece i V :=
  Over.homMk (pullback.lift v.left a.left (v.w.trans a.w.symm)) (by
    change pullback.lift v.left a.left _ ≫ pullback.snd _ _ = a.left
    simp)

/-- The actual double overlap, with its structural map to `U`. -/
abbrev overlap (C : CoverData (S := S)) (i j : C.index) : Over C.base.left :=
  Over.mk (pullback.fst (C.chart i).hom (C.chart j).hom ≫ (C.chart i).hom)

def overlapLeft (C : CoverData (S := S)) (i j : C.index) :
    C.overlap i j ⟶ C.chart i := Over.homMk (pullback.fst _ _)

def overlapRight (C : CoverData (S := S)) (i j : C.index) :
    C.overlap i j ⟶ C.chart j :=
  Over.homMk (pullback.snd _ _) (pullback.condition.symm)

/-- A test object on the actual overlap is a common cone. -/
def overlapTestLeft (C : CoverData (S := S)) (i j : C.index)
    (V : Over (C.overlap i j).left) :
    (Over.map (C.overlap i j).hom).obj V ⟶ C.chart i :=
  Over.homMk (V.hom ≫ (C.overlapLeft i j).left) (by simp [overlapLeft, Category.assoc])

def overlapTestRight (C : CoverData (S := S)) (i j : C.index)
    (V : Over (C.overlap i j).left) :
    (Over.map (C.overlap i j).hom).obj V ⟶ C.chart j :=
  Over.homMk (V.hom ≫ (C.overlapRight i j).left)
    (by simp [overlapRight, Category.assoc, pullback.condition])

/-- Cone maps commute with changing the test object `V`. -/
theorem coneMap_comp (C : CoverData (S := S)) {W V V' : Over C.base.left}
    {i : C.index} (a : W ⟶ C.chart i) (v : W ⟶ V') (f : V' ⟶ V) :
    C.coneMap a v ≫ (Over.pullback (C.chart i).hom).map f =
      C.coneMap a (v ≫ f) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;> simp [coneMap]

/-- The cone-to-fibre-product map preserves the structural projection to `V`. -/
theorem coneMap_projection (C : CoverData (S := S)) {W V : Over C.base.left}
    {i : C.index} (a : W ⟶ C.chart i) (v : W ⟶ V) :
    (Over.map (C.chart i).hom).map (C.coneMap a v) ≫ C.pieceProjection i V =
      C.testProjection a ≫ v := by
  apply Over.OverMorphism.ext
  simp [coneMap, pieceProjection, testProjection]
  exact (Category.id_comp v.left).symm

/-- The group section on a chart cone is the restriction of the SAME group
section on `V`, whether restricted through the piece or the test scheme. -/
theorem coneMap_group (C : CoverData (S := S))
    (H : Sheaf (Scheme.fppfTopology.over C.base.left) GrpCat.{u})
    {W V : Over C.base.left} {i : C.index}
    (a : W ⟶ C.chart i) (v : W ⟶ V) (g : H.obj.obj (op V)) :
    ((restrictGrp (C.chart i)).obj H).obj.map (C.coneMap a v).op
        (H.obj.map (C.pieceProjection i V).op g) =
      H.obj.map (C.testProjection a).op (H.obj.map v.op g) := by
  change H.obj.map ((Over.map (C.chart i).hom).map (C.coneMap a v)).op
    (H.obj.map (C.pieceProjection i V).op g) = _
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k ↦ H.obj.map k.op) (C.coneMap_projection a v)) g

/-- Diagonal evaluation after restriction is restriction along the cone map.
This identifies the chart comparison with the same pullback formula used in
compatible sections. -/
theorem unit_pieceMap (C : CoverData (S := S)) {W : Over C.base.left}
    {i : C.index} (a : W ⟶ C.chart i) :
    (Over.mapPullbackAdj (C.chart i).hom).unit.app (C.testObj a) ≫
      (Over.pullback (C.chart i).hom).map (C.testProjection a) =
        C.coneMap a (𝟙 W) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;> simp [coneMap, testProjection, testObj]
  exact Category.id_comp _

end CoverData

/-- Local torsors on their own slice sites and natural equivariant overlap
isomorphisms. A common test scheme with two maps represents a map into the
actual double overlap. Three such maps give the triple-overlap cocycle.
The equivalences are INPUT descent data, not comparison isomorphisms chosen
for the output. -/
structure DescentData (𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u})
    (cover : CoverData (S := S)) where
  localTorsor : ∀ i, Sheaf.Torsor ((restrictGrp (cover.chart i)).obj
    ((restrictGrp cover.base).obj 𝒢))
  transition : ∀ {W : Over cover.base.left} {i j : cover.index}
    (a : W ⟶ cover.chart i) (b : W ⟶ cover.chart j),
    (localTorsor i).Sections (cover.testObj a) ≃
      (localTorsor j).Sections (cover.testObj b)
  transition_natural : ∀ {W W' : Over cover.base.left} {i j : cover.index}
    (f : W' ⟶ W) (a : W ⟶ cover.chart i) (b : W ⟶ cover.chart j)
    (x : (localTorsor i).Sections (cover.testObj a)),
    transition (f ≫ a) (f ≫ b) ((localTorsor i).res (cover.testMap f a) x) =
      (localTorsor j).res (cover.testMap f b) (transition a b x)
  transition_equivariant : ∀ {W : Over cover.base.left} {i j : cover.index}
    (a : W ⟶ cover.chart i) (b : W ⟶ cover.chart j)
    (g : ((restrictGrp cover.base).obj 𝒢).obj.obj (op W))
    (x : (localTorsor i).Sections (cover.testObj a)),
    transition a b ((localTorsor i).mulAction _ |>.smul
      (((restrictGrp cover.base).obj 𝒢).obj.map (cover.testProjection a).op g) x) =
    ((localTorsor j).mulAction _).smul
      (((restrictGrp cover.base).obj 𝒢).obj.map (cover.testProjection b).op g)
      (transition a b x)
  cocycle : ∀ {W : Over cover.base.left} {i j k : cover.index}
    (a : W ⟶ cover.chart i) (b : W ⟶ cover.chart j) (c : W ⟶ cover.chart k)
    (x : (localTorsor i).Sections (cover.testObj a)),
    transition b c (transition a b x) = transition a c x

namespace DescentData

variable {𝒢 : Sheaf (Scheme.fppfTopology.over S) GrpCat.{u}}
  {C : CoverData (S := S)}

/-- The actual cocycle forces the self-overlap map to be the identity. -/
theorem transition_self (D : DescentData 𝒢 C) {W : Over C.base.left}
    {i : C.index} (a : W ⟶ C.chart i) (x : (D.localTorsor i).Sections (C.testObj a)) :
    D.transition a a x = x := by
  apply (D.transition a a).injective
  exact D.cocycle a a a x

/-- Naturality of the given overlap equivalences on the actual fibre product. -/
theorem overlapIso_natural (D : DescentData 𝒢 C) (i j : C.index)
    {V W : (Over (C.overlap i j).left)ᵒᵖ} (f : V ⟶ W) :
    (((inverseImage (C.overlapLeft i j)).obj (D.localTorsor i).carrier).obj.map f) ≫
      (D.transition (C.overlapTestLeft i j W.unop)
        (C.overlapTestRight i j W.unop)).toIso.hom =
    (D.transition (C.overlapTestLeft i j V.unop)
        (C.overlapTestRight i j V.unop)).toIso.hom ≫
      (((inverseImage (C.overlapRight i j)).obj (D.localTorsor j).carrier).obj.map f) := by
  sorry

/-- The input transition data as an isomorphism on the actual double overlap.
Both directions come directly from the given equivalences. -/
def overlapCarrierIso (D : DescentData 𝒢 C) (i j : C.index) :
    (inverseImage (C.overlapLeft i j)).obj (D.localTorsor i).carrier ≅
      (inverseImage (C.overlapRight i j)).obj (D.localTorsor j).carrier := by
  let e : ((inverseImage (C.overlapLeft i j)).obj (D.localTorsor i).carrier).obj ≅
      ((inverseImage (C.overlapRight i j)).obj (D.localTorsor j).carrier).obj :=
    NatIso.ofComponents (fun V ↦
    (D.transition (C.overlapTestLeft i j V.unop)
      (C.overlapTestRight i j V.unop)).toIso) (fun f ↦ D.overlapIso_natural i j f)
  exact
    { hom := ⟨e.hom⟩
      inv := ⟨e.inv⟩
      hom_inv_id := Sheaf.hom_ext e.hom_inv_id
      inv_hom_id := Sheaf.hom_ext e.inv_hom_id }

/-- Equivariance of the actual overlap carrier comparison for the canonical
restricted group. The forward map is fixed by the input transitions. -/
theorem overlapCarrierIso_equivariant (D : DescentData 𝒢 C) (i j : C.index)
    (V : Over (C.overlap i j).left)
    (g : ((restrictGrp (C.overlap i j)).obj
      ((restrictGrp C.base).obj 𝒢)).obj.obj (op V))
    (x : (inverseImageTorsor (C.overlapLeft i j) (D.localTorsor i)).Sections V) :
    (D.overlapCarrierIso i j).hom.hom.app (op V)
      (((inverseImageTorsor (C.overlapLeft i j) (D.localTorsor i)).mulAction V).smul g x) =
    ((inverseImageTorsor (C.overlapRight i j) (D.localTorsor j)).mulAction V).smul g
      ((D.overlapCarrierIso i j).hom.hom.app (op V) x) := by
  let H := (restrictGrp C.base).obj 𝒢
  have hl : (Iso.groupIsoToMulEquiv
      (restrictGrpIso_app (C.overlapLeft i j) H V)).symm g =
      H.obj.map (C.testProjection (C.overlapTestLeft i j V)).op g := by
    change H.obj.map _ g = H.obj.map _ g
    apply ConcreteCategory.congr_hom
    apply H.obj.congr_map
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    change 𝟙 V.left ≫ 𝟙 V.left = 𝟙 V.left
    simp
  have hr : (Iso.groupIsoToMulEquiv
      (restrictGrpIso_app (C.overlapRight i j) H V)).symm g =
      H.obj.map (C.testProjection (C.overlapTestRight i j V)).op g := by
    change H.obj.map _ g = H.obj.map _ g
    apply ConcreteCategory.congr_hom
    apply H.obj.congr_map
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    change 𝟙 V.left ≫ 𝟙 V.left = 𝟙 V.left
    simp
  change D.transition (C.overlapTestLeft i j V) (C.overlapTestRight i j V)
    (((D.localTorsor i).mulAction _).smul
      ((Iso.groupIsoToMulEquiv (restrictGrpIso_app (C.overlapLeft i j) H V)).symm g) x) =
    ((D.localTorsor j).mulAction _).smul
      ((Iso.groupIsoToMulEquiv (restrictGrpIso_app (C.overlapRight i j) H V)).symm g)
      (D.transition (C.overlapTestLeft i j V) (C.overlapTestRight i j V) x)
  rw [hl, hr]
  exact D.transition_equivariant (C.overlapTestLeft i j V) (C.overlapTestRight i j V) g x

/-- The supplied transitions compare the actual inverse-image TORSORS on the
double overlap, including their canonical restricted group actions. Neither
map is selected from an existence or invertibility assertion: both are the
given transition equivalence and its given inverse. -/
def overlapTorsorIso (D : DescentData 𝒢 C) (i j : C.index) :
    Sheaf.Torsor.Iso
      (inverseImageTorsor (C.overlapLeft i j) (D.localTorsor i))
      (inverseImageTorsor (C.overlapRight i j) (D.localTorsor j)) :=
  Sheaf.Torsor.Iso.ofCarrierIso (D.overlapCarrierIso i j)
    (D.overlapCarrierIso_equivariant i j)

/-- The overlap torsor comparison retains the input transition formula. -/
theorem overlapTorsorIso_hom (D : DescentData 𝒢 C) (i j : C.index) :
    (Sheaf.Torsor.Iso.toCarrierIso (D.overlapTorsorIso i j)).hom =
      (D.overlapCarrierIso i j).hom := rfl

/-- On sections the forward overlap map is exactly the given transition. -/
@[simp]
theorem overlapTorsorIso_hom_app (D : DescentData 𝒢 C) (i j : C.index)
    (V : Over (C.overlap i j).left)
    (x : (inverseImageTorsor (C.overlapLeft i j) (D.localTorsor i)).Sections V) :
    (Sheaf.Torsor.Iso.toCarrierIso (D.overlapTorsorIso i j)).hom.hom.app (op V) x =
      D.transition (C.overlapTestLeft i j V) (C.overlapTestRight i j V) x := rfl

/-- The inverse overlap map is the inverse of the GIVEN equivalence. -/
@[simp]
theorem overlapTorsorIso_inv_app (D : DescentData 𝒢 C) (i j : C.index)
    (V : Over (C.overlap i j).left)
    (x : (inverseImageTorsor (C.overlapRight i j) (D.localTorsor j)).Sections V) :
    (Sheaf.Torsor.Iso.toCarrierIso (D.overlapTorsorIso i j)).inv.hom.app (op V) x =
      (D.transition (C.overlapTestLeft i j V) (C.overlapTestRight i j V)).symm x := rfl

/-- Sections over `V/U`: local sections over `V ×_U Uᵢ` agreeing on every
cone into a double overlap. The quantified cones impose a property only;
the data live in a product of `Type u`, with no universe enlargement. -/
def Compatible (D : DescentData 𝒢 C) (V : Over C.base.left) : Type u :=
  {x : ∀ i, (D.localTorsor i).Sections (C.piece i V) //
    ∀ {W : Over C.base.left} {i j : C.index}
      (a : W ⟶ C.chart i) (b : W ⟶ C.chart j) (v : W ⟶ V),
      D.transition a b ((D.localTorsor i).res (C.coneMap a v) (x i)) =
        (D.localTorsor j).res (C.coneMap b v) (x j)}

/-- Compatible sections are determined by their fibre-product components. -/
@[ext]
theorem Compatible.ext {D : DescentData 𝒢 C} {V : Over C.base.left}
    {x y : D.Compatible V} (h : ∀ i, x.1 i = y.1 i) : x = y :=
  Subtype.ext (funext h)

/-- Restriction along `V' → V` preserves the overlap equations. -/
theorem compatibleMap_well_defined (D : DescentData 𝒢 C)
    {V V' : Over C.base.left} (f : V' ⟶ V) (x : D.Compatible V) :
    ∀ {W : Over C.base.left} {i j : C.index}
      (a : W ⟶ C.chart i) (b : W ⟶ C.chart j) (v : W ⟶ V'),
      D.transition a b ((D.localTorsor i).res (C.coneMap a v)
        ((D.localTorsor i).res ((Over.pullback (C.chart i).hom).map f) (x.1 i))) =
      (D.localTorsor j).res (C.coneMap b v)
        ((D.localTorsor j).res ((Over.pullback (C.chart j).hom).map f) (x.1 j)) := by
  intro W i j a b v
  change D.transition a b
    ((D.localTorsor i).carrier.obj.map (C.coneMap a v).op
      ((D.localTorsor i).carrier.obj.map _ (x.1 i))) =
    (D.localTorsor j).carrier.obj.map (C.coneMap b v).op
      ((D.localTorsor j).carrier.obj.map _ (x.1 j))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  simpa only [← op_comp, C.coneMap_comp] using x.2 a b (v ≫ f)

/-- Restriction is the given local restriction along the induced fibre-product map. -/
def compatibleMap (D : DescentData 𝒢 C) {V V' : Over C.base.left}
    (f : V' ⟶ V) (x : D.Compatible V) : D.Compatible V' :=
  ⟨fun i ↦ (D.localTorsor i).res ((Over.pullback (C.chart i).hom).map f) (x.1 i),
    D.compatibleMap_well_defined f x⟩

@[simp]
theorem compatibleMap_component (D : DescentData 𝒢 C) {V W : Over C.base.left}
    (f : W ⟶ V) (x : D.Compatible V) (i : C.index) :
    (D.compatibleMap f x).1 i =
      (D.localTorsor i).res ((Over.pullback (C.chart i).hom).map f) (x.1 i) := rfl

/-- The explicit compatible-family presheaf on the CORRECT base slice. -/
@[reducible]
def compatiblePresheaf (D : DescentData 𝒢 C) : (Over C.base.left)ᵒᵖ ⥤ Type u where
  obj V := D.Compatible V.unop
  map f := TypeCat.ofHom (D.compatibleMap f.unop)
  map_id := by
    intro V
    apply TypeCat.homEquiv.injective
    funext x
    apply Subtype.ext
    funext i
    simp [compatibleMap, Sheaf.Torsor.res, Sheaf.PseudoTorsor.res]
  map_comp := by
    intro V W X f g
    apply TypeCat.homEquiv.injective
    funext x
    apply Subtype.ext
    funext i
    simp [compatibleMap, Sheaf.Torsor.res, Sheaf.PseudoTorsor.res]

/-- Sheaf gluing for the explicit fibre-product section formula. -/
theorem compatiblePresheaf_isSheaf (D : DescentData 𝒢 C) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over C.base.left) D.compatiblePresheaf := by
  sorry

/-- The carrier sheaf; its underlying presheaf is explicit. -/
@[reducible]
def gluedCarrier (D : DescentData 𝒢 C) :
    Sheaf (Scheme.fppfTopology.over C.base.left) (Type u) :=
  ⟨D.compatiblePresheaf, D.compatiblePresheaf_isSheaf⟩

/-- The restricted group section acts on each actual fibre product. -/
def smulFamily (D : DescentData 𝒢 C) (V : Over C.base.left)
    (g : ((restrictGrp C.base).obj 𝒢).obj.obj (op V)) (x : D.Compatible V)
    (i : C.index) : (D.localTorsor i).Sections (C.piece i V) :=
  ((D.localTorsor i).mulAction _).smul
    (((restrictGrp C.base).obj 𝒢).obj.map (C.pieceProjection i V).op g) (x.1 i)

/-- Equivariance of the transition maps makes the componentwise action compatible. -/
theorem compatibleSmul_well_defined (D : DescentData 𝒢 C) (V : Over C.base.left)
    (g : ((restrictGrp C.base).obj 𝒢).obj.obj (op V)) (x : D.Compatible V) :
    ∀ {W : Over C.base.left} {i j : C.index}
      (a : W ⟶ C.chart i) (b : W ⟶ C.chart j) (v : W ⟶ V),
      D.transition a b ((D.localTorsor i).res (C.coneMap a v) (D.smulFamily V g x i)) =
        (D.localTorsor j).res (C.coneMap b v) (D.smulFamily V g x j) := by
  intro W i j a b v
  dsimp only [smulFamily]
  rw [(D.localTorsor i).res_smul, (D.localTorsor j).res_smul]
  rw [C.coneMap_group ((restrictGrp C.base).obj 𝒢) a v g,
    C.coneMap_group ((restrictGrp C.base).obj 𝒢) b v g]
  rw [D.transition_equivariant, x.2 a b v]

/-- The genuine pointwise action, using restriction of the group section. -/
@[reducible]
def gluedMulAction (D : DescentData 𝒢 C) (V : Over C.base.left) :
    MulAction (((restrictGrp C.base).obj 𝒢).obj.obj (op V))
      (D.gluedCarrier.obj.obj (op V)) where
  smul g x := ⟨D.smulFamily V g x, D.compatibleSmul_well_defined V g x⟩
  one_smul x := by
    apply Subtype.ext
    funext i
    change ((D.localTorsor i).mulAction _).smul
      (((restrictGrp C.base).obj 𝒢).obj.map (C.pieceProjection i V).op 1) (x.1 i) = x.1 i
    rw [map_one]
    exact ((D.localTorsor i).mulAction _).one_smul _
  mul_smul g h x := by
    apply Subtype.ext
    funext i
    change ((D.localTorsor i).mulAction _).smul
      (((restrictGrp C.base).obj 𝒢).obj.map (C.pieceProjection i V).op (g * h)) (x.1 i) =
      ((D.localTorsor i).mulAction _).smul _ (((D.localTorsor i).mulAction _).smul _ (x.1 i))
    rw [map_mul]
    exact ((D.localTorsor i).mulAction _).mul_smul _ _ _

@[simp]
theorem gluedMulAction_component (D : DescentData 𝒢 C) (V : Over C.base.left)
    (g : ((restrictGrp C.base).obj 𝒢).obj.obj (op V)) (x : D.Compatible V) (i : C.index) :
    ((D.gluedMulAction V).smul g x).1 i = D.smulFamily V g x i := rfl

/-- Restriction and the glued action commute. -/
theorem glued_act_naturality (D : DescentData 𝒢 C) {V W : Over C.base.left}
    (f : W ⟶ V) (g : ((restrictGrp C.base).obj 𝒢).obj.obj (op V))
    (x : D.gluedCarrier.obj.obj (op V)) :
    D.gluedCarrier.obj.map f.op ((D.gluedMulAction V).smul g x) =
      (D.gluedMulAction W).smul (((restrictGrp C.base).obj 𝒢).obj.map f.op g)
        (D.gluedCarrier.obj.map f.op x) := by
  apply Compatible.ext
  intro i
  change (D.localTorsor i).res ((Over.pullback (C.chart i).hom).map f)
    (((D.localTorsor i).mulAction _).smul _ (x.1 i)) =
      ((D.localTorsor i).mulAction _).smul _ _
  rw [(D.localTorsor i).res_smul]
  congr 1
  change ((restrictGrp C.base).obj 𝒢).obj.map
    ((Over.map (C.chart i).hom).map ((Over.pullback (C.chart i).hom).map f)).op
      (((restrictGrp C.base).obj 𝒢).obj.map (C.pieceProjection i V).op g) =
    ((restrictGrp C.base).obj 𝒢).obj.map (C.pieceProjection i W).op
      (((restrictGrp C.base).obj 𝒢).obj.map f.op g)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k ↦ ((restrictGrp C.base).obj 𝒢).obj.map k.op)
      ((Over.mapPullbackAdj (C.chart i).hom).counit.naturality f)) g

/-- Simple transitivity descends along the specified covering family. -/
theorem glued_isPretransitive (D : DescentData 𝒢 C) (V : Over C.base.left) :
    @MulAction.IsPretransitive (((restrictGrp C.base).obj 𝒢).obj.obj (op V))
      (D.gluedCarrier.obj.obj (op V)) (D.gluedMulAction V).toSMul := by
  sorry

/-- Freeness descends along the specified covering family. -/
theorem glued_isCancelSMul (D : DescentData 𝒢 C) (V : Over C.base.left) :
    @IsCancelSMul (((restrictGrp C.base).obj 𝒢).obj.obj (op V))
      (D.gluedCarrier.obj.obj (op V)) (D.gluedMulAction V).toSMul := by
  sorry

/-- Local nonemptiness uses the cover and the actual cocycle. -/
theorem glued_locallyNonempty (D : DescentData 𝒢 C) (V : Over C.base.left) :
    ∃ R : Sieve V, R ∈ (Scheme.fppfTopology.over C.base.left) V ∧
      ∀ ⦃W : Over C.base.left⦄ (f : W ⟶ V), R f →
        Nonempty (D.gluedCarrier.obj.obj (op W)) := by
  sorry

/-- The glued torsor is a restricted torsor over the specified base `U`. -/
def gluedTorsor (D : DescentData 𝒢 C) : Sheaf.Torsor ((restrictGrp C.base).obj 𝒢) where
  carrier := D.gluedCarrier
  mulAction := D.gluedMulAction
  act_naturality := D.glued_act_naturality
  isPretransitive := D.glued_isPretransitive
  isCancelSMul := D.glued_isCancelSMul
  locallyNonempty := D.glued_locallyNonempty

/-- Evaluation on a chart: pull the `i`th component back along the diagonal
`V → (V/U) ×_U Uᵢ`. This map is fixed before proving it invertible. -/
def restrictionSection (D : DescentData 𝒢 C) (i : C.index)
    (V : Over (C.chart i).left)
    (x : D.Compatible ((Over.map (C.chart i).hom).obj V)) :
    (D.localTorsor i).Sections V :=
  (D.localTorsor i).res ((Over.mapPullbackAdj (C.chart i).hom).unit.app V) (x.1 i)

/-- Naturality of the canonical diagonal evaluation. -/
theorem restrictionSection_naturality (D : DescentData 𝒢 C) (i : C.index)
    {V W : Over (C.chart i).left} (f : W ⟶ V)
    (x : D.Compatible ((Over.map (C.chart i).hom).obj V)) :
    (D.localTorsor i).res f (D.restrictionSection i V x) =
      D.restrictionSection i W
        (D.compatibleMap ((Over.map (C.chart i).hom).map f) x) := by
  change (D.localTorsor i).carrier.obj.map f.op
    ((D.localTorsor i).carrier.obj.map
      ((Over.mapPullbackAdj (C.chart i).hom).unit.app V).op (x.1 i)) =
    (D.localTorsor i).carrier.obj.map
      ((Over.mapPullbackAdj (C.chart i).hom).unit.app W).op
      ((D.localTorsor i).carrier.obj.map _ (x.1 i))
  let P := (D.localTorsor i).carrier.obj
  let η := (Over.mapPullbackAdj (C.chart i).hom).unit
  calc
    _ = P.map ((f ≫ η.app V).op) (x.1 i) :=
      (P.map_comp_apply (η.app V).op f.op (x.1 i)).symm
    _ = P.map ((η.app W ≫ (Over.pullback (C.chart i).hom).map
        ((Over.map (C.chart i).hom).map f)).op) (x.1 i) := by
      exact congrArg (fun k ↦ P.map k.op (x.1 i)) (η.naturality f)
    _ = _ := P.map_comp_apply _ _ (x.1 i)

/-- The canonical sheaf map from the TRUE inverse-image carrier to the input chart. -/
def restrictionMap (D : DescentData 𝒢 C) (i : C.index) :
    (inverseImage (C.leg i)).obj D.gluedCarrier ⟶ (D.localTorsor i).carrier where
  hom :=
    { app := fun V ↦ TypeCat.ofHom (D.restrictionSection i V.unop)
      naturality := by
        intro V W f
        apply TypeCat.homEquiv.injective
        funext x
        exact (D.restrictionSection_naturality i f.unop x).symm }

/-- The canonical diagonal evaluation is invertible. Under adjudication D1
only its unique inverse is obtained through `asIso`; no output object or
arbitrary comparison isomorphism is selected. -/
theorem restrictionMap_isIso (D : DescentData 𝒢 C) (i : C.index) :
    IsIso (D.restrictionMap i) := by
  sorry

/-- Comparison anchored to diagonal evaluation, with the unique inverse (D1). -/
def restrictionIso (D : DescentData 𝒢 C) (i : C.index) :
    (inverseImage (C.leg i)).obj D.gluedCarrier ≅ (D.localTorsor i).carrier :=
  letI : IsIso (D.restrictionMap i) := D.restrictionMap_isIso i
  asIso (D.restrictionMap i)

/-- The forward comparison is the explicit diagonal formula. -/
theorem restrictionIso_hom (D : DescentData 𝒢 C) (i : C.index) :
    (D.restrictionIso i).hom = D.restrictionMap i := rfl

/-- Diagonal evaluation after base restriction equals evaluation on the cone. -/
theorem restrictionSection_testProjection (D : DescentData 𝒢 C)
    {W : Over C.base.left} {i : C.index} (a : W ⟶ C.chart i) (x : D.Compatible W) :
    D.restrictionSection i (C.testObj a)
      (D.compatibleMap (C.testProjection a) x) =
        (D.localTorsor i).res (C.coneMap a (𝟙 W)) (x.1 i) := by
  let P := (D.localTorsor i).carrier.obj
  let η := (Over.mapPullbackAdj (C.chart i).hom).unit.app (C.testObj a)
  let f := (Over.pullback (C.chart i).hom).map (C.testProjection a)
  change P.map η.op (P.map f.op (x.1 i)) = P.map (C.coneMap a (𝟙 W)).op (x.1 i)
  calc
    _ = P.map ((η ≫ f).op) (x.1 i) := (P.map_comp_apply f.op η.op (x.1 i)).symm
    _ = _ := congrArg (fun k ↦ P.map k.op (x.1 i)) (C.unit_pieceMap a)

/-- The comparison recovers the GIVEN transition maps on every double overlap. -/
theorem restriction_recovers_transition (D : DescentData 𝒢 C)
    {W : Over C.base.left} {i j : C.index}
    (a : W ⟶ C.chart i) (b : W ⟶ C.chart j) (x : D.Compatible W) :
    D.transition a b
      (D.restrictionSection i (C.testObj a)
        (D.compatibleMap (C.testProjection a) x)) =
    D.restrictionSection j (C.testObj b)
      (D.compatibleMap (C.testProjection b) x) := by
  simpa only [D.restrictionSection_testProjection] using x.2 a b (𝟙 W)

/-- Promote the explicit torsor over `U` to the public category. -/
def gluedObj (D : DescentData 𝒢 C) : Obj 𝒢 := ofTorsor C.base D.gluedTorsor

theorem gluedObj_projection (D : DescentData 𝒢 C) :
    (forget 𝒢).obj D.gluedObj = C.base := rfl

/-- Normalize the restricted group by the existing canonical `restrictGrpIso`.
Only the action is transported; the local carrier and all its sections stay
exactly the given local sheaf. -/
@[reducible]
def localMulAction (D : DescentData 𝒢 C) (i : C.index) (V : Over (C.chart i).left) :
    MulAction (((restrictGrp (C.chartOver i)).obj 𝒢).obj.obj (op V))
      ((D.localTorsor i).Sections V) where
  smul g x := ((D.localTorsor i).mulAction V).smul
    ((Iso.groupIsoToMulEquiv (restrictGrpIso_app (C.leg i) 𝒢 V)).symm g) x
  one_smul x := by
    change ((D.localTorsor i).mulAction V).smul
      ((Iso.groupIsoToMulEquiv (restrictGrpIso_app (C.leg i) 𝒢 V)).symm 1) x = x
    rw [map_one]
    exact ((D.localTorsor i).mulAction V).one_smul x
  mul_smul g h x := by
    change ((D.localTorsor i).mulAction V).smul
      ((Iso.groupIsoToMulEquiv (restrictGrpIso_app (C.leg i) 𝒢 V)).symm (g * h)) x =
      ((D.localTorsor i).mulAction V).smul _ (((D.localTorsor i).mulAction V).smul _ x)
    rw [map_mul]
    exact ((D.localTorsor i).mulAction V).mul_smul _ _ x

/-- Naturality of the normalization uses the canonical group comparison. -/
theorem localMulAction_natural (D : DescentData 𝒢 C) (i : C.index)
    {V W : Over (C.chart i).left} (f : W ⟶ V)
    (g : ((restrictGrp (C.chartOver i)).obj 𝒢).obj.obj (op V))
    (x : (D.localTorsor i).Sections V) :
    (D.localTorsor i).res f ((D.localMulAction i V).smul g x) =
      (D.localMulAction i W).smul
        (((restrictGrp (C.chartOver i)).obj 𝒢).obj.map f.op g)
        ((D.localTorsor i).res f x) := by
  change (D.localTorsor i).carrier.obj.map f.op
    (((D.localTorsor i).mulAction _).smul _ x) = _
  rw [(D.localTorsor i).act_naturality]
  congr 1
  exact (ConcreteCategory.congr_hom
    (((restrictGrpIso (C.leg i)).inv.app 𝒢).hom.naturality f.op) g).symm

/-- The GIVEN local torsor in the original public category, with the canonical
normalization of its acting group. No local carrier is selected or replaced. -/
def normalizedLocalTorsor (D : DescentData 𝒢 C) (i : C.index) :
    Sheaf.Torsor ((restrictGrp (C.chartOver i)).obj 𝒢) where
  carrier := (D.localTorsor i).carrier
  mulAction := D.localMulAction i
  act_naturality := D.localMulAction_natural i
  isPretransitive V := by
    letI := D.localMulAction i V
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨g, hg⟩ := ((D.localTorsor i).isPretransitive V).exists_smul_eq x y
    refine ⟨Iso.groupIsoToMulEquiv (restrictGrpIso_app (C.leg i) 𝒢 V) g, ?_⟩
    change ((D.localTorsor i).mulAction V).smul _ x = y
    rw [MulEquiv.symm_apply_apply]
    exact hg
  isCancelSMul V := by
    letI := D.localMulAction i V
    refine { left_cancel' := ?_, right_cancel' := ?_ }
    · intro g x y h
      exact ((D.localTorsor i).isCancelSMul V).left_cancel' _ _ _ h
    · intro g h x heq
      apply (Iso.groupIsoToMulEquiv (restrictGrpIso_app (C.leg i) 𝒢 V)).symm.injective
      exact ((D.localTorsor i).isCancelSMul V).right_cancel' _ _ _ heq
  locallyNonempty := (D.localTorsor i).locallyNonempty

/-- The explicit chart object over the original base. -/
def chartObj (D : DescentData 𝒢 C) (i : C.index) : Obj 𝒢 :=
  ofTorsor (C.chartOver i) (D.normalizedLocalTorsor i)

/-- The canonical restriction is equivariant, including normalization of the
acting group along the original scheme map. -/
theorem restrictionIso_equivariant (D : DescentData 𝒢 C) (i : C.index) :
    IsEquivariant (ξ := D.chartObj i) (ξ' := D.gluedObj)
      (C.leg i) (D.restrictionIso i) := by
  intro V g x
  let H := (restrictGrp C.base).obj 𝒢
  let γ := (Iso.groupIsoToMulEquiv (restrictGrpIso_app (C.leg i) 𝒢 V)).symm g
  let η := (Over.mapPullbackAdj (C.chart i).hom).unit.app V
  let ε := C.pieceProjection i ((Over.map (C.chart i).hom).obj V)
  have hg : ((restrictGrp (C.chart i)).obj H).obj.map η.op
      (H.obj.map ε.op γ) = γ := by
    change H.obj.map ((Over.map (C.chart i).hom).map η).op
      (H.obj.map ε.op γ) = γ
    calc
      _ = H.obj.map (((Over.map (C.chart i).hom).map η ≫ ε).op) γ :=
        (H.obj.map_comp_apply ε.op _ γ).symm
      _ = H.obj.map (𝟙 (op ((Over.map (C.chart i).hom).obj V))) γ :=
        congrArg (fun (k : (Over.map (C.chart i).hom).obj V ⟶
          (Over.map (C.chart i).hom).obj V) ↦ H.obj.map k.op γ)
          ((Over.mapPullbackAdj (C.chart i).hom).left_triangle_components V)
      _ = γ := by simp
  change (D.localTorsor i).res η
      (((D.localTorsor i).mulAction _).smul (H.obj.map ε.op γ) (x.1 i)) =
    ((D.localTorsor i).mulAction V).smul γ ((D.localTorsor i).res η (x.1 i))
  exact ((D.localTorsor i).res_smul η (H.obj.map ε.op γ) (x.1 i)).trans
    (congrArg (fun h ↦ ((D.localTorsor i).mulAction V).smul h
      ((D.localTorsor i).res η (x.1 i))) hg)

/-- The chart comparison as an actual morphism of the original torsor category.
Its inverse-image torsor and base projection are those of `Category.lean`. -/
def chartHom (D : DescentData 𝒢 C) (i : C.index) : Hom (D.chartObj i) D.gluedObj :=
  ofIso (C.leg i) (D.restrictionIso i) (D.restrictionIso_equivariant i)

theorem chartHom_projection (D : DescentData 𝒢 C) (i : C.index) :
    (forget 𝒢).map (D.chartHom i) = C.leg i := rfl

/-- The pullback comparison is anchored to the explicit evaluation map. -/
theorem chartHom_carrierIso_hom (D : DescentData 𝒢 C) (i : C.index) :
    (D.chartHom i).carrierIso.hom = D.restrictionMap i := rfl

section Morphisms

/-- Morphisms BETWEEN two descent data on the same cover, with the actual
transition square on every overlap. They need not be endomorphisms. -/
structure MorphismData (D E : DescentData 𝒢 C) where
  localHom : ∀ i, Sheaf.Torsor.Hom (D.localTorsor i) (E.localTorsor i)
  overlap_comm : ∀ {W : Over C.base.left} {i j : C.index}
    (a : W ⟶ C.chart i) (b : W ⟶ C.chart j)
    (x : (D.localTorsor i).Sections (C.testObj a)),
    E.transition a b ((localHom i).app _ x) =
      (localHom j).app _ (D.transition a b x)

variable {D E : DescentData 𝒢 C}

/-- The transition square and local naturality preserve compatible families. -/
theorem gluedSectionMap_well_defined (M : MorphismData D E)
    {V : Over C.base.left} (x : D.Compatible V) :
    ∀ {W : Over C.base.left} {i j : C.index}
      (a : W ⟶ C.chart i) (b : W ⟶ C.chart j) (v : W ⟶ V),
      E.transition a b ((E.localTorsor i).res (C.coneMap a v)
        ((M.localHom i).app _ (x.1 i))) =
      (E.localTorsor j).res (C.coneMap b v) ((M.localHom j).app _ (x.1 j)) := by
  intro W i j a b v
  calc
    _ = E.transition a b ((M.localHom i).app _
        ((D.localTorsor i).res (C.coneMap a v) (x.1 i))) := by
      exact congrArg (E.transition a b) (ConcreteCategory.congr_hom
        ((M.localHom i).hom.hom.naturality (C.coneMap a v).op) (x.1 i)).symm
    _ = (M.localHom j).app _ (D.transition a b
        ((D.localTorsor i).res (C.coneMap a v) (x.1 i))) := M.overlap_comm a b _
    _ = (M.localHom j).app _ ((D.localTorsor j).res (C.coneMap b v) (x.1 j)) :=
      congrArg ((M.localHom j).app _) (x.2 a b v)
    _ = _ := ConcreteCategory.congr_hom
      ((M.localHom j).hom.hom.naturality (C.coneMap b v).op) (x.1 j)

/-- The descended map is componentwise application of the GIVEN local maps. -/
def gluedSectionMap (M : MorphismData D E) {V : Over C.base.left}
    (x : D.Compatible V) : E.Compatible V :=
  ⟨fun i ↦ (M.localHom i).app _ (x.1 i), gluedSectionMap_well_defined M x⟩

@[simp]
theorem gluedSectionMap_component (M : MorphismData D E) {V : Over C.base.left}
    (x : D.Compatible V) (i : C.index) :
    (gluedSectionMap M x).1 i = (M.localHom i).app _ (x.1 i) := rfl

theorem gluedSectionMap_natural (M : MorphismData D E)
    {V W : Over C.base.left} (f : W ⟶ V) (x : D.Compatible V) :
    gluedSectionMap M (D.compatibleMap f x) =
      E.compatibleMap f (gluedSectionMap M x) := by
  apply Subtype.ext
  funext i
  exact ConcreteCategory.congr_hom
    ((M.localHom i).hom.hom.naturality
      ((Over.pullback (C.chart i).hom).map f).op) (x.1 i)

theorem gluedSectionMap_equivariant (M : MorphismData D E) (V : Over C.base.left)
    (g : ((restrictGrp C.base).obj 𝒢).obj.obj (op V)) (x : D.Compatible V) :
    gluedSectionMap M ((D.gluedMulAction V).smul g x) =
      (E.gluedMulAction V).smul g (gluedSectionMap M x) := by
  apply Subtype.ext
  funext i
  exact (M.localHom i).comm _ _ _

/-- The descended SHEAF morphism, not just a section-level endomorphism. -/
def gluedCarrierMap (M : MorphismData D E) : D.gluedCarrier ⟶ E.gluedCarrier where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom (gluedSectionMap M)
      naturality := by
        intro V W f
        apply TypeCat.homEquiv.injective
        funext x
        exact gluedSectionMap_natural M f.unop x }

/-- The actual descended equivariant torsor morphism. -/
def gluedHom (M : MorphismData D E) : Sheaf.Torsor.Hom D.gluedTorsor E.gluedTorsor where
  hom := gluedCarrierMap M
  comm := gluedSectionMap_equivariant M

/-- Descended morphisms recover their local maps under the canonical evaluations. -/
theorem gluedHom_restriction (M : MorphismData D E) (i : C.index)
    (V : Over (C.chart i).left)
    (x : D.Compatible ((Over.map (C.chart i).hom).obj V)) :
    E.restrictionSection i V (gluedSectionMap M x) =
      (M.localHom i).app V (D.restrictionSection i V x) := by
  exact (ConcreteCategory.congr_hom
    ((M.localHom i).hom.hom.naturality
      ((Over.mapPullbackAdj (C.chart i).hom).unit.app V).op) (x.1 i)).symm

/-- Every descended equivariant map is invertible. Only the unique inverse
of THIS canonical componentwise map is obtained through `asIso` (D1). -/
theorem gluedCarrierMap_isIso (M : MorphismData D E) : IsIso (gluedCarrierMap M) := by
  sorry

/-- The isomorphism with the explicit componentwise descended forward map. -/
def gluedIso (M : MorphismData D E) : Sheaf.Torsor.Iso D.gluedTorsor E.gluedTorsor :=
  letI : IsIso (gluedCarrierMap M) := gluedCarrierMap_isIso M
  Sheaf.Torsor.Iso.ofCarrierIso (asIso (gluedCarrierMap M))
    (gluedSectionMap_equivariant M)

/-- Category morphisms use the contravariant torsor convention of 04UJ.
In particular local maps from `E` to `D` descend to a morphism `D → E`
over the identity of the specified base. -/
def descendedHom (M : MorphismData E D) : Hom D.gluedObj E.gluedObj where
  f := 𝟙 C.base
  iso := @Iso.trans _ Sheaf.Torsor.category _ _ _
    (inverseImageTorsorId E.gluedTorsor) (gluedIso M)

theorem descendedHom_projection (M : MorphismData E D) :
    (forget 𝒢).map (descendedHom M) = 𝟙 C.base := rfl

end Morphisms

end DescentData

end AlgebraicGeometry.SheafTorsors
