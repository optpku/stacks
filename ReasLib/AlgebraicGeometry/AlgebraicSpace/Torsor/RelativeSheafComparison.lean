module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SmallSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group.Sheaf
public import ReasLib.AlgebraicGeometry.SheafTorsor.Relative.Category

/-!
# Relative points of a group algebraic space

The points functor, followed by its actual functor on slices, sends a group
algebraic space to a group object over the small fppf sheaf of its base.
The fibre comparison keeps the underlying section of the total space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite CartesianMonoidalCategory
open AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj

noncomputable section
universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.RelativeSheafComparison

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- The actual small-valued sheaf of points functor. -/
def pointsFunctor (S : Scheme.{u}) :
    AlgebraicSpace S ⥤ Sheaf (Scheme.fppfTopology.over S) (Type u) where
  obj := toSmallSheaf
  map := toSmallSheafMap

/-- The points functor on slices, with the original structural morphism. -/
def pointsSliceFunctor (B : AlgebraicSpace S) :
    Over B ⥤ Over B.toSmallSheaf :=
  Over.post (pointsFunctor S)

/-- The specified terminal comparison is invertible: the terminal object is
`B → B`, and points sends its structure map to the identity. -/
theorem pointsSlice_terminal_isIso (B : AlgebraicSpace S) :
    IsIso (terminalComparison (pointsSliceFunctor B)) := by
  change IsIso (𝟙 (Over.mk (𝟙 B.toSmallSheaf)))
  infer_instance

/-- The explicit algebraic-space pullback remains a pullback of sheaves:
forgetting to presheaves recovers the original presheaf pullback. -/
theorem pointsFunctor_preservesPullbacks (S : Scheme.{u}) :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan (pointsFunctor S) := by
  apply Limits.preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro X Y Z f g _
  refine ⟨AlgebraicGeometry.AlgebraicSpace.pullbackOver f g Z.isSheaf Z.representableDiagonal,
    AlgebraicGeometry.AlgebraicSpace.pullbackOverFst f g Z.isSheaf Z.representableDiagonal,
    AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd f g Z.isSheaf Z.representableDiagonal,
    AlgebraicGeometry.AlgebraicSpace.isPullback f g, ?_⟩
  apply IsPullback.of_map (sheafToPresheaf (Scheme.fppfTopology.over S) (Type u))
  · exact (pointsFunctor S).congr_map (AlgebraicGeometry.AlgebraicSpace.isPullback f g).w
  · exact IsPullback.of_hasPullback (C := (Over S)ᵒᵖ ⥤ Type u) f g

/-- Points preserves the specified product over `B`, i.e. the fibre product.
This concerns the canonical comparison, not a supplied isomorphism. -/
theorem pointsSlice_prod_isIso (B : AlgebraicSpace S) (X Y : Over B) :
    IsIso (prodComparison (pointsSliceFunctor B) X Y) := by
  letI := pointsFunctor_preservesPullbacks S
  have : IsIso ((Over.forget B.toSmallSheaf).map
      (prodComparison (pointsSliceFunctor B) X Y)) := by
    change IsIso (Limits.pullbackComparison (pointsFunctor S) X.hom Y.hom)
    infer_instance
  exact isIso_of_reflects_iso _ (Over.forget B.toSmallSheaf)

instance pointsSlice_preservesFiniteProducts (B : AlgebraicSpace S) :
    Limits.PreservesFiniteProducts (pointsSliceFunctor B) := by
  letI := pointsSlice_terminal_isIso B
  letI := pointsSlice_prod_isIso B
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison
    (pointsSliceFunctor B)
  have := preservesLimit_empty_of_isIso_terminalComparison (pointsSliceFunctor B)
  have := Limits.preservesLimitsOfShape_pempty_of_preservesTerminal (pointsSliceFunctor B)
  exact .of_preserves_binary_and_terminal _

/-- The unique Cartesian monoidal structure, using inverses only of the two
specified canonical comparisons above. -/
local instance pointsSlice_monoidal (B : AlgebraicSpace S) :
    (pointsSliceFunctor B).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

/-- The relative group sheaf obtained by applying points to the group object. -/
def relativeGroup (G : GroupAlgebraicSpace B) : Grp (Over B.toSmallSheaf) :=
  (pointsSliceFunctor B).mapGrp.obj G

/-- Its total sheaf and structural map are the original points data. -/
theorem relativeGroup_X (G : GroupAlgebraicSpace B) :
    (relativeGroup G).X = Over.mk (toSmallSheafMap G.X.hom) := rfl

/-- Multiplication is the image of geometric multiplication, after the inverse
of the canonical product comparison. -/
theorem relativeGroup_mul (G : GroupAlgebraicSpace B) :
    μ[(relativeGroup G).X] =
      Functor.LaxMonoidal.μ (pointsSliceFunctor B) G.X G.X ≫
        (pointsSliceFunctor B).map μ[G.X] := rfl

/-- The relative unit is the image of the geometric unit. -/
theorem relativeGroup_one (G : GroupAlgebraicSpace B) :
    η[(relativeGroup G).X] = Functor.LaxMonoidal.ε (pointsSliceFunctor B) ≫
      (pointsSliceFunctor B).map η[G.X] := rfl

/-- Inversion is the original geometric inverse on sections. -/
theorem relativeGroup_inv (G : GroupAlgebraicSpace B) :
    ι[(relativeGroup G).X] = (pointsSliceFunctor B).map ι[G.X] := rfl

/-- Geometric maps from a scheme correspond to Yoneda sections. -/
def baseSectionEquiv (U : Over S) :
    (ofOver U ⟶ B) ≃ B.toSmallSheaf.obj.obj (op U) :=
  yonedaEquiv

/-- Restricting a geometric map agrees with restricting its Yoneda section. -/
theorem baseSection_naturality {U U' : Over S} (f : U ⟶ U')
    (b : ofOver U' ⟶ B) :
    baseSectionEquiv U (ofOverMap f ≫ b) =
      B.toSmallSheaf.obj.map f.op (baseSectionEquiv U' b) :=
  (yonedaEquiv_naturality b f).symm

/-- The geometric over-base triangle is exactly the section equation used by
relative sheaf torsor morphisms. -/
theorem baseSection_comm_iff {U U' : Over S} (f : U ⟶ U')
    (b : ofOver U ⟶ B) (b' : ofOver U' ⟶ B) :
    b = ofOverMap f ≫ b' ↔
      baseSectionEquiv U b = B.toSmallSheaf.obj.map f.op (baseSectionEquiv U' b') := by
  rw [← baseSection_naturality f b']
  exact (baseSectionEquiv U).injective.eq_iff.symm

variable (G : GroupAlgebraicSpace B)

/-- The fibre comparison has explicit inverse, both retaining the total point. -/
def fiberEquiv {U : Over S} (b : ofOver U ⟶ B) (V : Over U.left) :
    SheafTorsors.FiberPoint G b V ≃
      SheafTorsorsOver.FiberPoint (relativeGroup G) (baseSectionEquiv U b) V where
  toFun x :=
    { val := x.val
      over_b := x.property.trans (baseSection_naturality (overMapHom V) b) }
  invFun x :=
    ⟨x.val, x.over_b.trans (baseSection_naturality (overMapHom V) b).symm⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- Multiplication agrees with the group law transported by the points functor. -/
theorem fiberEquiv_mul {U : Over S} (b : ofOver U ⟶ B) (V : Over U.left)
    (x y : SheafTorsors.FiberPoint G b V) :
    fiberEquiv G b V (x * y) =
      SheafTorsorsOver.FiberPoint.mul (relativeGroup G)
        (fiberEquiv G b V x) (fiberEquiv G b V y) := by
  apply SheafTorsorsOver.FiberPoint.ext
  have h := congrArg (fun k ↦ k.left)
    (Functor.Monoidal.lift_μ (pointsSliceFunctor B)
      (SheafTorsors.FiberPoint.asOverHom G x)
      (SheafTorsors.FiberPoint.asOverHom G y))
  change yonedaEquiv
      ((lift (SheafTorsors.FiberPoint.asOverHom G x)
        (SheafTorsors.FiberPoint.asOverHom G y)).left ≫ μ[G.X].left) = _
  change _ = (Scheme.fppfTopology.over S).yonedaEquiv
    ((lift (SheafTorsorsOver.FiberPoint.asOverHom (relativeGroup G) (fiberEquiv G b V x))
      (SheafTorsorsOver.FiberPoint.asOverHom (relativeGroup G) (fiberEquiv G b V y))).left ≫
        (Functor.LaxMonoidal.μ (pointsSliceFunctor B) G.X G.X ≫
          (pointsSliceFunctor B).map μ[G.X]).left)
  change _ = (Scheme.fppfTopology.over S).yonedaEquiv
    ((lift ((pointsSliceFunctor B).map (SheafTorsors.FiberPoint.asOverHom G x))
      ((pointsSliceFunctor B).map (SheafTorsors.FiberPoint.asOverHom G y))).left ≫
        (Functor.LaxMonoidal.μ (pointsSliceFunctor B) G.X G.X).left ≫
          toSmallSheafMap μ[G.X].left)
  simp only [Over.comp_left] at h
  rw [← Category.assoc]
  exact (congrArg (fun k ↦ (Scheme.fppfTopology.over S).yonedaEquiv
    (k ≫ toSmallSheafMap μ[G.X].left)) h).symm

/-- The fibre groups are compared by the actual pointwise map. -/
def fiberMulEquiv {U : Over S} (b : ofOver U ⟶ B) (V : Over U.left) :
    SheafTorsors.fiberPointGrp G b V ≃*
      SheafTorsorsOver.fiberPointGroup (relativeGroup G) (baseSectionEquiv U b) V where
  toEquiv := fiberEquiv G b V
  map_mul' := fiberEquiv_mul G b V

@[simp]
theorem fiberMulEquiv_val {U : Over S} (b : ofOver U ⟶ B) (V : Over U.left)
    (x : SheafTorsors.FiberPoint G b V) :
    (fiberMulEquiv G b V x).val = x.val := rfl

/-- The comparison commutes with restriction, with the same underlying map. -/
theorem fiberEquiv_res {U : Over S} (b : ofOver U ⟶ B)
    {V W : Over U.left} (f : W ⟶ V) (x : SheafTorsors.FiberPoint G b V) :
    fiberEquiv G b W (SheafTorsors.FiberPoint.res G f x) =
      SheafTorsorsOver.FiberPoint.res (relativeGroup G) f (fiberEquiv G b V x) := by
  rfl

/-- The fibre comparisons assemble to an isomorphism of group sheaves,
with explicit maps in both directions. -/
def baseChangeGroupSheafIso {U : Over S} (b : ofOver U ⟶ B) :
    SheafTorsors.baseChangeGroupSheaf G b ≅
      SheafTorsorsOver.baseChangeGroupSheaf (relativeGroup G) (baseSectionEquiv U b) where
  hom := Sheaf.homEquiv.symm
    { app := fun V ↦ ConcreteCategory.ofHom (C := GrpCat) (fiberMulEquiv G b V.unop).toMonoidHom
      naturality := by intros; ext x; rfl }
  inv := Sheaf.homEquiv.symm
    { app := fun V ↦ ConcreteCategory.ofHom (C := GrpCat) (fiberMulEquiv G b V.unop).symm.toMonoidHom
      naturality := by intros; ext x; rfl }
  hom_inv_id := by apply Sheaf.hom_ext; ext V x; rfl
  inv_hom_id := by apply Sheaf.hom_ext; ext V x; rfl

/-- Reindexing from `U` to `U'` agrees on both fibre group models, with the
base section transported by the Yoneda naturality equation. -/
theorem fiberEquiv_groupMulEquiv {U U' : Over S} (f : U ⟶ U')
    (b' : ofOver U' ⟶ B) (V : Over U.left)
    (x : SheafTorsors.FiberPoint G (ofOverMap f ≫ b') V) :
    fiberEquiv G b' ((Over.map f.left).obj V) (SheafTorsors.groupMulEquiv G f b' V x) =
      SheafTorsorsOver.groupMulEquiv (relativeGroup G) f (baseSectionEquiv U' b') V
        (SheafTorsorsOver.FiberPoint.transport (relativeGroup G)
          (baseSection_naturality f b') (fiberEquiv G (ofOverMap f ≫ b') V x)) := by
  apply SheafTorsorsOver.fiberPoint_ext
  change G.X.left.functorOfPoints.map (baseOverIso f V).symm.hom.op x.val =
    G.X.left.functorOfPoints.map (baseOverIso f V).symm.hom.op
      (SheafTorsorsOver.FiberPoint.transport (relativeGroup G)
        (baseSection_naturality f b') (fiberEquiv G (ofOverMap f ≫ b') V x)).val
  rw [SheafTorsorsOver.transport_val]
  rfl

/-- Transport of a geometric fibre point retains its underlying section. -/
theorem geometric_transport_val {U : Over S} {b b' : ofOver U ⟶ B}
    (h : b = b') {V : Over U.left} (x : SheafTorsors.FiberPoint G b V) :
    (SheafTorsors.FiberPoint.transport G h x).val = x.val := by
  cases h
  rfl

/-- Reindexing and transport commute with the inverse point comparison.
This is the component used for equivariant morphisms of relative torsors. -/
theorem fiberMulEquiv_symm_groupMulEquiv {U U' : Over S} (f : U ⟶ U')
    (b : ofOver U ⟶ B) (b' : ofOver U' ⟶ B) (h : b = ofOverMap f ≫ b')
    (V : Over U.left)
    (x : SheafTorsorsOver.FiberPoint (relativeGroup G) (baseSectionEquiv U b) V) :
    (fiberMulEquiv G b' ((Over.map f.left).obj V)).symm
        (SheafTorsorsOver.groupMulEquiv (relativeGroup G) f (baseSectionEquiv U' b') V
          (SheafTorsorsOver.FiberPoint.transport (relativeGroup G)
            ((baseSection_comm_iff f b b').mp h) x)) =
      SheafTorsors.groupMulEquiv G f b' V
        (SheafTorsors.FiberPoint.transport G h ((fiberMulEquiv G b V).symm x)) := by
  apply Subtype.ext
  change G.X.left.functorOfPoints.map (baseOverIso f V).symm.hom.op
      (SheafTorsorsOver.FiberPoint.transport (relativeGroup G) _ x).val =
    G.X.left.functorOfPoints.map (baseOverIso f V).symm.hom.op
      (SheafTorsors.FiberPoint.transport G h ((fiberMulEquiv G b V).symm x)).val
  rw [SheafTorsorsOver.transport_val, geometric_transport_val]
  rfl

/-- Transfer an action along the explicit inverse fibre comparison. -/
@[implicit_reducible]
def relativeMulAction {U : Over S} (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (SheafTorsors.baseChangeGroupSheaf G b)) (V : Over U.left) :
    MulAction (SheafTorsorsOver.fiberPointGroup (relativeGroup G)
      (baseSectionEquiv U b) V) (P.carrier.obj.obj (op V)) where
  smul g x := (P.mulAction V).smul ((fiberMulEquiv G b V).symm g) x
  one_smul x := by
    change (P.mulAction V).smul ((fiberMulEquiv G b V).symm 1) x = x
    rw [(fiberMulEquiv G b V).symm.map_one]
    exact (P.mulAction V).one_smul x
  mul_smul g h x := by
    change (P.mulAction V).smul ((fiberMulEquiv G b V).symm (g * h)) x = _
    rw [(fiberMulEquiv G b V).symm.map_mul]
    exact (P.mulAction V).mul_smul _ _ x

/-- On corresponding fibre points the two actions compute identically. -/
theorem relativeMulAction_smul {U : Over S} (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (SheafTorsors.baseChangeGroupSheaf G b)) (V : Over U.left)
    (g : SheafTorsors.FiberPoint G b V) (x : P.carrier.obj.obj (op V)) :
    (relativeMulAction G b P V).smul (fiberMulEquiv G b V g) x =
      (P.mulAction V).smul g x := by
  change (P.mulAction V).smul ((fiberMulEquiv G b V).symm
    (fiberMulEquiv G b V g)) x = _
  rw [MulEquiv.symm_apply_apply]

/-- Restriction commutes with the inverse fibre comparison. -/
theorem fiberEquiv_symm_res {U : Over S} (b : ofOver U ⟶ B)
    {V W : Over U.left} (f : W ⟶ V)
    (x : SheafTorsorsOver.FiberPoint (relativeGroup G) (baseSectionEquiv U b) V) :
    (fiberMulEquiv G b W).symm (SheafTorsorsOver.FiberPoint.res (relativeGroup G) f x) =
      SheafTorsors.FiberPoint.res G f ((fiberMulEquiv G b V).symm x) := by
  rfl

/-- The transported action is compatible with restriction of torsor sections. -/
theorem relativeMulAction_naturality {U : Over S} (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (SheafTorsors.baseChangeGroupSheaf G b))
    {V W : Over U.left} (f : W ⟶ V)
    (g : SheafTorsorsOver.FiberPoint (relativeGroup G) (baseSectionEquiv U b) V)
    (x : P.carrier.obj.obj (op V)) :
    P.carrier.obj.map f.op ((relativeMulAction G b P V).smul g x) =
      (relativeMulAction G b P W).smul
        (SheafTorsorsOver.FiberPoint.res (relativeGroup G) f g)
        (P.carrier.obj.map f.op x) := by
  change P.carrier.obj.map f.op
    ((P.mulAction V).smul ((fiberMulEquiv G b V).symm g) x) = _
  rw [P.act_naturality]
  rfl

/-- Pretransitivity is preserved by the explicit fibre comparison. -/
theorem relativeMulAction_isPretransitive {U : Over S} (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (SheafTorsors.baseChangeGroupSheaf G b)) (V : Over U.left) :
    @MulAction.IsPretransitive
      (SheafTorsorsOver.fiberPointGroup (relativeGroup G) (baseSectionEquiv U b) V)
      (P.carrier.obj.obj (op V)) (relativeMulAction G b P V).toSMul := by
  letI := relativeMulAction G b P V
  constructor
  intro x y
  obtain ⟨g, hg⟩ := (P.isPretransitive V).exists_smul_eq x y
  exact ⟨fiberMulEquiv G b V g, (relativeMulAction_smul G b P V g x).trans hg⟩

/-- Freeness is preserved by the explicit fibre comparison. -/
theorem relativeMulAction_isCancelSMul {U : Over S} (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (SheafTorsors.baseChangeGroupSheaf G b)) (V : Over U.left) :
    @IsCancelSMul
      (SheafTorsorsOver.fiberPointGroup (relativeGroup G) (baseSectionEquiv U b) V)
      (P.carrier.obj.obj (op V)) (relativeMulAction G b P V).toSMul := by
  letI := relativeMulAction G b P V
  refine { left_cancel' := ?_, right_cancel' := ?_ }
  · intro g x y h
    exact (P.isCancelSMul V).left_cancel' _ x y h
  · intro g h x heq
    exact (fiberMulEquiv G b V).symm.injective
      ((P.isCancelSMul V).right_cancel' _ _ x heq)

/-- A geometric relative torsor with its group rewritten through actual points.
The carrier and restriction maps are unchanged. -/
def relativeTorsor {U : Over S} (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (SheafTorsors.baseChangeGroupSheaf G b)) :
    Sheaf.Torsor (SheafTorsorsOver.baseChangeGroupSheaf (relativeGroup G)
      (baseSectionEquiv U b)) where
  carrier := P.carrier
  mulAction := relativeMulAction G b P
  act_naturality := relativeMulAction_naturality G b P
  isPretransitive := relativeMulAction_isPretransitive G b P
  isCancelSMul := relativeMulAction_isCancelSMul G b P
  locallyNonempty := P.locallyNonempty

@[simp]
theorem relativeTorsor_carrier {U : Over S} (b : ofOver U ⟶ B)
    (P : Sheaf.Torsor (SheafTorsors.baseChangeGroupSheaf G b)) :
    (relativeTorsor G b P).carrier = P.carrier := rfl

end AlgebraicGeometry.GroupAlgebraicSpace.RelativeSheafComparison
