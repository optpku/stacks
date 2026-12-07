module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Hom.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.SheafCategory
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.Category

/-!
# Viewing algebraic-space torsors as sheaf torsors

The comparison 1-morphism of stacks sending an fppf `G_U`-torsor to the
same object viewed as an fppf sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupAlgebraicSpace
open CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Classifying

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupAlgebraicSpace B)

open Torsors SheafTorsors

/-- A scheme-valued point of the total space of an action `X` over `V → U`. -/
structure RelativePoint {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : Over U.left) where
  /-- The underlying point of the total space of `X`. -/
  val : X.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V))
  /-- The point lies over `V → U`. -/
  over_U :
    X.X.hom.app (op ((Over.map U.hom).obj V)) val =
      yonedaEquiv (ofOverMap (overMapHom V))

/-- Assemble a relative point from an absolute functor-of-points value lying
over `V → U`. -/
def RelativePoint.ofVal {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)} {V : Over U.left}
    (val : X.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)))
    (over_U :
      X.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V))) :
    RelativePoint G X V where
  val := val
  over_U := over_U

/-- The constructor of `RelativePoint` stores the supplied absolute point and
the over-`U` witness. -/
theorem RelativePoint.ofVal_spec {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)} {V : Over U.left}
    (val : X.X.left.functorOfPoints.obj (op ((Over.map U.hom).obj V)))
    (over_U :
      X.X.hom.app (op ((Over.map U.hom).obj V)) val =
        yonedaEquiv (ofOverMap (overMapHom V))) :
    (RelativePoint.ofVal G val over_U).val = val ∧
      (RelativePoint.ofVal G val over_U).over_U = over_U := ⟨rfl, rfl⟩

/-- The `Over.homMk` triangle of a relative point is the stored over-`U`
condition. -/
theorem RelativePoint.asOverHom_w {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)} {V : Over U.left}
    (x : RelativePoint G X V) :
    yonedaEquiv.symm x.val ≫ X.X.hom =
      ofOverMap (overMapHom V) := by
  apply yonedaEquiv.injective
  simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using x.over_U

/-- A relative point of `X` as a morphism over `U`. -/
def RelativePoint.asOverHom {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)} {V : Over U.left}
    (x : RelativePoint G X V) :
    Over.mk (ofOverMap (overMapHom V)) ⟶ X.X :=
  Over.homMk (yonedaEquiv.symm x.val) (RelativePoint.asOverHom_w G x)

/-- Relative points are determined by their underlying functor-of-points value. -/
@[ext]
theorem RelativePoint.ext {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)} {V : Over U.left}
    {x y : RelativePoint G X V} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- The canonical point of the base restricts along the triangle in the slice. -/
theorem relativeBasePoint_naturality {U : Over S} {V W : Over U.left} (f : W ⟶ V) :
    (ofOver U).functorOfPoints.map ((Over.map U.hom).map f).op
        (yonedaEquiv (ofOverMap (overMapHom V))) =
      yonedaEquiv (ofOverMap (overMapHom W)) := by
  rw [yonedaEquiv_naturality]
  congr 1
  change ofOverMap ((Over.map U.hom).map f) ≫ ofOverMap (overMapHom V) =
    ofOverMap (overMapHom W)
  rw [← ofOverMap_comp]
  congr 1
  exact Over.OverMorphism.ext (Over.w f)

/-- Restriction of a relative point along a morphism of schemes over `U`. -/
def RelativePoint.res {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) {V W : Over U.left} (f : W ⟶ V)
    (x : RelativePoint G X V) : RelativePoint G X W where
  val := X.X.left.functorOfPoints.map ((Over.map U.hom).map f).op x.val
  over_U := by
    rw [NatTrans.naturality_apply, x.over_U]
    exact relativeBasePoint_naturality f

/-- The Type-valued presheaf of relative points of `X` on `(Sch/U)_fppf`. -/
def relativePointPresheaf {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) : (Over U.left)ᵒᵖ ⥤ Type u where
  obj V := RelativePoint G X V.unop
  map {V W} f := TypeCat.ofHom (RelativePoint.res G X f.unop)
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro x
    apply RelativePoint.ext
    change X.X.left.functorOfPoints.map ((Over.map U.hom).map (𝟙 V.unop)).op x.val = x.val
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply RelativePoint.ext
    change X.X.left.functorOfPoints.map ((Over.map U.hom).map (g.unop ≫ f.unop)).op x.val =
      X.X.left.functorOfPoints.map ((Over.map U.hom).map g.unop).op
        (X.X.left.functorOfPoints.map ((Over.map U.hom).map f.unop).op x.val)
    simp

/-- The value of `relativePointPresheaf` on `V` is the type of relative points
over `V`. -/
theorem relativePointPresheaf_obj {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : (Over U.left)ᵒᵖ) :
    (relativePointPresheaf G X).obj V = RelativePoint G X V.unop := rfl

/-- The presheaf of relative points of an algebraic-space action is an fppf
sheaf on `(Sch/U)_fppf`. -/
theorem relativePointPresheaf_isSheaf {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over U.left)
      (relativePointPresheaf G X) := by
  let F := (Over.map U.hom).op ⋙ X.X.left.functorOfPoints
  let H := (Over.map U.hom).op ⋙ (ofOver U).functorOfPoints
  let A : Subfunctor F :=
    { obj := fun V ↦ {x | X.X.hom.app _ x = yonedaEquiv (ofOverMap (overMapHom V.unop))}
      map := fun f x hx ↦ (RelativePoint.res G X f.unop ⟨x, hx⟩).over_U }
  let e : relativePointPresheaf G X ≅ A.toFunctor :=
    NatIso.ofComponents (fun V ↦
      { hom := TypeCat.ofHom fun x ↦ ⟨x.val, x.over_U⟩
        inv := TypeCat.ofHom fun x ↦ ⟨x.val, x.property⟩
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl }) (by intros; rfl)
  apply (Presheaf.isSheaf_of_iso_iff e).mpr
  have hF : Presheaf.IsSheaf (Scheme.fppfTopology.over U.left) F :=
    (Over.map U.hom).op_comp_isSheaf_of_isSheaf _ _ _ X.X.left.isSheaf
  have hH : Presheaf.IsSheaf (Scheme.fppfTopology.over U.left) H :=
    (Over.map U.hom).op_comp_isSheaf_of_isSheaf _ _ _ (ofOver U).isSheaf
  rw [isSheaf_iff_isSheaf_of_type] at hF hH ⊢
  apply (Subfunctor.isSheaf_iff A hF).mpr
  intro V s hs
  change X.X.hom.app _ s = yonedaEquiv (ofOverMap (overMapHom V.unop))
  apply (hH.isSeparated _ hs).ext
  intro W f hf
  change (ofOver U).functorOfPoints.map ((Over.map U.hom).map f).op (X.X.hom.app _ s) =
    (ofOver U).functorOfPoints.map ((Over.map U.hom).map f).op
      (yonedaEquiv (ofOverMap (overMapHom V.unop)))
  change X.X.hom.app _ (X.X.left.functorOfPoints.map ((Over.map U.hom).map f).op s) =
    yonedaEquiv (ofOverMap (overMapHom W)) at hf
  rw [← NatTrans.naturality_apply, relativeBasePoint_naturality f]
  exact hf

/-- The fppf sheaf of relative points of `X` on `(Sch/U)_fppf`. -/
def relativePointSheaf {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) :
    Sheaf (Scheme.fppfTopology.over U.left) (Type u) where
  obj := relativePointPresheaf G X
  property := relativePointPresheaf_isSheaf G X

/-- The underlying presheaf of `relativePointSheaf` is
`relativePointPresheaf`. -/
theorem relativePointSheaf_obj {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) :
    (relativePointSheaf G X).obj = relativePointPresheaf G X := rfl

/-- Sections of `relativePointSheaf` over `V` are relative points of `X`
over `V → U`. -/
theorem relativePointSheaf_obj_obj {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : Over U.left) :
    (relativePointSheaf G X).obj.obj (op V) = RelativePoint G X V := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A fibre point of `G` over `b` as a morphism into the pulled-back group `G_U`. -/
def asPullbackGroupHom {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (gp : SheafTorsors.FiberPoint G b V) :
    Over.mk (ofOverMap (overMapHom V)) ⟶ (baseChange G b).X :=
  Over.homMk
    (Limits.pullback.lift (C := AlgebraicSpace S) (f := G.X.hom) (g := b) (yonedaEquiv.symm gp.val)
      (ofOverMap (overMapHom V)) (by
        change (yonedaEquiv.symm gp.val : yoneda.obj _ ⟶ G.X.left.functorOfPoints) ≫
          G.X.hom = (ofOverMap (overMapHom V) : yoneda.obj _ ⟶
            (ofOver U).functorOfPoints) ≫ b
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact gp.property))
    (by
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd G.X.hom b = _
      exact Limits.pullback.lift_snd _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- Fibre points are exactly morphisms into the pulled-back group over `U`. -/
theorem asPullbackGroupHom_bijective {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left} :
    Function.Bijective (asPullbackGroupHom G (U := U) (b := b) (V := V)) := by
  constructor
  · intro gp gp' h
    apply Subtype.ext
    have hh := congrArg (fun k ↦ k.left ≫ Limits.pullback.fst G.X.hom b) h
    change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst G.X.hom b =
      Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst G.X.hom b at hh
    rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst] at hh
    exact yonedaEquiv.symm.injective hh
  · intro g
    let gp : SheafTorsors.FiberPoint G b V :=
      ⟨yonedaEquiv (g.left ≫ Limits.pullback.fst G.X.hom b), by
        rw [← yonedaEquiv_comp]
        congr 1
        change (g.left ≫ Limits.pullback.fst G.X.hom b) ≫ G.X.hom =
          ofOverMap (overMapHom V) ≫ b
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc]
        change (g.left ≫ (baseChange G b).X.hom) ≫ b = _
        rw [Over.w g]
        rfl⟩
    refine ⟨gp, ?_⟩
    apply Over.OverMorphism.ext
    apply Limits.pullback.hom_ext
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst G.X.hom b = _
      rw [Limits.pullback.lift_fst]
      exact yonedaEquiv.symm_apply_apply _
    · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd G.X.hom b = _
      rw [Limits.pullback.lift_snd]
      exact (Over.w g).symm

/-- Passing to the associated morphism does not identify distinct relative points. -/
theorem RelativePoint.asOverHom_injective {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)} {V : Over U.left} :
    Function.Injective (RelativePoint.asOverHom G (X := X) (V := V)) := by
  intro x y h
  apply RelativePoint.ext
  exact yonedaEquiv.symm.injective (congrArg (fun k ↦ k.left) h)

/-- The action of a fibre point of `G_U` on a relative point of an
algebraic-space torsor. -/
def toSheafTorsorSMul {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : Over U.left)
    (gp : SheafTorsors.FiberPoint G b V) (x : RelativePoint G X V) :
    RelativePoint G X V where
  val :=
    yonedaEquiv
      ((lift (asPullbackGroupHom G gp) (RelativePoint.asOverHom G x) ≫
        X.mod.smul).left)
  over_U := by
    rw [← yonedaEquiv_comp]
    congr 1
    exact Over.w (lift (asPullbackGroupHom G gp) (RelativePoint.asOverHom G x) ≫ X.mod.smul)

/-- The action on relative points is the usual action on morphisms into `X`. -/
theorem RelativePoint.asOverHom_smul {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : Over U.left)
    (gp : SheafTorsors.FiberPoint G b V) (x : RelativePoint G X V) :
    RelativePoint.asOverHom G (toSheafTorsorSMul G X V gp x) =
      asPullbackGroupHom G gp • RelativePoint.asOverHom G x := by
  apply Over.OverMorphism.ext
  change yonedaEquiv.symm (yonedaEquiv _) = _
  exact yonedaEquiv.symm_apply_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The unit in the pulled-back group projects to the unit in `G`. -/
theorem baseChange_one_fst {U : Over S} (b : ofOver U ⟶ B) :
    η[(baseChange G b).X].left ≫ Limits.pullback.fst G.X.hom b = b ≫ η[G.X].left := by
  change ((Functor.LaxMonoidal.ε (Over.pullback b)).left ≫
    Limits.pullback.lift (Limits.pullback.fst (𝟙 B) b ≫ η[G.X].left)
      (Limits.pullback.snd (𝟙 B) b) _) ≫ Limits.pullback.fst G.X.hom b = _
  rw [Category.assoc, Limits.pullback.lift_fst]
  have hw : (Functor.LaxMonoidal.ε (Over.pullback b)).left ≫
      Limits.pullback.snd (𝟙 B) b = 𝟙 (ofOver U) :=
    Over.w (Functor.LaxMonoidal.ε (Over.pullback b))
  have hc : Limits.pullback.fst (𝟙 B) b = Limits.pullback.snd (𝟙 B) b ≫ b := by
    simpa only [Category.comp_id] using (Limits.pullback.condition (f := 𝟙 B) (g := b))
  rw [hc, ← Category.assoc, ← Category.assoc, hw]
  exact congrArg (fun t : ofOver U ⟶ B ↦ t ≫ η[G.X].left) (Category.id_comp b)

set_option backward.isDefEq.respectTransparency false in
/-- The fibre-point comparison preserves the identity. -/
theorem asPullbackGroupHom_one {U : Over S} {b : ofOver U ⟶ B} (V : Over U.left) :
    asPullbackGroupHom G (1 : SheafTorsors.FiberPoint G b V) = 1 := by
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst G.X.hom b = _
    rw [Limits.pullback.lift_fst]
    change yonedaEquiv.symm (yonedaEquiv _) = _
    rw [Equiv.symm_apply_apply]
    change (ofOverMap (overMapHom V) ≫ b) ≫ η[G.X].left =
      (ofOverMap (overMapHom V) ≫ η[(baseChange G b).X].left) ≫
        Limits.pullback.fst G.X.hom b
    simp only [Category.assoc, baseChange_one_fst]
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd G.X.hom b = _
    rw [Limits.pullback.lift_snd]
    exact (Over.w (1 : Over.mk (ofOverMap (overMapHom V)) ⟶ (baseChange G b).X)).symm

/-- Identity-action law for the sheaf-level action. -/
theorem toSheafTorsorSMul_one {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : Over U.left)
    (x : RelativePoint G X V) :
    toSheafTorsorSMul G X V 1 x = x := by
  apply RelativePoint.asOverHom_injective G
  rw [RelativePoint.asOverHom_smul, asPullbackGroupHom_one]
  exact one_smul _ _

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication in the pulled-back group projects to multiplication in `G`. -/
theorem baseChange_mul_fst {U : Over S} (b : ofOver U ⟶ B) :
    μ[(baseChange G b).X].left ≫ Limits.pullback.fst G.X.hom b =
      (Functor.LaxMonoidal.μ (Over.pullback b) G.X G.X).left ≫
        Limits.pullback.fst (G.X ⊗ G.X).hom b ≫ μ[G.X].left := by
  change ((Functor.LaxMonoidal.μ (Over.pullback b) G.X G.X).left ≫
    Limits.pullback.lift (Limits.pullback.fst (G.X ⊗ G.X).hom b ≫ μ[G.X].left)
      (Limits.pullback.snd (G.X ⊗ G.X).hom b) _) ≫ Limits.pullback.fst G.X.hom b = _
  rw [Category.assoc, Limits.pullback.lift_fst]

set_option backward.isDefEq.respectTransparency false in
/-- The fibre-point comparison preserves multiplication. -/
theorem asPullbackGroupHom_mul {U : Over S} {b : ofOver U ⟶ B} {V : Over U.left}
    (gp gp' : SheafTorsors.FiberPoint G b V) :
    asPullbackGroupHom G (gp * gp') = asPullbackGroupHom G gp * asPullbackGroupHom G gp' := by
  let a := asPullbackGroupHom G gp
  let a' := asPullbackGroupHom G gp'
  have hm : (lift a a').left ≫ (Functor.LaxMonoidal.μ (Over.pullback b) G.X G.X).left ≫
      Limits.pullback.fst (G.X ⊗ G.X).hom b =
      (lift (SheafTorsors.FiberPoint.asOverHom G gp)
        (SheafTorsors.FiberPoint.asOverHom G gp')).left := by
    apply Limits.pullback.hom_ext
    · simp only [Category.assoc, Over.μ_pullback_left_fst_fst]
      simp only [← Category.assoc, Over.lift_left, a, a', asPullbackGroupHom,
        Over.homMk_left, Limits.pullback.lift_fst]
      change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst
        (Limits.pullback.snd G.X.hom b) (Limits.pullback.snd G.X.hom b)) ≫
          Limits.pullback.fst G.X.hom b =
        (SheafTorsors.FiberPoint.asOverHom G gp).left
      rw [Limits.pullback.lift_fst, Limits.pullback.lift_fst]
      rfl
    · simp only [Category.assoc, Over.μ_pullback_left_fst_snd]
      simp only [← Category.assoc, Over.lift_left, a, a', asPullbackGroupHom,
        Over.homMk_left, Limits.pullback.lift_snd]
      change (Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd
        (Limits.pullback.snd G.X.hom b) (Limits.pullback.snd G.X.hom b)) ≫
          Limits.pullback.fst G.X.hom b =
        (SheafTorsors.FiberPoint.asOverHom G gp').left
      rw [Limits.pullback.lift_snd, Limits.pullback.lift_fst]
      rfl
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst G.X.hom b = _
    rw [Limits.pullback.lift_fst]
    change yonedaEquiv.symm (yonedaEquiv _) = _
    rw [Equiv.symm_apply_apply]
    change (lift (SheafTorsors.FiberPoint.asOverHom G gp)
        (SheafTorsors.FiberPoint.asOverHom G gp')).left ≫ μ[G.X].left =
      ((lift a a').left ≫ μ[(baseChange G b).X].left) ≫ Limits.pullback.fst G.X.hom b
    calc
      _ = ((lift a a').left ≫ (Functor.LaxMonoidal.μ (Over.pullback b) G.X G.X).left ≫
          Limits.pullback.fst (G.X ⊗ G.X).hom b) ≫ μ[G.X].left :=
        congrArg (fun t ↦ t ≫ μ[G.X].left) hm.symm
      _ = _ := by simp only [Category.assoc, baseChange_mul_fst]
  · change Limits.pullback.lift _ _ _ ≫ Limits.pullback.snd G.X.hom b = _
    rw [Limits.pullback.lift_snd]
    exact (Over.w (a * a')).symm

/-- Compatibility of the sheaf-level action with multiplication in `G`. -/
theorem toSheafTorsorSMul_mul {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : Over U.left)
    (gp gp' : SheafTorsors.FiberPoint G b V) (x : RelativePoint G X V) :
    toSheafTorsorSMul G X V (gp * gp') x =
      toSheafTorsorSMul G X V gp (toSheafTorsorSMul G X V gp' x) := by
  apply RelativePoint.asOverHom_injective G
  rw [RelativePoint.asOverHom_smul, RelativePoint.asOverHom_smul,
    RelativePoint.asOverHom_smul, asPullbackGroupHom_mul]
  exact mul_smul _ _ _

/-- The `MulAction` of `U ×_{b,ℬ} 𝒢` on the relative points of `X`. -/
@[implicit_reducible]
def toSheafTorsorMulAction {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) (V : Over U.left) :
    MulAction ((baseChangeGroupSheaf G b).obj.obj (op V))
      ((relativePointSheaf G X).obj.obj (op V)) where
  smul := toSheafTorsorSMul G X V
  one_smul := toSheafTorsorSMul_one G X V
  mul_smul := toSheafTorsorSMul_mul G X V

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a fibre point commutes with its morphism into the pullback. -/
theorem asPullbackGroupHom_res_left {U : Over S} {b : ofOver U ⟶ B}
    {V W : Over U.left} (f : W ⟶ V) (gp : SheafTorsors.FiberPoint G b V) :
    (asPullbackGroupHom G (SheafTorsors.FiberPoint.res G f gp)).left =
      ofOverMap ((Over.map U.hom).map f) ≫ (asPullbackGroupHom G gp).left := by
  apply Limits.pullback.hom_ext
  · simp only [asPullbackGroupHom, Over.homMk_left, Limits.pullback.lift_fst,
      Category.assoc, Limits.pullback.lift_fst]
    exact yonedaEquiv_symm_map ((Over.map U.hom).map f).op gp.val
  · simp only [asPullbackGroupHom, Over.homMk_left, Limits.pullback.lift_snd,
      Category.assoc, Limits.pullback.lift_snd]
    rw [← ofOverMap_comp]
    congr 1
    exact Over.OverMorphism.ext (Over.w f).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a relative point is precomposition of its associated morphism. -/
theorem RelativePoint.asOverHom_res_left {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)} {V W : Over U.left} (f : W ⟶ V)
    (x : RelativePoint G X V) :
    (RelativePoint.asOverHom G (RelativePoint.res G X f x)).left =
      ofOverMap ((Over.map U.hom).map f) ≫ (RelativePoint.asOverHom G x).left :=
  yonedaEquiv_symm_map ((Over.map U.hom).map f).op x.val

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the sheaf-level action for restriction maps. -/
theorem toSheafTorsor_act_naturality {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b)) {V W : Over U.left} (f : W ⟶ V)
    (gp : (baseChangeGroupSheaf G b).obj.obj (op V))
    (x : (relativePointSheaf G X).obj.obj (op V)) :
    (relativePointSheaf G X).obj.map f.op (toSheafTorsorSMul G X V gp x) =
      toSheafTorsorSMul G X W ((baseChangeGroupSheaf G b).obj.map f.op gp)
        ((relativePointSheaf G X).obj.map f.op x) := by
  let k : Over.mk (ofOverMap (overMapHom W)) ⟶ Over.mk (ofOverMap (overMapHom V)) :=
    Over.homMk (ofOverMap ((Over.map U.hom).map f)) (by
      change ofOverMap ((Over.map U.hom).map f) ≫ ofOverMap (overMapHom V) =
        ofOverMap (overMapHom W)
      rw [← ofOverMap_comp]
      congr 1
      exact Over.OverMorphism.ext (Over.w f))
  have hg : k ≫ asPullbackGroupHom G gp =
      asPullbackGroupHom G (SheafTorsors.FiberPoint.res G f gp) := by
    apply Over.OverMorphism.ext
    exact (asPullbackGroupHom_res_left G f gp).symm
  have hx : k ≫ RelativePoint.asOverHom G x =
      RelativePoint.asOverHom G (RelativePoint.res G X f x) := by
    apply Over.OverMorphism.ext
    exact (RelativePoint.asOverHom_res_left G f x).symm
  apply RelativePoint.ext
  change X.X.left.functorOfPoints.map ((Over.map U.hom).map f).op
      (yonedaEquiv ((asPullbackGroupHom G gp • RelativePoint.asOverHom G x).left)) =
    yonedaEquiv ((asPullbackGroupHom G (SheafTorsors.FiberPoint.res G f gp) •
      RelativePoint.asOverHom G (RelativePoint.res G X f x)).left)
  rw [yonedaEquiv_naturality]
  congr 1
  have h := congrArg (fun m ↦ m.left)
    (ModObj.comp_smul k (asPullbackGroupHom G gp) (RelativePoint.asOverHom G x))
  rw [hg, hx] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf-level action of an fppf `G_U`-torsor is pretransitive. -/
theorem toSheafTorsor_isPretransitive {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b))
    (hX : IsStandardTorsor (baseChange G b) X .fppf) (V : Over U.left) :
    @MulAction.IsPretransitive _ _
      (toSheafTorsorMulAction G X V).toSMul := by
  letI := toSheafTorsorMulAction G X V
  refine { exists_smul_eq := ?_ }
  intro x y
  obtain ⟨g, hg, _⟩ := (Mod.isPseudoTorsor_iff_forall_existsUnique_smul X).mp
    hX.isPseudoTorsor _ (RelativePoint.asOverHom G x) (RelativePoint.asOverHom G y)
  obtain ⟨gp, rfl⟩ := (asPullbackGroupHom_bijective G).surjective g
  refine ⟨gp, ?_⟩
  apply RelativePoint.asOverHom_injective G
  change RelativePoint.asOverHom G (toSheafTorsorSMul G X V gp x) =
    RelativePoint.asOverHom G y
  exact (RelativePoint.asOverHom_smul G X V gp x).trans hg

/-- The sheaf-level action of an fppf `G_U`-torsor is free. -/
theorem toSheafTorsor_isCancelSMul {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b))
    (hX : IsStandardTorsor (baseChange G b) X .fppf) (V : Over U.left) :
    @IsCancelSMul _ _ (toSheafTorsorMulAction G X V).toSMul := by
  letI := toSheafTorsorMulAction G X V
  refine { toIsLeftCancelSMul := inferInstance, right_cancel' := ?_ }
  intro gp gp' x h
  apply (asPullbackGroupHom_bijective G).injective
  have hs : asPullbackGroupHom G gp • RelativePoint.asOverHom G x =
      asPullbackGroupHom G gp' • RelativePoint.asOverHom G x := by
    rw [← RelativePoint.asOverHom_smul, ← RelativePoint.asOverHom_smul]
    exact congrArg (RelativePoint.asOverHom G) h
  exact ((Mod.isPseudoTorsor_iff_forall_existsUnique_smul X).mp hX.isPseudoTorsor _
    (RelativePoint.asOverHom G x)
    (asPullbackGroupHom G gp' • RelativePoint.asOverHom G x)).unique hs rfl

/-- The sheaf of relative points of an fppf torsor is locally nonempty. -/
theorem toSheafTorsor_locallyNonempty {U : Over S} {b : ofOver U ⟶ B}
    (X : Action (baseChange G b))
    (hX : IsStandardTorsor (baseChange G b) X .fppf) (V : Over U.left) :
    ∃ 𝒮 : Sieve V, 𝒮 ∈ Scheme.fppfTopology.over U.left V ∧
      ∀ ⦃W : Over U.left⦄ (f : W ⟶ V), 𝒮 f →
        Nonempty ((relativePointSheaf G X).obj.obj (op W)) := sorry

/-- View an algebraic-space fppf `G_U`-torsor as a sheaf torsor under
`U ×_{b,ℬ} 𝒢`. -/
def toSheafTorsor {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)}
    (hX : IsStandardTorsor (baseChange G b) X .fppf) :
    Sheaf.Torsor (baseChangeGroupSheaf G b) where
  carrier := relativePointSheaf G X
  mulAction := toSheafTorsorMulAction G X
  act_naturality := toSheafTorsor_act_naturality G X
  isPretransitive := toSheafTorsor_isPretransitive G X hX
  isCancelSMul := toSheafTorsor_isCancelSMul G X hX
  locallyNonempty := toSheafTorsor_locallyNonempty G X hX

/-- The carrier of `toSheafTorsor` is the sheaf of relative points of `X`
on `(Sch/U)_fppf`. -/
theorem toSheafTorsor_carrier {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)}
    (hX : IsStandardTorsor (baseChange G b) X .fppf) :
    (toSheafTorsor G hX).carrier = relativePointSheaf G X := rfl

/-- Sections of `toSheafTorsor` over `V` are relative points of `X` over
`V → U`. -/
theorem toSheafTorsor_obj {U : Over S} {b : ofOver U ⟶ B}
    {X : Action (baseChange G b)}
    (hX : IsStandardTorsor (baseChange G b) X .fppf) (V : Over U.left) :
    (toSheafTorsor G hX).carrier.obj.obj (op V) = RelativePoint G X V := rfl

/-- Send an object of `G`-Torsors to the corresponding object of `𝒢/ℬ`-Torsors. -/
def functorObj (ξ : Torsors.Obj G) : SheafTorsors.Obj G where
  U := ξ.U
  b := ξ.b
  P := toSheafTorsor G ξ.isTorsor

/-- The comparison functor preserves the underlying scheme and the morphism to `B`. -/
theorem functorObj_spec (ξ : Torsors.Obj G) :
    (functorObj G ξ).U = ξ.U ∧ (functorObj G ξ).b = ξ.b ∧
      (functorObj G ξ).P = toSheafTorsor G ξ.isTorsor := ⟨rfl, rfl, rfl⟩

/-- Inverse image of the relative-point sheaf along `f : U ⟶ U'` has sections
the relative points over `V → U → U'`. -/
theorem inverseImage_relativePointSheaf_obj {U U' : Over S} (f : U ⟶ U')
    {b' : ofOver U' ⟶ B} (X : Action (baseChange G b'))
    (V : (Over U.left)ᵒᵖ) :
    ((AlgebraicGeometry.SheafTorsors.inverseImage f).obj (relativePointSheaf G X)).obj.obj V =
      RelativePoint G X ((Over.map f.left).obj V.unop) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Transport a relative point of `ξ` along a morphism of `G`-Torsors. -/
def functorMapRelativePoint {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : Over ξ.U.left) (x : RelativePoint G ξ.X V) :
    RelativePoint G ξ'.X ((Over.map α.f.left).obj V) where
  val :=
    ξ'.X.X.left.functorOfPoints.map (baseOverIso α.f V).symm.hom.op
      ((Limits.pullback.fst (C := AlgebraicSpace S) ξ'.X.X.hom (ofOverMap α.f)).app
        (op ((Over.map ξ.U.hom).obj V))
        (α.g.hom.left.app (op ((Over.map ξ.U.hom).obj V)) x.val))
  over_U := by
    rw [NatTrans.naturality_apply]
    have h : ξ'.X.X.hom.app (op ((Over.map ξ.U.hom).obj V))
        ((Limits.pullback.fst ξ'.X.X.hom (ofOverMap α.f)).app _
          (α.g.hom.left.app _ x.val)) =
        yonedaEquiv (ofOverMap (overMapHom V) ≫ ofOverMap α.f) := by
      change (α.g.hom.left ≫ Limits.pullback.fst _ _ ≫ ξ'.X.X.hom).app _ x.val = _
      have hw : α.g.hom.left ≫ Limits.pullback.snd ξ'.X.X.hom (ofOverMap α.f) =
          ξ.X.X.hom := Over.w α.g.hom
      rw [Limits.pullback.condition, ← Category.assoc, hw]
      change (ofOverMap α.f).app _ (ξ.X.X.hom.app _ x.val) = _
      rw [x.over_U]
      rfl
    rw [h, yonedaEquiv_naturality]
    apply congrArg yonedaEquiv
    change ofOverMap (baseOverIso α.f V).symm.hom ≫
      (ofOverMap (overMapHom V) ≫ ofOverMap α.f) =
        ofOverMap (overMapHom ((Over.map α.f.left).obj V))
    rw [← ofOverMap_comp, ← ofOverMap_comp]
    congr 1

set_option backward.isDefEq.respectTransparency false in
/-- Transport a relative point of `ξ'` back along a morphism of `G`-Torsors. -/
def functorMapRelativePointInv {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : Over ξ.U.left) (x : RelativePoint G ξ'.X ((Over.map α.f.left).obj V)) :
    RelativePoint G ξ.X V where
  val :=
    α.g.inv.left.app (op ((Over.map ξ.U.hom).obj V))
      (yonedaEquiv
        (Limits.pullback.lift (C := AlgebraicSpace S)
          (yonedaEquiv.symm
            (ξ'.X.X.left.functorOfPoints.map (baseOverIso α.f V).hom.op x.val))
          (ofOverMap (overMapHom V))
          (by
            rw [yonedaEquiv_symm_map]
            change (ofOverMap (baseOverIso α.f V).hom ≫ yonedaEquiv.symm x.val) ≫
              ξ'.X.X.hom = ofOverMap (overMapHom V) ≫ ofOverMap α.f
            have hw : (yonedaEquiv.symm x.val : ofOver _ ⟶ ξ'.X.X.left) ≫ ξ'.X.X.hom =
                ofOverMap (overMapHom ((Over.map α.f.left).obj V)) :=
              RelativePoint.asOverHom_w G x
            calc
              _ = ofOverMap (baseOverIso α.f V).hom ≫
                  ofOverMap (overMapHom ((Over.map α.f.left).obj V)) :=
                (Category.assoc _ _ _).trans
                  (congrArg (fun t ↦ ofOverMap (baseOverIso α.f V).hom ≫ t) hw)
              _ = _ := by
                rw [← ofOverMap_comp, ← ofOverMap_comp]
                congr 1)))
  over_U := by
    rw [← yonedaEquiv_comp, ← yonedaEquiv_comp]
    congr 1
    change (_ ≫ α.g.inv.left) ≫ ξ.X.X.hom = ofOverMap (overMapHom V)
    rw [Category.assoc, Over.w α.g.inv]
    simp

/-- Component of the comparison sheaf map on relative-point sections. -/
def functorMapCarrierHomApp {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : (Over ξ.U.left)ᵒᵖ) :
    (functorObj G ξ).P.carrier.obj.obj V ⟶
      ((AlgebraicGeometry.SheafTorsors.inverseImage α.f).obj (functorObj G ξ').P.carrier).obj.obj V :=
  TypeCat.ofHom fun x ↦ functorMapRelativePoint G α V.unop x

/-- `functorMapCarrierHomApp` is transport of relative points along `α`. -/
theorem functorMapCarrierHomApp_apply {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : (Over ξ.U.left)ᵒᵖ) (x : RelativePoint G ξ.X V.unop) :
    functorMapCarrierHomApp G α V x = functorMapRelativePoint G α V.unop x := rfl

/-- Component of the inverse comparison sheaf map on relative-point sections. -/
def functorMapCarrierInvApp {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : (Over ξ.U.left)ᵒᵖ) :
    ((AlgebraicGeometry.SheafTorsors.inverseImage α.f).obj (functorObj G ξ').P.carrier).obj.obj V ⟶
      (functorObj G ξ).P.carrier.obj.obj V :=
  TypeCat.ofHom fun x ↦ functorMapRelativePointInv G α V.unop x

/-- `functorMapCarrierInvApp` is inverse transport of relative points along `α`. -/
theorem functorMapCarrierInvApp_apply {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : (Over ξ.U.left)ᵒᵖ)
    (x : RelativePoint G ξ'.X ((Over.map α.f.left).obj V.unop)) :
    functorMapCarrierInvApp G α V x = functorMapRelativePointInv G α V.unop x := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forward transport on relative points, expressed as a map of total spaces. -/
theorem functorMapRelativePoint_val {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : Over ξ.U.left) (x : RelativePoint G ξ.X V) :
    yonedaEquiv.symm (functorMapRelativePoint G α V x).val =
      ofOverMap (baseOverIso α.f V).symm.hom ≫ yonedaEquiv.symm x.val ≫
        α.g.hom.left ≫ Limits.pullback.fst ξ'.X.X.hom (ofOverMap α.f) := by
  dsimp only [functorMapRelativePoint]
  rw [yonedaEquiv_symm_map, ← yonedaEquiv_symm_naturality_right]
  have h := yonedaEquiv_symm_naturality_right ((Over.map ξ.U.hom).obj V)
    α.g.hom.left x.val
  convert! congrArg (fun k ↦ ofOverMap (baseOverIso α.f V).symm.hom ≫ k ≫
    Limits.pullback.fst ξ'.X.X.hom (ofOverMap α.f)) h.symm using 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two legs used for inverse transport agree over the base. -/
theorem functorMapRelativePointInv_w {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : Over ξ.U.left)
    (x : RelativePoint G ξ'.X ((Over.map α.f.left).obj V)) :
    (ofOverMap (baseOverIso α.f V).hom ≫ yonedaEquiv.symm x.val) ≫ ξ'.X.X.hom =
      ofOverMap (overMapHom V) ≫ ofOverMap α.f := by
  calc
    _ = ofOverMap (baseOverIso α.f V).hom ≫
        ofOverMap (overMapHom ((Over.map α.f.left).obj V)) :=
      (Category.assoc _ _ _).trans
        (congrArg (fun k ↦ ofOverMap (baseOverIso α.f V).hom ≫ k)
          (RelativePoint.asOverHom_w G x))
    _ = _ := by
      rw [← ofOverMap_comp, ← ofOverMap_comp]
      congr 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse transport on relative points, expressed using the pullback lift. -/
theorem functorMapRelativePointInv_val {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    (V : Over ξ.U.left)
    (x : RelativePoint G ξ'.X ((Over.map α.f.left).obj V)) :
    yonedaEquiv.symm (functorMapRelativePointInv G α V x).val =
      Limits.pullback.lift (C := AlgebraicSpace S)
        (ofOverMap (baseOverIso α.f V).hom ≫ yonedaEquiv.symm x.val)
        (ofOverMap (overMapHom V)) (functorMapRelativePointInv_w G α V x) ≫ α.g.inv.left := by
  simp only [functorMapRelativePointInv, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply]
  congr 1
  apply Limits.pullback.hom_ext
  · simp only [Limits.pullback.lift_fst]
    exact yonedaEquiv_symm_map _ _
  · simp only [Limits.pullback.lift_snd]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forward transport commutes with restriction of relative points. -/
theorem functorMapRelativePoint_res {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ')
    {V W : Over ξ.U.left} (f : W ⟶ V) (x : RelativePoint G ξ.X V) :
    functorMapRelativePoint G α W (RelativePoint.res G ξ.X f x) =
      RelativePoint.res G ξ'.X ((Over.map α.f.left).map f)
        (functorMapRelativePoint G α V x) := by
  apply RelativePoint.ext
  apply yonedaEquiv.symm.injective
  rw [functorMapRelativePoint_val]
  change _ = yonedaEquiv.symm (ξ'.X.X.left.functorOfPoints.map
    ((Over.map ξ'.U.hom).map ((Over.map α.f.left).map f)).op
      (functorMapRelativePoint G α V x).val)
  conv_rhs => rw [yonedaEquiv_symm_map, functorMapRelativePoint_val]
  change ofOverMap (baseOverIso α.f W).symm.hom ≫
      yonedaEquiv.symm (ξ.X.X.left.functorOfPoints.map ((Over.map ξ.U.hom).map f).op x.val) ≫
        α.g.hom.left ≫ Limits.pullback.fst _ _ = _
  rw [yonedaEquiv_symm_map]
  have h : (baseOverIso α.f W).symm.hom ≫ (Over.map ξ.U.hom).map f =
      (Over.map ξ'.U.hom).map ((Over.map α.f.left).map f) ≫
        (baseOverIso α.f V).symm.hom := by
    apply Over.OverMorphism.ext
    simp [baseOverIso]
  have hh := congrArg (fun k ↦ ofOverMap k ≫ yonedaEquiv.symm x.val ≫
    α.g.hom.left ≫ Limits.pullback.fst ξ'.X.X.hom (ofOverMap α.f)) h
  convert! hh using 1

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Inverse transport after forward transport fixes every relative point. -/
theorem functorMapRelativePointInv_forward {ξ ξ' : Torsors.Obj G}
    (α : Torsors.Hom ξ ξ') (V : Over ξ.U.left) (x : RelativePoint G ξ.X V) :
    functorMapRelativePointInv G α V (functorMapRelativePoint G α V x) = x := by
  apply RelativePoint.ext
  apply yonedaEquiv.symm.injective
  rw [functorMapRelativePointInv_val]
  simp only [functorMapRelativePoint_val]
  have hi : ofOverMap (baseOverIso α.f V).hom ≫
      ofOverMap (baseOverIso α.f V).symm.hom = 𝟙 _ := by
    rw [← ofOverMap_comp, Iso.symm_hom, Iso.hom_inv_id, ofOverMap_id]
  simp only [← Category.assoc, hi, Category.id_comp]
  let a := RelativePoint.asOverHom G x ≫ α.g.hom
  have ha : a.left ≫ Limits.pullback.snd ξ'.X.X.hom (ofOverMap α.f) =
      ofOverMap (overMapHom V) := Over.w a
  have hl : Limits.pullback.lift (C := AlgebraicSpace S)
      (a.left ≫ Limits.pullback.fst ξ'.X.X.hom (ofOverMap α.f))
      (ofOverMap (overMapHom V)) (by
        rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, ha]) = a.left := by
    apply Limits.pullback.hom_ext
    · exact Limits.pullback.lift_fst _ _ _
    · exact (Limits.pullback.lift_snd _ _ _).trans ha.symm
  change Limits.pullback.lift (C := AlgebraicSpace S)
      (a.left ≫ Limits.pullback.fst ξ'.X.X.hom (ofOverMap α.f))
      (ofOverMap (overMapHom V)) _ ≫ α.g.inv.left = yonedaEquiv.symm x.val
  rw [hl]
  have h : (RelativePoint.asOverHom G x ≫ α.g.hom) ≫ α.g.inv =
      RelativePoint.asOverHom G x := by simp
  exact congrArg (fun k ↦ k.left) h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Forward transport after inverse transport fixes every relative point. -/
theorem functorMapRelativePoint_forwardInv {ξ ξ' : Torsors.Obj G}
    (α : Torsors.Hom ξ ξ') (V : Over ξ.U.left)
    (x : RelativePoint G ξ'.X ((Over.map α.f.left).obj V)) :
    functorMapRelativePoint G α V (functorMapRelativePointInv G α V x) = x := by
  apply RelativePoint.ext
  apply yonedaEquiv.symm.injective
  rw [functorMapRelativePoint_val, functorMapRelativePointInv_val]
  have hg := congrArg (fun k ↦ k.left) α.g.inv_hom_id
  change α.g.inv.left ≫ α.g.hom.left = 𝟙 _ at hg
  simp only [Category.assoc, ← Category.assoc α.g.inv.left α.g.hom.left, hg,
    Category.id_comp, Limits.pullback.lift_fst]
  have hi : ofOverMap (baseOverIso α.f V).symm.hom ≫
      ofOverMap (baseOverIso α.f V).hom = 𝟙 _ := by
    rw [← ofOverMap_comp, Iso.symm_hom, Iso.inv_hom_id, ofOverMap_id]
  rw [← Category.assoc, hi, Category.id_comp]

/-- Inverse transport commutes with restriction because forward transport does. -/
theorem functorMapRelativePointInv_res {ξ ξ' : Torsors.Obj G}
    (α : Torsors.Hom ξ ξ') {V W : Over ξ.U.left} (f : W ⟶ V)
    (x : RelativePoint G ξ'.X ((Over.map α.f.left).obj V)) :
    functorMapRelativePointInv G α W
        (RelativePoint.res G ξ'.X ((Over.map α.f.left).map f) x) =
      RelativePoint.res G ξ.X f (functorMapRelativePointInv G α V x) := by
  apply (Function.LeftInverse.injective (functorMapRelativePointInv_forward G α W))
  rw [functorMapRelativePoint_forwardInv, functorMapRelativePoint_res,
    functorMapRelativePoint_forwardInv]

/-- The sheaf map on carriers induced by an isomorphism of algebraic-space torsors. -/
def functorMapCarrierHom {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ') :
    (functorObj G ξ).P.carrier ⟶
      (AlgebraicGeometry.SheafTorsors.inverseImage α.f).obj (functorObj G ξ').P.carrier :=
  Sheaf.homEquiv.symm
    { app := fun V ↦ functorMapCarrierHomApp G α V
      naturality := by
        intro V W f
        apply ConcreteCategory.hom_ext
        intro x
        exact functorMapRelativePoint_res G α f.unop x }

/-- The inverse sheaf map on carriers induced by an isomorphism of algebraic-space torsors. -/
def functorMapCarrierInv {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ') :
    (AlgebraicGeometry.SheafTorsors.inverseImage α.f).obj (functorObj G ξ').P.carrier ⟶
      (functorObj G ξ).P.carrier :=
  Sheaf.homEquiv.symm
    { app := fun V ↦ functorMapCarrierInvApp G α V
      naturality := by
        intro V W f
        apply ConcreteCategory.hom_ext
        intro x
        exact functorMapRelativePointInv_res G α f.unop x }

/-- The carrier isomorphism `f⁻¹𝒳' ≅ 𝒳` associated to a morphism of
algebraic-space torsors. -/
def functorMapCarrierIso {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ') :
    (AlgebraicGeometry.SheafTorsors.inverseImage α.f).obj (functorObj G ξ').P.carrier ≅
      (functorObj G ξ).P.carrier where
  hom := functorMapCarrierInv G α
  inv := functorMapCarrierHom G α
  hom_inv_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro x
    exact functorMapRelativePoint_forwardInv G α V.unop x
  inv_hom_id := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro x
    exact functorMapRelativePointInv_forward G α V.unop x

/-- The carrier isomorphism of the comparison functor is equivariant. -/
theorem functorMap_equivariant {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ') :
    SheafTorsors.IsEquivariant G (functorObj G ξ) (functorObj G ξ') α.f α.comm
      (functorMapCarrierIso G α) := sorry

/-- Send a morphism of `G`-Torsors to the corresponding morphism of `𝒢/ℬ`-Torsors. -/
def functorMap {ξ ξ' : Torsors.Obj G} (α : Torsors.Hom ξ ξ') :
    SheafTorsors.Hom (functorObj G ξ) (functorObj G ξ') where
  f := α.f
  comm := α.comm
  g := functorMapCarrierIso G α
  equivariant := functorMap_equivariant G α

/-- The comparison functor on objects of `G`-Torsors and `𝒢/ℬ`-Torsors. -/
def functor : Torsors.Obj G ⥤ SheafTorsors.Obj G where
  obj ξ := functorObj G ξ
  map α := functorMap G α
  map_id := sorry
  map_comp := sorry

/-- The comparison functor sends `(U, b, X)` to `(U, b, toSheafTorsor X)`. -/
theorem functor_obj (ξ : Torsors.Obj G) :
    (functor G).obj ξ = functorObj G ξ := rfl

/-- The comparison functor lies over `(Sch/S)_fppf`. -/
theorem basedFunctor_w : functor G ⋙ SheafTorsors.forget G = Torsors.forget G := rfl

/-- The based comparison functor of classifying stacks over `(Sch/S)_fppf`. -/
def basedFunctor :
    (Torsors.stack G).toBasedCategory ⥤ᵇ
      (AlgebraicGeometry.SheafTorsorsOver.stack
        (RelativeSheafComparison.relativeGroup G)).toBasedCategory where
  toFunctor := functor G ⋙ SheafTorsors.toRelativeFunctor G
  w := rfl

/-- The comparison 1-morphism of stacks `G`-Torsors ⟶ `𝒢/ℬ`-Torsors. -/
def toSheafHom : Torsors.stack G ⟶
    AlgebraicGeometry.SheafTorsorsOver.stack (RelativeSheafComparison.relativeGroup G) :=
  StackOver.Groupoids.Hom.lift
    (FiberedCategoryOver.Groupoids.ofBasedFunctor (basedFunctor G))

/-- The comparison 1-morphism is the lift of `basedFunctor`. -/
theorem toSheafHom_eq :
    toSheafHom G =
      StackOver.Groupoids.Hom.lift
        (FiberedCategoryOver.Groupoids.ofBasedFunctor (basedFunctor G)) := rfl

/-- Viewing an fppf torsor under a group algebraic space as its sheaf of relative
points gives an equivalence of stacks in groupoids over the fppf site. -/
instance toSheafHom_isEquivalence {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupAlgebraicSpace B) :
    CategoryTheory.BasedFunctor.IsEquivalence (basedFunctor G) := sorry

end AlgebraicGeometry.GroupAlgebraicSpace.Classifying
