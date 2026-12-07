module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianMonoidal

/-! Restriction of group algebraic-space actions along invariant morphisms. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj MonoidalLeftAction

noncomputable section

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Action

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
variable (G : GroupAlgebraicSpace B) (X : Action G)

set_option backward.isDefEq.respectTransparency false in
/-- The morphism `(G ×_B F) ×_F X ⟶ G` over `B`. -/
def restrictToSmulHomG {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F) :
    Over.mk (((GroupAlgebraicSpace.baseChange G f).X ⊗ Over.mk q).hom ≫ f) ⟶
      G.X :=
  Over.homMk
    ((fst (GroupAlgebraicSpace.baseChange G f).X (Over.mk q)).left ≫
      CategoryTheory.Limits.pullback.fst G.X.hom f)
    (by
      change ((_ ≫ CategoryTheory.Limits.pullback.fst G.X.hom f) ≫ G.X.hom) =
        ((GroupAlgebraicSpace.baseChange G f).X ⊗ Over.mk q).hom ≫ f
      rw [Category.assoc, CategoryTheory.Limits.pullback.condition, ← Category.assoc]
      exact congrArg (fun k => k ≫ f)
        (Over.w (fst (GroupAlgebraicSpace.baseChange G f).X (Over.mk q))))

/-- The morphism `(G ×_B F) ×_F X ⟶ X` over `B`. -/
def restrictToSmulHomX {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom) :
    Over.mk (((GroupAlgebraicSpace.baseChange G f).X ⊗ Over.mk q).hom ≫ f) ⟶
      X.X :=
  Over.homMk
    (snd (GroupAlgebraicSpace.baseChange G f).X (Over.mk q)).left
    (by
      rw [← hq, ← Category.assoc]
      exact congrArg (fun k => k ≫ f)
        (Over.w (snd (GroupAlgebraicSpace.baseChange G f).X (Over.mk q))))

/-- The left component of `restrictToSmulHomG` is the composite of the first
projection with the canonical categorical pullback projection to `G`. -/
theorem restrictToSmulHomG_left {F : AlgebraicSpace S} (f : F ⟶ B)
    (q : X.X.left ⟶ F) :
    (restrictToSmulHomG G X f q).left =
      (fst (GroupAlgebraicSpace.baseChange G f).X (Over.mk q)).left ≫
        CategoryTheory.Limits.pullback.fst G.X.hom f := by
  rfl

/-- The left component of `restrictToSmulHomX` is the second projection. -/
theorem restrictToSmulHomX_left {F : AlgebraicSpace S} (f : F ⟶ B)
    (q : X.X.left ⟶ F) (hq : q ≫ f = X.X.hom) :
    (restrictToSmulHomX G X f q hq).left =
      (snd (GroupAlgebraicSpace.baseChange G f).X (Over.mk q)).left := by
  rfl

/-- The underlying algebraic-space map of the restricted `G_F`-action, obtained by
transporting `γ[G.X, X.X]` along the cartesian comparison
`(G ×_B F) ×_F X ⟶ G ×_B X`. -/
def restrictToSmulLeft {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom) :
    ((GroupAlgebraicSpace.baseChange G f).X ⊗ Over.mk q).left ⟶ (Over.mk q).left :=
  (CartesianMonoidalCategory.lift
      (restrictToSmulHomG G X f q) (restrictToSmulHomX G X f q hq)).left ≫
    γ[G.X, X.X].left

set_option backward.isDefEq.respectTransparency false in
/-- The restricted action morphism of `G_F` on `X` in `Over F`. -/
def restrictToSmul {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom)
    (h_eq : (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.t.left ≫ q =
      (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.s.left ≫ q) :
    (GroupAlgebraicSpace.baseChange G f).X ⊗ Over.mk q ⟶ Over.mk q :=
  Over.homMk (restrictToSmulLeft G X f q hq)
    (by
      simp only [GroupoidAlgebraicSpace.toPreRelation,
        AlgebraicSpace.PreRelation.t, AlgebraicSpace.PreRelation.s,
        AlgebraicSpace.PreRelation.ofHom, Over.mk_hom, CategoryTheory.Limits.prod.lift_fst,
        CategoryTheory.Limits.prod.lift_snd] at h_eq
      change γ[G.X, X.X].left ≫ q = (snd G.X X.X).left ≫ q at h_eq
      change ((CartesianMonoidalCategory.lift
        (restrictToSmulHomG G X f q) (restrictToSmulHomX G X f q hq)).left ≫
          γ[G.X, X.X].left) ≫ q = _
      rw [Category.assoc, h_eq, ← Category.assoc, ← Over.comp_left,
        CartesianMonoidalCategory.lift_snd, restrictToSmulHomX_left]
      exact Over.w (snd (GroupAlgebraicSpace.baseChange G f).X (Over.mk q)))

/-- The left component of `restrictToSmul` is `restrictToSmulLeft`. -/
theorem restrictToSmul_left {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom)
    (h_eq : (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.t.left ≫ q =
      (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.s.left ≫ q) :
    (restrictToSmul G X f q hq h_eq).left = restrictToSmulLeft G X f q hq := by
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem restrictToSmul_baseChange_one_left {F : AlgebraicSpace S} (f : F ⟶ B) :
    η[(GroupAlgebraicSpace.baseChange G f).X].left ≫
        Limits.pullback.fst G.X.hom f = f ≫ η[G.X].left := by
  change ((Functor.LaxMonoidal.ε (Over.pullback f)) ≫
    (Over.pullback f).map η[G.X]).left ≫ _ = _
  simp only [Over.comp_left, Over.pullback_map_left, Category.assoc,
    Limits.pullback.lift_fst]
  have hc := Limits.pullback.condition (f := 𝟙 B) (g := f)
  simp only [Category.comp_id] at hc
  simp only [Over.tensorUnit_hom]
  rw [hc]
  have hε : (Functor.LaxMonoidal.ε (Over.pullback f)).left ≫
      Limits.pullback.snd (𝟙 B) f = 𝟙 F := by
    simpa only [Over.pullback_obj_hom, Over.tensorUnit_hom] using
      (Over.w (Functor.LaxMonoidal.ε (Over.pullback f)))
  calc
    _ = ((Functor.LaxMonoidal.ε (Over.pullback f)).left ≫
        Limits.pullback.snd (𝟙 B) f) ≫ (f ≫ η[G.X].left) :=
      (Category.assoc _ _ _).symm
    _ = (𝟙 F) ≫ (f ≫ η[G.X].left) :=
      congrArg (fun k : F ⟶ F => k ≫ (f ≫ η[G.X].left)) hε
    _ = f ≫ η[G.X].left := Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem restrictToSmul_baseChange_mul_left {F : AlgebraicSpace S} (f : F ⟶ B) :
    μ[(GroupAlgebraicSpace.baseChange G f).X].left ≫
        Limits.pullback.fst G.X.hom f =
      Limits.pullback.lift
        ((fst (GroupAlgebraicSpace.baseChange G f).X
          (GroupAlgebraicSpace.baseChange G f).X).left ≫ Limits.pullback.fst G.X.hom f)
        ((snd (GroupAlgebraicSpace.baseChange G f).X
          (GroupAlgebraicSpace.baseChange G f).X).left ≫ Limits.pullback.fst G.X.hom f)
        (by simp [GroupAlgebraicSpace.baseChange, Functor.mapGrp, Over.pullback_obj_hom,
          Category.assoc, Limits.pullback.condition, Limits.pullback.condition_assoc]) ≫ μ[G.X].left := by
  change ((Functor.LaxMonoidal.μ (Over.pullback f) G.X G.X) ≫
    (Over.pullback f).map μ[G.X]).left ≫ _ = _
  simp only [Over.comp_left, Over.pullback_map_left, Category.assoc,
    Limits.pullback.lift_fst]
  rw [← Category.assoc]
  apply congrArg (fun k => k ≫ μ[G.X].left)
  apply Limits.pullback.hom_ext
  · simpa [GroupAlgebraicSpace.baseChange, Functor.mapGrp, Category.assoc] using Over.μ_pullback_left_fst_fst (f := f) G.X G.X
  · simpa [GroupAlgebraicSpace.baseChange, Functor.mapGrp, Category.assoc] using Over.μ_pullback_left_fst_snd (f := f) G.X G.X

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem restrictToSmul_lift_left {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom)
    (h_eq : (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.t.left ≫ q =
      (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.s.left ≫ q)
    {T : Over F} (g : T ⟶ (GroupAlgebraicSpace.baseChange G f).X)
    (x : T ⟶ Over.mk q) :
    let j : (Over.map f).obj (GroupAlgebraicSpace.baseChange G f).X ⟶ G.X :=
      (Over.mapPullbackAdj f).counit.app G.X
    let i : (Over.map f).obj (Over.mk q) ⟶ X.X :=
      Over.homMk (𝟙 X.X.left) (by
        change 𝟙 X.X.left ≫ X.X.hom = q ≫ f
        exact (Category.id_comp X.X.hom).trans hq.symm)
    (lift g x ≫ restrictToSmul G X f q hq h_eq).left =
      (((Over.map f).map g ≫ j) • ((Over.map f).map x ≫ i)).left := by
  dsimp only
  simp only [restrictToSmul_left, restrictToSmulLeft, Hom.smul_def, Over.comp_left]
  rw [← Category.assoc]
  congr 1
  apply Limits.pullback.hom_ext
  · simp [Over.lift_left, restrictToSmulHomG_left, Category.assoc,
      Over.mapPullbackAdj_counit_app]
  · simp [Over.lift_left, restrictToSmulHomX_left, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The identity-action law for `restrictToSmul`. -/
theorem restrictToSmul_one_smul {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom)
    (h_eq : (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.t.left ≫ q =
      (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.s.left ≫ q) :
    η[(GroupAlgebraicSpace.baseChange G f).X] ⊵ₗ Over.mk q ≫
        restrictToSmul G X f q hq h_eq =
      (λₗ (Over.mk q)).hom := by
  let A := (GroupAlgebraicSpace.baseChange G f).X
  let Y : Over F := Over.mk q
  let T := (𝟙_ (Over F)) ⊗ Y
  let g : T ⟶ A := fst _ _ ≫ η[A]
  let x : T ⟶ Y := snd _ _
  have hg : (Over.map f).map g ≫ (Over.mapPullbackAdj f).counit.app G.X =
      (1 : (Over.map f).obj T ⟶ G.X) := by
    apply Over.OverMorphism.ext
    change (fst (𝟙_ (Over F)) Y).left ≫ η[A].left ≫
      Limits.pullback.fst G.X.hom f = _
    rw [restrictToSmul_baseChange_one_left G f]
    simp only [Hom.one_def, Over.comp_left, Over.toUnit_left, Over.map_obj_hom,
      T, Over.tensorObj_hom, Over.tensorUnit_hom, Over.fst_left, Category.assoc]
    exact congrArg (fun k : F ⟶ G.X.left =>
      Limits.pullback.fst (𝟙 F) Y.hom ≫ k)
      (Category.id_comp (f ≫ η[G.X].left)).symm
  have hl : lift g x = η[A] ▷ Y := by
    dsimp [g, x]
    rw [← lift_whiskerRight, lift_fst_snd, Category.id_comp]
  have h := restrictToSmul_lift_left G X f q hq h_eq g x
  dsimp only at h
  rw [hg, one_smul, hl] at h
  apply Over.OverMorphism.ext
  change (η[A] ▷ Y ≫ restrictToSmul G X f q hq h_eq).left = (λ_ Y).hom.left
  refine h.trans ?_
  change x.left ≫ 𝟙 Y.left = (λ_ Y).hom.left
  rw [Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The multiplication-action law for `restrictToSmul`. -/
theorem restrictToSmul_mul_smul {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom)
    (h_eq : (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.t.left ≫ q =
      (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.s.left ≫ q) :
    μ[(GroupAlgebraicSpace.baseChange G f).X] ⊵ₗ Over.mk q ≫
        restrictToSmul G X f q hq h_eq =
      (αₗ (GroupAlgebraicSpace.baseChange G f).X
          (GroupAlgebraicSpace.baseChange G f).X (Over.mk q)).hom ≫
        (GroupAlgebraicSpace.baseChange G f).X ⊴ₗ
            restrictToSmul G X f q hq h_eq ≫
          restrictToSmul G X f q hq h_eq := by
  let A := (GroupAlgebraicSpace.baseChange G f).X
  let Y : Over F := Over.mk q
  let T := (A ⊗ A) ⊗ Y
  let g : T ⟶ A := fst _ _ ≫ fst _ _
  let h : T ⟶ A := fst _ _ ≫ snd _ _
  let x : T ⟶ Y := snd _ _
  let j : (Over.map f).obj A ⟶ G.X := (Over.mapPullbackAdj f).counit.app G.X
  let i : (Over.map f).obj Y ⟶ X.X :=
    Over.homMk (𝟙 X.X.left) (by
      change 𝟙 X.X.left ≫ X.X.hom = q ≫ f
      exact (Category.id_comp X.X.hom).trans hq.symm)
  let a := restrictToSmul G X f q hq h_eq
  have ha (b : T ⟶ A) (y : T ⟶ Y) :
      (lift b y ≫ a).left =
        (((Over.map f).map b ≫ j) • ((Over.map f).map y ≫ i)).left :=
    restrictToSmul_lift_left G X f q hq h_eq b y
  have hm : (Over.map f).map (lift g h ≫ μ[A]) ≫ j =
      ((Over.map f).map g ≫ j) * ((Over.map f).map h ≫ j) := by
    apply Over.OverMorphism.ext
    change (lift g h).left ≫ μ[A].left ≫ Limits.pullback.fst G.X.hom f = _
    rw [restrictToSmul_baseChange_mul_left G f]
    simp only [Hom.mul_def, Over.comp_left]
    rw [← Category.assoc]
    congr 1
    apply Limits.pullback.hom_ext
    · simp [A, Over.lift_left, j, Over.mapPullbackAdj_counit_app, Category.assoc]
    · simp [A, Over.lift_left, j, Over.mapPullbackAdj_counit_app, Category.assoc]
  have hx : (Over.map f).map (lift h x ≫ a) ≫ i =
      ((Over.map f).map h ≫ j) • ((Over.map f).map x ≫ i) := by
    apply Over.OverMorphism.ext
    change (lift h x ≫ a).left ≫ 𝟙 Y.left = _
    rw [Category.comp_id]
    exact ha h x
  have he : (lift (lift g h ≫ μ[A]) x ≫ a).left =
      (lift g (lift h x ≫ a) ≫ a).left := by
    rw [ha, hm, mul_smul, ha, hx]
  have hl : lift (lift g h ≫ μ[A]) x = μ[A] ▷ Y := by
    dsimp [g, h, x]
    rw [lift_comp_fst_snd, ← lift_whiskerRight, lift_fst_snd, Category.id_comp]
  have hr : lift g (lift h x ≫ a) = (α_ A A Y).hom ≫ A ◁ a := by
    dsimp [g, h, x]
    rw [← lift_whiskerLeft, ← lift_lift_associator_hom,
      lift_comp_fst_snd, lift_fst_snd, Category.id_comp]
  rw [hl, hr] at he
  exact Over.OverMorphism.ext he

/-- The `G_F`-action on `X` over `F` obtained from a `G`-action on `X` over `B`
along an invariant morphism `q : X ⟶ F` over `B`. -/
def restrictTo {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom)
    (h_eq : (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.t.left ≫ q =
      (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.s.left ≫ q) :
    Action (GroupAlgebraicSpace.baseChange G f) where
  X := Over.mk q
  mod :=
    { smul := restrictToSmul G X f q hq h_eq
      one_smul := restrictToSmul_one_smul G X f q hq h_eq
      mul_smul := restrictToSmul_mul_smul G X f q hq h_eq }

/-- The carrier of `restrictTo` is `X` viewed over `F` via `q`. -/
theorem restrictTo_X {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom)
    (h_eq : (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.t.left ≫ q =
      (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.s.left ≫ q) :
    (restrictTo G X f q hq h_eq).X = Over.mk q := by
  rfl

/-- The stored action morphism of `restrictTo` is `restrictToSmul`. -/
theorem restrictTo_smul {F : AlgebraicSpace S} (f : F ⟶ B) (q : X.X.left ⟶ F)
    (hq : q ≫ f = X.X.hom)
    (h_eq : (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.t.left ≫ q =
      (GroupoidAlgebraicSpace.ofAction G X).toPreRelation.s.left ≫ q) :
    (restrictTo G X f q hq h_eq).mod.smul = restrictToSmul G X f q hq h_eq := by
  rfl

end AlgebraicGeometry.GroupAlgebraicSpace.Action
