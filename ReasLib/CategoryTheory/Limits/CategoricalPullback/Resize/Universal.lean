module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
open scoped CategoryTheory.Limits.CategoricalPullback

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section
universe vA uA vB uB vC uC vX uX

namespace CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.Resized

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {F : A ⥤ C} {G : B ⥤ C}
variable (P : CatCommSqOver F G X)

/-- The specified resized cone; its represented comparison is the universal-property owner. -/
abbrev cone := P.resize.toPseudoPullbackCone.toPseudoCone

variable (W : Cat.{max vA uA vB uB vC uC vX uX, max vA uA vB uB vC uC vX uX})

/-- Cone transformations with a fixed, fully resized apex. -/
abbrev Transformation (P : CatCommSqOver F G X)
    (W : Cat.{max vA uA vB uB vC uC vX uX, max vA uA vB uB vC uC vX uX}) :=
  Pseudofunctor.const (LocallyDiscrete WalkingCospan) W ⟶
    Bicategory.cospan (Functor.asSmall.{max vB uB vX uX} F).toCatHom
      (Functor.asSmall.{max vA uA vX uX} G).toCatHom

/-- A modification of cospan transformations is determined by its two outer components. -/
theorem transformation_hom_ext {η θ : Transformation P W} {Γ Δ : η ⟶ θ}
    (hl : Γ.as.app (LocallyDiscrete.mk WalkingCospan.left) =
      Δ.as.app (LocallyDiscrete.mk WalkingCospan.left))
    (hr : Γ.as.app (LocallyDiscrete.mk WalkingCospan.right) =
      Δ.as.app (LocallyDiscrete.mk WalkingCospan.right)) : Γ = Δ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro j
  rcases j with ⟨j⟩
  rcases j with _ | j
  · have hΓ := Γ.as.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl)
    have hΔ := Δ.as.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl)
    rw [hl] at hΓ
    have hc := (cancel_mono
      (θ.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl)).hom).mp (hΓ.trans hΔ.symm)
    apply Cat.Hom₂.ext
    ext w
    exact congrArg (fun k ↦ k.toNatTrans.app w) hc
  · cases j
    · exact hl
    · exact hr

/-- Read the two generating naturality isomorphisms as the original heterogeneous square. -/
def squareOfTransformation (η : Transformation P W) : CatCommSqOver F G W where
  fst := (η.app (LocallyDiscrete.mk WalkingCospan.left)).toFunctor ⋙ AsSmall.down
  snd := (η.app (LocallyDiscrete.mk WalkingCospan.right)).toFunctor ⋙ AsSmall.down
  iso := NatIso.ofComponents
    (fun w ↦ AsSmall.down.mapIso
      ((Cat.Hom.toNatIso
        ((η.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl)).symm ≪≫
          η.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr))).app w))
    (by
      intro w w' f
      let t := Cat.Hom.toNatIso
        ((η.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl)).symm ≪≫
          η.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr))
      change F.map (((η.app (LocallyDiscrete.mk WalkingCospan.left)).toFunctor.map f).down) ≫
          (t.hom.app w').down = (t.hom.app w).down ≫
          G.map (((η.app (LocallyDiscrete.mk WalkingCospan.right)).toFunctor.map f).down)
      exact congrArg ULift.down (t.hom.naturality f))

/-- A modification gives the original pair of natural transformations. -/
def squareMap {η θ : Transformation P W} (Γ : η ⟶ θ) :
    squareOfTransformation P W η ⟶ squareOfTransformation P W θ where
  fst := Functor.whiskerRight (Γ.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans
    AsSmall.down
  snd := Functor.whiskerRight (Γ.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans
    AsSmall.down
  w := by
    ext w
    let l := Quiver.Hom.toLoc WalkingCospan.Hom.inl
    let r := Quiver.Hom.toLoc WalkingCospan.Hom.inr
    have hl : (Γ.as.app (LocallyDiscrete.mk WalkingCospan.left) ▷
        (Bicategory.cospan (Functor.asSmall.{max vB uB vX uX} F).toCatHom
          (Functor.asSmall.{max vA uA vX uX} G).toCatHom).map l) ≫
          (θ.naturality l).inv =
        (η.naturality l).inv ≫
          (Pseudofunctor.const (LocallyDiscrete WalkingCospan) W).map l ◁
            Γ.as.app (LocallyDiscrete.mk WalkingCospan.one) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (Γ.as.naturality l).symm
    have h : (Γ.as.app (LocallyDiscrete.mk WalkingCospan.left) ▷
        (Bicategory.cospan (Functor.asSmall.{max vB uB vX uX} F).toCatHom
          (Functor.asSmall.{max vA uA vX uX} G).toCatHom).map l) ≫
          ((θ.naturality l).inv ≫ (θ.naturality r).hom) =
        ((η.naturality l).inv ≫ (η.naturality r).hom) ≫
          (Γ.as.app (LocallyDiscrete.mk WalkingCospan.right) ▷
            (Bicategory.cospan (Functor.asSmall.{max vB uB vX uX} F).toCatHom
              (Functor.asSmall.{max vA uA vX uX} G).toCatHom).map r) := by
      rw [← Category.assoc, hl, Category.assoc]
      exact congrArg (fun k ↦ (η.naturality l).inv ≫ k) (Γ.as.naturality r) |>.trans
        (Category.assoc _ _ _).symm
    exact congrArg (fun k ↦ (k.toNatTrans.app w).down) h

/-- Interpret a transformation as its actual original categorical-pullback-valued functor. -/
def diagramFunctor : Transformation P W ⥤ (W ⥤ F ⊡ G) :=
  { obj := squareOfTransformation P W
    map := squareMap P W
    map_id := by intros; ext <;> rfl
    map_comp := by intros; ext <;> rfl } ⋙ (CategoricalPullback.functorEquiv F G W).inverse

/-- Lift cone transformations by the supplied comparison inverse, then resize the apex. -/
def liftFunctor (e : X ≌ F ⊡ G) : Transformation P W ⥤ (W ⟶ (cone P).pt) where
  obj η := ((diagramFunctor P W).obj η ⋙ e.inverse ⋙ AsSmall.up).toCatHom
  map Γ := (Functor.whiskerRight ((diagramFunctor P W).map Γ) (e.inverse ⋙ AsSmall.up)).toCatHom₂
  map_id := by
    intro η
    apply Cat.Hom₂.ext
    dsimp only [NatTrans.toCatHom₂]
    rw [(diagramFunctor P W).map_id]
    exact Functor.whiskerRight_id' _
  map_comp := by
    intro η θ ι Γ Δ
    apply Cat.Hom₂.ext
    dsimp only [NatTrans.toCatHom₂]
    rw [(diagramFunctor P W).map_comp]
    ext w
    exact (e.inverse ⋙ (AsSmall.up : X ⥤ AsSmall.{max vA uA vB uB vC uC vX uX} X)).map_comp _ _

/-- The supplied comparison equivalence is normalized to the prescribed forward functor. -/
def normalizedEquivalence (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison) : X ≌ F ⊡ G :=
  e.changeFunctor α

/-- Reading a represented cone recovers its pullback-valued functor through identity
projection maps; only the normalization of its structural isomorphism changes. -/
def diagramComparisonIso (f : W ⟶ (cone P).pt) :
    f.toFunctor ⋙ AsSmall.down ⋙ P.comparison ≅
      (diagramFunctor P W).obj (((cone P).comparison W).obj f) :=
  NatIso.ofComponents
    (fun w ↦ CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      have hl : (cone P).π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl) =
          λ_ ((cone P).π.app (LocallyDiscrete.mk WalkingCospan.one)) := rfl
      have hr : (cone P).π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr) =
          λ_ ((cone P).π.app (LocallyDiscrete.mk WalkingCospan.one)) ≪≫
            Cat.Hom.isoMk P.resize.iso := rfl
      change F.map (𝟙 _) ≫
        ((((Pseudofunctor.constMap (LocallyDiscrete WalkingCospan) f ≫ (cone P).π).naturality
          (Quiver.Hom.toLoc WalkingCospan.Hom.inl)).inv.toNatTrans.app w) ≫
          (((Pseudofunctor.constMap (LocallyDiscrete WalkingCospan) f ≫ (cone P).π).naturality
          (Quiver.Hom.toLoc WalkingCospan.Hom.inr)).hom.toNatTrans.app w)).down =
        P.iso.hom.app (AsSmall.down.obj (f.toFunctor.obj w)) ≫ G.map (𝟙 _)
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
        Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_inv, hl, hr]
      dsimp [Pseudofunctor.constMap]
      simp only [Functor.map_id, Category.id_comp, Category.comp_id]
      change F.map (P.fst.map (𝟙 _)) ≫ F.map (P.fst.map (𝟙 _)) ≫ 𝟙 _ ≫
        P.iso.hom.app (AsSmall.down.obj (f.toFunctor.obj w)) =
        P.iso.hom.app (AsSmall.down.obj (f.toFunctor.obj w))
      simp only [Functor.map_id, Category.id_comp]))
    (by
      intro w w' g
      apply CategoricalPullback.hom_ext
      · change P.fst.map (f.toFunctor.map g).down ≫ 𝟙 _ =
          𝟙 _ ≫ P.fst.map (f.toFunctor.map g).down
        simp only [Category.id_comp, Category.comp_id]
      · change P.snd.map (f.toFunctor.map g).down ≫ 𝟙 _ =
          𝟙 _ ≫ P.snd.map (f.toFunctor.map g).down
        simp only [Category.id_comp, Category.comp_id])

/-- The represented unit raises the given comparison unit at each original apex object. -/
def liftUnitComponent (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison)
    (f : W ⟶ (cone P).pt) :
    f ≅ (liftFunctor P W (normalizedEquivalence P e α)).obj ((cone P).comparison W |>.obj f) :=
  Cat.Hom.isoMk <| NatIso.ofComponents
    (fun w ↦ AsSmall.up.mapIso
      ((normalizedEquivalence P e α).unitIso.app (AsSmall.down.obj (f.toFunctor.obj w)) ≪≫
        (normalizedEquivalence P e α).inverse.mapIso ((diagramComparisonIso P W f).app w)))
    (by
      intro w w' g
      let E := normalizedEquivalence P e α
      let β := Functor.isoWhiskerLeft (f.toFunctor ⋙ AsSmall.down) E.unitIso ≪≫
        Functor.isoWhiskerRight (diagramComparisonIso P W f) E.inverse
      apply ULift.ext
      exact β.hom.naturality g)

/-- The left projection of the lifted comparison counit. -/
def liftCounitLeft (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison)
    (η : Transformation P W) :
    (((cone P).comparison W).obj
      ((liftFunctor P W (normalizedEquivalence P e α)).obj η)).app
        (LocallyDiscrete.mk WalkingCospan.left) ≅
      η.app (LocallyDiscrete.mk WalkingCospan.left) :=
  Cat.Hom.isoMk <| NatIso.ofComponents
    (fun w ↦ AsSmall.up.mapIso
      ((CategoricalPullback.π₁ F G).mapIso
        ((normalizedEquivalence P e α).counitIso.app ((diagramFunctor P W).obj η |>.obj w))))
    (by
      intro w w' g
      apply ULift.ext
      exact congrArg (fun k ↦ k.fst)
        ((normalizedEquivalence P e α).counitIso.hom.naturality
          (((diagramFunctor P W).obj η).map g)))

/-- The right projection of the lifted comparison counit. -/
def liftCounitRight (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison)
    (η : Transformation P W) :
    (((cone P).comparison W).obj
      ((liftFunctor P W (normalizedEquivalence P e α)).obj η)).app
        (LocallyDiscrete.mk WalkingCospan.right) ≅
      η.app (LocallyDiscrete.mk WalkingCospan.right) :=
  Cat.Hom.isoMk <| NatIso.ofComponents
    (fun w ↦ AsSmall.up.mapIso
      ((CategoricalPullback.π₂ F G).mapIso
        ((normalizedEquivalence P e α).counitIso.app ((diagramFunctor P W).obj η |>.obj w))))
    (by
      intro w w' g
      apply ULift.ext
      exact congrArg (fun k ↦ k.snd)
        ((normalizedEquivalence P e α).counitIso.hom.naturality
          (((diagramFunctor P W).obj η).map g)))

/-- The central component is the left counit followed by the original cone's left generator. -/
def liftCounitCenter (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison)
    (η : Transformation P W) :
    (((cone P).comparison W).obj
      ((liftFunctor P W (normalizedEquivalence P e α)).obj η)).app
        (LocallyDiscrete.mk WalkingCospan.one) ≅
      η.app (LocallyDiscrete.mk WalkingCospan.one) :=
  Cat.Hom.isoMk <|
    (Functor.isoWhiskerRight (Cat.Hom.toNatIso (liftCounitLeft P W e α η))
      (Functor.asSmall.{max vB uB vX uX} F)) ≪≫
    (Cat.Hom.toNatIso (η.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl))).symm ≪≫
    Functor.leftUnitor _

/-- The counit modification has the two prescribed projection maps and their central composite. -/
def liftCounitComponent (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison)
    (η : Transformation P W) :
    ((cone P).comparison W).obj
      ((liftFunctor P W (normalizedEquivalence P e α)).obj η) ≅ η :=
  Pseudofunctor.StrongTrans.isoMk
    (fun j ↦ match j with
      | ⟨none⟩ => liftCounitCenter P W e α η
      | ⟨some WalkingPair.left⟩ => liftCounitLeft P W e α η
      | ⟨some WalkingPair.right⟩ => liftCounitRight P W e α η)
    (by
      rintro ⟨a⟩ ⟨b⟩ ⟨f⟩
      cases f with
      | id =>
        let θ := ((cone P).comparison W).obj
          ((liftFunctor P W (normalizedEquivalence P e α)).obj η)
        have hid (ξ : Transformation P W) (w : W) :
            (ξ.naturality (𝟙 (LocallyDiscrete.mk a))).hom.toNatTrans.app w =
              𝟙 ((ξ.app (LocallyDiscrete.mk a)).toFunctor.obj w) := by
          have h := congrArg (fun k ↦ k.toNatTrans.app w)
            (ξ.naturality_id (LocallyDiscrete.mk a))
          change (ξ.naturality (𝟙 (LocallyDiscrete.mk a))).hom.toNatTrans.app w ≫ 𝟙 _ =
            (ξ.app (LocallyDiscrete.mk a)).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ at h
          simpa only [Functor.map_id, Category.id_comp, Category.comp_id] using h
        cases a with
        | none =>
          apply Cat.Hom₂.ext
          ext w
          change (liftCounitCenter P W e α η).hom.toNatTrans.app w ≫
              (η.naturality (𝟙 (LocallyDiscrete.mk WalkingCospan.one))).hom.toNatTrans.app w =
            (θ.naturality (𝟙 (LocallyDiscrete.mk WalkingCospan.one))).hom.toNatTrans.app w ≫
              (liftCounitCenter P W e α η).hom.toNatTrans.app w
          rw [hid η w, hid θ w]
          simp only [Category.id_comp, Category.comp_id]
          exact (Category.id_comp ((liftCounitCenter P W e α η).hom.toNatTrans.app w)).symm
        | some j =>
          cases j with
          | left =>
            apply Cat.Hom₂.ext
            ext w
            change (liftCounitLeft P W e α η).hom.toNatTrans.app w ≫
                (η.naturality (𝟙 (LocallyDiscrete.mk WalkingCospan.left))).hom.toNatTrans.app w =
              (θ.naturality (𝟙 (LocallyDiscrete.mk WalkingCospan.left))).hom.toNatTrans.app w ≫
                (liftCounitLeft P W e α η).hom.toNatTrans.app w
            rw [hid η w, hid θ w]
            simp only [Category.id_comp, Category.comp_id]
            exact (Category.id_comp ((liftCounitLeft P W e α η).hom.toNatTrans.app w)).symm
          | right =>
            apply Cat.Hom₂.ext
            ext w
            change (liftCounitRight P W e α η).hom.toNatTrans.app w ≫
                (η.naturality (𝟙 (LocallyDiscrete.mk WalkingCospan.right))).hom.toNatTrans.app w =
              (θ.naturality (𝟙 (LocallyDiscrete.mk WalkingCospan.right))).hom.toNatTrans.app w ≫
                (liftCounitRight P W e α η).hom.toNatTrans.app w
            rw [hid η w, hid θ w]
            simp only [Category.id_comp, Category.comp_id]
            exact (Category.id_comp ((liftCounitRight P W e α η).hom.toNatTrans.app w)).symm
      | term j =>
        change _ = ((Pseudofunctor.constMap (LocallyDiscrete WalkingCospan)
          ((liftFunctor P W (normalizedEquivalence P e α)).obj η) ≫
            (cone P).π).naturality (Quiver.Hom.toLoc (WidePullbackShape.Hom.term j))).hom ≫ _
        cases j
        · have hl : (cone P).π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl) =
              λ_ ((cone P).π.app (LocallyDiscrete.mk WalkingCospan.one)) := rfl
          simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom, hl]
          apply Cat.Hom₂.ext
          ext w
          apply ULift.ext
          dsimp [Pseudofunctor.constMap, liftCounitCenter]
          simp only [Category.id_comp, Category.comp_id, Category.assoc]
          let q := (normalizedEquivalence P e α).counitIso.hom.app
            (((diagramFunctor P W).obj η).obj w)
          let l := Quiver.Hom.toLoc WalkingCospan.Hom.inl
          change F.map q.fst ≫ ((η.naturality l).inv.toNatTrans.app w).down ≫
              𝟙 _ ≫ ((η.naturality l).hom.toNatTrans.app w).down =
            𝟙 _ ≫ (P.fst ⋙ F).map (𝟙 _) ≫ 𝟙 _ ≫ F.map q.fst
          have hn : ((η.naturality l).inv.toNatTrans.app w).down ≫
              ((η.naturality l).hom.toNatTrans.app w).down = 𝟙 _ :=
            congrArg (fun k ↦ (k.toNatTrans.app w).down) (η.naturality l).inv_hom_id
          simp only [Functor.map_id, Category.id_comp, Category.comp_id, hn]
          exact Category.comp_id (F.map q.fst)
        · have hr : (cone P).π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr) =
              λ_ ((cone P).π.app (LocallyDiscrete.mk WalkingCospan.one)) ≪≫
                Cat.Hom.isoMk P.resize.iso := rfl
          simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom, hr]
          apply Cat.Hom₂.ext
          ext w
          apply ULift.ext
          dsimp [Pseudofunctor.constMap, liftCounitCenter]
          simp only [Category.id_comp, Category.comp_id, Category.assoc]
          let q := (normalizedEquivalence P e α).counitIso.hom.app
            (((diagramFunctor P W).obj η).obj w)
          let l := Quiver.Hom.toLoc WalkingCospan.Hom.inl
          let r := Quiver.Hom.toLoc WalkingCospan.Hom.inr
          change F.map q.fst ≫ ((η.naturality l).inv.toNatTrans.app w).down ≫
              𝟙 _ ≫ ((η.naturality r).hom.toNatTrans.app w).down =
            𝟙 _ ≫ (P.fst ⋙ F).map (𝟙 _) ≫ 𝟙 _ ≫ P.iso.hom.app _ ≫ G.map q.snd
          simp only [Functor.map_id, Category.id_comp]
          exact q.w)

/-- The actual represented equivalence associated with an explicit comparison equivalence. -/
def representedEquivalence (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison) :
    (W ⟶ (cone P).pt) ≌ Transformation P W where
  functor := (cone P).comparison W
  inverse := liftFunctor P W (normalizedEquivalence P e α)
  unitIso := NatIso.ofComponents (liftUnitComponent P W e α) (by
    intro f g γ
    have hd : Functor.whiskerRight γ.toNatTrans (AsSmall.down ⋙ P.comparison) ≫
        (diagramComparisonIso P W g).hom =
      (diagramComparisonIso P W f).hom ≫
        (diagramFunctor P W).map (((cone P).comparison W).map γ) := by
      apply NatTrans.ext
      funext w
      apply CategoricalPullback.hom_ext
      · change P.fst.map (γ.toNatTrans.app w).down ≫ 𝟙 _ =
          𝟙 _ ≫ P.fst.map (γ.toNatTrans.app w).down
        simp only [Category.id_comp, Category.comp_id]
      · change P.snd.map (γ.toNatTrans.app w).down ≫ 𝟙 _ =
          𝟙 _ ≫ P.snd.map (γ.toNatTrans.app w).down
        simp only [Category.id_comp, Category.comp_id]
    apply Cat.Hom₂.ext
    ext w
    apply ULift.ext
    let E := normalizedEquivalence P e α
    let k := (γ.toNatTrans.app w).down
    have hdw := NatTrans.congr_app hd w
    change P.comparison.map k ≫ (diagramComparisonIso P W g).hom.app w =
      (diagramComparisonIso P W f).hom.app w ≫
        ((diagramFunctor P W).map (((cone P).comparison W).map γ)).app w at hdw
    change k ≫ (E.unitIso.hom.app _ ≫ E.inverse.map ((diagramComparisonIso P W g).hom.app w)) =
      (E.unitIso.hom.app _ ≫ E.inverse.map ((diagramComparisonIso P W f).hom.app w)) ≫
        E.inverse.map (((diagramFunctor P W).map (((cone P).comparison W).map γ)).app w)
    have hu := E.unitIso.hom.naturality k
    change k ≫ E.unitIso.hom.app _ = E.unitIso.hom.app _ ≫
      E.inverse.map (P.comparison.map k) at hu
    rw [← Category.assoc, hu, Category.assoc,
      ← E.inverse.map_comp, hdw, E.inverse.map_comp, ← Category.assoc]
    rfl)
  counitIso := NatIso.ofComponents (liftCounitComponent P W e α) (by
    intro η θ Γ
    apply transformation_hom_ext P W
    · apply Cat.Hom₂.ext
      ext w
      apply ULift.ext
      exact congrArg (fun k ↦ k.fst)
        ((normalizedEquivalence P e α).counitIso.hom.naturality
          (((diagramFunctor P W).map Γ).app w))
    · apply Cat.Hom₂.ext
      ext w
      apply ULift.ext
      exact congrArg (fun k ↦ k.snd)
        ((normalizedEquivalence P e α).counitIso.hom.naturality
          (((diagramFunctor P W).map Γ).app w)))
  functor_unitIso_comp := by
    intro f
    have he (w : W) :
        let E := normalizedEquivalence P e α
        let a := AsSmall.down.obj (f.toFunctor.obj w)
        let d := (diagramComparisonIso P W f).hom.app w
        E.functor.map (E.unitIso.hom.app a ≫ E.inverse.map d) ≫ E.counitIso.hom.app _ = d := by
      dsimp only
      let E := normalizedEquivalence P e α
      let a := AsSmall.down.obj (f.toFunctor.obj w)
      let d := (diagramComparisonIso P W f).hom.app w
      have hn := E.counitIso.hom.naturality d
      change E.functor.map (E.inverse.map d) ≫ E.counitIso.hom.app _ =
        E.counitIso.hom.app _ ≫ d at hn
      rw [E.functor.map_comp, Category.assoc, hn, ← Category.assoc]
      exact (congrArg (fun k ↦ k ≫ d) (E.functor_unitIso_comp a)).trans (Category.id_comp d)
    apply transformation_hom_ext P W
    · apply Cat.Hom₂.ext
      ext w
      apply ULift.ext
      exact congrArg (fun k ↦ k.fst) (he w)
    · apply Cat.Hom₂.ext
      ext w
      apply ULift.ext
      exact congrArg (fun k ↦ k.snd) (he w)

/-- Explicit comparison equivalence data supply every represented bilimit witness. -/
theorem isBilimitOfComparisonEquivalence (e : X ≌ F ⊡ G) (α : e.functor ≅ P.comparison) :
    IsBilimit P where
  comparison_isEquivalence W := (representedEquivalence P W e α).isEquivalence_functor

/-- Raise an original pullback-valued diagram to the normalized walking-cospan cone. -/
def squareOfDiagram (P : CatCommSqOver F G X)
    (W : Cat.{max vA uA vB uB vC uC vX uX, max vA uA vB uB vC uC vX uX})
    (R : W ⥤ F ⊡ G) :
    CatCommSqOver (Functor.asSmall.{max vB uB vX uX} F)
      (Functor.asSmall.{max vA uA vX uX} G) W where
  fst := R ⋙ CategoricalPullback.π₁ F G ⋙ AsSmall.up
  snd := R ⋙ CategoricalPullback.π₂ F G ⋙ AsSmall.up
  iso := NatIso.ofComponents (fun w ↦ AsSmall.up.mapIso (R.obj w).iso) (by
    intro w w' f
    apply ULift.ext
    exact (R.map f).w)

/-- The explicit transformation associated with the raised diagram. -/
def transformationOfDiagram (R : W ⥤ F ⊡ G) : Transformation P W :=
  (squareOfDiagram P W R).toPseudoPullbackCone.toPseudoCone.π

/-- The represented equivalence selected from the caller's actual bilimit witness. -/
def equivalenceOfWitness (h : IsBilimit P) :
    (W ⟶ (cone P).pt) ≌ Transformation P W := by
  letI : (cone P).IsBilimit := h
  exact ((cone P).comparison W).asEquivalence

/-- The common-universe test category for the original explicit pullback. -/
abbrev pullbackTest (P : CatCommSqOver F G X) :=
  Cat.of (AsSmall.{max vA uA vB uB vC uC vX uX} (F ⊡ G))

/-- Lift the original explicit pullback diagram using the represented universal witness. -/
def pullbackLift (h : IsBilimit P) : pullbackTest (P := P) ⟶ (cone P).pt :=
  (equivalenceOfWitness P (pullbackTest (P := P)) h).inverse.obj
    (transformationOfDiagram P (pullbackTest (P := P)) AsSmall.down)

/-- The original comparison inverse uses the actual lifted map and the native universe
up/down functors, with no comparison-equivalence factory. -/
def inverseOfWitness (h : IsBilimit P) : F ⊡ G ⥤ X :=
  AsSmall.up ⋙ (pullbackLift P h).toFunctor ⋙ AsSmall.down

/-- Read a specified isomorphism of modifications at a diagram vertex. -/
def modificationComponentIso {η θ : Transformation P W} (ε : η ≅ θ)
    (j : LocallyDiscrete WalkingCospan) : η.app j ≅ θ.app j where
  hom := ε.hom.as.app j
  inv := ε.inv.as.app j
  hom_inv_id := congrArg (fun Γ ↦ Γ.as.app j) ε.hom_inv_id
  inv_hom_id := congrArg (fun Γ ↦ Γ.as.app j) ε.inv_hom_id

/-- The actual left projection of the counit for the lifted original pullback. -/
def witnessCounitLeft (h : IsBilimit P) (x : F ⊡ G) :
    P.fst.obj ((inverseOfWitness P h).obj x) ≅ x.fst :=
  AsSmall.down.mapIso
    ((Cat.Hom.toNatIso
      (modificationComponentIso P (pullbackTest (P := P))
        ((equivalenceOfWitness P (pullbackTest (P := P)) h).counitIso.app
          (transformationOfDiagram P (pullbackTest (P := P)) AsSmall.down))
        (LocallyDiscrete.mk WalkingCospan.left))).app (show pullbackTest (P := P) from ⟨x⟩))

/-- The actual right projection of the counit for the lifted original pullback. -/
def witnessCounitRight (h : IsBilimit P) (x : F ⊡ G) :
    P.snd.obj ((inverseOfWitness P h).obj x) ≅ x.snd :=
  AsSmall.down.mapIso
    ((Cat.Hom.toNatIso
      (modificationComponentIso P (pullbackTest (P := P))
        ((equivalenceOfWitness P (pullbackTest (P := P)) h).counitIso.app
          (transformationOfDiagram P (pullbackTest (P := P)) AsSmall.down))
        (LocallyDiscrete.mk WalkingCospan.right))).app (show pullbackTest (P := P) from ⟨x⟩))

/-- The comparison counit is the explicit pair of projected universal counit maps. -/
def counitOfWitness (h : IsBilimit P) :
    inverseOfWitness P h ⋙ P.comparison ≅ 𝟭 (F ⊡ G) :=
  NatIso.ofComponents
    (fun x ↦ CategoricalPullback.mkIso
      (witnessCounitLeft P h x) (witnessCounitRight P h x) (by
        let W := pullbackTest (P := P)
        let z : W := ⟨x⟩
        let η := transformationOfDiagram P W AsSmall.down
        let l := pullbackLift P h
        let θ := ((cone P).comparison W).obj l
        let ε : θ ⟶ η := ((equivalenceOfWitness P W h).counitIso.app η).hom
        have ht : (squareOfTransformation P W η).iso.hom.app z = x.iso.hom := by
          change (𝟙 _ ≫ (𝟙 _ ≫
            (AsSmall.up : C ⥤ AsSmall.{max vA uA vB uB vC uC vX uX} C).map x.iso.hom)).down = _
          simp only [Category.id_comp]
          rfl
        have hs : (squareOfTransformation P W θ).iso.hom.app z =
            P.iso.hom.app ((inverseOfWitness P h).obj x) := by
          have hz := ((diagramComparisonIso P W l).hom.app z).w
          change F.map (𝟙 _) ≫ (squareOfTransformation P W θ).iso.hom.app z =
            P.iso.hom.app ((inverseOfWitness P h).obj x) ≫ G.map (𝟙 _) at hz
          simp only [Functor.map_id, Category.id_comp] at hz
          exact hz.trans (Category.comp_id _)
        have hz := NatTrans.congr_app (squareMap P W ε).w z
        change F.map (witnessCounitLeft P h x).hom ≫
            (squareOfTransformation P W η).iso.hom.app z =
          (squareOfTransformation P W θ).iso.hom.app z ≫
            G.map (witnessCounitRight P h x).hom at hz
        rw [ht, hs] at hz
        exact hz))
    (by
      intro x y g
      apply CategoricalPullback.hom_ext
      · exact congrArg ULift.down
          ((Cat.Hom.toNatIso
            (modificationComponentIso P (pullbackTest (P := P))
              ((equivalenceOfWitness P (pullbackTest (P := P)) h).counitIso.app
                (transformationOfDiagram P (pullbackTest (P := P)) AsSmall.down))
              (LocallyDiscrete.mk WalkingCospan.left))).hom.naturality
                ((AsSmall.up : F ⊡ G ⥤ AsSmall.{max vA uA vB uB vC uC vX uX} (F ⊡ G)).map g))
      · exact congrArg ULift.down
          ((Cat.Hom.toNatIso
            (modificationComponentIso P (pullbackTest (P := P))
              ((equivalenceOfWitness P (pullbackTest (P := P)) h).counitIso.app
                (transformationOfDiagram P (pullbackTest (P := P)) AsSmall.down))
              (LocallyDiscrete.mk WalkingCospan.right))).hom.naturality
                ((AsSmall.up : F ⊡ G ⥤ AsSmall.{max vA uA vB uB vC uC vX uX} (F ⊡ G)).map g)))

/-- The common-universe test category for the original square apex. -/
abbrev apexTest (P : CatCommSqOver F G X) := Cat.of (AsSmall.{max vA uA vB uB vC uC vX uX} X)

/-- The apex endofunctor whose comparison is identified by the projected counit. -/
def recoveryMap (h : IsBilimit P) : apexTest (P := P) ⟶ (cone P).pt :=
  (AsSmall.down ⋙ P.comparison ⋙ inverseOfWitness P h ⋙ AsSmall.up).toCatHom

/-- The comparison of the recovered apex map has an explicit isomorphism to the original
comparison, whose two legs are the counit projections. -/
def recoveryComparisonIso (h : IsBilimit P) :
    ((cone P).comparison (apexTest (P := P))).obj (recoveryMap P h) ≅
      ((cone P).comparison (apexTest (P := P))).obj (𝟙 (cone P).pt) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun j ↦ match j with
      | ⟨none⟩ => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun x ↦ AsSmall.up.mapIso
            (F.mapIso (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x)))))
          (by
            intro x y g
            apply ULift.ext
            exact (Functor.whiskerRight
              (Functor.whiskerLeft (AsSmall.down ⋙ P.comparison)
                (Functor.whiskerRight (counitOfWitness P h).hom (CategoricalPullback.π₁ F G))) F).naturality g)
      | ⟨some WalkingPair.left⟩ => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun x ↦ AsSmall.up.mapIso
            (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))))
          (by
            intro x y g
            apply ULift.ext
            exact (Functor.whiskerLeft (AsSmall.down ⋙ P.comparison)
              (Functor.whiskerRight (counitOfWitness P h).hom (CategoricalPullback.π₁ F G))).naturality g)
      | ⟨some WalkingPair.right⟩ => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun x ↦ AsSmall.up.mapIso
            (witnessCounitRight P h (P.comparison.obj (AsSmall.down.obj x))))
          (by
            intro x y g
            apply ULift.ext
            exact (Functor.whiskerLeft (AsSmall.down ⋙ P.comparison)
              (Functor.whiskerRight (counitOfWitness P h).hom (CategoricalPullback.π₂ F G))).naturality g))
    (by
      rintro ⟨a⟩ ⟨b⟩ ⟨f⟩
      change _ ≫ ((Pseudofunctor.constMap (LocallyDiscrete WalkingCospan)
        (𝟙 (cone P).pt) ≫ (cone P).π).naturality (Quiver.Hom.toLoc f)).hom =
        ((Pseudofunctor.constMap (LocallyDiscrete WalkingCospan)
          (recoveryMap P h) ≫ (cone P).π).naturality (Quiver.Hom.toLoc f)).hom ≫ _
      simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
      have hl : (cone P).π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl) =
          λ_ ((cone P).π.app (LocallyDiscrete.mk WalkingCospan.one)) := rfl
      have hr : (cone P).π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr) =
          λ_ ((cone P).π.app (LocallyDiscrete.mk WalkingCospan.one)) ≪≫
            Cat.Hom.isoMk P.resize.iso := rfl
      cases f with
      | id =>
        cases a with
        | none =>
          apply Cat.Hom₂.ext
          ext x
          apply ULift.ext
          dsimp [Pseudofunctor.constMap]
          simp only [Category.id_comp, Category.comp_id]
          change F.map (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom ≫
              (P.fst ⋙ F).map (𝟙 (AsSmall.down.obj x)) ≫ (𝟙 _ ≫ 𝟙 _) =
            ((P.fst ⋙ F).map (𝟙 ((inverseOfWitness P h).obj (P.comparison.obj (AsSmall.down.obj x)))) ≫
              (𝟙 _ ≫ 𝟙 _)) ≫ F.map (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom
          simp only [Functor.map_id, Category.id_comp, Category.comp_id]
          exact Category.comp_id (F.map (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom)
        | some j =>
          cases j with
          | left =>
            apply Cat.Hom₂.ext
            ext x
            apply ULift.ext
            dsimp [Pseudofunctor.constMap]
            simp only [Category.id_comp, Category.comp_id]
            change (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom ≫
                (P.fst).map (𝟙 (AsSmall.down.obj x)) ≫ (𝟙 _ ≫ 𝟙 _) =
              ((P.fst).map (𝟙 ((inverseOfWitness P h).obj (P.comparison.obj (AsSmall.down.obj x)))) ≫
                (𝟙 _ ≫ 𝟙 _)) ≫ (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom
            simp only [Functor.map_id, Category.id_comp, Category.comp_id]
            exact Category.comp_id ((witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom)
          | right =>
            apply Cat.Hom₂.ext
            ext x
            apply ULift.ext
            dsimp [Pseudofunctor.constMap]
            simp only [Category.id_comp, Category.comp_id]
            change (witnessCounitRight P h (P.comparison.obj (AsSmall.down.obj x))).hom ≫
                (P.snd).map (𝟙 (AsSmall.down.obj x)) ≫ (𝟙 _ ≫ 𝟙 _) =
              ((P.snd).map (𝟙 ((inverseOfWitness P h).obj (P.comparison.obj (AsSmall.down.obj x)))) ≫
                (𝟙 _ ≫ 𝟙 _)) ≫ (witnessCounitRight P h (P.comparison.obj (AsSmall.down.obj x))).hom
            simp only [Functor.map_id, Category.id_comp, Category.comp_id]
            exact Category.comp_id ((witnessCounitRight P h (P.comparison.obj (AsSmall.down.obj x))).hom)
      | term j =>
        cases j
        · simp only [hl]
          apply Cat.Hom₂.ext
          ext x
          apply ULift.ext
          dsimp [Pseudofunctor.constMap]
          simp only [Category.id_comp, Category.comp_id]
          change F.map (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom ≫
              (P.fst ⋙ F).map (𝟙 (AsSmall.down.obj x)) ≫ 𝟙 _ =
            ((P.fst ⋙ F).map (𝟙 ((inverseOfWitness P h).obj (P.comparison.obj (AsSmall.down.obj x)))) ≫
              𝟙 _) ≫ F.map (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom
          simp only [Functor.map_id, Category.id_comp, Category.comp_id]
          exact Category.comp_id (F.map (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom)
        · simp only [hr]
          apply Cat.Hom₂.ext
          ext x
          apply ULift.ext
          dsimp [Pseudofunctor.constMap]
          simp only [Category.id_comp, Category.comp_id]
          change F.map (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom ≫
              (P.fst ⋙ F).map (𝟙 (AsSmall.down.obj x)) ≫ 𝟙 _ ≫ P.iso.hom.app (AsSmall.down.obj x) =
            ((P.fst ⋙ F).map (𝟙 ((inverseOfWitness P h).obj (P.comparison.obj (AsSmall.down.obj x)))) ≫
              𝟙 _ ≫ P.iso.hom.app _) ≫
                G.map (witnessCounitRight P h (P.comparison.obj (AsSmall.down.obj x))).hom
          simp only [Functor.map_id, Category.id_comp, Category.comp_id]
          exact (congrArg (fun k ↦
            F.map (witnessCounitLeft P h (P.comparison.obj (AsSmall.down.obj x))).hom ≫ k)
              (Category.id_comp (P.iso.hom.app (AsSmall.down.obj x)))).trans
                ((counitOfWitness P h).hom.app (P.comparison.obj (AsSmall.down.obj x))).w)

/-- Full faithfulness of the actual represented equivalence recovers the apex unit. -/
def recoveredUnit (h : IsBilimit P) :
    𝟙 (cone P).pt ≅ recoveryMap P h :=
  (equivalenceOfWitness P (apexTest (P := P)) h).fullyFaithfulFunctor.preimageIso
    (recoveryComparisonIso P h).symm

/-- Descend the recovered apex unit through the native universe wrappers. -/
def unitOfWitness (h : IsBilimit P) :
    𝟭 X ≅ P.comparison ⋙ inverseOfWitness P h :=
  NatIso.ofComponents
    (fun x ↦ AsSmall.down.mapIso
      ((Cat.Hom.toNatIso (recoveredUnit P h)).app (AsSmall.up.obj x)))
    (by
      intro x y f
      exact congrArg ULift.down
        ((Cat.Hom.toNatIso (recoveredUnit P h)).hom.naturality
          ((AsSmall.up : X ⥤ AsSmall.{max vA uA vB uB vC uC vX uX} X).map f)))

/-- The original comparison equivalence with its inverse and both comparisons extracted
from the caller's actual universal witness. -/
def comparisonEquivalenceOfIsBilimit (h : IsBilimit P) : X ≌ F ⊡ G where
  functor := P.comparison
  inverse := inverseOfWitness P h
  unitIso := unitOfWitness P h
  counitIso := counitOfWitness P h
  functor_unitIso_comp := by
    intro x
    have hp := (equivalenceOfWitness P (apexTest (P := P)) h).fullyFaithfulFunctor.map_preimage
      (recoveryComparisonIso P h).inv
    apply CategoricalPullback.hom_ext
    · have hx := congrArg
        (fun Γ ↦ ((Γ.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans.app
          ((AsSmall.up : X ⥤ AsSmall.{max vA uA vB uB vC uC vX uX} X).obj x)).down) hp
      change P.fst.map ((unitOfWitness P h).hom.app x) =
        (witnessCounitLeft P h (P.comparison.obj x)).inv at hx
      change P.fst.map ((unitOfWitness P h).hom.app x) ≫
        (witnessCounitLeft P h (P.comparison.obj x)).hom = 𝟙 _
      rw [hx]
      exact (witnessCounitLeft P h (P.comparison.obj x)).inv_hom_id
    · have hx := congrArg
        (fun Γ ↦ ((Γ.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans.app
          ((AsSmall.up : X ⥤ AsSmall.{max vA uA vB uB vC uC vX uX} X).obj x)).down) hp
      change P.snd.map ((unitOfWitness P h).hom.app x) =
        (witnessCounitRight P h (P.comparison.obj x)).inv at hx
      change P.snd.map ((unitOfWitness P h).hom.app x) ≫
        (witnessCounitRight P h (P.comparison.obj x)).hom = 𝟙 _
      rw [hx]
      exact (witnessCounitRight P h (P.comparison.obj x)).inv_hom_id

end CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.Resized

end
