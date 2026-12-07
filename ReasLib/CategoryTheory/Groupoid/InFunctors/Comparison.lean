module

public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.NatIso

/-!
# Comparison with groupoid-valued functors

Groupoid-valued functors have explicit presentations by object and arrow functors.
Morphisms of presentations correspond to natural transformations of their evaluations.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

private theorem pointHom_hext' {G : GroupoidInFunctors.{u, v, w} C} {T : C}
    {x y x' y' : G.U.obj T} {p : G.PointHom T x y} {q : G.PointHom T x' y'}
    (hx : x = x') (hy : y = y') (h : p.arrow = q.arrow) : HEq p q := by
  cases hx
  cases hy
  exact heq_of_eq (PointHom.ext h)

private theorem pointFunctor_arrow_congr {D : Type*} [Category D]
    {G : GroupoidInFunctors.{u, v, w} C} {T : C}
    {P Q : D ⥤ G.groupoidPoints T} (h : P = Q) {x y : D} (a : x ⟶ y) :
    (P.map a).arrow = (Q.map a).arrow := by
  cases h
  rfl

private theorem map_ofArrow_arrow {G H : GroupoidInFunctors.{u, v, w} C} {T T' : C}
    (A : G.groupoidPoints T ⥤ H.groupoidPoints T') {x y : G.U.obj T}
    (p : G.PointHom T x y) :
    (A.map (PointHom.ofArrow p.arrow rfl rfl)).arrow = (A.map p).arrow := by
  rcases p with ⟨a, hs, ht⟩
  subst x
  subst y
  rfl

private theorem pointComp_from_pullback {G : GroupoidInFunctors.{u, v, w} C} {T : C}
    {x y z : G.U.obj T} (earlier : G.PointHom T x y) (later : G.PointHom T y z)
    (p : (pullback G.s G.t).obj T)
    (hp : (pullback.fst G.s G.t).app T p = later.arrow)
    (hq : (pullback.snd G.s G.t).app T p = earlier.arrow) :
    (PointHom.comp earlier later).arrow = G.c.app T p := by
  have hx : (Types.pullbackIsoPullback (G.s.app T) (G.t.app T)).hom
      ((pullbackObjIso G.s G.t T).hom p) =
      (⟨(later.arrow, earlier.arrow), later.source.trans earlier.target.symm⟩ :
        Types.PullbackObj (G.s.app T) (G.t.app T)) := by
    apply Subtype.ext
    apply Prod.ext
    · rw [Types.pullbackIsoPullback_hom_fst, ← ConcreteCategory.comp_apply,
        pullbackObjIso_hom_comp_fst]
      exact hp
    · rw [Types.pullbackIsoPullback_hom_snd, ← ConcreteCategory.comp_apply,
        pullbackObjIso_hom_comp_snd]
      exact hq
  change G.composePoints T later.arrow earlier.arrow _ = _
  unfold composePoints
  rw [← hx, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]

namespace Hom

/-- Fibrewise functors induced by a presentation morphism commute with base transitions. -/
theorem toNatTrans_naturality {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H)
    {T T' : C} (transition : T ⟶ T') :
    G.toFunctor.map transition ≫ f.mapPoints T' =
      f.mapPoints T ≫ H.toFunctor.map transition := by
  refine Functor.hext (fun x ↦ ConcreteCategory.congr_hom (f.obj.naturality transition) x) ?_
  intro x y p
  apply pointHom_hext'
  · exact ConcreteCategory.congr_hom (f.obj.naturality transition) x
  · exact ConcreteCategory.congr_hom (f.obj.naturality transition) y
  · exact ConcreteCategory.congr_hom (f.arrow.naturality transition) p.arrow

/-- The natural transformation induced by a morphism of groupoids in functors. -/
def toNatTrans {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    G.toFunctor ⟶ H.toFunctor where
  app T := f.mapPoints T
  naturality := fun _ _ transition ↦ toNatTrans_naturality f transition

/-- The components of the induced natural transformation are the fibrewise functors. -/
theorem toNatTrans_app {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) (T : C) :
    (toNatTrans f).app T = f.mapPoints T := rfl

/-- The object maps of a natural transformation commute with base transitions. -/
theorem ofNatTrans_obj_naturality {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) {T T' : C} (transition : T ⟶ T') :
    G.U.map transition ≫ TypeCat.ofHom (fun x ↦ (α.app T').obj x) =
      TypeCat.ofHom (fun x ↦ (α.app T).obj x) ≫ H.U.map transition := by
  ext x
  exact congrArg (fun P ↦ P.obj x) (α.naturality transition)

/-- The arrow maps of a natural transformation commute with base transitions. -/
theorem ofNatTrans_arrow_naturality {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) {T T' : C} (transition : T ⟶ T') :
    G.R.map transition ≫ TypeCat.ofHom
        (fun a ↦ ((α.app T').map (PointHom.ofArrow a rfl rfl)).arrow) =
      TypeCat.ofHom (fun a ↦ ((α.app T).map (PointHom.ofArrow a rfl rfl)).arrow) ≫
        H.R.map transition := by
  ext a
  have h := pointFunctor_arrow_congr (α.naturality transition) (PointHom.ofArrow a rfl rfl)
  exact (map_ofArrow_arrow (α.app T') ((G.mapPoints transition).map
    (PointHom.ofArrow a rfl rfl))).trans h

set_option backward.privateInPublic true in
@[expose] private def objectTransformation {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) : G.U ⟶ H.U where
  app T := TypeCat.ofHom fun x ↦ (α.app T).obj x
  naturality := fun _ _ transition ↦ ofNatTrans_obj_naturality α transition

set_option backward.privateInPublic true in
@[expose] private def arrowTransformation {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) : G.R ⟶ H.R where
  app T := TypeCat.ofHom fun a ↦ ((α.app T).map (PointHom.ofArrow a rfl rfl)).arrow
  naturality := fun _ _ transition ↦ ofNatTrans_arrow_naturality α transition

/-- The object and arrow maps induced by a natural transformation preserve sources. -/
private theorem ofNatTrans_map_s {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) :
    G.s ≫ objectTransformation α = arrowTransformation α ≫ H.s := by
  ext T a
  exact ((α.app T).map (PointHom.ofArrow a rfl rfl)).source.symm

/-- The object and arrow maps induced by a natural transformation preserve targets. -/
private theorem ofNatTrans_map_t {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) :
    G.t ≫ objectTransformation α = arrowTransformation α ≫ H.t := by
  ext T a
  exact ((α.app T).map (PointHom.ofArrow a rfl rfl)).target.symm

/-- The arrow map induced by a natural transformation preserves composition. -/
private theorem ofNatTrans_map_c {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) :
    G.c ≫ arrowTransformation α =
      GroupoidInFunctors.composableMap (objectTransformation α) (arrowTransformation α)
        (ofNatTrans_map_s α) (ofNatTrans_map_t α) ≫ H.c := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  let later : G.PointHom T _ _ :=
    PointHom.ofArrow ((pullback.fst G.s G.t).app T p) rfl rfl
  have h : G.s.app T ((pullback.fst G.s G.t).app T p) =
      G.t.app T ((pullback.snd G.s G.t).app T p) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := G.s) (g := G.t)) T) p
  let earlier : G.PointHom T _ (G.s.app T ((pullback.fst G.s G.t).app T p)) :=
    PointHom.ofArrow ((pullback.snd G.s G.t).app T p) rfl h.symm
  have hc := pointComp_from_pullback earlier later p rfl rfl
  change ((α.app T).map (PointHom.ofArrow (G.c.app T p) rfl rfl)).arrow = _
  calc
    _ = ((α.app T).map (PointHom.comp earlier later)).arrow := by
      rw [← hc]
      exact map_ofArrow_arrow (α.app T) (PointHom.comp earlier later)
    _ = (PointHom.comp ((α.app T).map earlier) ((α.app T).map later)).arrow :=
      congrArg (fun q ↦ q.arrow) ((α.app T).map_comp earlier later)
    _ = _ := by
      apply pointComp_from_pullback
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (GroupoidInFunctors.composableMap_fst (objectTransformation α)
            (arrowTransformation α) (ofNatTrans_map_s α) (ofNatTrans_map_t α)) T) p
      · trans ((α.app T).map (PointHom.ofArrow earlier.arrow rfl rfl)).arrow
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app
            (GroupoidInFunctors.composableMap_snd (objectTransformation α)
              (arrowTransformation α) (ofNatTrans_map_s α) (ofNatTrans_map_t α)) T) p
        · exact map_ofArrow_arrow (α.app T) earlier

set_option backward.privateInPublic true in
/-- The presentation morphism induced by a natural transformation of evaluated groupoids. -/
def ofNatTrans {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) : Hom G H where
  obj := objectTransformation α
  arrow := arrowTransformation α
  map_s := private ofNatTrans_map_s α
  map_t := private ofNatTrans_map_t α
  map_c := private ofNatTrans_map_c α

/-- The reconstructed object map is the object map of the corresponding component. -/
theorem ofNatTrans_obj {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) (T : C) (x : G.U.obj T) :
    (ofNatTrans α).obj.app T x = (α.app T).obj x := rfl

/-- The reconstructed arrow map is the arrow map of the corresponding component. -/
theorem ofNatTrans_arrow {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) (T : C) (a : G.R.obj T) :
    (ofNatTrans α).arrow.app T a =
      ((α.app T).map (PointHom.ofArrow a rfl rfl)).arrow := rfl

/-- Reconstructing the natural transformation of a presentation morphism recovers it. -/
theorem ofNatTrans_toNatTrans {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    ofNatTrans (toNatTrans f) = f := by
  apply Hom.ext <;> rfl

/-- Evaluating the reconstructed presentation morphism recovers the natural transformation. -/
theorem toNatTrans_ofNatTrans {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) : toNatTrans (ofNatTrans α) = α := by
  apply NatTrans.ext
  funext T
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro x y p
  apply heq_of_eq
  apply PointHom.ext
  exact map_ofArrow_arrow (α.app T) p

/-- Presentation morphisms correspond to natural transformations of groupoid-valued functors. -/
def equivToNatTrans (G H : GroupoidInFunctors.{u, v, w} C) :
    Hom G H ≃ (G.toFunctor ⟶ H.toFunctor) where
  toFun := toNatTrans
  invFun := ofNatTrans
  left_inv := ofNatTrans_toNatTrans
  right_inv := toNatTrans_ofNatTrans

/-- The morphism correspondence evaluates by taking the induced natural transformation. -/
theorem equivToNatTrans_apply {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    equivToNatTrans G H f = toNatTrans f := rfl

/-- The inverse morphism correspondence evaluates by reconstructing a presentation morphism. -/
theorem equivToNatTrans_symm_apply {G H : GroupoidInFunctors.{u, v, w} C}
    (α : G.toFunctor ⟶ H.toFunctor) :
    (equivToNatTrans G H).symm α = ofNatTrans α := rfl

end Hom

namespace FromFunctor

variable (F : C ⥤ Grpd.{w, w})

set_option backward.privateInPublic true in
@[expose] private def arrowCarrier (T : C) : Type w :=
  Σ x : F.obj T, Σ y : F.obj T, (x ⟶ y)

set_option backward.privateInPublic true in
@[expose] private def arrowMap {T T' : C} (transition : T ⟶ T') :
    arrowCarrier F T → arrowCarrier F T' :=
  fun arrow ↦ ⟨(F.map transition).obj arrow.1, (F.map transition).obj arrow.2.1,
    (F.map transition).map arrow.2.2⟩

/-- The transition on endpoint-indexed arrows preserves identity base morphisms. -/
private theorem arrowFunctor_map_id (T : C) :
    TypeCat.ofHom (arrowMap F (𝟙 T)) = 𝟙 (arrowCarrier F T) := by
  apply ConcreteCategory.hom_ext
  intro a
  change (⟨(F.map (𝟙 T)).obj a.1, (F.map (𝟙 T)).obj a.2.1,
    (F.map (𝟙 T)).map a.2.2⟩ : arrowCarrier F T) = a
  rw [show F.map (𝟙 T) = 𝟭 (F.obj T) from F.map_id T]
  rfl

/-- The transition on endpoint-indexed arrows preserves composition of base morphisms. -/
private theorem arrowFunctor_map_comp {T T' T'' : C}
    (first : T ⟶ T') (second : T' ⟶ T'') :
    TypeCat.ofHom (arrowMap F (first ≫ second)) =
      TypeCat.ofHom (arrowMap F first) ≫ TypeCat.ofHom (arrowMap F second) := by
  apply ConcreteCategory.hom_ext
  intro a
  change (⟨(F.map (first ≫ second)).obj a.1, (F.map (first ≫ second)).obj a.2.1,
    (F.map (first ≫ second)).map a.2.2⟩ : arrowCarrier F T'') = _
  rw [show F.map (first ≫ second) = F.map first ⋙ F.map second from F.map_comp first second]
  rfl

set_option backward.privateInPublic true in
@[expose] private def arrowFunctor : C ⥤ Type w where
  obj T := arrowCarrier F T
  map transition := TypeCat.ofHom (arrowMap F transition)
  map_id := private arrowFunctor_map_id F
  map_comp := private fun first second ↦ arrowFunctor_map_comp F first second

/-- Taking the source endpoint commutes with base transitions. -/
private theorem source_naturality {T T' : C} (transition : T ⟶ T') :
    (arrowFunctor F).map transition ≫ TypeCat.ofHom (fun arrow ↦ arrow.1) =
      TypeCat.ofHom (fun arrow ↦ arrow.1) ≫ (F ⋙ Grpd.objects).map transition := by
  rfl

set_option backward.privateInPublic true in
@[expose] private def source : arrowFunctor F ⟶ F ⋙ Grpd.objects where
  app T := TypeCat.ofHom fun arrow ↦ arrow.1
  naturality := private fun _ _ transition ↦ source_naturality F transition

/-- Taking the target endpoint commutes with base transitions. -/
private theorem target_naturality {T T' : C} (transition : T ⟶ T') :
    (arrowFunctor F).map transition ≫ TypeCat.ofHom (fun arrow ↦ arrow.2.1) =
      TypeCat.ofHom (fun arrow ↦ arrow.2.1) ≫ (F ⋙ Grpd.objects).map transition := by
  rfl

set_option backward.privateInPublic true in
@[expose] private def target : arrowFunctor F ⟶ F ⋙ Grpd.objects where
  app T := TypeCat.ofHom fun arrow ↦ arrow.2.1
  naturality := private fun _ _ transition ↦ target_naturality F transition

set_option backward.privateInPublic true in
@[expose] private def compositionApp (T : C) :
    (pullback (source F) (target F)).obj T → (arrowFunctor F).obj T :=
  fun composable ↦
    let pair := (Types.pullbackIsoPullback ((source F).app T) ((target F).app T)).hom
      ((pullbackObjIso (source F) (target F) T).hom composable)
    ⟨pair.val.2.1, pair.val.1.2.1,
      pair.val.2.2.2 ≫ eqToHom pair.property.symm ≫ pair.val.1.2.2⟩

private theorem compatibility_app {W : C ⥤ Type w}
    (a b : W ⟶ arrowFunctor F) (h : a ≫ source F = b ≫ target F) (T : C) (x : W.obj T) :
    (a.app T x).1 = (b.app T x).2.1 := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h T) x

private theorem composeArrows_congr (T : C) {a b a' b' : arrowCarrier F T}
    (h : a.1 = b.2.1) (h' : a'.1 = b'.2.1) (ha : a = a') (hb : b = b') :
    (⟨b.1, a.2.1, b.2.2 ≫ eqToHom h.symm ≫ a.2.2⟩ : arrowCarrier F T) =
      ⟨b'.1, a'.2.1, b'.2.2 ≫ eqToHom h'.symm ≫ a'.2.2⟩ := by
  cases ha
  cases hb
  rfl

private theorem compositionApp_eq (T : C)
    (p : (pullback (source F) (target F)).obj T) :
    compositionApp F T p =
      ⟨((pullback.snd (source F) (target F)).app T p).1,
        ((pullback.fst (source F) (target F)).app T p).2.1,
        ((pullback.snd (source F) (target F)).app T p).2.2 ≫
          eqToHom (compatibility_app F _ _ pullback.condition T p).symm ≫
          ((pullback.fst (source F) (target F)).app T p).2.2⟩ := by
  have hf := Types.pullbackIsoPullback_hom_fst ((source F).app T) ((target F).app T)
    ((pullbackObjIso (source F) (target F) T).hom p)
  have hs := Types.pullbackIsoPullback_hom_snd ((source F).app T) ((target F).app T)
    ((pullbackObjIso (source F) (target F) T).hom p)
  rw [← ConcreteCategory.comp_apply (g := pullback.fst _ _), pullbackObjIso_hom_comp_fst] at hf
  rw [← ConcreteCategory.comp_apply (g := pullback.snd _ _), pullbackObjIso_hom_comp_snd] at hs
  unfold compositionApp
  dsimp only
  exact composeArrows_congr F T
    ((Types.pullbackIsoPullback ((source F).app T) ((target F).app T)).hom
      ((pullbackObjIso (source F) (target F) T).hom p)).property
    (compatibility_app F _ _ pullback.condition T p) hf hs

/-- Composition of endpoint-indexed arrows commutes with base transitions. -/
private theorem composition_naturality {T T' : C} (transition : T ⟶ T') :
    (pullback (source F) (target F)).map transition ≫
        TypeCat.ofHom (compositionApp F T') =
      TypeCat.ofHom (compositionApp F T) ≫ (arrowFunctor F).map transition := by
  apply ConcreteCategory.hom_ext
  intro p
  change compositionApp F T' ((pullback (source F) (target F)).map transition p) =
    arrowMap F transition (compositionApp F T p)
  rw [compositionApp_eq, compositionApp_eq]
  have hf := ConcreteCategory.congr_hom ((pullback.fst (source F) (target F)).naturality transition) p
  have hs := ConcreteCategory.congr_hom ((pullback.snd (source F) (target F)).naturality transition) p
  dsimp only [types_comp_apply] at hf hs
  trans (⟨(F.map transition).obj (((pullback.snd (source F) (target F)).app T p).1),
    (F.map transition).obj (((pullback.fst (source F) (target F)).app T p).2.1),
    (F.map transition).map (((pullback.snd (source F) (target F)).app T p).2.2) ≫
      eqToHom (congrArg (F.map transition).obj
        (compatibility_app F _ _ pullback.condition T p).symm) ≫
      (F.map transition).map (((pullback.fst (source F) (target F)).app T p).2.2)⟩ : arrowCarrier F T')
  · exact composeArrows_congr F T'
      (compatibility_app F _ _ pullback.condition T'
        ((pullback (source F) (target F)).map transition p))
      (congrArg (F.map transition).obj (compatibility_app F _ _ pullback.condition T p)) hf hs
  · dsimp only [arrowMap]
    simp only [Functor.map_comp, eqToHom_map]

set_option backward.privateInPublic true in
@[expose] private def composition : pullback (source F) (target F) ⟶ arrowFunctor F where
  app T := TypeCat.ofHom (compositionApp F T)
  naturality := private fun _ _ transition ↦ composition_naturality F transition

/-- Assigning identity arrows commutes with base transitions. -/
private theorem identity_naturality {T T' : C} (transition : T ⟶ T') :
    (F ⋙ Grpd.objects).map transition ≫
        TypeCat.ofHom (fun x : F.obj T' ↦ (⟨x, x, 𝟙 x⟩ : arrowCarrier F T')) =
      TypeCat.ofHom (fun x : F.obj T ↦ (⟨x, x, 𝟙 x⟩ : arrowCarrier F T)) ≫
        (arrowFunctor F).map transition := by
  apply ConcreteCategory.hom_ext
  intro x
  let x' : F.obj T := x
  change (⟨(F.map transition).obj x', (F.map transition).obj x', 𝟙 _⟩ : arrowCarrier F T') = ⟨_, _, (F.map transition).map (𝟙 x')⟩
  rw [Functor.map_id]

set_option backward.privateInPublic true in
@[expose] private def identity : F ⋙ Grpd.objects ⟶ arrowFunctor F where
  app T := TypeCat.ofHom fun x : F.obj T ↦ ⟨x, x, 𝟙 x⟩
  naturality := private fun _ _ transition ↦ identity_naturality F transition

/-- Inverting endpoint-indexed arrows commutes with base transitions. -/
private theorem inverse_naturality {T T' : C} (transition : T ⟶ T') :
    (arrowFunctor F).map transition ≫
        TypeCat.ofHom (fun arrow : arrowCarrier F T' ↦
          (⟨arrow.2.1, arrow.1, Groupoid.inv arrow.2.2⟩ : arrowCarrier F T')) =
      TypeCat.ofHom (fun arrow : arrowCarrier F T ↦
          (⟨arrow.2.1, arrow.1, Groupoid.inv arrow.2.2⟩ : arrowCarrier F T)) ≫
        (arrowFunctor F).map transition := by
  apply ConcreteCategory.hom_ext
  intro a
  change (⟨_, _, Groupoid.inv ((F.map transition).map a.2.2)⟩ : arrowCarrier F T') =
    ⟨_, _, (F.map transition).map (Groupoid.inv a.2.2)⟩
  simp only [Groupoid.inv_eq_inv, Functor.map_inv]

set_option backward.privateInPublic true in
@[expose] private def inverse : arrowFunctor F ⟶ arrowFunctor F where
  app T := TypeCat.ofHom fun arrow ↦ ⟨arrow.2.1, arrow.1, Groupoid.inv arrow.2.2⟩
  naturality := private fun _ _ transition ↦ inverse_naturality F transition

private theorem composition_lift_app {W : C ⥤ Type w}
    (a b : W ⟶ arrowFunctor F) (h : a ≫ source F = b ≫ target F) (T : C) (x : W.obj T) :
    (pullback.lift a b h ≫ composition F).app T x =
      ⟨(b.app T x).1, (a.app T x).2.1,
        (b.app T x).2.2 ≫ eqToHom (compatibility_app F a b h T x).symm ≫
          (a.app T x).2.2⟩ := by
  change compositionApp F T ((pullback.lift a b h).app T x) = _
  rw [compositionApp_eq]
  have hf := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst a b h) T) x
  have hs := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd a b h) T) x
  dsimp only [NatTrans.comp_app, types_comp_apply] at hf hs
  exact composeArrows_congr F T
    (compatibility_app F _ _ pullback.condition T ((pullback.lift a b h).app T x))
    (compatibility_app F a b h T x) hf hs

/-- The source of a composite is the source of the earlier arrow. -/
private theorem comp_source :
    composition F ≫ source F = pullback.snd (source F) (target F) ≫ source F := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  change (compositionApp F T p).1 = _
  rw [compositionApp_eq]
  rfl

/-- The target of a composite is the target of the later arrow. -/
private theorem comp_target :
    composition F ≫ target F = pullback.fst (source F) (target F) ≫ target F := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro p
  change (compositionApp F T p).2.1 = _
  rw [compositionApp_eq]
  rfl

/-- The source of an identity arrow is its object. -/
private theorem identity_source : identity F ≫ source F = 𝟙 (F ⋙ Grpd.objects) := by
  rfl

/-- The target of an identity arrow is its object. -/
private theorem identity_target : identity F ≫ target F = 𝟙 (F ⋙ Grpd.objects) := by
  rfl

/-- The source of an inverse arrow is the target of the original arrow. -/
private theorem inverse_source : inverse F ≫ source F = target F := by
  rfl

/-- The target of an inverse arrow is the source of the original arrow. -/
private theorem inverse_target : inverse F ≫ target F = source F := by
  rfl

/-- Composition of generalized endpoint-indexed arrows is associative. -/
private theorem associativity {W : C ⥤ Type w} (a b d : W ⟶ arrowFunctor F)
    (h_ab : a ≫ source F = b ≫ target F) (h_bd : b ≫ source F = d ≫ target F)
    (h_ab_d : (pullback.lift a b h_ab ≫ composition F) ≫ source F = d ≫ target F)
    (h_a_bd : a ≫ source F = (pullback.lift b d h_bd ≫ composition F) ≫ target F) :
    pullback.lift (pullback.lift a b h_ab ≫ composition F) d h_ab_d ≫ composition F =
      pullback.lift a (pullback.lift b d h_bd ≫ composition F) h_a_bd ≫ composition F := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  have hl := (composition_lift_app F (pullback.lift a b h_ab ≫ composition F) d h_ab_d T x).trans
    (composeArrows_congr F T
      (a' := ⟨(b.app T x).1, (a.app T x).2.1,
        (b.app T x).2.2 ≫ eqToHom (compatibility_app F a b h_ab T x).symm ≫ (a.app T x).2.2⟩)
      (b' := d.app T x)
      (compatibility_app F _ _ h_ab_d T x) (compatibility_app F b d h_bd T x)
      (composition_lift_app F a b h_ab T x) rfl)
  have hr := (composition_lift_app F a (pullback.lift b d h_bd ≫ composition F) h_a_bd T x).trans
    (composeArrows_congr F T
      (a' := a.app T x)
      (b' := ⟨(d.app T x).1, (b.app T x).2.1,
        (d.app T x).2.2 ≫ eqToHom (compatibility_app F b d h_bd T x).symm ≫ (b.app T x).2.2⟩)
      (compatibility_app F _ _ h_a_bd T x) (compatibility_app F a b h_ab T x)
      rfl (composition_lift_app F b d h_bd T x))
  refine hl.trans (Eq.trans ?_ hr.symm)
  apply congrArg (fun f : (d.app T x).1 ⟶ (a.app T x).2.1 ↦
    (⟨(d.app T x).1, (a.app T x).2.1, f⟩ : arrowCarrier F T))
  simp only [Category.assoc]

/-- Composing an arrow with the identity at its source leaves it unchanged. -/
private theorem right_identity {W : C ⥤ Type w} (a : W ⟶ arrowFunctor F)
    (h : a ≫ source F = ((a ≫ source F) ≫ identity F) ≫ target F) :
    pullback.lift a ((a ≫ source F) ≫ identity F) h ≫ composition F = a := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  rw [composition_lift_app]
  change (⟨(a.app T x).1, (a.app T x).2.1,
    𝟙 _ ≫ eqToHom _ ≫ (a.app T x).2.2⟩ : arrowCarrier F T) = a.app T x
  simp

/-- Composing the identity at the target with an arrow leaves it unchanged. -/
private theorem left_identity {W : C ⥤ Type w} (a : W ⟶ arrowFunctor F)
    (h : ((a ≫ target F) ≫ identity F) ≫ source F = a ≫ target F) :
    pullback.lift ((a ≫ target F) ≫ identity F) a h ≫ composition F = a := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  rw [composition_lift_app]
  change (⟨(a.app T x).1, (a.app T x).2.1,
    (a.app T x).2.2 ≫ eqToHom _ ≫ 𝟙 _⟩ : arrowCarrier F T) = a.app T x
  simp

/-- Composing an arrow after its inverse yields the identity at its target. -/
private theorem inverse_comp {W : C ⥤ Type w} (a : W ⟶ arrowFunctor F)
    (h : a ≫ source F = (a ≫ inverse F) ≫ target F) :
    pullback.lift a (a ≫ inverse F) h ≫ composition F = (a ≫ target F) ≫ identity F := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  rw [composition_lift_app]
  change (⟨(a.app T x).2.1, (a.app T x).2.1,
    Groupoid.inv (a.app T x).2.2 ≫ eqToHom _ ≫ (a.app T x).2.2⟩ : arrowCarrier F T) =
    ⟨(a.app T x).2.1, (a.app T x).2.1, 𝟙 _⟩
  simp

/-- Composing an inverse after its arrow yields the identity at its source. -/
private theorem comp_inverse {W : C ⥤ Type w} (a : W ⟶ arrowFunctor F)
    (h : (a ≫ inverse F) ≫ source F = a ≫ target F) :
    pullback.lift (a ≫ inverse F) a h ≫ composition F = (a ≫ source F) ≫ identity F := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro x
  rw [composition_lift_app]
  change (⟨(a.app T x).1, (a.app T x).1,
    (a.app T x).2.2 ≫ eqToHom _ ≫ Groupoid.inv (a.app T x).2.2⟩ : arrowCarrier F T) =
    ⟨(a.app T x).1, (a.app T x).1, 𝟙 _⟩
  simp

end FromFunctor

set_option backward.privateInPublic true in
/-- Present a groupoid-valued functor using its objects and endpoint-indexed arrows. -/
def ofFunctor (F : C ⥤ Grpd.{w, w}) : GroupoidInFunctors.{u, v, w} C where
  U := F ⋙ Grpd.objects
  R := FromFunctor.arrowFunctor F
  s := FromFunctor.source F
  t := FromFunctor.target F
  c := FromFunctor.composition F
  e := FromFunctor.identity F
  i := FromFunctor.inverse F
  comp_source := private FromFunctor.comp_source F
  comp_target := private FromFunctor.comp_target F
  identity_source := private FromFunctor.identity_source F
  identity_target := private FromFunctor.identity_target F
  inverse_source := private FromFunctor.inverse_source F
  inverse_target := private FromFunctor.inverse_target F
  associativity := private fun a b d h_ab h_bd h_ab_d h_a_bd ↦
    FromFunctor.associativity F a b d h_ab h_bd h_ab_d h_a_bd
  right_identity := private fun a compatible ↦ FromFunctor.right_identity F a compatible
  left_identity := private fun a compatible ↦ FromFunctor.left_identity F a compatible
  inverse_comp := private fun a compatible ↦ FromFunctor.inverse_comp F a compatible
  comp_inverse := private fun a compatible ↦ FromFunctor.comp_inverse F a compatible

/-- Reconstruction has exactly the supplied object functor. -/
theorem ofFunctor_U (F : C ⥤ Grpd.{w, w}) : (ofFunctor F).U = F ⋙ Grpd.objects := rfl

/-- The reconstructed arrows are all fibre arrows with their source and target endpoints. -/
theorem ofFunctor_R_obj (F : C ⥤ Grpd.{w, w}) (T : C) :
    (ofFunctor F).R.obj T = (Σ x : F.obj T, Σ y : F.obj T, (x ⟶ y)) := rfl

namespace FromFunctor

variable (F : C ⥤ Grpd.{w, w}) (T : C)

set_option backward.privateInPublic true in
@[expose] private def unpack {x y : F.obj T} (arrow : (ofFunctor F).PointHom T x y) :
    (x ⟶ y) :=
  eqToHom arrow.source.symm ≫ arrow.arrow.2.2 ≫ eqToHom arrow.target

set_option backward.privateInPublic true in
@[expose] private def pack {x y : F.obj T} (arrow : x ⟶ y) : (ofFunctor F).PointHom T x y :=
  PointHom.ofArrow ⟨x, y, arrow⟩ rfl rfl

private theorem composePoints_formula (later earlier : arrowCarrier F T)
    (h : later.1 = earlier.2.1) :
    (ofFunctor F).composePoints T later earlier h =
      ⟨earlier.1, later.2.1, earlier.2.2 ≫ eqToHom h.symm ≫ later.2.2⟩ := by
  change compositionApp F T ((pullbackObjIso (source F) (target F) T).inv
    ((Types.pullbackIsoPullback ((source F).app T) ((target F).app T)).inv
      (⟨(later, earlier), h⟩ : Types.PullbackObj ((source F).app T) ((target F).app T)))) = _
  let q : Types.PullbackObj ((source F).app T) ((target F).app T) := ⟨(later, earlier), h⟩
  have hq : (Types.pullbackIsoPullback ((source F).app T) ((target F).app T)).hom
      ((pullbackObjIso (source F) (target F) T).hom
        ((pullbackObjIso (source F) (target F) T).inv
          ((Types.pullbackIsoPullback ((source F).app T) ((target F).app T)).inv q))) = q :=
    (congrArg (fun r ↦ (Types.pullbackIsoPullback ((source F).app T) ((target F).app T)).hom r)
      (Iso.inv_hom_id_apply (pullbackObjIso (source F) (target F) T)
        ((Types.pullbackIsoPullback ((source F).app T) ((target F).app T)).inv q))).trans
      (Iso.inv_hom_id_apply (Types.pullbackIsoPullback ((source F).app T) ((target F).app T)) q)
  exact congrArg (fun pair : Types.PullbackObj ((source F).app T) ((target F).app T) ↦
    (⟨pair.val.2.1, pair.val.1.2.1,
      pair.val.2.2.2 ≫ eqToHom pair.property.symm ≫ pair.val.1.2.2⟩ : arrowCarrier F T)) hq

/-- Unpacking a pointwise identity gives the original groupoid identity. -/
private theorem fromPoints_map_id (x : F.obj T) :
    unpack F T (PointHom.id (ofFunctor F) T x) = 𝟙 x := by
  change eqToHom _ ≫ 𝟙 x ≫ eqToHom _ = 𝟙 x
  simp

/-- Unpacking pointwise composition gives composition in the original groupoid. -/
private theorem fromPoints_map_comp {x y z : F.obj T}
    (earlier : (ofFunctor F).PointHom T x y) (later : (ofFunctor F).PointHom T y z) :
    unpack F T (PointHom.comp earlier later) = unpack F T earlier ≫ unpack F T later := by
  rcases earlier with ⟨⟨a, b, f⟩, hs, ht⟩
  change a = x at hs
  change b = y at ht
  subst x
  subst y
  rcases later with ⟨⟨b', c, g⟩, hs, ht⟩
  change b' = b at hs
  change c = z at ht
  subst b
  subst z
  have hc : PointHom.comp
      (PointHom.ofArrow (G := ofFunctor F) (T := T) (⟨a, b', f⟩ : arrowCarrier F T) rfl rfl)
      (PointHom.ofArrow (G := ofFunctor F) (T := T) (⟨b', c, g⟩ : arrowCarrier F T) rfl rfl) =
      PointHom.ofArrow (G := ofFunctor F) (T := T) (⟨a, c, f ≫ g⟩ : arrowCarrier F T) rfl rfl := by
    apply PointHom.ext
    change (ofFunctor F).composePoints T ⟨b', c, g⟩ ⟨a, b', f⟩ _ = _
    rw [composePoints_formula]
    simp [PointHom.ofArrow]
  change unpack F T (PointHom.comp
    (PointHom.ofArrow (G := ofFunctor F) (T := T) (⟨a, b', f⟩ : arrowCarrier F T) rfl rfl)
    (PointHom.ofArrow (G := ofFunctor F) (T := T) (⟨b', c, g⟩ : arrowCarrier F T) rfl rfl)) = _
  rw [hc]
  change (𝟙 a ≫ (f ≫ g) ≫ 𝟙 c) =
    (𝟙 a ≫ f ≫ 𝟙 b') ≫ (𝟙 b' ≫ g ≫ 𝟙 c)
  simp

set_option backward.privateInPublic true in
@[expose] private def fromPoints : (ofFunctor F).groupoidPoints T ⥤ F.obj T where
  obj x := x
  map := fun arrow ↦ unpack F T arrow
  map_id := private fromPoints_map_id F T
  map_comp := private fun earlier later ↦ fromPoints_map_comp F T earlier later

/-- Packing an identity arrow gives the identity of the reconstructed point groupoid. -/
private theorem toPoints_map_id (x : F.obj T) :
    pack F T (𝟙 x) = PointHom.id (ofFunctor F) T x := by
  apply PointHom.ext
  rfl

/-- Packing a composite gives composition in the reconstructed point groupoid. -/
private theorem toPoints_map_comp {x y z : F.obj T} (earlier : x ⟶ y) (later : y ⟶ z) :
    pack F T (earlier ≫ later) = PointHom.comp (pack F T earlier) (pack F T later) := by
  apply PointHom.ext
  change (⟨x, z, earlier ≫ later⟩ : arrowCarrier F T) =
    (ofFunctor F).composePoints T ⟨y, z, later⟩ ⟨x, y, earlier⟩ _
  rw [composePoints_formula]
  simp

set_option backward.privateInPublic true in
@[expose] private def toPoints : F.obj T ⥤ (ofFunctor F).groupoidPoints T where
  obj x := x
  map := fun arrow ↦ pack F T arrow
  map_id := private toPoints_map_id F T
  map_comp := private fun earlier later ↦ toPoints_map_comp F T earlier later

/-- Packing after unpacking is the identity functor of the reconstructed groupoid. -/
private theorem pointIso_hom_inv_id :
    fromPoints F T ≫ toPoints F T = 𝟙 ((ofFunctor F).groupoidPoints T) := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro x y a
  apply heq_of_eq
  apply PointHom.ext
  rcases a with ⟨⟨a, b, f⟩, hs, ht⟩
  change a = x at hs
  change b = y at ht
  subst x
  subst y
  change (⟨a, b, eqToHom _ ≫ f ≫ eqToHom _⟩ : arrowCarrier F T) = ⟨a, b, f⟩
  simp

/-- Unpacking after packing is the identity functor of the supplied groupoid. -/
private theorem pointIso_inv_hom_id :
    toPoints F T ≫ fromPoints F T = 𝟙 (F.obj T) := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro x y a
  apply heq_of_eq
  change eqToHom _ ≫ a ≫ eqToHom _ = a
  simp

set_option backward.privateInPublic true in
@[expose] private def pointIso : (ofFunctor F).toFunctor.obj T ≅ F.obj T where
  hom := fromPoints F T
  inv := toPoints F T
  hom_inv_id := private pointIso_hom_inv_id F T
  inv_hom_id := private pointIso_inv_hom_id F T

/-- The fibre recovery isomorphisms commute with base transitions. -/
private theorem pointIso_naturality {T T' : C} (transition : T ⟶ T') :
    (ofFunctor F).toFunctor.map transition ≫ (pointIso F T').hom =
      (pointIso F T).hom ≫ F.map transition := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro x y a
  apply heq_of_eq
  rcases a with ⟨⟨a, b, f⟩, hs, ht⟩
  change a = x at hs
  change b = y at ht
  subst x
  subst y
  change eqToHom _ ≫ (F.map transition).map f ≫ eqToHom _ =
    (F.map transition).map (eqToHom _ ≫ f ≫ eqToHom _)
  simp

end FromFunctor

set_option backward.privateInPublic true in
/-- Evaluating the reconstructed presentation recovers the supplied groupoid-valued functor. -/
def toFunctorOfFunctorIso (F : C ⥤ Grpd.{w, w}) : (ofFunctor F).toFunctor ≅ F :=
  NatIso.ofComponents (FromFunctor.pointIso F)
    (by
      intro T T' transition
      exact FromFunctor.pointIso_naturality F transition)

/-- The recovery isomorphism is the identity on every fibre's objects. -/
theorem toFunctorOfFunctorIso_hom_app_obj (F : C ⥤ Grpd.{w, w}) (T : C)
    (x : (ofFunctor F).U.obj T) : ((toFunctorOfFunctorIso F).hom.app T).obj x = x := rfl

end CategoryTheory.GroupoidInFunctors
