module

public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Topology.Opens.Inclusion

/-!
# Modules on open subspaces

This module provides the canonical restriction functor for sheaves of modules along an open
subspace inclusion and its comparison with the open-embedding model. The explicit extension-by-zero
construction and its adjunction are owned by
`SheafOfModules.OpenSubset.ExtensionByZero`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.OpenSubset.Restriction

variable {X : TopCat.{u}} (U : Opens X) (𝒪 : TopCat.Sheaf RingCat.{u} X)

/-- For an open subset `U ⊆ X`, the restriction functor on sheaves of `𝒪`-modules to `U` is the
inverse-image functor along the open
inclusion `j : U ↪ X`, modeled by the pullback of module sheaves along the unit
`𝒪 ⟶ j_* j^{-1} 𝒪`. -/
noncomputable abbrev functor :
    SheafOfModules 𝒪 ⥤
      SheafOfModules ((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪) :=
  SheafOfModules.pullback
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪)

/-- The concrete restriction functor on module sheaves obtained from the open-embedding model.

Unlike `functor U 𝒪`, this uses the pullback comparison induced directly by the open embedding;
`openEmbeddingIso U 𝒪` identifies the two restriction models. -/
noncomputable abbrev openEmbeddingFunctor :
    SheafOfModules 𝒪 ⥤
      SheafOfModules ((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪) :=
  SheafOfModules.pushforward.{u} (F := U.isOpenEmbedding.functor)
    (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom)

/-- The restriction owner is the pullback side of the canonical pullback/pushforward adjunction
for the open inclusion
`U ↪ X`. -/
noncomputable def adjunction :
    functor U 𝒪 ⊣
      SheafOfModules.pushforward
        ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪) :=
  SheafOfModules.pullbackPushforwardAdjunction
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪)

-- Proof sketch: besides the extension-by-zero adjunction sought below, restriction already comes
-- with its canonical left-adjoint structure from the pullback/direct-image formalism.
/-- The module-valued restriction owner is also a left adjoint to the direct-image functor attached
to the open inclusion. -/
instance functor_isLeftAdjoint :
    (functor U 𝒪).IsLeftAdjoint := (adjunction U 𝒪).isLeftAdjoint

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse component
of `TopCat.Sheaf.pullbackIso` carries the sheafified presheaf pullback-unit section back to the
genuine sheaf pullback-unit section. -/
private theorem pullbackIso_inv_toSheafify_unit_section_eq
    {Y T : TopCat.{u}} (f : Y ⟶ T) (𝒢 : T.Sheaf RingCat.{u}) (V : Opens T)
    (s : 𝒢.1.obj (Opposite.op V)) :
    (((TopCat.Sheaf.pullbackIso RingCat.{u} f).inv.app 𝒢).1.app
        (Opposite.op ((Opens.map f).obj V)))
      (((CategoryTheory.toSheafify (Opens.grothendieckTopology Y)
          ((TopCat.Sheaf.forget RingCat.{u} T ⋙ TopCat.Presheaf.pullback RingCat.{u} f).obj 𝒢)).app
          (Opposite.op ((Opens.map f).obj V)))
        ((((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{u} f).unit.app 𝒢.1).app
            (Opposite.op V)) s)) =
      ((((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} f).unit.app 𝒢).1.app
          (Opposite.op V)) s) := by
  change (((TopCat.Sheaf.pullbackIso RingCat.{u} f).inv.app 𝒢).hom.app
      (Opposite.op ((Opens.map f).obj V)))
    (((toSheafify (Opens.grothendieckTopology Y)
      ((TopCat.Presheaf.pullback RingCat.{u} f).obj 𝒢.obj)).app
        (Opposite.op ((Opens.map f).obj V)))
      ((((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{u} f).unit.app 𝒢.obj).app
        (Opposite.op V)) s)) =
    ((((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} f).unit.app 𝒢).hom.app
      (Opposite.op V)) s)
  let a := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map f) RingCat.{u} (Opens.grothendieckTopology T)
      (Opens.grothendieckTopology Y)
  let b := TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} f
  have ha : (a.unit.app 𝒢).hom =
      ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{u} f).unit.app 𝒢.obj) ≫
        (Opens.map f).op.whiskerLeft
          (toSheafify (Opens.grothendieckTopology Y)
            ((TopCat.Presheaf.pullback RingCat.{u} f).obj 𝒢.obj)) := by
    change (sheafToPresheaf (Opens.grothendieckTopology T) RingCat.{u}).map
      ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f)
        RingCat.{u} (Opens.grothendieckTopology T)
          (Opens.grothendieckTopology Y)).unit.app 𝒢) = _
    dsimp only [Functor.sheafPullbackConstruction.sheafAdjunctionContinuous]
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    simp only [Iso.refl_hom, NatTrans.id_app, Adjunction.comp_unit_app]
    rfl
  have h := congrArg (fun q ↦ q.hom)
    (Adjunction.unit_leftAdjointUniq_hom_app a b 𝒢)
  change (a.unit.app 𝒢).hom ≫
    (Opens.map f).op.whiskerLeft (((a.leftAdjointUniq b).hom.app 𝒢).hom) =
      (b.unit.app 𝒢).hom at h
  rw [ha] at h
  have hv := congrArg (fun q ↦ q.app (Opposite.op V) s) h
  change ((((a.leftAdjointUniq b).hom.app 𝒢).hom.app
    (Opposite.op ((Opens.map f).obj V))))
    (((toSheafify (Opens.grothendieckTopology Y)
      ((TopCat.Presheaf.pullback RingCat.{u} f).obj 𝒢.obj)).app
        (Opposite.op ((Opens.map f).obj V)))
      ((((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{u} f).unit.app 𝒢.obj).app
        (Opposite.op V)) s)) = _ at hv
  simp only [TopCat.Sheaf.pullbackIso,
    Functor.sheafPullbackConstruction.sheafPullbackIso,
    Adjunction.leftAdjointUniq_inv_app]
  dsimp only [a, b, TopCat.Sheaf.pullbackPushforwardAdjunction] at hv
  convert hv using 1
  · rfl
  · rfl


/-- On presheaf sections,
the open-map pullback comparison sends the presheaf pullback adjunction unit to restriction along
the opens-adjunction counit. -/
private abbrev open_embedding_presheaf_unit_app
    (W : Opens X) :
    𝒪.obj.obj (Opposite.op W) ⟶
      ((TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj).obj
        (Opposite.op ((Opens.map U.inclusion').obj W)) :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪.obj).app
    (Opposite.op W)

/-- The presheaf pullback
adjunction unit evaluated on the image open `U ∩ W`. -/
private abbrev open_embedding_presheaf_unit_functor_app
    (V : Opens ((Opens.toTopCat X).obj U)) :
    (U.isOpenEmbedding.functor.op ⋙ 𝒪.obj).obj (Opposite.op V) ⟶
      ((TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj).obj
        (Opposite.op ((Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj V))) :=
  ((TopCat.Presheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪.obj).app
    (Opposite.op (U.isOpenEmbedding.functor.obj V))

set_option backward.isDefEq.respectTransparency false in
/-- On presheaf sections,
the open-map pullback comparison sends the presheaf pullback adjunction unit to restriction along
the opens-adjunction counit. -/
private theorem open_embedding_presheaf_counit_app
    (W : Opens X) (s : 𝒪.obj.obj (Opposite.op W)) :
    ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app
        (Opposite.op ((Opens.map U.inclusion').obj W)))
      ((open_embedding_presheaf_unit_app (U := U) (𝒪 := 𝒪) W) s) =
      (𝒪.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op) s := by
  suffices hm : open_embedding_presheaf_unit_app U 𝒪 W ≫
      (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app
        (Opposite.op ((Opens.map U.inclusion').obj W)) =
      𝒪.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W).op by
    exact congrArg (fun q ↦ q s) hm
  let L := (Opens.map U.inclusion').op
  let V := Opposite.op ((Opens.map U.inclusion').obj W)
  let j : CostructuredArrow L V := CostructuredArrow.mk (𝟙 V)
  let E := Functor.LeftExtension.mk (L.leftKanExtension 𝒪.obj)
    (L.leftKanExtensionUnit 𝒪.obj)
  have hi : open_embedding_presheaf_unit_app U 𝒪 W = (E.coconeAt V).ι.app j := by
    dsimp only [open_embedding_presheaf_unit_app,
      TopCat.Presheaf.pullbackPushforwardAdjunction]
    rw [Functor.lanAdjunction_unit]
    change (L.leftKanExtensionUnit 𝒪.obj).app (Opposite.op W) =
      (L.leftKanExtensionUnit 𝒪.obj).app (Opposite.op W) ≫
        (L.leftKanExtension 𝒪.obj).map (𝟙 V)
    calc
      _ = _ ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = _ := congrArg (fun k ↦ (L.leftKanExtensionUnit 𝒪.obj).app
        (Opposite.op W) ≫ k) ((L.leftKanExtension 𝒪.obj).map_id V).symm
  rw [hi]
  simp only [IsOpenMap.pullbackObjIso, NatIso.ofComponents_hom_app,
    TopCat.Presheaf.pullbackObjObjOfImageOpen]
  rw [Limits.IsColimit.comp_coconePointUniqueUpToIso_hom,
    Limits.coconeOfDiagramTerminal_ι_app]
  change 𝒪.obj.map _ = 𝒪.obj.map _
  exact congrArg 𝒪.obj.map (Subsingleton.elim _ _)


set_option backward.isDefEq.respectTransparency false in
/-- On presheaf sections,
the inverse open-map pullback comparison followed by restriction along the opens-adjunction unit is
the identity. -/
private theorem open_embedding_pullbackObjIso_hom_unit_app
    (V : Opens ((Opens.toTopCat X).obj U))
    (s : ((U.isOpenEmbedding.functor.op ⋙ 𝒪.obj).obj (Opposite.op V))) :
    ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app (Opposite.op V))
      ((((TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj).map
          (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V).op)
        ((open_embedding_presheaf_unit_functor_app (U := U) (𝒪 := 𝒪) V) s)) =
      ((U.isOpenEmbedding.functor.op ⋙ 𝒪.obj).map
          (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V).op)
        (((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app
            (Opposite.op ((Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj V))))
          ((open_embedding_presheaf_unit_functor_app (U := U) (𝒪 := 𝒪) V) s)) := by
  exact congrArg (fun q ↦ q ((open_embedding_presheaf_unit_functor_app
    (U := U) (𝒪 := 𝒪) V) s))
    ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.naturality
      (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V).op)

set_option backward.isDefEq.respectTransparency false in
/-- On presheaf sections,
the inverse open-map pullback comparison followed by restriction along the opens-adjunction unit is
the identity. -/
private theorem open_embedding_presheaf_triangle_app
    (V : Opens ((Opens.toTopCat X).obj U))
    (s : (U.isOpenEmbedding.functor.op ⋙ 𝒪.obj).obj (Opposite.op V)) :
    (((TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj).map
        (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V).op)
      ((open_embedding_presheaf_unit_functor_app (U := U) (𝒪 := 𝒪) V) s) =
      (((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).inv.app (Opposite.op V)) s) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app (Opposite.op V))).injective
  rw [open_embedding_pullbackObjIso_hom_unit_app, open_embedding_presheaf_counit_app]
  have hi := congrArg (fun q ↦ q s)
    (NatTrans.congr_app (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).inv_hom_id
      (Opposite.op V))
  change ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app (Opposite.op V))
    (((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).inv.app (Opposite.op V)) s) = s at hi
  rw [hi]
  change (𝒪.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app
      (U.isOpenEmbedding.functor.obj V)).op ≫
    𝒪.obj.map (U.isOpenEmbedding.functor.map
      (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V)).op) s = s
  have hm : 𝒪.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app
      (U.isOpenEmbedding.functor.obj V)).op ≫
      𝒪.obj.map (U.isOpenEmbedding.functor.map
        (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V)).op = 𝟙 _ := by
    calc
      _ = 𝒪.obj.map ((U.isOpenEmbedding.functor.map
          (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V) ≫
          U.isOpenEmbedding.isOpenMap.adjunction.counit.app
            (U.isOpenEmbedding.functor.obj V)).op) := (𝒪.obj.map_comp _ _).symm
      _ = 𝒪.obj.map (𝟙 _) := congrArg (fun q ↦ 𝒪.obj.map q.op)
        (U.isOpenEmbedding.isOpenMap.adjunction.left_triangle_components V)
      _ = 𝟙 _ := 𝒪.obj.map_id _
  exact congrArg (fun q ↦ q s) hm


set_option backward.isDefEq.respectTransparency false in
/-- After rewriting the
sheaf pullback unit section through `TopCat.Sheaf.pullbackIso`, the remaining `sheafPullbackIso`
component evaluates to the open-map pullback comparison on the presheaf unit section. -/
private theorem open_embedding_pullbackIso_inv_hom_section_cancel
    (W : Opens ((Opens.toTopCat X).obj U))
    (t : (((CategoryTheory.sheafify
      (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))
      ((TopCat.Sheaf.forget RingCat.{u} X ⋙
        TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪))).obj
      (Opposite.op W))) :
    (RingCat.Hom.hom
        (((TopCat.Sheaf.pullbackIso RingCat.{u} U.inclusion').hom.app 𝒪).1.app
          (Opposite.op W)))
      ((((TopCat.Sheaf.pullbackIso RingCat.{u} U.inclusion').inv.app 𝒪).1.app
          (Opposite.op W)) t) = t := by
  change ((((TopCat.Sheaf.pullbackIso RingCat.{u} U.inclusion').inv.app 𝒪) ≫
    ((TopCat.Sheaf.pullbackIso RingCat.{u} U.inclusion').hom.app 𝒪)).hom.app
      (Opposite.op W)) t = t
  rw [(TopCat.Sheaf.pullbackIso RingCat.{u} U.inclusion').inv_hom_id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- After rewriting the
sheaf pullback unit section through `TopCat.Sheaf.pullbackIso`, the remaining `sheafPullbackIso`
component evaluates to the open-map pullback comparison on the presheaf unit section. -/
private theorem open_embedding_sheaf_pullback_tail_on_toSheafify_section
    (W : Opens ((Opens.toTopCat X).obj U))
    (t : ((TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj).obj (Opposite.op W)) :
    (RingCat.Hom.hom
        ((((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom.app
          (Opposite.op W)))
      (((((TopCat.Sheaf.pullbackIso RingCat.{u} U.inclusion').inv.app 𝒪).1.app
          (Opposite.op W))
        (((CategoryTheory.toSheafify
            (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))
            ((TopCat.Sheaf.forget RingCat.{u} X ⋙
              TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪)).app
            (Opposite.op W))
          t))) =
      ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app (Opposite.op W)) t := by
  let J := Opens.grothendieckTopology ((Opens.toTopCat X).obj U)
  let P := (TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj
  let N := U.isOpenEmbedding.functor.op ⋙ 𝒪.obj
  let k : P ⟶ N := (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom
  let e := TopCat.Sheaf.pullbackIso RingCat.{u} U.inclusion'
  have hN : Presheaf.IsSheaf J N :=
    TopCat.Presheaf.isSheaf_of_isOpenEmbedding U.isOpenEmbedding 𝒪.property
  change ((toSheafify J P ≫ ((e.inv.app 𝒪 ≫ e.hom.app 𝒪).hom) ≫
    sheafifyMap J k ≫ (isoSheafify J hN).inv).app (Opposite.op W)) t = k.app (Opposite.op W) t
  rw [e.inv_hom_id_app]
  change ((toSheafify J P ≫ sheafifyMap J k ≫
    (isoSheafify J hN).inv).app (Opposite.op W)) t = k.app (Opposite.op W) t
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    isoSheafify_inv, toSheafify_sheafifyLift, Category.comp_id]


set_option backward.isDefEq.respectTransparency false in
/-- After rewriting the
sheaf pullback unit section through `TopCat.Sheaf.pullbackIso`, the remaining `sheafPullbackIso`
component evaluates to the open-map pullback comparison on the presheaf unit section. -/
private theorem open_embedding_sheaf_pullback_counit_section_adapter
    (W : Opens X) (s : 𝒪.obj.obj (Opposite.op W)) :
    (RingCat.Hom.hom
        ((((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom.app
          (Opposite.op ((Opens.map U.inclusion').obj W))))
      (((((TopCat.Sheaf.pullbackIso RingCat.{u} U.inclusion').inv.app 𝒪).1.app
          (Opposite.op ((Opens.map U.inclusion').obj W)))
      (((CategoryTheory.toSheafify
            (Opens.grothendieckTopology ((Opens.toTopCat X).obj U))
            ((TopCat.Sheaf.forget RingCat.{u} X ⋙
              TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪)).app
            (Opposite.op ((Opens.map U.inclusion').obj W)))
          ((open_embedding_presheaf_unit_app (U := U) (𝒪 := 𝒪) W) s)))) =
      ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app
        (Opposite.op ((Opens.map U.inclusion').obj W)))
        ((open_embedding_presheaf_unit_app (U := U) (𝒪 := 𝒪) W) s) := by
  exact open_embedding_sheaf_pullback_tail_on_toSheafify_section U 𝒪
    ((Opens.map U.inclusion').obj W)
    ((open_embedding_presheaf_unit_app (U := U) (𝒪 := 𝒪) W) s)

/-- The counit comparison
needed to transport the open-subset adjunction to sheaves of `𝒪`-modules. -/
lemma openEmbeddingCounitEq :
    Functor.whiskerRight (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.counit) 𝒪.obj =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪).hom ≫
        (Opens.map U.inclusion').op.whiskerLeft
          (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom := by
  ext W s
  change (𝒪.obj.map (U.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop).op) s =
    ((((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom.app
      (Opposite.op ((Opens.map U.inclusion').obj W.unop)))
      ((((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪).hom.app W) s)
  rw [← pullbackIso_inv_toSheafify_unit_section_eq]
  exact (open_embedding_sheaf_pullback_counit_section_adapter U 𝒪 W.unop s).trans
    (open_embedding_presheaf_counit_app U 𝒪 W.unop s) |>.symm

set_option backward.isDefEq.respectTransparency false in
/-- Transporting the full
unit-side composite across `U.isOpenEmbedding.sheafPullbackIso` identifies it with the presheaf
pullback comparison applied to the presheaf triangle input. -/
private theorem open_embedding_unit_section_transport_adapter
    (V : Opens ((Opens.toTopCat X).obj U))
    (s : (U.isOpenEmbedding.functor.op ⋙ 𝒪.obj).obj (Opposite.op V)) :
    (RingCat.Hom.hom
        ((((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom.app
          (Opposite.op V)))
      ((RingCat.Hom.hom
          (((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪).obj.map
            (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V).op))
        ((RingCat.Hom.hom
            (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪).hom.app
              (Opposite.op (U.isOpenEmbedding.functor.obj V))))
          s)) =
      ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app (Opposite.op V))
        ((((TopCat.Presheaf.pullback RingCat.{u} U.inclusion').obj 𝒪.obj).map
            (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V).op)
          ((open_embedding_presheaf_unit_functor_app (U := U) (𝒪 := 𝒪) V) s)) := by
  let k := (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V).op
  let t := (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪).hom.app
    (Opposite.op (U.isOpenEmbedding.functor.obj V))) s
  have hn := congrArg (fun q ↦ q t)
    (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom.hom.naturality k)
  change ((((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom.app
      (Opposite.op V))
      ((((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪).obj.map k) t) =
    ((U.isOpenEmbedding.functor.op ⋙ 𝒪.obj).map k)
      (((((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom.app
        (Opposite.op ((Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj V)))) t) at hn
  have ht :
      (((((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom.app
        (Opposite.op ((Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj V)))) t) =
      ((U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).hom.app
        (Opposite.op ((Opens.map U.inclusion').obj (U.isOpenEmbedding.functor.obj V))))
        ((open_embedding_presheaf_unit_functor_app (U := U) (𝒪 := 𝒪) V) s) := by
    dsimp only [t]
    rw [← pullbackIso_inv_toSheafify_unit_section_eq]
    exact open_embedding_sheaf_pullback_counit_section_adapter U 𝒪
      (U.isOpenEmbedding.functor.obj V) s
  rw [ht] at hn
  exact hn.trans (open_embedding_pullbackObjIso_hom_unit_app U 𝒪 V s).symm


set_option backward.isDefEq.respectTransparency false in
/-- After transporting the
full unit-side composite across `U.isOpenEmbedding.sheafPullbackIso`, the remaining presheaf
composite collapses by the open-embedding triangle identity. -/
private theorem open_embedding_unit_section_transport_normalized
    (V : Opens ((Opens.toTopCat X).obj U))
    (s : (U.isOpenEmbedding.functor.op ⋙ 𝒪.obj).obj (Opposite.op V)) :
    (RingCat.Hom.hom
        ((((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom.app
          (Opposite.op V)))
      ((RingCat.Hom.hom
          (((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪).obj.map
            (U.isOpenEmbedding.isOpenMap.adjunction.unit.app V).op))
        ((RingCat.Hom.hom
            (((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪).hom.app
              (Opposite.op (U.isOpenEmbedding.functor.obj V))))
          s)) = s := by
  rw [open_embedding_unit_section_transport_adapter,
    open_embedding_presheaf_triangle_app]
  exact congrArg (fun q ↦ q s)
    (NatTrans.congr_app (U.isOpenEmbedding.isOpenMap.pullbackObjIso 𝒪.obj).inv_hom_id
      (Opposite.op V))

/-- The unit comparison
needed to transport the open-subset adjunction to sheaves of `𝒪`-modules. -/
lemma openEmbeddingUnitEq :
    (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom ≫
        U.isOpenEmbedding.functor.op.whiskerLeft
          ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪).hom ≫
        Functor.whiskerRight (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.unit)
          ((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪).obj =
      𝟙 ((TopCat.Sheaf.pullback RingCat.{u} U.inclusion').obj 𝒪).obj := by
  apply (cancel_mono (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom).hom).mp
  ext V s
  let t := (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom.hom.app V) s
  exact open_embedding_unit_section_transport_normalized U 𝒪 V.unop t

/-- The open-embedding
restriction owner is also a left adjoint to the module direct image along `U ↪ X`. -/
noncomputable abbrev openEmbeddingAdjunction :
    openEmbeddingFunctor U 𝒪 ⊣
      SheafOfModules.pushforward
        ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪) :=
  -- The open-embedding pushforward owner becomes a left adjoint once the two comparison
  -- identities above identify its unit and counit with the open-subset adjunction data.
  SheafOfModules.pushforwardPushforwardAdj
    (adj := U.isOpenEmbedding.isOpenMap.adjunction)
    (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{u} U.inclusion').unit.app 𝒪)
    (openEmbeddingCounitEq U 𝒪)
    (openEmbeddingUnitEq U 𝒪)

/-- The module direct image in the concrete open-embedding model is a right adjoint. -/
instance openEmbeddingPushforward_isRightAdjoint :
    (SheafOfModules.pushforward.{u} (F := U.isOpenEmbedding.functor)
      (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom)).IsRightAdjoint :=
  (SheafOfModules.PullbackConstruction.adjunction
    (((U.isOpenEmbedding.sheafPullbackIso RingCat.{u}).app 𝒪).hom)).isRightAdjoint

/-- The concrete
open-embedding restriction owner agrees with the pullback-based public API. -/
noncomputable abbrev openEmbeddingIso :
    openEmbeddingFunctor U 𝒪 ≅ functor U 𝒪 :=
  -- The two functors are the unique left adjoints to the same module direct-image functor.
  Adjunction.leftAdjointUniq
    (openEmbeddingAdjunction U 𝒪)
    (adjunction U 𝒪)

-- Proof sketch: this is the module-valued analogue of the open-immersion restriction functor for
-- sheaves of sets and algebraic structures. One proves that for an open inclusion `j : U ↪ X`,
-- restriction of `𝒪`-modules has a left adjoint given by extension by zero, hence the displayed
-- restriction functor is a right adjoint.
/-- Restriction of sheaves of `𝒪`-modules to an open subset is a right adjoint. -/
instance functor_isRightAdjoint :
    (functor U 𝒪).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso (openEmbeddingIso U 𝒪)

end SheafOfModules.OpenSubset.Restriction
