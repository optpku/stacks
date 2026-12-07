module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Category
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Restriction of modules to open subspaces

This file provides restriction functors for modules on a ringed space, both from the ambient
space and between nested open subspaces.  It also exposes the morphisms of restricted ringed
spaces and their functorial comparison API.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open TopologicalSpace
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- Restriction of `𝒪_X`-modules from `X` to the open subspace `U`. -/
@[stacks 08DP "restriction to an open subspace"]
abbrev moduleRestrictionToOpen (X : RingedSpace.{u}) (U : Opens X.carrier) :
    RingedSpace.Modules X ⥤ openSubspaceModuleCategory X U :=
  RingedSpace.Hom.pullback (X.ofRestrict U.isOpenEmbedding)

/-- Restriction of cochain complexes of `𝒪_X`-modules to the open subspace `U`. -/
abbrev moduleRestrictionComplexToOpen (X : RingedSpace.{u}) (U : Opens X.carrier) :
    CochainComplex (RingedSpace.Modules X) ℤ ⥤
      CochainComplex (openSubspaceModuleCategory X U) ℤ :=
  (moduleRestrictionToOpen X U).mapHomologicalComplex (up ℤ)

/-- The cochain complex obtained by restricting `K` to the open subspace `U`. -/
abbrev restrictedComplexOnOpen
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K : CochainComplex (RingedSpace.Modules X) ℤ) :
    CochainComplex (openSubspaceModuleCategory X U) ℤ :=
  (moduleRestrictionComplexToOpen X U).obj K

/-- The open immersion of the restricted ringed space is flat. -/
theorem ofRestrict_isFlat (X : RingedSpace.{u}) (U : Opens X.carrier) :
    RingedSpace.Hom.IsFlat (X.ofRestrict U.isOpenEmbedding) := by
  refine ⟨?_⟩
  intro x
  change ((X.ofRestrict U.isOpenEmbedding).hom.stalkMap x).hom.Flat
  apply RingHom.Flat.of_bijective
  exact ConcreteCategory.bijective_of_isIso
    ((X.ofRestrict U.isOpenEmbedding).hom.stalkMap x)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restriction_preservesFiniteLimits
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    PreservesFiniteLimits (moduleRestrictionToOpen X U) := by
  letI : U.isOpenEmbedding.functor.IsContinuous
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology X.carrier) :=
    Topology.IsOpenEmbedding.functor_isContinuous U.isOpenEmbedding
  let R : X.Modules ⥤ openSubspaceModuleCategory X U :=
    SheafOfModules.pushforward (F := U.isOpenEmbedding.functor)
      (R := X.ringCatSheaf)
      (𝟙 (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding)))
  let φ := RingedSpace.Hom.toRingCatSheafHom (X.ofRestrict U.isOpenEmbedding)
  have hc : Functor.whiskerRight
      (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.counit) X.ringCatSheaf.obj =
      φ.hom ≫ (Opens.map U.inclusion').op.whiskerLeft
        (𝟙 (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding)).obj) := by
    apply NatTrans.ext
    funext W
    rfl
  have hu : (𝟙 (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding)).obj) ≫
      U.isOpenEmbedding.functor.op.whiskerLeft φ.hom ≫
        Functor.whiskerRight (NatTrans.op U.isOpenEmbedding.isOpenMap.adjunction.unit)
          (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding)).obj = 𝟙 _ := by
    apply NatTrans.ext
    funext W
    change X.ringCatSheaf.obj.map
        (U.isOpenEmbedding.isOpenMap.adjunction.counit.app
          (U.isOpenEmbedding.functor.obj W.unop)).op ≫
      X.ringCatSheaf.obj.map (U.isOpenEmbedding.functor.map
        (U.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop)).op = 𝟙 _
    calc
      _ = X.ringCatSheaf.obj.map
          ((U.isOpenEmbedding.functor.map
            (U.isOpenEmbedding.isOpenMap.adjunction.unit.app W.unop) ≫
              U.isOpenEmbedding.isOpenMap.adjunction.counit.app
                (U.isOpenEmbedding.functor.obj W.unop)).op) :=
        (X.ringCatSheaf.obj.map_comp _ _).symm
      _ = X.ringCatSheaf.obj.map (𝟙 _) :=
        congrArg (fun q ↦ X.ringCatSheaf.obj.map q.op)
          (U.isOpenEmbedding.isOpenMap.adjunction.left_triangle_components W.unop)
      _ = 𝟙 _ := X.ringCatSheaf.obj.map_id _
  let a : R ⊣ RingedSpace.Hom.pushforward (X.ofRestrict U.isOpenEmbedding) :=
    @SheafOfModules.pushforwardPushforwardAdj _ _ _ _
      (Opens.grothendieckTopology (X.restrict U.isOpenEmbedding).carrier)
      (Opens.grothendieckTopology X.carrier)
      U.isOpenEmbedding.functor (Opens.map U.inclusion')
      (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding)) X.ringCatSheaf
      (Topology.IsOpenEmbedding.functor_isContinuous U.isOpenEmbedding) inferInstance
      U.isOpenEmbedding.isOpenMap.adjunction
      (𝟙 (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding))) φ hc hu
  let e := a.leftAdjointUniq (SheafOfModules.pullbackPushforwardAdjunction φ)
  let T := SheafOfModules.toSheaf
    (RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding))
  haveI : PreservesFiniteLimits (U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}) := by
    let S := TopCat.Sheaf.forget AddCommGrpCat.{u} ((Opens.toTopCat X.carrier).obj U)
    let G := U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}
    haveI : PreservesFiniteLimits (G ⋙ S) := by
      change PreservesFiniteLimits
        (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier ⋙
          (Functor.whiskeringLeft _ _ _).obj U.isOpenEmbedding.functor.op)
      haveI : PreservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{u} X.carrier) := by
        change PreservesFiniteLimits (sheafToPresheaf _ AddCommGrpCat.{u})
        infer_instance
      haveI : PreservesFiniteLimits
          ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
            U.isOpenEmbedding.functor.op) := by
        constructor
        intro J _ _
        exact CategoryTheory.whiskeringLeft_preservesLimitsOfShape J _
      exact comp_preservesFiniteLimits _ _
    exact preservesFiniteLimits_of_reflects_of_preserves G S
  haveI : PreservesFiniteLimits (R ⋙ T) := by
    change PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf ⋙
      U.isOpenEmbedding.sheafPullback AddCommGrpCat.{u})
    exact comp_preservesFiniteLimits _ _
  haveI : PreservesFiniteLimits R := preservesFiniteLimits_of_reflects_of_preserves R T
  exact preservesFiniteLimits_of_natIso e

/-- Restriction to an open subspace is exact. -/
theorem OpenSubspace.Restriction.isExact
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    exactFunctor (RingedSpace.Modules X) (openSubspaceModuleCategory X U)
      (moduleRestrictionToOpen X U) := by
  refine ⟨restriction_preservesFiniteLimits X U, ?_⟩
  change PreservesFiniteColimits
    (SheafOfModules.pullback (RingedSpace.Hom.toRingCatSheafHom
      (X.ofRestrict U.isOpenEmbedding)))
  infer_instance

/-- Restriction to an open subspace, bundled with its exactness certificate. -/
noncomputable def OpenSubspace.Restriction.exact
    (X : RingedSpace.{u}) (U : Opens X.carrier) :
    RingedSpace.Modules X ⥤ₑ openSubspaceModuleCategory X U :=
  ⟨moduleRestrictionToOpen X U, OpenSubspace.Restriction.isExact X U⟩

/-- Restriction to an open subspace is additive on module sheaves. -/
theorem OpenSubspace.Restriction.additive (X : RingedSpace.{u}) (U : Opens X.carrier) :
    (moduleRestrictionToOpen X U).Additive := by
  apply (rightExactFunctor_le_additiveFunctor _ _) _
  change PreservesFiniteColimits
    (SheafOfModules.pullback (RingedSpace.Hom.toRingCatSheafHom
      (X.ofRestrict U.isOpenEmbedding)))
  infer_instance

/-- Restriction to an open subspace preserves finite limits. -/
theorem OpenSubspace.Restriction.preservesFiniteLimits (X : RingedSpace.{u})
    (U : Opens X.carrier) :
    PreservesFiniteLimits (moduleRestrictionToOpen X U) :=
  restriction_preservesFiniteLimits X U

/-- Restriction to an open subspace preserves finite colimits. -/
theorem OpenSubspace.Restriction.preservesFiniteColimits (X : RingedSpace.{u})
    (U : Opens X.carrier) :
    PreservesFiniteColimits (moduleRestrictionToOpen X U) := by
  change PreservesFiniteColimits
    (SheafOfModules.pullback (RingedSpace.Hom.toRingCatSheafHom
      (X.ofRestrict U.isOpenEmbedding)))
  infer_instance

/-- The range of the composite from the restriction of `X` to `f ⁻¹(V)` lies in `V`. -/
theorem restrictedMorphismToOpen_range_subset
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    Set.range (((X.ofRestrict (preimageOpen f V).isOpenEmbedding).hom ≫ f.hom).base) ⊆
      Set.range ((Y.ofRestrict V.isOpenEmbedding).hom.base) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨f.hom.base x.1, x.2⟩, rfl⟩

/-- The morphism of restricted ringed spaces induced by `f : X ⟶ Y` and an open subset
`V ⊆ Y`. -/
@[stacks 08DP "morphism restricted over an open subspace"]
noncomputable def restrictedMorphismToOpen
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    X.restrict (preimageOpen f V).isOpenEmbedding ⟶ Y.restrict V.isOpenEmbedding :=
  ⟨PresheafedSpace.IsOpenImmersion.lift
    (Y.ofRestrict V.isOpenEmbedding).hom
    ((X.ofRestrict (preimageOpen f V).isOpenEmbedding).hom ≫ f.hom)
    (fun _ ⟨x, hx⟩ ↦ ⟨⟨f.hom.base x.1, x.2⟩, hx⟩)⟩

/-- Restricting `f` to `f ⁻¹(V)` factors the corresponding ambient open immersions. -/
theorem restrictedMorphismToOpen_fac
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    restrictedMorphismToOpen f V ≫ Y.ofRestrict V.isOpenEmbedding =
      X.ofRestrict (preimageOpen f V).isOpenEmbedding ≫ f := by
  apply InducedCategory.hom_ext
  exact PresheafedSpace.IsOpenImmersion.lift_fac
    (Y.ofRestrict V.isOpenEmbedding).hom
    ((X.ofRestrict (preimageOpen f V).isOpenEmbedding).hom ≫ f.hom)
    (fun _ ⟨x, hx⟩ ↦ ⟨⟨f.hom.base x.1, x.2⟩, hx⟩)

/-- The range of the smaller restricted open immersion lies in the larger one. -/
theorem restrictedMorphismBetweenOpens_range_subset
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    Set.range ((X.ofRestrict W.isOpenEmbedding).hom.base) ⊆
      Set.range ((X.ofRestrict U.isOpenEmbedding).hom.base) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨⟨w.1, h w.2⟩, rfl⟩

/-- The morphism of restricted ringed spaces induced by an inclusion of opens `W ⊆ U`. -/
@[stacks 08DP "morphism between restricted open subspaces"]
noncomputable def restrictedMorphismBetweenOpens
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    X.restrict W.isOpenEmbedding ⟶ X.restrict U.isOpenEmbedding :=
  ⟨PresheafedSpace.IsOpenImmersion.lift
    (X.ofRestrict U.isOpenEmbedding).hom
    (X.ofRestrict W.isOpenEmbedding).hom
    (fun _ ⟨w, hw⟩ ↦ ⟨⟨w.1, h w.2⟩, hw⟩)⟩

/-- The morphism `X|_W ⟶ X|_U` induced by `W ⊆ U` factors the open immersion `X|_W ⟶ X`
through `X|_U ⟶ X`. -/
theorem restrictedMorphismBetweenOpens_fac
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    restrictedMorphismBetweenOpens X h ≫ X.ofRestrict U.isOpenEmbedding =
      X.ofRestrict W.isOpenEmbedding := by
  apply InducedCategory.hom_ext
  exact PresheafedSpace.IsOpenImmersion.lift_fac
    (X.ofRestrict U.isOpenEmbedding).hom
    (X.ofRestrict W.isOpenEmbedding).hom
    (fun _ ⟨w, hw⟩ ↦ ⟨⟨w.1, h w.2⟩, hw⟩)

private theorem restrictedBetween_stalk_isIso
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U)
    (x : X.restrict W.isOpenEmbedding) :
    IsIso ((restrictedMorphismBetweenOpens X h).hom.stalkMap x) := by
  let g := (X.ofRestrict U.isOpenEmbedding).hom
  let f := (restrictedMorphismBetweenOpens X h).hom
  haveI : IsIso (g.stalkMap (f.base x)) := by
    dsimp [g]
    infer_instance
  haveI : IsIso ((X.ofRestrict W.isOpenEmbedding).hom.stalkMap x) := by
    infer_instance
  have hIso : IsIso ((f ≫ g).stalkMap x) := by
    change IsIso (((restrictedMorphismBetweenOpens X h) ≫
      X.ofRestrict U.isOpenEmbedding).hom.stalkMap x)
    rw [restrictedMorphismBetweenOpens_fac X h]
    infer_instance
  haveI : IsIso (g.stalkMap (f.base x) ≫ f.stalkMap x) := by
    rw [PresheafedSpace.stalkMap.comp] at hIso
    exact hIso
  haveI : IsIso (f.stalkMap x) :=
    IsIso.of_isIso_comp_left (g.stalkMap (f.base x)) (f.stalkMap x)
  exact inferInstanceAs (IsIso (f.stalkMap x))

/-- The morphism between the restricted ringed spaces associated to nested opens is flat. -/
theorem restrictedMorphismBetweenOpens_isFlat (X : RingedSpace.{u})
    {W U : Opens X.carrier} (h : W ≤ U) :
    RingedSpace.Hom.IsFlat (restrictedMorphismBetweenOpens X h) := by
  refine ⟨fun x ↦ ?_⟩
  letI := restrictedBetween_stalk_isIso X h x
  exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)

/-- Restriction of `𝒪_U`-modules from `U` to the smaller open subspace `W ⊆ U`. -/
@[stacks 08DP "restriction between open subspaces"]
abbrev moduleRestrictionBetweenOpens
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    openSubspaceModuleCategory X U ⥤ openSubspaceModuleCategory X W :=
  RingedSpace.Hom.pullback (restrictedMorphismBetweenOpens X h)

private theorem pullbackIso_preservesFiniteLimits {A B : RingedSpace.{u}}
    (e : A ≅ B) : PreservesFiniteLimits (RingedSpace.Hom.pullback e.hom) := by
  let F := RingedSpace.Hom.pullback e.hom
  let G := RingedSpace.Hom.pullback e.inv
  let η : 𝟭 B.Modules ≅ F ⋙ G :=
    (RingedSpace.Hom.pullbackIdIso B).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.inv_hom_id.symm) ≪≫
        RingedSpace.Hom.pullbackCompIso e.inv e.hom
  let ε : G ⋙ F ≅ 𝟭 A.Modules :=
    (RingedSpace.Hom.pullbackCompIso e.hom e.inv).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.hom_inv_id) ≪≫
        RingedSpace.Hom.pullbackIdIso A
  let a := (CategoryTheory.Equivalence.mk F G η ε).symm.toAdjunction
  haveI : PreservesLimitsOfSize.{0, 0} F := a.rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits F

set_option backward.isDefEq.respectTransparency false in
private theorem between_preservesFiniteLimits
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    PreservesFiniteLimits (moduleRestrictionBetweenOpens X h) := by
  let A := X.restrict W.isOpenEmbedding
  let B := X.restrict U.isOpenEmbedding
  let f : A ⟶ B := restrictedMorphismBetweenOpens X h
  have hf : Topology.IsOpenEmbedding f.hom.base := by
    change Topology.IsOpenEmbedding (fun x : W ↦ f.hom.base x)
    have hb : (fun x : W ↦ f.hom.base x) = Set.inclusion h := by
      funext x
      apply Subtype.ext
      exact congrArg (fun q ↦ q.hom.base x) (restrictedMorphismBetweenOpens_fac X h)
    rw [hb]
    exact Opens.isOpenEmbedding_of_le h
  haveI (x : A) : IsIso (f.hom.stalkMap x) := restrictedBetween_stalk_isIso X h x
  letI : SheafedSpace.IsOpenImmersion f := SheafedSpace.IsOpenImmersion.of_stalk_iso f hf
  let V : Opens B.carrier := ⟨Set.range f.hom.base, hf.isOpen_range⟩
  let j := B.ofRestrict V.isOpenEmbedding
  have hrange : Set.range f.hom.base = Set.range j.hom.base := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨f.hom.base w, ⟨w, rfl⟩⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact v.2
  let e : A ≅ B.restrict V.isOpenEmbedding :=
    SheafedSpace.isoMk (PresheafedSpace.IsOpenImmersion.isoOfRangeEq f.hom j.hom hrange)
  have he : e.hom ≫ j = f := by
    apply InducedCategory.hom_ext
    exact PresheafedSpace.IsOpenImmersion.lift_fac j.hom f.hom (le_of_eq hrange)
  haveI : PreservesFiniteLimits (RingedSpace.Hom.pullback j) :=
    restriction_preservesFiniteLimits B V
  haveI : PreservesFiniteLimits (RingedSpace.Hom.pullback e.hom) :=
    pullbackIso_preservesFiniteLimits e
  haveI : PreservesFiniteLimits
      (RingedSpace.Hom.pullback j ⋙ RingedSpace.Hom.pullback e.hom) :=
    comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso
    ((RingedSpace.Hom.pullbackCompIso e.hom j).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback he))

/-- Restriction between nested open subspaces is exact on module sheaves. -/
theorem OpenSubspace.Restriction.betweenIsExact
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    exactFunctor (openSubspaceModuleCategory X U) (openSubspaceModuleCategory X W)
      (moduleRestrictionBetweenOpens X h) := by
  refine ⟨between_preservesFiniteLimits X h, ?_⟩
  change PreservesFiniteColimits
    (SheafOfModules.pullback (RingedSpace.Hom.toRingCatSheafHom
      (restrictedMorphismBetweenOpens X h)))
  infer_instance

/-- Restriction between nested open subspaces, bundled with its exactness certificate. -/
noncomputable def OpenSubspace.Restriction.betweenExact
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    openSubspaceModuleCategory X U ⥤ₑ openSubspaceModuleCategory X W :=
  ⟨moduleRestrictionBetweenOpens X h, OpenSubspace.Restriction.betweenIsExact X h⟩

/-- The canonical isomorphism identifying direct restriction from `X` with iterated restriction
through an intermediate open. -/
@[stacks 08DP "composition isomorphism for restrictions to open subspaces"]
noncomputable def OpenSubspace.Restriction.compIso
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    moduleRestrictionToOpen X U ⋙ moduleRestrictionBetweenOpens X h ≅
      moduleRestrictionToOpen X W :=
  (RingedSpace.Hom.pullbackCompIso
      (restrictedMorphismBetweenOpens X h) (X.ofRestrict U.isOpenEmbedding)).symm ≪≫
    eqToIso (congrArg RingedSpace.Hom.pullback
      (InducedCategory.hom_ext
        (PresheafedSpace.IsOpenImmersion.lift_fac (X.ofRestrict U.isOpenEmbedding).hom
          (X.ofRestrict W.isOpenEmbedding).hom
          (fun _ ⟨w, hw⟩ ↦ ⟨⟨w.1, h w.2⟩, hw⟩))))

/-- Iterated restriction through nested opens `T ⊆ W ⊆ U` is canonically isomorphic to direct
restriction from `U` to `T`. -/
@[stacks 08DP "composition of restrictions between open subspaces"]
noncomputable def OpenSubspace.Restriction.betweenCompIso
    (X : RingedSpace.{u}) {T W U : Opens X.carrier}
    (hTW : T ≤ W) (hWU : W ≤ U) :
    moduleRestrictionBetweenOpens X hWU ⋙ moduleRestrictionBetweenOpens X hTW ≅
      moduleRestrictionBetweenOpens X (hTW.trans hWU) :=
  (RingedSpace.Hom.pullbackCompIso (restrictedMorphismBetweenOpens X hTW)
      (restrictedMorphismBetweenOpens X hWU)).symm ≪≫
    eqToIso (congrArg RingedSpace.Hom.pullback
      (InducedCategory.hom_ext
        (PresheafedSpace.IsOpenImmersion.lift_uniq (X.ofRestrict U.isOpenEmbedding).hom
          (X.ofRestrict T.isOpenEmbedding).hom
          (fun _ ⟨t, ht⟩ ↦ ⟨⟨t.1, (hTW.trans hWU) t.2⟩, ht⟩)
          ((restrictedMorphismBetweenOpens X hTW).hom ≫
            (restrictedMorphismBetweenOpens X hWU).hom)
          ((Category.assoc _ _ _).trans
            ((congrArg
                (fun k ↦ (restrictedMorphismBetweenOpens X hTW).hom ≫ k)
                (PresheafedSpace.IsOpenImmersion.lift_fac (X.ofRestrict U.isOpenEmbedding).hom
                  (X.ofRestrict W.isOpenEmbedding).hom
                  (fun _ ⟨w, hw⟩ ↦ ⟨⟨w.1, hWU w.2⟩, hw⟩))).trans
              (PresheafedSpace.IsOpenImmersion.lift_fac (X.ofRestrict W.isOpenEmbedding).hom
                (X.ofRestrict T.isOpenEmbedding).hom
                (fun _ ⟨t, ht⟩ ↦ ⟨⟨t.1, hTW t.2⟩, ht⟩)))))))

end AlgebraicGeometry.RingedSpace
