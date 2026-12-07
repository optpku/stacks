module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.TopologicalInvariance
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ThickeningSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.ThickeningConstruction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.Characterization

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits Opposite OverPresheafAux

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ThickeningConstruction

/-- Postcomposition with the identity leaves every fixed relative section unchanged. -/
@[simp]
theorem sectionMap_id {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsClosedImmersion i] (U : spacesEtaleSite X) :
    sectionMap i (𝟙 U) = 𝟙 _ := by
  ext T s
  change (ThickeningSections.Small.sectionsEquiv i U T.unop).symm
    (ThickeningSections.Small.sectionsEquiv i U T.unop s ≫ 𝟙 _) = s
  rw [Category.comp_id, Equiv.symm_apply_apply]

/-- Composition of arrows acts by composition on the same section carriers. -/
theorem sectionMap_comp {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsClosedImmersion i] {U V W : spacesEtaleSite X}
    (f : U ⟶ V) (g : V ⟶ W) :
    sectionMap i (f ≫ g) = sectionMap i f ≫ sectionMap i g := by
  ext T s
  change (ThickeningSections.Small.sectionsEquiv i W T.unop).symm
      (ThickeningSections.Small.sectionsEquiv i U T.unop s ≫
        Over.homMk (f.left ≫ g.left) _) =
    (ThickeningSections.Small.sectionsEquiv i W T.unop).symm
      (ThickeningSections.Small.sectionsEquiv i V T.unop
        ((ThickeningSections.Small.sectionsEquiv i V T.unop).symm
          (ThickeningSections.Small.sectionsEquiv i U T.unop s ≫
            Over.homMk f.left f.w)) ≫ Over.homMk g.left g.w)
  rw [Equiv.apply_symm_apply]
  congr 1

@[simp]
theorem map_id {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    map i (𝟙 U) = 𝟙 (space i U) := by
  change OverPresheafAux.yonedaCollectionPresheafMap₁ (sectionMap i (𝟙 U)) = _
  rw [sectionMap_id]
  ext T s
  exact congrFun OverPresheafAux.YonedaCollection.map₁_id s

theorem map_comp {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] {U V W : spacesEtaleSite X}
    (f : U ⟶ V) (g : V ⟶ W) :
    map i (f ≫ g) = map i f ≫ map i g := by
  change OverPresheafAux.yonedaCollectionPresheafMap₁ (sectionMap i (f ≫ g)) = _
  rw [sectionMap_comp]
  ext T s
  exact congrFun (OverPresheafAux.YonedaCollection.map₁_comp
    (sectionMap i f) (sectionMap i g)) s

/-- Evaluate a closed-fibre section on the test scheme itself. The test has a
point in `X`, so `liftPoint` supplies its specified map into the closed fibre. -/
def fromClosedFiberApp {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) (T : Over S)
    (z : (pullback (hom i U) i).functorOfPoints.obj (op T)) :
    U.left.functorOfPoints.obj (op T) := by
  let a : ofOver T ⟶ pullback (hom i U) i := yonedaEquiv.symm z
  let p : YonedaCollection (ThickeningSections.Small.presheaf i U) T :=
    yonedaEquiv (a ≫ pullback.fst (hom i U) i)
  let x : ofOver T ⟶ X := a ≫ pullback.snd (hom i U) i
  have hp : (p.fst : ofOver T ⟶ Y) = x ≫ i := by
    apply (yonedaEquiv (X := T) (F := Y.functorOfPoints)).injective
    change (hom i U).app (op T) (yonedaEquiv (a ≫ pullback.fst (hom i U) i)) =
      yonedaEquiv (x ≫ i)
    rw [← yonedaEquiv_comp]
    have w : (a ≫ pullback.fst (hom i U) i) ≫ hom i U = x ≫ i :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun k ↦ a ≫ k) (pullback.condition (f := hom i U) (g := i))).trans
          (Category.assoc _ _ _).symm)
    exact congrArg (fun f : ofOver T ⟶ Y ↦ yonedaEquiv f) w
  let t : ThickeningSections.Small.Test Y := CostructuredArrow.mk p.fst
  -- Evaluate the section on the explicitly constructed point of the fixed
  -- closed fibre.  Keeping this formula here avoids selecting a
  -- representability witness for the fibre.
  let j : ofOver T ⟶ ThickeningSections.Small.fiber i t :=
    pullback.lift (𝟙 (ofOver T)) x (by
      change 𝟙 (ofOver T) ≫ (t.hom : ofOver T ⟶ Y) = x ≫ i
      exact (Category.id_comp _).trans (by simpa [t] using hp))
  exact U.left.functorOfPoints.map
    (ThickeningSections.Small.liftPoint i t
      (yonedaEquiv j)).op p.snd.val

/-- Naturality for the explicit evaluation map from the closed fibre. -/
theorem fromClosedFiberApp_naturality {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X)
    {T T' : Over S} (f : T' ⟶ T)
    (z : (pullback (hom i U) i).functorOfPoints.obj (op T)) :
    U.left.functorOfPoints.map f.op (fromClosedFiberApp i U T z) =
      fromClosedFiberApp i U T' ((pullback (hom i U) i).functorOfPoints.map f.op z) := by
  sorry

/-- The inverse closed-fibre map uses the evaluation formula above. -/
def fromClosedFiber {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    pullback (hom i U) i ⟶ U.left where
  app T := TypeCat.ofHom (fromClosedFiberApp i U T.unop)
  naturality {T T'} f := by
    ext z
    exact (fromClosedFiberApp_naturality i U f.unop z).symm

/-- Both inverse laws concern the two specified closed-fibre maps. -/
theorem explicitClosedFiber_inverse_laws {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    toClosedFiber i U ≫ fromClosedFiber i U = 𝟙 U.left ∧
      fromClosedFiber i U ≫ toClosedFiber i U = 𝟙 (pullback (hom i U) i) := by
  sorry

/-- Closed-fibre comparison with explicit maps in both directions. -/
def explicitClosedFiberIso {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (i : X ⟶ Y) [IsThickening i] (U : spacesEtaleSite X) :
    U.left ≅ pullback (hom i U) i where
  hom := toClosedFiber i U
  inv := fromClosedFiber i U
  hom_inv_id := (explicitClosedFiber_inverse_laws i U).1
  inv_hom_id := (explicitClosedFiber_inverse_laws i U).2

end ThickeningConstruction

/-- The actual lift functor along a thickening. Objects are the fixed relative-section
spaces, and arrows are postcomposition on those sections. -/
def spacesEtaleThickeningLift
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i] :
    spacesEtaleSite X ⥤ spacesEtaleSite X' where
  obj U := MorphismProperty.Over.mk ⊤ (ThickeningConstruction.hom i U)
    (ThickeningConstruction.hom_etale i U)
  map f := MorphismProperty.Over.homMk (ThickeningConstruction.map i f)
    (ThickeningConstruction.map_hom i f)
  map_id U := by
    apply MorphismProperty.Over.Hom.ext
    exact ThickeningConstruction.map_id i U
  map_comp f g := by
    apply MorphismProperty.Over.Hom.ext
    exact ThickeningConstruction.map_comp i f g

@[simp]
theorem spacesEtaleThickeningLift_obj_left
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (U : spacesEtaleSite X) :
    ((spacesEtaleThickeningLift i).obj U).left = ThickeningConstruction.space i U := rfl

@[simp]
theorem spacesEtaleThickeningLift_obj_hom
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (U : spacesEtaleSite X) :
    ((spacesEtaleThickeningLift i).obj U).hom = ThickeningConstruction.hom i U := rfl

@[simp]
theorem spacesEtaleThickeningLift_map_left
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    {U V : spacesEtaleSite X} (f : U ⟶ V) :
    ((spacesEtaleThickeningLift i).map f).left = ThickeningConstruction.map i f := rfl

@[simp]
theorem spacesEtaleThickeningLift_map_id
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (U : spacesEtaleSite X) :
    (spacesEtaleThickeningLift i).map (𝟙 U) = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  exact ThickeningConstruction.map_id i U

theorem spacesEtaleThickeningLift_map_comp
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    {U V W : spacesEtaleSite X} (f : U ⟶ V) (g : V ⟶ W) :
    (spacesEtaleThickeningLift i).map (f ≫ g) =
      (spacesEtaleThickeningLift i).map f ≫ (spacesEtaleThickeningLift i).map g := by
  apply MorphismProperty.Over.Hom.ext
  exact ThickeningConstruction.map_comp i f g

/-- Reduction of the actual lift recovers the original étale object by the
specified closed-fibre maps, naturally in that object. -/
def spacesEtaleThickeningLift_reduction
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i] :
    𝟭 (spacesEtaleSite X) ≅ spacesEtaleThickeningLift i ⋙ spacesEtalePullback i :=
  NatIso.ofComponents
    (fun U ↦ MorphismProperty.Over.isoMk (ThickeningConstruction.explicitClosedFiberIso i U)
      (pullback.lift_snd _ _ _))
    (fun {U V} f ↦ by
      apply MorphismProperty.Over.Hom.ext
      change f.left ≫ ThickeningConstruction.toClosedFiber i V =
        ThickeningConstruction.toClosedFiber i U ≫
          pullback.lift
            (pullback.fst (ThickeningConstruction.hom i U) i ≫ ThickeningConstruction.map i f)
            (pullback.snd (ThickeningConstruction.hom i U) i) _
      apply pullback.hom_ext
      · simp only [Category.assoc, ThickeningConstruction.toClosedFiber,
          pullback.lift_fst, pullback.lift_fst_assoc]
        exact (ThickeningConstruction.immersion_naturality i f).symm
      · simp only [Category.assoc, ThickeningConstruction.toClosedFiber,
          pullback.lift_snd]
        exact f.w)

/-- For a thickening `i : X ⟶ X'` of algebraic spaces, base change along `i`
induces an equivalence from the spaces-étale site of `X'` to the spaces-étale
site of `X`. -/
instance spacesEtalePullback_isEquivalence_of_isThickening
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i] :
    (spacesEtalePullback i).IsEquivalence where
  faithful := spacesEtalePullback_faithful_of_surjective i
  full := spacesEtalePullback_full i
  essSurj := ⟨fun U ↦ ⟨(spacesEtaleThickeningLift i).obj U,
    ⟨(spacesEtaleThickeningLift_reduction i).symm.app U⟩⟩⟩

/-- For a thickening `i : X ⟶ X'` of algebraic spaces, base change along `i`
induces an equivalence from the small étale site of `X'` to the small étale
site of `X`. -/
instance smallEtalePullback.isEquivalence_of_isThickening
    {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X') [IsThickening i]
    (hf : yoneda.relativelyRepresentable i := IsIntegralHom.relativelyRepresentable i) :
    (smallEtalePullback i hf).IsEquivalence := smallEtalePullback.isEquivalence i

end AlgebraicGeometry.AlgebraicSpace
