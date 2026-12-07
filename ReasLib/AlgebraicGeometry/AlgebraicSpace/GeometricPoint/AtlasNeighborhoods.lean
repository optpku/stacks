module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.SmallEtaleFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.AtlasLift
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Limits.FinallySmall
public import Mathlib.CategoryTheory.Adjunction.Basic
@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace AlgebraicGeometry.AlgebraicSpace.GeometricPoint
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The geometric point of the actual scheme atlas given by the native atlas lift. -/
def atlasSchemePoint (xbar : GeometricPoint X) :
    Scheme.GeometricPoint (SmallEtale.AtlasCharts.atlasOver X).left where
  toFieldValuedPoint := Scheme.FieldValuedPoint.of xbar.K (atlasLiftHom xbar).left
  isAlgClosed := xbar.isAlgClosed

/-- The proved native scheme-site point on the lifted atlas. -/
def atlasSchemeSitePoint (xbar : GeometricPoint X) :
    ((SmallEtale.AtlasCharts.atlasOver X).left.smallEtaleTopology).Point.{u} :=
  @Scheme.pointSmallEtale (SmallEtale.AtlasCharts.atlasOver X).left
    xbar.K xbar.field (@IsSepClosed.of_isAlgClosed xbar.K xbar.field xbar.isAlgClosed)
    (atlasLiftHom xbar).left

/-- Scheme neighbourhoods of the atlas point map to source scheme charts. -/
def atlasNeighborhoodChart (X : AlgebraicSpace S)
    (W : (SmallEtale.AtlasCharts.atlasOver X).left.Etale) : smallEtaleSite X :=
  smallEtaleSite.mk
    (ofOverMap (Over.homMk W.hom :
      Over.mk (W.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom) ⟶
        SmallEtale.AtlasCharts.atlasOver X) ≫ (SmallEtale.AtlasCharts.atlasObject X).hom) (by
      exact @smallEtaleSite.etale_precomp S X _ _ _ W.prop
        (SmallEtale.AtlasCharts.atlasObject X).hom (SmallEtale.AtlasCharts.atlasObject X).prop)

/-- The scheme lift supplies the actual point of its image chart. -/
def atlasNeighborhoodPoint (xbar : GeometricPoint X)
    (W : (SmallEtale.AtlasCharts.atlasOver X).left.Etale)
    (t : (atlasSchemeSitePoint xbar).fiber.obj W) :
    OverLift xbar (atlasNeighborhoodChart X W) :=
  OverLift.of (Over.homMk t.left (by
    change t.left ≫ (W.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom) = _
    have ht : t.left ≫ W.hom = (atlasLiftHom xbar).left := Over.w t
    rw [← Category.assoc, ht]
    exact Over.w (atlasLiftHom xbar))) (by
    change yoneda.map _ ≫ (yoneda.map _ ≫ _) = _
    rw [← Category.assoc, ← Functor.map_comp]
    have ht : (Over.homMk t.left (by
        change t.left ≫ (W.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom) = _
        have ht : t.left ≫ W.hom = (atlasLiftHom xbar).left := Over.w t
        rw [← Category.assoc, ht]
        exact Over.w (atlasLiftHom xbar)) :
        Over.mk xbar.structureHom ⟶
          Over.mk (W.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom)) ≫
        (Over.homMk W.hom : _ ⟶ SmallEtale.AtlasCharts.atlasOver X) =
        atlasLiftHom xbar := by
      apply Over.OverMorphism.ext
      exact Over.w t
    rw [ht]
    exact atlasLiftHom_fac xbar)

private theorem OverLift.ext {xbar : GeometricPoint X} {U : smallEtaleSite X}
    {l r : OverLift xbar U} (h : l.hom = r.hom) : l = r := by
  cases l
  cases r
  cases h
  rfl

/-- Forgetting the atlas structure sends native scheme neighbourhoods to space neighbourhoods. -/
def atlasNeighborhoodFunctor (xbar : GeometricPoint X) :
    (atlasSchemeSitePoint xbar).fiber.Elements ⥤ (toSmallEtalePoint_fiber xbar).Elements where
  obj W := ⟨atlasNeighborhoodChart X W.1, atlasNeighborhoodPoint xbar W.1 W.2⟩
  map {W V} a :=
    ⟨MorphismProperty.CostructuredArrow.homMk
      (Over.homMk a.val.left (by
        change a.val.left ≫ (V.1.hom ≫ _) = W.1.hom ≫ _
        simp only [← Category.assoc, MorphismProperty.Over.w a.val])) trivial (by
        change yoneda.map _ ≫ (yoneda.map _ ≫ _) = yoneda.map _ ≫ _
        rw [← Category.assoc, ← Functor.map_comp]
        congr 1
        apply congrArg yoneda.map
        apply Over.OverMorphism.ext
        exact MorphismProperty.Over.w a.val), by
      apply OverLift.ext
      apply Over.OverMorphism.ext
      change W.2.left ≫ a.val.left = V.2.left
      exact congrArg (fun t ↦ t.left) a.property⟩
  map_id := by
    intro W
    apply Subtype.ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    rfl
  map_comp := by
    intro W V Z a b
    apply Subtype.ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    apply Over.OverMorphism.ext
    rfl

/-- Representability of the scheme atlas follows from the supplied space diagonal. -/
theorem atlasRepresentable (X : AlgebraicSpace S) :
    yoneda.relativelyRepresentable
      ((SmallEtale.AtlasCharts.atlasObject X).hom :
        (ofOver (SmallEtale.AtlasCharts.atlasOver X)).functorOfPoints ⟶ X.functorOfPoints) :=
  Functor.relativelyRepresentable.of_diag X.representableDiagonal
    ((SmallEtale.AtlasCharts.atlasObject X).hom :
      (ofOver (SmallEtale.AtlasCharts.atlasOver X)).functorOfPoints ⟶ X.functorOfPoints)

/-- Pull a source scheme chart back to the given atlas, as a native scheme étale object. -/
def atlasRefinementChart (X : AlgebraicSpace S) (U : smallEtaleSite X) :
    (SmallEtale.AtlasCharts.atlasOver X).left.Etale :=
  MorphismProperty.Over.mk _
    ((atlasRepresentable X).fst' ((U.hom : (ofOver U.left).functorOfPoints ⟶ X.functorOfPoints))).left (by
      have hU : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf
          (U.hom : _ ⟶ X.functorOfPoints) := by
        simpa only [Category.id_comp] using
          U.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.left)
      exact hU.property _ _ _ ((atlasRepresentable X).isPullback' U.hom).flip)

/-- The universal pullback lift gives the point of the atlas refinement. -/
def atlasRefinementPoint (xbar : GeometricPoint X) (U : smallEtaleSite X)
    (l : OverLift xbar U) : (atlasSchemeSitePoint xbar).fiber.obj (atlasRefinementChart X U) :=
  Over.homMk
    ((atlasRepresentable X).lift (g := (U.hom : (ofOver U.left).functorOfPoints ⟶ X.functorOfPoints))
      (yoneda.map (atlasLiftHom xbar)) l.hom (by
        exact (atlasLiftHom_fac xbar).trans l.fac.symm)).left (by
    exact congrArg (fun f ↦ f.left)
      ((atlasRepresentable X).lift'_fst (atlasLiftHom xbar) l.hom
        ((atlasLiftHom_fac xbar).trans l.fac.symm)))

/-- Refinement to the atlas is the specified right adjoint on neighbourhood objects and maps. -/
def atlasRefinementFunctor (xbar : GeometricPoint X) :
    (toSmallEtalePoint_fiber xbar).Elements ⥤ (atlasSchemeSitePoint xbar).fiber.Elements where
  obj U := ⟨atlasRefinementChart X U.1, atlasRefinementPoint xbar U.1 U.2⟩
  map {U V} a :=
    ⟨MorphismProperty.Over.homMk
      ((atlasRepresentable X).lift (g := (V.1.hom : (ofOver V.1.left).functorOfPoints ⟶ X.functorOfPoints))
        ((atlasRepresentable X).fst ((U.1.hom : (ofOver U.1.left).functorOfPoints ⟶ X.functorOfPoints)))
        ((atlasRepresentable X).snd ((U.1.hom : (ofOver U.1.left).functorOfPoints ⟶ X.functorOfPoints)) ≫ a.val.left) (by
          rw [Functor.map_comp, Category.assoc]
          have hw : yoneda.map a.val.left ≫
              (V.1.hom : _ ⟶ X.functorOfPoints) = U.1.hom := a.val.w
          rw [hw]
          exact (atlasRepresentable X).w U.1.hom)).left (by
            change (((atlasRepresentable X).lift _ _ _) ≫
              (atlasRepresentable X).fst' V.1.hom).left =
                ((atlasRepresentable X).fst' U.1.hom).left
            apply congrArg (fun f : (atlasRepresentable X).pullback U.1.hom ⟶
              SmallEtale.AtlasCharts.atlasOver X ↦ f.left)
            apply yoneda.map_injective
            simp only [Functor.map_comp, Functor.relativelyRepresentable.map_fst',
              Functor.relativelyRepresentable.lift_fst]), by
      apply Over.OverMorphism.ext
      change (((atlasRepresentable X).lift _ _ _) ≫
        ((atlasRepresentable X).lift _ _ _)).left =
          ((atlasRepresentable X).lift _ _ _).left
      apply congrArg (fun f : Over.mk xbar.structureHom ⟶
        (atlasRepresentable X).pullback V.1.hom ↦ f.left)
      apply (atlasRepresentable X).hom_ext
      · simp only [Functor.map_comp, Category.assoc,
          Functor.relativelyRepresentable.lift_fst]
      · simp only [Category.assoc, Functor.relativelyRepresentable.lift_snd,
          Functor.relativelyRepresentable.lift_snd_assoc]
        have ha := congrArg OverLift.hom a.property
        exact ha⟩
  map_id := by
    intro U
    apply Subtype.ext
    apply MorphismProperty.Over.Hom.ext
    change ((atlasRepresentable X).lift _ _ _).left =
      Over.Hom.left (𝟙 ((atlasRepresentable X).pullback U.1.hom))
    apply congrArg (fun f : (atlasRepresentable X).pullback U.1.hom ⟶
      (atlasRepresentable X).pullback U.1.hom ↦ f.left)
    apply (atlasRepresentable X).hom_ext
    · simp
    · simp
  map_comp := by
    intro U V W a b
    apply Subtype.ext
    apply MorphismProperty.Over.Hom.ext
    change ((atlasRepresentable X).lift _ _ _).left =
      (((atlasRepresentable X).lift _ _ _) ≫ ((atlasRepresentable X).lift _ _ _)).left
    apply congrArg (fun f : (atlasRepresentable X).pullback U.1.hom ⟶
      (atlasRepresentable X).pullback W.1.hom ↦ f.left)
    apply (atlasRepresentable X).hom_ext
    · simp
    · simp

/-- The atlas-forgetting/pullback adjunction has explicit universal lifts in both directions. -/
def atlasNeighborhoodAdjunction (xbar : GeometricPoint X) :
    atlasNeighborhoodFunctor xbar ⊣ atlasRefinementFunctor xbar :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun W U ↦
        { toFun := fun a ↦
            ⟨MorphismProperty.Over.homMk
              ((atlasRepresentable X).lift (g := (U.1.hom : (ofOver U.1.left).functorOfPoints ⟶ X.functorOfPoints))
                (yoneda.map (Over.homMk W.1.hom :
                  Over.mk (W.1.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom) ⟶
                    SmallEtale.AtlasCharts.atlasOver X)) a.val.left (by
                  exact a.val.w.symm)).left (by
                    exact congrArg (fun f ↦ f.left)
                      ((atlasRepresentable X).lift'_fst _ a.val.left a.val.w.symm)), by
              apply Over.OverMorphism.ext
              change ((atlasNeighborhoodPoint xbar W.1 W.2).hom ≫
                ((atlasRepresentable X).lift _ _ _)).left =
                  ((atlasRepresentable X).lift _ _ _).left
              apply congrArg (fun f : Over.mk xbar.structureHom ⟶
                (atlasRepresentable X).pullback U.1.hom ↦ f.left)
              apply (atlasRepresentable X).hom_ext
              · simp only [Functor.map_comp, Category.assoc,
                  Functor.relativelyRepresentable.lift_fst]
                rw [← Functor.map_comp]
                congr 1
                apply Over.OverMorphism.ext
                exact Over.w W.2
              · simp only [Category.assoc, Functor.relativelyRepresentable.lift_snd]
                exact congrArg OverLift.hom a.property⟩
          invFun := fun a ↦
            ⟨MorphismProperty.CostructuredArrow.homMk
              (Over.homMk (a.val.left ≫
                ((atlasRepresentable X).snd ((U.1.hom : (ofOver U.1.left).functorOfPoints ⟶ X.functorOfPoints))).left) (by
                change (a.val.left ≫ ((atlasRepresentable X).snd U.1.hom).left) ≫
                  U.1.left.hom = W.1.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom
                have hw : a.val.left ≫ ((atlasRepresentable X).fst' U.1.hom).left = W.1.hom :=
                  MorphismProperty.Over.w a.val
                rw [Category.assoc, Over.w ((atlasRepresentable X).snd U.1.hom),
                  ← Over.w ((atlasRepresentable X).fst' U.1.hom),
                  ← Category.assoc, hw] <;> rfl))
              trivial (by
                have hb : a.val.left ≫ ((atlasRepresentable X).pullback U.1.hom).hom =
                    W.1.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom := by
                  have hw : a.val.left ≫ ((atlasRepresentable X).fst' U.1.hom).left = W.1.hom :=
                    MorphismProperty.Over.w a.val
                  rw [← Over.w ((atlasRepresentable X).fst' U.1.hom),
                    ← Category.assoc, hw] <;> rfl
                let b : Over.mk (W.1.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom) ⟶
                    (atlasRepresentable X).pullback U.1.hom := Over.homMk a.val.left hb
                change yoneda.map (b ≫ (atlasRepresentable X).snd U.1.hom) ≫ U.1.hom = _
                rw [Functor.map_comp, Category.assoc, ← (atlasRepresentable X).w,
                  ← (atlasRepresentable X).map_fst', ← Category.assoc, ← Functor.map_comp]
                congr 1
                apply congrArg yoneda.map
                apply Over.OverMorphism.ext
                exact MorphismProperty.Over.w a.val), by
                apply OverLift.ext
                apply Over.OverMorphism.ext
                change W.2.left ≫ (a.val.left ≫ ((atlasRepresentable X).snd U.1.hom).left) =
                  U.2.hom.left
                have ha : W.2.left ≫ a.val.left = (atlasRefinementPoint xbar U.1 U.2).left :=
                  congrArg (fun t ↦ t.left) a.property
                rw [← Category.assoc, ha]
                exact congrArg (fun f : Over.mk xbar.structureHom ⟶ U.1.left ↦ f.left)
                  ((atlasRepresentable X).lift_snd (yoneda.map (atlasLiftHom xbar)) U.2.hom
                    ((atlasLiftHom_fac xbar).trans U.2.fac.symm))⟩
          left_inv := by
            intro a
            apply Subtype.ext
            apply MorphismProperty.CostructuredArrow.Hom.ext
            apply Over.OverMorphism.ext
            exact congrArg (fun f ↦ f.left) ((atlasRepresentable X).lift_snd _ _ _)
          right_inv := by
            intro a
            apply Subtype.ext
            apply MorphismProperty.Over.Hom.ext
            have hb : a.val.left ≫ ((atlasRepresentable X).pullback U.1.hom).hom =
                W.1.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom := by
              have hw : a.val.left ≫ ((atlasRepresentable X).fst' U.1.hom).left = W.1.hom :=
                MorphismProperty.Over.w a.val
              rw [← Over.w ((atlasRepresentable X).fst' U.1.hom),
                ← Category.assoc, hw] <;> rfl
            let b : Over.mk (W.1.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom) ⟶
                (atlasRepresentable X).pullback U.1.hom := Over.homMk a.val.left hb
            change ((atlasRepresentable X).lift _ _ _).left = b.left
            apply congrArg (fun f : Over.mk (W.1.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom) ⟶
              (atlasRepresentable X).pullback U.1.hom ↦ f.left)
            apply (atlasRepresentable X).hom_ext
            · rw [Functor.relativelyRepresentable.lift_fst,
                ← (atlasRepresentable X).map_fst', ← Functor.map_comp]
              congr 1
              apply Over.OverMorphism.ext
              exact (MorphismProperty.Over.w a.val).symm
            · exact (atlasRepresentable X).lift_snd _ _ _ }
      homEquiv_naturality_left_symm := by
        intro W' W U a b
        apply Subtype.ext
        apply MorphismProperty.CostructuredArrow.Hom.ext
        apply Over.OverMorphism.ext
        exact Category.assoc _ _ _
      homEquiv_naturality_right := by
        intro W U V a b
        apply Subtype.ext
        apply MorphismProperty.Over.Hom.ext
        change ((atlasRepresentable X).lift _ _ _).left =
          (((atlasRepresentable X).lift _ _ _) ≫
            ((atlasRepresentable X).lift _ _ _)).left
        apply congrArg (fun f : Over.mk (W.1.hom ≫ (SmallEtale.AtlasCharts.atlasOver X).hom) ⟶
          (atlasRepresentable X).pullback V.1.hom ↦ f.left)
        apply (atlasRepresentable X).hom_ext
        · simp [Functor.map_comp, Category.assoc]
        · simp [Category.assoc] }

/-- The actual small source is the native initial model of the scheme-point neighbourhoods. -/
def fromAtlasInitialModel (xbar : GeometricPoint X) :
    InitialModel.{u} (atlasSchemeSitePoint xbar).fiber.Elements ⥤
      (toSmallEtalePoint_fiber xbar).Elements :=
  fromInitialModel.{u} _ ⋙ atlasNeighborhoodFunctor xbar

/-- The functor from the initial model of atlas neighbourhoods to space neighbourhoods
is initial. -/
theorem fromAtlasInitialModel_initial (xbar : GeometricPoint X) :
    (fromAtlasInitialModel xbar).Initial := by
  unfold fromAtlasInitialModel
  exact @Functor.initial_comp _ _ _ _ _ _
    (fromInitialModel.{u} _) (atlasNeighborhoodFunctor xbar) inferInstance
    (Functor.initial_of_adjunction (atlasNeighborhoodAdjunction xbar))

/-- An actual native small model, with a concrete atlas neighbourhood functor, computes stalks. -/
theorem smallEtaleFiber_initiallySmall (xbar : GeometricPoint X) :
    InitiallySmall.{u} (toSmallEtalePoint_fiber xbar).Elements :=
  @InitiallySmall.mk' _ _ _ _ (fromAtlasInitialModel xbar)
    (fromAtlasInitialModel_initial xbar)

end AlgebraicGeometry.AlgebraicSpace.GeometricPoint
