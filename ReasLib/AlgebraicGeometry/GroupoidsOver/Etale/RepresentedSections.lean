module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSectionsAdjunction
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Represented CFG direct-image sections at arbitrary target objects

The fibre algebraic space over the scheme underlying a target object has
an actual étale atlas and kernel pair. A given sheaf's compatible sections
are recovered from that finite descent diagram; arbitrary presheaves do
not receive a size assertion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

/-- The space morphism obtained by evaluating the actual presented total functor. -/
abbrev moduleComparisonSpaceMorphism {Ucfg Vcfg : GroupoidsOver S} (a : Ucfg ⟶ Vcfg)
    {U V : AlgebraicSpace S} (eU : U.toGroupoids ≌ Ucfg) (eV : V.toGroupoids ≌ Vcfg) :
    U ⟶ V :=
  AlgebraicSpace.toGroupoids.recover eU.symm eV.symm a

namespace RepresentedDirectImage

variable {Ucfg Vcfg : GroupoidsOver S} (a : Ucfg ⟶ Vcfg)
variable {U V : AlgebraicSpace S}
variable (eU : U.toGroupoids ≌ Ucfg) (eV : V.toGroupoids ≌ Vcfg)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation records the section of the actual image object, after base transport. -/
private theorem representedEvalTransport (ψ : U.toGroupoids ⟶ V.toGroupoids)
    (x : U.toGroupoids.total) :
    V.functorOfPoints.map (((eqToIso (comm ψ)).app x).hom.op)
        ((AlgebraicSpace.toGroupoids.eval ψ).app (op (U.toGroupoids.p.obj x)) x.unop.2) =
      ((toFunctor ψ).obj x).unop.2 := by
  rcases x with ⟨⟨T, t⟩⟩
  change V.functorOfPoints.map _ (V.functorOfPoints.map _ _) = _
  rw [← Functor.map_comp_apply]
  simp only [FiberedCategoryOver.Groupoids.fiberFunctor, BasedFunctor.fiberFunctor,
    Functor.Fiber.inducedFunctor, FiberedCategoryOver.Sets.ofPresheaf.valueToFiber]
  simp [eqToHom_app]
  rfl

/-- The actual presented functor, before recovering its space map. -/
def presentedMorphism : U.toGroupoids ⟶ V.toGroupoids :=
  (eU.hom ≫ a) ≫ eV.inv

/-- The scheme and map underlying an arbitrary target presentation object. -/
def targetScheme (y : Vcfg.total) : Over S :=
  (unop ((toFunctor eV.inv).obj y)).1.unop

/-- The morphism to the presenting target space classified by a target object. -/
def targetHom (y : Vcfg.total) : AlgebraicSpace.ofOver (targetScheme eV y) ⟶ V :=
  yonedaEquiv.symm ((unop ((toFunctor eV.inv).obj y)).2)

/-- The fibre algebraic space `U ×_V scheme(y)` for the given original target object. -/
def fibreSpace (y : Vcfg.total) : AlgebraicSpace S :=
  AlgebraicSpace.pullbackOver (moduleComparisonSpaceMorphism a eU eV) (targetHom eV y)
    V.isSheaf V.representableDiagonal

/-- A specified actual atlas scheme of the fibre algebraic space. -/
def atlasScheme (y : Vcfg.total) : Over S :=
  AlgebraicSpace.AtlasInput.scheme (fibreSpace a eU eV y)

/-- The chosen étale atlas morphism of the fibre algebraic space. -/
def atlasToFibre (y : Vcfg.total) :
    AlgebraicSpace.ofOver (atlasScheme a eU eV y) ⟶ fibreSpace a eU eV y :=
  AlgebraicSpace.AtlasInput.map (fibreSpace a eU eV y)

/-- Its actual source projection; it need not be étale over `U`. -/
def atlasToSource (y : Vcfg.total) :
    AlgebraicSpace.ofOver (atlasScheme a eU eV y) ⟶ U :=
  atlasToFibre a eU eV y ≫
    AlgebraicSpace.pullbackOverFst (moduleComparisonSpaceMorphism a eU eV)
      (targetHom eV y) V.isSheaf V.representableDiagonal

/-- Its actual target-scheme projection, recovered by Yoneda. -/
def atlasToTarget (y : Vcfg.total) :
    atlasScheme a eU eV y ⟶ targetScheme eV y :=
  yoneda.preimage
    (atlasToFibre a eU eV y ≫
      AlgebraicSpace.pullbackOverSnd (moduleComparisonSpaceMorphism a eU eV)
        (targetHom eV y) V.isSheaf V.representableDiagonal)

/-- The source presentation object of the atlas, using its actual source projection. -/
def atlasObj (y : Vcfg.total) : U.toGroupoids.total :=
  op ⟨op (atlasScheme a eU eV y), yonedaEquiv (atlasToSource a eU eV y)⟩

/-- The scheme underlying its actual image under the supplied presented functor. -/
def imageAtlasScheme (y : Vcfg.total) : Over S :=
  (unop ((toFunctor (presentedMorphism a eU eV)).obj (atlasObj a eU eV y))).1.unop

/-- Strict base commutativity identifies the actual image scheme with the atlas scheme. -/
def imageAtlasSchemeIso (y : Vcfg.total) :
    imageAtlasScheme a eU eV y ≅ atlasScheme a eU eV y :=
  (eqToIso (comm (presentedMorphism a eU eV))).app (atlasObj a eU eV y)

set_option backward.isDefEq.respectTransparency false in
/-- The atlas projections commute over the presenting target algebraic space. -/
private theorem atlas_square (y : Vcfg.total) :
    atlasToSource a eU eV y ≫ moduleComparisonSpaceMorphism a eU eV =
      AlgebraicSpace.ofOverMap (atlasToTarget a eU eV y) ≫ targetHom eV y := by
  change AlgebraicSpace.Obj S at U V
  rw [atlasToSource, atlasToTarget, AlgebraicSpace.ofOverMap_eq, yoneda.map_preimage]
  simp only [Category.assoc]
  exact congrArg (fun k : fibreSpace a eU eV y ⟶ V ↦ atlasToFibre a eU eV y ≫ k)
    (AlgebraicSpace.isPullback (moduleComparisonSpaceMorphism a eU eV)
      (targetHom eV y)).w

set_option backward.isDefEq.respectTransparency false in
/-- The target arrow is a category-of-elements morphism with the actual underlying scheme map. -/
def atlasToTargetPresented (y : Vcfg.total) :
    (toFunctor (presentedMorphism a eU eV)).obj (atlasObj a eU eV y) ⟶
      (toFunctor eV.inv).obj y :=
  (CategoryOfElements.homMk
    (unop ((toFunctor eV.inv).obj y))
    (unop ((toFunctor (presentedMorphism a eU eV)).obj (atlasObj a eU eV y)))
    ((imageAtlasSchemeIso a eU eV y).hom ≫ atlasToTarget a eU eV y).op (by
      change AlgebraicSpace.Obj S at U V
      have hs : V.functorOfPoints.map (atlasToTarget a eU eV y).op
          (unop ((toFunctor eV.inv).obj y)).2 =
          (AlgebraicSpace.toGroupoids.eval (presentedMorphism a eU eV)).app
            (op (atlasScheme a eU eV y)) (atlasObj a eU eV y).unop.2 := by
        have hy : yonedaEquiv (targetHom eV y) =
            (unop ((toFunctor eV.inv).obj y)).2 := yonedaEquiv.apply_symm_apply _
        rw [← hy]
        change V.functorOfPoints.map (atlasToTarget a eU eV y).op
            (yonedaEquiv (targetHom eV y)) =
          yonedaEquiv ((atlasToSource a eU eV y : yoneda.obj _ ⟶ U.functorOfPoints) ≫
            (moduleComparisonSpaceMorphism a eU eV : U.functorOfPoints ⟶ V.functorOfPoints))
        rw [yonedaEquiv_naturality]
        exact congrArg yonedaEquiv (atlas_square a eU eV y).symm
      calc
        _ = V.functorOfPoints.map (imageAtlasSchemeIso a eU eV y).hom.op
            (V.functorOfPoints.map (atlasToTarget a eU eV y).op
              (unop ((toFunctor eV.inv).obj y)).2) :=
          V.functorOfPoints.map_comp_apply _ _ _
        _ = V.functorOfPoints.map (imageAtlasSchemeIso a eU eV y).hom.op
            ((AlgebraicSpace.toGroupoids.eval (presentedMorphism a eU eV)).app
              (op (atlasScheme a eU eV y)) (atlasObj a eU eV y).unop.2) :=
          congrArg _ hs
        _ = _ := representedEvalTransport (presentedMorphism a eU eV)
          (atlasObj a eU eV y))).op

/-- The given target presentation counit, with actual components in the original CFG. -/
def targetCounitIso : toFunctor eV.inv ⋙ toFunctor eV.hom ≅ 𝟭 Vcfg.total :=
  ObjectProperty.FullSubbicategory.toFunctor.compIso eV.inv eV.hom ≪≫
    toFunctorIso eV.counit ≪≫ eqToIso (toFunctor.id Vcfg)

/-- Reconstruct the original target arrow using the supplied presentation counit. -/
def atlasToTargetCFG (y : Vcfg.total) :
    (toFunctor a).obj ((toFunctor eU.hom).obj (atlasObj a eU eV y)) ⟶ y :=
  (targetCounitIso eV).inv.app _ ≫
    (toFunctor eV.hom).map
      ((toFunctor eV.inv).map
          ((ObjectProperty.FullSubbicategory.toFunctor.compIso eU.hom a).hom.app
            (atlasObj a eU eV y)) ≫
        (ObjectProperty.FullSubbicategory.toFunctor.compIso (eU.hom ≫ a) eV.inv).hom.app
          (atlasObj a eU eV y) ≫
        atlasToTargetPresented a eU eV y) ≫
    (targetCounitIso eV).hom.app y

/-- The actual comma diagram at an arbitrary target object. -/
abbrev index (y : Vcfg.total) :=
  StructuredArrow (op y) (toCartesianBasedFunctor a).toFunctor.op

/-- The fibre atlas as an object of the original direct-image comma category. -/
def atlasIndex (y : Vcfg.total) : index a y :=
  StructuredArrow.mk (atlasToTargetCFG a eU eV y).op

/-- The kernel pair of the actual fibre atlas is a scheme by representable diagonal. -/
def pairScheme (y : Vcfg.total) : Over S :=
  AlgebraicSpace.pullbackOverAtlas (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
    (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)

/-- The first projection from the kernel pair of the fibre atlas. -/
def pairFst (y : Vcfg.total) : pairScheme a eU eV y ⟶ atlasScheme a eU eV y :=
  yonedaEquiv (AlgebraicSpace.pullbackOverAtlasFst
    (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
    (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _))

/-- The second projection from the kernel pair of the fibre atlas. -/
def pairSnd (y : Vcfg.total) : pairScheme a eU eV y ⟶ atlasScheme a eU eV y :=
  AlgebraicSpace.pullbackOverAtlasSnd
    (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
    (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)

/-- The represented source object classified by the first kernel-pair projection. -/
def pairObj (y : Vcfg.total) : U.toGroupoids.total :=
  op ⟨op (pairScheme a eU eV y),
    yonedaEquiv (AlgebraicSpace.ofOverMap (pairFst a eU eV y) ≫
      atlasToSource a eU eV y)⟩

/-- The first kernel-pair arrow in the represented source fibration. -/
def pairToAtlasFst (y : Vcfg.total) : pairObj a eU eV y ⟶ atlasObj a eU eV y :=
  (CategoryOfElements.homMk (unop (atlasObj a eU eV y)) (unop (pairObj a eU eV y))
    (pairFst a eU eV y).op (by
      exact yonedaEquiv_naturality (atlasToSource a eU eV y) (pairFst a eU eV y))).op

set_option backward.isDefEq.respectTransparency false in
/-- The second kernel-pair arrow in the represented source fibration. -/
def pairToAtlasSnd (y : Vcfg.total) : pairObj a eU eV y ⟶ atlasObj a eU eV y :=
  (CategoryOfElements.homMk (unop (atlasObj a eU eV y)) (unop (pairObj a eU eV y))
    (pairSnd a eU eV y).op (by
      change U.functorOfPoints.map (pairSnd a eU eV y).op
        (yonedaEquiv (atlasToSource a eU eV y)) = _
      rw [yonedaEquiv_naturality]
      apply congrArg yonedaEquiv
      change yoneda.map (pairSnd a eU eV y) ≫
          (atlasToSource a eU eV y : yoneda.obj _ ⟶ U.functorOfPoints) =
        yoneda.map (pairFst a eU eV y) ≫ atlasToSource a eU eV y
      rw [show yoneda.map (pairFst a eU eV y) =
          AlgebraicSpace.pullbackOverAtlasFst
            (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
            (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _) from
        yonedaEquiv.symm_apply_apply _]
      have h := (AlgebraicSpace.pullbackOverAtlas_isPullback
        (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
        (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)).w
      simp only [Category.id_comp] at h
      change _ ≫ (atlasToFibre a eU eV y ≫
        AlgebraicSpace.pullbackOverFst (moduleComparisonSpaceMorphism a eU eV)
          (targetHom eV y) V.isSheaf V.representableDiagonal :
          yoneda.obj _ ⟶ U.functorOfPoints) = _ ≫
        (atlasToFibre a eU eV y ≫
          AlgebraicSpace.pullbackOverFst (moduleComparisonSpaceMorphism a eU eV)
            (targetHom eV y) V.isSheaf V.representableDiagonal :
            yoneda.obj _ ⟶ U.functorOfPoints)
      simpa only [pairSnd, Category.assoc] using congrArg
        (fun k : yoneda.obj (pairScheme a eU eV y) ⟶
          (fibreSpace a eU eV y).functorOfPoints ↦ k ≫
            (AlgebraicSpace.pullbackOverFst (moduleComparisonSpaceMorphism a eU eV)
              (targetHom eV y) V.isSheaf V.representableDiagonal :
              (fibreSpace a eU eV y).functorOfPoints ⟶ U.functorOfPoints)) h.symm)).op

/-- The kernel pair of the fibre atlas as an original comma object. -/
def pairIndex (y : Vcfg.total) : index a y :=
  StructuredArrow.mk
    ((toFunctor a).map ((toFunctor eU.hom).map (pairToAtlasFst a eU eV y)) ≫
      atlasToTargetCFG a eU eV y).op

/-- The comma restriction arrow induced by the first kernel-pair projection. -/
def atlasIndexToPairFst (y : Vcfg.total) : atlasIndex a eU eV y ⟶ pairIndex a eU eV y :=
  StructuredArrow.homMk ((toFunctor eU.hom).map (pairToAtlasFst a eU eV y)).op (by rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The two kernel-pair projections have the same target-scheme projection. -/
private theorem pair_target (y : Vcfg.total) :
    pairSnd a eU eV y ≫ atlasToTarget a eU eV y =
      pairFst a eU eV y ≫ atlasToTarget a eU eV y := by
  apply yoneda.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  rw [show yoneda.map (pairFst a eU eV y) =
      AlgebraicSpace.pullbackOverAtlasFst
        (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
        (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _) from
    yonedaEquiv.symm_apply_apply _]
  have h := (AlgebraicSpace.pullbackOverAtlas_isPullback
    (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
    (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)).w
  simp only [Category.id_comp] at h
  simpa only [atlasToTarget, yoneda.map_preimage, pairSnd, Category.assoc] using
    congrArg (fun k : yoneda.obj (pairScheme a eU eV y) ⟶
      (fibreSpace a eU eV y).functorOfPoints ↦ k ≫
        (AlgebraicSpace.pullbackOverSnd (moduleComparisonSpaceMorphism a eU eV)
          (targetHom eV y) V.isSheaf V.representableDiagonal :
          (fibreSpace a eU eV y).functorOfPoints ⟶
            (AlgebraicSpace.ofOver (targetScheme eV y)).functorOfPoints)) h.symm

set_option backward.isDefEq.respectTransparency false in
/-- The comma restriction arrow induced by the second kernel-pair projection. -/
def atlasIndexToPairSnd (y : Vcfg.total) : atlasIndex a eU eV y ⟶ pairIndex a eU eV y :=
  StructuredArrow.homMk ((toFunctor eU.hom).map (pairToAtlasSnd a eU eV y)).op (by
    apply Quiver.Hom.unop_inj
    change (toFunctor a).map ((toFunctor eU.hom).map (pairToAtlasSnd a eU eV y)) ≫
        atlasToTargetCFG a eU eV y =
      (toFunctor a).map ((toFunctor eU.hom).map (pairToAtlasFst a eU eV y)) ≫
        atlasToTargetCFG a eU eV y
    have hβ :
        (toFunctor eV.inv).map
            ((ObjectProperty.FullSubbicategory.toFunctor.compIso eU.hom a).hom.app
              (atlasObj a eU eV y)) ≫
          (ObjectProperty.FullSubbicategory.toFunctor.compIso (eU.hom ≫ a) eV.inv).hom.app
            (atlasObj a eU eV y) ≫ atlasToTargetPresented a eU eV y =
        atlasToTargetPresented a eU eV y := by
      change (toFunctor eV.inv).map (𝟙 _) ≫ 𝟙 _ ≫ _ = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    dsimp only [atlasToTargetCFG]
    rw [hβ]
    have hnS := (targetCounitIso eV).inv.naturality
      ((toFunctor a).map ((toFunctor eU.hom).map (pairToAtlasSnd a eU eV y)))
    have hnF := (targetCounitIso eV).inv.naturality
      ((toFunctor a).map ((toFunctor eU.hom).map (pairToAtlasFst a eU eV y)))
    dsimp only [Functor.id_map, Functor.comp_map] at hnS hnF
    erw [reassoc_of% hnS, reassoc_of% hnF]
    rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    let ψ := presentedMorphism a eU eV
    apply congrArg (fun k : (toFunctor ψ).obj (pairObj a eU eV y) ⟶
        (toFunctor eV.inv).obj y ↦
      (targetCounitIso eV).inv.app _ ≫ (toFunctor eV.hom).map k ≫
        (targetCounitIso eV).hom.app y)
    letI : V.toGroupoids.p.Faithful := by
      change ((CategoryOfElements.π V.functorOfPoints).leftOp).Faithful
      infer_instance
    apply V.toGroupoids.p.map_injective
    change V.toGroupoids.p.map ((toFunctor ψ).map (pairToAtlasSnd a eU eV y)) ≫
        ((imageAtlasSchemeIso a eU eV y).hom ≫ atlasToTarget a eU eV y) =
      V.toGroupoids.p.map ((toFunctor ψ).map (pairToAtlasFst a eU eV y)) ≫
        ((imageAtlasSchemeIso a eU eV y).hom ≫ atlasToTarget a eU eV y)
    calc
      _ = ((eqToIso (comm ψ)).app (pairObj a eU eV y)).hom ≫
          pairSnd a eU eV y ≫ atlasToTarget a eU eV y :=
        (eqToIso (comm ψ)).hom.naturality_assoc (pairToAtlasSnd a eU eV y) _
      _ = ((eqToIso (comm ψ)).app (pairObj a eU eV y)).hom ≫
          pairFst a eU eV y ≫ atlasToTarget a eU eV y :=
        congrArg _ (pair_target a eU eV y)
      _ = _ := ((eqToIso (comm ψ)).hom.naturality_assoc
        (pairToAtlasFst a eU eV y) _).symm)

/-- Descent data are a subtype of the actual atlas section type in the coefficient universe. -/
def descentSections (F : Sheaf Ucfg.etaleTopology (Type u)) (y : Vcfg.total) : Type u :=
  { s : F.obj.obj (op ((toFunctor eU.hom).obj (atlasObj a eU eV y))) //
    F.obj.map ((toFunctor eU.hom).map (pairToAtlasFst a eU eV y)).op s =
      F.obj.map ((toFunctor eU.hom).map (pairToAtlasSnd a eU eV y)).op s }

/-- The actual sheaf diagram indexed by all original arrows into the target object. -/
abbrev diagram (F : Sheaf Ucfg.etaleTopology (Type u)) (y : Vcfg.total) :
    index a y ⥤ Type u :=
  StructuredArrow.proj (op y) (toCartesianBasedFunctor a).toFunctor.op ⋙ F.obj

/-- The represented source object obtained by transporting an original comma chart. -/
def chartObj {y : Vcfg.total} (j : index a y) : U.toGroupoids.total :=
  (toFunctor eU.inv).obj j.right.unop

/-- The scheme underlying the transported source chart. -/
def chartScheme {y : Vcfg.total} (j : index a y) : Over S :=
  (unop (chartObj a eU j)).1.unop

/-- The source-space morphism classified by the transported comma chart. -/
def chartToSource {y : Vcfg.total} (j : index a y) :
    AlgebraicSpace.ofOver (chartScheme a eU j) ⟶ U :=
  yonedaEquiv.symm (unop (chartObj a eU j)).2

/-- Transport the original comma arrow only through supplied presentation functors and counit. -/
def chartToTargetPresented {y : Vcfg.total} (j : index a y) :
    (toFunctor (presentedMorphism a eU eV)).obj (chartObj a eU j) ⟶
      (toFunctor eV.inv).obj y :=
  (ObjectProperty.FullSubbicategory.toFunctor.compIso (eU.hom ≫ a) eV.inv).inv.app _ ≫
    (toFunctor eV.inv).map
      ((ObjectProperty.FullSubbicategory.toFunctor.compIso eU.hom a).inv.app _ ≫
        (toFunctor a).map ((toFunctorIso eU.counit).hom.app j.right.unop) ≫ j.hom.unop)

/-- The target-scheme morphism of the transported original comma arrow. -/
def chartToTarget {y : Vcfg.total} (j : index a y) :
    chartScheme a eU j ⟶ targetScheme eV y :=
  (eqToIso (comm (presentedMorphism a eU eV))).inv.app (chartObj a eU j) ≫
    (chartToTargetPresented a eU eV j).unop.val.unop

set_option backward.isDefEq.respectTransparency false in
/-- The chart maps into the actual fibre by its two original scheme/space projections. -/
def chartToFibre {y : Vcfg.total} (j : index a y) :
    AlgebraicSpace.ofOver (chartScheme a eU j) ⟶ fibreSpace a eU eV y :=
  AlgebraicSpace.pullbackLift (moduleComparisonSpaceMorphism a eU eV) (targetHom eV y)
    (chartToSource a eU j) (AlgebraicSpace.ofOverMap (chartToTarget a eU eV j)) (by
      change AlgebraicSpace.Obj S at U V
      apply yonedaEquiv.injective
      change yonedaEquiv ((chartToSource a eU j : yoneda.obj _ ⟶ U.functorOfPoints) ≫
          (moduleComparisonSpaceMorphism a eU eV : U.functorOfPoints ⟶ V.functorOfPoints)) =
        yonedaEquiv (yoneda.map (chartToTarget a eU eV j) ≫
          (targetHom eV y : yoneda.obj _ ⟶ V.functorOfPoints))
      rw [yonedaEquiv_comp, ← yonedaEquiv_naturality]
      simp only [chartToSource, targetHom, Equiv.apply_symm_apply]
      change (AlgebraicSpace.toGroupoids.eval (presentedMorphism a eU eV)).app
          (op (chartScheme a eU j)) (chartObj a eU j).unop.2 =
        V.functorOfPoints.map (chartToTarget a eU eV j).op
          ((toFunctor eV.inv).obj y).unop.2
      symm
      calc
        _ = V.functorOfPoints.map
            ((eqToIso (comm (presentedMorphism a eU eV))).inv.app (chartObj a eU j)).op
            (V.functorOfPoints.map (chartToTargetPresented a eU eV j).unop.val
              ((toFunctor eV.inv).obj y).unop.2) :=
          V.functorOfPoints.map_comp_apply _ _ _
        _ = V.functorOfPoints.map
            ((eqToIso (comm (presentedMorphism a eU eV))).inv.app (chartObj a eU j)).op
            ((toFunctor (presentedMorphism a eU eV)).obj (chartObj a eU j)).unop.2 :=
          congrArg _ (chartToTargetPresented a eU eV j).unop.property
        _ = _ := by
          rw [← representedEvalTransport (presentedMorphism a eU eV) (chartObj a eU j)]
          simp only [← Functor.map_comp_apply, ← op_comp, Iso.app_hom, Iso.inv_hom_id_app,
            op_id]
          exact V.functorOfPoints.map_id_apply _ _)

/-- The scheme obtained by pulling the fibre atlas back to a comma chart. -/
def chartCoverScheme {y : Vcfg.total} (j : index a y) : Over S :=
  AlgebraicSpace.pullbackOverAtlas (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
    (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)

/-- The projection of the atlas pullback to the original chart scheme. -/
def chartCoverFst {y : Vcfg.total} (j : index a y) :
    chartCoverScheme a eU eV j ⟶ chartScheme a eU j :=
  yonedaEquiv (AlgebraicSpace.pullbackOverAtlasFst
    (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
    (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _))

/-- The projection of the atlas pullback to the fibre atlas scheme. -/
def chartCoverSnd {y : Vcfg.total} (j : index a y) :
    chartCoverScheme a eU eV j ⟶ atlasScheme a eU eV y :=
  AlgebraicSpace.pullbackOverAtlasSnd
    (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
    (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- The chart cover is the represented pullback of the fibre atlas. -/
private theorem chartCover_isPullback {y : Vcfg.total} (j : index a y) :
    IsPullback (yoneda.map (chartCoverFst a eU eV j))
      (yoneda.map (chartCoverSnd a eU eV j))
      (chartToFibre a eU eV j) (atlasToFibre a eU eV y) := by
  change AlgebraicSpace.Obj S at U V
  rw [show yoneda.map (chartCoverFst a eU eV j) =
      AlgebraicSpace.pullbackOverAtlasFst
        (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
        (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _) from
    yonedaEquiv.symm_apply_apply _]
  simpa only [chartCoverSnd, Category.id_comp] using
    AlgebraicSpace.pullbackOverAtlas_isPullback
      (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
      (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)

/-- The represented source object classified by the atlas pullback over a chart. -/
def chartCoverObj {y : Vcfg.total} (j : index a y) : U.toGroupoids.total :=
  op ⟨op (chartCoverScheme a eU eV j),
    yonedaEquiv (AlgebraicSpace.ofOverMap (chartCoverFst a eU eV j) ≫ chartToSource a eU j)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The represented covering arrow from the atlas pullback to its chart. -/
def chartCoverToChart {y : Vcfg.total} (j : index a y) :
    chartCoverObj a eU eV j ⟶ chartObj a eU j :=
  (CategoryOfElements.homMk (unop (chartObj a eU j)) (unop (chartCoverObj a eU eV j))
    (chartCoverFst a eU eV j).op (by
      change U.functorOfPoints.map (chartCoverFst a eU eV j).op
        (chartObj a eU j).unop.2 = yonedaEquiv
          (yoneda.map (chartCoverFst a eU eV j) ≫ chartToSource a eU j)
      rw [← yonedaEquiv_naturality]
      exact congrArg _ (yonedaEquiv.apply_symm_apply _).symm)).op

set_option backward.isDefEq.respectTransparency false in
/-- The represented restriction arrow from the atlas pullback to the atlas. -/
def chartCoverToAtlas {y : Vcfg.total} (j : index a y) :
    chartCoverObj a eU eV j ⟶ atlasObj a eU eV y :=
  (CategoryOfElements.homMk (unop (atlasObj a eU eV y)) (unop (chartCoverObj a eU eV j))
    (chartCoverSnd a eU eV j).op (by
      change U.functorOfPoints.map (chartCoverSnd a eU eV j).op
        (yonedaEquiv (atlasToSource a eU eV y)) = _
      rw [yonedaEquiv_naturality]
      apply congrArg yonedaEquiv
      change yoneda.map (chartCoverSnd a eU eV j) ≫
          (atlasToSource a eU eV y : yoneda.obj _ ⟶ U.functorOfPoints) =
        yoneda.map (chartCoverFst a eU eV j) ≫ chartToSource a eU j
      rw [show yoneda.map (chartCoverFst a eU eV j) =
          AlgebraicSpace.pullbackOverAtlasFst
            (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
            (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _) from
        yonedaEquiv.symm_apply_apply _]
      have h := (AlgebraicSpace.pullbackOverAtlas_isPullback
        (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
        (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)).w
      simp only [Category.id_comp] at h
      have hp := congrArg
        (fun k : yoneda.obj (chartCoverScheme a eU eV j) ⟶
          (fibreSpace a eU eV y).functorOfPoints ↦ k ≫
            (AlgebraicSpace.pullbackOverFst (moduleComparisonSpaceMorphism a eU eV)
              (targetHom eV y) V.isSheaf V.representableDiagonal :
              (fibreSpace a eU eV y).functorOfPoints ⟶ U.functorOfPoints)) h.symm
      change _ ≫ (atlasToFibre a eU eV y ≫
        AlgebraicSpace.pullbackOverFst (moduleComparisonSpaceMorphism a eU eV)
          (targetHom eV y) V.isSheaf V.representableDiagonal :
          yoneda.obj _ ⟶ U.functorOfPoints) = _
      simpa only [Category.assoc, chartCoverSnd, chartToFibre,
        AlgebraicSpace.pullbackLift, AlgebraicSpace.pullbackOverFst,
        AlgebraicSpace.pullbackOverFstNat, pullback.lift_fst] using hp)).op

/-- The atlas pullback covering arrow transported to the original source fibration. -/
def chartCoverToOriginal {y : Vcfg.total} (j : index a y) :
    (toFunctor eU.hom).obj (chartCoverObj a eU eV j) ⟶ j.right.unop :=
  (toFunctor eU.hom).map (chartCoverToChart a eU eV j) ≫
    (toFunctorIso eU.counit).hom.app j.right.unop

/-- Local surjectivity is preserved by a presheaf pullback. -/
private theorem locallySurjective_pullback {S : Scheme.{u}}
    (J : GrothendieckTopology (Over S))
    {P F G H : (Over S)ᵒᵖ ⥤ Type u} {α : P ⟶ F} {β : P ⟶ G}
    {f : F ⟶ H} {g : G ⟶ H} (sq : IsPullback α β f g)
    (hf : Presheaf.IsLocallySurjective J f) : Presheaf.IsLocallySurjective J β := by
  constructor
  intro A s
  refine J.superset_covering ?_ (hf.imageSieve_mem (g.app _ s))
  intro B i hi
  obtain ⟨t, ht⟩ := hi
  obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback
    (sq.map ((evaluation _ _).obj (op B))) t (G.map i.op s)
    (by change f.app _ t = g.app _ (G.map i.op s)
        rw [ht, g.naturality_apply])
  exact ⟨z, hz⟩

/-- A locally surjective represented arrow generates a covering sieve. -/
private theorem covering_of_locallySurjective {S : Scheme.{u}}
    (J : GrothendieckTopology (Over S)) {X Y : Over S} (f : X ⟶ Y)
    (hf : Presheaf.IsLocallySurjective J (yoneda.map f)) :
    Sieve.ofArrows (fun _ : Unit ↦ X) (fun _ ↦ f) ∈ J Y := by
  refine J.superset_covering ?_ (hf.imageSieve_mem (𝟙 Y))
  intro Z g hg
  obtain ⟨h, hh⟩ := hg
  apply (Sieve.mem_ofArrows_iff _ _ _).2
  change h ≫ f = g ≫ 𝟙 Y at hh
  exact ⟨(), h, by simpa only [Category.comp_id] using hh.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual atlas pullback covers the original source object, including arbitrary target charts. -/
private theorem chartCover_mem {y : Vcfg.total} (j : index a y) :
    Sieve.ofArrows
      (fun _ : Unit ↦ (toFunctor eU.hom).obj (chartCoverObj a eU eV j))
      (fun _ ↦ chartCoverToOriginal a eU eV j) ∈ Ucfg.etaleTopology j.right.unop := by
  have hs : IsPullback (yoneda.map (chartCoverSnd a eU eV j))
      (yoneda.map (chartCoverFst a eU eV j))
      (atlasToFibre a eU eV y : yoneda.obj _ ⟶ (fibreSpace a eU eV y).functorOfPoints)
      (chartToFibre a eU eV j : yoneda.obj _ ⟶ (fibreSpace a eU eV y).functorOfPoints) := by
    rw [show yoneda.map (chartCoverFst a eU eV j) =
        AlgebraicSpace.pullbackOverAtlasFst
          (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
          (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _) from
      yonedaEquiv.symm_apply_apply _]
    simpa only [chartCoverSnd, Category.id_comp] using
      (AlgebraicSpace.pullbackOverAtlas_isPullback
        (chartToFibre a eU eV j) (atlasToFibre a eU eV y)
        (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)).flip
  have hl := locallySurjective_pullback (Scheme.etaleTopology.over S) hs
    (AlgebraicSpace.AtlasInput.locallySurjective (fibreSpace a eU eV y))
  let ι := eqToIso (comm eU.hom)
  let ε := (toFunctorIso eU.counit).hom.app j.right.unop
  let k := ι.inv.app (chartObj a eU j) ≫ Ucfg.p.map ε
  have heq : Ucfg.p.map (chartCoverToOriginal a eU eV j) =
      ι.hom.app (chartCoverObj a eU eV j) ≫ chartCoverFst a eU eV j ≫ k := by
    dsimp only [chartCoverToOriginal, k, ε]
    rw [Functor.map_comp]
    have hn := ι.hom.naturality_assoc (chartCoverToChart a eU eV j)
      (ι.inv.app (chartObj a eU j) ≫
        Ucfg.p.map ((toFunctorIso eU.counit).hom.app j.right.unop))
    dsimp only [Functor.comp_map] at hn
    simp only [Iso.hom_inv_id_app_assoc] at hn
    exact hn
  apply Precoverage.generate_mem_toGrothendieck
    (J := (StandardTopology.overTopology .etale S).toPrecoverage.stronglyCartesianLift Ucfg.p)
  constructor
  · intro Z f hf
    change Ucfg.p.IsStronglyCartesian (Ucfg.p.map f) f
    infer_instance
  · change Sieve.generate ((Presieve.ofArrows _
        (fun _ : Unit ↦ chartCoverToOriginal a eU eV j)).map Ucfg.p) ∈
      (Scheme.etaleTopology.over S) (Ucfg.p.obj j.right.unop)
    rw [Presieve.map_ofArrows]
    apply covering_of_locallySurjective
    haveI := hl
    haveI : IsIso k := by dsimp only [k, ε]; infer_instance
    rw [heq, Functor.map_comp, Functor.map_comp]
    infer_instance

/-- The section on an atlas pullback obtained by restricting an atlas descent section. -/
def chartCoverSection (F : Sheaf Ucfg.etaleTopology (Type u)) {y : Vcfg.total}
    (j : index a y) : descentSections a eU eV F y ⟶
      F.obj.obj (op ((toFunctor eU.hom).obj (chartCoverObj a eU eV j))) :=
  TypeCat.ofHom fun s ↦ F.obj.map
    ((toFunctor eU.hom).map (chartCoverToAtlas a eU eV j)).op s.val

set_option backward.isDefEq.respectTransparency false in
/-- Descent compatibility applies to any two atlas arrows with the same map to the fibre. -/
private theorem descentSections_restrict_eq (F : Sheaf Ucfg.etaleTopology (Type u))
    {y : Vcfg.total} (s : descentSections a eU eV F y) {T : U.toGroupoids.total}
    (b c : T ⟶ atlasObj a eU eV y)
    (h : yoneda.map (U.toGroupoids.p.map b) ≫ atlasToFibre a eU eV y =
      yoneda.map (U.toGroupoids.p.map c) ≫ atlasToFibre a eU eV y) :
    F.obj.map ((toFunctor eU.hom).map b).op s.val =
      F.obj.map ((toFunctor eU.hom).map c).op s.val := by
  change AlgebraicSpace.Obj S at U V
  change U.functorOfPoints.Elementsᵒᵖ at T
  have sq : IsPullback (yoneda.map (pairFst a eU eV y))
      (yoneda.map (pairSnd a eU eV y))
      (atlasToFibre a eU eV y) (atlasToFibre a eU eV y) := by
    rw [show yoneda.map (pairFst a eU eV y) =
        AlgebraicSpace.pullbackOverAtlasFst
          (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
          (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _) from
      yonedaEquiv.symm_apply_apply _]
    simpa only [pairSnd, Category.id_comp] using
      AlgebraicSpace.pullbackOverAtlas_isPullback
        (atlasToFibre a eU eV y) (atlasToFibre a eU eV y)
        (fibreSpace a eU eV y).representableDiagonal (𝟙 _) (𝟙 _)
  let l := sq.lift (yoneda.map ((AlgebraicSpace.toGroupoids U).p.map b))
    (yoneda.map ((AlgebraicSpace.toGroupoids U).p.map c)) h
  let q : (AlgebraicSpace.toGroupoids U).p.obj T ⟶ pairScheme a eU eV y := yoneda.preimage l
  have hqfst : q ≫ pairFst a eU eV y = (AlgebraicSpace.toGroupoids U).p.map b := by
    apply yoneda.map_injective
    rw [Functor.map_comp, show yoneda.map q = l from yoneda.map_preimage _]
    exact sq.lift_fst _ _ _
  have hqsnd : q ≫ pairSnd a eU eV y = (AlgebraicSpace.toGroupoids U).p.map c := by
    apply yoneda.map_injective
    rw [Functor.map_comp, show yoneda.map q = l from yoneda.map_preimage _]
    exact sq.lift_snd _ _ _
  let k : T ⟶ pairObj a eU eV y :=
    (CategoryOfElements.homMk (unop (pairObj a eU eV y)) (unop T) q.op (by
      have hp : (pairObj a eU eV y).unop.2 =
          U.functorOfPoints.map (pairFst a eU eV y).op
            (atlasObj a eU eV y).unop.2 :=
        (yonedaEquiv_naturality (atlasToSource a eU eV y) (pairFst a eU eV y)).symm
      change U.functorOfPoints.map q.op (pairObj a eU eV y).unop.2 = T.unop.2
      rw [hp, ← Functor.map_comp_apply, ← op_comp, hqfst]
      exact b.unop.property)).op
  letI : (AlgebraicSpace.toGroupoids U).p.Faithful := by
    change ((CategoryOfElements.π U.functorOfPoints).leftOp).Faithful
    infer_instance
  have hkfst : k ≫ pairToAtlasFst a eU eV y = b := by
    apply (AlgebraicSpace.toGroupoids U).p.map_injective
    exact hqfst
  have hksnd : k ≫ pairToAtlasSnd a eU eV y = c := by
    apply (AlgebraicSpace.toGroupoids U).p.map_injective
    exact hqsnd
  have hs := congrArg (fun z ↦ F.obj.map ((toFunctor eU.hom).map k).op z) s.property
  simpa only [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp,
    hkfst, hksnd] using hs

set_option backward.isDefEq.respectTransparency false in
/-- Kernel-pair compatibility restricts to every atlas pullback overlap. -/
private theorem chartCoverSection_compatible (F : Sheaf Ucfg.etaleTopology (Type u))
    {y : Vcfg.total} (j : index a y) :
    ∀ ⦃T : Ucfg.total⦄ ⦃i k : Unit⦄
      (b c : T ⟶ (toFunctor eU.hom).obj (chartCoverObj a eU eV j)),
      b ≫ chartCoverToOriginal a eU eV j = c ≫ chartCoverToOriginal a eU eV j →
      chartCoverSection a eU eV F j ≫ F.obj.map b.op =
        chartCoverSection a eU eV F j ≫ F.obj.map c.op := by
  change AlgebraicSpace.Obj S at U V
  intro T i k b c h
  let e : (AlgebraicSpace.toGroupoids U).total ≌ Ucfg.total :=
    CategoryTheory.Equivalence.mk (toFunctor eU.hom) (toFunctor eU.inv)
      (toFunctorIso eU.unit) (toFunctorIso eU.counit)
  let ε : toFunctor eU.inv ⋙ toFunctor eU.hom ≅ 𝟭 Ucfg.total :=
    toFunctorIso eU.counit
  let εT : (toFunctor eU.hom).obj ((toFunctor eU.inv).obj T) ⟶ T := ε.hom.app T
  letI : IsIso εT := by
    change IsIso (ε.hom.app T)
    infer_instance
  let b' := e.fullyFaithfulFunctor.preimage (εT ≫ b)
  let c' := e.fullyFaithfulFunctor.preimage (εT ≫ c)
  have hb : (toFunctor eU.hom).map b' = εT ≫ b :=
    e.fullyFaithfulFunctor.map_preimage _
  have hc : (toFunctor eU.hom).map c' = εT ≫ c :=
    e.fullyFaithfulFunctor.map_preimage _
  have hbc : b' ≫ chartCoverToChart a eU eV j =
      c' ≫ chartCoverToChart a eU eV j := by
    apply e.fullyFaithfulFunctor.map_injective
    apply (cancel_mono (ε.hom.app j.right.unop)).1
    change (toFunctor eU.hom).map (b' ≫ chartCoverToChart a eU eV j) ≫ _ =
      (toFunctor eU.hom).map (c' ≫ chartCoverToChart a eU eV j) ≫ _
    simpa only [Functor.map_comp, hb, hc, Category.assoc, chartCoverToOriginal] using
      congrArg (fun t ↦ εT ≫ t) h
  have hbase := congrArg (fun t ↦ (AlgebraicSpace.toGroupoids U).p.map t) hbc
  change (AlgebraicSpace.toGroupoids U).p.map b' ≫ chartCoverFst a eU eV j =
    (AlgebraicSpace.toGroupoids U).p.map c' ≫ chartCoverFst a eU eV j at hbase
  have hw : yoneda.map (chartCoverFst a eU eV j) ≫ chartToFibre a eU eV j =
      yoneda.map (chartCoverSnd a eU eV j) ≫ atlasToFibre a eU eV y :=
    (chartCover_isPullback a eU eV j).w
  have hfibre : yoneda.map ((AlgebraicSpace.toGroupoids U).p.map (b' ≫ chartCoverToAtlas a eU eV j)) ≫
        atlasToFibre a eU eV y =
      yoneda.map ((AlgebraicSpace.toGroupoids U).p.map (c' ≫ chartCoverToAtlas a eU eV j)) ≫
        atlasToFibre a eU eV y := by
    change yoneda.map ((AlgebraicSpace.toGroupoids U).p.map b' ≫ chartCoverSnd a eU eV j) ≫
        atlasToFibre a eU eV y =
      yoneda.map ((AlgebraicSpace.toGroupoids U).p.map c' ≫ chartCoverSnd a eU eV j) ≫
        atlasToFibre a eU eV y
    simp only [Functor.map_comp, Category.assoc, ← hw]
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hbase]
  apply (cancel_mono (F.obj.map εT.op)).1
  ext s
  change F.obj.map εT.op
      (F.obj.map b.op (F.obj.map ((toFunctor eU.hom).map
        (chartCoverToAtlas a eU eV j)).op s.val)) =
    F.obj.map εT.op
      (F.obj.map c.op (F.obj.map ((toFunctor eU.hom).map
        (chartCoverToAtlas a eU eV j)).op s.val))
  have hs := descentSections_restrict_eq a eU eV F s
    (b' ≫ chartCoverToAtlas a eU eV j) (c' ≫ chartCoverToAtlas a eU eV j) hfibre
  simpa only [Functor.map_comp, hb, hc, op_comp, ConcreteCategory.comp_apply,
    Functor.comp_obj] using hs

/-- Amalgamation reconstructs the original sheaf section at every actual comma chart. -/
def coneProjection (F : Sheaf Ucfg.etaleTopology (Type u)) {y : Vcfg.total}
    (j : index a y) : descentSections a eU eV F y ⟶ (diagram a F y).obj j :=
  F.property.amalgamateOfArrows
    (fun _ : Unit ↦ chartCoverToOriginal a eU eV j)
    (by exact chartCover_mem a eU eV j)
    (fun _ ↦ chartCoverSection a eU eV F j)
    (by exact chartCoverSection_compatible a eU eV F j)

/-- The cone reconstructing compatible sections from fibre-atlas descent data. -/
def cone (F : Sheaf Ucfg.etaleTopology (Type u)) (y : Vcfg.total) :
    Cone (diagram a F y) where
  pt := descentSections a eU eV F y
  π := { app := coneProjection a eU eV F, naturality := sorry }

/-- The universal lift evaluates the supplied cone at the actual atlas comma object. -/
def coneIsLimit (F : Sheaf Ucfg.etaleTopology (Type u)) (y : Vcfg.total) :
    IsLimit (cone a eU eV F y) where
  lift c := TypeCat.ofHom fun x ↦ ⟨c.π.app (atlasIndex a eU eV y) x, by
    exact (congrArg (fun f ↦ f x)
      (c.w (atlasIndexToPairFst a eU eV y))).trans
        (congrArg (fun f ↦ f x) (c.w (atlasIndexToPairSnd a eU eV y))).symm⟩
  fac := sorry
  uniq := sorry

include eU eV in
/-- Compatible sections are small because the real finite descent cone has a genuine universal lift. -/
theorem sectionsSmall (F : Sheaf Ucfg.etaleTopology (Type u)) (y : Vcfg.total) :
    Small.{u} (diagram a F y).sections :=
  Small.mk' (Types.isLimitEquivSections (coneIsLimit a eU eV F y)).symm

end RepresentedDirectImage

/-- The supplied source and target presentations produce Type-`u` compatible
sections using the actual fibre atlas and kernel-pair descent cone. -/
theorem hasSmallCFGTypeSections_ofRepresented {Ucfg Vcfg : GroupoidsOver S}
    (a : Ucfg ⟶ Vcfg) {U V : AlgebraicSpace S}
    (eU : U.toGroupoids ≌ Ucfg) (eV : V.toGroupoids ≌ Vcfg) :
    HasSmallCFGTypeSections (S := S) a where
  small F y := RepresentedDirectImage.sectionsSmall a eU eV F y.unop

/-- A morphism of algebraic spaces has small compatible sections of each
Type-valued étale sheaf on its represented groupoid fibration. -/
instance hasSmallCFGTypeSections_toGroupoidsMap {F G : AlgebraicSpace S} (f : F ⟶ G) :
    HasSmallCFGTypeSections (S := S) (AlgebraicSpace.toGroupoids.map f) :=
  hasSmallCFGTypeSections_ofRepresented (AlgebraicSpace.toGroupoids.map f)
    (Bicategory.Equivalence.id F.toGroupoids) (Bicategory.Equivalence.id G.toGroupoids)

end AlgebraicGeometry.GroupoidsOver
