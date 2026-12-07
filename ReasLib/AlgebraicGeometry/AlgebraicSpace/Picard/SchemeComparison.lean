module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Adjunction
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.Stack
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.PicardStack
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian

/-!
# Comparison of represented scheme and algebraic-space Picard objects

For a scheme morphism `f`, the represented algebraic-space Picard stack has a canonical
comparison to the scheme Picard stack.  The comparison uses the represented pullback of each
scheme-valued test object and the native module restriction from the preceding module
comparison file.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.CohStack
open AlgebraicGeometry.AlgebraicSpace.Picard
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Picard

variable {X S : Scheme.{u}} (f : X ⟶ S)

local instance schemePicardCategory {Y T : Scheme.{u}} (g : Y ⟶ T) :
    Category (AlgebraicGeometry.Picard.Obj g) := AlgebraicGeometry.Picard.category g

def representedFiberBase (σ : CohStack.SchemesOver
    (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) : Over S :=
  Over.mk (pullback.snd f σ.left.hom ≫ σ.left.hom)

def representedFiberSource (σ : CohStack.SchemesOver
    (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    representedFiberBase f σ ⟶ Over.mk f :=
  Over.homMk (pullback.fst f σ.left.hom) (pullback.condition (f := f) (g := σ.left.hom))

def representedFiberTest (σ : CohStack.SchemesOver
    (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    representedFiberBase f σ ⟶ σ.left :=
  Over.homMk (pullback.snd f σ.left.hom) rfl

theorem representedFiberHom_condition
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    AlgebraicSpace.ofOverMap (representedFiberSource f σ) ≫
        schemeAsAlgebraicSpaceHom f =
      AlgebraicSpace.ofOverMap (representedFiberTest f σ) ≫ σ.hom := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro t
  exact (Over.mkIdTerminal (X := S)).hom_ext _ _

/-- The canonical map from the represented scheme fibre to the algebraic-space fibre. -/
def representedFiberHom
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    AlgebraicSpace.ofOver (representedFiberBase f σ) ⟶
      CohStack.fiber (schemeAsAlgebraicSpaceHom f) σ :=
  pullback.lift (AlgebraicSpace.ofOverMap (representedFiberSource f σ))
    (AlgebraicSpace.ofOverMap (representedFiberTest f σ))
    (representedFiberHom_condition f σ)

@[reassoc (attr := simp)] theorem representedFiberHom_fst
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    representedFiberHom f σ ≫ pullback.fst (schemeAsAlgebraicSpaceHom f) σ.hom =
      ofOverMap (representedFiberSource f σ) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem representedFiberHom_snd
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    representedFiberHom f σ ≫ pullback.snd (schemeAsAlgebraicSpaceHom f) σ.hom =
      ofOverMap (representedFiberTest f σ) :=
  pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The represented scheme fibre satisfies the same pullback universal property as the
algebraic-space fibre. This uses preservation of limits by Yoneda. -/
theorem representedFiber_isPullback
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    IsPullback (ofOverMap (representedFiberSource f σ))
      (ofOverMap (representedFiberTest f σ)) (schemeAsAlgebraicSpaceHom f) σ.hom := by
  let g : σ.left ⟶ Over.mk (𝟙 S) := Over.homMk σ.left.hom (Category.comp_id _)
  have hg : ofOverMap g = σ.hom := by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro t
    exact (Over.mkIdTerminal (X := S)).hom_ext _ _
  have hs : IsPullback (representedFiberSource f σ) (representedFiberTest f σ)
      (Over.homMk (V := Over.mk (𝟙 S)) f (Category.comp_id f)) g := by
    apply IsPullback.of_map_of_faithful (Over.forget S)
    exact IsPullback.of_hasPullback f σ.left.hom
  have hy := hs.map yoneda
  change IsPullback (C := (Over S)ᵒᵖ ⥤ Type u) (ofOverMap (representedFiberSource f σ))
    (ofOverMap (representedFiberTest f σ)) (schemeAsAlgebraicSpaceHom f) (ofOverMap g) at hy
  rw [hg] at hy
  let forget : AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
    { obj := fun A => A.functorOfPoints
      map := fun k => k }
  letI : forget.Full := ⟨fun k => ⟨k, rfl⟩⟩
  letI : forget.Faithful := ⟨fun h => h⟩
  exact IsPullback.of_map_of_faithful forget hy

set_option backward.isDefEq.respectTransparency false in
/-- The specified map from the represented scheme fibre is invertible. -/
theorem representedFiberHom_isIso
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    IsIso (representedFiberHom f σ) := by
  have h : representedFiberHom f σ = (representedFiber_isPullback f σ).isoPullback.hom := by
    apply pullback.hom_ext (f := schemeAsAlgebraicSpaceHom f) (g := σ.hom)
    · rw [representedFiberHom_fst, IsPullback.isoPullback_hom_fst]
    · rw [representedFiberHom_snd, IsPullback.isoPullback_hom_snd]
  rw [h]
  infer_instance

/-- The canonical fibre isomorphism, with the specified pullback lift as its forward map. -/
def representedFiberIso
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    AlgebraicSpace.ofOver (representedFiberBase f σ) ≅
      CohStack.fiber (schemeAsAlgebraicSpaceHom f) σ := by
  letI := representedFiberHom_isIso f σ
  exact asIso (representedFiberHom f σ)

@[simp] theorem representedFiberIso_hom
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    (representedFiberIso f σ).hom = representedFiberHom f σ := rfl

def comparisonLine
    {σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))}
    (L : (CohStack.fiber (schemeAsAlgebraicSpaceHom f) σ).Modules)
    : (pullback f σ.left.hom).Modules :=
  (_root_.AlgebraicGeometry.AlgebraicSpace.Modules.SchemeRestriction.invertibleImage
      (representedFiberBase f σ))
    ((AlgebraicSpace.Modules.pullback (representedFiberHom f σ)).obj L)

theorem comparisonLine_isInvertible
    {σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))}
    (L : (CohStack.fiber (schemeAsAlgebraicSpaceHom f) σ).Modules)
    (hL : isInvertibleObject L) :
    isInvertibleObject (comparisonLine f L) := by
  letI := hL
  exact Modules.SchemeRestriction.invertibleImage_isInvertibleObject _ _ inferInstance

/-- Object formula for the represented Picard comparison. -/
def picardSchemeComparisonObj (x :
    AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    AlgebraicGeometry.Picard.Obj f where
  base := x.σ.left
  line := comparisonLine f x.line
  invertible := comparisonLine_isInvertible f x.line x.invertible

/-- The scheme base-change map regarded as a map over the original base. -/
def representedFiberMap
    {σ τ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))}
    (b : σ ⟶ τ) : representedFiberBase f σ ⟶ representedFiberBase f τ :=
  Over.homMk (AlgebraicGeometry.Picard.baseChangeMap f b.left) (by
    change AlgebraicGeometry.Picard.baseChangeMap f b.left ≫
      (pullback.snd f τ.left.hom ≫ τ.left.hom) = _
    dsimp only [AlgebraicGeometry.Picard.baseChangeMap]
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, b.left.w]
    rfl)

@[reassoc (attr := simp)] theorem representedFiberMap_source
    {σ τ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))}
    (b : σ ⟶ τ) :
    representedFiberMap f b ≫ representedFiberSource f τ = representedFiberSource f σ := by
  ext1
  exact pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem representedFiberMap_test
    {σ τ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))}
    (b : σ ⟶ τ) :
    representedFiberMap f b ≫ representedFiberTest f τ =
      representedFiberTest f σ ≫ b.left := by
  ext1
  exact pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the canonical map between the two fibre products.
This compares maps of spaces, without identifying module representatives. -/
theorem representedFiberHom_naturality
    {σ τ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))}
    (b : σ ⟶ τ) :
    ofOverMap (representedFiberMap f b) ≫ representedFiberHom f τ =
      representedFiberHom f σ ≫ CohStack.fiberMap (schemeAsAlgebraicSpaceHom f) b := by
  apply pullback.hom_ext (f := schemeAsAlgebraicSpaceHom f) (g := τ.hom)
  · simp only [Category.assoc, representedFiberHom_fst, CohStack.fiberMap_fst]
    change (ofOverFunctor S).map (representedFiberMap f b) ≫
        (ofOverFunctor S).map (representedFiberSource f τ) =
      (ofOverFunctor S).map (representedFiberSource f σ)
    rw [← Functor.map_comp, representedFiberMap_source]
  · simp only [Category.assoc, representedFiberHom_snd, CohStack.fiberMap_snd,
      representedFiberHom_snd_assoc]
    change (ofOverFunctor S).map (representedFiberMap f b) ≫
        (ofOverFunctor S).map (representedFiberTest f τ) =
      (ofOverFunctor S).map (representedFiberTest f σ) ≫ (ofOverFunctor S).map b.left
    rw [← Functor.map_comp, ← Functor.map_comp, representedFiberMap_test]

/-- Pulling back an invertible line to the represented fibre gives a quasi-coherent module,
as required by the canonical module pullback comparison. -/
theorem representedFiberLine_isQuasicoherent
    {σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))}
    (L : (CohStack.fiber (schemeAsAlgebraicSpaceHom f) σ).Modules)
    (hL : isInvertibleObject L) :
    ((Modules.pullback (representedFiberHom f σ)).obj L).IsQuasicoherent := by
  letI := hL
  infer_instance

/-- Pullback compatibility of restriction, followed by the naturality square of the
represented fibre. Its inputs contain no Picard morphism or arbitrary line isomorphism. -/
def comparisonLinePullbackIso
    {σ τ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))}
    (b : σ ⟶ τ)
    (L : (CohStack.fiber (schemeAsAlgebraicSpaceHom f) τ).Modules)
    (hL : isInvertibleObject L) :
    (Scheme.Modules.pullback (AlgebraicGeometry.Picard.baseChangeMap f b.left)).obj
        (comparisonLine f L) ≅
      comparisonLine f
        ((Modules.pullback (CohStack.fiberMap (schemeAsAlgebraicSpaceHom f) b)).obj L) :=
  Modules.SchemeRestriction.pullbackComparisonIso (representedFiberMap f b)
      ((Modules.pullback (representedFiberHom f τ)).obj L)
      (representedFiberLine_isQuasicoherent f L hL) ≪≫
    (Modules.restrictToScheme (representedFiberBase f σ)).mapIso
      ((Modules.pullbackCompIso (ofOverMap (representedFiberMap f b))
          (representedFiberHom f τ)).app L ≪≫
        eqToIso (congrArg (fun k => (Modules.pullback k).obj L)
          (representedFiberHom_naturality f b)) ≪≫
        (Modules.pullbackCompIso (representedFiberHom f σ)
          (CohStack.fiberMap (schemeAsAlgebraicSpaceHom f) b)).symm.app L)

/-- The comparison on lines is a functor, including on their isomorphisms. -/
def comparisonLineFunctor
    (σ : CohStack.SchemesOver (AlgebraicSpace.ofOver (Over.mk (𝟙 S)))) :
    (CohStack.fiber (schemeAsAlgebraicSpaceHom f) σ).Modules ⥤
      (pullback f σ.left.hom).Modules :=
  Modules.pullback (representedFiberHom f σ) ⋙
    Modules.restrictToScheme (representedFiberBase f σ)

/-- Transport the supplied line isomorphism; in particular it is not replaced by an
object equality. -/
def comparisonLineIso
    {x y : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)}
    (α : AlgebraicSpace.Picard.Hom x y) :
    (Scheme.Modules.pullback (AlgebraicGeometry.Picard.baseChangeMap f α.base.left)).obj
        (comparisonLine f y.line) ≅ comparisonLine f x.line :=
  comparisonLinePullbackIso f α.base y.line y.invertible ≪≫
    (comparisonLineFunctor f x.σ).mapIso α.iso

/-- Morphism formula for the represented Picard comparison. -/
def picardSchemeComparisonMap
    {x y : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)}
    (α : AlgebraicSpace.Picard.Hom x y) :
      AlgebraicGeometry.Picard.Hom (picardSchemeComparisonObj f x)
        (picardSchemeComparisonObj f y) :=
  AlgebraicGeometry.Picard.homMk (f := f) (x := picardSchemeComparisonObj f x)
    (y := picardSchemeComparisonObj f y) α.base.left (comparisonLineIso f α)

@[simp] theorem picardSchemeComparisonObj_base
    (x : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    (picardSchemeComparisonObj f x).base = x.σ.left := rfl

@[simp] theorem picardSchemeComparisonObj_line
    (x : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    (picardSchemeComparisonObj f x).line = comparisonLine f x.line := rfl

@[simp] theorem picardSchemeComparisonMap_base
    {x y : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)}
    (α : AlgebraicSpace.Picard.Hom x y) :
    (picardSchemeComparisonMap f α).base = α.base.left := rfl

@[simp] theorem picardSchemeComparisonMap_iso
    {x y : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)}
    (α : AlgebraicSpace.Picard.Hom x y) :
    (picardSchemeComparisonMap f α).iso =
      comparisonLinePullbackIso f α.base y.line y.invertible ≪≫
        (comparisonLineFunctor f x.σ).mapIso α.iso := rfl

theorem picardSchemeComparisonFunctor_map_id
    (x : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    picardSchemeComparisonMap f (AlgebraicSpace.Picard.Hom.id x) =
      AlgebraicGeometry.Picard.Hom.id (picardSchemeComparisonObj f x) := by
  sorry

theorem picardSchemeComparisonFunctor_map_comp
    {x y z : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)}
    (α : AlgebraicSpace.Picard.Hom x y) (β : AlgebraicSpace.Picard.Hom y z) :
    picardSchemeComparisonMap f (AlgebraicSpace.Picard.Hom.comp α β) =
      AlgebraicGeometry.Picard.Hom.compHom (picardSchemeComparisonMap f α)
        (picardSchemeComparisonMap f β) := by
  sorry

def picardSchemeComparisonFunctor :
    AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f) ⥤
      AlgebraicGeometry.Picard.Obj f where
  obj := picardSchemeComparisonObj f
  map α := picardSchemeComparisonMap f α
  map_id := picardSchemeComparisonFunctor_map_id f
  map_comp := picardSchemeComparisonFunctor_map_comp f

theorem picardSchemeComparisonFunctor_over :
    picardSchemeComparisonFunctor f ⋙ AlgebraicGeometry.Picard.p f =
      (AlgebraicGeometry.AlgebraicSpace.picardStack (schemeAsAlgebraicSpaceHom f)).p := rfl

theorem picardSchemeComparison_preservesStronglyCartesian :
    (BasedFunctor.ofFunctor (picardSchemeComparisonFunctor f)
      (picardSchemeComparisonFunctor_over f)).PreservesStronglyCartesian := by
  letI := AlgebraicGeometry.Picard.p_isStack f
  exact BasedFunctor.PreservesStronglyCartesian.ofTargetInGroupoids _

/-- The canonical Picard comparison, from the represented algebraic-space Picard stack to the
scheme Picard stack. -/
def picardSchemeComparison :
    CartesianBasedFunctor
      (AlgebraicGeometry.AlgebraicSpace.picardStack (schemeAsAlgebraicSpaceHom f)).p
      (AlgebraicGeometry.picardStack f).p :=
  CartesianBasedFunctor.ofBasedFunctor
    (BasedFunctor.ofFunctor (picardSchemeComparisonFunctor f)
      (picardSchemeComparisonFunctor_over f))
    (picardSchemeComparison_preservesStronglyCartesian f)

@[simp] theorem picardSchemeComparison_obj
    (x : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    (picardSchemeComparison f).toFunctor.obj x = picardSchemeComparisonObj f x := rfl

@[simp] theorem picardSchemeComparison_map
    {x y : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)}
    (α : AlgebraicSpace.Picard.Hom x y) :
    (picardSchemeComparison f).toFunctor.map α = picardSchemeComparisonMap f α := rfl

/-- The comparison commutes with the projection to the test scheme. -/
def picardSchemeComparison_projectionIso :
    (picardSchemeComparison f).toFunctor ⋙ (AlgebraicGeometry.picardStack f).p ≅
      (AlgebraicGeometry.AlgebraicSpace.picardStack (schemeAsAlgebraicSpaceHom f)).p :=
  (picardSchemeComparison f).toBasedFunctor.projectionIso

theorem picardSchemeComparison_projectionIso_app
    (x : AlgebraicGeometry.AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    ((picardSchemeComparison f).toBasedFunctor.projectionIso.app x) = Iso.refl _ := rfl

/-- Specified reverse comparison on actual scheme Picard objects. -/
abbrev schemeToSpacePicardComparisonObj := AlgebraicGeometry.Picard.SchemeComparison.obj f

/-- Specified reverse comparison on arbitrary, possibly nonvertical, arrows. -/
abbrev schemeToSpacePicardComparisonMap := @AlgebraicGeometry.Picard.SchemeComparison.map _ _ f

/-- The specified cartesian reverse functor, without selecting an existence witness. -/
def schemeToSpacePicardComparison := AlgebraicGeometry.Picard.SchemeComparison.cartesianFunctor f

@[simp] theorem schemeToSpacePicardComparison_obj (x : AlgebraicGeometry.Picard.Obj f) :
    (schemeToSpacePicardComparison f).toFunctor.obj x =
      schemeToSpacePicardComparisonObj f x := rfl

@[simp] theorem schemeToSpacePicardComparison_map
    {x y : AlgebraicGeometry.Picard.Obj f} (a : AlgebraicGeometry.Picard.Hom x y) :
    (schemeToSpacePicardComparison f).toFunctor.map a =
      schemeToSpacePicardComparisonMap f a := rfl

/-- The reverse comparison's specified isomorphism with the test-scheme projection. -/
def schemeToSpacePicardComparison_projectionIso :=
  (schemeToSpacePicardComparison f).toBasedFunctor.projectionIso

@[simp] theorem schemeToSpacePicardComparisonObj_base (x : AlgebraicGeometry.Picard.Obj f) :
    (schemeToSpacePicardComparisonObj f x).σ.left = x.base := rfl

@[simp] theorem schemeToSpacePicardComparisonObj_line (x : AlgebraicGeometry.Picard.Obj f) :
    (schemeToSpacePicardComparisonObj f x).line =
      AlgebraicGeometry.Picard.SchemeComparison.line f x := rfl

@[simp] theorem schemeToSpacePicardComparisonMap_base
    {x y : AlgebraicGeometry.Picard.Obj f} (a : AlgebraicGeometry.Picard.Hom x y) :
    (schemeToSpacePicardComparisonMap f a).base.left = a.base := rfl

@[simp] theorem schemeToSpacePicardComparisonMap_line
    {x y : AlgebraicGeometry.Picard.Obj f} (a : AlgebraicGeometry.Picard.Hom x y) :
    (schemeToSpacePicardComparisonMap f a).iso.hom =
      AlgebraicGeometry.Picard.SchemeComparison.lineMapHom f a := rfl

@[simp] theorem schemeToSpacePicardComparison_projection (x : AlgebraicGeometry.Picard.Obj f) :
    (schemeToSpacePicardComparison f).toBasedFunctor.projectionIso.hom.app x =
      𝟙 x.base := rfl

/-- Pullback along a specified geometric isomorphism is an equivalence.
The inverse functor is pullback along its unique inverse. -/
theorem comparisonPullback_isEquivalence {A B : AlgebraicSpace S}
    (i : A ⟶ B) [IsIso i] : (Modules.pullback i).IsEquivalence := by
  exact Functor.IsEquivalence.mk' (Modules.pullback (inv i))
    (Modules.pullbackCompIso (inv i) i ≪≫
      eqToIso (congrArg Modules.pullback (IsIso.inv_hom_id i)) ≪≫
      Modules.pullbackIdIso B).symm
    (Modules.pullbackCompIso i (inv i) ≪≫
      eqToIso (congrArg Modules.pullback (IsIso.hom_inv_id i)) ≪≫
      Modules.pullbackIdIso A)

/-- Invertible scheme modules satisfy the QCoh hypothesis of the specified unit. -/
theorem schemeComparisonLine_quasicoherent (x : AlgebraicGeometry.Picard.Obj f) :
    x.line.IsQuasicoherent := by
  letI := x.invertible
  infer_instance

/-- The scheme-side line component: restriction of the geometric counit, followed by
 the inverse of the specified QCoh unit. -/
def schemePicardUnitLineHom (x : AlgebraicGeometry.Picard.Obj f) :
    (picardSchemeComparisonObj f (schemeToSpacePicardComparisonObj f x)).line ⟶ x.line :=
  (Modules.restrictToScheme (AlgebraicGeometry.Picard.SchemeComparison.fiberOver f x.base)).map
    ((Modules.pullbackPushforwardAdjunction
      (AlgebraicGeometry.Picard.SchemeComparison.fiberComparison f x.base)).counit.app
        ((Modules.RestrictToScheme.extension
          (AlgebraicGeometry.Picard.SchemeComparison.fiberOver f x.base)).obj x.line)) ≫
    (Scheme.QCoh.inclusion _).map
      (QCoh.schemeComparisonUnitIso
        (AlgebraicGeometry.Picard.SchemeComparison.fiberOver f x.base)
        ⟨x.line, schemeComparisonLine_quasicoherent f x⟩).inv

theorem schemePicardUnitLineHom_isIso (x : AlgebraicGeometry.Picard.Obj f) :
    IsIso (schemePicardUnitLineHom f x) := by
  let c := AlgebraicGeometry.Picard.SchemeComparison.fiberComparison f x.base
  letI : IsIso c := representedFiberHom_isIso f
    (AlgebraicGeometry.Picard.SchemeComparison.test f x.base)
  letI := comparisonPullback_isEquivalence c
  letI := (Modules.pullbackPushforwardAdjunction c).isEquivalence_right_of_isEquivalence_left
  letI : IsIso (Modules.pullbackPushforwardAdjunction c).counit := inferInstance
  let e :=
    (Modules.restrictToScheme (AlgebraicGeometry.Picard.SchemeComparison.fiberOver f x.base)).mapIso
      ((asIso (Modules.pullbackPushforwardAdjunction c).counit).app
        ((Modules.RestrictToScheme.extension
          (AlgebraicGeometry.Picard.SchemeComparison.fiberOver f x.base)).obj x.line)) ≪≫
      (Scheme.QCoh.inclusion _).mapIso
        (QCoh.schemeComparisonUnitIso
          (AlgebraicGeometry.Picard.SchemeComparison.fiberOver f x.base)
          ⟨x.line, schemeComparisonLine_quasicoherent f x⟩).symm
  exact e.isIso_hom

/-- The scheme-side unit lies over the identity and has the specified line component. -/
def schemePicardUnitHom (x : AlgebraicGeometry.Picard.Obj f) :
    x ⟶ picardSchemeComparisonObj f (schemeToSpacePicardComparisonObj f x) where
  base := 𝟙 x.base
  schemeMap := 𝟙 _
  schemeMap_fst := Category.id_comp _
  schemeMap_snd := by simp
  iso := (Scheme.Modules.pullbackId _).app _ ≪≫
    @asIso _ _ _ _ (schemePicardUnitLineHom f x) (schemePicardUnitLineHom_isIso f x)

@[simp] theorem schemePicardUnitHom_base (x : AlgebraicGeometry.Picard.Obj f) :
    (schemePicardUnitHom f x).base = 𝟙 x.base := rfl

/-- The canonical test triangle, compared to an arbitrary represented test triangle. -/
def spacePicardCounitBase
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    (schemeToSpacePicardComparisonObj f (picardSchemeComparisonObj f x)).σ ⟶ x.σ :=
  CostructuredArrow.homMk (𝟙 x.σ.left) (by
    apply NatTrans.ext
    funext T
    apply ConcreteCategory.hom_ext
    intro t
    exact (Over.mkIdTerminal (X := S)).hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The two specified geometric comparisons agree over this triangle. -/
theorem spacePicardCounit_fiber
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    AlgebraicGeometry.Picard.SchemeComparison.fiberComparison f x.σ.left ≫
      CohStack.fiberMap (schemeAsAlgebraicSpaceHom f) (spacePicardCounitBase f x) =
        representedFiberHom f x.σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, CohStack.fiberMap_fst,
      AlgebraicGeometry.Picard.SchemeComparison.fiberComparison_fst, representedFiberHom_fst]
    rfl
  · rw [Category.assoc, CohStack.fiberMap_snd, ← Category.assoc,
      AlgebraicGeometry.Picard.SchemeComparison.fiberComparison_snd, representedFiberHom_snd]
    change (ofOverFunctor S).map (representedFiberTest f x.σ) ≫
      (ofOverFunctor S).map (𝟙 x.σ.left) =
        (ofOverFunctor S).map (representedFiberTest f x.σ)
    exact (congrArg (fun k => (ofOverFunctor S).map (representedFiberTest f x.σ) ≫ k)
      ((ofOverFunctor S).map_id x.σ.left)).trans (Category.comp_id _)

/-- The space-side line component is the geometric unit followed by the inverse QCoh
counit. It uses the same geometric comparisons as the object and arrow formulas. -/
def spacePicardCounitLineHom
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    (Modules.pullback (CohStack.fiberMap (schemeAsAlgebraicSpaceHom f)
      (spacePicardCounitBase f x))).obj x.line ⟶
        (schemeToSpacePicardComparisonObj f (picardSchemeComparisonObj f x)).line :=
  let c := AlgebraicGeometry.Picard.SchemeComparison.fiberComparison f x.σ.left
  let h := CohStack.fiberMap (schemeAsAlgebraicSpaceHom f) (spacePicardCounitBase f x)
  let N : QCoh (ofOver (representedFiberBase f x.σ)) :=
    ⟨(Modules.pullback (representedFiberHom f x.σ)).obj x.line,
      representedFiberLine_isQuasicoherent f x.line x.invertible⟩
  (Modules.pullbackPushforwardAdjunction c).unit.app _ ≫
    (Modules.pushforward c).map
      ((Modules.pullbackCompIso c h).hom.app x.line ≫
        (eqToIso (congrArg Modules.pullback (spacePicardCounit_fiber f x))).hom.app x.line ≫
        (QCoh.inclusion _).map (QCoh.schemeComparisonCounitIso
          (representedFiberBase f x.σ) N).inv)

set_option backward.isDefEq.respectTransparency false in
theorem spacePicardCounitLineHom_isIso
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    IsIso (spacePicardCounitLineHom f x) := by
  let c := AlgebraicGeometry.Picard.SchemeComparison.fiberComparison f x.σ.left
  letI : IsIso c := representedFiberHom_isIso f
    (AlgebraicGeometry.Picard.SchemeComparison.test f x.σ.left)
  letI := comparisonPullback_isEquivalence c
  letI : IsIso (Modules.pullbackPushforwardAdjunction c).unit := inferInstance
  change IsIso ((Modules.pullbackPushforwardAdjunction c).unit.app _ ≫
    (Modules.pushforward c).map _)
  refine IsIso.comp_isIso' (inferInstance) ?_
  apply Functor.map_isIso

/-- The space-side counit has the canonical identity test map. -/
def spacePicardCounitHom
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    schemeToSpacePicardComparisonObj f (picardSchemeComparisonObj f x) ⟶ x :=
  AlgebraicSpace.Picard.homMk (spacePicardCounitBase f x)
    (@asIso _ _ _ _ (spacePicardCounitLineHom f x) (spacePicardCounitLineHom_isIso f x))

@[simp] theorem spacePicardCounitHom_base
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    (spacePicardCounitHom f x).base.left = 𝟙 x.σ.left := rfl

theorem schemePicardUnitHom_isIso (x : AlgebraicGeometry.Picard.Obj f) :
    IsIso (schemePicardUnitHom f x) := by
  letI := AlgebraicGeometry.Picard.p_isStack f
  let p := AlgebraicGeometry.Picard.p f
  letI : p.IsCartesian (𝟙 x.base) (schemePicardUnitHom f x) := by
    change p.IsCartesian (p.map (schemePicardUnitHom f x)) (schemePicardUnitHom f x)
    infer_instance
  letI : p.IsStronglyCartesian (𝟙 x.base) (schemePicardUnitHom f x) :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian p _ _
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso p (𝟙 x.base) (schemePicardUnitHom f x)

theorem spacePicardCounitHom_isIso
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    IsIso (spacePicardCounitHom f x) := by
  let p := AlgebraicSpace.Picard.p (schemeAsAlgebraicSpaceHom f)
  letI : p.IsCartesian (𝟙 x.σ.left) (spacePicardCounitHom f x) := by
    change p.IsCartesian (p.map (spacePicardCounitHom f x)) (spacePicardCounitHom f x)
    infer_instance
  letI : p.IsStronglyCartesian (𝟙 x.σ.left) (spacePicardCounitHom f x) :=
    Functor.IsFibered.isStronglyCartesian_of_isCartesian p _ _
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso p (𝟙 x.σ.left) (spacePicardCounitHom f x)

/-- Naturality for all arrows, using precisely the displayed unit components. -/
theorem schemePicardUnit_naturality
    {x y : AlgebraicGeometry.Picard.Obj f} (a : x ⟶ y) :
    a ≫ schemePicardUnitHom f y = schemePicardUnitHom f x ≫
      (picardSchemeComparison f).toFunctor.map
        ((schemeToSpacePicardComparison f).toFunctor.map a) := by
  sorry

/-- Naturality for all arrows, using precisely the displayed counit components. -/
theorem spacePicardCounit_naturality
    {x y : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)} (a : x ⟶ y) :
    (schemeToSpacePicardComparison f).toFunctor.map
        ((picardSchemeComparison f).toFunctor.map a) ≫ spacePicardCounitHom f y =
      spacePicardCounitHom f x ≫ a := by
  sorry

/-- Actual unit with fixed endpoints, constructed objectwise from the QCoh unit. -/
def schemePicardUnitIso :
    𝟭 (AlgebraicGeometry.Picard.Obj f) ≅
      (schemeToSpacePicardComparison f).toFunctor ⋙ (picardSchemeComparison f).toFunctor :=
  NatIso.ofComponents
    (fun x => @asIso _ _ _ _ (schemePicardUnitHom f x) (schemePicardUnitHom_isIso f x))
    (fun a => schemePicardUnit_naturality f a)

/-- Actual counit with fixed endpoints, constructed objectwise from the QCoh counit. -/
def spacePicardCounitIso :
    (picardSchemeComparison f).toFunctor ⋙ (schemeToSpacePicardComparison f).toFunctor ≅
      𝟭 (AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :=
  NatIso.ofComponents
    (fun x => @asIso _ _ _ _ (spacePicardCounitHom f x) (spacePicardCounitHom_isIso f x))
    (fun a => spacePicardCounit_naturality f a)

@[simp] theorem schemePicardUnitIso_base (x : AlgebraicGeometry.Picard.Obj f) :
    ((schemePicardUnitIso f).hom.app x).base = 𝟙 x.base := rfl

@[simp] theorem schemePicardUnitIso_line (x : AlgebraicGeometry.Picard.Obj f) :
    ((schemePicardUnitIso f).hom.app x).iso.hom =
      (Scheme.Modules.pullbackId _).hom.app _ ≫ schemePicardUnitLineHom f x := rfl

@[simp] theorem spacePicardCounitIso_base
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    ((spacePicardCounitIso f).hom.app x).base.left = 𝟙 x.σ.left := rfl

@[simp] theorem spacePicardCounitIso_line
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    ((spacePicardCounitIso f).hom.app x).iso.hom = spacePicardCounitLineHom f x := rfl

/-- Triangle identity for the specified scheme-to-space functor. -/
theorem schemePicardComparison_triangle_scheme (x : AlgebraicGeometry.Picard.Obj f) :
    (schemeToSpacePicardComparison f).toFunctor.map ((schemePicardUnitIso f).hom.app x) ≫
      (spacePicardCounitIso f).hom.app ((schemeToSpacePicardComparison f).toFunctor.obj x) =
        𝟙 ((schemeToSpacePicardComparison f).toFunctor.obj x) := by
  sorry

/-- Triangle identity for the specified space-to-scheme functor. -/
theorem schemePicardComparison_triangle_space
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    (schemePicardUnitIso f).hom.app ((picardSchemeComparison f).toFunctor.obj x) ≫
      (picardSchemeComparison f).toFunctor.map ((spacePicardCounitIso f).hom.app x) =
        𝟙 ((picardSchemeComparison f).toFunctor.obj x) := by
  sorry

/-- The unit is vertical for the based functor interface. -/
theorem schemePicardUnitIso_vertical (x : AlgebraicGeometry.Picard.Obj f) :
    (AlgebraicGeometry.Picard.p f).IsHomLift (𝟙 x.base)
      ((schemePicardUnitIso f).hom.app x) := by
  change (AlgebraicGeometry.Picard.p f).IsHomLift
    ((AlgebraicGeometry.Picard.p f).map ((schemePicardUnitIso f).hom.app x)) _
  infer_instance

/-- The counit is vertical for the based functor interface. -/
theorem spacePicardCounitIso_vertical
    (x : AlgebraicSpace.Picard.Obj (schemeAsAlgebraicSpaceHom f)) :
    (AlgebraicSpace.Picard.p (schemeAsAlgebraicSpaceHom f)).IsHomLift (𝟙 x.σ.left)
      ((spacePicardCounitIso f).hom.app x) := by
  change (AlgebraicSpace.Picard.p (schemeAsAlgebraicSpaceHom f)).IsHomLift
    ((AlgebraicSpace.Picard.p (schemeAsAlgebraicSpaceHom f)).map
      ((spacePicardCounitIso f).hom.app x)) _
  infer_instance

open scoped BasedFunctor

/-- Unit over the base with both functors fixed. -/
def schemePicardBasedUnitIso :
    𝟭 (BasedCategory.ofFunctor (AlgebraicGeometry.Picard.p f)) ≅
      (schemeToSpacePicardComparison f).toBasedFunctor ⋙
        (picardSchemeComparison f).toBasedFunctor :=
  BasedNatIso.mkNatIso (schemePicardUnitIso f) (schemePicardUnitIso_vertical f)

/-- Counit over the base with both functors fixed. -/
def spacePicardBasedCounitIso :
    (picardSchemeComparison f).toBasedFunctor ⋙
      (schemeToSpacePicardComparison f).toBasedFunctor ≅
        𝟭 (BasedCategory.ofFunctor (AlgebraicSpace.Picard.p (schemeAsAlgebraicSpaceHom f))) :=
  BasedNatIso.mkNatIso (spacePicardCounitIso f) (spacePicardCounitIso_vertical f)

/-- The represented Picard comparison is an equivalence with the specified reverse functor. -/
theorem picardSchemeComparison_isEquivalence :
    (picardSchemeComparison f).toBasedFunctor.IsEquivalence :=
  BasedFunctor.IsEquivalence.mk' (schemeToSpacePicardComparison f).toBasedFunctor
    (spacePicardBasedCounitIso f).symm (schemePicardBasedUnitIso f).symm

/-- The specified reverse functor is an equivalence over the test-scheme base. -/
theorem schemeToSpacePicardComparison_isEquivalence :
    (schemeToSpacePicardComparison f).toBasedFunctor.IsEquivalence :=
  BasedFunctor.IsEquivalence.mk' (picardSchemeComparison f).toBasedFunctor
    (schemePicardBasedUnitIso f) (spacePicardBasedCounitIso f)

/-- Compatibility with the old existence API, witnessed by the specified reverse functor. -/
theorem picardSchemeComparison_reverse_exists :
    ∃ F : CartesianBasedFunctor (AlgebraicGeometry.picardStack f).p
        (AlgebraicGeometry.AlgebraicSpace.picardStack (schemeAsAlgebraicSpaceHom f)).p,
      F.toBasedFunctor.IsEquivalence :=
  ⟨schemeToSpacePicardComparison f, schemeToSpacePicardComparison_isEquivalence f⟩

end AlgebraicGeometry.AlgebraicSpace.Picard
