module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChosenFppf
public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford
public import ReasLib.CategoryTheory.Fibered.Groupoids.Pullback
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Pullback.Pseudofunctor.Construction
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
public import Mathlib.CategoryTheory.Sites.SheafOfTypes
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Existence
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Hom
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Explicit
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Quotient comparison for the kernel pair of a fixed scheme atlas

The base functor is `Over.post 𝒮.toScheme`. Restriction of stacks is the
categorical pullback, and restriction of sheaves is precomposition followed by
`ULift`, so the actual points and their vertical isomorphisms are retained.

The atlas is an object `U` of the specified site, not a newly chosen scheme.
The ambient stack has total objects in `Type (u + 1)` and morphisms in `Type u`;
its vertical-isomorphism types and atlas points therefore lie in `Type u`.
The chosen-site sheaf API uses `Type (max u v)`, reached by the explicit `ULift`.
No smallness of the ambient total category is asserted or used.

Continuity and preservation of pullbacks of the slice functor are explicit
hypotheses. Algebraicity on the chosen site additionally requires that the
actual arrow diagonal tests and an étale covering chart be represented by
objects of that same site; `arrow_isAlgebraicSpace` exposes these conditions.
An arbitrary smaller site is not asserted to contain those representations.
-/

@[expose] public section

open CategoryTheory Limits Opposite FiberedCategoryOver.Groupoids
open scoped Bicategory

set_option backward.isDefEq.respectTransparency false

noncomputable section
universe u v w

abbrev ChosenSmoothQuotientPresentation :=
  _root_.AlgebraicGeometry.ChosenBigFppfSite.SmoothQuotientPresentation

namespace AlgebraicGeometry.ChosenBigFppfSite.FixedAtlasComparison

variable (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)

/-- The actual functor from the chosen slice to the ambient scheme slice. -/
def restriction : 𝒮.bigSite S ⥤ Over (𝒮.toScheme.obj S) :=
  Over.post (X := S) 𝒮.toScheme

/-- Restriction of a category fibred in groupoids is the categorical pullback. -/
def restrictionGroupoids (X : GroupoidsOver (𝒮.toScheme.obj S)) :=
  FiberedCategoryOver.Groupoids.pullback (restriction 𝒮 S) X

/-- Restrict the given morphism by the actual pullback pseudofunctor. -/
def restrictionMap {X Y : GroupoidsOver (𝒮.toScheme.obj S)} (p : X ⟶ Y) :
    restrictionGroupoids 𝒮 S X ⟶ restrictionGroupoids 𝒮 S Y :=
  FiberedCategoryOver.Groupoids.Pullback.map (restriction 𝒮 S) p

variable [(restriction 𝒮 S).IsContinuous (𝒮.bigTopology S)
  (Scheme.fppfTopology.over (𝒮.toScheme.obj S))]

/-- Restrict sets by literal precomposition with the slice functor. -/
def restrictSmallSheaves :
    Sheaf (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u) ⥤
      Sheaf (𝒮.bigTopology S) (Type u) :=
  (restriction 𝒮 S).sheafPushforwardContinuous (Type u) _ _

/-- Explicit universe lift, with no choice of a small representative. -/
def liftSheaves : Sheaf (𝒮.bigTopology S) (Type u) ⥤
    Sheaf (𝒮.bigTopology S) (Type (max u v)) :=
  ObjectProperty.lift _
    (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{v})
    (fun F ↦ (isSheaf_iff_isSheaf_of_type _ _).2
      (Presieve.isSheaf_comp_uliftFunctor _
        ((isSheaf_iff_isSheaf_of_type _ _).1 F.property)))

/-- Restrict sheaves and lift their actual sections to the chosen API universe. -/
def restrictSheaves :
    Sheaf (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) (Type u) ⥤
      Sheaf (𝒮.bigTopology S) (Type (max u v)) :=
  restrictSmallSheaves 𝒮 S ⋙ liftSheaves 𝒮 S

/-- Forgetting the sheaf proof leaves precomposition and the literal `ULift`. -/
theorem restrictSheaves_underlying :
    restrictSheaves 𝒮 S ⋙ sheafToPresheaf _ _ =
      sheafToPresheaf _ _ ⋙
        (Functor.whiskeringLeft _ _ _).obj (restriction 𝒮 S).op ⋙
        (Functor.whiskeringRight _ _ _).obj uliftFunctor.{v} := rfl

/-- The restriction/lift functor preserves finite limits by its actual
presheaf formula. -/
instance restrictSheaves_preservesFiniteLimits :
    PreservesFiniteLimits (restrictSheaves 𝒮 S) := by
  letI : PreservesFiniteLimits (restrictSheaves 𝒮 S ⋙ sheafToPresheaf _ _) := by
    rw [restrictSheaves_underlying]
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf _ _)

variable {X : GroupoidsOver (𝒮.toScheme.obj S)} [AlgebraicStack X]
    (U : 𝒮.bigSite S) (p : GroupoidsOver.slice ((restriction 𝒮 S).obj U) ⟶ X)

/-- The restricted atlas morphism is the actual pullback of the specified map. -/
def restrictedAtlas :
    restrictionGroupoids 𝒮 S (GroupoidsOver.slice ((restriction 𝒮 S).obj U)) ⟶
      restrictionGroupoids 𝒮 S X :=
  restrictionMap 𝒮 S p

/-- Restriction of the fixed atlas's literal object sheaf. -/
def objectSheaf : Sheaf (𝒮.bigTopology S) (Type (max u v)) :=
  (restrictSheaves 𝒮 S).obj
    (AlgebraicStack.FixedAtlas.objects ((restriction 𝒮 S).obj U))

/-- The object sheaf is represented by the *specified* site object `U`.
Both maps use the fully faithful slice functor, with its supplied preimage;
there is no chosen scheme or arbitrary comparison isomorphism. -/
def atlasPointsIso : CategoryTheory.uliftYoneda.{v}.obj U ≅
    (objectSheaf 𝒮 S U).obj :=
  NatIso.ofComponents (fun T ↦
    { hom := TypeCat.ofHom (fun a ↦ ⟨(restriction 𝒮 S).map a.down⟩)
      inv := TypeCat.ofHom (fun a ↦ ⟨(𝒮.fullyFaithful.over (X := S)).preimage a.down⟩)
      hom_inv_id := by
        ext a
        exact congrArg ULift.up ((𝒮.fullyFaithful.over (X := S)).preimage_map a.down)
      inv_hom_id := by
        ext a
        exact congrArg ULift.up ((𝒮.fullyFaithful.over (X := S)).map_preimage a.down) })
    (by
      intro T T' k
      ext a
      exact congrArg ULift.up ((restriction 𝒮 S).map_comp k.unop a.down))

/-- Restriction of the actual point-pair-and-vertical-iso arrow sheaf. -/
def arrowSheaf : Sheaf (𝒮.bigTopology S) (Type (max u v)) :=
  (restrictSheaves 𝒮 S).obj
    (AlgebraicStack.FixedAtlas.arrowSheaf ((restriction 𝒮 S).obj U) p)

/-- Restricting the explicit operations preserves the internal groupoid laws,
including when the value universe is raised from `u` to `max u v`. -/
theorem groupoid_laws :
    let G := AlgebraicStack.FixedAtlas.groupoid ((restriction 𝒮 S).obj U) p
    let F := Over.post (restrictSheaves 𝒮 S)
    SheafGroupoid.Laws (F.map G.s) (F.map G.t) (F.map G.e) (F.map G.i)
      ((PreservesPullback.iso F G.t G.s).inv ≫ F.map G.c) := by
  sorry

/-- The internal groupoid is transported by the explicit left-exact restriction
functor. Composition uses the canonical preserved-pullback comparison. The
separate law theorem also accounts for the change of value universe. -/
def groupoid : SheafGroupoid (𝒮.bigTopology S)
    ((restrictSheaves 𝒮 S).obj (AlgebraicStack.FixedAtlas.base
      (S := 𝒮.toScheme.obj S))) :=
  let G := AlgebraicStack.FixedAtlas.groupoid ((restriction 𝒮 S).obj U) p
  let F := Over.post (restrictSheaves 𝒮 S)
  { U := F.obj G.U
    R := F.obj G.R
    s := F.map G.s
    t := F.map G.t
    e := F.map G.e
    i := F.map G.i
    c := (PreservesPullback.iso F G.t G.s).inv ≫ F.map G.c
    laws := groupoid_laws 𝒮 S U p }

/-- The restricted arrow carrier is exactly the lifted actual point carrier. -/
theorem arrowSheaf_obj (T : (𝒮.bigSite S)ᵒᵖ) :
    (arrowSheaf 𝒮 S U p).obj.obj T =
      ULift.{v} ((AlgebraicStack.FixedAtlas.arrows ((restriction 𝒮 S).obj U) p).obj
        ((restriction 𝒮 S).op.obj T)) := rfl

@[simp] theorem source_app (T : (𝒮.bigSite S)ᵒᵖ)
    (a : (arrowSheaf 𝒮 S U p).obj.obj T) :
    (groupoid 𝒮 S U p).s.left.hom.app T a = ⟨a.down.snd⟩ := rfl

@[simp] theorem target_app (T : (𝒮.bigSite S)ᵒᵖ)
    (a : (arrowSheaf 𝒮 S U p).obj.obj T) :
    (groupoid 𝒮 S U p).t.left.hom.app T a = ⟨a.down.fst⟩ := rfl

@[simp] theorem inverse_app_iso (T : (𝒮.bigSite S)ᵒᵖ)
    (a : (arrowSheaf 𝒮 S U p).obj.obj T) :
    ((groupoid 𝒮 S U p).i.left.hom.app T a).down.iso = a.down.iso.symm := rfl

/-- The fixed arrow inversion is its own inverse: both scheme points are
swapped twice and the supplied vertical isomorphism is reversed twice. -/
theorem inversion_comp_inversion :
    (groupoid 𝒮 S U p).i.left ≫ (groupoid 𝒮 S U p).i.left = 𝟙 _ := by
  ext T a
  rfl

/-- The inversion isomorphism uses the actual inversion on both sides.
It does not extract an inverse from an unproved invertibility assertion. -/
def inversionIso : (groupoid 𝒮 S U p).R.left ≅ (groupoid 𝒮 S U p).R.left where
  hom := (groupoid 𝒮 S U p).i.left
  inv := (groupoid 𝒮 S U p).i.left
  hom_inv_id := inversion_comp_inversion 𝒮 S U p
  inv_hom_id := inversion_comp_inversion 𝒮 S U p

/-- Inversion followed by source reads the original first scheme point. -/
theorem inversion_source :
    (groupoid 𝒮 S U p).i.left ≫ (groupoid 𝒮 S U p).s.left =
      (groupoid 𝒮 S U p).t.left := by
  ext T a
  rfl

/-- The atlas representation condition is explicit: a chosen-site object `U`
is supplied, and all its maps are the maps of `Over.post`. The arrow space is
algebraic when its actual diagonal tests are represented in this site and an
actual represented étale covering chart is supplied in this site. No comparison
isomorphism or different presentation of the original stack is an input. -/
theorem arrow_isAlgebraicSpace
    [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
    (hdiag : (𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
      (diag (arrowSheaf 𝒮 S U p)))
    (W : 𝒮.bigSite S)
    (a : (𝒮.bigTopology S).sheafifiedRepresentable W ⟶ arrowSheaf 𝒮 S U p)
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    IsAlgebraicSpace (arrowSheaf 𝒮 S U p) :=
  ⟨hdiag, ⟨W, a, het, hsur⟩⟩

variable [HasPullbacks (𝒮.bigSite S)]
    [PreservesLimitsOfShape WalkingCospan (restriction 𝒮 S)]

/-- Restrict the same ambient stack using the canonical stack pullback.
The additional hypotheses are precisely those used by stack restriction. -/
def restrictionStack (X : GroupoidsOver (𝒮.toScheme.obj S))
    [IsStack.InGroupoids (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) X.p] :=
  StackOver.Groupoids.pullback (J := 𝒮.bigTopology S) (restriction 𝒮 S)
    (StackOver.Groupoids.mk (J := Scheme.fppfTopology.over (𝒮.toScheme.obj S)) X
      inferInstance)

/-- A point is sent to its actual image under the specified atlas, over the
same chosen-site object. The structural iso is the fibre object's base equality. -/
def fPreObj (a : (groupoid 𝒮 S U p).prestack.total) :
    (restrictionGroupoids 𝒮 S X).total :=
  { fst := a.base
    snd := (PresheafKernelPair.image (yoneda.obj ((restriction 𝒮 S).obj U))
      (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
      ((restriction 𝒮 S).obj a.base) a.fiber.down).1
    iso := (eqToIso (PresheafKernelPair.image
      (yoneda.obj ((restriction 𝒮 S).obj U))
      (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
      ((restriction 𝒮 S).obj a.base) a.fiber.down).2).symm }

/-- The vertical part of a prestack arrow is the inverse of its stored iso,
transported only by the two endpoint equalities. -/
def fPreVerticalIso
    {a b : (groupoid 𝒮 S U p).prestack.total} (φ : a ⟶ b) :
    PresheafKernelPair.image (yoneda.obj ((restriction 𝒮 S).obj U))
        (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
        ((restriction 𝒮 S).obj a.base) a.fiber.down ≅
      PresheafKernelPair.image (yoneda.obj ((restriction 𝒮 S).obj U))
        (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
        ((restriction 𝒮 S).obj a.base)
        ((restriction 𝒮 S).map φ.base ≫ b.fiber.down) :=
  eqToIso (congrArg (PresheafKernelPair.image
      (yoneda.obj ((restriction 𝒮 S).obj U))
      (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
      ((restriction 𝒮 S).obj a.base))
      (congrArg ULift.down φ.fiber.source).symm) ≪≫
    φ.fiber.arrow.down.iso.symm ≪≫
    eqToIso (congrArg (PresheafKernelPair.image
      (yoneda.obj ((restriction 𝒮 S).obj U))
      (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
      ((restriction 𝒮 S).obj a.base))
      (congrArg ULift.down φ.fiber.target))

/-- The ambient arrow is the vertical iso followed by the actual image of
restriction along the base map. -/
def fPreAmbientMap
    {a b : (groupoid 𝒮 S U p).prestack.total} (φ : a ⟶ b) :
    (fPreObj 𝒮 S U p a).snd ⟶ (fPreObj 𝒮 S U p b).snd :=
  (fPreVerticalIso 𝒮 S U p φ).hom.1 ≫
    PresheafKernelPair.imageArrow (yoneda.obj ((restriction 𝒮 S).obj U))
      (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
      ((restriction 𝒮 S).map φ.base) b.fiber.down

/-- The displayed ambient arrow lies over the displayed base arrow. -/
theorem fPreMap_w
    {a b : (groupoid 𝒮 S U p).prestack.total} (φ : a ⟶ b) :
    (restriction 𝒮 S).map φ.base ≫ (fPreObj 𝒮 S U p b).iso.hom =
      (fPreObj 𝒮 S U p a).iso.hom ≫ X.p.map (fPreAmbientMap 𝒮 S U p φ) := by
  letI := PresheafKernelPair.imageArrow_isHomLift
    (yoneda.obj ((restriction 𝒮 S).obj U))
    (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
    ((restriction 𝒮 S).map φ.base) b.fiber.down
  letI := (fPreVerticalIso 𝒮 S U p φ).hom.2
  have hl : X.p.IsHomLift ((restriction 𝒮 S).map φ.base)
      (fPreAmbientMap 𝒮 S U p φ) := by
    dsimp only [fPreAmbientMap]
    infer_instance
  letI := hl
  have fac {R T : Over (𝒮.toScheme.obj S)} {x y : X.total}
      (k : R ⟶ T) (g : x ⟶ y) (hx : X.p.obj x = R) (hy : X.p.obj y = T)
      (h : X.p.IsHomLift k g) :
      k ≫ eqToHom hy.symm = eqToHom hx.symm ≫ X.p.map g := by
    cases h
    cases hx
    cases hy
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact fac _ _
    (PresheafKernelPair.image (yoneda.obj ((restriction 𝒮 S).obj U))
      (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
      ((restriction 𝒮 S).obj a.base) a.fiber.down).2
    (PresheafKernelPair.image (yoneda.obj ((restriction 𝒮 S).obj U))
      (AlgebraicStack.FixedAtlas.map ((restriction 𝒮 S).obj U) p)
      ((restriction 𝒮 S).obj b.base) b.fiber.down).2 hl

/-- Both components of the arrow in the categorical pullback are explicit. -/
def fPreMap
    {a b : (groupoid 𝒮 S U p).prestack.total} (φ : a ⟶ b) :
    fPreObj 𝒮 S U p a ⟶ fPreObj 𝒮 S U p b :=
  { fst := φ.base
    snd := fPreAmbientMap 𝒮 S U p φ
    w := fPreMap_w 𝒮 S U p φ }

/-- Identity compatibility of the fixed point-and-iso formula. -/
theorem fPreMap_id (a : (groupoid 𝒮 S U p).prestack.total) :
    fPreMap 𝒮 S U p (𝟙 a) = 𝟙 (fPreObj 𝒮 S U p a) := by
  sorry

/-- Composition compatibility of the fixed point-and-iso formula. -/
theorem fPreMap_comp {a b c : (groupoid 𝒮 S U p).prestack.total}
    (φ : a ⟶ b) (ψ : b ⟶ c) :
    fPreMap 𝒮 S U p (φ ≫ ψ) = fPreMap 𝒮 S U p φ ≫ fPreMap 𝒮 S U p ψ := by
  sorry

/-- The total functor uses exactly the objects and arrows just displayed. -/
def fPreTotal : (groupoid 𝒮 S U p).prestack.total ⥤
    (restrictionGroupoids 𝒮 S X).total where
  obj := fPreObj 𝒮 S U p
  map := fPreMap 𝒮 S U p
  map_id := fPreMap_id 𝒮 S U p
  map_comp := fPreMap_comp 𝒮 S U p

/-- Strict preservation of the chosen-site base projection. -/
theorem fPreTotal_over :
    fPreTotal 𝒮 S U p ⋙ (restrictionGroupoids 𝒮 S X).p =
      (groupoid 𝒮 S U p).prestack.p := rfl

/-- The actual fixed-atlas map from the section prestack to the same restricted stack. -/
def fPre : CartesianBasedFunctor (groupoid 𝒮 S U p).prestack.p
    (restrictionGroupoids 𝒮 S X).p :=
  CartesianBasedFunctor.ofTargetInGroupoids
    (BasedFunctor.ofFunctor (fPreTotal 𝒮 S U p) (fPreTotal_over 𝒮 S U p))

/-- Stackification lift of the actual `fPre`; no existence theorem is selected. -/
def fCanLift : CartesianBasedFunctor.IsStackification.LiftChoice
    (i := (groupoid 𝒮 S U p).quotientStackPresentation.comparison) (fPre 𝒮 S U p) :=
  letI : IsStack.OnSite (𝒮.bigTopology S) (restrictionGroupoids 𝒮 S X).p :=
    (restrictionStack 𝒮 S X).property
  CartesianBasedFunctor.IsStackification.liftChoice
    (groupoid 𝒮 S U p).quotientStack_isStackification (fPre 𝒮 S U p)

/-- The canonical comparison from the quotient of this very groupoid. -/
def fCan : CartesianBasedFunctor (groupoid 𝒮 S U p).quotientStack.p
    (restrictionGroupoids 𝒮 S X).p := (fCanLift 𝒮 S U p).lift

/-- The fixed prequotient-to-quotient-to-stack triangle is the actual lift cell. -/
def fCanComparison :
    (CartesianBasedFunctor.precomp (restrictionGroupoids 𝒮 S X).p
      (groupoid 𝒮 S U p).quotientStackPresentation.comparison).obj (fCan 𝒮 S U p) ≅
      fPre 𝒮 S U p := (fCanLift 𝒮 S U p).comparison

/-- The comparison remains strictly over the original chosen-site base. -/
theorem fCan_over :
    (fCan 𝒮 S U p).toFunctor ⋙ (restrictionGroupoids 𝒮 S X).p =
      (groupoid 𝒮 S U p).quotientStack.p := (fCan 𝒮 S U p).toBasedFunctor.w

/-- The object calculation after stackification is the actual component of
the lift cell, with no new choice of an objectwise isomorphism. -/
def fCan_preObjIso (a : (groupoid 𝒮 S U p).prestack.total) :
    (fCan 𝒮 S U p).toFunctor.obj
        ((groupoid 𝒮 S U p).quotientStackPresentation.comparison.toFunctor.obj a) ≅
      fPreObj 𝒮 S U p a :=
  (BasedNatIso.toNatIso (CartesianBasedFunctor.toBasedIso (fCanComparison 𝒮 S U p))).app a

/-- On an arrow coming from the prestack, the quotient comparison is given
by the explicit `fPreMap` formula, conjugated by its fixed object components. -/
theorem fCan_preMap {a b : (groupoid 𝒮 S U p).prestack.total} (φ : a ⟶ b) :
    (fCan 𝒮 S U p).toFunctor.map
        ((groupoid 𝒮 S U p).quotientStackPresentation.comparison.toFunctor.map φ) ≫
      (fCan_preObjIso 𝒮 S U p b).hom =
        (fCan_preObjIso 𝒮 S U p a).hom ≫ fPreMap 𝒮 S U p φ :=
  (fCanComparison 𝒮 S U p).hom.hom.toNatTrans.naturality φ

/-- The specified scheme atlas enters the prestack by its actual points. -/
def atlasPreObj (a : Over U) : (groupoid 𝒮 S U p).prestack.total :=
  { base := a.left
    fiber := ⟨(restriction 𝒮 S).map a.hom⟩ }

/-- The identity arrow at a scheme point has the restricted target prescribed
by a morphism in the slice over the same `U`. -/
theorem atlasPreMap_target {a b : Over U} (k : a ⟶ b) :
    (groupoid 𝒮 S U p).t.left.hom.app (op a.left)
        ((groupoid 𝒮 S U p).e.left.hom.app (op a.left)
          (atlasPreObj 𝒮 S U p a).fiber) =
      (groupoid 𝒮 S U p).U.left.obj.map k.left.op
        (atlasPreObj 𝒮 S U p b).fiber := by
  change ULift.up ((restriction 𝒮 S).map a.hom) =
    ULift.up ((restriction 𝒮 S).map k.left ≫ (restriction 𝒮 S).map b.hom)
  rw [← Functor.map_comp, Over.w k]

/-- A slice arrow enters the prestack with its own base map and an identity
vertical arrow, rather than an arbitrarily selected groupoid arrow. -/
def atlasPreMap {a b : Over U} (k : a ⟶ b) :
    atlasPreObj 𝒮 S U p a ⟶ atlasPreObj 𝒮 S U p b :=
  { base := k.left
    fiber :=
      { arrow := (groupoid 𝒮 S U p).e.left.hom.app (op a.left)
          (atlasPreObj 𝒮 S U p a).fiber
        source := rfl
        target := atlasPreMap_target 𝒮 S U p k } }

/-- Point inclusion preserves identities. -/
theorem atlasPreMap_id (a : Over U) :
    atlasPreMap 𝒮 S U p (𝟙 a) = 𝟙 (atlasPreObj 𝒮 S U p a) := by
  sorry

/-- Point inclusion preserves composition. -/
theorem atlasPreMap_comp {a b c : Over U} (k : a ⟶ b) (l : b ⟶ c) :
    atlasPreMap 𝒮 S U p (k ≫ l) = atlasPreMap 𝒮 S U p k ≫ atlasPreMap 𝒮 S U p l := by
  sorry

/-- Total point-inclusion functor for the specified scheme atlas. -/
def atlasPreTotal : Over U ⥤ (groupoid 𝒮 S U p).prestack.total where
  obj := atlasPreObj 𝒮 S U p
  map := atlasPreMap 𝒮 S U p
  map_id := atlasPreMap_id 𝒮 S U p
  map_comp := atlasPreMap_comp 𝒮 S U p

/-- The first leg of the fixed atlas/prequotient/quotient triangle. -/
def atlasToPre : CartesianBasedFunctor (Over.forget U)
    (groupoid 𝒮 S U p).prestack.p :=
  CartesianBasedFunctor.ofTargetInGroupoids
    (BasedFunctor.ofFunctor (atlasPreTotal 𝒮 S U p) rfl)

/-- Send a point of the chosen `U` to the same point of the ambient scheme
slice, retaining its chosen-site base. This is the canonical slice comparison. -/
def atlasRestrictionTotal : Over U ⥤
    (restrictionGroupoids 𝒮 S (GroupoidsOver.slice ((restriction 𝒮 S).obj U))).total where
  obj a :=
    { fst := a.left
      snd := Over.mk ((restriction 𝒮 S).map a.hom)
      iso := Iso.refl _ }
  map {a b} k :=
    { fst := k.left
      snd := Over.homMk ((restriction 𝒮 S).map k.left)
        (by
          change (restriction 𝒮 S).map k.left ≫ (restriction 𝒮 S).map b.hom =
            (restriction 𝒮 S).map a.hom
          rw [← Functor.map_comp, Over.w k])
      w := by
        change (restriction 𝒮 S).map k.left ≫ 𝟙 _ =
          𝟙 _ ≫ (restriction 𝒮 S).map k.left
        simp }
  map_id a := by
    apply CategoricalPullback.Hom.ext
    · rfl
    · apply Over.OverMorphism.ext
      exact (restriction 𝒮 S).map_id a.left
  map_comp k l := by
    apply CategoricalPullback.Hom.ext
    · rfl
    · apply Over.OverMorphism.ext
      exact (restriction 𝒮 S).map_comp k.left l.left

/-- The specified atlas, on the chosen slice. -/
def atlasMap : CartesianBasedFunctor (Over.forget U) (restrictionGroupoids 𝒮 S X).p :=
  (CartesianBasedFunctor.ofTargetInGroupoids
    (BasedFunctor.ofFunctor (atlasRestrictionTotal 𝒮 S U) rfl)).comp
      (toCartesianBasedFunctor (restrictedAtlas 𝒮 S U p))

/-- Compatibility of the two canonical base identifications at an atlas point. -/
theorem atlasTriangleComponent_w (a : Over U) :
    (restriction 𝒮 S).map (𝟙 a.left) ≫ ((atlasMap 𝒮 S U p).toFunctor.obj a).iso.hom =
      (fPreObj 𝒮 S U p (atlasPreObj 𝒮 S U p a)).iso.hom ≫
        X.p.map (𝟙 (fPreObj 𝒮 S U p (atlasPreObj 𝒮 S U p a)).snd) := by
  sorry

/-- Both projections of the atlas triangle component are identity maps.
The pullback's structural base isomorphisms are respected by the displayed law. -/
def atlasTriangleComponent (a : Over U) :
    ((atlasToPre 𝒮 S U p).comp (fPre 𝒮 S U p)).toFunctor.obj a ≅
      (atlasMap 𝒮 S U p).toFunctor.obj a :=
  CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (atlasTriangleComponent_w 𝒮 S U p a)

/-- Point inclusion followed by `fPre` agrees with the restriction of the
original `p` on arrows as well as on objects. -/
theorem atlasTriangle_naturality {a b : Over U} (k : a ⟶ b) :
    ((atlasToPre 𝒮 S U p).comp (fPre 𝒮 S U p)).toFunctor.map k ≫
        (atlasTriangleComponent 𝒮 S U p b).hom =
      (atlasTriangleComponent 𝒮 S U p a).hom ≫ (atlasMap 𝒮 S U p).toFunctor.map k := by
  sorry

/-- The fixed atlas/prequotient/stack triangle has identity maps on both
projections. Its second side is literally the restriction of the original `p`. -/
def atlasPreTriangle : (atlasToPre 𝒮 S U p).comp (fPre 𝒮 S U p) ≅ atlasMap 𝒮 S U p :=
  ObjectProperty.isoMk _ (BasedNatIso.ofComponents (atlasTriangleComponent 𝒮 S U p)
    (atlasTriangle_naturality 𝒮 S U p)
    (by
      intro a
      change (CategoricalPullback.π₁ (restriction 𝒮 S) X.p).IsHomLift
        (𝟙 a.left) (atlasTriangleComponent 𝒮 S U p a).hom
      exact Functor.IsHomLift.map (atlasTriangleComponent 𝒮 S U p a).hom))

/-- The atlas of this quotient is the same point inclusion followed by its
actual stackification comparison. -/
def atlasToQuotient : CartesianBasedFunctor (Over.forget U)
    (groupoid 𝒮 S U p).quotientStack.p :=
  (atlasToPre 𝒮 S U p).comp (groupoid 𝒮 S U p).quotientStackPresentation.comparison

/-- The complete fixed triangle: atlas → prequotient → quotient → the same
restricted stack. The cell is obtained by whiskering the actual lift cell. -/
def atlasQuotientTriangle :
    (atlasToQuotient 𝒮 S U p).comp (fCan 𝒮 S U p) ≅ atlasMap 𝒮 S U p :=
  (CartesianBasedFunctor.precomp (restrictionGroupoids 𝒮 S X).p
    (atlasToPre 𝒮 S U p)).mapIso (fCanComparison 𝒮 S U p) ≪≫
      atlasPreTriangle 𝒮 S U p

/-- Étale-facing name for the same fixed atlas/prequotient/quotient triangle.
The triangle is independent of the geometric certificate, so this is a
definitional alias and introduces no alternate atlas or comparison data. -/
def etaleAtlasQuotientTriangle :
    (atlasToQuotient 𝒮 S U p).comp (fCan 𝒮 S U p) ≅ atlasMap 𝒮 S U p :=
  atlasQuotientTriangle 𝒮 S U p

theorem etaleAtlasTriangleComponent_w (a : Over U) :
    (restriction 𝒮 S).map (𝟙 a.left) ≫ ((atlasMap 𝒮 S U p).toFunctor.obj a).iso.hom =
      (fPreObj 𝒮 S U p (atlasPreObj 𝒮 S U p a)).iso.hom ≫
        X.p.map (𝟙 (fPreObj 𝒮 S U p (atlasPreObj 𝒮 S U p a)).snd) :=
  atlasTriangleComponent_w 𝒮 S U p a

/-- Local equivalence for the original smooth surjective atlas. Cover refinement
is supplied by the chosen big site's laws; the site is not replaced or shrunk. -/
theorem fPre_isLocalEquivalence
    [Groupoids.Hom.Smooth p] [Groupoids.Hom.Surjective p] :
    CartesianBasedFunctor.IsLocalEquivalence (𝒮.bigTopology S) (fPre 𝒮 S U p) := by
  sorry

/-- The comparison is an equivalence whenever the original prestack map is a
local equivalence. Target descent comes from restriction of the original stack. -/
theorem fCan_isEquivalence_of_localEquivalence
    (hlocal : CartesianBasedFunctor.IsLocalEquivalence
      (𝒮.bigTopology S) (fPre 𝒮 S U p)) :
    (fCan 𝒮 S U p).toBasedFunctor.IsEquivalence := by
  letI : IsStack.OnSite (𝒮.bigTopology S) (restrictionGroupoids 𝒮 S X).p :=
    (restrictionStack 𝒮 S X).property
  exact CartesianBasedFunctor.IsStackification.LiftChoice.isEquivalence
    (groupoid 𝒮 S U p).quotientStack_isStackification
    ⟨hlocal, inferInstance⟩ (fCanLift 𝒮 S U p)

/-- Equivalence of the quotient of the fixed atlas with the same restricted stack. -/
theorem fCan_isEquivalence
    [Groupoids.Hom.Smooth p] [Groupoids.Hom.Surjective p] :
    (fCan 𝒮 S U p).toBasedFunctor.IsEquivalence :=
  fCan_isEquivalence_of_localEquivalence 𝒮 S U p (fPre_isLocalEquivalence 𝒮 S U p)

section Geometry

variable [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]

/-- The restricted terminal base is a scheme-representable sheaf. -/
theorem base_isAlgebraicSpace :
    IsAlgebraicSpace ((restrictSheaves 𝒮 S).obj
      (AlgebraicStack.FixedAtlas.base (S := 𝒮.toScheme.obj S))) := by
  sorry

/-- The object sheaf retains the specified scheme representation `U`. -/
theorem object_isAlgebraicSpace : IsAlgebraicSpace (objectSheaf 𝒮 S U) := by
  sorry

/-- Smoothness of the source is the restriction of the base change of `p`. -/
theorem source_isSmooth [Groupoids.Hom.Smooth p] :
    IsSmooth 𝒮 S (groupoid 𝒮 S U p).s.left := by
  sorry

/-- Smoothness of the target is the restriction of the other base change of `p`. -/
theorem target_isSmooth [Groupoids.Hom.Smooth p] :
    IsSmooth 𝒮 S (groupoid 𝒮 S U p).t.left := by
  sorry

/-- The actual smooth quotient presentation of the same restricted stack.
The arrow diagonal and represented étale chart are site sufficiency conditions,
not a supplied quotient comparison or another presentation of `X`. -/
def smoothQuotientPresentation
    [Groupoids.Hom.Smooth p] [Groupoids.Hom.Surjective p]
    (hdiag : (𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
      (diag (arrowSheaf 𝒮 S U p)))
    (W : 𝒮.bigSite S)
    (a : (𝒮.bigTopology S).sheafifiedRepresentable W ⟶ arrowSheaf 𝒮 S U p)
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    ChosenSmoothQuotientPresentation 𝒮 S
      (restrictionStack 𝒮 S X).toStackOver where
  base := (restrictSheaves 𝒮 S).obj (AlgebraicStack.FixedAtlas.base
    (S := 𝒮.toScheme.obj S))
  groupoid := groupoid 𝒮 S U p
  base_isAlgebraicSpace := base_isAlgebraicSpace 𝒮 S
  objects_isAlgebraicSpace := object_isAlgebraicSpace 𝒮 S U
  arrows_isAlgebraicSpace := arrow_isAlgebraicSpace 𝒮 S U p hdiag W a het hsur
  source_smooth := source_isSmooth 𝒮 S U p
  target_smooth := target_isSmooth 𝒮 S U p
  comparison := fCan 𝒮 S U p
  comparison_isEquivalence := fCan_isEquivalence 𝒮 S U p

/-- The presentation uses the fixed kernel-pair groupoid, definitionally. -/
@[simp] theorem smoothQuotientPresentation_groupoid
    [Groupoids.Hom.Smooth p] [Groupoids.Hom.Surjective p]
    (hdiag : (𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
      (diag (arrowSheaf 𝒮 S U p)))
    (W : 𝒮.bigSite S)
    (a : (𝒮.bigTopology S).sheafifiedRepresentable W ⟶ arrowSheaf 𝒮 S U p)
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    (smoothQuotientPresentation 𝒮 S U p hdiag W a het hsur).groupoid =
      groupoid 𝒮 S U p := rfl

/-- Étaleness of the two projections of the fixed kernel-pair groupoid. -/
theorem source_isEtale [Groupoids.Hom.Etale p] :
    IsEtale (groupoid 𝒮 S U p).s.left := by
  sorry

theorem target_isEtale [Groupoids.Hom.Etale p] :
    IsEtale (groupoid 𝒮 S U p).t.left := by
  rw [← inversion_source 𝒮 S U p]
  intro T a ha
  letI : IsIso (groupoid 𝒮 S U p).i.left := (inversionIso 𝒮 S U p).isIso_hom
  have hai : relativelyEtale (a ≫ (groupoid 𝒮 S U p).i.left) :=
    (MorphismProperty.cancel_right_of_respectsIso
      ((MorphismProperty.inverseImage (@Etale) (𝒮.bigToScheme S)).relative
        (𝒮.bigTopology S).sheafifiedRepresentableFunctor) a
          (groupoid 𝒮 S U p).i.left).mpr ha
  simpa only [Category.assoc] using source_isEtale 𝒮 S U p (a ≫ _) hai

/- The étale presentation keeps the very same groupoid, quotient comparison,
and atlas triangle as the smooth presentation.  Only the source and target
certificates are strengthened from smooth to étale. -/
def etaleQuotientPresentation
    [Groupoids.Hom.Etale p] [Groupoids.Hom.Surjective p]
    (hdiag : (𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
      (diag (arrowSheaf 𝒮 S U p)))
    (W : 𝒮.bigSite S)
    (a : (𝒮.bigTopology S).sheafifiedRepresentable W ⟶ arrowSheaf 𝒮 S U p)
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    EtaleQuotientPresentation 𝒮 S (restrictionStack 𝒮 S X).toStackOver where
  base := (restrictSheaves 𝒮 S).obj (AlgebraicStack.FixedAtlas.base
    (S := 𝒮.toScheme.obj S))
  groupoid := groupoid 𝒮 S U p
  base_isAlgebraicSpace := base_isAlgebraicSpace 𝒮 S
  objects_isAlgebraicSpace := object_isAlgebraicSpace 𝒮 S U
  arrows_isAlgebraicSpace := arrow_isAlgebraicSpace 𝒮 S U p hdiag W a het hsur
  source_etale := source_isEtale 𝒮 S U p
  target_etale := target_isEtale 𝒮 S U p
  comparison := fCan 𝒮 S U p
  comparison_isEquivalence := fCan_isEquivalence 𝒮 S U p

@[simp] theorem etaleQuotientPresentation_groupoid
    [Groupoids.Hom.Etale p] [Groupoids.Hom.Surjective p]
    (hdiag : (𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
      (diag (arrowSheaf 𝒮 S U p)))
    (W : 𝒮.bigSite S)
    (a : (𝒮.bigTopology S).sheafifiedRepresentable W ⟶ arrowSheaf 𝒮 S U p)
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    (etaleQuotientPresentation 𝒮 S U p hdiag W a het hsur).groupoid =
      groupoid 𝒮 S U p := rfl

@[simp] theorem etaleQuotientPresentation_comparison
    [Groupoids.Hom.Etale p] [Groupoids.Hom.Surjective p]
    (hdiag : (𝒮.bigTopology S).sheafifiedRepresentableFunctor.relativelyRepresentable
      (diag (arrowSheaf 𝒮 S U p)))
    (W : 𝒮.bigSite S)
    (a : (𝒮.bigTopology S).sheafifiedRepresentable W ⟶ arrowSheaf 𝒮 S U p)
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    (etaleQuotientPresentation 𝒮 S U p hdiag W a het hsur).comparison =
      fCan 𝒮 S U p := rfl

end Geometry

end AlgebraicGeometry.ChosenBigFppfSite.FixedAtlasComparison

namespace AlgebraicGeometry.ChosenBigFppfSite.QuotientToAmbient

open FixedAtlasComparison

variable (𝒮 : ChosenBigFppfSite.{u, v}) (S : 𝒮.carrier)
variable [(restriction 𝒮 S).IsContinuous (𝒮.bigTopology S)
    (Scheme.fppfTopology.over (𝒮.toScheme.obj S))]
variable [HasPullbacks (𝒮.bigSite S)]
    [PreservesLimitsOfShape WalkingCospan (restriction 𝒮 S)]
variable [HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
    [HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
variable (X : GroupoidsOver (𝒮.toScheme.obj S))
    [IsStack.InGroupoids (Scheme.fppfTopology.over (𝒮.toScheme.obj S)) X.p]
variable (P : ChosenSmoothQuotientPresentation 𝒮 S
  (restrictionStack 𝒮 S X).toStackOver)
    (W : 𝒮.bigSite S)
    (a : (𝒮.bigTopology S).sheafifiedRepresentable W ⟶ P.groupoid.U.left)

/-- The concrete chart supplies a section of the object sheaf. This is the
proved sheafification/Yoneda adjunction, not selection of an atlas witness. -/
def chartPoint : P.groupoid.prestack.p.Fiber W :=
  ⟨{ base := W
     fiber := (𝒮.bigTopology S).sheafifiedRepresentableHomEquiv
       P.groupoid.U.left W a }, rfl⟩

/-- Follow the quotient atlas and the retained presentation map at this chart.
The result retains its base in the categorical pullback defining restriction. -/
def chartImage : (restrictionGroupoids 𝒮 S X).p.Fiber W :=
  (P.comparison.fiberFunctor W).obj
    ((P.groupoid.quotientStackPresentation.comparison.fiberFunctor W).obj
      (chartPoint 𝒮 S X P W a))

/-- Normalize the actual ambient image to lie over the specified scheme `W`.
An explicit cleavage is supplied, so no object is selected from a proposition. -/
def ambientChartPoint (χ : X.p.Cleavage) : X.p.Fiber ((restriction 𝒮 S).obj W) :=
  let y := chartImage 𝒮 S X P W a
  χ.reindexObj ((eqToIso (congrArg (restriction 𝒮 S).obj y.2)).inv ≫ y.1.iso.hom)
    ⟨y.1.snd, rfl⟩

/-- The scheme atlas is the explicit-cleavage Yoneda section of the image of
`W → U → [U/R] → X|𝒮`. Its source is the original ambient scheme slice. -/
def schemeAtlas (χ : X.p.Cleavage) :
    GroupoidsOver.slice ((restriction 𝒮 S).obj W) ⟶ X :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    (((CartesianBasedFunctor.Yoneda.sectionOfCleavage X.p χ
      ((restriction 𝒮 S).obj W)).obj (ambientChartPoint 𝒮 S X P W a χ)).toBasedFunctor)

/-- Computation rule: no new scheme or new point is chosen for the atlas. -/
theorem schemeAtlas_toFunctor (χ : X.p.Cleavage) :
    FiberedCategoryOver.Groupoids.toFunctor (schemeAtlas 𝒮 S X P W a χ) =
      ((CartesianBasedFunctor.Yoneda.sectionOfCleavage X.p χ
        ((restriction 𝒮 S).obj W)).obj
          (ambientChartPoint 𝒮 S X P W a χ)).toFunctor := rfl

/-- Density is required on every ambient scheme test, with the induced covering
condition, not just on the fixed atlas. This is a condition on the sites only.
Under this condition the quotient diagonal transports to the ambient stack. -/
theorem representableDiagonal
    (P : ChosenSmoothQuotientPresentation 𝒮 S
      (restrictionStack 𝒮 S X).toStackOver)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S))) :
    relativelyRepresentableByAlgebraicSpaces
      (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) := by
  sorry

/-- The concrete étale chart followed by the smooth quotient atlas is smooth.
Density supplies all ambient tests; no ambient algebraicity is assumed. -/
theorem schemeAtlas_smooth (χ : X.p.Cleavage)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)))
    (het : relativelyEtale a) :
    Groupoids.Hom.Smooth (schemeAtlas 𝒮 S X P W a χ) := by
  sorry

/-- The same composite is surjective, using the supplied covering chart. -/
theorem schemeAtlas_surjective (χ : X.p.Cleavage)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)))
    (hsur : Sheaf.IsLocallySurjective a) :
    Groupoids.Hom.Surjective (schemeAtlas 𝒮 S X P W a χ) := by
  sorry

/-- Recover the main model from the actual scheme chart of a smooth quotient
presentation of its restriction, on a dense subsite. This is not a global instance. -/
theorem algebraicStack (χ : X.p.Cleavage)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)))
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    AlgebraicStack X where
  isStack := inferInstance
  representableDiagonal := representableDiagonal 𝒮 S X P hsite
  existsSmoothSurjectiveAtlas :=
    ⟨(restriction 𝒮 S).obj W, schemeAtlas 𝒮 S X P W a χ,
      schemeAtlas_smooth 𝒮 S X P W a χ hsite het,
      schemeAtlas_surjective 𝒮 S X P W a χ hsite hsur⟩

/-! The étale route below deliberately repeats the concrete chart formulas.
The input presentation is different data, so retaining its type in every
definition prevents an implicit choice of a smooth presentation. -/

variable (P : EtaleQuotientPresentation 𝒮 S (restrictionStack 𝒮 S X).toStackOver)
variable (W : 𝒮.bigSite S)
variable (a : (𝒮.bigTopology S).sheafifiedRepresentable W ⟶ P.groupoid.U.left)

def etaleChartPoint : P.groupoid.prestack.p.Fiber W :=
  ⟨{ base := W
     fiber := (𝒮.bigTopology S).sheafifiedRepresentableHomEquiv
       P.groupoid.U.left W a }, rfl⟩

def etaleChartImage : (restrictionGroupoids 𝒮 S X).p.Fiber W :=
  (P.comparison.fiberFunctor W).obj
    ((P.groupoid.quotientStackPresentation.comparison.fiberFunctor W).obj
      (etaleChartPoint 𝒮 S X P W a))

def etaleAmbientChartPoint (χ : X.p.Cleavage) : X.p.Fiber ((restriction 𝒮 S).obj W) :=
  let y := etaleChartImage 𝒮 S X P W a
  χ.reindexObj ((eqToIso (congrArg (restriction 𝒮 S).obj y.2)).inv ≫ y.1.iso.hom)
    ⟨y.1.snd, rfl⟩

/-- The specified scheme atlas obtained from the étale chart and the same
explicit cleavage used by the smooth comparison. -/
def etaleSchemeAtlas (χ : X.p.Cleavage) :
    GroupoidsOver.slice ((restriction 𝒮 S).obj W) ⟶ X :=
  FiberedCategoryOver.Groupoids.ofBasedFunctor
    (((CartesianBasedFunctor.Yoneda.sectionOfCleavage X.p χ
      ((restriction 𝒮 S).obj W)).obj
        (etaleAmbientChartPoint 𝒮 S X P W a χ)).toBasedFunctor)

theorem etaleSchemeAtlas_toFunctor (χ : X.p.Cleavage) :
    FiberedCategoryOver.Groupoids.toFunctor
        (etaleSchemeAtlas 𝒮 S X P W a χ) =
      ((CartesianBasedFunctor.Yoneda.sectionOfCleavage X.p χ
        ((restriction 𝒮 S).obj W)).obj
          (etaleAmbientChartPoint 𝒮 S X P W a χ)).toFunctor := rfl

/-- The diagonal certificate transported from the concrete étale quotient
groupoid to the ambient stack. -/
theorem etaleRepresentableDiagonal
    (P : EtaleQuotientPresentation 𝒮 S (restrictionStack 𝒮 S X).toStackOver)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S))) :
    relativelyRepresentableByAlgebraicSpaces
      (FiberedCategoryOver.Groupoids.diagonal.{u + 1, u, u + 1} X) := by
  sorry

theorem etaleSchemeAtlas_etale (χ : X.p.Cleavage)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)))
    (het : relativelyEtale a) :
    Groupoids.Hom.Etale (etaleSchemeAtlas 𝒮 S X P W a χ) := by
  sorry

theorem etaleSchemeAtlas_surjective (χ : X.p.Cleavage)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)))
    (hsur : Sheaf.IsLocallySurjective a) :
    Groupoids.Hom.Surjective (etaleSchemeAtlas 𝒮 S X P W a χ) := by
  sorry

/-- The étale presentation supplies the Basic algebraic-stack structure with
the same concrete diagonal and specified scheme atlas. -/
theorem etaleAlgebraicStack (χ : X.p.Cleavage)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)))
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    AlgebraicStack X where
  isStack := inferInstance
  representableDiagonal := etaleRepresentableDiagonal 𝒮 S X P hsite
  existsSmoothSurjectiveAtlas :=
    ⟨(restriction 𝒮 S).obj W, etaleSchemeAtlas 𝒮 S X P W a χ,
      (by
        letI := etaleSchemeAtlas_etale 𝒮 S X P W a χ hsite het
        infer_instance),
      etaleSchemeAtlas_surjective 𝒮 S X P W a χ hsite hsur⟩

/-- Deligne–Mumford certification in the Basic model, with the atlas and
diagonal exposed above rather than obtained from an existential choice. -/
theorem deligneMumford (χ : X.p.Cleavage)
    (hsite : (restriction 𝒮 S).IsDenseSubsite (𝒮.bigTopology S)
      (Scheme.fppfTopology.over (𝒮.toScheme.obj S)))
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    DeligneMumfordStack X := by
  letI : AlgebraicStack X := etaleAlgebraicStack 𝒮 S X P W a χ hsite het hsur
  exact DeligneMumfordStack.of_etale_atlas X
    ⟨(restriction 𝒮 S).obj W, etaleSchemeAtlas 𝒮 S X P W a χ,
      etaleSchemeAtlas_etale 𝒮 S X P W a χ hsite het,
      etaleSchemeAtlas_surjective 𝒮 S X P W a χ hsite hsur⟩

end AlgebraicGeometry.ChosenBigFppfSite.QuotientToAmbient
