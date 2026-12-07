module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Precomposition
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Postcomposition
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Associator
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.StructureMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Quotient.Category

/-!
# Canonical comparison of quotient stacks of a group action

This module constructs the 1-morphism `F_p : [X/_p G] ⟶ [[X/G]]` on the
prestack of the action groupoid and the selected stackification extension
`F : [X/G] ⟶ [[X/G]]`.
-/

@[expose] public section

-- Exposed maps use private pullback side conditions and constructor laws.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupAlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace
open AlgebraicGeometry.QuotientStack.GroupAction
open CartesianMonoidalCategory MonoidalCategory
open Functor.IsFibered.InGroupoids.Stackification
open scoped CategoryTheory.MonObj MonoidalLeftAction
open scoped Bicategory
open scoped CategoryTheory.Pseudofunctor.CoGrothendieck

noncomputable section

universe u

namespace AlgebraicGeometry.QuotientStack.GroupAction

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/-- The morphism `b = π ∘ x : U ⟶ B` associated to a scheme-valued point of `X`. -/
def pointBase (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) : ofOver U ⟶ B :=
  x ≫ X.X.hom

/-- `pointBase` is postcomposition with the structure morphism of `X`. -/
theorem pointBase_eq (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) : pointBase G X x = x ≫ X.X.hom := rfl

/-- The unit of the slice over `U` has structure morphism the identity. -/
private theorem pointSection_w (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) :
    x ≫ X.X.hom = (𝟙_ (Over (ofOver U))).hom ≫ pointBase G X x := by
  simp [pointBase]

/-- The mediating map of `pointSection` lies over `U`. -/
private theorem pointSection_hom_w (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) :
    Limits.pullback.lift (C := AlgebraicSpace S) x (𝟙_ (Over (ofOver U))).hom
    (pointSection_w G X x) ≫
      ((Over.pullback (pointBase G X x)).obj X.X).hom =
    (𝟙_ (Over (ofOver U))).hom := by
  simp only [Over.pullback_obj_hom, pullback.lift_snd]

/-- The section of `X_U` associated to a scheme-valued point of `X`. -/
def pointSection (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) :
    𝟙_ (Over (ofOver U)) ⟶ (Over.pullback (pointBase G X x)).obj X.X :=
  Over.homMk
    (Limits.pullback.lift (C := AlgebraicSpace S) x (𝟙_ (Over (ofOver U))).hom
      (pointSection_w G X x))
    (pointSection_hom_w G X x)

/-- The map `a ∘ (id_G × x) : G_U ⟶ X_U` of the trivial torsor associated to `x`. -/
def trivialφ (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) :
    (GroupAlgebraicSpace.baseChange G (pointBase G X x)).X ⟶
      (pullbackAction (pointBase G X x) G X).X :=
  (ρ_ ((GroupAlgebraicSpace.baseChange G (pointBase G X x)).X)).inv ≫
    ((GroupAlgebraicSpace.baseChange G (pointBase G X x)).X ◁ pointSection G X x) ≫
      Functor.LaxMonoidal.μ (Over.pullback (pointBase G X x)) G.X X.X ≫
        (Over.pullback (pointBase G X x)).map γ[G.X, X.X]

/-- The regular `G_U`-action is an fppf torsor. -/
theorem regular_isTorsor (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) :
    IsStandardTorsor (GroupAlgebraicSpace.baseChange G (pointBase G X x))
      (CategoryTheory.Mod.regular (GroupAlgebraicSpace.baseChange G (pointBase G X x)).X) .fppf := by
  refine ⟨inferInstance, ?_⟩
  refine ⟨Precoverage.ZeroHypercover.singleton (𝟙 (ofOver U)) ?_, ?_⟩
  · change Presieve.singleton (𝟙 (ofOver U)) ∈ fppfPrecoverage S (ofOver U)
    exact Precoverage.mem_coverings_of_isIso _
  · intro i
    exact ⟨η[(GroupAlgebraicSpace.baseChange G (pointBase G X x)).X]⟩

/-- The map `trivialφ` is a morphism of `G_U`-actions. -/
theorem trivialφ_isEquivariant (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) :
    IsEquivariantMap (CategoryTheory.Mod.regular (GroupAlgebraicSpace.baseChange G (pointBase G X x)).X) (trivialφ G X x) := by
  let H := GroupAlgebraicSpace.baseChange G (pointBase G X x)
  let Y := pullbackAction (pointBase G X x) G X
  let s : 𝟙_ (Over (ofOver U)) ⟶ Y.X := pointSection G X x
  have hf : trivialφ G X x = (𝟙 H.X) • (toUnit H.X ≫ s) := by
    change (ρ_ H.X).inv ≫ (H.X ◁ s) ≫ γ[H.X, Y.X] =
      lift (𝟙 H.X) (toUnit H.X ≫ s) ≫ γ[H.X, Y.X]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  change μ[H.X] ≫ trivialφ G X x = (H.X ◁ trivialφ G X x) ≫ γ[H.X, Y.X]
  calc
    _ = ((fst H.X H.X) * snd H.X H.X) • (toUnit _ ≫ s) := by
      rw [hf]
      simp [ModObj.comp_smul, Hom.mul_def]
    _ = fst H.X H.X • (snd H.X H.X • (toUnit _ ≫ s)) := mul_smul _ _ _
    _ = _ := by
      have hs : snd H.X H.X ≫ trivialφ G X x =
          snd H.X H.X • (toUnit _ ≫ s) := by
        rw [hf]
        simp [ModObj.comp_smul]
      rw [← hs, Hom.smul_def, ← lift_whiskerLeft]
      simp

/-- The object `F_p(U, x)` of `[[X/G]]`: the trivial `G_U`-torsor with equivariant
map `a ∘ (id_G × x)`. -/
def trivialObj (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) : Obj G X :=
  ofTorsor U (pointBase G X x) (CategoryTheory.Mod.regular (GroupAlgebraicSpace.baseChange G (pointBase G X x)).X)
    (regular_isTorsor G X x) (trivialφ G X x) (trivialφ_isEquivariant G X x)

/-- The underlying scheme of `trivialObj` is `U`. -/
theorem trivialObj_U (G : GroupAlgebraicSpace B) (X : Action G) {U : Over S}
    (x : ofOver U ⟶ X.X.left) : (trivialObj G X x).U = U := rfl

/-- A scheme-valued point of `G` over `U` is a section of `G_U`. -/
private theorem sectionOf_w (G : GroupAlgebraicSpace B) {U : Over S} {b : ofOver U ⟶ B}
    (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    g ≫ G.X.hom = (𝟙_ (Over (ofOver U))).hom ≫ b := by
  simpa using hg

/-- The mediating map of `sectionOf` lies over `U`. -/
private theorem sectionOf_hom_w (G : GroupAlgebraicSpace B) {U : Over S} {b : ofOver U ⟶ B}
    (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    Limits.pullback.lift (C := AlgebraicSpace S) g (𝟙_ (Over (ofOver U))).hom (sectionOf_w G g hg) ≫
        (GroupAlgebraicSpace.baseChange G b).X.hom =
      (𝟙_ (Over (ofOver U))).hom := by
  change Limits.pullback.lift (C := AlgebraicSpace S) g (𝟙_ (Over (ofOver U))).hom _ ≫
      Limits.pullback.snd G.X.hom b = (𝟙_ (Over (ofOver U))).hom
  apply Limits.pullback.lift_snd

/-- The section of `G_U` associated to a scheme-valued point of `G` over `b`. -/
def sectionOf (G : GroupAlgebraicSpace B) {U : Over S} {b : ofOver U ⟶ B}
    (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    𝟙_ (Over (ofOver U)) ⟶ (GroupAlgebraicSpace.baseChange G b).X :=
  Over.homMk
    (Limits.pullback.lift (C := AlgebraicSpace S) g (𝟙_ (Over (ofOver U))).hom (sectionOf_w G g hg))
    (sectionOf_hom_w G g hg)

/-- Right multiplication by a section of `G_U`. -/
def rightMul (G : GroupAlgebraicSpace B) {U : Over S} {b : ofOver U ⟶ B}
    (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    (GroupAlgebraicSpace.baseChange G b).X ⟶ (GroupAlgebraicSpace.baseChange G b).X :=
  (ρ_ ((GroupAlgebraicSpace.baseChange G b).X)).inv ≫
    ((GroupAlgebraicSpace.baseChange G b).X ◁ sectionOf G g hg) ≫ μ[(GroupAlgebraicSpace.baseChange G b).X]

/-- The inverse section of `G_U` still lies over `b`. -/
theorem inv_section_w (G : GroupAlgebraicSpace B) {U : Over S} {b : ofOver U ⟶ B}
    (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    (g ≫ ι[G.X].left) ≫ G.X.hom = b := by
  calc
    (g ≫ ι[G.X].left) ≫ G.X.hom = g ≫ (ι[G.X].left ≫ G.X.hom) := by simp [Category.assoc]
    _ = g ≫ G.X.hom := by rw [Over.w (ι[G.X])]
    _ = b := hg

set_option backward.isDefEq.respectTransparency false in
/-- Inversion commutes with the section associated to a point after base change. -/
private theorem sectionOf_inv (G : GroupAlgebraicSpace B) {U : Over S}
    {b : ofOver U ⟶ B} (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    sectionOf G (g ≫ ι[G.X].left) (inv_section_w G g hg) = (sectionOf G g hg)⁻¹ := by
  change sectionOf G (g ≫ ι[G.X].left) (inv_section_w G g hg) =
    sectionOf G g hg ≫ (Over.pullback b).map ι[G.X]
  apply Over.OverMorphism.ext
  simp only [sectionOf, Over.comp_left, Over.homMk_left, Over.pullback_map_left]
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc]

/-- Right multiplication as multiplication of generalized points. -/
private theorem rightMul_eq (G : GroupAlgebraicSpace B) {U : Over S}
    {b : ofOver U ⟶ B} (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    rightMul G g hg = (𝟙 _) * (toUnit _ ≫ sectionOf G g hg) := by
  unfold rightMul
  rw [Hom.mul_def, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- Right multiplication followed by multiplication by the inverse is the identity. -/
private theorem rightMulIso_hom_inv_id (G : GroupAlgebraicSpace B)
    {U : Over S} {b : ofOver U ⟶ B}
    (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    rightMul G g hg ≫ rightMul G (g ≫ ι[G.X].left) (inv_section_w G g hg) =
      𝟙 (GroupAlgebraicSpace.baseChange G b).X := by
  rw [rightMul_eq G g hg,
    rightMul_eq G (g ≫ ι[G.X].left) (inv_section_w G g hg), sectionOf_inv G g hg]
  simp [MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]

/-- Right multiplication by the inverse followed by multiplication is the identity. -/
private theorem rightMulIso_inv_hom_id (G : GroupAlgebraicSpace B)
    {U : Over S} {b : ofOver U ⟶ B}
    (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    rightMul G (g ≫ ι[G.X].left) (inv_section_w G g hg) ≫ rightMul G g hg =
      𝟙 (GroupAlgebraicSpace.baseChange G b).X := by
  rw [rightMul_eq G (g ≫ ι[G.X].left) (inv_section_w G g hg),
    rightMul_eq G g hg, sectionOf_inv G g hg]
  simp [MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]

/-- Right multiplication by a section of `G_U` is an isomorphism. -/
def rightMulIso (G : GroupAlgebraicSpace B) {U : Over S} {b : ofOver U ⟶ B}
    (g : ofOver U ⟶ G.X.left) (hg : g ≫ G.X.hom = b) :
    (GroupAlgebraicSpace.baseChange G b).X ≅ (GroupAlgebraicSpace.baseChange G b).X where
  hom := rightMul G g hg
  inv := rightMul G (g ≫ ι[G.X].left) (inv_section_w G g hg)
  hom_inv_id := rightMulIso_hom_inv_id G g hg
  inv_hom_id := rightMulIso_inv_hom_id G g hg

/-- Right translation `R_{g⁻¹}` as an isomorphism of trivial `G_U`-torsors after
pullback along `f`. -/
def rightTranslation (G : GroupAlgebraicSpace B) (X : Action G) {U U' : Over S}
    (x : ofOver U ⟶ X.X.left) (x' : ofOver U' ⟶ X.X.left) (f : U ⟶ U')
    (g : ofOver U ⟶ G.X.left)
    (hb : pointBase G X x = ofOverMap f ≫ pointBase G X x')
    (hg : g ≫ G.X.hom = pointBase G X x) :
    (trivialObj G X x).P.X ≅
      (Over.pullback (ofOverMap f)).obj (trivialObj G X x').P.X :=
  (rightMulIso G g hg).symm ≪≫
    eqToIso (congrArg (fun t ↦ (Over.pullback t).obj G.X) hb) ≪≫
      (Over.pullbackComp (ofOverMap f) (pointBase G X x')).app G.X

/-- The co-Grothendieck total category of `[X/_p G]`. -/
abbrev actionPrestackTotal (G : GroupAlgebraicSpace B) (X : Action G) :=
  (preQuotient (ofAction G X)).total

/-- The scheme-valued point of `X` carried by an object of `[X/_p G]`. -/
def prestackPoint (G : GroupAlgebraicSpace B) (X : Action G)
    (ξ : actionPrestackTotal G X) : ofOver ξ.base ⟶ X.X.left :=
  ξ.fiber

/-- The `G`-component of a morphism of the action groupoid of scheme-valued points. -/
def preHomGroup (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : actionPrestackTotal G X} (p : ξ ⟶ ξ') :
    ofOver ξ.base ⟶ G.X.left :=
  p.fiber.arrow ≫ (fst G.X X.X).left

/-- Compatibility of `preHomGroup` with the structure morphism of `G`. -/
private theorem preHomGroup_w (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : actionPrestackTotal G X} (p : ξ ⟶ ξ') :
    preHomGroup G X p ≫ G.X.hom = pointBase G X (prestackPoint G X ξ) := by
  change (p.fiber.arrow ≫ (fst G.X X.X).left) ≫ G.X.hom =
    prestackPoint G X ξ ≫ X.X.hom
  calc
    _ = p.fiber.arrow ≫ (G.X ⊗ X.X).hom := by
      exact congrArg (fun k ↦ p.fiber.arrow ≫ k) (Over.w (fst G.X X.X))
    _ = p.fiber.arrow ≫ (ofAction G X).R.hom := by rfl
    _ = p.fiber.arrow ≫ (ofAction G X).s.left ≫ X.X.hom := by
      exact congrArg (fun k ↦ p.fiber.arrow ≫ k) (Over.w (ofAction G X).s).symm
    _ = (p.fiber.arrow ≫ (ofAction G X).s.left) ≫ X.X.hom := by simp [Category.assoc]
    _ = ξ.fiber ≫ X.X.hom := by rw [p.fiber.source]
    _ = prestackPoint G X ξ ≫ X.X.hom := by rfl

/-- A morphism of `[X/_p G]` lies over `B` on the associated points of `X`. -/
private theorem preHom_comm (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : actionPrestackTotal G X} (p : ξ ⟶ ξ') :
    pointBase G X (prestackPoint G X ξ) = ofOverMap p.base ≫ pointBase G X (prestackPoint G X ξ') := by
  change ξ.fiber ≫ X.X.hom = ofOverMap p.base ≫ (ξ'.fiber ≫ X.X.hom)
  calc
    _ = (p.fiber.arrow ≫ (ofAction G X).s.left) ≫ X.X.hom := by
      rw [p.fiber.source]
    _ = p.fiber.arrow ≫ (ofAction G X).R.hom := by
      exact congrArg (fun k ↦ p.fiber.arrow ≫ k) (Over.w (ofAction G X).s)
    _ = (p.fiber.arrow ≫ (ofAction G X).t.left) ≫ X.X.hom := by
      exact congrArg (fun k ↦ p.fiber.arrow ≫ k) (Over.w (ofAction G X).t).symm
    _ = _ := by
      rw [p.fiber.target]
      change (ofOverMap p.base ≫ ξ'.fiber) ≫ X.X.hom = _
      exact Category.assoc _ _ _

/-- Right translation `R_{g⁻¹}` associated to a morphism of `[X/_p G]`. -/
def preHomIso (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : actionPrestackTotal G X} (p : ξ ⟶ ξ') :
    (trivialObj G X (prestackPoint G X ξ)).P.X ≅
      (Over.pullback (ofOverMap p.base)).obj
        (trivialObj G X (prestackPoint G X ξ')).P.X :=
  rightTranslation G X (prestackPoint G X ξ) (prestackPoint G X ξ') p.base
    (preHomGroup G X p) (preHom_comm G X p) (preHomGroup_w G X p)

/-- Inverse right translation associated to an action-groupoid arrow is equivariant. -/
private theorem preHomFunctorMap_equivariant (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : actionPrestackTotal G X} (p : ξ ⟶ ξ') :
    IsEquivariant (ξ := trivialObj G X (prestackPoint G X ξ))
      (ξ' := trivialObj G X (prestackPoint G X ξ'))
      p.base (preHom_comm G X p) (preHomIso G X p) := sorry

/-- Inverse right translation preserves the maps from trivial torsors to the action. -/
private theorem preHomFunctorMap_triangle (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : actionPrestackTotal G X} (p : ξ ⟶ ξ') :
    (trivialObj G X (prestackPoint G X ξ)).φ =
      triangleMap (ξ := trivialObj G X (prestackPoint G X ξ))
        (ξ' := trivialObj G X (prestackPoint G X ξ'))
        p.base (preHom_comm G X p) (preHomIso G X p) := sorry

/-- The action of `F_p` on morphisms of `[X/_p G]`. -/
def preHomFunctorMap (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : actionPrestackTotal G X} (p : ξ ⟶ ξ') :
    Hom (trivialObj G X (prestackPoint G X ξ)) (trivialObj G X (prestackPoint G X ξ')) where
  f := p.base
  comm := preHom_comm G X p
  g := preHomIso G X p
  equivariant := preHomFunctorMap_equivariant G X p
  triangle := preHomFunctorMap_triangle G X p

/-- `F_p` preserves identity morphisms. -/
theorem preHomFunctor_map_id (G : GroupAlgebraicSpace B) (X : Action G)
    (ξ : actionPrestackTotal G X) :
    preHomFunctorMap G X (𝟙 ξ) = idHom (trivialObj G X (prestackPoint G X ξ)) := sorry

/-- `F_p` preserves composition. -/
theorem preHomFunctor_map_comp (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' ξ'' : actionPrestackTotal G X} (p : ξ ⟶ ξ') (q : ξ' ⟶ ξ'') :
    preHomFunctorMap G X (p ≫ q) =
      compHom (preHomFunctorMap G X p) (preHomFunctorMap G X q) := sorry

/-- The functor `F_p : [X/_p G] ⟶ [[X/G]]` on total categories. -/
def preHomFunctor (G : GroupAlgebraicSpace B) (X : Action G) :
    (preQuotient (ofAction G X)).total ⥤ Obj G X where
  obj ξ := trivialObj G X (prestackPoint G X ξ)
  map p := preHomFunctorMap G X p
  map_id := preHomFunctor_map_id G X
  map_comp := preHomFunctor_map_comp G X

/-- `preHomFunctor` sends a prestack point `(U, x)` to `trivialObj x`. -/
theorem preHomFunctor_obj (G : GroupAlgebraicSpace B) (X : Action G)
    (ξ : actionPrestackTotal G X) :
    (preHomFunctor G X).obj ξ = trivialObj G X (prestackPoint G X ξ) := rfl

/-- The functor `F_p` lies over `(Sch/S)_fppf`. -/
private theorem preHomFunctor_w (G : GroupAlgebraicSpace B) (X : Action G) :
    preHomFunctor G X ⋙ forget G X = (preQuotient (ofAction G X)).p := by
  rfl

/-- The cartesian 1-morphism `F_p : [X/_p G] ⟶ [[X/G]]` over `(Sch/S)_fppf`. -/
def preHom (G : GroupAlgebraicSpace B) (X : Action G) :=
  cartesianOver (preQuotient (ofAction G X)).p (preHomFunctor G X)
    (preHomFunctor_w G X)

/-- The selected stackification lift of `F_p` through `[X/_p G] ⟶ [X/G]`. -/
def homLift (G : GroupAlgebraicSpace B) (X : Action G) :=
  CartesianBasedFunctor.IsStackification.liftChoice
    (fppfQuotientStackPresentation (ofAction G X)).isStackification (preHom G X)

/-- The canonical 1-morphism `[X/G] ⟶ [[X/G]]` of stacks in groupoids over
`(Sch/S)_fppf`. -/
def equivalent (G : GroupAlgebraicSpace B) (X : Action G) :=
  (homLift G X).lift

/-- Precomposing `equivalent` with stackification of `[X/_p G]` recovers `F_p`. -/
def preHom_comp (G : GroupAlgebraicSpace B) (X : Action G) :
    (CartesianBasedFunctor.precomp (forget G X)
        (fppfQuotientStackPresentation (ofAction G X)).comparison).obj
      (equivalent G X) ≅ preHom G X :=
  (homLift G X).comparison

/-- The comparison `[X/G] ⟶ [[X/G]]` is an equivalence of categories over
`(Sch/S)_fppf`. -/
instance equivalent_isEquivalence (G : GroupAlgebraicSpace B) (X : Action G) :
    (equivalent G X).toBasedFunctor.IsEquivalence := sorry

/-- The specified structure point of a public torsor object. -/
def structurePoint (G : GroupAlgebraicSpace B) (X : Action G) (ξ : Obj G X) :
    (stackInSets B).total :=
  op ⟨op ξ.U, yonedaEquiv ξ.b⟩

/-- The over-`B` condition on a public torsor arrow, in functor-of-points form. -/
theorem structurePoint_map_w (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : Obj G X} (α : Hom ξ ξ') :
    B.functorOfPoints.map α.f.op (yonedaEquiv ξ'.b) = yonedaEquiv ξ.b := by
  rw [yonedaEquiv_naturality]
  exact congrArg (fun k ↦ yonedaEquiv k) α.comm.symm

/-- The structure arrow uses precisely the stored over-`B` equation. -/
def structurePointMap (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' : Obj G X} (α : Hom ξ ξ') : structurePoint G X ξ ⟶ structurePoint G X ξ' :=
  (CategoryTheory.CategoryOfElements.homMk
    ⟨op ξ'.U, yonedaEquiv ξ'.b⟩ ⟨op ξ.U, yonedaEquiv ξ.b⟩ α.f.op
    (structurePoint_map_w G X α)).op

theorem structurePointMap_id (G : GroupAlgebraicSpace B) (X : Action G)
    (ξ : Obj G X) : structurePointMap G X (idHom ξ) = 𝟙 (structurePoint G X ξ) := by
  rfl

theorem structurePointMap_comp (G : GroupAlgebraicSpace B) (X : Action G)
    {ξ ξ' ξ'' : Obj G X} (α : Hom ξ ξ') (β : Hom ξ' ξ'') :
    structurePointMap G X (compHom α β) =
      structurePointMap G X α ≫ structurePointMap G X β := by
  rfl

/-- Projection of public torsors to their actual points of `B`. -/
def structureFunctor (G : GroupAlgebraicSpace B) (X : Action G) :
    Obj G X ⥤ (stackInSets B).total where
  obj := structurePoint G X
  map := structurePointMap G X
  map_id := structurePointMap_id G X
  map_comp := structurePointMap_comp G X

/-- The structure projection is based over schemes. -/
theorem structureFunctor_over (G : GroupAlgebraicSpace B) (X : Action G) :
    structureFunctor G X ⋙ (stackInSets B).p = forget G X := rfl

/-- The public torsor structure projection, retaining the point `b : U ⟶ B`. -/
def structureProjection (G : GroupAlgebraicSpace B) (X : Action G) :
    CartesianBasedFunctor (forget G X) (stackInSets B).p :=
  CartesianBasedFunctor.ofTargetInGroupoids
    (BasedFunctor.ofFunctor (structureFunctor G X) (structureFunctor_over G X))

/-- Before stackification the public structure projection is the groupoid structure map. -/
theorem preHom_structure (G : GroupAlgebraicSpace B) (X : Action G) :
    (preHom G X).comp (structureProjection G X) = preQuotientToBase (ofAction G X) := by
  rfl

/-- The public atlas is sent to the specified trivial torsors by the comparison. -/
def atlasComparison (G : GroupAlgebraicSpace B) (X : Action G) :
    (fppfAtlas (ofAction G X)).comp (equivalent G X) ≅
      (atlasToPreQuotient (ofAction G X)).comp (preHom G X) :=
  (CartesianBasedFunctor.precomp (forget G X)
    (atlasToPreQuotient (ofAction G X))).mapIso (preHom_comp G X)

/-- The atlas and the public torsor structure projection form the specified square. -/
def trivialAtlas_structure (G : GroupAlgebraicSpace B) (X : Action G) :
    ((atlasToPreQuotient (ofAction G X)).comp (preHom G X)).comp
        (structureProjection G X) ≅ stackInSets.map X.X.hom :=
  eqToIso (congrArg (fun F ↦ (atlasToPreQuotient (ofAction G X)).comp F)
    (preHom_structure G X)) ≪≫
    eqToIso (atlasToPreQuotient_comp_preQuotientToBase (ofAction G X))

/-- The comparison to public torsors preserves the actual structure projection
after restricting to the action prestack. -/
def preStructureComparison (G : GroupAlgebraicSpace B) (X : Action G) :
    (CartesianBasedFunctor.precomp (stackInSets B).p
      (fppfQuotientStackPresentation (ofAction G X)).comparison).obj
        ((equivalent G X).comp (structureProjection G X)) ≅
      preQuotientToBase (ofAction G X) :=
  (CartesianBasedFunctor.associator
    (fppfQuotientStackPresentation (ofAction G X)).comparison
    (equivalent G X) (structureProjection G X)).symm ≪≫
    (CartesianBasedFunctor.postcomp (preQuotient (ofAction G X)).p
      (structureProjection G X)).mapIso (preHom_comp G X) ≪≫
    eqToIso (preHom_structure G X)

/-- The public torsor comparison lies over `B`, including on the quotient stack.
The two lifts are compared by the existing stackification descent construction. -/
def structureComparison (G : GroupAlgebraicSpace B) (X : Action G) :
    (equivalent G X).comp (structureProjection G X) ≅ toBase (ofAction G X) :=
  compareToBase (ofAction G X) _ (preStructureComparison G X)

/-- The quotient-level structure comparison extends the prescribed prestack square. -/
theorem structureComparison_spec (G : GroupAlgebraicSpace B) (X : Action G) :
    (CartesianBasedFunctor.precomp (stackInSets B).p
      (fppfQuotientStackPresentation (ofAction G X)).comparison).mapIso
        (structureComparison G X) ≪≫ toBase_comp (ofAction G X) =
      preStructureComparison G X :=
  compareToBase_spec (ofAction G X) _ (preStructureComparison G X)

/-- The compared public atlas and the structure map form a square over `B`. -/
def atlas_structure (G : GroupAlgebraicSpace B) (X : Action G) :
    ((fppfAtlas (ofAction G X)).comp (equivalent G X)).comp
      (structureProjection G X) ≅ stackInSets.map X.X.hom :=
  (CartesianBasedFunctor.postcomp (stackInSets X.X.left).p
    (structureProjection G X)).mapIso (atlasComparison G X) ≪≫
      trivialAtlas_structure G X

end AlgebraicGeometry.QuotientStack.GroupAction
