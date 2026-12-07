module

-- `FullyFaithful` occurs in the exported structure of the identity-comparison inclusion.
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.CategoryTheory.Fibered.AdjointFactorization.Projections

/-!
# Identity-comparison inclusion for adjoint factorization

This leaf owns the fully faithful inclusion of the source into the vertical-comma
middle category and its computation formulas.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory
open scoped Bicategory

universe u v w

namespace CategoryTheory.FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, w} C}

noncomputable section

namespace AdjointFactorization

namespace Implementation

/-- The comma object whose comparison arrow is `𝟙 (F.obj x)`. -/
private def inclusionCommaObj (F : X ⟶ Y) (x : X.total) :
    Comma (𝟭 Y.total) (toFunctor F) where
  left := (toFunctor F).obj x
  right := x
  hom := 𝟙 _

/-- The identity comparison squares commute. -/
private theorem inclusionCommaMap_comm (F : X ⟶ Y) {x x' : X.total} (f : x ⟶ x') :
    (𝟭 Y.total).map ((toFunctor F).map f) ≫ (inclusionCommaObj F x').hom =
      (inclusionCommaObj F x).hom ≫ (toFunctor F).map f := by
  simp [inclusionCommaObj]
/- Proof strategy: unfold `inclusionCommaObj`; functoriality of the identity functor and the
left/right identity laws reduce both sides to `(toFunctor F).map f`. -/

/-- The comma morphism induced by a morphism of `X.total`. -/
private def inclusionCommaMap (F : X ⟶ Y) {x x' : X.total} (f : x ⟶ x') :
    inclusionCommaObj F x ⟶ inclusionCommaObj F x' where
  left := (toFunctor F).map f
  right := f
  w := inclusionCommaMap_comm F f

/-- The identity-arrow comma assignment preserves identities. -/
private theorem inclusionCommaMap_id (F : X ⟶ Y) (x : X.total) :
    inclusionCommaMap F (𝟙 x) = 𝟙 (inclusionCommaObj F x) := by
  apply Comma.hom_ext
  · change (toFunctor F).map (𝟙 x) = 𝟙 ((inclusionCommaObj F x).left)
    simp [inclusionCommaObj]
  · change 𝟙 x = 𝟙 ((inclusionCommaObj F x).right)
    simp [inclusionCommaObj]
/- Proof strategy: apply `Comma.hom_ext`; the two component equalities are the identity laws for
`toFunctor F` and for `X.total`. -/

/-- The identity-arrow comma assignment preserves composition. -/
private theorem inclusionCommaMap_comp (F : X ⟶ Y) {x y z : X.total}
    (f : x ⟶ y) (g : y ⟶ z) :
    inclusionCommaMap F (f ≫ g) = inclusionCommaMap F f ≫ inclusionCommaMap F g := by
  apply Comma.hom_ext
  · change (toFunctor F).map (f ≫ g) = (toFunctor F).map f ≫ (toFunctor F).map g
    simp
  · change f ≫ g = f ≫ g
    rfl
/- Proof strategy: apply `Comma.hom_ext`; the left component is `Functor.map_comp` for
`toFunctor F`, and the right component is reflexive. -/

/-- The identity-arrow embedding into the ambient comma category. -/
private def inclusionCommaFunctor (F : X ⟶ Y) :
    X.total ⥤ Comma (𝟭 Y.total) (toFunctor F) where
  obj := inclusionCommaObj F
  map := inclusionCommaMap F
  map_id := inclusionCommaMap_id F
  map_comp := inclusionCommaMap_comp F

/-- Every identity comparison object satisfies the verticality predicate. -/
private theorem inclusionCommaObj_mem (F : X ⟶ Y) (x : X.total) :
    verticalArrowProperty F ((inclusionCommaFunctor F).obj x) := by
  change Y.p.IsHomLift (𝟙 (Y.p.obj ((toFunctor F).obj x))) (𝟙 ((toFunctor F).obj x))
  exact IsHomLift.id rfl
/- Proof strategy: unfold `verticalArrowProperty`, `inclusionCommaFunctor`, and
`inclusionCommaObj`; apply `IsHomLift.id` to the base-object equality supplied by
`BasedFunctor.w_obj (toBasedFunctor F) x`. -/

end Implementation

/-- The identity-arrow embedding `X.total ⥤ VerticalComma F`. -/
private def inclusionFunctor (F : X ⟶ Y) : X.total ⥤ VerticalComma F :=
  (verticalArrowProperty F).lift (Implementation.inclusionCommaFunctor F)
    (Implementation.inclusionCommaObj_mem F)

/-- The identity-arrow embedding is a functor over `C`. -/
private theorem inclusionFunctorComm (F : X ⟶ Y) :
    inclusionFunctor F ⋙ projection F = X.p := by
  refine Functor.ext (fun x => (toBasedFunctor F).w_obj x) ?_
  intro x y f
  change Y.p.map ((toFunctor F).map f) = _
  exact Functor.congr_hom (comm F) f
/- Proof strategy: apply `Functor.ext`. The object part is `BasedFunctor.w_obj`; the map part is
`congr_hom (comm F)`. The full-subcategory lift and comma projections are definitionally the
identity-arrow components. -/

/-- The base lift of a vertical comma square is detected on its left component. -/
private theorem inclusionTargetIsHomLift (F : X ⟶ Y) {P Q : VerticalComma F}
    {U V : C} (f : U ⟶ V) (φ : P ⟶ Q) :
    (projection F).IsHomLift f φ ↔ Y.p.IsHomLift f φ.hom.left := by
  constructor
  · intro hφ
    cases hφ
    exact .map _
  · intro hφ
    cases hφ
    exact .map _

/-- Forget the displayed base arrow of a strongly cartesian lift. -/
private theorem inclusionStronglyCartesianOverMap {S : Type*} [Category* S] (p : S ⥤ C)
    {U V : C} (f : U ⟶ V) {a b : S} (φ : a ⟶ b)
    (hφ : p.IsStronglyCartesian f φ) : p.IsStronglyCartesian (p.map φ) φ := by
  cases hφ.toIsHomLift
  exact hφ

set_option backward.isDefEq.respectTransparency false in
/-- The identity-arrow embedding preserves strongly cartesian arrows. -/
private theorem inclusionPreservesStronglyCartesian (F : X ⟶ Y) :
    BasedFunctor.PreservesStronglyCartesian
      ({ toFunctor := inclusionFunctor F
         w := inclusionFunctorComm F } :
        X.toBasedCategory ⥤ᵇ (middle F).toBasedCategory) := by
  intro x y φ hφ
  let G : X.toBasedCategory ⥤ᵇ (middle F).toBasedCategory :=
    { toFunctor := inclusionFunctor F, w := inclusionFunctorComm F }
  let ψ := (inclusionFunctor F).map φ
  have hψ : (projection F).IsStronglyCartesian (X.p.map φ) ψ := by
    letI : X.p.IsStronglyCartesian (X.p.map φ) φ := hφ
    refine { toIsHomLift := G.preserves_isHomLift _ φ, universal_property' := ?_ }
    intro R g χ hχ
    haveI : X.p.IsHomLift (g ≫ X.p.map φ) χ.hom.right :=
      @BasedFunctor.preserves_isHomLift C _ _ _ (toBasedFunctor (toSource F))
        _ _ _ _ _ χ hχ
    obtain ⟨a, ⟨ha, hfac⟩, huniq⟩ :=
      Functor.IsStronglyCartesian.universal_property X.p (X.p.map φ) φ
        g (g ≫ X.p.map φ) rfl χ.hom.right
    letI := ha
    letI : Y.p.IsHomLift (𝟙 (Y.p.obj R.obj.left)) R.obj.hom := R.property
    haveI : Y.p.IsHomLift g ((toFunctor F).map a) :=
      BasedFunctor.preserves_isHomLift (toBasedFunctor F) g a
    have hl : Y.p.IsHomLift g (R.obj.hom ≫ (toFunctor F).map a) :=
      IsHomLift.comp_lift_id_left' Y.p (Y.p.obj R.obj.left) R.obj.hom g _
    let τ : R ⟶ (inclusionFunctor F).obj x := ObjectProperty.homMk
      { left := R.obj.hom ≫ (toFunctor F).map a
        right := a
        w := by change _ ≫ 𝟙 _ = _; simp }
    have hτ : (projection F).IsHomLift g τ :=
      (inclusionTargetIsHomLift F g τ).2 hl
    refine ⟨τ, ⟨hτ, ?_⟩, ?_⟩
    · apply ObjectProperty.hom_ext
      apply Comma.hom_ext
      · change (R.obj.hom ≫ (toFunctor F).map a) ≫ (toFunctor F).map φ = χ.hom.left
        rw [Category.assoc, ← Functor.map_comp, hfac]
        symm
        have square := χ.hom.w
        change χ.hom.left ≫ 𝟙 _ = R.obj.hom ≫ (toFunctor F).map χ.hom.right at square
        simpa only [Category.comp_id] using square
      · exact hfac
    · intro τ' ⟨hτ', hfac'⟩
      haveI : X.p.IsHomLift g τ'.hom.right :=
        @BasedFunctor.preserves_isHomLift C _ _ _ (toBasedFunctor (toSource F))
          _ _ _ _ _ τ' hτ'
      have ha' : τ'.hom.right = a :=
        huniq _ ⟨inferInstance, congrArg (fun η => η.hom.right) hfac'⟩
      apply ObjectProperty.hom_ext
      apply Comma.hom_ext
      · change τ'.hom.left = R.obj.hom ≫ (toFunctor F).map a
        have square : τ'.hom.left = R.obj.hom ≫ (toFunctor F).map τ'.hom.right := by
          have square := τ'.hom.w
          change τ'.hom.left ≫ 𝟙 _ = R.obj.hom ≫ (toFunctor F).map τ'.hom.right at square
          simpa only [Category.comp_id] using square
        rw [square, ha']
      · exact ha'
  exact inclusionStronglyCartesianOverMap (projection F) _ ψ hψ
/- The source component factors uniquely through `φ`. The comma equation forces the target
component to be the comparison arrow followed by the image of this factor. Thus the source
universal property supplies both existence and uniqueness in the vertical comma category. -/

/-- The fully faithful identity-arrow embedding `X ⟶ middle F`. -/
def inclusion (F : X ⟶ Y) : X ⟶ middle F :=
  ofBasedFunctor
    ({ toFunctor := inclusionFunctor F
       w := inclusionFunctorComm F } :
      X.toBasedCategory ⥤ᵇ (middle F).toBasedCategory)
    (inclusionPreservesStronglyCartesian F)

/-- The target-side endpoint of an identity-comparison object is `F(x)`. -/
@[simp]
theorem inclusion_obj_left (F : X ⟶ Y) (x : X.total) :
    ((toFunctor (inclusion F)).obj x).obj.left = (toFunctor F).obj x := by
  rfl
/- Proof strategy: unfold `inclusion`; the full-subcategory lift stores the identity comma object,
whose left endpoint is `(toFunctor F).obj x`. -/

/-- The source-side endpoint of an identity-comparison object is `x`. -/
@[simp]
theorem inclusion_obj_right (F : X ⟶ Y) (x : X.total) :
    ((toFunctor (inclusion F)).obj x).obj.right = x := by
  rfl
/- Proof strategy: unfold `inclusion`; the full-subcategory lift stores the identity comma object,
whose right endpoint is `x`. -/

/-- The comparison arrow of an object in the identity-arrow embedding is the identity. -/
@[simp]
theorem inclusion_obj_comparison (F : X ⟶ Y) (x : X.total) :
    ((toFunctor (inclusion F)).obj x).obj.hom = 𝟙 ((toFunctor F).obj x) := by
  rfl
/- Proof strategy: unfold `inclusion`; the comparison field of the stored comma object was chosen
to be the identity of `(toFunctor F).obj x`. -/

/-- The left component of an embedded morphism is its image under `F`. -/
@[simp]
theorem inclusion_map_left (F : X ⟶ Y) {x y : X.total} (φ : x ⟶ y) :
    ((toFunctor (inclusion F)).map φ).hom.left = (toFunctor F).map φ := by
  rfl
/- Proof strategy: unfold `inclusion`; the lifted comma morphism stores `(toFunctor F).map φ` as
its left component. -/

/-- The right component of an embedded morphism is the original morphism. -/
@[simp]
theorem inclusion_map_right (F : X ⟶ Y) {x y : X.total} (φ : x ⟶ y) :
    ((toFunctor (inclusion F)).map φ).hom.right = φ := by
  rfl
/- Proof strategy: unfold `inclusion`; the lifted comma morphism stores `φ` as its right
component. -/

namespace Implementation

/-- Recover a source morphism from a morphism between identity-comparison objects. -/
private def inclusionPreimage (F : X ⟶ Y) {x y : X.total}
    (f : (toFunctor (inclusion F)).obj x ⟶ (toFunctor (inclusion F)).obj y) : x ⟶ y :=
  f.hom.right

set_option backward.isDefEq.respectTransparency false in
/-- Mapping the recovered source morphism returns the original comma morphism. -/
private theorem inclusion_map_preimage (F : X ⟶ Y) {x y : X.total}
    (f : (toFunctor (inclusion F)).obj x ⟶ (toFunctor (inclusion F)).obj y) :
    (toFunctor (inclusion F)).map (inclusionPreimage F f) = f := by
  apply ObjectProperty.hom_ext
  apply Comma.hom_ext
  · change (toFunctor F).map f.hom.right = f.hom.left
    symm
    have square := f.hom.w
    change f.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ (toFunctor F).map f.hom.right at square
    simpa only [Category.comp_id, Category.id_comp] using square
  · rfl
/- Proof strategy: apply `ObjectProperty.hom_ext` and then `Comma.hom_ext`. The right component is
reflexive; the comma-square equation for `f` identifies its left component with
`(toFunctor F).map f.hom.right` because both comparison arrows are identities. -/

/-- Recovering a morphism after applying the identity-arrow embedding is the identity. -/
private theorem inclusion_preimage_map (F : X ⟶ Y) {x y : X.total} (f : x ⟶ y) :
    inclusionPreimage F ((toFunctor (inclusion F)).map f) = f := by
  rfl
/- Proof strategy: unfold `inclusionPreimage`, `inclusion`, `inclusionFunctor`, and
`Implementation.inclusionCommaMap`; the right component of the lifted comma morphism is `f`
definitionally. -/

end Implementation

/-- The explicit fully-faithful structure on the identity-arrow embedding. -/
def inclusionFullyFaithful (F : X ⟶ Y) :
    (toFunctor (inclusion F)).FullyFaithful where
  preimage := Implementation.inclusionPreimage F
  map_preimage := Implementation.inclusion_map_preimage F
  preimage_map := Implementation.inclusion_preimage_map F

/-- Projecting an identity-comparison object back to its source is the identity morphism of `X`. -/
@[simp]
theorem inclusion_comp_toSource (F : X ⟶ Y) :
    inclusion F ≫ toSource F = 𝟙 X := by
  apply ObjectProperty.FullSubcategory.ext
  have h : toFunctor (inclusion F ≫ toSource F) = toFunctor (𝟙 X) := by
    refine Functor.ext (fun _ => rfl) ?_
    intro x y φ
    change φ = 𝟙 x ≫ φ ≫ 𝟙 y
    simp only [Category.id_comp, Category.comp_id]
  cases toBasedFunctor (inclusion F ≫ toSource F)
  cases toBasedFunctor (𝟙 X)
  cases h
  rfl
/- Proof strategy: use extensionality for morphisms of fibred categories. The object and map
components reduce respectively to `inclusion_obj_right` and `inclusion_map_right`. -/

/-- The canonical legs recover `F`. -/
@[simp]
theorem inclusion_comp_toTarget (F : X ⟶ Y) :
    inclusion F ≫ toTarget F = F := by
  apply ObjectProperty.FullSubcategory.ext
  have h : toFunctor (inclusion F ≫ toTarget F) = toFunctor F := by
    refine Functor.ext (fun _ => rfl) ?_
    intro x y φ
    change (toFunctor F).map φ = 𝟙 _ ≫ (toFunctor F).map φ ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  cases toBasedFunctor (inclusion F ≫ toTarget F)
  cases toBasedFunctor F
  cases h
  rfl
/- Proof strategy: use extensionality for morphisms in the locally induced bicategory. After
forgetting to based functors, both object maps are `x ↦ F(x)` and both arrow maps are
`f ↦ F(f)` by `inclusion_obj_left` and `inclusion_map_left`. -/

end AdjointFactorization

end

end CategoryTheory.FiberedCategoryOver
