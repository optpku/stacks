module

public import ReasLib.Algebra.Category.ModuleCat.Ulift.Restriction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import ReasLib.Algebra.Category.ModuleCat.Ulift.Colimits
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Pushforward
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension

/-!
# Changing the section universe of module presheaves

The lift uses `ModuleCat.uliftFunctor` at every object, with its canonical
restriction-of-scalars comparison. Its inverse on morphisms applies `down`
after evaluating at `up`. Pointwise-small presheaves descend using
`Shrink.linearEquiv`; all restrictions are conjugated by that same equivalence.
The pullback comparison is the transpose of the lifted original unit.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe r v w uC vC uD vD

namespace PresheafOfModules.UniverseLift

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] (R : Cᵒᵖ ⥤ RingCat.{r})

/-- Lift section carriers using the existing module lift, keeping coefficients fixed. -/
def obj (M : PresheafOfModules.{v} R) : PresheafOfModules.{max v w} R where
  obj X := (ModuleCat.uliftFunctor.{w, v} (R.obj X)).obj (M.obj X)
  map {X Y} f := (ModuleCat.uliftFunctor.{w, v} (R.obj X)).map (M.map f) ≫
    (ModuleCat.uliftRestrictScalarsIsoOfUniverses.{r, v, w} (R.map f).hom).hom.app (M.obj Y)
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change M.map (𝟙 X) x.down = x.down
    rw [M.map_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    exact M.map_comp_apply f g x.down

@[simp]
theorem obj_map_up (M : PresheafOfModules.{v} R) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : M.obj X) :
    (obj.{r, v, w} R M).map f (ULift.up x) = ULift.up (M.map f x) := rfl

/-- The canonical lift on module-presheaf morphisms. -/
def map {M N : PresheafOfModules.{v} R} (f : M ⟶ N) :
    obj.{r, v, w} R M ⟶ obj.{r, v, w} R N where
  app X := (ModuleCat.uliftFunctor.{w, v} (R.obj X)).map (f.app X)
  naturality g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    exact naturality_apply f g x.down

/-- The section-universe lift, for arbitrary coefficient and indexing universes. -/
def functor : PresheafOfModules.{v} R ⥤ PresheafOfModules.{max v w} R where
  obj := obj.{r, v, w} R
  map := map.{r, v, w} R
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

@[simp]
theorem map_app_up {M N : PresheafOfModules.{v} R} (f : M ⟶ N)
    (X : Cᵒᵖ) (x : M.obj X) :
    ((functor.{r, v, w} R).map f).app X (ULift.up x) = ULift.up (f.app X x) := rfl

/-- Descent on morphisms is literally `x ↦ (f (up x)).down`. -/
def homDown {M N : PresheafOfModules.{v} R}
    (f : (functor.{r, v, w} R).obj M ⟶ (functor.{r, v, w} R).obj N) : M ⟶ N where
  app X := (ModuleCat.fullyFaithfulUliftFunctor (R.obj X)).preimage (f.app X)
  naturality g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg ULift.down (naturality_apply f g (ULift.up x))

@[simp]
theorem homDown_app {M N : PresheafOfModules.{v} R}
    (f : (functor.{r, v, w} R).obj M ⟶ (functor.{r, v, w} R).obj N)
    (X : Cᵒᵖ) (x : M.obj X) :
    (homDown R f).app X x = (f.app X (ULift.up x)).down := rfl

/-- Full faithfulness uses the explicit inverse on homs, with both inverse laws proved. -/
def fullyFaithfulFunctor : (functor.{r, v, w} R).FullyFaithful where
  preimage := homDown R
  map_preimage f := by ext X x; exact ULift.up_down (f.app X x)
  preimage_map f := by ext X x; rfl

instance : (functor.{r, v, w} R).Full := (fullyFaithfulFunctor R).full
instance : (functor.{r, v, w} R).Faithful := (fullyFaithfulFunctor R).faithful

section Colimits

open CategoryTheory.Limits

universe uJ vJ
variable {J : Type uJ} [Category.{vJ} J]
  (K : J ⥤ PresheafOfModules.{v} R)
  [∀ X, HasColimit (K ⋙ evaluation R X ⋙
    forget₂ (ModuleCat.{v} (R.obj X)) AddCommGrpCat.{v})]

/-- Transport actual pointwise colimit witnesses using the proved module lift
certificate, without the unrestricted admitted preservation instance. -/
def sectionLiftIsColimit (c : Cocone K)
    (hc : ∀ X, IsColimit ((evaluation R X).mapCocone c)) :
    IsColimit ((functor.{r, v, w} R).mapCocone c) :=
  evaluationJointlyReflectsColimits _ _ (fun X ↦ by
    letI : HasColimit ((K ⋙ evaluation R X) ⋙
        forget₂ (ModuleCat.{v} (R.obj X)) AddCommGrpCat.{v}) :=
      (inferInstance : ∀ X, HasColimit (K ⋙ evaluation R X ⋙
        forget₂ (ModuleCat.{v} (R.obj X)) AddCommGrpCat.{v})) X
    letI : PreservesColimit (K ⋙ evaluation R X)
        (ModuleCat.uliftFunctor.{w, v} (R.obj X)) :=
      ModuleCat.uliftFunctor.preservesColimitOfUnderlying (R.obj X) (K ⋙ evaluation R X)
    exact isColimitOfPreserves (ModuleCat.uliftFunctor.{w, v} (R.obj X)) (hc X))

/-- Section lifting preserves this colimit whenever its actual additive
pointwise colimits exist in the original section universe. -/
theorem sectionLiftPreservesColimit : PreservesColimit K (functor.{r, v, w} R) := by
  letI (X : Cᵒᵖ) : HasColimit ((K ⋙ evaluation R X) ⋙
      forget₂ (ModuleCat.{v} (R.obj X)) AddCommGrpCat.{v}) :=
    (inferInstance : ∀ X, HasColimit (K ⋙ evaluation R X ⋙
      forget₂ (ModuleCat.{v} (R.obj X)) AddCommGrpCat.{v})) X
  letI (X : Cᵒᵖ) : HasColimit (K ⋙ evaluation R X) := inferInstance
  exact ⟨fun {c} hc ↦ ⟨sectionLiftIsColimit R K c
    (fun X ↦ isColimitOfPreserves (evaluation R X) hc)⟩⟩

/-- In particular, section lifting preserves all small colimits in its source
section universe; the individual existence certificates are provided internally. -/
theorem sectionLiftPreservesSmallColimits :
    PreservesColimitsOfSize.{v, v} (functor.{r, v, w} R) where
  preservesColimitsOfShape {J} :=
    { preservesColimit {K} := by
        letI (X : Cᵒᵖ) : HasColimit (K ⋙ evaluation R X ⋙
            forget₂ (ModuleCat.{v} (R.obj X)) AddCommGrpCat.{v}) := inferInstance
        exact sectionLiftPreservesColimit R K }

end Colimits

section Shrink

variable (M : PresheafOfModules.{max v w} R) [∀ X, Small.{v} (M.obj X)]

/-- Descend actual small section carriers with their canonical transported module structures. -/
def shrinkObj : PresheafOfModules.{v} R where
  obj X := ModuleCat.of (R.obj X) (Shrink.{v} (M.obj X))
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (R.map f).hom).obj
      (ModuleCat.of (R.obj Y) (Shrink.{v} (M.obj Y))))
    { toFun := fun x ↦ (Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
        (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) x))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro r x
        change (Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
          (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) (r • x))) =
          (R.map f).hom r • (Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
            (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) x))
        rw [map_smul, M.map_smul, map_smul] }
  map_id X := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Shrink.linearEquiv (R.obj X) (M.obj X)).symm
      (M.map (𝟙 X) (Shrink.linearEquiv (R.obj X) (M.obj X) x)) = x
    rw [M.map_id]
    exact LinearEquiv.symm_apply_apply _ x
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Shrink.linearEquiv (R.obj Z) (M.obj Z)).symm
      (M.map (f ≫ g) (Shrink.linearEquiv (R.obj X) (M.obj X) x)) =
      (Shrink.linearEquiv (R.obj Z) (M.obj Z)).symm
        (M.map g (Shrink.linearEquiv (R.obj Y) (M.obj Y)
          ((Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
            (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) x)))))
    rw [M.map_comp_apply, LinearEquiv.apply_symm_apply]

/-- Lifting the shrink recovers the original presheaf by the same section equivalences. -/
def liftShrinkIso : (functor.{r, v, w} R).obj (shrinkObj R M) ≅ M :=
  PresheafOfModules.isoMk
    (fun X ↦ (ULift.moduleEquiv.trans (Shrink.linearEquiv (R.obj X) (M.obj X))).toModuleIso)
    (fun {X Y} f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change Shrink.linearEquiv (R.obj Y) (M.obj Y)
        ((Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
          (M.map f (Shrink.linearEquiv (R.obj X) (M.obj X) x.down))) = _
      exact LinearEquiv.apply_symm_apply _ _)

@[simp]
theorem liftShrinkIso_hom_app (X : Cᵒᵖ) (x : ((functor.{r, v, w} R).obj (shrinkObj R M)).obj X) :
    (liftShrinkIso R M).hom.app X x = (equivShrink (M.obj X)).symm x.down := rfl

@[simp]
theorem liftShrinkIso_inv_app (X : Cᵒᵖ) (x : M.obj X) :
    (liftShrinkIso R M).inv.app X x = ULift.up (equivShrink (M.obj X) x) := rfl

/-- Transport a morphism by the very same equivalences used for section carriers. -/
def shrinkMap {M N : PresheafOfModules.{max v w} R}
    [∀ X, Small.{v} (M.obj X)] [∀ X, Small.{v} (N.obj X)] (f : M ⟶ N) :
    shrinkObj R M ⟶ shrinkObj R N where
  app X := ModuleCat.ofHom
    (((Shrink.linearEquiv (R.obj X) (N.obj X)).symm.toLinearMap.comp
      (f.app X).hom).comp (Shrink.linearEquiv (R.obj X) (M.obj X)).toLinearMap)
  naturality {X Y} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Shrink.linearEquiv (R.obj Y) (N.obj Y)).symm
      (f.app Y (Shrink.linearEquiv (R.obj Y) (M.obj Y)
        ((Shrink.linearEquiv (R.obj Y) (M.obj Y)).symm
          (M.map g (Shrink.linearEquiv (R.obj X) (M.obj X) x))))) =
      (Shrink.linearEquiv (R.obj Y) (N.obj Y)).symm
        (N.map g (Shrink.linearEquiv (R.obj X) (N.obj X)
          ((Shrink.linearEquiv (R.obj X) (N.obj X)).symm
            (f.app X (Shrink.linearEquiv (R.obj X) (M.obj X) x)))))
    simp only [LinearEquiv.apply_symm_apply]
    exact congrArg (Shrink.linearEquiv (R.obj Y) (N.obj Y)).symm
      (naturality_apply f g _)

/-- Recovery commutes with every morphism, so the descent is coherent across stages. -/
@[reassoc]
theorem liftShrinkIso_naturality {M N : PresheafOfModules.{max v w} R}
    [∀ X, Small.{v} (M.obj X)] [∀ X, Small.{v} (N.obj X)] (f : M ⟶ N) :
    (functor.{r, v, w} R).map (shrinkMap R f) ≫ (liftShrinkIso R N).hom =
      (liftShrinkIso R M).hom ≫ f := by
  ext X x
  exact (Shrink.linearEquiv (R.obj X) (N.obj X)).apply_symm_apply _

@[simp]
theorem shrinkMap_id : shrinkMap R (𝟙 M) = 𝟙 (shrinkObj R M) := by
  ext X x
  exact (Shrink.linearEquiv (R.obj X) (M.obj X)).symm_apply_apply x

@[simp]
theorem shrinkMap_comp {M N P : PresheafOfModules.{max v w} R}
    [∀ X, Small.{v} (M.obj X)] [∀ X, Small.{v} (N.obj X)]
    [∀ X, Small.{v} (P.obj X)] (f : M ⟶ N) (g : N ⟶ P) :
    shrinkMap R (f ≫ g) = shrinkMap R f ≫ shrinkMap R g := by
  ext X x
  change (Shrink.linearEquiv (R.obj X) (P.obj X)).symm
      (g.app X (f.app X (Shrink.linearEquiv (R.obj X) (M.obj X) x))) =
    (Shrink.linearEquiv (R.obj X) (P.obj X)).symm
      (g.app X (Shrink.linearEquiv (R.obj X) (N.obj X)
        ((Shrink.linearEquiv (R.obj X) (N.obj X)).symm
          (f.app X (Shrink.linearEquiv (R.obj X) (M.obj X) x)))))
  rw [LinearEquiv.apply_symm_apply]

end Shrink

section Pushforward

variable {D : Type uD} [Category.{vD} D] {F : C ⥤ D}
  {R : Dᵒᵖ ⥤ RingCat.{r}} {S : Cᵒᵖ ⥤ RingCat.{r}} (φ : S ⟶ F.op ⋙ R)

/-- Pushforward commutes with the section lift. Both maps are identities on `ULift`. -/
def pushforwardIso :
    pushforward.{v} φ ⋙ functor.{r, v, w} S ≅
      functor.{r, v, w} R ⋙ pushforward.{max v w} φ :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk
      (fun X ↦ (ModuleCat.uliftRestrictScalarsIsoOfUniverses.{r, v, w}
        (φ.app X).hom).app (M.obj (F.op.obj X)))
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

@[simp]
theorem pushforwardIso_hom_app (M : PresheafOfModules.{v} R) (X : Cᵒᵖ)
    (x : ((pushforward.{v} φ ⋙ functor.{r, v, w} S).obj M).obj X) :
    ((pushforwardIso.{r, v, w} φ).hom.app M).app X x = x := rfl

@[simp]
theorem pushforwardIso_inv_app (M : PresheafOfModules.{v} R) (X : Cᵒᵖ)
    (x : ((functor.{r, v, w} R ⋙ pushforward.{max v w} φ).obj M).obj X) :
    ((pushforwardIso.{r, v, w} φ).inv.app M).app X x = x := rfl

variable [(pushforward.{v} φ).IsRightAdjoint] [(pushforward.{max v w} φ).IsRightAdjoint]

/-- The canonical comparison from the upper pullback to the lifted lower one.
It is obtained by transposing the lifted *original* adjunction unit. -/
def pullbackComparison (M : PresheafOfModules.{v} S) :
    (pullback.{max v w} φ).obj ((functor.{r, v, w} S).obj M) ⟶
      (functor.{r, v, w} R).obj ((pullback.{v} φ).obj M) :=
  ((pullbackPushforwardAdjunction.{max v w} φ).homEquiv _ _).symm
    ((functor.{r, v, w} S).map ((pullbackPushforwardAdjunction.{v} φ).unit.app M) ≫
      (pushforwardIso.{r, v, w} φ).hom.app ((pullback.{v} φ).obj M))

/-- The comparison is anchored to the lower public unit, rather than to an arbitrary isomorphism. -/
@[reassoc]
theorem unit_pullbackComparison (M : PresheafOfModules.{v} S) :
    (pullbackPushforwardAdjunction.{max v w} φ).unit.app ((functor.{r, v, w} S).obj M) ≫
        (pushforward.{max v w} φ).map (pullbackComparison.{r, v, w} φ M) =
      (functor.{r, v, w} S).map ((pullbackPushforwardAdjunction.{v} φ).unit.app M) ≫
        (pushforwardIso.{r, v, w} φ).hom.app ((pullback.{v} φ).obj M) :=
  ((pullbackPushforwardAdjunction.{max v w} φ).homEquiv _ _).apply_symm_apply _

/-- At each source section, the upper unit followed by comparison is the lift
of the specified lower unit. -/
@[simp]
theorem pullbackComparison_unit_app (M : PresheafOfModules.{v} S) (X : Cᵒᵖ)
    (m : M.obj X) :
    (pullbackComparison.{r, v, w} φ M).app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max v w} φ).unit.app
        ((functor.{r, v, w} S).obj M)).app X (ULift.up m)) =
      ULift.up (((pullbackPushforwardAdjunction.{v} φ).unit.app M).app X m) :=
  congrArg (fun f ↦ f.app X (ULift.up m)) (unit_pullbackComparison φ M)

/-- The canonical pullback comparison is natural in the input module. -/
@[reassoc]
theorem pullbackComparison_naturality {M N : PresheafOfModules.{v} S} (f : M ⟶ N) :
    (pullback.{max v w} φ).map ((functor.{r, v, w} S).map f) ≫
        pullbackComparison.{r, v, w} φ N =
      pullbackComparison.{r, v, w} φ M ≫
        (functor.{r, v, w} R).map ((pullback.{v} φ).map f) := by
  apply ((pullbackPushforwardAdjunction.{max v w} φ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [pullbackComparison, Equiv.apply_symm_apply]
  have hu := (pullbackPushforwardAdjunction.{v} φ).unit.naturality f
  change f ≫ (pullbackPushforwardAdjunction.{v} φ).unit.app N =
    (pullbackPushforwardAdjunction.{v} φ).unit.app M ≫
      (pushforward.{v} φ).map ((pullback.{v} φ).map f) at hu
  rw [← Category.assoc, ← (functor.{r, v, w} S).map_comp, hu,
    (functor.{r, v, w} S).map_comp, Category.assoc, Category.assoc]
  congr 1

/-- Descend a morphism into a lifted presheaf by the two specified adjunctions
and the explicit inverse on lifted homs. This does not assert that arbitrary
maps on a single section descend. -/
def pullbackComparisonDesc {M : PresheafOfModules.{v} S}
    {P : PresheafOfModules.{v} R}
    (h : (pullback.{max v w} φ).obj ((functor.{r, v, w} S).obj M) ⟶
      (functor.{r, v, w} R).obj P) : (pullback.{v} φ).obj M ⟶ P :=
  ((pullbackPushforwardAdjunction.{v} φ).homEquiv _ _).symm
    (homDown S (((pullbackPushforwardAdjunction.{max v w} φ).homEquiv _ _ h) ≫
      (pushforwardIso.{r, v, w} φ).inv.app P))

/-- The descent is anchored to the existing comparison, rather than to a
chosen comparison isomorphism. -/
@[reassoc]
theorem pullbackComparisonDesc_fac {M : PresheafOfModules.{v} S}
    {P : PresheafOfModules.{v} R}
    (h : (pullback.{max v w} φ).obj ((functor.{r, v, w} S).obj M) ⟶
      (functor.{r, v, w} R).obj P) :
    pullbackComparison.{r, v, w} φ M ≫
      (functor.{r, v, w} R).map (pullbackComparisonDesc.{r, v, w} φ h) = h := by
  have he := ((pullbackPushforwardAdjunction.{v} φ).homEquiv _ _).apply_symm_apply
    (homDown S (((pullbackPushforwardAdjunction.{max v w} φ).homEquiv _ _ h) ≫
      (pushforwardIso.{r, v, w} φ).inv.app P))
  rw [Adjunction.homEquiv_unit] at he
  apply ((pullbackPushforwardAdjunction.{max v w} φ).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  ext X x
  rcases x with ⟨m⟩
  change ULift.up ((pullbackComparisonDesc.{r, v, w} φ h).app (F.op.obj X)
    ((pullbackComparison.{r, v, w} φ M).app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max v w} φ).unit.app
        ((functor.{r, v, w} S).obj M)).app X (ULift.up m))).down) = _
  rw [pullbackComparison_unit_app]
  have hh := congrArg (fun k ↦ k.app X m) he
  change (pullbackComparisonDesc.{r, v, w} φ h).app (F.op.obj X)
    (((pullbackPushforwardAdjunction.{v} φ).unit.app M).app X m) =
    (h.app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max v w} φ).unit.app
        ((functor.{r, v, w} S).obj M)).app X (ULift.up m))).down at hh
  exact (congrArg ULift.up hh).trans (ULift.up_down _)

/-- Descending the comparison followed by a lifted morphism recovers that
morphism. -/
@[simp]
theorem pullbackComparisonDesc_map {M : PresheafOfModules.{v} S}
    {P : PresheafOfModules.{v} R} (g : (pullback.{v} φ).obj M ⟶ P) :
    pullbackComparisonDesc.{r, v, w} φ
      (pullbackComparison.{r, v, w} φ M ≫ (functor.{r, v, w} R).map g) = g := by
  apply ((pullbackPushforwardAdjunction.{v} φ).homEquiv _ _).injective
  rw [pullbackComparisonDesc, Equiv.apply_symm_apply]
  simp only [Adjunction.homEquiv_unit]
  ext X m
  change (((functor.{r, v, w} R).map g).app (F.op.obj X)
    ((pullbackComparison.{r, v, w} φ M).app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max v w} φ).unit.app
        ((functor.{r, v, w} S).obj M)).app X (ULift.up m)))).down = _
  rw [pullbackComparison_unit_app]
  rfl

/-- The comparison diagram characterizes descent into a lifted presheaf. -/
theorem pullbackComparisonDesc_unique {M : PresheafOfModules.{v} S}
    {P : PresheafOfModules.{v} R}
    (h : (pullback.{max v w} φ).obj ((functor.{r, v, w} S).obj M) ⟶
      (functor.{r, v, w} R).obj P)
    (g : (pullback.{v} φ).obj M ⟶ P)
    (hg : pullbackComparison.{r, v, w} φ M ≫ (functor.{r, v, w} R).map g = h) :
    g = pullbackComparisonDesc.{r, v, w} φ h := by
  rw [← hg, pullbackComparisonDesc_map]

/-- The descended morphism retains the original lower adjunction-unit formula. -/
@[simp]
theorem pullbackComparisonDesc_unit_app {M : PresheafOfModules.{v} S}
    {P : PresheafOfModules.{v} R}
    (h : (pullback.{max v w} φ).obj ((functor.{r, v, w} S).obj M) ⟶
      (functor.{r, v, w} R).obj P) (X : Cᵒᵖ) (m : M.obj X) :
    (pullbackComparisonDesc.{r, v, w} φ h).app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{v} φ).unit.app M).app X m) =
      (h.app (F.op.obj X)
        (((pullbackPushforwardAdjunction.{max v w} φ).unit.app
          ((functor.{r, v, w} S).obj M)).app X (ULift.up m))).down := by
  have hh := congrArg (fun k ↦ k.app (F.op.obj X)
    (((pullbackPushforwardAdjunction.{max v w} φ).unit.app
      ((functor.{r, v, w} S).obj M)).app X (ULift.up m)))
    (pullbackComparisonDesc_fac φ h)
  change ULift.up ((pullbackComparisonDesc.{r, v, w} φ h).app (F.op.obj X)
    ((pullbackComparison.{r, v, w} φ M).app (F.op.obj X)
      (((pullbackPushforwardAdjunction.{max v w} φ).unit.app
        ((functor.{r, v, w} S).obj M)).app X (ULift.up m))).down) = _ at hh
  rw [pullbackComparison_unit_app] at hh
  exact congrArg ULift.down hh

/-- Descent is natural in the original target presheaf. -/
theorem pullbackComparisonDesc_naturality_right {M : PresheafOfModules.{v} S}
    {P Q : PresheafOfModules.{v} R}
    (h : (pullback.{max v w} φ).obj ((functor.{r, v, w} S).obj M) ⟶
      (functor.{r, v, w} R).obj P) (g : P ⟶ Q) :
    pullbackComparisonDesc.{r, v, w} φ (h ≫ (functor.{r, v, w} R).map g) =
      pullbackComparisonDesc.{r, v, w} φ h ≫ g := by
  symm
  apply pullbackComparisonDesc_unique
  rw [(functor.{r, v, w} R).map_comp, ← Category.assoc, pullbackComparisonDesc_fac]

end Pushforward

end PresheafOfModules.UniverseLift

namespace PresheafOfModules.UniverseLift

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] (O : Cᵒᵖ ⥤ CommRingCat.{r})

/-- The existing canonical coefficient lift, followed by forgetting commutativity. -/
abbrev coefficientPresheaf := O ⋙ CommRingCat.universeLift.{r, w} ⋙ forget₂ _ RingCat

/-- Change coefficients along `ULift.down`, keeping the actual sections. -/
def coefficientObj (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat)) :
    PresheafOfModules.{v} (coefficientPresheaf.{r, w} O) where
  obj X := (ModuleCat.restrictScalars
    (ULift.ringEquiv : (coefficientPresheaf.{r, w} O).obj X ≃+* O.obj X).toRingHom).obj (M.obj X)
  map {X Y} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars ((coefficientPresheaf.{r, w} O).map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : (coefficientPresheaf.{r, w} O).obj Y ≃+* O.obj Y).toRingHom).obj (M.obj Y)))
    { toFun := M.map f
      map_add' := (M.map f).hom.map_add
      map_smul' := fun r m ↦ M.map_smul f r.down m }
  map_id X := by ext x; exact congrArg (fun k ↦ k x) (M.map_id X)
  map_comp f g := by ext x; exact M.map_comp_apply f g x

/-- The inverse coefficient change acts along `ULift.up` on scalars. -/
def coefficientInverseObj (M : PresheafOfModules.{v} (coefficientPresheaf.{r, w} O)) :
    PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat) where
  obj X := (ModuleCat.restrictScalars
    (ULift.ringEquiv : (coefficientPresheaf.{r, w} O).obj X ≃+* O.obj X).symm.toRingHom).obj (M.obj X)
  map {X Y} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (ULift.ringEquiv : (coefficientPresheaf.{r, w} O).obj X ≃+* O.obj X).symm.toRingHom).obj (M.obj X))
    (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      ((ModuleCat.restrictScalars
        (ULift.ringEquiv : (coefficientPresheaf.{r, w} O).obj Y ≃+* O.obj Y).symm.toRingHom).obj (M.obj Y)))
    { toFun := M.map f
      map_add' := (M.map f).hom.map_add
      map_smul' := fun r m ↦ M.map_smul f
        (show (coefficientPresheaf.{r, w} O).obj X from ULift.up r) m }
  map_id X := by ext x; exact congrArg (fun k ↦ k x) (M.map_id X)
  map_comp f g := by ext x; exact M.map_comp_apply f g x

/-- The canonical coefficient-change functor leaves sections and their maps unchanged. -/
def coefficientFunctor : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat) ⥤
    PresheafOfModules.{v} (coefficientPresheaf.{r, w} O) where
  obj := coefficientObj.{r, v, w} O
  map f :=
    { app X := (ModuleCat.restrictScalars
        (ULift.ringEquiv : (coefficientPresheaf.{r, w} O).obj X ≃+* O.obj X).toRingHom).map (f.app X)
      naturality g := by ext x; exact naturality_apply f g x }
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

/-- Inverse functor for canonical coefficient change. -/
def coefficientInverse : PresheafOfModules.{v} (coefficientPresheaf.{r, w} O) ⥤
    PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat) where
  obj := coefficientInverseObj.{r, v, w} O
  map f :=
    { app X := (ModuleCat.restrictScalars
        (ULift.ringEquiv : (coefficientPresheaf.{r, w} O).obj X ≃+* O.obj X).symm.toRingHom).map (f.app X)
      naturality g := by ext x; exact naturality_apply f g x }
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

/-- The unit of coefficient change is the identity on every actual section. -/
def coefficientUnitIso : 𝟭 _ ≅ coefficientFunctor.{r, v, w} O ⋙ coefficientInverse O :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk (fun X ↦
      { hom := ModuleCat.ofHom (X := M.obj X)
          (Y := ((coefficientFunctor.{r, v, w} O ⋙ coefficientInverse O).obj M).obj X)
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        inv := ModuleCat.ofHom
          (X := ((coefficientFunctor.{r, v, w} O ⋙ coefficientInverse O).obj M).obj X)
          (Y := M.obj X)
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

/-- The counit also has two explicitly specified identity maps. -/
def coefficientCounitIso : coefficientInverse.{r, v, w} O ⋙ coefficientFunctor O ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk (fun X ↦
      { hom := ModuleCat.ofHom
          (X := ((coefficientInverse.{r, v, w} O ⋙ coefficientFunctor O).obj M).obj X)
          (Y := M.obj X)
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        inv := ModuleCat.ofHom (X := M.obj X)
          (Y := ((coefficientInverse.{r, v, w} O ⋙ coefficientFunctor O).obj M).obj X)
          { toFun := fun x ↦ x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        hom_inv_id := by ext x; rfl
        inv_hom_id := by ext x; rfl })
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

/-- Coefficient lifting is an actual equivalence, not an existence-selected one. -/
def coefficientEquivalence : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat) ≌
    PresheafOfModules.{v} (coefficientPresheaf.{r, w} O) where
  functor := coefficientFunctor O
  inverse := coefficientInverse O
  unitIso := coefficientUnitIso O
  counitIso := coefficientCounitIso O
  functor_unitIso_comp M := by ext X x; rfl

@[simp]
theorem coefficientObj_map (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.obj X) :
    (coefficientObj.{r, v, w} O M).map f m = M.map f m := rfl

@[simp]
theorem coefficientFunctor_map_app {M N : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat)}
    (f : M ⟶ N) (X : Cᵒᵖ) (m : M.obj X) :
    ((coefficientFunctor.{r, v, w} O).map f).app X m = f.app X m := rfl

@[simp]
theorem coefficientInverse_map_app
    {M N : PresheafOfModules.{v} (coefficientPresheaf.{r, w} O)} (f : M ⟶ N)
    (X : Cᵒᵖ) (m : M.obj X) :
    ((coefficientInverse.{r, v, w} O).map f).app X m = f.app X m := rfl

end PresheafOfModules.UniverseLift

namespace PresheafOfModules.UniverseLift.CoefficientShrink

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] [UnivLE.{r, w}]
  (O : Cᵒᵖ ⥤ CommRingCat.{r})

/-- The canonical ring resize, with coefficients now in the desired universe. -/
abbrev coefficients : Cᵒᵖ ⥤ RingCat.{w} :=
  O ⋙ CommRingCat.universeShrink.{r, w} ⋙ forget₂ _ RingCat

/-- Restrict along the actual decoding ring equivalence; section carriers are unchanged. -/
def obj (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat)) :
    PresheafOfModules.{v} (coefficients.{r, w} O) where
  obj X := (ModuleCat.restrictScalars (Shrink.ringEquiv.{w} (O.obj X)).toRingHom).obj (M.obj X)
  map {X Y} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (Shrink.ringEquiv.{w} (O.obj X)).toRingHom).obj (M.obj X))
    (Y := (ModuleCat.restrictScalars ((coefficients.{r, w} O).map f).hom).obj
      ((ModuleCat.restrictScalars (Shrink.ringEquiv.{w} (O.obj Y)).toRingHom).obj (M.obj Y)))
    { toFun := M.map f
      map_add' := (M.map f).hom.map_add
      map_smul' := by
        intro a m
        change M.map f (Shrink.ringEquiv.{w} (O.obj X) a • m) =
          Shrink.ringEquiv.{w} (O.obj Y)
            (((CommRingCat.universeShrink.{r, w}).map (O.map f)).hom a) • M.map f m
        rw [CommRingCat.universeShrink_map_apply]
        exact M.map_smul f _ m }
  map_id X := by ext x; exact congrArg (fun k ↦ k x) (M.map_id X)
  map_comp f g := by ext x; exact M.map_comp_apply f g x

/-- Restrict along the encoding ring equivalence, again keeping every section. -/
def inverseObj (M : PresheafOfModules.{v} (coefficients.{r, w} O)) :
    PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat) where
  obj X := (ModuleCat.restrictScalars
    (Shrink.ringEquiv.{w} (O.obj X)).symm.toRingHom).obj (M.obj X)
  map {X Y} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars
      (Shrink.ringEquiv.{w} (O.obj X)).symm.toRingHom).obj (M.obj X))
    (Y := (ModuleCat.restrictScalars (O.map f).hom).obj
      ((ModuleCat.restrictScalars
        (Shrink.ringEquiv.{w} (O.obj Y)).symm.toRingHom).obj (M.obj Y)))
    { toFun := M.map f
      map_add' := (M.map f).hom.map_add
      map_smul' := by
        intro a m
        change M.map f ((Shrink.ringEquiv.{w} (O.obj X)).symm a • m) =
          (Shrink.ringEquiv.{w} (O.obj Y)).symm ((O.map f).hom a) • M.map f m
        rw [← CommRingCat.universeShrink_map_equiv_symm]
        exact M.map_smul f _ m }
  map_id X := by ext x; exact congrArg (fun k ↦ k x) (M.map_id X)
  map_comp f g := by ext x; exact M.map_comp_apply f g x

/-- Canonical coefficient shrinking on presheaves, for an independent section universe. -/
def functor : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat) ⥤
    PresheafOfModules.{v} (coefficients.{r, w} O) where
  obj := obj.{r, v, w} O
  map f :=
    { app X := (ModuleCat.restrictScalars
        (Shrink.ringEquiv.{w} (O.obj X)).toRingHom).map (f.app X)
      naturality g := by ext x; exact naturality_apply f g x }
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

/-- Its explicit inverse uses the inverse ring equivalences. -/
def inverse : PresheafOfModules.{v} (coefficients.{r, w} O) ⥤
    PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat) where
  obj := inverseObj.{r, v, w} O
  map f :=
    { app X := (ModuleCat.restrictScalars
        (Shrink.ringEquiv.{w} (O.obj X)).symm.toRingHom).map (f.app X)
      naturality g := by ext x; exact naturality_apply f g x }
  map_id M := by ext X x; rfl
  map_comp f g := by ext X x; rfl

/-- The unit is the existing module coefficient-equivalence unit on each section. -/
def unitIso : 𝟭 _ ≅ functor.{r, v, w} O ⋙ inverse O :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk
      (fun X ↦ (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
        (Shrink.ringEquiv.{w} (O.obj X))).unitIso.app (M.obj X))
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

/-- The counit uses the same canonical owner, with both inverse laws already proved. -/
def counitIso : inverse.{r, v, w} O ⋙ functor O ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk
      (fun X ↦ (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
        (Shrink.ringEquiv.{w} (O.obj X))).counitIso.app (M.obj X))
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

/-- Coefficient resizing is an actual equivalence, with unchanged section carriers. -/
def equivalence : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat) ≌
    PresheafOfModules.{v} (coefficients.{r, w} O) where
  functor := functor O
  inverse := inverse O
  unitIso := unitIso O
  counitIso := counitIso O
  functor_unitIso_comp M := by ext X x; rfl

@[simp]
theorem obj_map (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (m : M.obj X) :
    (obj.{r, v, w} O M).map f m = M.map f m := rfl

@[simp]
theorem functor_map_app {M N : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat)}
    (f : M ⟶ N) (X : Cᵒᵖ) (m : M.obj X) :
    ((functor.{r, v, w} O).map f).app X m = f.app X m := rfl

end PresheafOfModules.UniverseLift.CoefficientShrink

namespace PresheafOfModules.UniverseLift.CoefficientShrink

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [UnivLE.{r, w}] (F : C ⥤ D)
  {O : Cᵒᵖ ⥤ CommRingCat.{r}} {O' : Dᵒᵖ ⥤ CommRingCat.{r}}
  (b : O ⟶ F.op ⋙ O')

/-- Resize the specified coefficient map, using the same ring functor on both sides. -/
abbrev mapCoefficients : O ⋙ CommRingCat.universeShrink.{r, w} ⟶
    F.op ⋙ O' ⋙ CommRingCat.universeShrink.{r, w} :=
  Functor.whiskerRight b CommRingCat.universeShrink

/-- Pushforward commutes with this actual coefficient equivalence. Section
components reuse the canonical composition isomorphisms for scalar restriction. -/
def pushforwardIso :
    pushforward.{v} (Pushforward.ringMap F b) ⋙ functor.{r, v, w} O ≅
      functor.{r, v, w} O' ⋙
        pushforward.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b)) :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk (fun X ↦
      ((ModuleCat.restrictScalarsComp'
        (Shrink.ringEquiv.{w} (O.obj X)).toRingHom (b.app X).hom _ rfl).app
          (M.obj (F.op.obj X))).symm ≪≫
      ((ModuleCat.restrictScalarsComp'
        (((CommRingCat.universeShrink.{r, w}).map (b.app X)).hom)
        (Shrink.ringEquiv.{w} (O'.obj (F.op.obj X))).toRingHom
        ((b.app X).hom.comp (Shrink.ringEquiv.{w} (O.obj X)).toRingHom)
        (by apply RingHom.ext; intro a; exact (CommRingCat.universeShrink_map_apply (b.app X) a).symm)).app
          (M.obj (F.op.obj X))))
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

@[simp]
theorem pushforwardIso_hom_app (M : PresheafOfModules.{v} (O' ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (m : M.obj (F.op.obj X)) :
    ((pushforwardIso.{r, v, w} F b).hom.app M).app X m = m := rfl

@[simp]
theorem pushforwardIso_inv_app (M : PresheafOfModules.{v} (O' ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (m : M.obj (F.op.obj X)) :
    ((pushforwardIso.{r, v, w} F b).inv.app M).app X m = m := rfl

end PresheafOfModules.UniverseLift.CoefficientShrink

namespace PresheafOfModules.UniverseLift.CoefficientShrink

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [UnivLE.{r, w}] (F : C ⥤ D)
  {O : Cᵒᵖ ⥤ CommRingCat.{r}} {O' : Dᵒᵖ ⥤ CommRingCat.{r}}
  (b : O ⟶ F.op ⋙ O')

/-- The inverse coefficient transport also commutes with pushforward, using
canonical scalar-restriction composition and the encoding calculation. -/
def inversePushforwardIso :
    inverse.{r, v, w} O' ⋙ pushforward.{v} (Pushforward.ringMap F b) ≅
      pushforward.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b)) ⋙
        inverse.{r, v, w} O :=
  NatIso.ofComponents
    (fun M ↦ PresheafOfModules.isoMk (fun X ↦
      ((ModuleCat.restrictScalarsComp' (b.app X).hom
        (Shrink.ringEquiv.{w} (O'.obj (F.op.obj X))).symm.toRingHom _ rfl).app
          (M.obj (F.op.obj X))).symm ≪≫
      ((ModuleCat.restrictScalarsComp'
        (Shrink.ringEquiv.{w} (O.obj X)).symm.toRingHom
        (((CommRingCat.universeShrink.{r, w}).map (b.app X)).hom)
        ((Shrink.ringEquiv.{w} (O'.obj (F.op.obj X))).symm.toRingHom.comp (b.app X).hom)
        (by apply RingHom.ext; intro a; exact (CommRingCat.universeShrink_map_equiv_symm (b.app X) a).symm)).app
          (M.obj (F.op.obj X))))
      (fun {X Y} f ↦ by ext x; rfl))
    (fun f ↦ by ext X x; rfl)

variable [(pushforward.{v} (Pushforward.ringMap F b)).IsRightAdjoint]

/-- Conjugating the original pushforward by the actual coefficient equivalence
recovers the resized pushforward. -/
def conjugatePushforwardIso :
    inverse.{r, v, w} O' ⋙ pushforward.{v} (Pushforward.ringMap F b) ⋙
        functor.{r, v, w} O ≅
      pushforward.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b)) :=
  Functor.isoWhiskerLeft (inverse.{r, v, w} O') (pushforwardIso.{r, v, w} F b) ≪≫
    (Functor.associator (inverse.{r, v, w} O') (functor.{r, v, w} O') _).symm ≪≫
    Functor.isoWhiskerRight (counitIso.{r, v, w} O') _ ≪≫ Functor.leftUnitor _

/-- A completely specified transported adjunction supplies existence after resizing. -/
def transportedAdjunction :
    inverse.{r, v, w} O ⋙ pullback.{v} (Pushforward.ringMap F b) ⋙
        functor.{r, v, w} O' ⊣
      pushforward.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b)) :=
  (((equivalence.{r, v, w} O).symm.toAdjunction.comp
      (pullbackPushforwardAdjunction.{v} (Pushforward.ringMap F b))).comp
        (equivalence.{r, v, w} O').toAdjunction).ofNatIsoRight
    (conjugatePushforwardIso.{r, v, w} F b)

/-- Resizing coefficients preserves the existence of the original left adjoint.
The witness is the transported adjunction, rather than an admitted certificate. -/
theorem pushforward_isRightAdjoint :
    (pushforward.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b))).IsRightAdjoint :=
  (transportedAdjunction.{r, v, w} F b).isRightAdjoint

/-- The public pullback for the resized coefficient map, with its existence
certificate supplied internally by the actual transported adjunction. -/
def pullbackFunctor : PresheafOfModules.{v} (coefficients.{r, w} O) ⥤
    PresheafOfModules.{v} (coefficients.{r, w} O') :=
  letI := pushforward_isRightAdjoint.{r, v, w} F b
  pullback.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b))

/-- Its original public adjunction. -/
def adjunction : pullbackFunctor.{r, v, w} F b ⊣
    pushforward.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b)) :=
  letI := pushforward_isRightAdjoint.{r, v, w} F b
  pullbackPushforwardAdjunction.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b))

/-- Comparison between the two specified pullbacks. Its two maps are mates of
the two explicitly given inverse pushforward maps, using complete adjunctions. -/
def pullbackIso :
    functor.{r, v, w} O ⋙ pullbackFunctor.{r, v, w} F b ≅
      pullback.{v} (Pushforward.ringMap F b) ⋙ functor.{r, v, w} O' :=
  (conjugateIsoEquiv
    ((pullbackPushforwardAdjunction.{v} (Pushforward.ringMap F b)).comp
      (equivalence.{r, v, w} O').toAdjunction)
    ((equivalence.{r, v, w} O).toAdjunction.comp (adjunction.{r, v, w} F b))).symm
      (inversePushforwardIso.{r, v, w} F b)

end PresheafOfModules.UniverseLift.CoefficientShrink

namespace PresheafOfModules.UniverseLift.CoefficientShrink

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  [UnivLE.{r, w}] (F : C ⥤ D)
  {O : Cᵒᵖ ⥤ CommRingCat.{r}} {O' : Dᵒᵖ ⥤ CommRingCat.{r}}
  (b : O ⟶ F.op ⋙ O')
  [(pushforward.{v} (Pushforward.ringMap F b)).IsRightAdjoint]

/-- The resized comparison carries the specified resized unit to the original
public unit, on the unchanged section carriers. -/
@[simp]
theorem pullbackIso_unit_app (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (m : M.obj X) :
    ((pullbackIso.{r, v, w} F b).hom.app M).app (F.op.obj X)
        (((adjunction.{r, v, w} F b).unit.app ((functor.{r, v, w} O).obj M)).app X m) =
      ((pullbackPushforwardAdjunction.{v} (Pushforward.ringMap F b)).unit.app M).app X m := by
  have h := unit_conjugateEquiv_symm
    ((pullbackPushforwardAdjunction.{v} (Pushforward.ringMap F b)).comp
      (equivalence.{r, v, w} O').toAdjunction)
    ((equivalence.{r, v, w} O).toAdjunction.comp (adjunction.{r, v, w} F b))
    (inversePushforwardIso.{r, v, w} F b).hom M
  exact (congrArg (fun f ↦ f.app X m) h).symm

/-- The full unit square for the coefficient comparison. -/
@[reassoc]
theorem unit_pullbackIso (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat)) :
    (adjunction.{r, v, w} F b).unit.app ((functor.{r, v, w} O).obj M) ≫
        (pushforward.{v} (Pushforward.ringMap F (mapCoefficients.{r, w} F b))).map
          ((pullbackIso.{r, v, w} F b).hom.app M) =
      (functor.{r, v, w} O).map
          ((pullbackPushforwardAdjunction.{v} (Pushforward.ringMap F b)).unit.app M) ≫
        (pushforwardIso.{r, v, w} F b).hom.app
          ((pullback.{v} (Pushforward.ringMap F b)).obj M) := by
  ext X m
  exact pullbackIso_unit_app F b M X m

/-- The actual inverse recovers the resized public unit. -/
@[simp]
theorem pullbackIso_inv_unit_app (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (m : M.obj X) :
    ((pullbackIso.{r, v, w} F b).inv.app M).app (F.op.obj X)
        (((pullbackPushforwardAdjunction.{v} (Pushforward.ringMap F b)).unit.app M).app X m) =
      ((adjunction.{r, v, w} F b).unit.app ((functor.{r, v, w} O).obj M)).app X m := by
  have h := congrArg (fun f ↦ f.app (F.op.obj X)
      (((adjunction.{r, v, w} F b).unit.app ((functor.{r, v, w} O).obj M)).app X m))
    ((pullbackIso.{r, v, w} F b).app M).hom_inv_id
  change ((pullbackIso.{r, v, w} F b).inv.app M).app (F.op.obj X)
      (((pullbackIso.{r, v, w} F b).hom.app M).app (F.op.obj X)
        (((adjunction.{r, v, w} F b).unit.app ((functor.{r, v, w} O).obj M)).app X m)) = _ at h
  rw [pullbackIso_unit_app] at h
  exact h

end PresheafOfModules.UniverseLift.CoefficientShrink

namespace PresheafOfModules.UniverseLift.CoefficientShrink

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open scoped ChangeOfRings

variable {C : Type uC} [Category.{vC} C] [UnivLE.{r, w}]
  {O O' : Cᵒᵖ ⥤ CommRingCat.{r}} (b : O ⟶ O')

/-- Scalar extension followed by coefficient shrinking is left adjoint to the
actual inverse coefficient transport followed by restriction. -/
def tensorThenShrinkAdjunction :
    SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
        functor.{r, max r v w, w} O' ⊣
      inverse.{r, max r v w, w} O' ⋙
        restrictScalars (SameSiteTensorExtension.ringMap b) :=
  (SameSiteTensorExtension.WithSectionUniverse.adjunction b).comp
    (equivalence.{r, max r v w, w} O').toAdjunction

/-- Coefficient shrinking followed by tensor extension uses the same explicit
ring resize as `mapCoefficients`, with no selected pullback functor. -/
def shrinkThenTensorAdjunction :
    functor.{r, max r v w, w} O ⋙
        SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
          (Functor.whiskerRight b CommRingCat.universeShrink) ⊣
      restrictScalars (SameSiteTensorExtension.ringMap
          (Functor.whiskerRight b CommRingCat.universeShrink)) ⋙
        inverse.{r, max r v w, w} O :=
  (equivalence.{r, max r v w, w} O).toAdjunction.comp
    (SameSiteTensorExtension.WithSectionUniverse.adjunction _)

/-- The two inverse coefficient/restriction maps are the existing identity-on-sections
comparison, specialized to the identity functor of the site. -/
def inverseRestrictionIso :
    inverse.{r, max r v w, w} O' ⋙
        restrictScalars (SameSiteTensorExtension.ringMap b) ≅
      restrictScalars (SameSiteTensorExtension.ringMap
          (Functor.whiskerRight b CommRingCat.universeShrink)) ⋙
        inverse.{r, max r v w, w} O :=
  inversePushforwardIso.{r, max r v w, w} (𝟭 C) b

/-- The canonical tensor/coefficient comparison. Both maps are the explicit mates
of identity-on-sections scalar restriction; no existence or invertibility
certificate is used to select either map. The section universe is independent
of both coefficient universes. -/
def tensorIso :
    functor.{r, max r v w, w} O ⋙
        SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
          (Functor.whiskerRight b CommRingCat.universeShrink) ≅
      SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
        functor.{r, max r v w, w} O' :=
  (conjugateIsoEquiv (tensorThenShrinkAdjunction.{r, v, w} b)
    (shrinkThenTensorAdjunction.{r, v, w} b)).symm
      (inverseRestrictionIso.{r, v, w} b)

/-- The same comparison for modules in an arbitrary original section universe:
first use the existing explicit section lift into the common tensor universe. -/
def tensorIsoOnLift :
    PresheafOfModules.UniverseLift.functor.{r, v, max r w} (O ⋙ forget₂ _ RingCat) ⋙
      (functor.{r, max r v w, w} O ⋙
        SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
          (Functor.whiskerRight b CommRingCat.universeShrink)) ≅
    PresheafOfModules.UniverseLift.functor.{r, v, max r w} (O ⋙ forget₂ _ RingCat) ⋙
      (SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
        functor.{r, max r v w, w} O') :=
  Functor.isoWhiskerLeft
    (PresheafOfModules.UniverseLift.functor.{r, v, max r w} (O ⋙ forget₂ _ RingCat))
    (tensorIso.{r, v, w} b)

/-- The full forward unit square, before evaluation at a section. -/
@[reassoc]
theorem tensorIso_unit_hom
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat)) :
    (tensorThenShrinkAdjunction.{r, v, w} b).unit.app M ≫
      (inverseRestrictionIso.{r, v, w} b).hom.app
        ((SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
          functor.{r, max r v w, w} O').obj M) =
    (shrinkThenTensorAdjunction.{r, v, w} b).unit.app M ≫
      (restrictScalars (SameSiteTensorExtension.ringMap
        (Functor.whiskerRight b CommRingCat.universeShrink)) ⋙
          inverse.{r, max r v w, w} O).map ((tensorIso.{r, v, w} b).hom.app M) :=
  unit_conjugateEquiv_symm (tensorThenShrinkAdjunction.{r, v, w} b)
    (shrinkThenTensorAdjunction.{r, v, w} b)
    (inverseRestrictionIso.{r, v, w} b).hom M

/-- The full inverse unit square. -/
@[reassoc]
theorem tensorIso_unit_inv
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat)) :
    (shrinkThenTensorAdjunction.{r, v, w} b).unit.app M ≫
      (inverseRestrictionIso.{r, v, w} b).inv.app
        ((functor.{r, max r v w, w} O ⋙
          SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
            (Functor.whiskerRight b CommRingCat.universeShrink)).obj M) =
    (tensorThenShrinkAdjunction.{r, v, w} b).unit.app M ≫
      (inverse.{r, max r v w, w} O' ⋙
        restrictScalars (SameSiteTensorExtension.ringMap b)).map
          ((tensorIso.{r, v, w} b).inv.app M) :=
  unit_conjugateEquiv_symm (shrinkThenTensorAdjunction.{r, v, w} b)
    (tensorThenShrinkAdjunction.{r, v, w} b)
    (inverseRestrictionIso.{r, v, w} b).inv M

/-- A resized pure tensor, using exactly the module structure of the coefficient
transport. The explicit carrier annotation prevents an unrelated scalar action. -/
def resizedTensor
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (a : Shrink.{w} (O'.obj X)) (m : M.obj X) :
    ((functor.{r, max r v w, w} O ⋙
      SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
        (Functor.whiskerRight b CommRingCat.universeShrink)).obj M).obj X :=
  a ⊗ₜ[Shrink.{w} (O.obj X),
    ((CommRingCat.universeShrink.{r, w}).map (b.app X)).hom]
      (show ((functor.{r, max r v w, w} O).obj M).obj X from m)

/-- The forward map takes the resized tensor unit to the original tensor unit. -/
@[simp]
theorem tensorIso_hom_one_tmul
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (m : M.obj X) :
    ((tensorIso.{r, v, w} b).hom.app M).app X (resizedTensor.{r, v, w} b M X 1 m) =
      (1 : O'.obj X) ⊗ₜ[O.obj X, (b.app X).hom] m := by
  have h := unit_conjugateEquiv_symm
    (tensorThenShrinkAdjunction.{r, v, w} b)
    (shrinkThenTensorAdjunction.{r, v, w} b)
    (inverseRestrictionIso.{r, v, w} b).hom M
  exact (congrArg (fun f ↦ f.app X m) h).symm

/-- On a general pure tensor, the forward map decodes its coefficient. -/
@[simp]
theorem tensorIso_hom_tmul
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (a : Shrink.{w} (O'.obj X)) (m : M.obj X) :
    ((tensorIso.{r, v, w} b).hom.app M).app X (resizedTensor.{r, v, w} b M X a m) =
      (Shrink.ringEquiv.{w} (O'.obj X) a) ⊗ₜ[O.obj X, (b.app X).hom] m := by
  have h := (((tensorIso.{r, v, w} b).hom.app M).app X).hom.map_smul a
    (resizedTensor.{r, v, w} b M X 1 m)
  change ((tensorIso.{r, v, w} b).hom.app M).app X
      (resizedTensor.{r, v, w} b M X (a * 1) m) =
    a • (((tensorIso.{r, v, w} b).hom.app M).app X
      (resizedTensor.{r, v, w} b M X 1 m)) at h
  rw [mul_one, tensorIso_hom_one_tmul.{r, v, w}] at h
  change ((tensorIso.{r, v, w} b).hom.app M).app X (resizedTensor.{r, v, w} b M X a m) =
    ((Shrink.ringEquiv.{w} (O'.obj X) a) * 1) ⊗ₜ[O.obj X, (b.app X).hom] m at h
  simpa only [mul_one] using h

/-- The inverse map recovers the resized tensor unit. -/
@[simp]
theorem tensorIso_inv_one_tmul
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (m : M.obj X) :
    ((tensorIso.{r, v, w} b).inv.app M).app X
        ((1 : O'.obj X) ⊗ₜ[O.obj X, (b.app X).hom] m) =
      resizedTensor.{r, v, w} b M X 1 m := by
  have h := congrArg (fun f ↦ f.app X (resizedTensor.{r, v, w} b M X 1 m))
    ((tensorIso.{r, v, w} b).hom_inv_id_app M)
  change ((tensorIso.{r, v, w} b).inv.app M).app X
    (((tensorIso.{r, v, w} b).hom.app M).app X (resizedTensor.{r, v, w} b M X 1 m)) =
      resizedTensor.{r, v, w} b M X 1 m at h
  rw [tensorIso_hom_one_tmul.{r, v, w}] at h
  exact h

/-- On a general pure tensor, the inverse map encodes its coefficient. -/
@[simp]
theorem tensorIso_inv_tmul
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (a : O'.obj X) (m : M.obj X) :
    ((tensorIso.{r, v, w} b).inv.app M).app X
        (a ⊗ₜ[O.obj X, (b.app X).hom] m) =
      resizedTensor.{r, v, w} b M X ((Shrink.ringEquiv.{w} (O'.obj X)).symm a) m := by
  have h := congrArg (fun f ↦ f.app X
      (resizedTensor.{r, v, w} b M X ((Shrink.ringEquiv.{w} (O'.obj X)).symm a) m))
    ((tensorIso.{r, v, w} b).hom_inv_id_app M)
  change ((tensorIso.{r, v, w} b).inv.app M).app X
    (((tensorIso.{r, v, w} b).hom.app M).app X
      (resizedTensor.{r, v, w} b M X ((Shrink.ringEquiv.{w} (O'.obj X)).symm a) m)) =
      resizedTensor.{r, v, w} b M X ((Shrink.ringEquiv.{w} (O'.obj X)).symm a) m at h
  rw [tensorIso_hom_tmul.{r, v, w}, RingEquiv.apply_symm_apply] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- The lifted forward comparison decodes coefficients and retains each lifted section. -/
@[simp]
theorem tensorIsoOnLift_hom_tmul
    (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (a : Shrink.{w} (O'.obj X)) (m : M.obj X) :
    ((tensorIsoOnLift.{r, v, w} b).hom.app M).app X
      (resizedTensor.{r, v, w} b
        ((PresheafOfModules.UniverseLift.functor.{r, v, max r w}
          (O ⋙ forget₂ _ RingCat)).obj M) X a (ULift.up m)) =
      (Shrink.ringEquiv.{w} (O'.obj X) a) ⊗ₜ[O.obj X, (b.app X).hom] (ULift.up m) :=
  tensorIso_hom_tmul.{r, v, w} b
    ((PresheafOfModules.UniverseLift.functor.{r, v, max r w}
      (O ⋙ forget₂ _ RingCat)).obj M) X a (ULift.up m)

set_option maxHeartbeats 1000000 in
/-- The lifted inverse encodes coefficients, again without selecting a preimage. -/
@[simp]
theorem tensorIsoOnLift_inv_tmul
    (M : PresheafOfModules.{v} (O ⋙ forget₂ _ RingCat))
    (X : Cᵒᵖ) (a : O'.obj X) (m : M.obj X) :
    ((tensorIsoOnLift.{r, v, w} b).inv.app M).app X
        (a ⊗ₜ[O.obj X, (b.app X).hom] (ULift.up m)) =
      resizedTensor.{r, v, w} b
        ((PresheafOfModules.UniverseLift.functor.{r, v, max r w}
          (O ⋙ forget₂ _ RingCat)).obj M) X
        ((Shrink.ringEquiv.{w} (O'.obj X)).symm a) (ULift.up m) :=
  tensorIso_inv_tmul.{r, v, w} b
    ((PresheafOfModules.UniverseLift.functor.{r, v, max r w}
      (O ⋙ forget₂ _ RingCat)).obj M) X a (ULift.up m)

/-- Naturality in module presheaves of the forward comparison. -/
@[reassoc]
theorem tensorIso_hom_naturality
    {M N : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat)} (f : M ⟶ N) :
    (functor.{r, max r v w, w} O ⋙
      SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
        (Functor.whiskerRight b CommRingCat.universeShrink)).map f ≫
      (tensorIso.{r, v, w} b).hom.app N =
    (tensorIso.{r, v, w} b).hom.app M ≫
      (SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
        functor.{r, max r v w, w} O').map f :=
  (tensorIso.{r, v, w} b).hom.naturality f

/-- Naturality in module presheaves of the inverse comparison. -/
@[reassoc]
theorem tensorIso_inv_naturality
    {M N : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat)} (f : M ⟶ N) :
    (SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
      functor.{r, max r v w, w} O').map f ≫
      (tensorIso.{r, v, w} b).inv.app N =
    (tensorIso.{r, v, w} b).inv.app M ≫
      (functor.{r, max r v w, w} O ⋙
        SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
          (Functor.whiskerRight b CommRingCat.universeShrink)).map f :=
  (tensorIso.{r, v, w} b).inv.naturality f

/-- Both comparisons are actual inverses as presheaf morphisms. -/
@[reassoc (attr := simp)]
theorem tensorIso_hom_inv_id
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat)) :
    (tensorIso.{r, v, w} b).hom.app M ≫ (tensorIso.{r, v, w} b).inv.app M = 𝟙 _ :=
  ((tensorIso.{r, v, w} b).app M).hom_inv_id

/-- The reverse inverse law. -/
@[reassoc (attr := simp)]
theorem tensorIso_inv_hom_id
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat)) :
    (tensorIso.{r, v, w} b).inv.app M ≫ (tensorIso.{r, v, w} b).hom.app M = 𝟙 _ :=
  ((tensorIso.{r, v, w} b).app M).inv_hom_id

/-- Compatibility with restrictions is built into the forward presheaf map. -/
theorem tensorIso_hom_restriction
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat))
    {X Y : Cᵒᵖ} (i : X ⟶ Y)
    (m : ((functor.{r, max r v w, w} O ⋙
      SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
        (Functor.whiskerRight b CommRingCat.universeShrink)).obj M).obj X) :
    ((tensorIso.{r, v, w} b).hom.app M).app Y
      (((functor.{r, max r v w, w} O ⋙
        SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
          (Functor.whiskerRight b CommRingCat.universeShrink)).obj M).map i m) =
    ((SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
      functor.{r, max r v w, w} O').obj M).map i
        (((tensorIso.{r, v, w} b).hom.app M).app X m) :=
  naturality_apply ((tensorIso.{r, v, w} b).hom.app M) i m

/-- Compatibility with restrictions also holds for the actual inverse. -/
theorem tensorIso_inv_restriction
    (M : PresheafOfModules.{max r v w} (O ⋙ forget₂ _ RingCat))
    {X Y : Cᵒᵖ} (i : X ⟶ Y)
    (m : ((SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
      functor.{r, max r v w, w} O').obj M).obj X) :
    ((tensorIso.{r, v, w} b).inv.app M).app Y
      (((SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, r, max v w} b ⋙
        functor.{r, max r v w, w} O').obj M).map i m) =
    ((functor.{r, max r v w, w} O ⋙
      SameSiteTensorExtension.WithSectionUniverse.functor.{uC, vC, w, max r v}
        (Functor.whiskerRight b CommRingCat.universeShrink)).obj M).map i
        (((tensorIso.{r, v, w} b).inv.app M).app X m) :=
  naturality_apply ((tensorIso.{r, v, w} b).inv.app M) i m

end PresheafOfModules.UniverseLift.CoefficientShrink

namespace PresheafOfModules.UniverseLift

variable {C : Type uC} [Category.{vC} C]
  {R S : Cᵒᵖ ⥤ RingCat.{r}} (α : R ⟶ S)

/-- For sections in an arbitrary original universe, first lift the section
carriers and then apply the explicit general-ring quotient construction.
The output universe contains both the coefficients and the original sections. -/
def generalExtensionOnLift : PresheafOfModules.{v} R ⥤ PresheafOfModules.{max r v} S :=
  functor.{r, v, r} R ⋙
    SameSiteTensorExtension.General.WithSectionUniverse.functor α

/-- The restriction of a generator is again the corresponding generator,
including when the original sections live below the coefficient universe. -/
theorem generalExtensionOnLift_restriction_generator (M : PresheafOfModules.{v} R)
    {X Y : Cᵒᵖ} (i : X ⟶ Y) (m : M.obj X) :
    ((generalExtensionOnLift α).obj M).map i
      (SameSiteTensorExtension.General.generator (α.app X).hom
        (((functor.{r, v, r} R).obj M).obj X) (ULift.up m)) =
    SameSiteTensorExtension.General.generator (α.app Y).hom
      (((functor.{r, v, r} R).obj M).obj Y) (ULift.up (M.map i m)) :=
  SameSiteTensorExtension.General.WithSectionUniverse.restriction_generator α
    ((functor.{r, v, r} R).obj M) i (ULift.up m)

end PresheafOfModules.UniverseLift
