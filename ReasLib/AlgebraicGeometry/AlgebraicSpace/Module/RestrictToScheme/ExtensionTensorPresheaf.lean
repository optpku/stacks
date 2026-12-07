module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Extension
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Pullback.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! # The commutative presheaf presentation of epsilon

The coefficient morphism below retains the actual epsilon ring map. In particular,
its pullback uses the same small-source adjunction certificate as `epsilonPullback`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
open scoped TensorProduct

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction

variable {S : Scheme.{u}}

/-- Global functions on the actual source open subschemes, with commutativity retained. -/
abbrev epsilonCommSource (Z : Over S) : Z.left.Opensᵒᵖ ⥤ CommRingCat.{u} :=
  (Z.left.restrictFunctor ⋙ Over.forget Z.left).op ⋙ Scheme.Γ

/-- The commutative lift of the specified epsilon structure map. -/
def epsilonCommMap (Z : Over S) :
    epsilonCommSource Z ⟶ (epsilon Z).base.op ⋙ commStructurePresheaf (ofOver Z) where
  app V := CommRingCat.ofHom (((epsilon Z).structureSheafMap.hom.app V).hom)
  naturality V W f := by
    apply (forget₂ CommRingCat RingCat).map_injective
    exact (epsilon Z).structureSheafMap.hom.naturality f

/-- Forgetting commutativity recovers the actual map, not merely an isomorphic map. -/
theorem epsilonCommMap_ringMap (Z : Over S) :
    PresheafOfModules.Pullback.ringMap (epsilon Z).base (epsilonCommMap Z) =
      (epsilon Z).structureSheafMap.hom := by
  rfl

/-- Use exactly the right-adjoint certificate stored in the epsilon construction. -/
abbrev epsilonCommPresheaf_isRightAdjoint (Z : Over S) :
    (PresheafOfModules.pushforward.{u}
      (PresheafOfModules.Pullback.ringMap (epsilon Z).base (epsilonCommMap Z))).IsRightAdjoint :=
  epsilonPresheaf_isRightAdjoint Z

attribute [local instance] epsilonCommPresheaf_isRightAdjoint

/-- The presheaf stage before epsilon sheafification. -/
abbrev epsilonPresheafPullback (Z : Over S) :=
  @PresheafOfModules.pullback.{u} _ _ _ _ _ _ _
    (epsilon Z).structureSheafMap.hom (epsilonPresheaf_isRightAdjoint Z)

/-- The commutative presentation has the very same pullback functor. -/
theorem epsilonPresheafPullback_eq (Z : Over S) :
    PresheafOfModules.pullback
      (PresheafOfModules.Pullback.ringMap (epsilon Z).base (epsilonCommMap Z)) =
      epsilonPresheafPullback Z := rfl

/-- Target homs have the coefficient universe; this proof uses the actual Hom
universe, rather than the deferred stalk-module instance. -/
theorem epsilonTarget_locallySmall (Z : Over S) :
    LocallySmall.{u} (smallEtaleSite (ofOver Z)) :=
  CategoryTheory.locallySmall_self _

/-- The open-subscheme functor is an equivalence: the inverse takes the open
range, and both comparison maps are the native open-immersion isomorphisms. -/
def epsilonOpenSiteEquivalence (Z : Over S) :
    Z.left.Opens ≌ Z.left.smallZariskiSite := by
  let Y := Z.left
  let F := Scheme.smallZariskiOpenFunctor Y
  have thin {A B : Y.smallZariskiSite} (f g : A ⟶ B) : f = g := by
    apply MorphismProperty.Over.Hom.ext
    letI : AlgebraicGeometry.IsOpenImmersion B.hom := B.prop
    apply (cancel_mono B.hom).mp
    exact f.w.trans g.w.symm
  let counit (W : Y.smallZariskiSite) :
      (Scheme.smallZariskiRangeFunctor Y ⋙ F).obj W ≅ W :=
    MorphismProperty.Over.isoMk
      (@Scheme.Hom.isoOpensRange W.left Y W.hom W.prop).symm
      (@Scheme.Hom.isoOpensRange_inv_comp W.left Y W.hom W.prop)
  exact
    { functor := F
      inverse := Scheme.smallZariskiRangeFunctor Y
      unitIso := Scheme.smallZariskiOpenUnitIso Y
      counitIso := NatIso.ofComponents counit (fun _ ↦ thin _ _)
      functor_unitIso_comp := fun _ ↦ thin _ _ }

/-- Flatness belongs to the fixed site functor, with no condition on modules.
Finite limits of source opens use the full open and intersections; the inclusion
of open immersions into the étale site preserves these limits. -/
theorem epsilonBase_representablyFlat (Z : Over S) :
    RepresentablyFlat (epsilon Z).base := by
  letI : (Scheme.smallZariskiOpenFunctor Z.left).IsEquivalence :=
    (epsilonOpenSiteEquivalence Z).isEquivalence_functor
  letI : (schemeEtaleToSmallEtale Z).IsEquivalence :=
    (SchemeEtaleModules.siteEquivalence Z).isEquivalence_functor
  change RepresentablyFlat
    ((Scheme.smallZariskiOpenFunctor Z.left ⋙
      Scheme.SiteRestriction.smallZariskiToSmallEtale Z.left) ⋙
      schemeEtaleToSmallEtale Z)
  infer_instance

/-- The full source open gives a terminal target chart. -/
def epsilonTopIsTerminal (Z : Over S) :
    Limits.IsTerminal ((epsilon Z).base.obj (⊤ : Z.left.Opens)) := by
  letI := epsilonBase_representablyFlat Z
  letI := preservesFiniteLimits_of_flat (epsilon Z).base
  exact Limits.IsTerminal.isTerminalObj (epsilon Z).base _ Limits.isTerminalTop

/-- Every target chart has a specified neighbourhood indexed by the full open. -/
def epsilonTopArrow (Z : Over S) (T : smallEtaleSite (ofOver Z)) :
    T ⟶ (epsilon Z).base.obj (⊤ : Z.left.Opens) :=
  (epsilonTopIsTerminal Z).from T

/-- The actual intersection cone, whose legs are inclusions of source opens. -/
def epsilonInfIsLimit (Z : Over S) (V W : Z.left.Opens) :
    Limits.IsLimit (Limits.BinaryFan.mk
      (homOfLE (inf_le_left : V ⊓ W ≤ V)) (homOfLE (inf_le_right : V ⊓ W ≤ W))) :=
  Limits.BinaryFan.isLimitMk
    (fun c ↦ homOfLE (le_inf c.fst.le c.snd.le))
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)

/-- Epsilon preserves this concrete intersection cone. -/
def epsilonInfImageIsLimit (Z : Over S) (V W : Z.left.Opens) :
    Limits.IsLimit (Limits.BinaryFan.mk
      ((epsilon Z).base.map (homOfLE (inf_le_left : V ⊓ W ≤ V)))
      ((epsilon Z).base.map (homOfLE (inf_le_right : V ⊓ W ≤ W)))) := by
  letI := epsilonBase_representablyFlat Z
  letI := preservesFiniteLimits_of_flat (epsilon Z).base
  exact Limits.mapIsLimitOfPreservesOfIsLimit (epsilon Z).base _ _
    (epsilonInfIsLimit Z V W)

/-- Common refinement over the intersection of two source opens. -/
def epsilonCommonRefinement (Z : Over S) (T : smallEtaleSite (ofOver Z))
    (V W : Z.left.Opens) (f : T ⟶ (epsilon Z).base.obj V)
    (g : T ⟶ (epsilon Z).base.obj W) : T ⟶ (epsilon Z).base.obj (V ⊓ W) :=
  Limits.BinaryFan.IsLimit.lift (epsilonInfImageIsLimit Z V W) f g

@[simp] theorem epsilonCommonRefinement_left (Z : Over S)
    (T : smallEtaleSite (ofOver Z)) (V W : Z.left.Opens)
    (f : T ⟶ (epsilon Z).base.obj V) (g : T ⟶ (epsilon Z).base.obj W) :
    epsilonCommonRefinement Z T V W f g ≫
      (epsilon Z).base.map (homOfLE (inf_le_left : V ⊓ W ≤ V)) = f :=
  Limits.BinaryFan.IsLimit.lift_fst (epsilonInfImageIsLimit Z V W) f g

@[simp] theorem epsilonCommonRefinement_right (Z : Over S)
    (T : smallEtaleSite (ofOver Z)) (V W : Z.left.Opens)
    (f : T ⟶ (epsilon Z).base.obj V) (g : T ⟶ (epsilon Z).base.obj W) :
    epsilonCommonRefinement Z T V W f g ≫
      (epsilon Z).base.map (homOfLE (inf_le_right : V ⊓ W ≤ W)) = g :=
  Limits.BinaryFan.IsLimit.lift_snd (epsilonInfImageIsLimit Z V W) f g

/-- The prescribed comparison, with no freeness or quasi-coherence restriction. -/
abbrev epsilonPresheafTensorComparison (Z : Over S)
    (M N : PresheafOfModules.{u} (ringPresheaf (epsilonCommSource Z))) :=
  PresheafOfModules.Pullback.tensorComparison (epsilon Z).base (epsilonCommMap Z) M N

/-- The comparison is the original adjunction transpose of the two units and
pushforward's tensor comparison. -/
theorem epsilonPresheafTensorComparison_eq (Z : Over S)
    (M N : PresheafOfModules.{u} (ringPresheaf (epsilonCommSource Z))) :
    epsilonPresheafTensorComparison Z M N =
      ((PresheafOfModules.pullbackPushforwardAdjunction
        (epsilon Z).structureSheafMap.hom).homEquiv _ _).symm
        (((PresheafOfModules.pullbackPushforwardAdjunction
          (epsilon Z).structureSheafMap.hom).unit.app M ⊗ₘ
          (PresheafOfModules.pullbackPushforwardAdjunction
            (epsilon Z).structureSheafMap.hom).unit.app N) ≫
          PresheafOfModules.Pushforward.tensorComparison (epsilon Z).base (epsilonCommMap Z)
            ((epsilonPresheafPullback Z).obj M) ((epsilonPresheafPullback Z).obj N)) :=
  PresheafOfModules.Pullback.tensorComparison_eq (epsilon Z).base (epsilonCommMap Z) M N

/-- The specified tensor comparison is invertible for arbitrary source presheaves.
This explicitly calls the proved locally-small theorem. -/
theorem epsilonPresheafTensorComparison_isIso (Z : Over S)
    (M N : PresheafOfModules.{u} (ringPresheaf (epsilonCommSource Z))) :
    IsIso (epsilonPresheafTensorComparison Z M N) := by
  letI := epsilonTarget_locallySmall Z
  letI := epsilonBase_representablyFlat Z
  exact PresheafOfModules.Pullback.tensorComparison_isIso_of_locallySmall
    (epsilon Z).base (epsilonCommMap Z) M N

/-- The inverse is that of the certified original adjunction mate. -/
def epsilonPresheafTensorIso (Z : Over S)
    (M N : PresheafOfModules.{u} (ringPresheaf (epsilonCommSource Z))) :=
  PresheafOfModules.Pullback.tensorIsoOf (epsilon Z).base (epsilonCommMap Z) M N
    (epsilonPresheafTensorComparison_isIso Z M N)

@[simp] theorem epsilonPresheafTensorIso_hom (Z : Over S)
    (M N : PresheafOfModules.{u} (ringPresheaf (epsilonCommSource Z))) :
    (epsilonPresheafTensorIso Z M N).hom = epsilonPresheafTensorComparison Z M N := rfl

/-- The comparison on restricted unit generators is the tensor of those units. -/
theorem epsilonPresheafTensorComparison_unitGenerator (Z : Over S)
    (M N : PresheafOfModules.{u} (ringPresheaf (epsilonCommSource Z)))
    (T : (smallEtaleSite (ofOver Z))ᵒᵖ)
    (i : (StructuredArrow T.unop (epsilon Z).base)ᵒᵖ)
    (m : M.obj (op i.unop.right)) (n : N.obj (op i.unop.right)) :
    (epsilonPresheafTensorComparison Z M N).app T
      (PresheafOfModules.Pullback.Pointwise.sectionMap (epsilon Z).base (epsilonCommMap Z) T
        ((PresheafOfModules.pullbackPushforwardAdjunction
          (epsilon Z).structureSheafMap.hom).unit.app (M ⊗ N)) i
        (m ⊗ₜ[(epsilonCommSource Z).obj (op i.unop.right)] n)) =
      (PresheafOfModules.Pullback.Pointwise.sectionMap (epsilon Z).base (epsilonCommMap Z) T
        ((PresheafOfModules.pullbackPushforwardAdjunction
          (epsilon Z).structureSheafMap.hom).unit.app M) i m) ⊗ₜ[(commStructurePresheaf (ofOver Z)).obj T]
      (PresheafOfModules.Pullback.Pointwise.sectionMap (epsilon Z).base (epsilonCommMap Z) T
        ((PresheafOfModules.pullbackPushforwardAdjunction
          (epsilon Z).structureSheafMap.hom).unit.app N) i n) :=
  PresheafOfModules.Pullback.tensorComparison_unitGenerator
    (epsilon Z).base (epsilonCommMap Z) M N T i m n

/-- The generator of the original explicit pullback is the generator used by the
commutative comparison, with the same adjunction unit. -/
theorem epsilonPresheafGenerator_eq (Z : Over S)
    (M : PresheafOfModules.{u} (ringPresheaf (epsilonCommSource Z)))
    (V : Z.left.Opens) (m : M.obj (op V)) :
    PresheafOfModules.SmallSourcePullback.generator (epsilon Z).structureSheafMap.hom
      M (op V) m =
      (((PresheafOfModules.pullbackPushforwardAdjunction
        (PresheafOfModules.Pullback.ringMap (epsilon Z).base (epsilonCommMap Z))).unit.app M).app
          (op V)).hom m := rfl

/-- After sheafification the same presheaf unit is the stored epsilon generator. -/
theorem epsilonGenerator_eq_presheafSheafify (Z : Over S) (M : epsilonSource Z)
    (V : Z.left.Opens) (m : M.val.obj (op V)) :
    epsilonGenerator Z M V m =
      ((CategoryTheory.toSheafify (smallEtaleTopology (ofOver Z))
        ((epsilonPresheafPullback Z).obj M.val).presheaf).app
          (op ((epsilon Z).base.obj V))).hom
        ((((PresheafOfModules.pullbackPushforwardAdjunction
          (PresheafOfModules.Pullback.ringMap (epsilon Z).base (epsilonCommMap Z))).unit.app
            M.val).app (op V)).hom m) :=
  epsilonGenerator_eq_sheafify Z M V m

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SchemeRestriction
