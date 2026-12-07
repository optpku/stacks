module

public import Mathlib.CategoryTheory.Sites.Limits
import ReasLib.CategoryTheory.Sites.AbelianSheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import ReasLib.CategoryTheory.MorphismProperty.OrdinalSmall
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.FunctorialInjectives
public import ReasLib.CategoryTheory.SmallObject.BoundedIteration

@[expose] public section

open CategoryTheory Limits
open CategoryTheory.SmallObject

universe wI w v u

namespace CategoryTheory.AbelianSheaf.InjectiveTower

noncomputable section

variable {C : Type u} [Category.{v} C] (K : GrothendieckTopology C)
variable [HasWeakSheafify K AddCommGrpCat.{max u v}]
variable [HasFunctorialInjectives AddCommGrpCat.{max u v}]
variable [UnivLE.{w, max u v}]

attribute [local instance 2000] Sheaf.instHasColimitsOfSize

/-- The chosen injective-target endofunctor on abelian presheaves. -/
@[stacks 01DK "presheaf injective-target functor"]
noncomputable abbrev presheafJ :
    (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :=
  AbelianPresheaf.injectiveFunctor C

/-- The chosen natural monomorphism from an abelian presheaf to its injective target. -/
@[stacks 01DK "presheaf functorial injective embedding"]
noncomputable abbrev presheafι :
    𝟭 (Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) ⟶ presheafJ :=
  AbelianPresheaf.injectiveι C

/-- The one-step injective enlargement functor on abelian sheaves. -/
noncomputable abbrev oneFunctor :
    Sheaf K AddCommGrpCat.{max u v} ⥤ Sheaf K AddCommGrpCat.{max u v} :=
  sheafToPresheaf K AddCommGrpCat.{max u v} ⋙ presheafJ ⋙
    presheafToSheaf K AddCommGrpCat.{max u v}

/-- The natural one-step map from an abelian sheaf to its injective enlargement. -/
@[stacks 01DM "one-step injective enlargement map"]
noncomputable def oneMap :
    𝟭 (Sheaf K AddCommGrpCat.{max u v}) ⟶ oneFunctor K :=
  (sheafificationNatIso K AddCommGrpCat.{max u v}).hom ≫
    Functor.whiskerRight
      (Functor.whiskerLeft
        (sheafToPresheaf K AddCommGrpCat.{max u v}) presheafι)
      (presheafToSheaf K AddCommGrpCat.{max u v})

/-- The one-step injective enlargement of an abelian sheaf. -/
noncomputable abbrev one (F : Sheaf K AddCommGrpCat.{max u v}) :
    Sheaf K AddCommGrpCat.{max u v} :=
  (oneFunctor K).obj F

/-- The component of the natural one-step enlargement map. -/
noncomputable abbrev ι (F : Sheaf K AddCommGrpCat.{max u v}) :
    F ⟶ one K F :=
  (oneMap K).app F

/-- Each component of the natural one-step enlargement map is a monomorphism. -/
@[stacks 01DM "monomorphic one-step injective enlargement"]
theorem mono_oneMap_app (F : Sheaf K AddCommGrpCat.{max u v}) :
    Mono (ι K F) := by
  change Mono (((sheafificationNatIso K AddCommGrpCat.{max u v}).app F).hom ≫
    (presheafToSheaf K AddCommGrpCat.{max u v}).map (presheafι.app F.obj))
  letI := AbelianSheaf.hasSheafify K
  haveI : Mono (presheafι.app F.obj) :=
    (AbelianPresheaf.hasFunctorialInjectives C).mono_app F.obj
  haveI : PreservesFiniteLimits (presheafToSheaf K AddCommGrpCat.{max u v}) :=
    HasSheafify.isLeftExact
  have hmap : Mono ((presheafToSheaf K AddCommGrpCat.{max u v}).map
      (presheafι.app F.obj)) :=
    preserves_mono_of_preservesLimit (presheafToSheaf K AddCommGrpCat.{max u v})
      (presheafι.app F.obj)
  exact mono_comp' inferInstance hmap

attribute [instance] mono_oneMap_app

/-- The natural one-step enlargement map is a monomorphism in the endofunctor category. -/
@[stacks 01DM "monomorphic one-step injective enlargement", instance]
theorem mono_oneMap : Mono (oneMap K) := by
  haveI : ∀ F, Mono ((oneMap K).app F) := fun F ↦ mono_oneMap_app K F
  exact NatTrans.mono_of_mono_app _

/-- The successor structure whose transfinite iteration produces the injective tower of `F`. -/
noncomputable def succStruct (F : Sheaf K AddCommGrpCat.{max u v}) :
    SuccStruct (Sheaf K AddCommGrpCat.{max u v}) where
  X₀ := F
  succ := one K
  toSucc := ι K

/-- The closed ordinal interval indexing the tower with top `β`. -/
abbrev Shape (β : Ordinal.{w}) := SmallObject.SuccStruct.OrdinalBounded.Shape β

/-- The bounded injective-tower diagram ending at `β`. -/
noncomputable abbrev diagram (β : Ordinal.{w})
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    Shape β ⥤ Sheaf K AddCommGrpCat.{max u v} :=
  SmallObject.SuccStruct.OrdinalBounded.diagram (succStruct K F) β

/-- The `α`-stage inside the bounded injective tower ending at `β`. -/
noncomputable abbrev stage {α β : Ordinal.{w}} (h : α ≤ β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    Sheaf K AddCommGrpCat.{max u v} :=
  SmallObject.SuccStruct.OrdinalBounded.obj (succStruct K F) h

/-- The top object `J_β(F)` of the bounded injective tower ending at `β`. -/
@[stacks 01DM "bounded injective tower"]
noncomputable abbrev J (β : Ordinal.{w}) (F : Sheaf K AddCommGrpCat.{max u v}) :
    Sheaf K AddCommGrpCat.{max u v} :=
  SmallObject.SuccStruct.OrdinalBounded.top (succStruct K F) β

/-- The canonical map between two stages of the same bounded injective tower. -/
@[stacks 01DN "bounded injective-tower transition"]
noncomputable def map {α₁ α₂ β : Ordinal.{w}} (h₁ : α₁ ≤ β) (h₂ : α₂ ≤ β)
    (h₁₂ : α₁ ≤ α₂) (F : Sheaf K AddCommGrpCat.{max u v}) :
    stage K h₁ F ⟶ stage K h₂ F :=
  SmallObject.SuccStruct.OrdinalBounded.map (succStruct K F) h₁ h₂ h₁₂

/-- All arrows of the continuous bounded tower are monomorphisms, since successor
arrows are monomorphisms and filtered colimits of abelian sheaves are exact. -/
theorem mono_diagram_map (β : Ordinal.{w}) (F : Sheaf K AddCommGrpCat.{max u v})
    {a b : Shape β} (f : a ⟶ b) : Mono ((diagram K β F).map f) := by
  have h : (succStruct K F).prop ≤
      MorphismProperty.monomorphisms (Sheaf K AddCommGrpCat.{max u v}) := by
    exact (MorphismProperty.ofHoms_le_iff _ _).2 (fun X ↦ mono_oneMap_app K X)
  letI : (MorphismProperty.monomorphisms
      (Sheaf K AddCommGrpCat.{max u v})).IsStableUnderTransfiniteComposition.{max u v} :=
    inferInstance
  letI : (MorphismProperty.monomorphisms
      (Sheaf K AddCommGrpCat.{max u v})).IsStableUnderTransfiniteComposition.{w} :=
    MorphismProperty.IsStableUnderTransfiniteComposition.shrink.{w, max u v} _
  exact (((succStruct K F).transfiniteCompositionOfShapeιIteration (Shape β)).ofLE h).mem_map f

/-- Every transition map in a bounded injective tower is a monomorphism. -/
@[stacks 01DN "monomorphic bounded-tower transition"]
theorem mono_map {α₁ α₂ β : Ordinal.{w}} (h₁ : α₁ ≤ β) (h₂ : α₂ ≤ β)
    (h₁₂ : α₁ ≤ α₂) (F : Sheaf K AddCommGrpCat.{max u v}) :
    Mono (map K h₁ h₂ h₁₂ F) := by
  exact mono_diagram_map K β F _

attribute [instance] mono_map

/-- The canonical map from a stage to the top of the same bounded injective tower. -/
@[stacks 01DN "bounded injective-tower map to the top"]
noncomputable def toTop {α β : Ordinal.{w}} (h : α ≤ β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    stage K h F ⟶ J K β F :=
  SmallObject.SuccStruct.OrdinalBounded.toTop (succStruct K F) h

/-- Every canonical map to the top of a bounded injective tower is a monomorphism. -/
@[stacks 01DN "monomorphic map to the tower top"]
theorem mono_toTop {α β : Ordinal.{w}} (h : α ≤ β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    Mono (toTop K h F) := by
  exact mono_map K h le_rfl h F

attribute [instance] mono_toTop

/-- The type of ordinal stages strictly below `β`. -/
abbrev Below (β : Ordinal.{w}) := Set.Iio β

/-- The stage selected by `α < β` inside the single bounded tower ending at `β`. -/
noncomputable abbrev belowStage {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    Sheaf K AddCommGrpCat.{max u v} :=
  stage K α.property.le F

/-- The canonical map from a stage strictly below `β` to the top of that same bounded tower. -/
noncomputable def belowToTop {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    belowStage K α F ⟶ J K β F :=
  toTop K α.property.le F

/-- The canonical map from a stage strictly below the top of a bounded injective tower is a
monomorphism. -/
theorem mono_belowToTop {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    Mono (belowToTop K α F) := by
  exact mono_toTop K α.property.le F

attribute [instance] mono_belowToTop

/-- The index immediately after `α < β` in the single bounded diagram ending at `β`. -/
noncomputable abbrev nextIndex {β : Ordinal.{w}} (α : Below β) : Shape β :=
  Order.succ (SmallObject.SuccStruct.OrdinalBounded.index α.property.le)

omit [HasFunctorialInjectives AddCommGrpCat.{max u v}]
  [UnivLE.{w, max u v}] in
/-- The index selected by `α < β` is not maximal in the bounded tower ending at `β`. -/
@[stacks 01DM "successor index below the tower top"]
theorem not_isMax_index {β : Ordinal.{w}} (α : Below β) :
    ¬ IsMax (SmallObject.SuccStruct.OrdinalBounded.index α.property.le) := by
  intro h
  have hlt : SmallObject.SuccStruct.OrdinalBounded.index α.property.le <
      SmallObject.SuccStruct.OrdinalBounded.index (le_rfl : β ≤ β) :=
    Ordinal.ToType.mk.strictMono α.property
  exact (not_le_of_gt hlt) (h hlt.le)

/-- The stage immediately after `α < β` in the single bounded injective tower ending at
`β`. -/
@[stacks 01DM "successor stage in a fixed bounded tower"]
noncomputable abbrev nextStage {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    Sheaf K AddCommGrpCat.{max u v} :=
  (diagram K β F).obj (nextIndex α)

/-- The canonical successor map after `α < β`, formed inside the single bounded diagram
ending at `β`. -/
@[stacks 01DM "successor map in a fixed bounded tower"]
noncomputable def belowToNext {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    belowStage K α F ⟶ nextStage K α F :=
  (diagram K β F).map (homOfLE (Order.le_succ _))

/-- The successor map inside a fixed bounded injective tower is a monomorphism. -/
theorem mono_belowToNext {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    Mono (belowToNext K α F) := by
  exact mono_diagram_map K β F _

attribute [instance] mono_belowToNext

/-- The canonical identification of the stage after `α < β` with the one-step injective
enlargement of the `α`-stage in that same bounded tower. -/
@[stacks 01DM "successor-stage comparison in a fixed bounded tower"]
noncomputable def nextIso {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    nextStage K α F ≅ one K (belowStage K α F) :=
  (succStruct K F).iterationFunctorObjSuccIso
    (SmallObject.SuccStruct.OrdinalBounded.index α.property.le)
    (not_isMax_index α)

/-- The canonical map from the stage after `α < β` to the top of the same bounded tower. -/
@[stacks 01DM "successor-stage map to the top"]
noncomputable def nextToTop {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    nextStage K α F ⟶ J K β F :=
  (diagram K β F).map
    (homOfLE
      (show nextIndex α ≤
          SmallObject.SuccStruct.OrdinalBounded.index (le_rfl : β ≤ β)
        from le_top))

/-- The canonical map from a successor stage to the top of its fixed bounded tower is a
monomorphism. -/
theorem mono_nextToTop {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    Mono (nextToTop K α F) := by
  exact mono_diagram_map K β F _

attribute [instance] mono_nextToTop

/-- Passing first to the next stage and then to the top agrees with the direct map to the top. -/
@[stacks 01DM "successor-stage composition to the top"]
theorem belowToNext_comp_nextToTop {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    belowToNext K α F ≫ nextToTop K α F = belowToTop K α F := by
  exact ((diagram K β F).map_comp (homOfLE _) (homOfLE _)).symm

/-- Under `nextIso`, the successor transition in the bounded tower is the one-step enlargement
map. -/
theorem belowToNext_comp_nextIso_hom {β : Ordinal.{w}} (α : Below β)
    (F : Sheaf K AddCommGrpCat.{max u v}) :
    belowToNext K α F ≫ (nextIso K α F).hom = ι K (belowStage K α F) := by
  dsimp [belowToNext, nextIso]
  rw [(succStruct K F).iterationFunctor_map_succ _ (not_isMax_index α)]
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- A chosen factorization of a fixed map to the top of a bounded injective tower through a
stage strictly below the top. -/
@[stacks 01DN "factorization below the top of an injective tower"]
structure Factorization {β : Ordinal.{w}}
    {G F : Sheaf K AddCommGrpCat.{max u v}} (φ : G ⟶ J K β F) where
  /-- The stage strictly below the top through which the map factors. -/
  α : Below β
  /-- The map to the selected stage. -/
  hom : G ⟶ belowStage K α F
  /-- Composing the selected map with the canonical map to the top recovers the fixed map. -/
  fac : hom ≫ belowToTop K α F = φ

/-- A chosen lift to the successor of a fixed stage across a morphism of sources.  Monicity is
required only by existence theorems, not by this data structure. -/
@[stacks 01DM "successor-stage lift"]
structure SuccessorLift {β : Ordinal.{w}} (α : Below β)
    {G₁ G₂ F : Sheaf K AddCommGrpCat.{max u v}}
    (i : G₁ ⟶ G₂) (f : G₁ ⟶ belowStage K α F) where
  /-- The lifted map from the enlarged source to the successor stage. -/
  hom : G₂ ⟶ nextStage K α F
  /-- The square formed by the source map and the successor transition commutes. -/
  commSq : CommSq f i (belowToNext K α F) hom

/-- A successor lift of a factorization still recovers its fixed map after composition to the
top of the bounded tower. -/
@[stacks 01DN "successor lift composed to the tower top"]
theorem Factorization.top
    {β : Ordinal.{w}} {G₁ G₂ F : Sheaf K AddCommGrpCat.{max u v}}
    {φ : G₁ ⟶ J K β F} (e : Factorization K φ) {i : G₁ ⟶ G₂}
    (l : SuccessorLift K e.α i e.hom) :
    i ≫ l.hom ≫ nextToTop K e.α F = φ := by
  rw [← Category.assoc, ← l.commSq.w, Category.assoc,
    belowToNext_comp_nextToTop, e.fac]

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 19.7.1: every map into a stage strictly below the top extends across a monomorphism
after passing to the next stage of that same bounded injective tower. -/
@[stacks 01DM "successor-stage lifting in a fixed bounded tower"]
theorem existsLift
    {β : Ordinal.{w}} (α : Below β)
    {G₁ G₂ F : Sheaf K AddCommGrpCat.{max u v}}
    (i : G₁ ⟶ G₂) [Mono i] (f : G₁ ⟶ belowStage K α F) :
    Nonempty (SuccessorLift K α i f) := by
  let S := belowStage K α F
  let L := presheafToSheaf K AddCommGrpCat.{max u v}
  let R := sheafToPresheaf K AddCommGrpCat.{max u v}
  let η := sheafificationNatIso K AddCommGrpCat.{max u v}
  haveI : Injective (presheafJ.obj (R.obj S)) :=
    HasFunctorialInjectives.injective_obj (R.obj S)
  obtain ⟨g, hg⟩ := Injective.factors (R.map f ≫ presheafι.app (R.obj S)) (R.map i)
  have comm : i ≫ η.hom.app G₂ ≫ L.map g = f ≫ ι K S := by
    calc
      i ≫ η.hom.app G₂ ≫ L.map g =
          η.hom.app G₁ ≫ L.map (R.map i) ≫ L.map g := by
            simpa only [Functor.id_map, Functor.comp_map, Category.assoc] using
              congrArg (fun k ↦ k ≫ L.map g) (η.hom.naturality i)
      _ = η.hom.app G₁ ≫ L.map (R.map f ≫ presheafι.app (R.obj S)) := by
            rw [← L.map_comp, hg]
      _ = f ≫ ι K S := by
            change η.hom.app G₁ ≫ L.map (R.map f ≫ presheafι.app (R.obj S)) =
              f ≫ η.hom.app S ≫ L.map (presheafι.app (R.obj S))
            erw [L.map_comp, ← Category.assoc, ← η.hom.naturality f, Category.assoc]
  refine ⟨⟨η.hom.app G₂ ≫ L.map g ≫ (nextIso K α F).inv, ⟨?_⟩⟩⟩
  apply (cancel_mono (nextIso K α F).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    belowToNext_comp_nextIso_hom] using comm.symm

/-- An ordinal uniformly bounds a family when every map from that family to the top of the
bounded injective tower has a factorization through a strictly earlier stage. -/
@[stacks 01DN "uniform factorization bound"]
def IsBound {I : Type wI} (G : I → Sheaf K AddCommGrpCat.{max u v})
    (β : Ordinal.{w}) : Prop :=
  ∀ (F : Sheaf K AddCommGrpCat.{max u v}) (i : I) (φ : G i ⟶ J K β F),
    Nonempty (Factorization K φ)

/-- Apply a uniform bound to a fixed target sheaf, family member, and map to the tower top. -/
@[stacks 01DN "apply a uniform factorization bound"]
theorem IsBound.apply
    {I : Type wI} {G : I → Sheaf K AddCommGrpCat.{max u v}} {β : Ordinal.{w}}
    (h : IsBound K G β) (F : Sheaf K AddCommGrpCat.{max u v}) (i : I)
    (φ : G i ⟶ J K β F) :
    Nonempty (Factorization K φ) := by
  exact h F i φ

/-- A factorization supplied by a uniform bound admits a successor-stage lift across any
monomorphism from its source. -/
@[stacks 01DN "successor lifting at a uniform factorization bound"]
theorem IsBound.existsLift
    {I : Type wI} {G : I → Sheaf K AddCommGrpCat.{max u v}} {β : Ordinal.{w}}
    (h : IsBound K G β) (F : Sheaf K AddCommGrpCat.{max u v}) (i : I)
    (φ : G i ⟶ J K β F) {G₂ : Sheaf K AddCommGrpCat.{max u v}}
    (m : G i ⟶ G₂) [Mono m] :
    ∃ e : Factorization K φ,
      Nonempty (SuccessorLift K e.α m e.hom) := by
  obtain ⟨e⟩ := h.apply K F i φ
  exact ⟨e, CategoryTheory.AbelianSheaf.InjectiveTower.existsLift K e.α m e.hom⟩

omit [UnivLE.{w, max u v}] in
/-- A small family of abelian sheaves has a common ordinal-smallness bound with respect to
monomorphisms. The bound lies in the universe containing the site and all section sets:
its cofinality must exceed both the covering sizes and the total section sizes of the family.
`UnivLE` in the opposite direction only supplies colimits and cannot supply this size bound. -/
@[stacks 01DN "common ordinal-smallness bound"]
theorem existsSmallnessBound
    {I : Type wI} [Small.{max u v} I] (G : I → Sheaf K AddCommGrpCat.{max u v}) :
    ∃ β : Ordinal.{max u v}, Order.IsSuccLimit β ∧
      ∀ i, (MorphismProperty.monomorphisms _).IsOrdinalSmall (G i) β := by
  letI := AbelianSheaf.hasSheafify K
  letI : EssentiallySmall.{max u v} C := essentiallySmallSelf C
  letI : IsGrothendieckAbelian.{max u v} (Sheaf K AddCommGrpCat.{max u v}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall K _
  obtain ⟨κ, hκ, hG⟩ := HasCardinalLT.exists_regular_cardinal_forall.{max u v}
    (fun i ↦ Subobject (G i))
  letI : Fact κ.IsRegular := ⟨hκ⟩
  refine ⟨κ.ord, Cardinal.isSuccLimit_ord hκ.aleph0_le, ?_⟩
  intro i B hB
  letI : ∀ a b (f : a ⟶ b), Mono (B.map f) := fun _ _ f ↦ hB f
  exact IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono B (hG i)

omit [UnivLE.{w, max u v}] in
/-- A family small in the section universe admits a successor-limit ordinal in that universe
which is a uniform factorization bound. -/
@[stacks 01DN "successor-limit uniform factorization bound"]
theorem existsSuccLimitBound
    {I : Type wI} [Small.{max u v} I] (G : I → Sheaf K AddCommGrpCat.{max u v}) :
    ∃ β : Ordinal.{max u v}, Order.IsSuccLimit β ∧ IsBound K G β := by
  obtain ⟨β, hβ, hG⟩ := existsSmallnessBound K G
  refine ⟨β, hβ, ?_⟩
  intro F i φ
  -- The strict initial segment has exactly the shape used in the smallness hypothesis.
  let p : β.ToType <i Shape β :=
    { toFun := fun a ↦ SmallObject.SuccStruct.OrdinalBounded.index
        (Ordinal.ToType.toOrd a).property.le
      inj' := by
        intro a b h
        apply Ordinal.ToType.mk.symm.injective
        apply Subtype.ext
        simpa only [SmallObject.SuccStruct.OrdinalBounded.index,
          Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using
          congrArg (fun x : Shape β ↦ (Ordinal.ToType.toOrd x).val) h
      map_rel_iff' := by
        intro a b
        change Ordinal.ToType.mk _ < Ordinal.ToType.mk _ ↔ a < b
        rw [Ordinal.ToType.mk.lt_iff_lt]
        exact Ordinal.ToType.mk.symm.lt_iff_lt
      top := SmallObject.SuccStruct.OrdinalBounded.index (le_rfl : β ≤ β)
      mem_range_iff_rel' := by
        intro b
        constructor
        · rintro ⟨a, rfl⟩
          exact Ordinal.ToType.mk.strictMono (Ordinal.ToType.toOrd a).property
        · intro hb
          have hb' : (Ordinal.ToType.toOrd b).val < β := by
            have h := Ordinal.ToType.mk.symm.strictMono hb
            change (Ordinal.ToType.toOrd b).val <
              (Ordinal.ToType.toOrd
                (SmallObject.SuccStruct.OrdinalBounded.index
                  (le_rfl : β ≤ β))).val at h
            simpa only [SmallObject.SuccStruct.OrdinalBounded.index,
              Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using h
          refine ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd b).val, hb'⟩, ?_⟩
          simp [SmallObject.SuccStruct.OrdinalBounded.index] }
  have htop : Order.IsSuccLimit p.top := by
    exact Ordinal.ToType.mk.toInitialSeg.map_isSuccLimit
      ((Set.principalSegIio _).isSuccLimit_apply_iff.mp hβ)
  let B := p.monotone.functor ⋙ diagram K β F
  have hB : (MorphismProperty.monomorphisms _).IsOrdinalDiagram B := by
    intro a b f
    exact mono_diagram_map K β F (p.monotone.functor.map f)
  letI := hG i B hB
  -- Preservation of the continuous tower colimit gives a representative at an earlier stage.
  have hc := (diagram K β F).isColimitOfIsWellOrderContinuous' p htop
  obtain ⟨a, f, hf⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (Opposite.op (G i))) hc) φ
  refine ⟨{ α := Ordinal.ToType.toOrd a, hom := f, fac := ?_ }⟩
  exact hf

omit [UnivLE.{w, max u v}] in
/-- Lemma 19.7.2: a family small in the section universe admits one ordinal stage in that
universe at which every map into the top of the injective tower factors through a strictly
earlier stage of the same bounded tower. -/
@[stacks 01DN]
theorem existsBound
    {I : Type wI} [Small.{max u v} I] (G : I → Sheaf K AddCommGrpCat.{max u v}) :
    ∃ β : Ordinal.{max u v}, IsBound K G β := by
  obtain ⟨β, _, hβ⟩ := existsSuccLimitBound K G
  exact ⟨β, hβ⟩

#synth HasColimitsOfSize.{w, w} (Sheaf K AddCommGrpCat.{max u v})

end

end CategoryTheory.AbelianSheaf.InjectiveTower
