module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# The category-of-elements functor on sheaves

This leaf packages the arbitrary-universe forward construction from set-valued sheaves to
stacks in sets. The category of elements and its action on morphisms remain owned by
`FiberedCategoryOver.Sets.ofPresheaf`; this file only supplies the site-dependent stack witness.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace CategoryOfElements

open Opposite

/-- Evaluation in an elements fiber commutes with the selected reindexing.  Unique
lifting identifies the selected lift with the explicit category-of-elements lift. -/
theorem fiberValue_reindex (F : Cᵒᵖ ⥤ Type w) {U V : C} (f : V ⟶ U)
    (x : ((π F).leftOp).Fiber U) :
    FiberedCategoryOver.Sets.ofPresheaf.fiberEquiv F V
        (((Functor.fiberPseudofunctor ((π F).leftOp)).map f.op.toLoc).toFunctor.obj x) =
      F.map f.op (FiberedCategoryOver.Sets.ofPresheaf.fiberEquiv F U x) := by
  rcases x with ⟨⟨⟨⟨U'⟩, s⟩⟩, hx⟩
  change U' = U at hx
  subst U'
  let x : ((π F).leftOp).Fiber U := ⟨op ⟨op U, s⟩, rfl⟩
  let y := Functor.Chosen.reindexObj ((π F).leftOp) f x
  have hy : y.1 = liftDomain F (a := x.1) f :=
    congrArg Functor.HomLift.domain (homLift.unique F f
      ⟨y.1, Functor.Chosen.cartesianHom ((π F).leftOp) f x,
        Functor.Chosen.cartesianHom.isHomLift ((π F).leftOp) f x⟩ (homLift F (a := x.1) f))
  have hys : y = (⟨liftDomain F (a := x.1) f, rfl⟩ : ((π F).leftOp).Fiber V) := Subtype.ext hy
  change FiberedCategoryOver.Sets.ofPresheaf.fiberToValue F V y =
    F.map f.op (F.map (𝟙 (op U)) s)
  rw [hys]
  change F.map (𝟙 (op V)) (F.map f.op s) = F.map f.op (F.map (𝟙 (op U)) s)
  simp

/-- A set-valued presheaf is a sheaf for `J` exactly when its opposite category-of-elements
projection is a stack in sets over `(C, J)`. -/
@[stacks 0430]
theorem isSheaf_iff_stackInSets
    (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsSheaf J F ↔ IsStack.InSets J ((π F).leftOp) := by
  let P := Functor.fiberPseudofunctor ((π F).leftOp)
  let e := FiberedCategoryOver.Sets.ofPresheaf.fiberEquiv F
  letI : ∀ U : C, IsDiscrete (P.obj (.mk (op U))) := fun U =>
    Functor.IsDiscreteFibration.fiberIsDiscrete ((π F).leftOp) U
  constructor
  · intro h
    have hF := (isSheaf_iff_isSheaf_of_type J F).1 h
    refine { toIsDiscreteFibration := inferInstance, toIsStack := ?_ }
    apply Pseudofunctor.IsStack.of_isStackFor
    intro U R hR
    let f := fun (i : R.arrows.category) => i.obj.hom
    refine ⟨?_⟩
    change (P.toDescentData f).IsEquivalence
    letI : ∀ A B : P.DescentData f, Subsingleton (A ⟶ B) := fun A B =>
      ⟨fun φ ψ => Pseudofunctor.DescentData.hom_ext (fun i => Subsingleton.elim _ _)⟩
    letI : (P.toDescentData f).Faithful := {
      map_injective := by
        intro a b φ ψ hφ
        exact Subsingleton.elim _ _ }
    letI : (P.toDescentData f).Full := {
      map_surjective := by
        intro a b φ
        have hab : e U a = e U b := by
          apply (hF R hR).isSeparatedFor.ext
          intro V g hg
          have hh := congrArg (e V) (IsDiscrete.eq_of_hom
            (φ.hom (R.arrows.categoryMk g hg)))
          change e V ((P.map g.op.toLoc).toFunctor.obj a) =
            e V ((P.map g.op.toLoc).toFunctor.obj b) at hh
          simpa only [e, P, fiberValue_reindex] using hh
        exact ⟨eqToHom ((e U).injective hab), Subsingleton.elim _ _⟩ }
    letI : (P.toDescentData f).EssSurj := {
      mem_essImage := by
        intro D
        let s : Presieve.FamilyOfElements F R.arrows := fun V g hg =>
          e V (D.obj (R.arrows.categoryMk g hg))
        have hs : s.Compatible := by
          intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hfg
          have hh := congrArg (e Z) (IsDiscrete.eq_of_hom
            (D.hom (g₁ ≫ f₁) (i₁ := R.arrows.categoryMk f₁ hf₁)
              (i₂ := R.arrows.categoryMk f₂ hf₂) g₁ g₂ rfl hfg.symm))
          change e Z ((P.map g₁.op.toLoc).toFunctor.obj
              (D.obj (R.arrows.categoryMk f₁ hf₁))) =
            e Z ((P.map g₂.op.toLoc).toFunctor.obj
              (D.obj (R.arrows.categoryMk f₂ hf₂))) at hh
          exact (fiberValue_reindex F g₁ (D.obj (R.arrows.categoryMk f₁ hf₁))).symm.trans
            (hh.trans (fiberValue_reindex F g₂ (D.obj (R.arrows.categoryMk f₂ hf₂))))
        obtain ⟨t, ht, _⟩ := hF R hR s hs
        refine ⟨(e U).symm t, ⟨Pseudofunctor.DescentData.isoMk (fun i => ?_) ?_⟩⟩
        · apply eqToIso
          apply (e _).injective
          change e _ ((P.map (f i).op.toLoc).toFunctor.obj ((e U).symm t)) = e _ (D.obj i)
          rw [show e _ ((P.map (f i).op.toLoc).toFunctor.obj ((e U).symm t)) =
            F.map (f i).op t by simpa only [e, P, fiberValue_reindex, Equiv.apply_symm_apply]]
          exact ht i.obj.hom i.property
        · intros
          apply Subsingleton.elim }
    exact { }
  · intro h
    letI : Pseudofunctor.IsStack P J := h.toIsStack
    apply (isSheaf_iff_isSheaf_of_type J F).2
    intro U R hR s hs
    let f := fun (i : R.arrows.category) => i.obj.hom
    letI : (P.toDescentData f).IsEquivalence := (P.isStackFor' R hR).isEquivalence
    let D : P.DescentData f := {
      obj i := (e i.obj.left).symm (s i.obj.hom i.property)
      hom Y q i j a b ha hb := eqToHom ((e Y).injective (by
        change e Y ((P.map a.op.toLoc).toFunctor.obj _) =
          e Y ((P.map b.op.toLoc).toFunctor.obj _)
        simp only [e, P, fiberValue_reindex, Equiv.apply_symm_apply]
        exact hs a b i.property j.property (ha.trans hb.symm)))
      pullHom_hom := by intros; apply Subsingleton.elim
      hom_self := by intros; apply Subsingleton.elim
      hom_comp := by intros; apply Subsingleton.elim }
    obtain ⟨a, ⟨α⟩⟩ := Functor.EssSurj.mem_essImage (P.toDescentData f) D
    refine ⟨e U a, ?_, ?_⟩
    · intro V g hg
      have hh := congrArg (e V) (IsDiscrete.eq_of_hom
        (α.hom.hom (R.arrows.categoryMk g hg)))
      change e V ((P.map g.op.toLoc).toFunctor.obj a) = e V ((e V).symm (s g hg)) at hh
      simpa only [e, P, fiberValue_reindex, Equiv.apply_symm_apply] using hh
    · intro t ht
      have β : (P.toDescentData f).obj ((e U).symm t) ⟶ (P.toDescentData f).obj a := {
        hom i := eqToHom ((e _).injective (by
          change e _ ((P.map (f i).op.toLoc).toFunctor.obj ((e U).symm t)) =
            e _ ((P.map (f i).op.toLoc).toFunctor.obj a)
          have hh := congrArg (e _) (IsDiscrete.eq_of_hom (α.hom.hom i))
          change e _ ((P.map (f i).op.toLoc).toFunctor.obj a) =
            e _ ((e _).symm (s i.obj.hom i.property)) at hh
          simpa only [e, P, fiberValue_reindex, Equiv.apply_symm_apply] using
            (ht i.obj.hom i.property).trans
              (by simpa only [e, P, fiberValue_reindex, Equiv.apply_symm_apply] using hh.symm)))
        comm := by intros; apply Subsingleton.elim }
      have hh := IsDiscrete.eq_of_hom ((P.toDescentData f).preimage β)
      simpa only [Equiv.apply_symm_apply] using congrArg (e U) hh

/-- The category-of-elements sheaf criterion using the underlying stack-on-site predicate. -/
@[stacks 0430 "category-of-elements stack-on-site criterion"]
theorem isSheaf_iff_stackOnSite
    (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsSheaf J F ↔ IsStack.OnSite J ((π F).leftOp) := by
  rw [isSheaf_iff_stackInSets]
  exact IsStack.InSets.iff_isStackOnSite (J := J) (p := (π F).leftOp)

end CategoryOfElements

namespace StackOver.Sets

namespace OfSheaf

/-- The opposite category-of-elements projection of a sheaf is a stack in sets. -/
@[stacks 0430 "category-of-elements projection stack closure"]
theorem projectionIsStack
    (J : GrothendieckTopology C) (F : Sheaf J (Type w)) :
    IsStack.InSets J ((CategoryOfElements.π F.1).leftOp) := by
  exact (CategoryOfElements.isSheaf_iff_stackInSets J F.1).mp F.2

/-- The canonical set-fibred category of elements of a sheaf satisfies descent on the site. -/
@[stacks 0430 "category-of-elements set-fibred stack closure"]
theorem isStackOnSite
    (J : GrothendieckTopology C) (F : Sheaf J (Type w)) :
    IsStack.OnSite J ((FiberedCategoryOver.Sets.ofPresheaf C).obj F.1).p := by
  rw [FiberedCategoryOver.Sets.ofPresheaf.obj.p]
  exact (CategoryOfElements.isSheaf_iff_stackOnSite J F.1).mp F.2

/-- The stack in sets obtained from a sheaf by the discrete Grothendieck construction. -/
@[stacks 0430 "stack in sets associated to a sheaf"]
noncomputable def obj
    (J : GrothendieckTopology C) (F : Sheaf J (Type w)) :
    StackOver.Sets.{u, v, max u w, v} J :=
  StackOver.Sets.mk ((FiberedCategoryOver.Sets.ofPresheaf C).obj F.1)
    (isStackOnSite J F)

/-- A sheaf morphism induces the canonical morphism between its category-of-elements stacks. -/
@[stacks 0430 "category-of-elements stack morphism"]
noncomputable def map
    (J : GrothendieckTopology C) {F G : Sheaf J (Type w)} (f : F ⟶ G) :
    obj J F ⟶ obj J G :=
  StackOver.Sets.Hom.ofSetsMor
    ((FiberedCategoryOver.Sets.ofPresheaf C).map f.hom)

/-- The category-of-elements stack map preserves identity morphisms. -/
@[stacks 0430 "category-of-elements stack identity map"]
theorem map_id (J : GrothendieckTopology C) (F : Sheaf J (Type w)) :
    map J (𝟙 F) = 𝟙 (obj J F) := by
  rfl

/-- The category-of-elements stack map preserves composition. -/
@[stacks 0430 "category-of-elements stack composition map"]
theorem map_comp
    (J : GrothendieckTopology C)
    {F G H : Sheaf J (Type w)} (f : F ⟶ G) (g : G ⟶ H) :
    map J (f ≫ g) = map J f ≫ map J g := by
  rfl

end OfSheaf

/-- The arbitrary-universe functor sending a set-valued sheaf to its category-of-elements
stack in sets. -/
@[stacks 0430 "sheaf to category-of-elements stack"]
noncomputable def ofSheaf (J : GrothendieckTopology C) :
    Sheaf J (Type w) ⥤ StackOver.Sets.{u, v, max u w, v} J where
  obj := OfSheaf.obj J
  map := OfSheaf.map J
  map_id := OfSheaf.map_id J
  map_comp := OfSheaf.map_comp J

namespace ofSheaf

/-- Forgetting the stack witness from `ofSheaf` recovers the discrete Grothendieck
construction of the underlying presheaf. -/
@[simp, stacks 0430 "sheaf-to-stack underlying set-fibred view"]
theorem obj.toSets (J : GrothendieckTopology C) (F : Sheaf J (Type w)) :
    ((ofSheaf J).obj F).toSets =
      (FiberedCategoryOver.Sets.ofPresheaf C).obj F.1 := rfl

/-- The projection of the category-of-elements stack is the opposite elements projection. -/
@[simp, stacks 0430 "sheaf-to-stack projection readout"]
theorem obj.p (J : GrothendieckTopology C) (F : Sheaf J (Type w)) :
    ((ofSheaf J).obj F).p =
      (CategoryOfElements.π F.1).leftOp := rfl

/-- The total category of the category-of-elements stack is the opposite category of elements. -/
@[simp, stacks 0430 "sheaf-to-stack total-category readout"]
theorem obj.total (J : GrothendieckTopology C) (F : Sheaf J (Type w)) :
    ((ofSheaf J).obj F).total = F.1.Elementsᵒᵖ := rfl

/-- Forgetting a sheaf-induced stack morphism recovers the canonical set-fibred
category-of-elements morphism. -/
@[simp, stacks 0430 "sheaf-to-stack morphism set-fibred readout"]
theorem map.toSetsMor
    (J : GrothendieckTopology C)
    {F G : Sheaf J (Type w)} (f : F ⟶ G) :
    StackOver.Sets.Hom.toSetsMor ((ofSheaf J).map f) =
      (FiberedCategoryOver.Sets.ofPresheaf C).map f.hom := rfl

/-- The total functor of a sheaf-induced stack morphism is the canonical opposite
category-of-elements map. -/
@[simp, stacks 0430 "sheaf-to-stack morphism total readout"]
theorem map.toFunctor
    (J : GrothendieckTopology C)
    {F G : Sheaf J (Type w)} (f : F ⟶ G) :
    StackOver.Sets.Hom.toFunctor ((ofSheaf J).map f) =
      (CategoryOfElements.map f.hom).op := rfl

end ofSheaf

/- Data audit: object and morphism payload come directly from `ofPresheaf`,
`StackOver.Sets.mk`, and `Hom.ofSetsMor`. The new deferred fields are the stack witness and
ordinary functor laws; no category-of-elements object or map is selected again. -/

end StackOver.Sets

end CategoryTheory
