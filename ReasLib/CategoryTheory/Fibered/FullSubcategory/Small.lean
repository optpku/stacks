module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.Fibered.FullSubcategory.Stack
public import ReasLib.CategoryTheory.Fibered.Stack.Over

/-!
# Small full-subcategory models of stacks

Fiberwise essential smallness can be assembled into one small full subcategory of the total
category. This file records the selected full-subcategory model without exposing a retraction
that chooses a representative for every ambient object or rebuilding the fiberwise closure
proof at each application.
-/

@[expose] public section

universe uC vC uS vS wD

namespace CategoryTheory

open scoped Bicategory

open scoped BasedFunctor

variable {C : Type uC} {S : Type uS}
variable [Category.{vC} C] [Category.{vS} S]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- An essentially surjective full subcategory with fibred restricted projection is equivalent
 to the ambient category over the base. Cartesian lifts of base isomorphisms give vertical
 representatives, which determine a based quasi-inverse. -/
theorem ObjectProperty.Fiber.inclusionIsEquivalence (P : ObjectProperty S) (p : S ⥤ C)
    [(P.ι ⋙ p).IsFibered] [P.ι.EssSurj] :
    (ObjectProperty.Fiber.inclusion P p).IsEquivalence := by
  classical
  have hv (x : S) : ∃ (z : P.FullSubcategory)
      (e : z.obj ≅ x), p.IsHomLift (𝟙 (p.obj x)) e.hom := by
    obtain ⟨y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage P.ι x
    obtain ⟨z, φ, hφ⟩ := IsPreFibered.exists_isCartesian
      (P.ι ⋙ p) (a := y) rfl (p.map e.inv)
    letI := hφ
    letI : IsIso φ := Functor.IsStronglyCartesian.isIso_of_base_isIso
      (P.ι ⋙ p) (p.map e.inv) φ
    have hφlift : (P.ι ⋙ p).IsHomLift (p.map e.inv) φ := inferInstance
    haveI : p.IsHomLift (p.map e.inv) φ.hom :=
      ((ObjectProperty.Fiber.inclusion P p).isHomLift_iff _ φ).2 hφlift
    refine ⟨z, P.ι.mapIso (asIso φ) ≪≫ e, ?_⟩
    change p.IsHomLift (𝟙 (p.obj x)) (φ.hom ≫ e.hom)
    simpa only [← p.map_comp, e.inv_hom_id, p.map_id] using
      (IsHomLift.comp p (p.map e.inv) (p.map e.hom) φ.hom e.hom)
  choose z e he using hv
  letI (x : S) : p.IsHomLift (𝟙 (p.obj x)) (e x).hom := he x
  let G : S ⥤ P.FullSubcategory := {
    obj := z
    map := fun {x y} f ↦ ObjectProperty.homMk ((e x).hom ≫ f ≫ (e y).inv)
    map_id := fun x ↦ ObjectProperty.hom_ext _ (by simp)
    map_comp := fun f g ↦ ObjectProperty.hom_ext _ (by simp [Category.assoc]) }
  let ε : G ⋙ P.ι ≅ 𝟭 S :=
    NatIso.ofComponents e (by intro x y f; simp [G, Category.assoc])
  let G' : BasedFunctor (BasedCategory.ofFunctor p) (BasedCategory.ofFunctor (P.ι ⋙ p)) := {
    toFunctor := G
    w := Functor.ext_of_iso (Functor.isoWhiskerRight ε p)
      (fun x ↦ IsHomLift.domain_eq p (𝟙 (p.obj x)) (e x).hom)
      (fun x ↦ by
        change p.map (e x).hom =
          eqToHom (IsHomLift.domain_eq p (𝟙 (p.obj x)) (e x).hom)
        simpa using IsHomLift.fac' p (𝟙 (p.obj x)) (e x).hom) }
  let η : 𝟭 P.FullSubcategory ≅ P.ι ⋙ G :=
    NatIso.ofComponents (fun a ↦ (P.isoMk (e a.obj)).symm)
      (by intro a b f; apply ObjectProperty.hom_ext; simp [G])
  refine BasedFunctor.IsEquivalence.mk' (F := (ObjectProperty.Fiber.inclusion P p)) G'
    (BasedNatIso.mkNatIso η ?_) (BasedNatIso.mkNatIso ε ?_)
  · intro a
    apply ((ObjectProperty.Fiber.inclusion P p).isHomLift_iff _ _).1
    exact IsHomLift.lift_id_inv p (p.obj a.obj) (e a.obj)
  · intro x
    exact he x


namespace StackOver

variable {J : GrothendieckTopology C}

/-- A small full-subcategory model of a bundled stack. It records a small object property on
the given stack, the stack condition on the restricted projection, and essential surjectivity
of the inclusion. -/
@[stacks 03ZZ "small full-subcategory model"]
structure SmallModel (X : StackOver.{uC, vC, uS, vS} J) where
  /-- The object property selecting the small full subcategory. -/
  property : ObjectProperty X.total
  /-- The selected full subcategory is small. -/
  small : ObjectProperty.Small.{wD} property
  /-- The restricted projection remains a stack. -/
  isStackOnSite : IsStack.OnSite J (property.ι ⋙ X.p)
  /-- Every object of the ambient stack is isomorphic to a selected object. -/
  essSurj : property.ι.EssSurj

namespace SmallModel

variable {X : StackOver.{uC, vC, uS, vS} J}

/-- The selected objects of a small stack model form a small type in the model universe. -/
instance propertySmall (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    ObjectProperty.Small.{wD} M.property := M.small

/-- The restricted projection of a small stack model is canonically a stack. -/
@[stacks 03ZZ "small-model restricted stack instance"]
instance stackOnSite (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    IsStack.OnSite J (M.property.ι ⋙ X.p) := M.isStackOnSite

/-- The inclusion of a small stack model is canonically essentially surjective. -/
@[stacks 03ZZ "small-model inclusion essential surjectivity"]
instance inclusionEssSurj (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    M.property.ι.EssSurj := M.essSurj

/-- The inclusion of a small stack model is an equivalence of total categories. -/
@[stacks 03ZZ "small-model inclusion equivalence instance"]
instance inclusionIsEquivalence (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    M.property.ι.IsEquivalence := {}

/-- The restricted projection bundled as the source stack of the small model. -/
@[stacks 03ZZ "small-model source stack"]
noncomputable def source
    (M : SmallModel.{uC, vC, uS, vS, wD} X) : StackOver J :=
  StackOver.mk
    (FiberedCategoryOver.ofFunctor (M.property.ι ⋙ X.p)) M.isStackOnSite

namespace source

/-- The source projection is the restriction of the original stack projection to the selected
full subcategory. -/
@[simp, stacks 03ZZ "small-model source projection readout"]
theorem p (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    M.source.p = M.property.ι ⋙ X.p := rfl

/-- The total category of the source stack is the selected full subcategory. -/
@[simp, stacks 03ZZ "small-model source total-category readout"]
theorem total (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    M.source.total = M.property.FullSubcategory := rfl

end source

/-- The total category of the source stack is small in the model universe. -/
@[stacks 03ZZ "small-model source smallness"]
instance sourceSmall (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    Small.{wD} M.source.total := by
  change Small.{wD} M.property.FullSubcategory
  infer_instance

/-- The full-subcategory inclusion as a based functor into the original bundled stack. -/
@[stacks 03ZZ "small-model based inclusion"]
def inclusionBased
    (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    BasedFunctor M.source.toBasedCategory X.toBasedCategory where
  toFunctor := M.property.ι
  w := rfl

namespace inclusionBased

/-- The based inclusion of a small stack model preserves strongly cartesian morphisms. -/
@[stacks 03ZZ "small-model inclusion cartesian preservation"]
theorem preservesStronglyCartesian
    (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    M.inclusionBased.PreservesStronglyCartesian := by
  change ∀ ⦃a b : M.property.FullSubcategory⦄ (φ : a ⟶ b),
    (M.property.ι ⋙ X.p).IsStronglyCartesian (X.p.map φ.hom) φ →
      X.p.IsStronglyCartesian (X.p.map φ.hom) φ.hom
  intro a b φ hφ
  letI : (M.property.ι ⋙ X.p).IsStronglyCartesian
      (X.p.map φ.hom) φ := hφ
  change X.p.IsStronglyCartesian (X.p.map φ.hom) φ.hom
  refine { universal_property' := ?_ }
  intro c g ψ hψ
  obtain ⟨d, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage M.property.ι c
  have hψ' : X.p.IsHomLift
      ((X.p.map e.hom ≫ g) ≫ X.p.map φ.hom) (e.hom ≫ ψ) := by
    simpa only [Category.assoc] using
      (IsHomLift.comp X.p (X.p.map e.hom)
        (g ≫ X.p.map φ.hom) e.hom ψ)
  haveI hη : (M.property.ι ⋙ X.p).IsHomLift
      ((X.p.map e.hom ≫ g) ≫ X.p.map φ.hom)
      (ObjectProperty.homMk (e.hom ≫ ψ) : d ⟶ b) :=
    (M.inclusionBased.isHomLift_iff _ _).1 hψ'
  obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
    @Functor.IsStronglyCartesian.universal_property' _ _ _ _
      (M.property.ι ⋙ X.p) _ _ a b (X.p.map φ.hom) φ hφ d
      (X.p.map e.hom ≫ g) (ObjectProperty.homMk (e.hom ≫ ψ) : d ⟶ b) hη
  have hχmap : X.p.map χ.hom = X.p.map e.hom ≫ g :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (M.property.ι ⋙ X.p)
      d a (X.p.map e.hom ≫ g) χ hχ).symm
  have hχfac : χ.hom ≫ φ.hom = e.hom ≫ ψ := congrArg (fun f ↦ f.hom) hfac
  refine ⟨e.inv ≫ χ.hom, ⟨?_, ?_⟩, ?_⟩
  · apply IsHomLift.of_fac _ _ _ rfl rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Functor.map_comp]
    calc
      g = X.p.map e.inv ≫ (X.p.map e.hom ≫ g) := by
        rw [← X.p.map_comp_assoc]
        simp
      _ = X.p.map e.inv ≫ X.p.map χ.hom :=
        congrArg (fun t ↦ X.p.map e.inv ≫ t) hχmap.symm
  · simp [Category.assoc, hχfac]
  · rintro τ ⟨hτ, hτfac⟩
    letI := hτ
    have hτ' : (M.property.ι ⋙ X.p).IsHomLift
        (X.p.map e.hom ≫ g) (ObjectProperty.homMk (e.hom ≫ τ) : d ⟶ a) :=
      (M.inclusionBased.isHomLift_iff _ _).1
        (IsHomLift.comp X.p (X.p.map e.hom) g e.hom τ)
    have heq := huniq (ObjectProperty.homMk (e.hom ≫ τ) : d ⟶ a)
      ⟨hτ', by
        apply ObjectProperty.hom_ext
        change (e.hom ≫ τ) ≫ φ.hom = e.hom ≫ ψ
        simp [Category.assoc, hτfac]⟩
    have heq' : e.hom ≫ τ = χ.hom := congrArg (fun f ↦ f.hom) heq
    simpa [Category.assoc] using congrArg (fun f ↦ e.inv ≫ f) heq'

end inclusionBased

/-- The small full-subcategory inclusion as a morphism into the original bundled stack. -/
@[stacks 03ZZ "small-model inclusion"]
noncomputable def inclusion
    (M : SmallModel.{uC, vC, uS, vS, wD} X) : M.source ⟶ X :=
  StackOver.Hom.ofBasedFunctor M.inclusionBased
    (inclusionBased.preservesStronglyCartesian M)

namespace inclusion

/-- The based functor underlying the small-model inclusion is the literal full-subcategory
inclusion. -/
@[simp, stacks 03ZZ "small-model based-inclusion readout"]
theorem toBasedFunctor
    (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    StackOver.Hom.toBasedFunctor M.inclusion = M.inclusionBased := rfl

/-- The total functor underlying the small-model inclusion is the literal full-subcategory
inclusion. -/
@[simp, stacks 03ZZ "small-model total-inclusion readout"]
theorem toFunctor
    (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    StackOver.Hom.toFunctor M.inclusion = M.property.ι := rfl

/-- The small-model inclusion is an equivalence over the base category. -/
@[stacks 03ZZ "stack inclusion equivalence"]
theorem isEquivalence
    (M : SmallModel.{uC, vC, uS, vS, wD} X) :
    StackOver.Hom.IsEquivalence M.inclusion := by
  change (ObjectProperty.Fiber.inclusion M.property X.p).IsEquivalence
  exact ObjectProperty.Fiber.inclusionIsEquivalence M.property X.p

end inclusion

/-- A bundled stack with essentially small fibers admits a small, essentially surjective
full-subcategory model. -/
@[stacks 03ZZ]
theorem nonemptyOfEssentiallySmall
    (X : StackOver.{uC, vC, uS, vS} J) [Small.{wD} C]
    (h : ∀ U : C,
      ObjectProperty.EssentiallySmall.{wD}
        (⊤ : ObjectProperty (X.p.Fiber U))) :
    Nonempty (SmallModel.{uC, vC, uS, vS, wD} X) := by
  classical
  have hr (U : C) :=
    letI := h U
    ObjectProperty.EssentiallySmall.exists_small_le.{wD}
      (⊤ : ObjectProperty (X.p.Fiber U))
  choose Q hQ hsub hrep using hr
  letI (U : C) : ObjectProperty.Small.{wD} (Q U) := hQ U
  let P : ObjectProperty X.total :=
    ⨆ U : C, (Q U).strictMap (Functor.Fiber.fiberInclusion : X.p.Fiber U ⥤ X.total)
  have hcover (U : C) (x : X.p.Fiber U) : (P.fiber X.p U).isoClosure x := by
    obtain ⟨y, hy, ⟨e⟩⟩ := hrep U x (by trivial)
    refine ⟨y, ?_, ⟨e⟩⟩
    change P y.1
    exact (le_iSup (fun V : C ↦ (Q V).strictMap
      (Functor.Fiber.fiberInclusion : X.p.Fiber V ⥤ X.total)) U) y.1 ⟨y, hy⟩
  have hpull : ObjectProperty.IsStableUnder.CartesianPullback P X.p := by
    intro R S f a b φ hφ hb
    exact hcover R _
  have hlocal : P.IsFiberwiseLocal J X.p := by
    intro U T x hx
    exact hcover U x
  refine ⟨⟨P, inferInstance,
    ObjectProperty.FullSubcategory.isStackOnSite J X.p P hpull hlocal, ?_⟩⟩
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, hy, ⟨e⟩⟩ := hcover (X.p.obj x) ⟨x, rfl⟩
  exact ⟨⟨y.1, hy⟩, ⟨(Functor.Fiber.fiberInclusion.mapIso e).symm⟩⟩

/-- Projection-level companion to `nonemptyOfEssentiallySmall`, for a stack supplied as a
functor with a stack instance. -/
@[stacks 03ZZ "projection-level small stack model"]
theorem nonemptyOfProjection
    (J : GrothendieckTopology C) (p : S ⥤ C)
    [Small.{wD} C] [IsStack.OnSite J p]
    (h : ∀ U : C,
      ObjectProperty.EssentiallySmall.{wD}
        (⊤ : ObjectProperty (p.Fiber U))) :
    Nonempty
      (SmallModel.{uC, vC, uS, vS, wD}
        (StackOver.ofProjection J p)) :=
  nonemptyOfEssentiallySmall (StackOver.ofProjection J p) h

/- Data audit: `SmallModel` stores the source-facing object property explicitly. `source` is the
corresponding full-subcategory projection, with its total category and projection exposed by
`source.total` and `source.p`; `inclusionBased` stores the literal inclusion functor, and
`inclusion.isEquivalence` records the choice-free equivalence property. No inverse functor is
packaged here because `SmallModel` does not select a representative for each ambient object.
The existence proof selects small representative properties in the fibers and takes their
union; its stack condition is supplied by `ObjectProperty.FullSubcategory.isStackOnSite`. -/

end SmallModel

end StackOver

end CategoryTheory
