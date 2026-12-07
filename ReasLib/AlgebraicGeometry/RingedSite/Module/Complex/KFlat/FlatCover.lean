module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.FlatCover.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import ReasLib.CategoryTheory.Monoidal.Flat
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import Mathlib.RingTheory.Flat.CategoryTheory
public import ReasLib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Sheafification of the explicit free cover

The coefficient sheaf remains in its native universe. The entire free presheaf,
with basis `(U, s, V ⟶ U)` at `V`, is sheafified at once. The augmentation
is descended using the sheafification adjunction, rather than choosing a cover.
Stacks 03EW is the quotient construction; 03EV is the flatness of the
extension-by-zero summands (sites-modules.tex, lemmas j-shriek-flat and
module-quotient-flat).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.ExplicitFlatCover

open CategoryTheory.MonoidalCategory

section CommonUniverse
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O : Sheaf J CommRingCat.{w}}

omit [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private theorem flat_of_flat_sections
    (P : PresheafOfModules.{w} (ringSheaf.{u, v, w} J O).obj)
    (hflat : ∀ V : Cᵒᵖ, Module.Flat (O.obj.obj V) (P.obj V)) :
    MonoidalCategory.IsFlat P := by
  letI : PreservesFiniteLimits (tensorRight P) :=
    ⟨fun _ _ _ ↦ ⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsLimits _ _ (fun V ↦ by
      letI := hflat V
      exact isLimitOfPreserves (tensorRight (show ModuleCat (O.obj.obj V) from P.obj V))
        (isLimitOfPreserves (PresheafOfModules.evaluation _ V) hc))⟩⟩⟩⟩
  refine ⟨?_, ?_⟩
  · exact (inferInstance : PreservesFiniteLimits (tensorRight P))
  · exact (show PreservesFiniteColimits (tensorRight P) from
      ⟨fun _ _ _ ↦ ⟨⟨fun hc ↦ ⟨PresheafOfModules.evaluationJointlyReflectsColimits _ _
        (fun V ↦ isColimitOfPreserves
          (tensorRight (show ModuleCat (O.obj.obj V) from P.obj V))
          (isColimitOfPreserves (PresheafOfModules.evaluation _ V) hc))⟩⟩⟩⟩)

private theorem flat_sheafification
    (P : PresheafOfModules.{w} (ringSheaf.{u, v, w} J O).obj)
    [MonoidalCategory.IsFlat P] :
    MonoidalCategory.IsFlat
      ((PresheafOfModules.sheafification (𝟙 (ringSheaf.{u, v, w} J O).obj)).obj P) := by
  let L := PresheafOfModules.sheafification (𝟙 (ringSheaf.{u, v, w} J O).obj)
  let R := SheafOfModules.forget (ringSheaf.{u, v, w} J O) ⋙
    PresheafOfModules.restrictScalars (𝟙 (ringSheaf.{u, v, w} J O).obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf.{u, v, w} J O).obj)
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  letI : PreservesFiniteLimits (R ⋙ tensorRight P) := comp_preservesFiniteLimits _ _
  letI : PreservesFiniteLimits ((R ⋙ tensorRight P) ⋙ L) := comp_preservesFiniteLimits _ _
  let counitIso := adj.counitIsoOfRFullyFaithful
    ((SheafOfModules.fullyFaithfulForget (ringSheaf.{u, v, w} J O)).comp
      ((Functor.FullyFaithful.id _).ofIso
        (PresheafOfModules.Restriction.idIso (ringSheaf.{u, v, w} J O).obj)))
  let e : tensorRight (L.obj P) ≅ (R ⋙ tensorRight P) ⋙ L :=
    (tensorRight (L.obj P)).leftUnitor.symm ≪≫
      Functor.isoWhiskerRight counitIso.symm _ ≪≫
      Functor.associator R L _ ≪≫
      Functor.isoWhiskerLeft R (Functor.Monoidal.commTensorRight L P) ≪≫
      (Functor.associator R (tensorRight P) L).symm
  refine ⟨?_, ?_⟩
  · exact preservesFiniteLimits_of_natIso e.symm
  · exact (inferInstance : PreservesFiniteColimits (tensorRight (L.obj P)))

end CommonUniverse

end SheafOfModules.RingedSite.ExplicitFlatCover

namespace SheafOfModules.RingedSite.ExplicitFlatCover

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O : Sheaf J CommRingCat.{w})
variable [HasWeakSheafify J AddCommGrpCat.{max u v w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w z}]
variable (M : ringedSiteModuleCategory.{u, v, max u v w z, w} J O)

/-- Sheafify the whole explicit free presheaf over the original ring. -/
def source : ringedSiteModuleCategory.{u, v, max u v w z, w} J O :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf.{u, v, w} J O).obj)).obj
    (ExplicitFreePresheaf.presheaf O M.val)

/-- The augmentation descended to sheaves. -/
def map : source O M ⟶ M :=
  (PresheafOfModules.sheafification (𝟙 (ringSheaf.{u, v, w} J O).obj)).map
    (ExplicitFreePresheaf.augmentation O M.val) ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf.{u, v, w} J O).obj)).counit.app M

/-- Descent agrees with the original augmentation on presheaf representatives. -/
theorem unit_map :
    (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf.{u, v, w} J O).obj)).unit.app
        (ExplicitFreePresheaf.presheaf O M.val) ≫
      (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars
        (𝟙 (ringSheaf.{u, v, w} J O).obj)).map (map O M) =
      ExplicitFreePresheaf.augmentation O M.val := by
  exact ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringSheaf.{u, v, w} J O).obj)).unit_comp_map_eq_iff
      (map O M) (ExplicitFreePresheaf.augmentation O M.val)).2 rfl

/-- The identity-labelled generator lifts every section of `M`. -/
theorem map_generator (V : Cᵒᵖ) (s : M.val.obj V) :
    (map O M).val.app V
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringSheaf.{u, v, w} J O).obj)).unit.app
          (ExplicitFreePresheaf.presheaf O M.val)).app V
            (Finsupp.single ⟨V.unop, s, 𝟙 V.unop⟩ 1)) = s := by
  have h := congrArg (fun f ↦ f.app V
    (Finsupp.single ⟨V.unop, s, 𝟙 V.unop⟩ 1)) (unit_map O M)
  change (map O M).val.app V _ =
    ExplicitFreePresheaf.augmentationApp O M.val V
      (Finsupp.single ⟨V.unop, s, 𝟙 V.unop⟩ 1) at h
  rw [ExplicitFreePresheaf.augmentationApp_generator] at h
  exact h.trans (ConcreteCategory.congr_hom (M.val.presheaf.map_id V) s)

/-- In fact the descended augmentation is surjective on every section module. -/
theorem map_app_surjective (V : Cᵒᵖ) : Function.Surjective ((map O M).val.app V) := by
  intro s
  exact ⟨_, map_generator O M V s⟩

/-- Thus the canonical augmentation is an epimorphism of module sheaves. -/
instance epi_map : Epi (map O M) := by
  letI : Epi (map O M).val := PresheafOfModules.epi_of_surjective
    (fun {V} ↦ map_app_surjective O M V)
  constructor
  intro N f g h
  apply (SheafOfModules.fullyFaithfulForget (ringSheaf.{u, v, w} J O)).map_injective
  exact (cancel_epi (map O M).val).1 (congrArg (fun f ↦ f.val) h)

omit [HasWeakSheafify J AddCommGrpCat.{max u v w z}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w z}] in
/-- Each section module of the presheaf being sheafified is free, hence flat. -/
theorem sections_flat (V : Cᵒᵖ) :
    Module.Flat (O.obj.obj V) ((ExplicitFreePresheaf.presheaf O M.val).obj V) := by
  change Module.Flat (O.obj.obj V) (ExplicitFreePresheaf.Index O M.val V →₀ O.obj.obj V)
  infer_instance

section Flat

variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v w z} RingCat.{max u v w z})]
variable [HasSheafify J AddCommGrpCat.{max u v w z}]

/-- Flatness of the source, proved after the canonical coefficient equivalence.
The object being covered and its coefficient sheaf remain native. -/
theorem source_isFlat :
    letI := Tensor.CoefficientChange.monoidalCategory.{u, v, w, max u v z} O
    MonoidalCategory.IsFlat (source O M) := by
  let E := CoefficientLift.equivalence.{u, v, w, max u v z} (ringSheaf.{u, v, w} J O)
  let P := ExplicitFreePresheaf.presheaf O M.val
  let Q := (CoefficientLift.presheafFunctor.{u, v, w, max u v z}
    (ringSheaf.{u, v, w} J O)).obj P
  let O' := CoefficientLift.commRing.{u, v, w, max u v z} O
  letI : MonoidalCategory (PresheafOfModules.{max u v w z}
      (CoefficientLift.ring.{u, v, w, max u v z} (ringSheaf.{u, v, w} J O)).obj) :=
    Tensor.Presheaf.monoidalCategory O'
  letI : MonoidalCategory (SheafOfModules.{max u v w z}
      (CoefficientLift.ring.{u, v, w, max u v z} (ringSheaf.{u, v, w} J O))) :=
    moduleMonoidalCategory O'
  have hfree (V : Cᵒᵖ) : Module.Free (O'.obj.obj V) (Q.obj V) := by
    let σ := (ULift.ringEquiv : ULift.{max u v z} (O.obj.obj V) ≃+* O.obj.obj V).symm.toRingHom
    let σ' := (ULift.ringEquiv : ULift.{max u v z} (O.obj.obj V) ≃+* O.obj.obj V).toRingHom
    letI : RingHomInvPair σ σ' := ⟨rfl, rfl⟩
    letI : RingHomInvPair σ' σ := ⟨rfl, rfl⟩
    let e : (ExplicitFreePresheaf.Index O M.val V →₀ O.obj.obj V) ≃ₛₗ[σ]
        Q.obj V :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Free.of_equiv
      (σ' := σ') e
  letI : MonoidalCategory.IsFlat Q := flat_of_flat_sections
    (O := O') Q (fun V ↦ by letI := hfree V; infer_instance)
  have h := flat_sheafification (O := O') Q
  letI : MonoidalCategory.IsFlat (E.functor.obj (source O M)) :=
    h.ofIso ((CoefficientLift.sheafificationIso.{u, v, w, max u v z}
      (ringSheaf.{u, v, w} J O)).app P).symm
  letI : PreservesFiniteLimits
      (E.functor ⋙ MonoidalCategory.tensorRight (E.functor.obj (source O M))) :=
    comp_preservesFiniteLimits _ _
  letI : PreservesFiniteColimits
      (E.functor ⋙ MonoidalCategory.tensorRight (E.functor.obj (source O M))) :=
    comp_preservesFiniteColimits _ _
  refine @MonoidalCategory.IsFlat.mk _ _
    (Tensor.CoefficientChange.monoidalCategory.{u, v, w, max u v z} O) (source O M) ?_
  change CategoryTheory.exactFunctor _ _
    ((E.functor ⋙ MonoidalCategory.tensorRight (E.functor.obj (source O M))) ⋙ E.inverse)
  exact ⟨comp_preservesFiniteLimits _ _, comp_preservesFiniteColimits _ _⟩

/-- A specified flat epimorphism, usable directly at each recursive resolution step. -/
def presentation :
    letI := Tensor.CoefficientChange.monoidalCategory.{u, v, w, max u v z} O
    MonoidalCategory.FlatPresentation M := by
  letI := Tensor.CoefficientChange.monoidalCategory.{u, v, w, max u v z} O
  exact
    { source := source O M
      isFlat := source_isFlat O M
      map := map O M
      epi_map := epi_map O M }

@[simp] theorem presentation_source :
    letI := Tensor.CoefficientChange.monoidalCategory.{u, v, w, max u v z} O
    (presentation O M).source = source O M := rfl

@[simp] theorem presentation_map :
    letI := Tensor.CoefficientChange.monoidalCategory.{u, v, w, max u v z} O
    (presentation O M).map = map O M := rfl

end Flat

end SheafOfModules.RingedSite.ExplicitFlatCover
