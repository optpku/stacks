module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive
public import ReasLib.AlgebraicGeometry.Scheme.Normal

/-!
# Extending generic-fiber maps to reflexive hulls

This file defines the height-one stalk condition for a map on the generic fiber of coherent
module sheaves and states its equivalence with extension to a reflexive hull.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

section ReflexiveHullExtension

variable [IsLocallyNoetherian X]

/-- A map between the generic stalks extends to the reflexive hull when it is induced, after the
canonical map to the double dual, by a morphism of module sheaves. -/
abbrev extendsToReflexiveHullAtGenericPoint
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent] [𝒢.IsCoherent]
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X)) : Prop :=
  ∃ φ : 𝒢 ⟶ reflexiveHull ℱ,
    RingedSpace.moduleStalkHom (genericPoint X) φ =
      T ≫ RingedSpace.moduleStalkHom (genericPoint X) (toReflexiveHull ℱ)

end ReflexiveHullExtension

/-- At a point `x`, the prescribed generic-stalk map carries the image of the canonical map from
the stalk of `𝒢` into the image of the canonical map from the stalk of `ℱ`. -/
def heightOneStalkImageConditionAt
    (ℱ 𝒢 : X.Modules)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (x : X) : Prop :=
  (LinearMap.comp
      (((ModuleCat.restrictScalars
        (algebraMap (X.presheaf.stalk x) X.functionField)).map T).hom)
      (stalkToFunctionField 𝒢 x).hom).range ≤
    (stalkToFunctionField ℱ x).hom.range

/-- A map of generic stalks satisfies the height-one extension condition when its image condition
holds at every point whose local ring has Krull dimension one. -/
def heightOneStalkConditionForExtension
    (ℱ 𝒢 : X.Modules)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X)) : Prop :=
  ∀ x : X, ringKrullDim (X.presheaf.stalk x) = 1 →
    heightOneStalkImageConditionAt ℱ 𝒢 T x

/-- The global height-one extension condition gives its canonical stalk-image inclusion at each
one-dimensional point. -/
theorem heightOneStalkConditionForExtension_apply
    (ℱ 𝒢 : X.Modules)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T)
    (x : X) (hx : ringKrullDim (X.presheaf.stalk x) = 1) :
    (LinearMap.comp
        (((ModuleCat.restrictScalars
          (algebraMap (X.presheaf.stalk x) X.functionField)).map T).hom)
        (stalkToFunctionField 𝒢 x).hom).range ≤
      (stalkToFunctionField ℱ x).hom.range :=
  hT x hx

section ReflexiveHullExtension

variable [IsLocallyNoetherian X]

/-- The generic stalk, with scalars restricted along the germ on a nonempty open. -/
abbrev genericSections (ℱ : X.Modules) (U : X.Opens) (hη : genericPoint X ∈ U) :=
  (ModuleCat.restrictScalars (X.presheaf.germ U (genericPoint X) hη).hom).obj
    (RingedSpace.stalkModuleCat ℱ (genericPoint X))

/-- The height-one lattice in the generic stalk. The span merely bundles its inherited
section-ring module structure; its generators are the actual canonical stalk images. -/
def heightOneGenericSections (ℱ : X.Modules) (U : X.Opens)
    (hη : genericPoint X ∈ U) : Submodule Γ(X, U) (genericSections ℱ U hη) :=
  Submodule.span Γ(X, U) {v | ∀ x ∈ U, ringKrullDim (X.presheaf.stalk x) = 1 →
    v ∈ (stalkToFunctionField ℱ x).hom.range}

omit [IsLocallyNoetherian X] in
/-- Membership in the height-one lattice is exactly the canonical stalk-image condition;
taking the span in its definition introduces no additional generic sections. -/
theorem mem_heightOneGenericSections_iff
    (ℱ : X.Modules) (U : X.Opens) (hη : genericPoint X ∈ U)
    (v : genericSections ℱ U hη) :
    v ∈ heightOneGenericSections ℱ U hη ↔
      ∀ x ∈ U, ringKrullDim (X.presheaf.stalk x) = 1 →
        v ∈ (stalkToFunctionField ℱ x).hom.range := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hv
    | zero => intro x hx hdim; exact Submodule.zero_mem _
    | add v w hv hw hv' hw' =>
      intro x hx hdim
      exact Submodule.add_mem _ (hv' x hx hdim) (hw' x hx hdim)
    | smul r v hv hv' =>
      intro x hx hdim
      obtain ⟨m, hm⟩ := hv' x hx hdim
      refine ⟨X.presheaf.germ U x hx r • m, ?_⟩
      rw [LinearMap.map_smul, hm]
      change (algebraMap (X.presheaf.stalk x) X.functionField
        (X.presheaf.germ U x hx r)) • v =
          (X.presheaf.germ U (genericPoint X) hη r) • v
      congr 1
      exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hx
        ((genericPoint_spec X).specializes trivial) r
  · intro hv
    exact Submodule.subset_span hv

/-- Evaluation on the generic stalk, with section-ring scalars. -/
def genericToReflexiveHull (ℱ : X.Modules) (U : X.Opens)
    (hη : genericPoint X ∈ U) :
    genericSections ℱ U hη →ₗ[Γ(X, U)] genericSections (reflexiveHull ℱ) U hη :=
  ((ModuleCat.restrictScalars (X.presheaf.germ U (genericPoint X) hη).hom).map
    (RingedSpace.moduleStalkHom (genericPoint X) (toReflexiveHull ℱ))).hom

/-- The graph of the canonical generic comparison with the height-one lattice. Both
coordinates and the equation are prescribed, independently of any map to be extended. -/
def reflexiveHullGenericGraph (ℱ : X.Modules) (U : X.Opens)
    (hη : genericPoint X ∈ U) :
    Submodule Γ(X, U) (Γ(reflexiveHull ℱ, U) × heightOneGenericSections ℱ U hη) :=
  LinearMap.ker
    ((sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη).comp (LinearMap.fst _ _ _) -
      (genericToReflexiveHull ℱ U hη).comp
        ((heightOneGenericSections ℱ U hη).subtype.comp (LinearMap.snd _ _ _)))

/-- The specified projection from the generic comparison graph to the height-one lattice. -/
def reflexiveHullGenericGraphProjection (ℱ : X.Modules) (U : X.Opens)
    (hη : genericPoint X ∈ U) :
    ModuleCat.of Γ(X, U) (reflexiveHullGenericGraph ℱ U hη) ⟶
      ModuleCat.of Γ(X, U) (heightOneGenericSections ℱ U hη) :=
  ModuleCat.ofHom ((LinearMap.snd _ _ _).comp (reflexiveHullGenericGraph ℱ U hη).subtype)

omit [IsLocallyNoetherian X] in
/-- The affine double-dual/intersection comparison, transported to a nonempty open, says that
each height-one generic section has a unique section of the reflexive hull with the prescribed
generic value.  This is the sole remaining proposition-level bridge from the 0AVC algebra theorem
to the sectionwise graph; all data used below is obtained from the resulting specified graph
projection. -/
theorem reflexiveHullGenericGraphProjection_existsUnique
    [IsLocallyNoetherian X] (ℱ : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (U : X.Opens) (hη : genericPoint X ∈ U) :
    ∀ v : heightOneGenericSections ℱ U hη,
      ∃! s : Γ(reflexiveHull ℱ, U),
        sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη s =
          genericToReflexiveHull ℱ U hη v := sorry

omit [IsLocallyNoetherian X] in
/-- The height-one intersection theorem, expressed as invertibility of one specified
canonical projection. This is the sole inverse obligation used by the section construction.
It applies to every nonempty open; on affines it is Stacks 0AVC, and uniqueness glues it. -/
theorem reflexiveHullGenericGraphProjection_isIso
    [IsLocallyNoetherian X] (ℱ : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (U : X.Opens) (hη : genericPoint X ∈ U) :
    IsIso (reflexiveHullGenericGraphProjection ℱ U hη) := by
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro z z' hz
    change z.val.2 = z'.val.2 at hz
    apply Subtype.ext
    apply Prod.ext
    · have hz_eq := hz
      have hz_spec := z.property
      have hz'_spec := z'.property
      change sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη z.val.1 -
          genericToReflexiveHull ℱ U hη z.val.2 = 0 at hz_spec
      change sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη z'.val.1 -
          genericToReflexiveHull ℱ U hη z'.val.2 = 0 at hz'_spec
      have hvalue :
          sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη z.val.1 =
            genericToReflexiveHull ℱ U hη z.val.2 :=
        sub_eq_zero.mp hz_spec
      have hvalue' :
          sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη z'.val.1 =
            genericToReflexiveHull ℱ U hη z'.val.2 :=
        sub_eq_zero.mp hz'_spec
      obtain ⟨s, hs, hs_unique⟩ :=
        reflexiveHullGenericGraphProjection_existsUnique ℱ hXnormal U hη z.val.2
      calc
        z.val.1 = s := hs_unique z.val.1 hvalue
        _ = z'.val.1 := (hs_unique z'.val.1 (by simpa [hz_eq] using hvalue')).symm
    · exact hz
  · intro v
    obtain ⟨s, hs, -⟩ :=
      reflexiveHullGenericGraphProjection_existsUnique ℱ hXnormal U hη v
    refine ⟨⟨(s, v), ?_⟩, ?_⟩
    · change sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη s -
        genericToReflexiveHull ℱ U hη v = 0
      exact sub_eq_zero.mpr hs
    · rfl

/-- The section represented by an element of the height-one lattice, obtained by inverting
only the specified canonical projection. No existence theorem chooses an extension. -/
def sectionOfHeightOneGenericSections
    (ℱ : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (U : X.Opens) (hη : genericPoint X ∈ U) :
    heightOneGenericSections ℱ U hη →ₗ[Γ(X, U)] Γ(reflexiveHull ℱ, U) :=
  letI := reflexiveHullGenericGraphProjection_isIso ℱ hXnormal U hη
  ((LinearMap.fst _ _ _).comp (reflexiveHullGenericGraph ℱ U hη).subtype).comp
    (inv (reflexiveHullGenericGraphProjection ℱ U hη)).hom

/-- The constructed section satisfies the prescribed generic equation. -/
theorem sectionOfHeightOneGenericSections_generic
    (ℱ : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (U : X.Opens) (hη : genericPoint X ∈ U)
    (v : heightOneGenericSections ℱ U hη) :
    sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη
        (sectionOfHeightOneGenericSections ℱ hXnormal U hη v) =
      genericToReflexiveHull ℱ U hη v := by
  letI := reflexiveHullGenericGraphProjection_isIso ℱ hXnormal U hη
  let z := inv (reflexiveHullGenericGraphProjection ℱ U hη) v
  have hz : z.val.2 = v := by
    exact ConcreteCategory.congr_hom
      (IsIso.inv_hom_id (reflexiveHullGenericGraphProjection ℱ U hη)) v
  have heq := z.property
  change sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη z.val.1 -
    genericToReflexiveHull ℱ U hη z.val.2 = 0 at heq
  exact (sub_eq_zero.mp heq).trans (congrArg (genericToReflexiveHull ℱ U hη) (congrArg Subtype.val hz))

/-- The generic equation uniquely determines the section represented by a lattice element. -/
theorem sectionOfHeightOneGenericSections_unique
    (ℱ : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (U : X.Opens) (hη : genericPoint X ∈ U)
    (v : heightOneGenericSections ℱ U hη) (s : Γ(reflexiveHull ℱ, U))
    (hs : sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη s =
      genericToReflexiveHull ℱ U hη v) :
    s = sectionOfHeightOneGenericSections ℱ hXnormal U hη v := by
  letI := reflexiveHullGenericGraphProjection_isIso ℱ hXnormal U hη
  let z : reflexiveHullGenericGraph ℱ U hη := ⟨(s, v), by
    change sectionToStalk (reflexiveHull ℱ) U (genericPoint X) hη s -
      genericToReflexiveHull ℱ U hη v = 0
    exact sub_eq_zero.mpr hs⟩
  have hz : z = inv (reflexiveHullGenericGraphProjection ℱ U hη) v := by
    apply (ConcreteCategory.bijective_of_isIso
      (reflexiveHullGenericGraphProjection ℱ U hη)).1
    exact (ConcreteCategory.congr_hom
      (IsIso.inv_hom_id (reflexiveHullGenericGraphProjection ℱ U hη)) v).symm
  exact congrArg (fun a : reflexiveHullGenericGraph ℱ U hη ↦ a.val.1) hz

/-- A generic map satisfying the height-one condition sends sections to the height-one lattice. -/
def toHeightOneGenericSections
    (ℱ 𝒢 : X.Modules)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T)
    (U : X.Opens) (hη : genericPoint X ∈ U) :
    Γ(𝒢, U) →ₗ[Γ(X, U)] heightOneGenericSections ℱ U hη :=
  LinearMap.codRestrict (heightOneGenericSections ℱ U hη)
    ((((ModuleCat.restrictScalars (X.presheaf.germ U (genericPoint X) hη).hom).map T).hom).comp
      (sectionToStalk 𝒢 U (genericPoint X) hη)) (fun s ↦ by
    apply Submodule.subset_span
    intro x hx hdim
    apply hT x hdim
    refine ⟨sectionToStalk 𝒢 U x hx s, ?_⟩
    change T (stalkToFunctionField 𝒢 x (𝒢.presheaf.germ U x hx s)) =
      T (𝒢.presheaf.germ U (genericPoint X) hη s)
    congr 1
    exact TopCat.Presheaf.germ_stalkSpecializes_apply 𝒢.presheaf hx
      ((genericPoint_spec X).specializes trivial) s)

/-- The extension on any open. On the empty open this is the unique zero map. -/
def heightOneExtensionApp
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent]
    (hXnormal : X.isNormal)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T) (U : X.Opens) :
    Γ(𝒢, U) →ₗ[Γ(X, U)] Γ(reflexiveHull ℱ, U) := by
  classical
  exact if hη : genericPoint X ∈ U then
    (sectionOfHeightOneGenericSections ℱ hXnormal U hη).comp
      (toHeightOneGenericSections ℱ 𝒢 T hT U hη)
  else 0

/-- The generic equation for the extension on sections. -/
theorem heightOneExtensionApp_generic
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T)
    (U : X.Opens) (hη : genericPoint X ∈ U) (s : Γ(𝒢, U)) :
    (reflexiveHull ℱ).presheaf.germ U (genericPoint X) hη
        (heightOneExtensionApp ℱ 𝒢 hXnormal T hT U s) =
      RingedSpace.moduleStalkHom (genericPoint X) (toReflexiveHull ℱ)
        (T (𝒢.presheaf.germ U (genericPoint X) hη s)) := by
  classical
  unfold heightOneExtensionApp
  rw [dif_pos hη]
  exact sectionOfHeightOneGenericSections_generic ℱ hXnormal U hη
      (toHeightOneGenericSections ℱ 𝒢 T hT U hη s)

/-- The sectionwise extensions commute with restriction, including the empty open. -/
theorem heightOneExtensionApp_restrict
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T)
    {U V : X.Opens} (i : V ⟶ U) (s : Γ(𝒢, U)) :
    (reflexiveHull ℱ).val.map i.op (heightOneExtensionApp ℱ 𝒢 hXnormal T hT U s) =
      heightOneExtensionApp ℱ 𝒢 hXnormal T hT V (𝒢.val.map i.op s) := by
  classical
  by_cases hV : genericPoint X ∈ V
  · have hU : genericPoint X ∈ U := i.le hV
    conv_rhs => rw [heightOneExtensionApp, dif_pos hV]
    apply sectionOfHeightOneGenericSections_unique ℱ hXnormal V hV
      (toHeightOneGenericSections ℱ 𝒢 T hT V hV (𝒢.val.map i.op s))
    change (reflexiveHull ℱ).presheaf.germ V (genericPoint X) hV
        ((reflexiveHull ℱ).presheaf.map i.op _) = _
    rw [TopCat.Presheaf.germ_res_apply]
    rw [heightOneExtensionApp_generic ℱ 𝒢 hXnormal T hT U hU s]
    change _ = RingedSpace.moduleStalkHom (genericPoint X) (toReflexiveHull ℱ)
      (T (𝒢.presheaf.germ V (genericPoint X) hV (𝒢.presheaf.map i.op s)))
    rw [TopCat.Presheaf.germ_res_apply]
  · apply TopCat.Presheaf.section_ext ⟨(reflexiveHull ℱ).presheaf, (reflexiveHull ℱ).isSheaf⟩ V
    intro x hx
    exact (hV (((genericPoint_spec X).specializes trivial).mem_open V.isOpen hx)).elim

/-- The canonical sheaf morphism assembled from the section maps. Only coherence of the target
is needed: the source can be any module sheaf satisfying the prescribed image condition. -/
def heightOneExtension
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T) : 𝒢 ⟶ reflexiveHull ℱ where
  val :=
    { app := fun U ↦ ModuleCat.homEquiv.symm (heightOneExtensionApp ℱ 𝒢 hXnormal T hT U.unop)
      naturality := fun {U V} i ↦ by
        ext s
        exact (heightOneExtensionApp_restrict ℱ 𝒢 hXnormal T hT i.unop s).symm }

/-- The constructed sheaf morphism induces the prescribed map on the generic stalk. -/
theorem heightOneExtension_generic
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T) :
    RingedSpace.moduleStalkHom (genericPoint X) (heightOneExtension ℱ 𝒢 hXnormal T hT) =
      T ≫ RingedSpace.moduleStalkHom (genericPoint X) (toReflexiveHull ℱ) := by
  ext m
  obtain ⟨U, hη, s, rfl⟩ := 𝒢.presheaf.exists_germ_eq m
  change ((TopCat.Presheaf.stalkFunctor _ _).map
    ((PresheafOfModules.toPresheaf _).map (heightOneExtension ℱ 𝒢 hXnormal T hT).val))
      (𝒢.presheaf.germ U (genericPoint X) hη s) = _
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply
    (F := 𝒢.presheaf) (G := (reflexiveHull ℱ).presheaf) U (genericPoint X) hη
    ((PresheafOfModules.toPresheaf _).map (heightOneExtension ℱ 𝒢 hXnormal T hT).val) s).trans
      (heightOneExtensionApp_generic ℱ 𝒢 hXnormal T hT U hη s)

/-- The generic equation uniquely determines the sectionwise height-one extension.
No coherence hypothesis on the source is needed. -/
theorem heightOneExtension_unique
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent] (hXnormal : X.isNormal)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T)
    {φ : 𝒢 ⟶ reflexiveHull ℱ}
    (hφ : RingedSpace.moduleStalkHom (genericPoint X) φ =
      T ≫ RingedSpace.moduleStalkHom (genericPoint X) (toReflexiveHull ℱ)) :
    φ = heightOneExtension ℱ 𝒢 hXnormal T hT := by
  classical
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  by_cases hη : genericPoint X ∈ U
  · change φ.app U s = heightOneExtensionApp ℱ 𝒢 hXnormal T hT U s
    rw [heightOneExtensionApp, dif_pos hη]
    apply sectionOfHeightOneGenericSections_unique ℱ hXnormal U hη
      (toHeightOneGenericSections ℱ 𝒢 T hT U hη s)
    change (reflexiveHull ℱ).presheaf.germ U (genericPoint X) hη (φ.app U s) = _
    have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply
      (F := 𝒢.presheaf) (G := (reflexiveHull ℱ).presheaf) U (genericPoint X) hη
      ((PresheafOfModules.toPresheaf _).map φ.val) s
    change RingedSpace.moduleStalkHom (genericPoint X) φ
        (𝒢.presheaf.germ U (genericPoint X) hη s) =
      (reflexiveHull ℱ).presheaf.germ U (genericPoint X) hη (φ.app U s) at hg
    rw [← hg, hφ]
    rfl
  · apply TopCat.Presheaf.section_ext
      ⟨(reflexiveHull ℱ).presheaf, (reflexiveHull ℱ).isSheaf⟩ U
    intro x hx
    exact (hη (((genericPoint_spec X).specializes trivial).mem_open U.isOpen hx)).elim

/-- The constructed morphism supplies the extension asserted by the existence predicate. -/
theorem heightOneStalkConditionForExtension.extends
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent] [𝒢.IsCoherent] (hXnormal : X.isNormal)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X))
    (hT : heightOneStalkConditionForExtension ℱ 𝒢 T) :
    extendsToReflexiveHullAtGenericPoint ℱ 𝒢 T :=
  ⟨heightOneExtension ℱ 𝒢 hXnormal T hT,
    heightOneExtension_generic ℱ 𝒢 hXnormal T hT⟩

/-- On an integral locally Noetherian normal scheme, a map between generic stalks of coherent
module sheaves extends to the reflexive hull exactly when it satisfies the canonical stalk-image
condition at every one-dimensional local ring. -/
theorem extendsToReflexiveHullAtGenericPoint_iff_forall_heightOne
    (ℱ 𝒢 : X.Modules) [ℱ.IsCoherent] [𝒢.IsCoherent]
    (hXnormal : X.isNormal)
    (T : RingedSpace.stalkModuleCat 𝒢 (genericPoint X) ⟶
      RingedSpace.stalkModuleCat ℱ (genericPoint X)) :
    extendsToReflexiveHullAtGenericPoint ℱ 𝒢 T ↔
      heightOneStalkConditionForExtension ℱ 𝒢 T := sorry

end ReflexiveHullExtension

end AlgebraicGeometry.Scheme.Modules
