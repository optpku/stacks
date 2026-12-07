module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.Ring.Sheaf.Units
import all ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.CategoryTheory.Sites.Torsor.IsoClasses
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian

/-!
# The module associated to a units torsor

We impose the unit-action relations on the free module presheaf on the torsor,
then sheafify. An empty set of torsor sections gives a zero module.
The inverse object is the explicit sheaf of local linear forms.
This owner is independent of Picard.Cohomology.
-/

@[expose] public section

open CategoryTheory Opposite CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.Sheaf.Torsor.category
universe u v

namespace SheafOfModules.RingedSite.PicardGroup

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (𝒪 : Sheaf J CommRingCat.{max u v})
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]

/-- The group-valued units sheaf used by the torsor construction. -/
@[stacks 040E "units group sheaf for the generator torsor"]
abbrev unitsGroup : Sheaf J GrpCat.{max u v} :=
  CategoryTheory.Sheaf.toSheafOfGroups (CategoryTheory.Sheaf.unitsAddSheaf 𝒪)

/-- Convert a section of the additive presentation of the units sheaf to a ring unit. -/
@[stacks 040E "units section readout"]
def unitValue {U : Cᵒᵖ} (g : (unitsGroup 𝒪).1.obj U) : 𝒪.1.obj U :=
  CategoryTheory.Sheaf.unitsAddSheafValue 𝒪
    (CategoryTheory.Sheaf.toSheafOfGroupsValue
      (CategoryTheory.Sheaf.unitsAddSheaf 𝒪) g)

section UnitValue

omit [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]

private theorem unitValue_one_impl {U : Cᵒᵖ} :
    unitValue 𝒪 (1 : (unitsGroup 𝒪).1.obj U) = 1 := rfl

/-- Reading a unit section preserves one. -/
@[simp]
theorem unitValue_one {U : Cᵒᵖ} : unitValue 𝒪 (1 : (unitsGroup 𝒪).1.obj U) = 1 :=
  unitValue_one_impl 𝒪

private theorem unitValue_mul_impl {U : Cᵒᵖ} (g h : (unitsGroup 𝒪).1.obj U) :
    unitValue 𝒪 (g * h) = unitValue 𝒪 g * unitValue 𝒪 h := rfl

/-- Reading a product of unit sections gives the product in the ring. -/
@[simp]
theorem unitValue_mul {U : Cᵒᵖ} (g h : (unitsGroup 𝒪).1.obj U) :
    unitValue 𝒪 (g * h) = unitValue 𝒪 g * unitValue 𝒪 h := unitValue_mul_impl 𝒪 g h

/-- The readout of a units section is a unit in the section ring. -/
theorem unitValue_isUnit {U : Cᵒᵖ} (g : (unitsGroup 𝒪).1.obj U) :
    IsUnit (unitValue 𝒪 g) :=
  (show (𝒪.1.obj U)ˣ from g).isUnit

private theorem unitValue_naturality_impl {U V : Cᵒᵖ} (f : U ⟶ V)
    (g : (unitsGroup 𝒪).1.obj U) :
    unitValue 𝒪 ((unitsGroup 𝒪).1.map f g) = 𝒪.1.map f (unitValue 𝒪 g) := rfl

/-- Unit readout commutes with restriction of sections. -/
@[simp]
theorem unitValue_naturality {U V : Cᵒᵖ} (f : U ⟶ V)
    (g : (unitsGroup 𝒪).1.obj U) :
    unitValue 𝒪 ((unitsGroup 𝒪).1.map f g) = 𝒪.1.map f (unitValue 𝒪 g) :=
  unitValue_naturality_impl 𝒪 f g

end UnitValue

/-- The free module presheaf on the underlying torsor. -/
abbrev torsorFree (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    PresheafOfModules.{max u v} (ringSheaf J 𝒪).obj :=
  PresheafOfModules.freeObj P.carrier.1

/-- Pairs indexing the unit-action relations. -/
def torsorRelationPresheaf (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    Cᵒᵖ ⥤ Type (max u v) where
  obj U := (unitsGroup 𝒪).1.obj U × P.carrier.1.obj U
  map f := TypeCat.ofHom fun x ↦ ((unitsGroup 𝒪).1.map f x.1, P.carrier.1.map f x.2)
  map_id U := by ext x <;> simp
  map_comp f g := by ext x <;> simp

/-- The explicit relation `[g • p] - g [p]` in the free module. -/
def torsorRelation (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    (U : Cᵒᵖ) (x : (torsorRelationPresheaf 𝒪 P).obj U) :
    (torsorFree 𝒪 P).obj U :=
  ModuleCat.freeMk ((P.mulAction U.unop).smul x.1 x.2) -
    unitValue 𝒪 x.1 • ModuleCat.freeMk (R := (ringSheaf J 𝒪).obj.obj U) x.2

set_option maxHeartbeats 800000 in
/-- The relation morphisms commute with restriction. -/
theorem torsorRelation_naturality (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (PresheafOfModules.freeObj (R := (ringSheaf J 𝒪).obj)
        (torsorRelationPresheaf 𝒪 P)).map f ≫
      (ModuleCat.restrictScalars ((ringSheaf J 𝒪).obj.map f).hom).map
        (ModuleCat.freeDesc (TypeCat.ofHom (torsorRelation 𝒪 P V))) =
      ModuleCat.freeDesc (TypeCat.ofHom (torsorRelation 𝒪 P U)) ≫
        (torsorFree 𝒪 P).map f := by
  apply ModuleCat.free_hom_ext
  intro x
  change (ModuleCat.freeDesc (TypeCat.ofHom (torsorRelation 𝒪 P V)))
    ((PresheafOfModules.freeObj (R := (ringSheaf J 𝒪).obj)
      (torsorRelationPresheaf 𝒪 P)).map f (ModuleCat.freeMk x)) =
    (torsorFree 𝒪 P).map f
      ((ModuleCat.freeDesc (TypeCat.ofHom (torsorRelation 𝒪 P U))) (ModuleCat.freeMk x))
  erw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  simp only [TypeCat.ofHom_apply]
  change torsorRelation 𝒪 P V
    ((unitsGroup 𝒪).1.map f x.1, P.carrier.1.map f x.2) =
      (torsorFree 𝒪 P).map f (torsorRelation 𝒪 P U x)
  dsimp only [torsorRelation]
  rw [map_sub, PresheafOfModules.map_smul]
  erw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  simp only [TypeCat.ofHom_apply]
  erw [P.act_naturality f.unop, unitValue_naturality]
  rfl

/-- The map of free module presheaves imposing the unit-action relations. -/
def torsorRelationHom (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    PresheafOfModules.freeObj (torsorRelationPresheaf 𝒪 P) ⟶ torsorFree 𝒪 P where
  app U := ModuleCat.freeDesc (TypeCat.ofHom (torsorRelation 𝒪 P U))
  naturality := torsorRelation_naturality 𝒪 P

/-- The quotient of the free module presheaf by the unit-action relations. -/
def associatedPresheaf (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    PresheafOfModules.{max u v} (ringSheaf J 𝒪).obj :=
  cokernel (torsorRelationHom 𝒪 P)

variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

/-- The associated module is the sheafification of the free-module quotient. -/
@[stacks 040E "associated module of a units torsor"]
def associatedModule (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    ringedSiteModuleCategory J 𝒪 :=
  (moduleSheafification 𝒪).obj (associatedPresheaf 𝒪 P)

/-- The section `[p]` of the associated module. -/
def associatedSection (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    {U : Cᵒᵖ} (p : P.carrier.1.obj U) : (associatedModule 𝒪 P).val.obj U :=
  (moduleSheafificationUnitToVal 𝒪 (associatedPresheaf 𝒪 P)).app U
    ((cokernel.π (torsorRelationHom 𝒪 P)).app U (ModuleCat.freeMk p))

/-- Restriction of `[p]` is the class of the restricted torsor section. -/
theorem associatedSection_naturality (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.carrier.1.obj U) :
    (associatedModule 𝒪 P).val.map f (associatedSection 𝒪 P p) =
      associatedSection 𝒪 P (P.carrier.1.map f p) := by
  let j := cokernel.π (torsorRelationHom 𝒪 P) ≫
    moduleSheafificationUnitToVal 𝒪 (associatedPresheaf 𝒪 P)
  have hm : (torsorFree 𝒪 P).map f (ModuleCat.freeMk p) =
      ModuleCat.freeMk (R := (ringSheaf J 𝒪).obj.obj V) (P.carrier.1.map f p) := by
    exact ModuleCat.freeDesc_apply _ _
  exact (PresheafOfModules.naturality_apply j f (ModuleCat.freeMk p)).symm.trans
    (congrArg (fun x ↦ j.app V x) hm)

/-- The defining unit-action relation after sheafification. -/
theorem associatedSection_smul (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    (U : Cᵒᵖ) (g : (unitsGroup 𝒪).1.obj U) (p : P.carrier.1.obj U) :
    associatedSection 𝒪 P ((P.mulAction U.unop).smul g p) =
      unitValue 𝒪 g • associatedSection 𝒪 P p := by
  let j := cokernel.π (torsorRelationHom 𝒪 P) ≫
    moduleSheafificationUnitToVal 𝒪 (associatedPresheaf 𝒪 P)
  have hz : torsorRelationHom 𝒪 P ≫ j = 0 := by
    simp [j]
  have h := congrArg (fun k ↦ k.app U (ModuleCat.freeMk (g, p))) hz
  simp +instances only [PresheafOfModules.comp_app, ModuleCat.comp_apply,
    torsorRelationHom, ModuleCat.freeDesc_apply, TypeCat.ofHom_apply,
    PresheafOfModules.zero_app, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  erw [ModuleCat.freeDesc_apply] at h
  change j.app U (torsorRelation 𝒪 P U (g, p)) = 0 at h
  simpa only [torsorRelation, map_sub, map_smul, sub_eq_zero, associatedSection, associatedModule,
    PresheafOfModules.comp_app, ModuleCat.comp_apply, j, op_unop] using! h

/-- Multiplication by the specified generator on the slice over `U`. -/
def associatedLocalGenerator (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    (U : C) (p : P.Sections U) :
    (unitModule J 𝒪).over U ⟶ (associatedModule 𝒪 P).over U :=
  ((associatedModule 𝒪 P).over U).unitHomEquiv.symm
    ((SheafOfModules.sectionsOverEquiv (associatedModule 𝒪 P) U).symm
      (associatedSection 𝒪 P p))

/-- The generator map multiplies by the restricted torsor section at every slice object. -/
theorem associatedLocalGenerator_app (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    (U : C) (p : P.Sections U) (W : (Over U)ᵒᵖ)
    (r : 𝒪.1.obj (op W.unop.left)) :
    (associatedLocalGenerator 𝒪 P U p).val.app W r =
      r • (associatedModule 𝒪 P).val.map W.unop.hom.op (associatedSection 𝒪 P p) := by
  let y : (associatedModule 𝒪 P).val.obj (op W.unop.left) :=
    ((SheafOfModules.sectionsOverEquiv (associatedModule 𝒪 P) U).symm
      (associatedSection 𝒪 P p)).val (op (Over.mk W.unop.hom))
  change r • y = _
  dsimp only [y]
  rw [SheafOfModules.sectionsOverEquiv_symm_apply]

/-- A torsor section trivializes its associated module on its slice.
This named obligation controls only the unique inverse of the specified generator map (D1). -/
theorem associatedLocalGenerator_isIso
    (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) (U : C) (p : P.Sections U) :
    IsIso (associatedLocalGenerator 𝒪 P U p) := sorry

/-- The local trivialization has the specified generator map as its forward map. -/
def associatedLocalTrivialization (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    (U : C) (p : P.Sections U) :
    (unitModule J 𝒪).over U ≅ (associatedModule 𝒪 P).over U := by
  letI := associatedLocalGenerator_isIso 𝒪 P U p
  exact asIso (associatedLocalGenerator 𝒪 P U p)

/-- The torsor's local sections supply a covering by explicit local trivializations. -/
theorem associatedModule_locallyTrivial
    (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) (U : C) :
    ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      Nonempty ((unitModule J 𝒪).over V ≅ (associatedModule 𝒪 P).over V) := by
  obtain ⟨S, hS, hp⟩ := P.locallyNonempty U
  refine ⟨S, hS, ?_⟩
  intro V f hf
  obtain ⟨p⟩ := hp f hf
  exact ⟨associatedLocalTrivialization 𝒪 P V p⟩

/-- The actual inverse object is the sheaf of local linear forms into the structure module. -/
def associatedDual (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    ringedSiteModuleCategory J 𝒪 :=
  InternalHom.obj 𝒪 (associatedModule 𝒪 P) (unitModule J 𝒪)

/-- The specified evaluation pairing with the actual dual. -/
def associatedEvaluation (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    tensorObj (associatedModule 𝒪 P) (associatedDual 𝒪 P) ⟶ unitModule J 𝒪 :=
  (ihom.ev (associatedModule 𝒪 P)).app (unitModule J 𝒪)

/-- Evaluation is locally the rank-one evaluation and hence an isomorphism.
Its named proof debt concerns the unique inverse of this specified map, not an inverse object. -/
theorem associatedEvaluation_isIso (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    IsIso (associatedEvaluation 𝒪 P) := sorry

/-- The associated module and its explicit dual form a tensor-inverse pair. -/
def associatedEvaluationIso (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    tensorObj (associatedModule 𝒪 P) (associatedDual 𝒪 P) ≅ unitModule J 𝒪 := by
  letI := associatedEvaluation_isIso 𝒪 P
  exact asIso (associatedEvaluation 𝒪 P)

/-- Invertibility uses the actual dual and specified evaluation pairing. -/
instance associatedModule_isInvertible (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    isInvertibleObject (associatedModule 𝒪 P) := by
  apply (isInvertibleObject.iff_exists_rightTensorInverse _).2
  exact ⟨associatedDual 𝒪 P, ⟨associatedEvaluationIso 𝒪 P ≪≫
    unitIsoTensorUnit (J := J) (𝒪 := 𝒪)⟩⟩

/-- An equivariant torsor map induces a map of free module presheaves. -/
def torsorFreeMap {P Q : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)}
    (f : CategoryTheory.Sheaf.Torsor.Hom P Q) : torsorFree 𝒪 P ⟶ torsorFree 𝒪 Q :=
  (PresheafOfModules.free (ringSheaf J 𝒪).obj).map f.hom.1

/-- Equivariance sends every relation to zero in the target quotient. -/
theorem torsorFreeMap_relation {P Q : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)}
    (f : CategoryTheory.Sheaf.Torsor.Hom P Q) :
    torsorRelationHom 𝒪 P ≫ torsorFreeMap 𝒪 f ≫
      cokernel.π (torsorRelationHom 𝒪 Q) = 0 := by
  let a : torsorRelationPresheaf 𝒪 P ⟶ torsorRelationPresheaf 𝒪 Q :=
    { app := fun U ↦ TypeCat.ofHom fun x ↦ (x.1, f.hom.1.app U x.2)
      naturality := by
        intro U V i
        ext x
        change ((unitsGroup 𝒪).1.map i x.1, f.hom.1.app V (P.carrier.1.map i x.2)) =
          ((unitsGroup 𝒪).1.map i x.1, Q.carrier.1.map i (f.hom.1.app U x.2))
        exact Prod.ext rfl (NatTrans.naturality_apply f.hom.1 i x.2) }
  have hn : torsorRelationHom 𝒪 P ≫ torsorFreeMap 𝒪 f =
      (PresheafOfModules.free (ringSheaf J 𝒪).obj).map a ≫
        torsorRelationHom 𝒪 Q := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.free_hom_ext
    intro x
    simp +instances only [PresheafOfModules.comp_app, ModuleCat.comp_apply,
      torsorRelationHom, torsorFreeMap, PresheafOfModules.free_map_app,
      ModuleCat.freeDesc_apply, ModuleCat.free_map_apply, TypeCat.ofHom_apply,
      torsorRelation, map_sub, map_smul, a]
    erw [ModuleCat.free_map_apply, ModuleCat.free_map_apply, ModuleCat.free_map_apply,
      ModuleCat.freeDesc_apply]
    change (ModuleCat.freeMk (R := (ringSheaf J 𝒪).obj.obj U)
      (f.hom.1.app U ((P.mulAction U.unop).smul x.1 x.2))) -
      unitValue 𝒪 x.1 • ModuleCat.freeMk (R := (ringSheaf J 𝒪).obj.obj U)
        (f.hom.1.app U x.2) = _
    erw [f.comm U.unop x.1 x.2]
    rfl
  rw [← Category.assoc, hn, Category.assoc, cokernel.condition, comp_zero]

/-- The induced map on the quotient presheaves, specified on free generators. -/
def associatedPresheafMap {P Q : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)}
    (f : CategoryTheory.Sheaf.Torsor.Hom P Q) :
    associatedPresheaf 𝒪 P ⟶ associatedPresheaf 𝒪 Q :=
  cokernel.desc (torsorRelationHom 𝒪 P)
    (torsorFreeMap 𝒪 f ≫ cokernel.π (torsorRelationHom 𝒪 Q))
    (torsorFreeMap_relation 𝒪 f)

/-- Sheafification of the explicit quotient map. -/
def associatedModuleMap {P Q : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)}
    (f : CategoryTheory.Sheaf.Torsor.Hom P Q) :
    associatedModule 𝒪 P ⟶ associatedModule 𝒪 Q :=
  (moduleSheafification 𝒪).map (associatedPresheafMap 𝒪 f)

/-- The construction preserves identities. -/
theorem associatedModuleMap_id (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    associatedModuleMap 𝒪 (𝟙 P) =
      𝟙 (associatedModule 𝒪 P) := by
  have h : associatedPresheafMap 𝒪 (𝟙 P) = 𝟙 (associatedPresheaf 𝒪 P) := by
    apply (cancel_epi (cokernel.π (torsorRelationHom 𝒪 P))).1
    simp only [associatedPresheafMap, cokernel.π_desc]
    change (PresheafOfModules.free (ringSheaf J 𝒪).obj).map (𝟙 P.carrier.1) ≫
      cokernel.π (torsorRelationHom 𝒪 P) = cokernel.π (torsorRelationHom 𝒪 P) ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  change (moduleSheafification 𝒪).map _ = _
  exact ((moduleSheafification 𝒪).congr_map h).trans ((moduleSheafification 𝒪).map_id _)

/-- The construction preserves composition. -/
theorem associatedModuleMap_comp {P Q T : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)}
    (f : CategoryTheory.Sheaf.Torsor.Hom P Q) (g : CategoryTheory.Sheaf.Torsor.Hom Q T) :
    associatedModuleMap 𝒪
        (CategoryTheory.Sheaf.PseudoTorsor.comp f g) =
      associatedModuleMap 𝒪 f ≫ associatedModuleMap 𝒪 g := by
  have h : associatedPresheafMap 𝒪 (CategoryTheory.Sheaf.PseudoTorsor.comp f g) =
      associatedPresheafMap 𝒪 f ≫ associatedPresheafMap 𝒪 g := by
    apply (cancel_epi (cokernel.π (torsorRelationHom 𝒪 P))).1
    simp [associatedPresheafMap, torsorFreeMap, CategoryTheory.Sheaf.PseudoTorsor.comp,
      Category.assoc]
  change (moduleSheafification 𝒪).map _ = _
  exact ((moduleSheafification 𝒪).congr_map h).trans ((moduleSheafification 𝒪).map_comp _ _)

/-- Isomorphic torsors give isomorphic modules, with both maps explicitly induced by the
supplied equivariant maps. -/
def associatedModuleIso {P Q : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)}
    (e : CategoryTheory.Sheaf.Torsor.Iso P Q) :
    associatedModule 𝒪 P ≅ associatedModule 𝒪 Q where
  hom := associatedModuleMap 𝒪 e.hom
  inv := associatedModuleMap 𝒪 e.inv
  hom_inv_id := by
    rw [← associatedModuleMap_comp]
    exact (congrArg (fun f : CategoryTheory.Sheaf.Torsor.Hom P P ↦ associatedModuleMap 𝒪 f)
      e.hom_inv_id).trans (associatedModuleMap_id 𝒪 P)
  inv_hom_id := by
    rw [← associatedModuleMap_comp]
    exact (congrArg (fun f : CategoryTheory.Sheaf.Torsor.Hom Q Q ↦ associatedModuleMap 𝒪 f)
      e.inv_hom_id).trans (associatedModuleMap_id 𝒪 Q)

/-- The right inverse equation for the explicitly constructed dual, on the skeleton. -/
theorem associated_skeleton_mul_dual (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    toSkeleton (associatedModule 𝒪 P) * toSkeleton (associatedDual 𝒪 P) = 1 := by
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
  exact congr_toSkeleton_of_iso (associatedEvaluationIso 𝒪 P ≪≫
    unitIsoTensorUnit (J := J) (𝒪 := 𝒪))

/-- The other inverse equation uses the symmetry and the same specified evaluation. -/
theorem associated_skeleton_dual_mul (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    toSkeleton (associatedDual 𝒪 P) * toSkeleton (associatedModule 𝒪 P) = 1 := by
  rw [mul_comm]
  exact associated_skeleton_mul_dual 𝒪 P

/-- A Picard class with its inverse value explicitly supplied by the local-Hom dual.
In particular this does not call the generic chosen inverse of an invertible object. -/
def associatedPicardClass (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    PicardGroup J 𝒪 :=
  Additive.ofMul (Units.mk (toSkeleton (associatedModule 𝒪 P))
    (toSkeleton (associatedDual 𝒪 P)) (associated_skeleton_mul_dual 𝒪 P)
    (associated_skeleton_dual_mul 𝒪 P))

/-- The explicitly represented class is the ordinary class of its associated module. -/
theorem associatedPicardClass_eq_mk (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    associatedPicardClass 𝒪 P = MonoidalCategory.PicardGroup.mk (associatedModule 𝒪 P) := by
  apply Additive.ext
  exact Units.ext rfl

/-- The associated Picard class is invariant under a specified torsor isomorphism. -/
theorem associatedPicardClass_congr {P Q : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)}
    (e : CategoryTheory.Sheaf.Torsor.Iso P Q) :
    associatedPicardClass 𝒪 P = associatedPicardClass 𝒪 Q := by
  apply Additive.ext
  apply Units.ext
  exact congr_toSkeleton_of_iso (associatedModuleIso 𝒪 e)

/-- The associated class on torsor isomorphism classes; no representative is selected. -/
def associatedClass : CategoryTheory.Sheaf.Torsor.IsoClasses (unitsGroup 𝒪) →
    PicardGroup J 𝒪 :=
  _root_.Quotient.lift (associatedPicardClass 𝒪)
    (fun _ _ h ↦ h.elim (associatedPicardClass_congr 𝒪))

end SheafOfModules.RingedSite.PicardGroup
