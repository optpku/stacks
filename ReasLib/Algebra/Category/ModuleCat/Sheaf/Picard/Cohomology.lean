module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard.AssociatedModule
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
public import ReasLib.Algebra.Category.Ring.Sheaf.Units
public import ReasLib.CategoryTheory.Sites.Torsor.Iso
public import ReasLib.CategoryTheory.Sites.Torsor.Cohomology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Picard classes and unit torsors

The local sheaf of generators of an invertible module carries a natural action by the sheaf of
units. Its torsor class gives the canonical comparison between Picard classes and first
cohomology classes.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.MonoidalCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.Sheaf.Torsor.category

universe u v

namespace SheafOfModules.RingedSite.PicardGroup

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (𝒪 : Sheaf J CommRingCat.{max u v})
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v} RingCat.{max u v})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{max u v})]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

variable (ℒ : ringedSiteModuleCategory J 𝒪)

/-- The presheaf whose sections over `U` are local morphisms
`unitModule J 𝒪 | U ⟶ ℒ | U`. -/
@[stacks 040E "local generator morphism presheaf"]
abbrev localGeneratorPresheaf : Cᵒᵖ ⥤ Type (max u v) :=
  (InternalHom.obj 𝒪 (unitModule J 𝒪) ℒ).val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat

/-- Restricting a local generator remains an isomorphism. -/
theorem localGenerator_restrict_isIso {U V : Cᵒᵖ} (i : U ⟶ V)
    (f : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ U) (hf : IsIso f) :
    IsIso (InternalHom.restrictFun 𝒪 (unitModule J 𝒪) ℒ i f) := by
  letI := hf
  unfold InternalHom.restrictFun
  infer_instance

/-- The subpresheaf of local morphisms which are isomorphisms. -/
@[stacks 040E "local generator subpresheaf"]
noncomputable def localGeneratorSubfunctor :
    Subfunctor (localGeneratorPresheaf 𝒪 ℒ) where
  obj U := { f : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ U | IsIso f }
  map i := fun f hf => localGenerator_restrict_isIso (𝒪 := 𝒪) (ℒ := ℒ) i f hf

/-- The local generator subpresheaf satisfies the sheaf condition. -/
@[stacks 040E "local generator sheaf condition"]
theorem localGenerator_isSheaf :
    Presheaf.IsSheaf J (localGeneratorSubfunctor 𝒪 ℒ).toFunctor := sorry

/-- The sheaf of local generators of an invertible module. -/
@[stacks 040E "sheaf of local generators"]
noncomputable def localGeneratorSheaf : Sheaf J (Type (max u v)) :=
  ⟨(localGeneratorSubfunctor 𝒪 ℒ).toFunctor, localGenerator_isSheaf 𝒪 ℒ⟩

/-- Multiplication by a unit preserves the local-generator predicate. -/
theorem localGenerator_smul_isIso {U : Cᵒᵖ} (g : (unitsGroup 𝒪).1.obj U)
    (s : (localGeneratorSheaf 𝒪 ℒ).1.obj U) :
    IsIso (@SMul.smul _ _
      (InternalHom.homModule 𝒪 (unitModule J 𝒪) ℒ U).toSMul
      (unitValue 𝒪 g)
      (s.1 : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ U)) := by
  letI : IsIso (s.1 : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ U) := s.2
  have hu : IsUnit (unitValue 𝒪 g) := unitValue_isUnit 𝒪 g
  have he : IsUnit (SheafOfModules.sectionAction 𝒪 ℒ U.unop (unitValue 𝒪 g)) :=
    hu.map (SheafOfModules.sectionAction 𝒪 ℒ U.unop)
  letI : IsIso (SheafOfModules.sectionActionHom 𝒪 ℒ U.unop (unitValue 𝒪 g)) :=
    (CategoryTheory.isUnit_iff_isIso _).mp he
  change IsIso (s.1 ≫ SheafOfModules.sectionActionHom 𝒪 ℒ U.unop (unitValue 𝒪 g))
  infer_instance

/-- The explicit unit action on local generators. -/
@[stacks 040E "unit action on local generators"]
noncomputable def localGeneratorAct {U : Cᵒᵖ} (g : (unitsGroup 𝒪).1.obj U)
    (s : (localGeneratorSheaf 𝒪 ℒ).1.obj U) :
    (localGeneratorSheaf 𝒪 ℒ).1.obj U :=
  ⟨@SMul.smul _ _
      (InternalHom.homModule 𝒪 (unitModule J 𝒪) ℒ U).toSMul
      (unitValue 𝒪 g)
      (s.1 : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ U),
    localGenerator_smul_isIso 𝒪 ℒ g s⟩

/-- The unit element acts trivially on local generators. -/
theorem localGenerator_one_smul (U : C)
    (s : (localGeneratorSheaf 𝒪 ℒ).1.obj (op U)) :
    localGeneratorAct 𝒪 ℒ (1 : (unitsGroup 𝒪).1.obj (op U)) s = s := by
  apply Subtype.ext
  let f : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ (op U) := s.1
  change unitValue 𝒪 (1 : (unitsGroup 𝒪).1.obj (op U)) • f = f
  rw [unitValue_one, one_smul]

/-- Multiplication of units composes the local-generator action. -/
theorem localGenerator_mul_smul (U : C)
    (g h : (unitsGroup 𝒪).1.obj (op U))
    (s : (localGeneratorSheaf 𝒪 ℒ).1.obj (op U)) :
    localGeneratorAct 𝒪 ℒ (g * h) s =
      localGeneratorAct 𝒪 ℒ g (localGeneratorAct 𝒪 ℒ h s) := by
  apply Subtype.ext
  let f : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ (op U) := s.1
  change unitValue 𝒪 (g * h) • f = unitValue 𝒪 g • (unitValue 𝒪 h • f)
  rw [unitValue_mul, mul_smul]

/-- The sectionwise unit action on the local-generator sheaf. -/
@[reducible, stacks 040E "local-generator sectionwise action"]
noncomputable def localGeneratorMulAction (U : C) :
    MulAction ((unitsGroup 𝒪).1.obj (op U))
      ((localGeneratorSheaf 𝒪 ℒ).1.obj (op U)) where
  smul := localGeneratorAct 𝒪 ℒ
  one_smul := localGenerator_one_smul 𝒪 ℒ U
  mul_smul := localGenerator_mul_smul 𝒪 ℒ U

/-- Units act on local generators by multiplication of the corresponding local morphisms. -/
instance localGeneratorMulAction_inst (U : C) :
    MulAction ((unitsGroup 𝒪).1.obj (op U))
      ((localGeneratorSheaf 𝒪 ℒ).1.obj (op U)) :=
  localGeneratorMulAction 𝒪 ℒ U

/-- The local-generator action is pretransitive. -/
theorem localGenerator_isPretransitive (U : C) :
    MulAction.IsPretransitive ((unitsGroup 𝒪).1.obj (op U))
      ((localGeneratorSheaf 𝒪 ℒ).1.obj (op U)) := sorry

/-- The local-generator action is free. -/
theorem localGenerator_isCancelSMul (U : C) :
    IsCancelSMul ((unitsGroup 𝒪).1.obj (op U))
      ((localGeneratorSheaf 𝒪 ℒ).1.obj (op U)) := sorry

/-- Restriction maps of local generators are equivariant for the unit action. -/
theorem localGenerator_act_naturality {U V : C} (f : V ⟶ U)
    (g : (unitsGroup 𝒪).1.obj (op U))
    (s : (localGeneratorSheaf 𝒪 ℒ).1.obj (op U)) :
    (localGeneratorSheaf 𝒪 ℒ).1.map f.op (localGeneratorAct 𝒪 ℒ g s) =
      localGeneratorAct 𝒪 ℒ ((unitsGroup 𝒪).1.map f.op g)
        ((localGeneratorSheaf 𝒪 ℒ).1.map f.op s) := by
  apply Subtype.ext
  let t : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ (op U) := s.1
  change InternalHom.restrictFun 𝒪 (unitModule J 𝒪) ℒ f.op (unitValue 𝒪 g • t) =
    unitValue 𝒪 ((unitsGroup 𝒪).1.map f.op g) •
      InternalHom.restrictFun 𝒪 (unitModule J 𝒪) ℒ f.op t
  rw [unitValue_naturality]
  exact InternalHom.restrictFun_smul 𝒪 (unitModule J 𝒪) ℒ f.op (unitValue 𝒪 g) s.1

/-- Local generators exist on a covering of every object. -/
theorem localGenerator_locallyNonempty [𝒪.IsLocallyRinged]
    [isInvertibleObject ℒ] (U : C) :
    ∃ S : Sieve U, S ∈ J U ∧
      ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
        Nonempty ((localGeneratorSheaf 𝒪 ℒ).1.obj (op V)) := sorry

/-- The torsor of local generators of an invertible module. -/
@[stacks 040E "generator torsor of an invertible module"]
noncomputable def localGeneratorTorsor [𝒪.IsLocallyRinged]
    [isInvertibleObject ℒ] : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪) where
  carrier := localGeneratorSheaf 𝒪 ℒ
  mulAction := localGeneratorMulAction 𝒪 ℒ
  act_naturality := localGenerator_act_naturality 𝒪 ℒ
  isPretransitive := localGenerator_isPretransitive 𝒪 ℒ
  isCancelSMul := localGenerator_isCancelSMul 𝒪 ℒ
  locallyNonempty := localGenerator_locallyNonempty 𝒪 ℒ

/-- The canonical generator determined by a torsor section, as a generator-sheaf section. -/
def associatedGenerator (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    (U : Cᵒᵖ) (p : P.carrier.1.obj U) :
    (localGeneratorSheaf 𝒪 (associatedModule 𝒪 P)).1.obj U :=
  ⟨associatedLocalGenerator 𝒪 P U.unop p, associatedLocalGenerator_isIso 𝒪 P U.unop p⟩

/-- The specified generators commute with restriction to slices. -/
theorem associatedGenerator_naturality (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    P.carrier.1.map f ≫ TypeCat.ofHom (associatedGenerator 𝒪 P V) =
      TypeCat.ofHom (associatedGenerator 𝒪 P U) ≫
        (localGeneratorSheaf 𝒪 (associatedModule 𝒪 P)).1.map f := by
  ext p
  apply Subtype.ext
  change associatedLocalGenerator 𝒪 P V.unop (P.carrier.1.map f p) =
    InternalHom.restrictFun 𝒪 (unitModule J 𝒪) (associatedModule 𝒪 P) f
      (associatedLocalGenerator 𝒪 P U.unop p)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (associatedLocalGenerator 𝒪 P V.unop (P.carrier.1.map f p)).val.app W r =
    (associatedLocalGenerator 𝒪 P U.unop p).val.app
      ((Over.map f.unop).op.obj W) r
  rw [associatedLocalGenerator_app, associatedLocalGenerator_app]
  rw [← associatedSection_naturality]
  congr 1
  exact (PresheafOfModules.map_comp_apply (associatedModule 𝒪 P).val
    f W.unop.hom.op (associatedSection 𝒪 P p)).symm

/-- The canonical map from a units torsor to the generators of its associated module. -/
def generatorRecovery (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    P.carrier ⟶ localGeneratorSheaf 𝒪 (associatedModule 𝒪 P) where
  hom :=
    { app U := TypeCat.ofHom (associatedGenerator 𝒪 P U)
      naturality := fun _ _ f ↦ associatedGenerator_naturality 𝒪 P f }

/-- Generator recovery respects the unit action by the defining quotient relation. -/
theorem generatorRecovery_equivariant (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪))
    (U : C) (g : (unitsGroup 𝒪).1.obj (op U)) (p : P.Sections U) :
    associatedGenerator 𝒪 P (op U) ((P.mulAction U).smul g p) =
      localGeneratorAct 𝒪 (associatedModule 𝒪 P) g (associatedGenerator 𝒪 P (op U) p) := by
  apply Subtype.ext
  change associatedLocalGenerator 𝒪 P U ((P.mulAction U).smul g p) =
    (associatedLocalGenerator 𝒪 P U p ≫
      SheafOfModules.sectionActionHom 𝒪 (associatedModule 𝒪 P) U (unitValue 𝒪 g))
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (associatedLocalGenerator 𝒪 P U ((P.mulAction U).smul g p)).val.app W r =
    (𝒪.1.map W.unop.hom.op (unitValue 𝒪 g)) •
      ((associatedLocalGenerator 𝒪 P U p).val.app W r)
  rw [associatedLocalGenerator_app, associatedLocalGenerator_app,
    associatedSection_smul, PresheafOfModules.map_smul, smul_smul, smul_smul, mul_comm]
  rfl

/-- The generator-recovery map is injective by freeness and locally surjective by
pretransitivity and local nonemptiness of the original torsor. -/
theorem generatorRecovery_isIso (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    IsIso (generatorRecovery 𝒪 P) := by
  letI hmono : Mono (generatorRecovery 𝒪 P) := by
    apply CategoryTheory.Sheaf.mono_of_injective
    intro U p q hpq
    obtain ⟨g, rfl⟩ := (P.simplyTransitive U.unop p).2 q
    have he : localGeneratorAct 𝒪 (associatedModule 𝒪 P) g
        (associatedGenerator 𝒪 P U p) = associatedGenerator 𝒪 P U p := by
      rw [← generatorRecovery_equivariant]
      exact hpq.symm
    have hg : g = 1 :=
      (localGenerator_isCancelSMul 𝒪 (associatedModule 𝒪 P) U.unop).right_cancel'
        g 1 (associatedGenerator 𝒪 P U p)
        (he.trans (localGenerator_one_smul 𝒪 (associatedModule 𝒪 P) U.unop _).symm)
    subst g
    exact ((P.mulAction U.unop).one_smul p).symm
  letI hsurj : CategoryTheory.Sheaf.IsLocallySurjective (generatorRecovery 𝒪 P) := by
    constructor
    intro U s
    obtain ⟨S, hS, hp⟩ := P.locallyNonempty U
    apply J.superset_covering _ hS
    intro V f hf
    obtain ⟨p⟩ := hp f hf
    obtain ⟨g, hg⟩ :=
      (localGenerator_isPretransitive 𝒪 (associatedModule 𝒪 P) V).exists_smul_eq
        (associatedGenerator 𝒪 P (op V) p)
        ((localGeneratorSheaf 𝒪 (associatedModule 𝒪 P)).1.map f.op s)
    exact ⟨(P.mulAction V).smul g p,
      (generatorRecovery_equivariant 𝒪 P V g p).trans hg⟩
  exact isIso_of_mono_of_epi (generatorRecovery 𝒪 P)

/-- Recovery of the original torsor through the specified generator map. -/
def generatorRecoveryIso [𝒪.IsLocallyRinged]
    (P : CategoryTheory.Sheaf.Torsor (unitsGroup 𝒪)) :
    CategoryTheory.Sheaf.Torsor.Iso P (localGeneratorTorsor 𝒪 (associatedModule 𝒪 P)) := by
  letI := generatorRecovery_isIso 𝒪 P
  exact CategoryTheory.Sheaf.Torsor.Iso.ofCarrierIso (asIso (generatorRecovery 𝒪 P))
    (generatorRecovery_equivariant 𝒪 P)

/-- Evaluation of a generator at one computes its component at the terminal slice object. -/
theorem generatorEvaluation_eq_app (U : Cᵒᵖ)
    (h : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ U) :
    InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ U h (1 : 𝒪.obj.obj U) =
      h.val.app (op (Over.mk (𝟙 U.unop))) (1 : 𝒪.obj.obj U) := by
  unfold InternalHom.LocalHom.evalFun
  rw [SheafOfModules.sectionsOverEquiv_apply]
  change h.val.app (op (Over.mk (𝟙 U.unop)))
    (((SheafOfModules.sectionsOverEquiv (unitModule J 𝒪) U.unop).symm
      (1 : 𝒪.obj.obj U)).val (op (Over.mk (𝟙 U.unop)))) = _
  rw [SheafOfModules.sectionsOverEquiv_symm_apply]
  simp

/-- Evaluation at one is compatible with restriction of local morphisms. -/
theorem generatorEvaluation_restrict {U V : Cᵒᵖ} (f : U ⟶ V)
    (h : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ U) :
    ℒ.val.map f (InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ U h
      (1 : 𝒪.obj.obj U)) =
    InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ V
      (InternalHom.restrictFun 𝒪 (unitModule J 𝒪) ℒ f h) (1 : 𝒪.obj.obj V) := by
  rw [generatorEvaluation_eq_app, generatorEvaluation_eq_app]
  change ℒ.val.map f (h.val.app (op (Over.mk (𝟙 U.unop))) (1 : 𝒪.obj.obj U)) =
    h.val.app (op (Over.mk (𝟙 V.unop ≫ f.unop))) (1 : 𝒪.obj.obj V)
  let a : Over.mk (𝟙 V.unop ≫ f.unop) ⟶ Over.mk (𝟙 U.unop) :=
    Over.homMk f.unop (by
      dsimp
      exact (Category.comp_id f.unop).trans (Category.id_comp f.unop).symm)
  have hn := PresheafOfModules.naturality_apply h.val a.op (1 : 𝒪.obj.obj U)
  change h.val.app (op (Over.mk (𝟙 V.unop ≫ f.unop)))
    (𝒪.obj.map f (1 : 𝒪.obj.obj U)) =
      ℒ.val.map f (h.val.app (op (Over.mk (𝟙 U.unop))) (1 : 𝒪.obj.obj U)) at hn
  simpa only [map_one] using hn.symm

/-- Evaluation at one commutes with restriction of local generators. -/
theorem generatorFreeEvaluation_naturality [𝒪.IsLocallyRinged] [isInvertibleObject ℒ]
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (torsorFree 𝒪 (localGeneratorTorsor 𝒪 ℒ)).map f ≫
      (ModuleCat.restrictScalars ((ringSheaf J 𝒪).obj.map f).hom).map
        (ModuleCat.freeDesc (TypeCat.ofHom fun p ↦
          InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ V p.1 (1 : 𝒪.obj.obj V))) =
      ModuleCat.freeDesc (TypeCat.ofHom fun p ↦
        InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ U p.1 (1 : 𝒪.obj.obj U)) ≫ ℒ.val.map f := by
  apply ModuleCat.free_hom_ext
  intro p
  change (ModuleCat.freeDesc (TypeCat.ofHom fun q ↦
    InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ V q.1 (1 : 𝒪.obj.obj V)))
      ((torsorFree 𝒪 (localGeneratorTorsor 𝒪 ℒ)).map f (ModuleCat.freeMk p)) =
    ℒ.val.map f ((ModuleCat.freeDesc (TypeCat.ofHom fun q ↦
      InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ U q.1
        (1 : 𝒪.obj.obj U))) (ModuleCat.freeMk p))
  simp only [torsorFree, PresheafOfModules.freeObj_map]
  erw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  exact (generatorEvaluation_restrict 𝒪 ℒ f p.1).symm

/-- Evaluation of a generator at one, as a map from the free module presheaf. -/
def generatorFreeEvaluation [𝒪.IsLocallyRinged] [isInvertibleObject ℒ] :
    torsorFree 𝒪 (localGeneratorTorsor 𝒪 ℒ) ⟶ ℒ.val where
  app U := ModuleCat.freeDesc (TypeCat.ofHom fun p ↦
    InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ U p.1 (1 : 𝒪.obj.obj U))
  naturality := generatorFreeEvaluation_naturality 𝒪 ℒ

/-- Evaluation annihilates the unit-action relations. -/
theorem generatorFreeEvaluation_relation [𝒪.IsLocallyRinged] [isInvertibleObject ℒ] :
    torsorRelationHom 𝒪 (localGeneratorTorsor 𝒪 ℒ) ≫
      generatorFreeEvaluation 𝒪 ℒ = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.free_hom_ext
  intro x
  simp +instances only [PresheafOfModules.comp_app, PresheafOfModules.zero_app,
    ModuleCat.comp_apply, torsorRelationHom, torsorRelation,
    ModuleCat.freeDesc_apply, TypeCat.ofHom_apply, generatorFreeEvaluation,
    map_sub, map_smul, ModuleCat.hom_zero, LinearMap.zero_apply]
  erw [ModuleCat.freeDesc_apply, ModuleCat.freeDesc_apply]
  let t : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) ℒ U := x.2.1
  change InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ U
      (unitValue 𝒪 x.1 • t) (1 : 𝒪.obj.obj U) -
    unitValue 𝒪 x.1 • InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ U t
      (1 : 𝒪.obj.obj U) = 0
  exact sub_eq_zero.mpr (congrArg (fun h ↦ h (1 : 𝒪.obj.obj U))
    (InternalHom.LocalHom.evalRight_smul 𝒪 (unitModule J 𝒪) ℒ U
      (unitValue 𝒪 x.1) t))

/-- The canonical comparison from the associated module of the generator torsor to ℒ. -/
def associatedGeneratorEvaluation [𝒪.IsLocallyRinged] [isInvertibleObject ℒ] :
    associatedModule 𝒪 (localGeneratorTorsor 𝒪 ℒ) ⟶ ℒ :=
  (moduleSheafificationHomEquiv 𝒪 _ ℒ).symm
    (CategoryTheory.Limits.cokernel.desc _ (generatorFreeEvaluation 𝒪 ℒ)
      (generatorFreeEvaluation_relation 𝒪 ℒ))

/-- The module recovery map evaluates the canonical section at the specified generator. -/
theorem associatedGeneratorEvaluation_section [𝒪.IsLocallyRinged] [isInvertibleObject ℒ]
    (U : Cᵒᵖ) (p : (localGeneratorTorsor 𝒪 ℒ).carrier.1.obj U) :
    (associatedGeneratorEvaluation 𝒪 ℒ).val.app U
      (associatedSection 𝒪 (localGeneratorTorsor 𝒪 ℒ) p) =
    InternalHom.LocalHom.evalFun 𝒪 (unitModule J 𝒪) ℒ U p.1 (1 : 𝒪.obj.obj U) := by
  let P := associatedPresheaf 𝒪 (localGeneratorTorsor 𝒪 ℒ)
  have he : (moduleSheafificationHomEquiv 𝒪 P ℒ)
      (associatedGeneratorEvaluation 𝒪 ℒ) =
      moduleSheafificationUnitToVal 𝒪 P ≫ (associatedGeneratorEvaluation 𝒪 ℒ).val := by
    unfold moduleSheafificationHomEquiv
    rw [Equiv.trans_apply, Adjunction.homEquiv_unit]
    ext V x
    rfl
  have h := (moduleSheafificationHomEquiv 𝒪 P ℒ).apply_symm_apply
    (CategoryTheory.Limits.cokernel.desc _ (generatorFreeEvaluation 𝒪 ℒ)
      (generatorFreeEvaluation_relation 𝒪 ℒ))
  change (moduleSheafificationHomEquiv 𝒪 P ℒ) (associatedGeneratorEvaluation 𝒪 ℒ) = _ at h
  rw [he] at h
  have hh := congrArg (fun k ↦ CategoryTheory.Limits.cokernel.π
    (torsorRelationHom 𝒪 (localGeneratorTorsor 𝒪 ℒ)) ≫ k) h
  rw [CategoryTheory.Limits.cokernel.π_desc] at hh
  have hv := congrArg (fun k ↦ k.app U (ModuleCat.freeMk p)) hh
  change (associatedGeneratorEvaluation 𝒪 ℒ).val.app U
      (associatedSection 𝒪 (localGeneratorTorsor 𝒪 ℒ) p) =
    (generatorFreeEvaluation 𝒪 ℒ).app U (ModuleCat.freeMk p) at hv
  exact hv.trans (ModuleCat.freeDesc_apply _ _)

/-- The comparison sends the associated local generator to the given generator of `ℒ`,
so its restrictions to the covering by local generators are isomorphisms. -/
theorem associatedGeneratorEvaluation_isIso [𝒪.IsLocallyRinged] [isInvertibleObject ℒ] :
    IsIso (associatedGeneratorEvaluation 𝒪 ℒ) := by
  let X := Σ U : C, (localGeneratorSheaf 𝒪 ℒ).1.obj (op U)
  have hX : J.CoversTop (fun d : X ↦ d.1) := by
    intro U
    obtain ⟨S, hS, hp⟩ := localGenerator_locallyNonempty 𝒪 ℒ U
    apply J.superset_covering _ hS
    intro V f hf
    obtain ⟨p⟩ := hp f hf
    exact ⟨⟨V, p⟩, ⟨𝟙 V⟩⟩
  apply Localization.isIso_of_coversTop 𝒪 hX
  intro d
  have hc : associatedLocalGenerator 𝒪 (localGeneratorTorsor 𝒪 ℒ) d.1 d.2 ≫
      (associatedGeneratorEvaluation 𝒪 ℒ).over d.1 = d.2.1 := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (associatedGeneratorEvaluation 𝒪 ℒ).val.app (op W.unop.left)
      ((associatedLocalGenerator 𝒪 (localGeneratorTorsor 𝒪 ℒ) d.1 d.2).val.app W r) =
        d.2.1.val.app W r
    rw [associatedLocalGenerator_app]
    erw [map_smul, PresheafOfModules.naturality_apply,
      associatedGeneratorEvaluation_section, generatorEvaluation_eq_app]
    have hn := PresheafOfModules.naturality_apply d.2.1.val
      (Over.mkIdTerminal.from W.unop).op (1 : 𝒪.obj.obj (op d.1))
    have hm : ℒ.val.map W.unop.hom.op
        (d.2.1.val.app (op (Over.mk (𝟙 d.1))) (1 : 𝒪.obj.obj (op d.1))) =
        d.2.1.val.app W (1 : 𝒪.obj.obj (op W.unop.left)) := by
      change d.2.1.val.app W
        ((unitModule J 𝒪).val.map (Over.mkIdTerminal.from W.unop).left.op
          (1 : 𝒪.obj.obj (op d.1))) =
          ℒ.val.map (Over.mkIdTerminal.from W.unop).left.op
            (d.2.1.val.app (op (Over.mk (𝟙 d.1))) (1 : 𝒪.obj.obj (op d.1))) at hn
      erw [Over.mkIdTerminal_from_left] at hn
      change d.2.1.val.app W (𝒪.obj.map W.unop.hom.op (1 : 𝒪.obj.obj (op d.1))) =
        ℒ.val.map W.unop.hom.op
          (d.2.1.val.app (op (Over.mk (𝟙 d.1))) (1 : 𝒪.obj.obj (op d.1))) at hn
      rw [map_one] at hn
      exact hn.symm
    rw [hm]
    simpa only [smul_eq_mul, mul_one] using
      ((d.2.1.val.app W).hom.map_smul r (1 : 𝒪.obj.obj (op W.unop.left))).symm
  letI := associatedLocalGenerator_isIso 𝒪 (localGeneratorTorsor 𝒪 ℒ) d.1 d.2
  letI : IsIso (associatedLocalGenerator 𝒪 (localGeneratorTorsor 𝒪 ℒ) d.1 d.2 ≫
      (associatedGeneratorEvaluation 𝒪 ℒ).over d.1) := by
    rw [hc]
    exact d.2.2
  exact IsIso.of_isIso_comp_left
    (associatedLocalGenerator 𝒪 (localGeneratorTorsor 𝒪 ℒ) d.1 d.2)
    ((associatedGeneratorEvaluation 𝒪 ℒ).over d.1)

/-- Recovery of an invertible module from its generator torsor. -/
def associatedGeneratorEvaluationIso [𝒪.IsLocallyRinged] [isInvertibleObject ℒ] :
    associatedModule 𝒪 (localGeneratorTorsor 𝒪 ℒ) ≅ ℒ := by
  letI := associatedGeneratorEvaluation_isIso 𝒪 ℒ
  exact asIso (associatedGeneratorEvaluation 𝒪 ℒ)

/-- The torsor class attached to a Picard class via its canonical invertible representative. -/
@[stacks 040E "Picard class to generator torsor class"]
noncomputable def generatorTorsorClass [𝒪.IsLocallyRinged]
    (x : PicardGroup J 𝒪) :
    CategoryTheory.Sheaf.Torsor.IsoClasses (unitsGroup 𝒪) :=
  _root_.Quotient.mk''
    (localGeneratorTorsor 𝒪 (MonoidalCategory.PicardGroup.repr x))

/-- Postcomposition by a specified module isomorphism on the sheaves of generators. -/
def localGeneratorMap {L M : ringedSiteModuleCategory J 𝒪}
    (e : L ≅ M) : localGeneratorSheaf 𝒪 L ⟶ localGeneratorSheaf 𝒪 M where
  hom :=
    { app := fun U ↦ TypeCat.ofHom fun p ↦
        ⟨p.1 ≫ e.hom.over U.unop, by
          change IsIso (p.1 ≫ e.hom.over U.unop)
          letI : IsIso (p.1 : InternalHom.LocalHom 𝒪 (unitModule J 𝒪) L U) := p.2
          infer_instance⟩
      naturality := by
        intro U V i
        ext p
        apply Subtype.ext
        exact (PresheafOfModules.naturality_apply
          (InternalHom.map 𝒪 (unitModule J 𝒪) e.hom).val i p.1).symm }

/-- The inverse uses postcomposition by the supplied inverse, without selecting a map. -/
def localGeneratorSheafIso {L M : ringedSiteModuleCategory J 𝒪}
    (e : L ≅ M) : localGeneratorSheaf 𝒪 L ≅ localGeneratorSheaf 𝒪 M where
  hom := localGeneratorMap 𝒪 e
  inv := localGeneratorMap 𝒪 e.symm
  hom_inv_id := by
    ext U p
    apply Subtype.ext
    change (p.1 ≫ e.hom.over U.unop) ≫ e.inv.over U.unop = p.1
    rw [Category.assoc, ← (SheafOfModules.overFunctor (ringSheaf J 𝒪) U.unop).map_comp,
      e.hom_inv_id]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  inv_hom_id := by
    ext U p
    apply Subtype.ext
    change (p.1 ≫ e.inv.over U.unop) ≫ e.hom.over U.unop = p.1
    rw [Category.assoc, ← (SheafOfModules.overFunctor (ringSheaf J 𝒪) U.unop).map_comp,
      e.inv_hom_id]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- Isomorphic invertible modules have isomorphic generator torsors.
This is used only as a Prop certificate for equality in the class quotient. -/
theorem localGeneratorTorsor_iso_of_iso [𝒪.IsLocallyRinged]
    (L M : ringedSiteModuleCategory J 𝒪) [isInvertibleObject L] [isInvertibleObject M]
    (e : L ≅ M) :
    Nonempty (CategoryTheory.Sheaf.Torsor.Iso
      (localGeneratorTorsor 𝒪 L) (localGeneratorTorsor 𝒪 M)) := by
  refine ⟨CategoryTheory.Sheaf.Torsor.Iso.ofCarrierIso (localGeneratorSheafIso 𝒪 e) ?_⟩
  intro U g p
  apply Subtype.ext
  exact InternalHom.post_smul 𝒪 (unitModule J 𝒪) e.hom (op U) (unitValue 𝒪 g) p.1

/-- Generator classes are independent of the representative of an invertible module. -/
theorem generatorTorsorClass_mk [𝒪.IsLocallyRinged]
    (L : ringedSiteModuleCategory J 𝒪) [isInvertibleObject L] :
    generatorTorsorClass 𝒪 (MonoidalCategory.PicardGroup.mk L) =
      _root_.Quotient.mk'' (localGeneratorTorsor 𝒪 L) := by
  apply _root_.Quotient.sound
  exact localGeneratorTorsor_iso_of_iso 𝒪 _ _
    (MonoidalCategory.PicardGroup.reprMkIso L)

/-- The associated-class construction recovers each Picard class. -/
theorem associatedClass_generatorTorsorClass [𝒪.IsLocallyRinged]
    (x : PicardGroup J 𝒪) : associatedClass 𝒪 (generatorTorsorClass 𝒪 x) = x := by
  change associatedPicardClass 𝒪
    (localGeneratorTorsor 𝒪 (MonoidalCategory.PicardGroup.repr x)) = x
  rw [associatedPicardClass_eq_mk]
  trans MonoidalCategory.PicardGroup.mk (MonoidalCategory.PicardGroup.repr x)
  · exact (MonoidalCategory.PicardGroup.mk_eq_mk_iff _ _).2
      ⟨associatedGeneratorEvaluationIso 𝒪 _⟩
  · exact MonoidalCategory.PicardGroup.mk_repr x

/-- The generators of the associated class recover each torsor class. -/
theorem generatorTorsorClass_associatedClass [𝒪.IsLocallyRinged]
    (x : CategoryTheory.Sheaf.Torsor.IsoClasses (unitsGroup 𝒪)) :
    generatorTorsorClass 𝒪 (associatedClass 𝒪 x) = x := by
  induction x using _root_.Quotient.inductionOn with
  | h P =>
    change generatorTorsorClass 𝒪 (associatedPicardClass 𝒪 P) = _
    rw [associatedPicardClass_eq_mk, generatorTorsorClass_mk]
    apply _root_.Quotient.sound
    exact ⟨(generatorRecoveryIso 𝒪 P).symm⟩

/-- The two explicitly constructed class maps are inverse. -/
@[stacks 040E]
theorem generatorTorsorClass_bijective [𝒪.IsLocallyRinged] :
    Function.Bijective (generatorTorsorClass 𝒪) :=
  ⟨Function.LeftInverse.injective (associatedClass_generatorTorsorClass 𝒪),
    Function.RightInverse.surjective (generatorTorsorClass_associatedClass 𝒪)⟩

/-- Compose the generator-torsor assignment with any target-valued torsor-class map whose
normalization and tensor-additivity have been specified. -/
@[stacks 040E "Picard map through generator torsor classes"]
noncomputable def mapThroughTorsorClasses {β : Type*} [AddMonoid β]
    [𝒪.IsLocallyRinged]
    (κ : CategoryTheory.Sheaf.Torsor.IsoClasses (unitsGroup 𝒪) → β)
    (hκ_zero : κ (generatorTorsorClass 𝒪 0) = 0)
    (hκ_add : ∀ x y : PicardGroup J 𝒪,
      κ (generatorTorsorClass 𝒪 (x + y)) =
        κ (generatorTorsorClass 𝒪 x) + κ (generatorTorsorClass 𝒪 y)) :
    PicardGroup J 𝒪 →+ β where
  toFun := fun x ↦ κ (generatorTorsorClass 𝒪 x)
  map_zero' := hκ_zero
  map_add' := hκ_add

/-- The composed Picard map is bijective when the torsor assignment and target comparison are
bijective. -/
@[stacks 040E "bijectivity of the Picard torsor-class composition"]
theorem mapThroughTorsorClasses_bijective_of_bijective {β : Type*} [AddMonoid β]
    [𝒪.IsLocallyRinged]
    (κ : CategoryTheory.Sheaf.Torsor.IsoClasses (unitsGroup 𝒪) → β)
    (hκ_bijective : Function.Bijective κ)
    (hκ_zero : κ (generatorTorsorClass 𝒪 0) = 0)
    (hκ_add : ∀ x y : PicardGroup J 𝒪,
      κ (generatorTorsorClass 𝒪 (x + y)) =
        κ (generatorTorsorClass 𝒪 x) + κ (generatorTorsorClass 𝒪 y))
    :
    Function.Bijective (mapThroughTorsorClasses 𝒪 κ hκ_zero hκ_add) :=
  hκ_bijective.comp (generatorTorsorClass_bijective 𝒪)

section CohomologyClass

variable [HasExt (Sheaf J AddCommGrpCat.{max u v})]

/-- The torsor cohomology class of the neutral Picard class is zero. -/
theorem generatorCohomologyClass_zero [𝒪.IsLocallyRinged] :
    CategoryTheory.Sheaf.Torsor.Cohomology.classMap
        (CategoryTheory.Sheaf.unitsAddSheaf 𝒪) (generatorTorsorClass 𝒪 0) = 0 := sorry

/-- Tensor product of invertible modules adds their generator-torsor cohomology classes. -/
theorem generatorCohomologyClass_add [𝒪.IsLocallyRinged]
    (x y : PicardGroup J 𝒪) :
    CategoryTheory.Sheaf.Torsor.Cohomology.classMap
        (CategoryTheory.Sheaf.unitsAddSheaf 𝒪) (generatorTorsorClass 𝒪 (x + y)) =
      CategoryTheory.Sheaf.Torsor.Cohomology.classMap
          (CategoryTheory.Sheaf.unitsAddSheaf 𝒪) (generatorTorsorClass 𝒪 x) +
        CategoryTheory.Sheaf.Torsor.Cohomology.classMap
          (CategoryTheory.Sheaf.unitsAddSheaf 𝒪) (generatorTorsorClass 𝒪 y) := sorry

/-- The canonical additive homomorphism sends an invertible module to the first cohomology class
of its local-generator torsor. -/
@[stacks 040E "canonical Picard-to-cohomology map"]
noncomputable def cohomologyClass [𝒪.IsLocallyRinged] :
    PicardGroup J 𝒪 →+ (CategoryTheory.Sheaf.unitsAddSheaf 𝒪).H 1 :=
  mapThroughTorsorClasses 𝒪
    (CategoryTheory.Sheaf.Torsor.Cohomology.classMap
      (CategoryTheory.Sheaf.unitsAddSheaf 𝒪))
    (generatorCohomologyClass_zero 𝒪) (generatorCohomologyClass_add 𝒪)

/-- The canonical Picard-to-cohomology map is computed by the local-generator torsor class. -/
@[simp]
theorem cohomologyClass_apply [𝒪.IsLocallyRinged] (x : PicardGroup J 𝒪) :
    cohomologyClass 𝒪 x =
      CategoryTheory.Sheaf.Torsor.Cohomology.classMap
        (CategoryTheory.Sheaf.unitsAddSheaf 𝒪) (generatorTorsorClass 𝒪 x) := rfl

/-- The canonical Picard-to-first-cohomology homomorphism is bijective. -/
@[stacks 040E "canonical Picard-to-cohomology map is bijective"]
theorem cohomologyClass_bijective [𝒪.IsLocallyRinged] :
    Function.Bijective (cohomologyClass 𝒪) :=
  (CategoryTheory.Sheaf.Torsor.Cohomology.classMap_bijective
    (CategoryTheory.Sheaf.unitsAddSheaf 𝒪)).comp (generatorTorsorClass_bijective 𝒪)

end CohomologyClass

end SheafOfModules.RingedSite.PicardGroup
