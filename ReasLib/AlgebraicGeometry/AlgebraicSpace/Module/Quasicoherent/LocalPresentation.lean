module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AffineStructureSheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.BaseChange
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.LocalPresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleFromScheme

/-!
# Native affine module presheaves and local presentations

The coefficient presheaf is the actual global-sections presheaf of the affine
étale site. This owner is independent of the module-atlas comparison functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf Opposite AlgebraicGeometry
open scoped ChangeOfRings

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AffineEtale

/-- The commutative global-sections presheaf on the affine étale site of an algebraic
space. -/
abbrev commStructurePresheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (affineEtaleSite X)ᵒᵖ ⥤ CommRingCat.{u} :=
  (affineEtaleToScheme X).op ⋙ Scheme.Γ

/-- The value of `commStructurePresheaf X` at an affine étale object is the
global-sections ring of the underlying scheme. -/
theorem commStructurePresheaf_obj {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : affineEtaleSite X) :
    (commStructurePresheaf X).obj (op U) = CommRingCat.of Γ(U.obj.left.left, ⊤) :=
  by rfl

/-- The underlying ring presheaf of `affineStructureSheaf X` is obtained by
forgetting commutativity of `commStructurePresheaf X`. -/
theorem structurePresheaf_eq_ringPresheafOfComm {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (affineStructureSheaf X).obj = ringPresheafOfComm (commStructurePresheaf X) :=
  by rfl

/-- Bundle a module presheaf on the affine étale site that satisfies the sheaf
condition as a sheaf of modules over `affineStructureSheaf X`. -/
def asSheaf {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X)))
    (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf) :
    SheafOfModules (affineStructureSheaf X) :=
  ⟨F, hF⟩

/-- Forgetting the sheaf proof from `asSheaf` recovers the original module
presheaf after the canonical identification of structure presheaves. -/
theorem asSheaf_val {S : Scheme.{u}} {X : AlgebraicSpace S}
    (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X)))
    (hF : Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf) :
    (asSheaf F hF).val = F :=
  by rfl

section

universe v w

variable {C : Type v} [Category.{w} C]

set_option backward.isDefEq.respectTransparency false in
/-- Elementwise gluing implies additive-group-valued sheafhood, at the given value universe. -/
theorem addGrp_isSheaf_of_elements (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (h : Presieve.IsSheaf J (P ⋙ forget AddCommGrpCat.{u})) : Presheaf.IsSheaf J P := by
  intro A U T hT x hx
  let el (a : A) : T.arrows.FamilyOfElements (P ⋙ forget AddCommGrpCat.{u}) :=
    fun V f hf ↦ (show A ⟶ P.obj (op V) from x f hf) a
  have hc (a : A) : (el a).Compatible := by
    intro V W Z g k f l hf hl e
    exact congrArg (fun q : A ⟶ P.obj (op Z) ↦ q a) (hx g k hf hl e)
  let z (a : A) := (h T hT).amalgamate (el a) (hc a)
  have hz (a : A) {V : C} (f : V ⟶ U) (hf : T f) :
      P.map f.op (z a) = (show A ⟶ P.obj (op V) from x f hf) a := (h T hT).valid_glue (hc a) f hf
  let g : A ⟶ P.obj (op U) := AddCommGrpCat.ofHom
    { toFun := z
      map_zero' := by
        apply (h T hT).isSeparatedFor.ext
        intro V f hf
        change P.map f.op (z 0) = P.map f.op 0
        rw [hz 0 f hf, map_zero, map_zero]
      map_add' := by
        intro a b
        apply (h T hT).isSeparatedFor.ext
        intro V f hf
        change P.map f.op (z (a + b)) = P.map f.op (z a + z b)
        rw [hz (a + b) f hf, map_add, map_add, hz a f hf, hz b f hf] }
  refine ⟨g, ?_, ?_⟩
  · intro V f hf
    change g ≫ P.map f.op = (show A ⟶ P.obj (op V) from x f hf)
    ext a
    exact hz a f hf
  · intro g' hg'
    change (show A ⟶ P.obj (op U) from g') = g
    ext a
    apply (h T hT).isSeparatedFor.ext
    intro V f hf
    change P.map f.op ((show A ⟶ P.obj (op U) from g') a) = P.map f.op (g a)
    exact (congrArg (fun q : A ⟶ P.obj (op V) ↦ q a) (hg' f hf)).trans (hz a f hf).symm

end

namespace NativeCriterion

open CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

section ModulePresentation

variable (R : Type u) [Ring R] (M : ModuleCat.{u} R)

/-- The free module on all elements of `M`, with its evaluation map. -/
def moduleGenerators : (ModuleCat.free R).obj (M : Type u) ⟶ M :=
  ModuleCat.freeDesc (↾fun m : M ↦ m)

/-- The free module on the actual kernel of evaluation supplies all relations. -/
def moduleRelations :
    (ModuleCat.free R).obj (LinearMap.ker (moduleGenerators R M).hom) ⟶
      (ModuleCat.free R).obj (M : Type u) :=
  ModuleCat.freeDesc (↾fun r : LinearMap.ker (moduleGenerators R M).hom ↦ r.val)

theorem moduleRelations_comp : moduleRelations R M ≫ moduleGenerators R M = 0 := by
  apply ModuleCat.free_hom_ext
  intro r
  change moduleGenerators R M (moduleRelations R M (ModuleCat.freeMk r)) = 0
  rw [moduleRelations, ModuleCat.freeDesc_apply]
  exact r.property

/-- The canonical free presentation is an actual module cokernel. -/
def modulePresentationIsColimit :
    IsColimit (CokernelCofork.ofπ (moduleGenerators R M) (moduleRelations_comp R M)) := by
  apply ModuleCat.isColimitCokernelCofork
  · intro x
    constructor
    · intro hx
      let r : LinearMap.ker (moduleGenerators R M).hom := ⟨x, hx⟩
      refine ⟨ModuleCat.freeMk r, ?_⟩
      change moduleRelations R M (ModuleCat.freeMk r) = x
      exact ModuleCat.freeDesc_apply (↾fun r : LinearMap.ker (moduleGenerators R M).hom ↦ r.val) r
    · rintro ⟨y, rfl⟩
      exact CategoryTheory.congr_fun (moduleRelations_comp R M) y
  · intro m
    exact ⟨ModuleCat.freeMk m, ModuleCat.freeDesc_apply _ m⟩

end ModulePresentation

section LocalPresheafPresentation

universe v w

variable {C : Type v} [Category.{w} C] (O : Cᵒᵖ ⥤ CommRingCat.{u})
    (F : PresheafOfModules.{u} (ringPresheafOfComm O)) (U : C)

/-- Constant-index free presheaves commute with every scalar extension by their
explicit standard-basis inverse. -/
theorem freeConst_baseChangeCompatible (I : Type u) :
    PresheafOfModules.BaseChange.compatible O (PresheafOfModules.BaseChange.freeConst O I) := by
  intro V W f
  exact (PresheafOfModules.BaseChange.freeConstBaseChangeIso O I f).isIso_hom

/-- Restriction of the coefficient presheaf to the localized category at `U`. -/
abbrev overCoefficients : (Over U)ᵒᵖ ⥤ CommRingCat.{u} := (Over.forget U).op ⋙ O

/-- The actual localized module presheaf. -/
abbrev overPresheaf : PresheafOfModules.{u} (ringPresheafOfComm (overCoefficients O U)) :=
  (PresheafOfModules.pushforward₀ (Over.forget U) (ringPresheafOfComm O)).obj F

/-- A section on `U` gives a compatible family on the localized category. -/
def localSection (m : F.obj (op U)) : (overPresheaf O F U).sections :=
  PresheafOfModules.sectionsMk (fun V ↦ F.map V.unop.hom.op m) (by
    intro V W f
    change F.map f.unop.left.op (F.map V.unop.hom.op m) = F.map W.unop.hom.op m
    rw [← F.map_comp_apply, ← op_comp, f.unop.w])

/-- The generator index is the single fixed type `F(U)` throughout the slice. -/
def localGenerators :
    PresheafOfModules.BaseChange.freeConst (overCoefficients O U) (F.obj (op U)) ⟶
      overPresheaf O F U :=
  PresheafOfModules.freeObjDesc {
    app := fun V ↦ ↾fun m ↦ (localSection O F U m).val V
    naturality := by
      intro V W f
      ext m
      exact (PresheafOfModules.sections_property (localSection O F U m) f).symm }

/-- The relation index is the actual kernel of the free presentation of `F(U)`.
Each relation is restricted coefficientwise; no local family is chosen. -/
def localRelations :
    PresheafOfModules.BaseChange.freeConst (overCoefficients O U)
        (LinearMap.ker (moduleGenerators ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))).hom) ⟶
      PresheafOfModules.BaseChange.freeConst (overCoefficients O U) (F.obj (op U)) :=
  PresheafOfModules.freeObjDesc {
    app := fun V ↦ ↾fun r ↦
      (PresheafOfModules.BaseChange.freeConst O (F.obj (op U))).map V.unop.hom.op r.val
    naturality := by
      intro V W f
      ext r
      symm
      change (PresheafOfModules.BaseChange.freeConst O (F.obj (op U))).map f.unop.left.op
        ((PresheafOfModules.BaseChange.freeConst O (F.obj (op U))).map V.unop.hom.op r.val) =
        (PresheafOfModules.BaseChange.freeConst O (F.obj (op U))).map W.unop.hom.op r.val
      rw [← PresheafOfModules.map_comp_apply, ← op_comp, f.unop.w] }

@[simp]
theorem localGenerators_basis (V : (Over U)ᵒᵖ) (m : F.obj (op U)) :
    (localGenerators O F U).app V (ModuleCat.freeMk m) = F.map V.unop.hom.op m :=
  ModuleCat.freeDesc_apply _ m

@[simp]
theorem localRelations_basis (V : (Over U)ᵒᵖ)
    (r : LinearMap.ker (moduleGenerators ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))).hom) :
    (localRelations O F U).app V (ModuleCat.freeMk r) =
      (PresheafOfModules.BaseChange.freeConst O (F.obj (op U))).map V.unop.hom.op r.val :=
  ModuleCat.freeDesc_apply _ r

/-- The generator map is the scalar extension of evaluation at `U`, followed
by the specified base-change map of `F`. -/
theorem localGenerators_baseChange (V : (Over U)ᵒᵖ) :
    (PresheafOfModules.BaseChange.freeConstBaseChangeIso O (F.obj (op U)) V.unop.hom.op).hom ≫
        (localGenerators O F U).app V =
      (ModuleCat.extendScalars (O.map V.unop.hom.op).hom).map
          (moduleGenerators ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))) ≫
        PresheafOfModules.BaseChange.map O F V.unop.hom.op := by
  apply ((ModuleCat.extendRestrictScalarsAdj (O.map V.unop.hom.op).hom).homEquiv _ _).injective
  apply ModuleCat.free_hom_ext
  intro m
  change (localGenerators O F U).app V
      (PresheafOfModules.BaseChange.map O
        (PresheafOfModules.BaseChange.freeConst O (F.obj (op U))) V.unop.hom.op
          ((1 : O.obj (op V.unop.left)) ⊗ₜ[O.obj (op U),(O.map V.unop.hom.op).hom]
            (ModuleCat.freeMk m))) =
      PresheafOfModules.BaseChange.map O F V.unop.hom.op
        ((ModuleCat.extendScalars (O.map V.unop.hom.op).hom).map
          (moduleGenerators ((ringPresheafOfComm O).obj (op U)) (F.obj (op U)))
            ((1 : O.obj (op V.unop.left)) ⊗ₜ[O.obj (op U),(O.map V.unop.hom.op).hom]
              (ModuleCat.freeMk m)))
  erw [PresheafOfModules.BaseChange.map_one_tmul, ModuleCat.freeDesc_apply,
    localGenerators_basis, ModuleCat.ExtendScalars.map_tmul,
    PresheafOfModules.BaseChange.map_one_tmul, moduleGenerators, ModuleCat.freeDesc_apply]
  rfl

-- The relation index carries both the commutative and underlying-ring views.
set_option maxHeartbeats 800000 in
/-- The same scalar extension restricts each column of the relation matrix. -/
theorem localRelations_baseChange (V : (Over U)ᵒᵖ) :
    (PresheafOfModules.BaseChange.freeConstBaseChangeIso O
      (LinearMap.ker (moduleGenerators ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))).hom)
        V.unop.hom.op).hom ≫ (localRelations O F U).app V =
      (ModuleCat.extendScalars (O.map V.unop.hom.op).hom).map
          (moduleRelations ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))) ≫
        (PresheafOfModules.BaseChange.freeConstBaseChangeIso O
          (F.obj (op U)) V.unop.hom.op).hom := by
  apply ((ModuleCat.extendRestrictScalarsAdj (O.map V.unop.hom.op).hom).homEquiv _ _).injective
  apply ModuleCat.free_hom_ext
  intro r
  change (localRelations O F U).app V
      (PresheafOfModules.BaseChange.map O
        (PresheafOfModules.BaseChange.freeConst O
          (LinearMap.ker (moduleGenerators ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))).hom)) V.unop.hom.op
            ((1 : O.obj (op V.unop.left)) ⊗ₜ[O.obj (op U),(O.map V.unop.hom.op).hom]
              (ModuleCat.freeMk r))) =
      PresheafOfModules.BaseChange.map O
        (PresheafOfModules.BaseChange.freeConst O (F.obj (op U))) V.unop.hom.op
          ((ModuleCat.extendScalars (O.map V.unop.hom.op).hom).map
            (moduleRelations ((ringPresheafOfComm O).obj (op U)) (F.obj (op U)))
              ((1 : O.obj (op V.unop.left)) ⊗ₜ[O.obj (op U),(O.map V.unop.hom.op).hom]
                (ModuleCat.freeMk r)))
  erw [PresheafOfModules.BaseChange.map_one_tmul, ModuleCat.freeDesc_apply,
    localRelations_basis, ModuleCat.ExtendScalars.map_tmul, moduleRelations,
    ModuleCat.freeDesc_apply, PresheafOfModules.BaseChange.map_one_tmul]
  rfl

theorem localRelations_comp : localRelations O F U ≫ localGenerators O F U = 0 := by
  ext1 V
  apply (cancel_epi (PresheafOfModules.BaseChange.freeConstBaseChangeIso O
    (LinearMap.ker (moduleGenerators ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))).hom)
      V.unop.hom.op).hom).mp
  change _ ≫ ((localRelations O F U).app V ≫ (localGenerators O F U).app V) = _ ≫ 0
  erw [← Category.assoc, localRelations_baseChange, Category.assoc,
    localGenerators_baseChange, ← Category.assoc, ← Functor.map_comp,
    moduleRelations_comp, Functor.map_zero, zero_comp]

/-- Tensor right exactness and the canonical free base-change isomorphisms give
an actual presheaf cokernel with constant generator and relation indices. -/
def localPresheafPresentationIsColimit
    (hF : PresheafOfModules.BaseChange.compatible O F) :
    IsColimit (CokernelCofork.ofπ (localGenerators O F U) (localRelations_comp O F U)) := by
  apply PresheafOfModules.evaluationJointlyReflectsColimits
  intro V
  let E := PresheafOfModules.evaluation (ringPresheafOfComm (overCoefficients O U)) V
  refine (CokernelCofork.isColimitMapCoconeEquiv _ E).symm ?_
  let f := V.unop.hom.op
  let T := ModuleCat.extendScalars (O.map f).hom
  letI : IsIso (PresheafOfModules.BaseChange.map O F f) := hF f
  exact IsCokernel.ofIso (f := T.map
      (moduleRelations ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))))
    (CokernelCofork.mapIsColimit _ (modulePresentationIsColimit ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))) T)
    _
    (PresheafOfModules.BaseChange.freeConstBaseChangeIso O
      (LinearMap.ker (moduleGenerators ((ringPresheafOfComm O).obj (op U)) (F.obj (op U))).hom) f)
    (PresheafOfModules.BaseChange.freeConstBaseChangeIso O (F.obj (op U)) f)
    (asIso (PresheafOfModules.BaseChange.map O F f))
    (localRelations_baseChange O F U V) (localGenerators_baseChange O F U V)

end LocalPresheafPresentation

section PointwiseFree

universe v w

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (I : Type u)
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (h : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj) ((Functor.const Cᵒᵖ).obj I)).presheaf)

/-- Bundle a pointwise constant-index free presheaf which is already a sheaf. -/
def pointwiseFreeSheaf : SheafOfModules.{u} R := ⟨_, h⟩

def pointwiseFreeBasisSection (i : I) : (pointwiseFreeSheaf R I h).sections :=
  PresheafOfModules.sectionsMk (fun _ ↦ ModuleCat.freeMk i) (by
    intro V W f
    exact ModuleCat.freeDesc_apply _ i)

def freeToPointwise : SheafOfModules.free (R := R) I ⟶ pointwiseFreeSheaf R I h :=
  (SheafOfModules.freeHomEquiv _).symm (pointwiseFreeBasisSection R I h)

def freeFromPointwise : pointwiseFreeSheaf R I h ⟶ SheafOfModules.free (R := R) I :=
  ⟨PresheafOfModules.freeObjDesc {
    app := fun V ↦ ↾fun i ↦ (SheafOfModules.freeSection (R := R) i).val V
    naturality := by
      intro V W f
      ext i
      exact (PresheafOfModules.sections_property (SheafOfModules.freeSection i) f).symm }⟩

/-- Whenever the pointwise free presheaf is a sheaf, its standard basis identifies
it with the categorical free sheaf. Both maps and both inverse laws are explicit. -/
def pointwiseFreeIso : SheafOfModules.free (R := R) I ≅ pointwiseFreeSheaf R I h where
  hom := freeToPointwise R I h
  inv := freeFromPointwise R I h
  hom_inv_id := by
    apply (SheafOfModules.freeHomEquiv _).injective
    funext i
    rw [SheafOfModules.freeHomEquiv_comp_apply]
    change SheafOfModules.sectionsMap (freeFromPointwise R I h)
      ((SheafOfModules.freeHomEquiv _) ((SheafOfModules.freeHomEquiv _).symm
        (pointwiseFreeBasisSection R I h)) i) = _
    rw [Equiv.apply_symm_apply]
    apply PresheafOfModules.sections_ext
    intro V
    change ModuleCat.freeDesc _ (ModuleCat.freeMk i) = _
    simp
  inv_hom_id := by
    apply (SheafOfModules.forget _).map_injective
    ext1 V
    apply ModuleCat.free_hom_ext
    intro i
    change (freeToPointwise R I h).val.app V
      (ModuleCat.freeDesc _ (ModuleCat.freeMk i)) = ModuleCat.freeMk i
    erw [ModuleCat.freeDesc_apply]
    exact congrArg (fun t ↦ t.val V)
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
        (pointwiseFreeBasisSection R I h) i)

/-- Coordinates of a free sheaf at an object, when the pointwise free presheaf
is a sheaf. This evaluates the explicit basis isomorphism, rather than choosing
an arbitrary module isomorphism. The sheafhood hypothesis is essential here. -/
def pointwiseFreeCoordinates (V : Cᵒᵖ) :
    (SheafOfModules.free (R := R) I).val.obj V ≅ (ModuleCat.free (R.obj.obj V)).obj I :=
  (PresheafOfModules.evaluation R.obj V).mapIso
    ((SheafOfModules.forget R).mapIso (pointwiseFreeIso R I h))

@[simp]
theorem pointwiseFreeCoordinates_basis (V : Cᵒᵖ) (i : I) :
    (pointwiseFreeCoordinates R I h V).hom
      ((SheafOfModules.freeSection (R := R) i).val V) = ModuleCat.freeMk i := by
  exact congrArg (fun t ↦ t.val V)
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (pointwiseFreeBasisSection R I h) i)

@[simp]
theorem pointwiseFreeCoordinates_inv_basis (V : Cᵒᵖ) (i : I) :
    (pointwiseFreeCoordinates R I h V).inv (ModuleCat.freeMk i) =
      (SheafOfModules.freeSection (R := R) i).val V := by
  change ModuleCat.freeDesc _ (ModuleCat.freeMk i) = _
  exact ModuleCat.freeDesc_apply _ i

/-- Coordinates commute with restriction, including the coefficient restriction
implicit in the semilinear maps of module presheaves. -/
theorem pointwiseFreeCoordinates_restrict {V W : Cᵒᵖ} (f : V ⟶ W)
    (x : (SheafOfModules.free (R := R) I).val.obj V) :
    (pointwiseFreeCoordinates R I h W).hom
        ((SheafOfModules.free (R := R) I).val.map f x) =
      (pointwiseFreeSheaf R I h).val.map f
        ((pointwiseFreeCoordinates R I h V).hom x) := by
  exact PresheafOfModules.naturality_apply (freeToPointwise R I h).val f x

end PointwiseFree

section PresentationCoordinates

universe v w

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u})
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : SheafOfModules.{u} R} (P : M.Presentation)
    (hG : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj)
        ((Functor.const Cᵒᵖ).obj P.generators.I)).presheaf)
    (hL : Presheaf.IsSheaf J
      (PresheafOfModules.freeObj (R := R.obj)
        ((Functor.const Cᵒᵖ).obj P.relations.I)).presheaf)

/-- The generator map of an actual sheaf presentation in standard coordinates. -/
def presentationGeneratorsInCoordinates (V : Cᵒᵖ) :
    (ModuleCat.free (R.obj.obj V)).obj P.generators.I ⟶ M.val.obj V :=
  (pointwiseFreeCoordinates R P.generators.I hG V).inv ≫ P.generators.π.val.app V

/-- The relation matrix of an actual sheaf presentation in standard coordinates.
No claim that sections preserve its sheaf cokernel is part of this definition. -/
def presentationRelationsInCoordinates (V : Cᵒᵖ) :
    (ModuleCat.free (R.obj.obj V)).obj P.relations.I ⟶
      (ModuleCat.free (R.obj.obj V)).obj P.generators.I :=
  (pointwiseFreeCoordinates R P.relations.I hL V).inv ≫
    (((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι P.generators.π).val.app V) ≫
    (pointwiseFreeCoordinates R P.generators.I hG V).hom

@[simp]
theorem presentationGeneratorsInCoordinates_basis (V : Cᵒᵖ) (i : P.generators.I) :
    presentationGeneratorsInCoordinates R P hG V (ModuleCat.freeMk i) =
      (P.generators.s i).val V := by
  change P.generators.π.val.app V
    ((pointwiseFreeCoordinates R P.generators.I hG V).inv (ModuleCat.freeMk i)) = _
  rw [pointwiseFreeCoordinates_inv_basis]
  exact congrArg (fun t ↦ t.val V)
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection P.generators.s i)

@[simp]
theorem presentationRelationsInCoordinates_basis (V : Cᵒᵖ) (i : P.relations.I) :
    presentationRelationsInCoordinates R P hG hL V (ModuleCat.freeMk i) =
      (pointwiseFreeCoordinates R P.generators.I hG V).hom
        ((kernel.ι P.generators.π).val.app V ((P.relations.s i).val V)) := by
  change (pointwiseFreeCoordinates R P.generators.I hG V).hom
    ((kernel.ι P.generators.π).val.app V
      (((SheafOfModules.freeHomEquiv _).symm P.relations.s).val.app V
        ((pointwiseFreeCoordinates R P.relations.I hL V).inv (ModuleCat.freeMk i)))) = _
  rw [pointwiseFreeCoordinates_inv_basis]
  have hi := congrArg (fun t ↦ t.val V)
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection P.relations.s i)
  change ((SheafOfModules.freeHomEquiv _).symm P.relations.s).val.app V
    ((SheafOfModules.freeSection (R := R) i).val V) = (P.relations.s i).val V at hi
  rw [hi]

/-- Relations annihilate generators in the actual module of sections. This
asserts the complex condition only, not pointwise right exactness. -/
theorem presentationCoordinates_comp (V : Cᵒᵖ) :
    presentationRelationsInCoordinates R P hG hL V ≫
      presentationGeneratorsInCoordinates R P hG V = 0 := by
  simp only [presentationRelationsInCoordinates, presentationGeneratorsInCoordinates,
    Category.assoc, Iso.hom_inv_id_assoc]
  have hz : ((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π) ≫ P.generators.π = 0 := by simp
  have hv := congrArg (fun a ↦ a.val.app V) hz
  change (((SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
    kernel.ι P.generators.π).val.app V) ≫ P.generators.π.val.app V = 0 at hv
  rw [hv, comp_zero]

/-- Generator evaluation commutes with every refinement of the site. -/
theorem presentationGeneratorsInCoordinates_restrict {V W : Cᵒᵖ} (f : V ⟶ W)
    (x : (ModuleCat.free (R.obj.obj V)).obj P.generators.I) :
    M.val.map f (presentationGeneratorsInCoordinates R P hG V x) =
      presentationGeneratorsInCoordinates R P hG W
        ((pointwiseFreeSheaf R P.generators.I hG).val.map f x) := by
  exact (PresheafOfModules.naturality_apply
    ((freeFromPointwise R P.generators.I hG) ≫ P.generators.π).val f x).symm

/-- The relation matrix restricts coefficientwise under every refinement. -/
theorem presentationRelationsInCoordinates_restrict {V W : Cᵒᵖ} (f : V ⟶ W)
    (x : (ModuleCat.free (R.obj.obj V)).obj P.relations.I) :
    (pointwiseFreeSheaf R P.generators.I hG).val.map f
        (presentationRelationsInCoordinates R P hG hL V x) =
      presentationRelationsInCoordinates R P hG hL W
        ((pointwiseFreeSheaf R P.relations.I hL).val.map f x) := by
  exact (PresheafOfModules.naturality_apply
    ((freeFromPointwise R P.relations.I hL) ≫
      (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫
      kernel.ι P.generators.π ≫ freeToPointwise R P.generators.I hG).val f x).symm

end PresentationCoordinates

namespace AffineSectionCoordinates

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-! The pointwise free sheaf needs only coefficient descent. The low-level
argument below is retained here independently of the downstream affine criterion,
so the section coordinates do not depend on that criterion or target exactness. -/
namespace CoefficientDescent
open CategoryTheory.Limits
open scoped TensorProduct

/-- Every morphism of the actual affine étale site is étale on source schemes. -/
theorem chartMap_etale {V U : affineEtaleSite X} (f : V ⟶ U) :
    AlgebraicGeometry.Etale f.hom.left.left := by
  apply etale_of_comp V.obj.hom U.obj.hom f.hom.left
  · simpa using V.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.obj.left)
  · simpa using U.obj.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale U.obj.left)
  · exact (smallEtaleSite.w f.hom).symm

/-- Every covering sieve contains a finite jointly surjective affine étale family.
The family is allowed to be empty when the base chart is empty. -/
theorem finite_refinement {U : affineEtaleSite X} {T : Sieve U}
    (hT : T ∈ affineEtaleTopology X U) :
    ∃ (n : ℕ) (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U),
      (affineEtaleSite.finiteFamily V f).Covers ∧ ∀ i, T (f i) := by
  classical
  let G := affineEtaleInclusion X
  have hp : T.functorPushforward G ∈ smallEtaleTopology X (G.obj U) :=
    (affineEtaleInclusion_coverPreserving X).cover_preserve hT
  let A := Σ V : affineEtaleSite X, {f : V ⟶ U // T f}
  let W (i : A) := i.1
  let g (i : A) : W i ⟶ U := i.2.1
  have he (i : A) : AlgebraicGeometry.Etale (g i).hom.left.left :=
    chartMap_etale (g i)
  have hits (x : U.obj.left.left) : ∃ i : A, x ∈ Set.range (g i).hom.left.left := by
    obtain ⟨V, f, hf, hTf, y, hy⟩ :=
      affineEtaleInclusion_covering_point hp U (𝟙 _) x
    have hfT : (T.functorPushforward G).functorPullback G f := by
      change (T.functorPushforward G) f.hom
      simpa only [Category.comp_id] using hTf
    rw [Sieve.functorPullback_functorPushforward_eq] at hfT
    exact ⟨⟨V, f, hfT⟩, y, hy⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun i : A ↦ Set.range (g i).hom.left.left)
    (fun i ↦ by
      letI := he i
      exact (Scheme.Hom.isOpenMap (g i).hom.left.left).isOpen_range)
    (by intro x _; simpa only [Set.mem_iUnion] using hits x)
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin s
  let e : Fin n ≃ s := e₀.symm
  let V : Fin n → affineEtaleSite X := fun i ↦ W (e i).val
  let f : ∀ i, V i ⟶ U := fun i ↦ g (e i).val
  refine ⟨n, V, f, ?_, fun i ↦ (e i).val.2.property⟩
  intro x
  have hx := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨i, hi, y, hy⟩ := hx
  refine ⟨e.symm ⟨i, hi⟩, ?_⟩
  change x ∈ Set.range (g (e (e.symm ⟨i, hi⟩)).val).hom.left.left
  rw [Equiv.apply_symm_apply]
  exact ⟨y, hy⟩

/-- The actual scheme fiber product, with its two morphisms of affine charts. -/
def overlapCone {V W U : affineEtaleSite X} (f : V ⟶ U) (g : W ⟶ U) :
    PullbackCone f g := by
  let a := f.hom.left.left
  let b := g.hom.left.left
  let P := pullback a b
  let POver : Over S := Over.mk (pullback.fst a b ≫ V.obj.left.hom)
  let p₁ : POver ⟶ V.obj.left := Over.homMk (pullback.fst a b) rfl
  let p₂ : POver ⟶ W.obj.left := Over.homMk (pullback.snd a b) (by
    change pullback.snd a b ≫ W.obj.left.hom = pullback.fst a b ≫ V.obj.left.hom
    rw [← f.hom.left.w, ← g.hom.left.w, ← Category.assoc,
      ← Category.assoc, pullback.condition])
  letI := chartMap_etale g
  letI : AlgebraicGeometry.Etale p₁.left := inferInstanceAs
    (AlgebraicGeometry.Etale (pullback.fst a b))
  letI : IsAffine POver.left := inferInstanceAs (IsAffine P)
  letI : AlgebraicSpace.Etale V.obj.hom := V.obj.prop
  letI : AlgebraicSpace.Etale ((ofOverFunctor S).map p₁ ≫ V.obj.hom) :=
    smallEtaleSite.etale_precomp p₁ V.obj.hom
  let chart : affineEtaleSite X := affineEtaleSite.mk
    ((ofOverFunctor S).map p₁ ≫ V.obj.hom)
  let first : chart ⟶ V := ObjectProperty.homMk
    (MorphismProperty.CostructuredArrow.homMk p₁ trivial rfl)
  let second : chart ⟶ W := ObjectProperty.homMk
    (MorphismProperty.CostructuredArrow.homMk p₂ trivial (by
      have fw : yoneda.map f.hom.left ≫ U.obj.hom = V.obj.hom := f.hom.w
      have gw : yoneda.map g.hom.left ≫ U.obj.hom = W.obj.hom := g.hom.w
      change yoneda.map p₂ ≫ W.obj.hom = yoneda.map p₁ ≫ V.obj.hom
      rw [← fw, ← gw, ← Category.assoc, ← Category.assoc,
        ← yoneda.map_comp, ← yoneda.map_comp]
      congr 2
      ext : 1
      exact (pullback.condition (f := a) (g := b)).symm))
  exact PullbackCone.mk first second (by
    apply ObjectProperty.hom_ext
    apply MorphismProperty.CostructuredArrow.Hom.ext
    ext : 1
    exact pullback.condition)

variable (F : PresheafOfModules.{u} (ringPresheafOfComm (commStructurePresheaf X)))

/-- On an empty affine chart the coefficient ring is the zero ring, so every
module of sections is zero; base-change compatibility is not needed. -/
theorem sections_subsingleton_of_empty (U : affineEtaleSite X) [IsEmpty U.obj.left.left] :
    Subsingleton (F.obj (op U)) :=
  Module.subsingleton Γ(U.obj.left.left, ⊤) (F.obj (op U))

/-- Restriction with its target expressed as the original additive group of
sections, independently of the scalar-restriction module structure. -/
abbrev restrictSections {V U : affineEtaleSite X} (f : V ⟶ U) :
    F.obj (op U) →+ F.obj (op V) :=
  (F.map f.op).hom.toAddMonoidHom

theorem restrictSections_smul {V U : affineEtaleSite X} (f : V ⟶ U)
    (r : Γ(U.obj.left.left, ⊤)) (m : F.obj (op U)) :
    restrictSections F f (r • m) = f.hom.left.left.appTop r • restrictSections F f m :=
  F.map_smul f.op r m

/-- The canonical base-change map in the ordinary tensor coordinates of the
actual global-sections rings. -/
abbrev tensorToSections {V U : affineEtaleSite X} (f : V ⟶ U) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    Γ(V.obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)] F.obj (op U) →+ F.obj (op V) :=
  (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F f.op).hom.toAddMonoidHom

@[simp]
theorem tensorToSections_tmul {V U : affineEtaleSite X} (f : V ⟶ U)
    (r : Γ(V.obj.left.left, ⊤)) (m : F.obj (op U)) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    tensorToSections F f (r ⊗ₜ[Γ(U.obj.left.left, ⊤)] m) = r • (F.map f.op m : F.obj (op V)) :=
  PresheafOfModules.BaseChange.map_tmul (commStructurePresheaf X) F f.op r m

/-- Naturality of the canonical tensor comparison, including both coefficients
and sections. -/
theorem tensorToSections_restrict_tmul {W V U : affineEtaleSite X}
    (f : V ⟶ U) (g : W ⟶ V) (r : Γ(V.obj.left.left, ⊤)) (m : F.obj (op U)) :
    letI := f.hom.left.left.appTop.hom.toAlgebra
    letI := (g ≫ f).hom.left.left.appTop.hom.toAlgebra
    F.map g.op (tensorToSections F f (r ⊗ₜ[Γ(U.obj.left.left, ⊤)] m)) =
      tensorToSections F (g ≫ f) (g.hom.left.left.appTop r ⊗ₜ[Γ(U.obj.left.left, ⊤)] m) := by
  letI := f.hom.left.left.appTop.hom.toAlgebra
  letI := (g ≫ f).hom.left.left.appTop.hom.toAlgebra
  rw [tensorToSections_tmul, tensorToSections_tmul, F.map_smul]
  congr 1
  exact (F.map_comp_apply f.op g.op m).symm

-- Reducing the geometric overlap and both coefficient-ring views is expensive.
set_option maxHeartbeats 800000 in
/-- The coefficient Čech differential becomes the difference of the two
presheaf restrictions on the actual overlaps. -/
theorem cechDifference_toSections {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U) :
    letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
    ∀ (x : ∀ i, Γ((V i).obj.left.left, ⊤) ⊗[Γ(U.obj.left.left, ⊤)] F.obj (op U))
      (i j : Fin n),
    tensorToSections F ((overlapCone (f i) (f j)).fst ≫ f i)
      ((affineEtaleSite.finiteFamily V f).cechDifference (F.obj (op U)) x i j) =
      restrictSections F (overlapCone (f i) (f j)).fst (tensorToSections F (f i) (x i)) -
        restrictSections F (overlapCone (f i) (f j)).snd (tensorToSections F (f j) (x j)) := by
  letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
  intro x i j
  let D := affineEtaleSite.finiteFamily V f
  let M := F.obj (op U)
  let C := overlapCone (f i) (f j)
  letI := (C.fst ≫ f i).hom.left.left.appTop.hom.toAlgebra
  have h (y : (∀ i, Γ((V i).obj.left.left, ⊤)) ⊗[Γ(U.obj.left.left, ⊤)] M) :
      tensorToSections F (C.fst ≫ f i) (D.cechDifference M (D.cechZeroEquiv M y) i j) =
        restrictSections F C.fst (tensorToSections F (f i) (D.cechZeroEquiv M y i)) -
          restrictSections F C.snd (tensorToSections F (f j) (D.cechZeroEquiv M y j)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply, sub_zero]
    | tmul a m =>
      erw [D.cechDifference_tmul]
      change tensorToSections F (C.fst ≫ f i)
          ((C.fst.hom.left.left.appTop (a i) - C.snd.hom.left.left.appTop (a j)) ⊗ₜ[_] m) =
        restrictSections F C.fst (tensorToSections F (f i) (a i ⊗ₜ[_] m)) -
          restrictSections F C.snd (tensorToSections F (f j) (a j ⊗ₜ[_] m))
      erw [TensorProduct.sub_tmul, map_sub, tensorToSections_tmul, tensorToSections_tmul,
        tensorToSections_tmul, tensorToSections_tmul, restrictSections_smul, restrictSections_smul]
      congr 1
      · exact congrArg (fun z ↦ C.fst.hom.left.left.appTop (a i) • z)
          (F.map_comp_apply (f i).op C.fst.op m)
      · apply congrArg (fun z ↦ C.snd.hom.left.left.appTop (a j) • z)
        exact (F.congr_map_apply (congrArg Quiver.Hom.op C.condition) m).trans
          (F.map_comp_apply (f j).op C.snd.op m)
    | add y z hy hz =>
      simp only [map_add, Pi.add_apply] at *
      exact (congrArg₂ (· + ·) hy hz).trans (sub_add_sub_comm _ _ _ _)
  have hh := h ((D.cechZeroEquiv M).symm x)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh

set_option maxHeartbeats 800000 in
/-- Base-change compatibility gives unique gluing for every finite jointly
surjective affine étale family, including the empty family over an empty chart. -/
theorem finiteFamily_existsUnique
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers)
    (s : ∀ i, F.obj (op (V i)))
    (hs : ∀ (i j : Fin n) (W : affineEtaleSite X) (a : W ⟶ V i) (b : W ⟶ V j),
      a ≫ f i = b ≫ f j → F.map a.op (s i) = F.map b.op (s j)) :
    ∃! t : F.obj (op U), ∀ i, F.map (f i).op t = s i := by
  classical
  letI (i : Fin n) := (f i).hom.left.left.appTop.hom.toAlgebra
  let D := affineEtaleSite.finiteFamily V f
  let M := F.obj (op U)
  have bij {W Y : affineEtaleSite X} (g : W ⟶ Y) :
      Function.Bijective (tensorToSections F g) := by
    letI : IsIso (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F g.op) := hF g.op
    exact (asIso (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F g.op)).toLinearEquiv.bijective
  letI (i : Fin n) : IsIso
      (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F (f i).op) := hF (f i).op
  let e (i : Fin n) :=
    (asIso (PresheafOfModules.BaseChange.map (commStructurePresheaf X) F (f i).op)).toLinearEquiv
  let x (i : Fin n) := (e i).symm (s i)
  have hx (i : Fin n) : tensorToSections F (f i) (x i) = s i :=
    (e i).apply_symm_apply (s i)
  have hdiff : D.cechDifference M x = 0 := by
    ext i j
    let C := overlapCone (f i) (f j)
    apply (bij (C.fst ≫ f i)).injective
    change tensorToSections F (C.fst ≫ f i) (D.cechDifference M x i j) =
      tensorToSections F (C.fst ≫ f i) 0
    erw [map_zero, cechDifference_toSections, hx i, hx j]
    exact sub_eq_zero.mpr (hs i j C.pt C.fst C.snd C.condition)
  obtain ⟨m, hm, hu⟩ := affineEtaleSite.finiteFamily_moduleCech_existsUnique
    V f (fun i ↦ chartMap_etale (f i)) hc M x hdiff
  refine ⟨m, ?_, ?_⟩
  · intro i
    have h := congrArg (fun y ↦ tensorToSections F (f i) (y i)) hm
    change tensorToSections F (f i) ((1 : Γ((V i).obj.left.left, ⊤)) ⊗ₜ[_] m) =
      tensorToSections F (f i) (x i) at h
    erw [tensorToSections_tmul, one_smul, hx i] at h
    exact h
  · intro t ht
    apply hu
    funext i
    apply (bij (f i)).injective
    erw [AffineFamilyOver.cechAugmentation_apply, tensorToSections_tmul, one_smul, ht i, hx i]

theorem finiteFamily_isSheafFor
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)
    {U : affineEtaleSite X} {n : ℕ}
    (V : Fin n → affineEtaleSite X) (f : ∀ i, V i ⟶ U)
    (hc : (affineEtaleSite.finiteFamily V f).Covers) :
    Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows V f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact finiteFamily_existsUnique F hF V f hc x (fun i j W a b hab ↦ hx i j W a b hab)

theorem isSeparatedFor_cover
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    Presieve.IsSeparatedFor (F.presheaf ⋙ forget AddCommGrpCat) R.arrows := by
  obtain ⟨n, V, f, hc, hf⟩ := finite_refinement hR
  have h := (finiteFamily_isSheafFor F hF V f hc).isSeparatedFor
  have hle : Presieve.ofArrows V f ≤ R.arrows := by
    rintro W a ⟨i⟩
    exact hf i
  intro x t₁ t₂ ht₁ ht₂
  exact h _ _ _ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hle x t₂ ht₂)

theorem isSheafFor_cover
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F)
    {U : affineEtaleSite X} {R : Sieve U} (hR : R ∈ affineEtaleTopology X U) :
    Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat) R.arrows := by
  obtain ⟨n, V, f, hc, hf⟩ := finite_refinement hR
  let T := Sieve.generate (Presieve.ofArrows V f)
  have hT : Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat) T.arrows :=
    (Presieve.isSheafFor_iff_generate _).mp (finiteFamily_isSheafFor F hF V f hc)
  have hle : T.arrows ≤ R.arrows := by
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W a ⟨i⟩
    exact hf i
  apply Presieve.isSheafFor_subsieve_aux _ hle hT
  intro W a ha
  exact isSeparatedFor_cover F hF ((affineEtaleTopology X).pullback_stable a
    (affineEtaleSite.finiteFamily_mem_topology V f
      (fun i ↦ chartMap_etale (f i)) hc))

/-- A module presheaf on the actual affine étale site which commutes with
base change is a sheaf. No quasi-coherent comparison equivalence is used. -/
theorem isSheaf_of_baseChangeCompatible
    (hF : PresheafOfModules.BaseChange.compatible (commStructurePresheaf X) F) :
    Presheaf.IsSheaf (affineEtaleTopology X) F.presheaf := by
  apply addGrp_isSheaf_of_elements
  intro U R hR
  exact isSheafFor_cover F hF hR

end CoefficientDescent

/-- On the affine étale site a constant-index pointwise free module presheaf
is a sheaf. This uses finite affine refinements and module descent, not any
base-change condition on a target sheaf. -/
theorem freeConst_isSheaf (I : Type u) :
    Presheaf.IsSheaf (affineEtaleTopology X)
      (PresheafOfModules.BaseChange.freeConst (commStructurePresheaf X) I).presheaf := by
  exact CoefficientDescent.isSheaf_of_baseChangeCompatible _
    (freeConst_baseChangeCompatible (commStructurePresheaf X) I)

/-- The canonical pointwise free sheaf, restricted to the actual affine slice. -/
def sliceFreeSheaf (U : affineEtaleSite X) (I : Type u) :
    SheafOfModules.{u} ((affineStructureSheaf X).over U) :=
  (asSheaf (PresheafOfModules.BaseChange.freeConst (commStructurePresheaf X) I)
    (freeConst_isSheaf I)).over U

/-- Both directions are the already explicit standard-basis maps. -/
def sliceFreeIso (U : affineEtaleSite X) (I : Type u) :
    SheafOfModules.free (R := (affineStructureSheaf X).over U) I ≅
      sliceFreeSheaf U I :=
  pointwiseFreeIso _ I (sliceFreeSheaf U I).isSheaf

/-- Coordinates of sections on a genuine object of the affine slice. No
isomorphism, target sheaf, or target base-change witness is supplied by a caller. -/
def coordinates (U : affineEtaleSite X) (I : Type u) (V : (Over U)ᵒᵖ) :
    (SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val.obj V ≅
      (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj I :=
  (SheafOfModules.evaluation _ V).mapIso (sliceFreeIso U I)

@[simp]
theorem coordinates_basis (U : affineEtaleSite X) (I : Type u)
    (V : (Over U)ᵒᵖ) (i : I) :
    (coordinates U I V).hom
        ((SheafOfModules.freeSection (R := (affineStructureSheaf X).over U) i).val V) =
      ModuleCat.freeMk i := by
  exact congrArg (fun t ↦ t.val V)
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection
      (pointwiseFreeBasisSection _ I (sliceFreeSheaf U I).isSheaf) i)

/-- The inverse coordinates are the specified standard-basis map. -/
theorem coordinates_inv (U : affineEtaleSite X) (I : Type u)
    (V : (Over U)ᵒᵖ) :
    (coordinates U I V).inv =
      SheafOfModules.LocalPresentation.freeSectionBasisMap
        (R := (affineStructureSheaf X).over U) I V := rfl

/-- Along an affine refinement the coordinate restriction is the pointwise
free-presheaf restriction, i.e. coefficientwise restriction with fixed indices. -/
theorem coordinates_restriction (U : affineEtaleSite X) (I : Type u)
    {V W : (Over U)ᵒᵖ} (f : V ⟶ W)
    (m : (SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val.obj V) :
    (coordinates U I W).hom
        ((SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val.map f m) =
      (sliceFreeSheaf U I).val.map f ((coordinates U I V).hom m) := by
  exact PresheafOfModules.naturality_apply (sliceFreeIso U I).hom.val f m

/-- In particular, restriction applies the actual ring map to each coefficient
and preserves the standard basis index. -/
theorem coordinates_restriction_smul_basis (U : affineEtaleSite X) (I : Type u)
    {V W : (Over U)ᵒᵖ} (f : V ⟶ W)
    (r : ((affineStructureSheaf X).over U).obj.obj V) (i : I) :
    (coordinates U I W).hom
      ((SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val.map f
        (r • (show (SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val.obj V from
          (SheafOfModules.freeSection (R := (affineStructureSheaf X).over U) i).val V))) =
      (((affineStructureSheaf X).over U).obj.map f) r • ModuleCat.freeMk i := by
  rw [coordinates_restriction]
  have hm : (coordinates U I V).hom
      (r • (show (SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val.obj V from
        (SheafOfModules.freeSection (R := (affineStructureSheaf X).over U) i).val V)) =
      r • ModuleCat.freeMk i := by
    rw [map_smul, coordinates_basis]
  rw [hm, PresheafOfModules.map_smul]
  congr 1
  exact ModuleCat.freeDesc_apply _ i

/-- The matrix of any actual free-sheaf arrow in the specified coordinates. -/
def matrix (U : affineEtaleSite X) {I K : Type u}
    (a : SheafOfModules.free (R := (affineStructureSheaf X).over U) I ⟶
      SheafOfModules.free (R := (affineStructureSheaf X).over U) K)
    (V : (Over U)ᵒᵖ) :
    (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj I ⟶
      (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj K :=
  (coordinates U I V).inv ≫ a.val.app V ≫ (coordinates U K V).hom

/-- Each matrix column is the coordinate vector of the image of that basis section. -/
theorem matrix_basis (U : affineEtaleSite X) {I K : Type u}
    (a : SheafOfModules.free (R := (affineStructureSheaf X).over U) I ⟶
      SheafOfModules.free (R := (affineStructureSheaf X).over U) K)
    (V : (Over U)ᵒᵖ) (i : I) :
    matrix U a V (ModuleCat.freeMk i) =
      (coordinates U K V).hom
        (a.val.app V ((SheafOfModules.freeSection (R := (affineStructureSheaf X).over U) i).val V)) := by
  change (coordinates U K V).hom (a.val.app V ((coordinates U I V).inv _)) = _
  rw [coordinates_inv]
  exact congrArg (fun m ↦ (coordinates U K V).hom (a.val.app V m))
    (SheafOfModules.LocalPresentation.freeSectionBasisMap_basis
      (R := (affineStructureSheaf X).over U) I V i)

/-- Transport of the evaluated arrow, for arbitrary section vectors. -/
theorem matrix_apply_coordinates (U : affineEtaleSite X) {I K : Type u}
    (a : SheafOfModules.free (R := (affineStructureSheaf X).over U) I ⟶
      SheafOfModules.free (R := (affineStructureSheaf X).over U) K)
    (V : (Over U)ᵒᵖ)
    (m : (SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val.obj V) :
    matrix U a V ((coordinates U I V).hom m) =
      (coordinates U K V).hom (a.val.app V m) := by
  change (coordinates U K V).hom
    (a.val.app V ((coordinates U I V).inv ((coordinates U I V).hom m))) = _
  have h := CategoryTheory.congr_fun (coordinates U I V).hom_inv_id m
  change (coordinates U I V).inv ((coordinates U I V).hom m) = m at h
  rw [h]

/-- Matrix columns restrict coefficientwise along every affine refinement. -/
theorem matrix_restriction_basis (U : affineEtaleSite X) {I K : Type u}
    (a : SheafOfModules.free (R := (affineStructureSheaf X).over U) I ⟶
      SheafOfModules.free (R := (affineStructureSheaf X).over U) K)
    {V W : (Over U)ᵒᵖ} (f : V ⟶ W) (i : I) :
    (sliceFreeSheaf U K).val.map f (matrix U a V (ModuleCat.freeMk i)) =
      matrix U a W (ModuleCat.freeMk i) := by
  rw [matrix_basis, matrix_basis, ← coordinates_restriction]
  congr 1
  have h := PresheafOfModules.naturality_apply a.val f
    ((SheafOfModules.freeSection (R := (affineStructureSheaf X).over U) i).val V)
  change (SheafOfModules.free (R := (affineStructureSheaf X).over U) K).val.map f
      (a.val.app V _) = a.val.app W _
  exact h.symm.trans (congrArg (a.val.app W)
    (PresheafOfModules.sections_property (SheafOfModules.freeSection i) f))

namespace SliceCoefficientDescent
open CategoryTheory.Limits
open scoped TensorProduct

variable (B : affineEtaleSite X)

abbrev coefficients : (Over B)ᵒᵖ ⥤ CommRingCat.{u} :=
  (Over.forget B).op ⋙ commStructurePresheaf X

abbrev finiteFamily {Y : Over B} {n : ℕ}
    (V : Fin n → Over B) (f : ∀ i, V i ⟶ Y) :=
  affineEtaleSite.finiteFamily (fun i ↦ (V i).left) (fun i ↦ (f i).left)

theorem chartMap_etale {V Y : Over B} (f : V ⟶ Y) :
    AlgebraicGeometry.Etale f.left.hom.left.left :=
  CoefficientDescent.chartMap_etale f.left

theorem finite_refinement {Y : Over B} {T : Sieve Y}
    (hT : T ∈ (affineEtaleTopology X).over B Y) :
    ∃ (n : ℕ) (V : Fin n → Over B) (f : ∀ i, V i ⟶ Y),
      (finiteFamily B V f).Covers ∧ ∀ i, T (f i) := by
  obtain ⟨n, V, f, hc, hf⟩ := CoefficientDescent.finite_refinement
    ((GrothendieckTopology.mem_over_iff (affineEtaleTopology X) T).mp hT)
  refine ⟨n, (fun i ↦ Over.mk (f i ≫ Y.hom)),
    (fun i ↦ Over.homMk (f i)), hc, ?_⟩
  intro i
  exact (Sieve.overEquiv_iff T (f i)).mp (hf i)

theorem finiteFamily_mem_topology {Y : Over B} {n : ℕ}
    (V : Fin n → Over B) (f : ∀ i, V i ⟶ Y)
    (hc : (finiteFamily B V f).Covers) :
    Sieve.generate (Presieve.ofArrows V f) ∈ (affineEtaleTopology X).over B Y := by
  rw [GrothendieckTopology.mem_over_iff]
  change Sieve.overEquiv Y (Sieve.ofArrows V f) ∈ affineEtaleTopology X Y.left
  rw [Sieve.overEquiv_ofArrows]
  exact affineEtaleSite.finiteFamily_mem_topology _ _
    (fun i ↦ chartMap_etale B (f i)) hc

def overlapCone {V W Y : Over B} (f : V ⟶ Y) (g : W ⟶ Y) :
    PullbackCone f g := by
  let C := CoefficientDescent.overlapCone f.left g.left
  let Z : Over B := Over.mk (C.fst ≫ V.hom)
  let a : Z ⟶ V := Over.homMk C.fst
  let b : Z ⟶ W := Over.homMk C.snd (by
    dsimp [Z]
    rw [← Over.w f, ← Over.w g, ← Category.assoc, ← Category.assoc, C.condition])
  exact PullbackCone.mk a b (by ext : 1; exact C.condition)

variable (F : PresheafOfModules.{u} (ringPresheafOfComm (coefficients B)))

/-- On an empty affine chart the coefficient ring is the zero ring, so every
module of sections is zero; base-change compatibility is not needed. -/
theorem sections_subsingleton_of_empty (U : Over B) [IsEmpty U.left.obj.left.left] :
    Subsingleton (F.obj (op U)) :=
  Module.subsingleton Γ(U.left.obj.left.left, ⊤) (F.obj (op U))

/-- Restriction with its target expressed as the original additive group of
sections, independently of the scalar-restriction module structure. -/
abbrev restrictSections {V U : Over B} (f : V ⟶ U) :
    F.obj (op U) →+ F.obj (op V) :=
  (F.map f.op).hom.toAddMonoidHom

theorem restrictSections_smul {V U : Over B} (f : V ⟶ U)
    (r : Γ(U.left.obj.left.left, ⊤)) (m : F.obj (op U)) :
    restrictSections B F f (r • m) = f.left.hom.left.left.appTop r • restrictSections B F f m :=
  F.map_smul f.op r m

/-- The canonical base-change map in the ordinary tensor coordinates of the
actual global-sections rings. -/
abbrev tensorToSections {V U : Over B} (f : V ⟶ U) :
    letI := f.left.hom.left.left.appTop.hom.toAlgebra
    Γ(V.left.obj.left.left, ⊤) ⊗[Γ(U.left.obj.left.left, ⊤)] F.obj (op U) →+ F.obj (op V) :=
  (PresheafOfModules.BaseChange.map (coefficients B) F f.op).hom.toAddMonoidHom

@[simp]
theorem tensorToSections_tmul {V U : Over B} (f : V ⟶ U)
    (r : Γ(V.left.obj.left.left, ⊤)) (m : F.obj (op U)) :
    letI := f.left.hom.left.left.appTop.hom.toAlgebra
    tensorToSections B F f (r ⊗ₜ[Γ(U.left.obj.left.left, ⊤)] m) = r • (F.map f.op m : F.obj (op V)) :=
  PresheafOfModules.BaseChange.map_tmul (coefficients B) F f.op r m

/-- Naturality of the canonical tensor comparison, including both coefficients
and sections. -/
theorem tensorToSections_restrict_tmul {W V U : Over B}
    (f : V ⟶ U) (g : W ⟶ V) (r : Γ(V.left.obj.left.left, ⊤)) (m : F.obj (op U)) :
    letI := f.left.hom.left.left.appTop.hom.toAlgebra
    letI := (g ≫ f).left.hom.left.left.appTop.hom.toAlgebra
    F.map g.op (tensorToSections B F f (r ⊗ₜ[Γ(U.left.obj.left.left, ⊤)] m)) =
      tensorToSections B F (g ≫ f) (g.left.hom.left.left.appTop r ⊗ₜ[Γ(U.left.obj.left.left, ⊤)] m) := by
  letI := f.left.hom.left.left.appTop.hom.toAlgebra
  letI := (g ≫ f).left.hom.left.left.appTop.hom.toAlgebra
  rw [tensorToSections_tmul, tensorToSections_tmul, F.map_smul]
  congr 1
  exact (F.map_comp_apply f.op g.op m).symm

-- Reducing the geometric overlap and both coefficient-ring views is expensive.
set_option maxHeartbeats 3200000 in
/-- The coefficient Čech differential becomes the difference of the two
presheaf restrictions on the actual overlaps. -/
theorem cechDifference_toSections {U : Over B} {n : ℕ}
    (V : Fin n → Over B) (f : ∀ i, V i ⟶ U) :
    letI (i : Fin n) := (f i).left.hom.left.left.appTop.hom.toAlgebra
    ∀ (x : ∀ i, Γ((V i).left.obj.left.left, ⊤) ⊗[Γ(U.left.obj.left.left, ⊤)] F.obj (op U))
      (i j : Fin n),
    tensorToSections B F ((overlapCone B (f i) (f j)).fst ≫ f i)
      ((finiteFamily B V f).cechDifference (F.obj (op U)) x i j) =
      restrictSections B F (overlapCone B (f i) (f j)).fst (tensorToSections B F (f i) (x i)) -
        restrictSections B F (overlapCone B (f i) (f j)).snd (tensorToSections B F (f j) (x j)) := by
  letI (i : Fin n) := (f i).left.hom.left.left.appTop.hom.toAlgebra
  intro x i j
  let D := finiteFamily B V f
  let M := F.obj (op U)
  let C := overlapCone B (f i) (f j)
  letI := (C.fst ≫ f i).left.hom.left.left.appTop.hom.toAlgebra
  have h (y : (∀ i, Γ((V i).left.obj.left.left, ⊤)) ⊗[Γ(U.left.obj.left.left, ⊤)] M) :
      tensorToSections B F (C.fst ≫ f i) (D.cechDifference M (D.cechZeroEquiv M y) i j) =
        restrictSections B F C.fst (tensorToSections B F (f i) (D.cechZeroEquiv M y i)) -
          restrictSections B F C.snd (tensorToSections B F (f j) (D.cechZeroEquiv M y j)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, Pi.zero_apply, sub_zero]
    | tmul a m =>
      erw [D.cechDifference_tmul]
      change tensorToSections B F (C.fst ≫ f i)
          ((C.fst.left.hom.left.left.appTop (a i) - C.snd.left.hom.left.left.appTop (a j)) ⊗ₜ[_] m) =
        restrictSections B F C.fst (tensorToSections B F (f i) (a i ⊗ₜ[_] m)) -
          restrictSections B F C.snd (tensorToSections B F (f j) (a j ⊗ₜ[_] m))
      erw [TensorProduct.sub_tmul, map_sub, tensorToSections_tmul, tensorToSections_tmul,
        tensorToSections_tmul, tensorToSections_tmul, restrictSections_smul, restrictSections_smul]
      congr 1
      · exact congrArg (fun z ↦ C.fst.left.hom.left.left.appTop (a i) • z)
          (F.map_comp_apply (f i).op C.fst.op m)
      · apply congrArg (fun z ↦ C.snd.left.hom.left.left.appTop (a j) • z)
        exact (F.congr_map_apply (congrArg Quiver.Hom.op C.condition) m).trans
          (F.map_comp_apply (f j).op C.snd.op m)
    | add y z hy hz =>
      simp only [map_add, Pi.add_apply] at *
      exact (congrArg₂ (· + ·) hy hz).trans (sub_add_sub_comm _ _ _ _)
  have hh := h ((D.cechZeroEquiv M).symm x)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh

set_option maxHeartbeats 3200000 in
/-- Base-change compatibility gives unique gluing for every finite jointly
surjective affine étale family, including the empty family over an empty chart. -/
theorem finiteFamily_existsUnique
    (hF : PresheafOfModules.BaseChange.compatible (coefficients B) F)
    {U : Over B} {n : ℕ}
    (V : Fin n → Over B) (f : ∀ i, V i ⟶ U)
    (hc : (finiteFamily B V f).Covers)
    (s : ∀ i, F.obj (op (V i)))
    (hs : ∀ (i j : Fin n) (W : Over B) (a : W ⟶ V i) (b : W ⟶ V j),
      a ≫ f i = b ≫ f j → F.map a.op (s i) = F.map b.op (s j)) :
    ∃! t : F.obj (op U), ∀ i, F.map (f i).op t = s i := by
  classical
  letI (i : Fin n) := (f i).left.hom.left.left.appTop.hom.toAlgebra
  let D := finiteFamily B V f
  let M := F.obj (op U)
  have bij {W Y : Over B} (g : W ⟶ Y) :
      Function.Bijective (tensorToSections B F g) := by
    letI : IsIso (PresheafOfModules.BaseChange.map (coefficients B) F g.op) := hF g.op
    exact (asIso (PresheafOfModules.BaseChange.map (coefficients B) F g.op)).toLinearEquiv.bijective
  letI (i : Fin n) : IsIso
      (PresheafOfModules.BaseChange.map (coefficients B) F (f i).op) := hF (f i).op
  let e (i : Fin n) :=
    (asIso (PresheafOfModules.BaseChange.map (coefficients B) F (f i).op)).toLinearEquiv
  let x (i : Fin n) := (e i).symm (s i)
  have hx (i : Fin n) : tensorToSections B F (f i) (x i) = s i :=
    (e i).apply_symm_apply (s i)
  have hdiff : D.cechDifference M x = 0 := by
    ext i j
    let C := overlapCone B (f i) (f j)
    apply (bij (C.fst ≫ f i)).injective
    change tensorToSections B F (C.fst ≫ f i) (D.cechDifference M x i j) =
      tensorToSections B F (C.fst ≫ f i) 0
    erw [map_zero, cechDifference_toSections, hx i, hx j]
    exact sub_eq_zero.mpr (hs i j C.pt C.fst C.snd C.condition)
  obtain ⟨m, hm, hu⟩ := affineEtaleSite.finiteFamily_moduleCech_existsUnique
    (fun i ↦ (V i).left) (fun i ↦ (f i).left) (fun i ↦ chartMap_etale B (f i)) hc M x hdiff
  refine ⟨m, ?_, ?_⟩
  · intro i
    have h := congrArg (fun y ↦ tensorToSections B F (f i) (y i)) hm
    change tensorToSections B F (f i) ((1 : Γ((V i).left.obj.left.left, ⊤)) ⊗ₜ[_] m) =
      tensorToSections B F (f i) (x i) at h
    erw [tensorToSections_tmul, one_smul, hx i] at h
    exact h
  · intro t ht
    apply hu
    funext i
    apply (bij (f i)).injective
    erw [AffineFamilyOver.cechAugmentation_apply, tensorToSections_tmul, one_smul, ht i, hx i]

theorem finiteFamily_isSheafFor
    (hF : PresheafOfModules.BaseChange.compatible (coefficients B) F)
    {U : Over B} {n : ℕ}
    (V : Fin n → Over B) (f : ∀ i, V i ⟶ U)
    (hc : (finiteFamily B V f).Covers) :
    Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat)
      (Presieve.ofArrows V f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  exact finiteFamily_existsUnique B F hF V f hc x (fun i j W a b hab ↦ hx i j W a b hab)

theorem isSeparatedFor_cover
    (hF : PresheafOfModules.BaseChange.compatible (coefficients B) F)
    {U : Over B} {R : Sieve U} (hR : R ∈ (affineEtaleTopology X).over B U) :
    Presieve.IsSeparatedFor (F.presheaf ⋙ forget AddCommGrpCat) R.arrows := by
  obtain ⟨n, V, f, hc, hf⟩ := finite_refinement B hR
  have h := (finiteFamily_isSheafFor B F hF V f hc).isSeparatedFor
  have hle : Presieve.ofArrows V f ≤ R.arrows := by
    rintro W a ⟨i⟩
    exact hf i
  intro x t₁ t₂ ht₁ ht₂
  exact h _ _ _ (Presieve.isAmalgamation_restrict hle x t₁ ht₁)
    (Presieve.isAmalgamation_restrict hle x t₂ ht₂)

theorem isSheafFor_cover
    (hF : PresheafOfModules.BaseChange.compatible (coefficients B) F)
    {U : Over B} {R : Sieve U} (hR : R ∈ (affineEtaleTopology X).over B U) :
    Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat) R.arrows := by
  obtain ⟨n, V, f, hc, hf⟩ := finite_refinement B hR
  let T := Sieve.generate (Presieve.ofArrows V f)
  have hT : Presieve.IsSheafFor (F.presheaf ⋙ forget AddCommGrpCat) T.arrows :=
    (Presieve.isSheafFor_iff_generate _).mp (finiteFamily_isSheafFor B F hF V f hc)
  have hle : T.arrows ≤ R.arrows := by
    apply (Sieve.generate_le_iff _ _).mpr
    rintro W a ⟨i⟩
    exact hf i
  apply Presieve.isSheafFor_subsieve_aux _ hle hT
  intro W a ha
  exact isSeparatedFor_cover B F hF (((affineEtaleTopology X).over B).pullback_stable a
    (finiteFamily_mem_topology B V f hc))

/-- A module presheaf on the actual affine étale site which commutes with
base change is a sheaf. No quasi-coherent comparison equivalence is used. -/
theorem isSheaf_of_baseChangeCompatible
    (hF : PresheafOfModules.BaseChange.compatible (coefficients B) F) :
    Presheaf.IsSheaf ((affineEtaleTopology X).over B) F.presheaf := by
  apply addGrp_isSheaf_of_elements
  intro U R hR
  exact isSheafFor_cover B F hF hR

end SliceCoefficientDescent

section EvaluatedPresentation

open SheafOfModules.LocalPresentation

variable (U : affineEtaleSite X)
    {M : SheafOfModules.{u} ((affineStructureSheaf X).over U)} (P : M.Presentation)

/-- Commutative coefficients on the actual affine slice. -/
abbrev presentationSliceCoefficients : (Over U)ᵒᵖ ⥤ CommRingCat.{u} :=
  (Over.forget U).op ⋙ commStructurePresheaf X

/-- Forget only the sheaf proof from the explicit standard-basis isomorphism. -/
def presentationFreePresheafIso (I : Type u) :
    (SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val ≅
      PresheafOfModules.BaseChange.freeConst (presentationSliceCoefficients U) I :=
  (SheafOfModules.forget _).mapIso (sliceFreeIso U I)

/-- The relation arrow transported as a morphism of pointwise free presheaves.
Both coordinate maps are the explicit standard-basis maps. -/
def presentationPresheafMatrix :
    PresheafOfModules.BaseChange.freeConst (presentationSliceCoefficients U) P.relations.I ⟶
      PresheafOfModules.BaseChange.freeConst (presentationSliceCoefficients U) P.generators.I :=
  (presentationFreePresheafIso U P.relations.I).inv ≫
    (presentationDiagram P).differential.val ≫ (presentationFreePresheafIso U P.generators.I).hom

/-- The quotient projection in the same pointwise coordinates. -/
def presentationPresheafProjection :
    PresheafOfModules.BaseChange.freeConst (presentationSliceCoefficients U) P.generators.I ⟶
      presentationPresheafCokernel P :=
  (presentationFreePresheafIso U P.generators.I).inv ≫
    cokernel.π (presentationDiagram P).differential.val

@[reassoc (attr := simp)]
theorem presentationPresheafMatrix_projection :
    presentationPresheafMatrix U P ≫ presentationPresheafProjection U P = 0 := by
  change ((presentationFreePresheafIso U P.relations.I).inv ≫
    (presentationDiagram P).differential.val ≫
      (presentationFreePresheafIso U P.generators.I).hom) ≫
      ((presentationFreePresheafIso U P.generators.I).inv ≫
        cokernel.π (presentationDiagram P).differential.val) = 0
  simp only [Category.assoc, Iso.hom_inv_id_assoc, cokernel.condition, comp_zero]

/-- This is a presheaf cokernel, transported along the two basis isomorphisms;
no preservation of a sheaf cokernel by evaluation is asserted. -/
def presentationPresheafMatrixIsColimit :
    IsColimit (CokernelCofork.ofπ (presentationPresheafProjection U P)
      (presentationPresheafMatrix_projection U P)) := by
  refine IsCokernel.ofIso (f := (presentationDiagram P).differential.val)
    (cokernelIsCokernel _) _
    (presentationFreePresheafIso U P.relations.I)
    (presentationFreePresheafIso U P.generators.I)
    (Iso.refl _) ?_ ?_
  · change (presentationFreePresheafIso U P.relations.I).hom ≫
        ((presentationFreePresheafIso U P.relations.I).inv ≫
          (presentationDiagram P).differential.val ≫
            (presentationFreePresheafIso U P.generators.I).hom) = _
    simp only [Iso.hom_inv_id_assoc]
  · change (presentationFreePresheafIso U P.generators.I).hom ≫
        ((presentationFreePresheafIso U P.generators.I).inv ≫
          cokernel.π (presentationDiagram P).differential.val) = _
    simp only [Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id]
    rfl

/-- The explicit quotient has its own tensor comparison isomorphism, before
knowing it is a sheaf. Its inverse descends `eᵢ ↦ 1 ⊗ eᵢ` through the relations. -/
def presentationPresheafBaseChangeIso {V W : (Over U)ᵒᵖ} (f : V ⟶ W) :
    (PresheafOfModules.BaseChange.functor (presentationSliceCoefficients U) f).obj
        (presentationPresheafCokernel P) ≅
      (presentationPresheafCokernel P).obj W :=
  PresheafOfModules.BaseChange.presentedBaseChangeIso
    (presentationSliceCoefficients U) (presentationPresheafMatrix U P)
    (presentationPresheafProjection U P) (presentationPresheafMatrix_projection U P)
    (presentationPresheafMatrixIsColimit U P) f

@[simp]
theorem presentationPresheafMatrix_app (V : (Over U)ᵒᵖ) :
    (presentationPresheafMatrix U P).app V =
      matrix U (presentationDiagram P).differential V := rfl

/-- The quotient comparison inverse has a specified value on every generator. -/
@[simp]
theorem presentationPresheafBaseChangeIso_inv_generator
    {V W : (Over U)ᵒᵖ} (f : V ⟶ W) (i : P.generators.I) :
    (presentationPresheafBaseChangeIso U P f).inv
        ((presentationPresheafProjection U P).app W (ModuleCat.freeMk i)) =
      (1 : (presentationSliceCoefficients U).obj W) ⊗ₜ[
        (presentationSliceCoefficients U).obj V,
        ((presentationSliceCoefficients U).map f).hom]
          ((presentationPresheafProjection U P).app V (ModuleCat.freeMk i)) :=
  PresheafOfModules.BaseChange.presentedBaseChangeInv_generator
    (presentationSliceCoefficients U) (presentationPresheafMatrix U P)
    (presentationPresheafProjection U P) (presentationPresheafMatrix_projection U P)
    (presentationPresheafMatrixIsColimit U P) f i

/-- Compatibility is proved for the quotient, without assuming compatibility
for the target of the sheaf presentation. -/
theorem presentationPresheafCokernel_baseChangeCompatible :
    PresheafOfModules.BaseChange.compatible (presentationSliceCoefficients U)
      (presentationPresheafCokernel P) := by
  intro V W f
  exact (presentationPresheafBaseChangeIso U P f).isIso_hom

/-- The explicit pointwise quotient is a sheaf: its proved tensor comparisons
reduce gluing on the affine slice to finite faithfully-flat module Čech descent.
No base-change assumption on the target is used. -/
theorem presentationPresheafCokernel_isSheaf :
    Presheaf.IsSheaf ((affineEtaleTopology X).over U)
      (presentationPresheafCokernel P).presheaf := by
  exact SliceCoefficientDescent.isSheaf_of_baseChangeCompatible U _
    (presentationPresheafCokernel_baseChangeCompatible U P)

/-- Evaluation of the actual presentation, with the affine quotient descent
obligation isolated in the preceding named proposition. -/
def evaluatedPresentationIsColimit (V : (Over U)ᵒᵖ) :
    IsColimit (constantFreeSheafCofork (presentationDiagram P) V) :=
  presentationEvaluationIsColimit P (presentationPresheafCokernel_isSheaf U P) V

theorem presentation_baseChange_map_one_tmul
    {V W : (Over U)ᵒᵖ} (f : V ⟶ W)
    (m : M.val.obj V) :
    PresheafOfModules.BaseChange.map (presentationSliceCoefficients U) M.val f
      ((1 : (presentationSliceCoefficients U).obj W) ⊗ₜ[
        (presentationSliceCoefficients U).obj V,
        ((presentationSliceCoefficients U).map f).hom] m) = M.val.map f m :=
  PresheafOfModules.BaseChange.map_one_tmul (presentationSliceCoefficients U)
    M.val f m

theorem presentation_baseChangeCompatible (P : M.Presentation) :
    PresheafOfModules.BaseChange.compatible (presentationSliceCoefficients U) M.val := by
  intro V W f
  let hQ := presentationPresheafCokernel_isSheaf U P
  let Q : SheafOfModules ((affineStructureSheaf X).over U) :=
    ⟨presentationPresheafCokernel P, hQ⟩
  let e := SheafOfModules.LocalPresentation.presentationQuotientIso P hQ
  let a : Q.val ⟶ M.val :=
    (SheafOfModules.forget ((affineStructureSheaf X).over U)).map e.hom
  letI : IsIso (PresheafOfModules.BaseChange.map
      (presentationSliceCoefficients U) Q.val f) := by
    exact presentationPresheafCokernel_baseChangeCompatible U P f
  letI : IsIso ((PresheafOfModules.BaseChange.functor
      (presentationSliceCoefficients U) f).map a) := by infer_instance
  letI : IsIso ((PresheafOfModules.BaseChange.evaluation
      (presentationSliceCoefficients U) W).map a) := by infer_instance
  have hnat := PresheafOfModules.BaseChange.map_naturality
    (presentationSliceCoefficients U) a f
  haveI : IsIso ((PresheafOfModules.BaseChange.functor
      (presentationSliceCoefficients U) f).map a ≫
      PresheafOfModules.BaseChange.map (presentationSliceCoefficients U) M.val f) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((PresheafOfModules.BaseChange.functor
      (presentationSliceCoefficients U) f).map a)
    (PresheafOfModules.BaseChange.map (presentationSliceCoefficients U) M.val f)

/-- In particular every affine evaluation supplies exactness and an epimorphic
augmentation; no local exactness hypothesis is required from the caller. -/
theorem evaluatedPresentation_exact_and_epi (V : (Over U)ᵒᵖ) :
    (constantFreeSheafComplex (presentationDiagram P) V).Exact ∧
      Epi (constantFreeSheafComplex (presentationDiagram P) V).g :=
  ⟨ShortComplex.exact_of_g_is_cokernel _ (evaluatedPresentationIsColimit U P V),
    epi_of_isColimit_cofork (evaluatedPresentationIsColimit U P V)⟩

/-- The augmentation in standard-basis coordinates. -/
def presentationAugmentation (V : (Over U)ᵒᵖ) :
    (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.generators.I ⟶ M.val.obj V :=
  (coordinates U P.generators.I V).inv ≫ P.generators.π.val.app V

/-- The augmentation square for every actual section vector. -/
theorem presentationAugmentation_coordinates (V : (Over U)ᵒᵖ)
    (m : (SheafOfModules.free (R := (affineStructureSheaf X).over U)
      P.generators.I).val.obj V) :
    presentationAugmentation U P V ((coordinates U P.generators.I V).hom m) =
      P.generators.π.val.app V m := by
  change P.generators.π.val.app V
    ((coordinates U P.generators.I V).inv ((coordinates U P.generators.I V).hom m)) = _
  exact congrArg (P.generators.π.val.app V)
    (CategoryTheory.congr_fun (coordinates U P.generators.I V).hom_inv_id m)

/-- Relations and augmentation in the actual affine section coordinates. -/
theorem presentationMatrix_comp_augmentation (V : (Over U)ᵒᵖ) :
    matrix U (presentationDiagram P).differential V ≫
      presentationAugmentation U P V = 0 := by
  have h : (presentationDiagram P).differential.val.app V ≫
      P.generators.π.val.app V = 0 :=
    congrArg (fun g ↦ g.val.app V) (presentationDiagram P).comp_zero
  change ((coordinates U P.relations.I V).inv ≫
      (presentationDiagram P).differential.val.app V ≫
      (coordinates U P.generators.I V).hom) ≫
    ((coordinates U P.generators.I V).inv ≫ P.generators.π.val.app V) = 0
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [h, comp_zero]

/-- The coordinate cofork uses exactly the matrix of the relation arrow and
exactly the evaluated augmentation. -/
def presentationCoordinateCofork (V : (Over U)ᵒᵖ) :
    CokernelCofork (matrix U (presentationDiagram P).differential V) :=
  CokernelCofork.ofπ (presentationAugmentation U P V)
    (presentationMatrix_comp_augmentation U P V)

/-- The genuine universal property transported through the explicit basis maps. -/
def presentationCoordinateIsColimit (V : (Over U)ᵒᵖ) :
    IsColimit (presentationCoordinateCofork U P V) := by
  refine IsCokernel.ofIso (f := (constantFreeSheafComplex (presentationDiagram P) V).f)
    (evaluatedPresentationIsColimit U P V) _
    (coordinates U P.relations.I V) (coordinates U P.generators.I V)
    (Iso.refl _) ?_ ?_
  · change (coordinates U P.relations.I V).hom ≫
      ((coordinates U P.relations.I V).inv ≫
        (presentationDiagram P).differential.val.app V ≫
        (coordinates U P.generators.I V).hom) =
      (presentationDiagram P).differential.val.app V ≫
        (coordinates U P.generators.I V).hom
    simp
  · change (coordinates U P.generators.I V).hom ≫
      ((coordinates U P.generators.I V).inv ≫ P.generators.π.val.app V) =
      P.generators.π.val.app V ≫ 𝟙 _
    simp

/-- The descended map out of the displayed coordinate cokernel. -/
def presentationCoordinateDesc (V : (Over U)ᵒᵖ)
    {N : ModuleCat Γ(V.unop.left.obj.left.left, ⊤)}
    (g : (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.generators.I ⟶ N)
    (hg : matrix U (presentationDiagram P).differential V ≫ g = 0) :
    M.val.obj V ⟶ N :=
  (presentationCoordinateIsColimit U P V).desc (CokernelCofork.ofπ g hg)

@[reassoc (attr := simp)]
theorem presentationCoordinateDesc_fac (V : (Over U)ᵒᵖ)
    {N : ModuleCat Γ(V.unop.left.obj.left.left, ⊤)}
    (g : (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.generators.I ⟶ N)
    (hg : matrix U (presentationDiagram P).differential V ≫ g = 0) :
    presentationAugmentation U P V ≫ presentationCoordinateDesc U P V g hg = g :=
  Cofork.IsColimit.π_desc (presentationCoordinateIsColimit U P V)

theorem presentationCoordinateDesc_unique (V : (Over U)ᵒᵖ)
    {N : ModuleCat Γ(V.unop.left.obj.left.left, ⊤)}
    (g : (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.generators.I ⟶ N)
    (hg : matrix U (presentationDiagram P).differential V ≫ g = 0)
    (m : M.val.obj V ⟶ N) (hm : presentationAugmentation U P V ≫ m = g) :
    m = presentationCoordinateDesc U P V g hg := by
  apply Cofork.IsColimit.hom_ext (presentationCoordinateIsColimit U P V)
  exact hm.trans (presentationCoordinateDesc_fac U P V g hg).symm

end EvaluatedPresentation

end AffineSectionCoordinates

section AffineFreeCoordinates

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The pointwise free sheaf on an affine étale slice. -/
def affinePointwiseFreeSheaf (U : affineEtaleSite X) (I : Type u) :
    SheafOfModules.{u} ((affineStructureSheaf X).over U) :=
  AffineSectionCoordinates.sliceFreeSheaf (X := X) U I

/-- The standard-basis isomorphism for the pointwise free sheaf on a slice. -/
def affinePointwiseFreeIso (U : affineEtaleSite X) (I : Type u) :
    SheafOfModules.free (R := (affineStructureSheaf X).over U) I ≅
      affinePointwiseFreeSheaf U I :=
  AffineSectionCoordinates.sliceFreeIso (X := X) U I

/-- Actual affine sections of a constant-index free sheaf, in standard coordinates. -/
def affineFreeSectionsCoordinates (U : affineEtaleSite X) (I : Type u)
    (V : (Over U)ᵒᵖ) :
    (SheafOfModules.free (R := (affineStructureSheaf X).over U) I).val.obj V ≅
      (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj I :=
  AffineSectionCoordinates.coordinates (X := X) U I V

@[simp]
theorem affineFreeSectionsCoordinates_basis (U : affineEtaleSite X) (I : Type u)
    (V : (Over U)ᵒᵖ) (i : I) :
    (affineFreeSectionsCoordinates U I V).hom
      ((SheafOfModules.freeSection (R := (affineStructureSheaf X).over U) i).val V) =
        ModuleCat.freeMk i :=
  AffineSectionCoordinates.coordinates_basis (X := X) U I V i

/-- Generator coordinates of an actual presentation on an affine étale slice. -/
def affinePresentationGenerators (U : affineEtaleSite X)
    {M : SheafOfModules.{u} ((affineStructureSheaf X).over U)} (P : M.Presentation)
    (V : (Over U)ᵒᵖ) :
    (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.generators.I ⟶ M.val.obj V :=
  presentationGeneratorsInCoordinates ((affineStructureSheaf X).over U) P
    (affinePointwiseFreeSheaf U P.generators.I).isSheaf V

/-- The actual relation matrix of a slice presentation in affine coordinates. -/
def affinePresentationRelations (U : affineEtaleSite X)
    {M : SheafOfModules.{u} ((affineStructureSheaf X).over U)} (P : M.Presentation)
    (V : (Over U)ᵒᵖ) :
    (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.relations.I ⟶
      (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.generators.I :=
  presentationRelationsInCoordinates ((affineStructureSheaf X).over U) P
    (affinePointwiseFreeSheaf U P.generators.I).isSheaf
    (affinePointwiseFreeSheaf U P.relations.I).isSheaf V

theorem affinePresentation_comp (U : affineEtaleSite X)
    {M : SheafOfModules.{u} ((affineStructureSheaf X).over U)} (P : M.Presentation)
    (V : (Over U)ᵒᵖ) :
    affinePresentationRelations U P V ≫ affinePresentationGenerators U P V = 0 :=
  presentationCoordinates_comp ((affineStructureSheaf X).over U) P
    (affinePointwiseFreeSheaf U P.generators.I).isSheaf
    (affinePointwiseFreeSheaf U P.relations.I).isSheaf V

theorem affinePresentationGenerators_restrict (U : affineEtaleSite X)
    {M : SheafOfModules.{u} ((affineStructureSheaf X).over U)} (P : M.Presentation)
    {V W : (Over U)ᵒᵖ} (f : V ⟶ W)
    (x : (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.generators.I) :
    M.val.map f (affinePresentationGenerators U P V x) =
      affinePresentationGenerators U P W
        ((affinePointwiseFreeSheaf U P.generators.I).val.map f x) :=
  presentationGeneratorsInCoordinates_restrict ((affineStructureSheaf X).over U) P
    (affinePointwiseFreeSheaf U P.generators.I).isSheaf f x

theorem affinePresentationRelations_restrict (U : affineEtaleSite X)
    {M : SheafOfModules.{u} ((affineStructureSheaf X).over U)} (P : M.Presentation)
    {V W : (Over U)ᵒᵖ} (f : V ⟶ W)
    (x : (ModuleCat.free Γ(V.unop.left.obj.left.left, ⊤)).obj P.relations.I) :
    (affinePointwiseFreeSheaf U P.generators.I).val.map f
        (affinePresentationRelations U P V x) =
      affinePresentationRelations U P W
        ((affinePointwiseFreeSheaf U P.relations.I).val.map f x) :=
  presentationRelationsInCoordinates_restrict ((affineStructureSheaf X).over U) P
    (affinePointwiseFreeSheaf U P.generators.I).isSheaf
    (affinePointwiseFreeSheaf U P.relations.I).isSheaf f x

/-- The displayed affine coordinate cofork is the actual evaluated presentation. -/
def affinePresentationCofork (U : affineEtaleSite X)
    {M : SheafOfModules.{u} ((affineStructureSheaf X).over U)} (P : M.Presentation)
    (V : (Over U)ᵒᵖ) :
    CokernelCofork (affinePresentationRelations U P V) :=
  CokernelCofork.ofπ (affinePresentationGenerators U P V)
    (affinePresentation_comp U P V)

/-- The affine coordinate cofork has the genuine `ModuleCat` cokernel property. -/
def affinePresentationIsColimit (U : affineEtaleSite X)
    {M : SheafOfModules.{u} ((affineStructureSheaf X).over U)} (P : M.Presentation)
    (V : (Over U)ᵒᵖ) : IsColimit (affinePresentationCofork U P V) := by
  exact AffineSectionCoordinates.presentationCoordinateIsColimit (X := X) U P V

end AffineFreeCoordinates

end NativeCriterion

end AlgebraicGeometry.AlgebraicSpace.AffineEtale
