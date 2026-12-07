module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ConstantCompletion
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExtendedCech
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.ExtendedCech

noncomputable section

universe u v w z q

namespace RingedSite.Hom.ModuleDerived.ConstantCompletion.Universe

/-- Sheafification in any coefficient universe containing the site universes.
The filtered-colimit certificate must be resized explicitly. -/
theorem hasSheafifyAddAt {D : Type u} [Category.{v} D]
    (T : GrothendieckTopology D) [UnivLE.{max u v, q}] :
    HasSheafify T AddCommGrpCat.{q} := by
  letI : PreservesFilteredColimitsOfSize.{max u v, max u v}
      (forget AddCommGrpCat.{q}) :=
    preservesFilteredColimitsOfSize_of_univLE.{q, q} _
  infer_instance

theorem hasSheafifyCommRingAt {D : Type u} [Category.{v} D]
    (T : GrothendieckTopology D) [UnivLE.{max u v, q}] :
    HasSheafify T CommRingCat.{q} := by
  letI : PreservesFilteredColimitsOfSize.{max u v, max u v}
      (forget CommRingCat.{q}) :=
    preservesFilteredColimitsOfSize_of_univLE.{q, q} _
  letI : HasColimitsOfSize.{max u v, max u v} CommRingCat.{q} :=
    hasColimitsOfSizeOfUnivLE.{q, q} _
  infer_instance

/-- The standard locally-bijective certificate at the natural site universe. -/
theorem locallyBijectiveAddAt {D : Type u} [Category.{v} D]
    (T : GrothendieckTopology D) :
    T.WEqualsLocallyBijective AddCommGrpCat.{max u v} := by
  infer_instance

theorem locallyBijectiveCommRingAt {D : Type u} [Category.{v} D]
    (T : GrothendieckTopology D) :
    T.WEqualsLocallyBijective CommRingCat.{max u v} := by
  infer_instance

/-- Local bijectivity can be checked in any coefficient universe containing
the site, by transporting to its canonical small model. -/
theorem locallyBijectiveCommRingAtOfUnivLE {D : Type u} [Category.{v} D]
    (T : GrothendieckTopology D) [UnivLE.{max u v, q}] :
    T.WEqualsLocallyBijective CommRingCat.{q} := by
  letI : Small.{q} D :=
    @Small.trans_univLE.{max u v, q, u} D (small_max.{v} D) inferInstance
  letI : LocallySmall.{q} D :=
    ⟨fun U V ↦ @Small.trans_univLE.{max u v, q, v} (U ⟶ V)
      (small_max.{u} (U ⟶ V)) inferInstance⟩
  letI : EssentiallySmall.{q} D := essentiallySmall_of_small_of_locallySmall D
  letI : ∀ V : Dᵒᵖ,
      HasLimitsOfShape (StructuredArrow V (equivSmallModel.{q} D).inverse.op)
        CommRingCat.{q} := fun _ ↦ HasLimitsOfShape.of_small _ _
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall T

theorem locallyBijectiveAddAtOfUnivLE {D : Type u} [Category.{v} D]
    (T : GrothendieckTopology D) [UnivLE.{max u v, q}] :
    T.WEqualsLocallyBijective AddCommGrpCat.{q} := by
  letI : Small.{q} D :=
    @Small.trans_univLE.{max u v, q, u} D (small_max.{v} D) inferInstance
  letI : LocallySmall.{q} D :=
    ⟨fun U V ↦ @Small.trans_univLE.{max u v, q, v} (U ⟶ V)
      (small_max.{u} (U ⟶ V)) inferInstance⟩
  letI : EssentiallySmall.{q} D := essentiallySmall_of_small_of_locallySmall D
  letI : ∀ V : Dᵒᵖ,
      HasLimitsOfShape (StructuredArrow V (equivSmallModel.{q} D).inverse.op)
        AddCommGrpCat.{q} := fun _ ↦ HasLimitsOfShape.of_small _ _
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall T

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w + 1} RingCat.{w + 1})]
variable [J.HasSheafCompose (forget₂ RingCat.{w + 1} AddCommGrpCat.{w + 1})]
variable [HasWeakSheafify J AddCommGrpCat.{w + 1}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w + 1}]
variable [HasWeakSheafify J CommRingCat.{w + 1}]
variable [J.WEqualsLocallyBijective CommRingCat.{w + 1}]
variable [J.HasSheafCompose (forget₂ CommRingCat.{q} RingCat.{q})]
variable [J.HasSheafCompose (forget₂ RingCat.{q} AddCommGrpCat.{q})]
variable [HasWeakSheafify J AddCommGrpCat.{q}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{q}]
variable [HasWeakSheafify J CommRingCat.{q}]
variable [J.WEqualsLocallyBijective CommRingCat.{q}]
variable {O O' : Sheaf J CommRingCat.{w}}

/-! The coefficient lift used below is the canonical `ULift` lift owned by
`CoefficientLift`; no equality of universe levels is assumed. -/

abbrev liftedRing (O : Sheaf J CommRingCat.{w}) :
    Sheaf J CommRingCat.{w + 1} :=
  by
    -- The live owner has an independent lift universe; older check snapshots
    -- expose only its successor specialization. Both branches use that owner.
    first
    | exact SheafOfModules.CoefficientLift.commRing.{u, v, w, w + 1} O
    | exact SheafOfModules.CoefficientLift.commRing.{u, v, w} O

variable (O)

/-! A finite free map after the canonical successor coefficient lift. -/
noncomputable def familyMap
    {r : ℕ} (f : Fin r →
      (unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).sections) :
    Arrow (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J (liftedRing O)) :=
  Arrow.mk ((unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).freeHomEquiv.symm
    (fun i : ULift.{w + 1} (Fin r) ↦ f i.down))

noncomputable def familyGenerator
    {r : ℕ} (f : Fin r →
      (unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).sections) (i : Fin r) :
    unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O) ⟶ (familyMap O f).left :=
  SheafOfModules.ιFree (ULift.up i)

theorem familyGenerator_comp
    {r : ℕ} (f : Fin r →
      (unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).sections) (i : Fin r) :
    familyGenerator O f i ≫ (familyMap O f).hom =
      (unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).unitHomEquiv.symm (f i) := by
  change SheafOfModules.ιFree (ULift.up i) ≫
      (unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).freeHomEquiv.symm
        (fun i : ULift.{w + 1} (Fin r) ↦ f i.down) = _
  simpa only [Equiv.apply_symm_apply] using
    (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
      ((unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).freeHomEquiv.symm
        (fun i : ULift.{w + 1} (Fin r) ↦ f i.down)) (ULift.up i)).symm

noncomputable def generatedIdeal
    {r : ℕ} (f : Fin r →
      (unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).sections)
    [CategoryTheory.Limits.HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J (liftedRing O))] :
    Subobject (unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)) :=
  imageSubobject (familyMap O f).hom

theorem generatedIdeal_eq_image
    {r : ℕ} (f : Fin r →
      (unitModule.{u, v, w + 1} J (liftedRing.{u, v, w} O)).sections)
    [CategoryTheory.Limits.HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J (liftedRing O))] :
    generatedIdeal O f = imageSubobject (familyMap O f).hom := by
  rfl

/-! The same constructions for a coefficient sheaf already living in an actual
module universe. -/
noncomputable def familyMapAt
    {R : Sheaf J CommRingCat.{q}} {r : ℕ}
    (f : Fin r → (unitModule.{u, v, q} J R).sections) :
    Arrow (ringedSiteModuleCategory.{u, v, q, q} J R) :=
  Arrow.mk ((unitModule.{u, v, q} J R).freeHomEquiv.symm
    (fun i : ULift.{q} (Fin r) ↦ f i.down))

noncomputable def familyGeneratorAt
    {R : Sheaf J CommRingCat.{q}} {r : ℕ}
    (f : Fin r → (unitModule.{u, v, q} J R).sections) (i : Fin r) :
    unitModule.{u, v, q} J R ⟶ (familyMapAt f).left :=
  SheafOfModules.ιFree (ULift.up i)

theorem familyGeneratorAt_comp
    {R : Sheaf J CommRingCat.{q}} {r : ℕ}
    (f : Fin r → (unitModule.{u, v, q} J R).sections) (i : Fin r) :
    familyGeneratorAt f i ≫ (familyMapAt f).hom =
      (unitModule.{u, v, q} J R).unitHomEquiv.symm (f i) := by
  change SheafOfModules.ιFree (ULift.up i) ≫
      (unitModule.{u, v, q} J R).freeHomEquiv.symm
        (fun i : ULift.{q} (Fin r) ↦ f i.down) = _
  simpa only [Equiv.apply_symm_apply] using
    (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply
      ((unitModule.{u, v, q} J R).freeHomEquiv.symm
        (fun i : ULift.{q} (Fin r) ↦ f i.down)) (ULift.up i)).symm

noncomputable def generatedIdealAt
    {R : Sheaf J CommRingCat.{q}} {r : ℕ}
    (f : Fin r → (unitModule.{u, v, q} J R).sections)
    [CategoryTheory.Limits.HasImages (ringedSiteModuleCategory.{u, v, q, q} J R)] :
    Subobject (unitModule.{u, v, q} J R) :=
  imageSubobject (familyMapAt f).hom

theorem generatedIdealAt_eq_image
    {R : Sheaf J CommRingCat.{q}} {r : ℕ}
    (f : Fin r → (unitModule.{u, v, q} J R).sections)
    [CategoryTheory.Limits.HasImages (ringedSiteModuleCategory.{u, v, q, q} J R)] :
    generatedIdealAt f = imageSubobject (familyMapAt f).hom := rfl

/-! Constant coefficients and quotient modules in the actual coefficient universe. -/
abbrev constantRingSheaf
    (J : GrothendieckTopology C) (Λ : Type q) [CommRing Λ]
    [HasWeakSheafify J CommRingCat.{q}] :
    Sheaf J CommRingCat.{q} :=
  (constantSheaf J CommRingCat.{q}).obj (CommRingCat.of Λ)

abbrev constantRingUnit (J : GrothendieckTopology C) (Λ : Type q) [CommRing Λ]
    [HasWeakSheafify J CommRingCat.{q}] :
    (Functor.const Cᵒᵖ).obj (CommRingCat.of Λ) ⟶ (constantRingSheaf J Λ).obj :=
  toSheafify J ((Functor.const Cᵒᵖ).obj (CommRingCat.of Λ))

def constantSection (Λ : Type q) [CommRing Λ] (a : Λ) :
    (unitModule.{u, v, q} J (constantRingSheaf J Λ)).sections :=
  PresheafOfModules.sectionsMk
    (fun U ↦ ((constantRingUnit J Λ).app U).hom a)
    (fun {_ V} f ↦ congrArg
      (fun morphism : CommRingCat.of Λ ⟶ (constantRingSheaf J Λ).obj.obj V ↦ morphism.hom a)
      ((constantRingUnit J Λ).naturality f).symm)

def constantIdealSheaf (Λ : Type q) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [CategoryTheory.Limits.HasImages
      (ringedSiteModuleCategory.{u, v, q, q} J (constantRingSheaf J Λ))] :
    Subobject (unitModule.{u, v, q} J (constantRingSheaf J Λ)) :=
  generatedIdealAt (fun i : G.Index ↦ constantSection Λ (G.generator i))

abbrev constantQuotientModule
    (Λ : Type q) [CommRing Λ] (I : Ideal Λ) (n : ℕ) :
    ringedSiteModuleCategory.{u, v, q, q} J (constantRingSheaf J Λ) :=
  (SheafOfModules.restrictScalars
    (SheafOfModules.RingedSite.ringSheafMap
      ((constantSheaf J CommRingCat.{q}).map
        (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))))).obj
      (unitModule.{u, v, q} J
        ((constantSheaf J CommRingCat.{q}).obj
          (CommRingCat.of (Λ ⧸ I ^ n))))

noncomputable def constantQuotientProjection
    (Λ : Type q) [CommRing Λ] (I : Ideal Λ) (n : ℕ) :
    unitModule.{u, v, q} J (constantRingSheaf J Λ) ⟶ constantQuotientModule Λ I n :=
  SheafOfModules.unitToPushforwardObjUnit
    (SheafOfModules.ChangeOfRings.homOverId
      (SheafOfModules.RingedSite.ringSheafMap
        ((constantSheaf J CommRingCat.{q}).map
          (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))))

/-! A unit map for an arbitrary morphism of lifted coefficient sheaves. -/
noncomputable def unitMapLifted
    {R R' : Sheaf J CommRingCat.{q}} (alpha : R ⟶ R') :
    unitModule.{u, v, q} J R ⟶ (restrictionAlong alpha).obj (unitModule.{u, v, q} J R') :=
  SheafOfModules.unitToPushforwardObjUnit
    (SheafOfModules.ChangeOfRings.homOverId
      (SheafOfModules.RingedSite.ringSheafMap alpha))

theorem unitMapLifted_eq
    {R R' : Sheaf J CommRingCat.{q}} (alpha : R ⟶ R') :
    unitMapLifted alpha = SheafOfModules.unitToPushforwardObjUnit
      (SheafOfModules.ChangeOfRings.homOverId
        (SheafOfModules.RingedSite.ringSheafMap alpha)) := rfl

theorem unitMapLifted_apply
    {R R' : Sheaf J CommRingCat.{q}} (alpha : R ⟶ R')
    (V : Cᵒᵖ) (a : R.obj.obj V) :
    (unitMapLifted alpha).val.app V a = (alpha.hom.app V).hom a := rfl

/-! Coefficient transport uses the successor lift and keeps the site universes
independent of the coefficient universe. The equivalence changes only scalar actions, not module carriers. -/

set_option backward.isDefEq.respectTransparency false in
abbrev moduleEquivalence (O : Sheaf J CommRingCat.{w}) :
    ringedSiteModuleCategory.{u, v, w + 1, w} J O ≌
      ringedSiteModuleCategory.{u, v, w + 1, w + 1} J (liftedRing O) :=
  by
    first
    | exact SheafOfModules.CoefficientLift.equivalence.{u, v, w, w + 1}
        (ringSheaf.{u, v, w} J O)
    | exact SheafOfModules.CoefficientLift.equivalence.{u, v, w}
        (ringSheaf.{u, v, w} J O)

/-- Lifting the coefficient action does not lift module carriers a second time. -/
theorem moduleEquivalence_obj_carrier
    (M : ringedSiteModuleCategory.{u, v, w + 1, w} J O) (V : Cᵒᵖ) :
    (((moduleEquivalence O).functor.obj M).val.obj V : Type (w + 1)) =
      M.val.obj V := rfl

theorem moduleEquivalence_map_apply
    {M N : ringedSiteModuleCategory.{u, v, w + 1, w} J O}
    (f : M ⟶ N) (V : Cᵒᵖ) (x : M.val.obj V) :
    (((moduleEquivalence O).functor.map f).val.app V) x = f.val.app V x := rfl

section LiftedConstants

variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]

/-- The actual coefficient lift of the constant ring sheaf. -/
abbrev liftedConstantRingSheaf (Λ : Type w) [CommRing Λ] :
    Sheaf J CommRingCat.{w + 1} :=
  liftedRing.{u, v, w} (constantRingSheaf J Λ)

/-- A constant section in the lifted ring is literally the lift of the old section. -/
def liftedConstantSection (Λ : Type w) [CommRing Λ] (a : Λ) :
    (unitModule J (liftedConstantRingSheaf.{u, v, w} Λ)).sections :=
  PresheafOfModules.sectionsMk
    (fun V ↦ ULift.up ((constantSection (J := J) Λ a).val V))
    (fun {_ _} f ↦ congrArg ULift.up ((constantSection (J := J) Λ a).property f))

theorem liftedConstantSection_value (Λ : Type w) [CommRing Λ] (a : Λ) (V : Cᵒᵖ) :
    (liftedConstantSection.{u, v, w} (J := J) Λ a).val V =
      ULift.up ((constantSection (J := J) Λ a).val V) := rfl

/-- The image ideal generated by the specified finite family of lifted constants. -/
def liftedConstantIdealSheaf (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))] :
    Subobject (unitModule J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ)) :=
  generatedIdealAt (fun i : G.Index ↦ liftedConstantSection Λ (G.generator i))

/-- The ideal-power quotient uses the existing cokernel-of-power-action owner. -/
abbrev liftedConstantQuotientStage (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))] (n : ℕ) :=
  IdealSheaf.PowerQuotientModule.stage
    (liftedConstantIdealSheaf.{u, v, w} (J := J) Λ I G)
    (unitModule J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ)) n

/-- Transport the quotient back to the original coefficients in the same module universe. -/
abbrev loweredConstantQuotientStage (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))] (n : ℕ) :
    ringedSiteModuleCategory.{u, v, w + 1, w} J (constantRingSheaf J Λ) :=
  (moduleEquivalence (constantRingSheaf J Λ)).inverse.obj
    (liftedConstantQuotientStage.{u, v, w} (J := J) Λ I G n)

theorem loweredConstantQuotientStage_carrier (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))] (n : ℕ) (V : Cᵒᵖ) :
    ((loweredConstantQuotientStage.{u, v, w} (J := J) Λ I G n).val.obj V :
      Type (w + 1)) =
      (liftedConstantQuotientStage.{u, v, w} (J := J) Λ I G n).val.obj V := rfl

end LiftedConstants

section DerivedStages

variable [UnivLE.{max u v, q}]
variable {R : Sheaf J CommRingCat.{q}}

/-- Derived tensor with the existing ideal-power quotient, in the actual module universe. -/
abbrev completionQuotientStage (I : Subobject (unitModule J R))
    (K : RingedSiteDerived J R) (n : ℕ) : RingedSiteDerived J R :=
  (derivedTensorLeft K).obj
    ((DerivedCategory.singleFunctor (ringedSiteModuleCategory.{u, v, q, q} J R) (0 : ℤ)).obj
      (IdealSheaf.PowerQuotientModule.stage I (unitModule J R) n))

/-- The stage transition is induced by the canonical quotient transition. -/
def completionQuotientStep (I : Subobject (unitModule J R))
    (K : RingedSiteDerived J R) (n : ℕ) :
    completionQuotientStage I K (n + 1) ⟶ completionQuotientStage I K n :=
  (derivedTensorLeft K).map
    ((DerivedCategory.singleFunctor (ringedSiteModuleCategory.{u, v, q, q} J R) (0 : ℤ)).map
      (IdealSheaf.PowerQuotientModule.step I (unitModule J R) n))

/-- Positive powers, with the same indexing convention as the original completion tower. -/
abbrev completionQuotientTower (I : Subobject (unitModule J R))
    (K : RingedSiteDerived J R) : ℕᵒᵖ ⥤ RingedSiteDerived J R :=
  Functor.ofOpSequence (X := fun n ↦ completionQuotientStage I K (n + 1))
    (fun n ↦ completionQuotientStep I K (n + 1))

theorem completionQuotientTower_obj (I : Subobject (unitModule J R))
    (K : RingedSiteDerived J R) (n : ℕ) :
    (completionQuotientTower I K).obj (op n) = completionQuotientStage I K (n + 1) := rfl

theorem completionQuotientTower_map_succ (I : Subobject (unitModule J R))
    (K : RingedSiteDerived J R) (n : ℕ) :
    (completionQuotientTower I K).map (homOfLE n.le_succ).op =
      completionQuotientStep I K (n + 1) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

end DerivedStages

section LiftedDerivedStages

variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]

/-! The derived tensor stages over the lifted constant coefficients.  The
`UnivLE` instance is exposed in the interface because the derived category
construction compares the site universe with the coefficient universe. -/

abbrev liftedConstantDerivedStage (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))]
    [UnivLE.{max u v, w + 1}]
    (K : RingedSiteDerived J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))
    (n : ℕ) : RingedSiteDerived J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ) :=
  (derivedTensorLeft K).obj
    ((DerivedCategory.singleFunctor
      (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
        (liftedConstantRingSheaf.{u, v, w} (J := J) Λ)) (0 : ℤ)).obj
      (IdealSheaf.PowerQuotientModule.stage
        (liftedConstantIdealSheaf.{u, v, w} (J := J) Λ I G)
        (unitModule J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ)) n))

def liftedConstantDerivedStep (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))]
    [UnivLE.{max u v, w + 1}]
    (K : RingedSiteDerived J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))
    (n : ℕ) :
    liftedConstantDerivedStage Λ I G K (n + 1) ⟶
      liftedConstantDerivedStage Λ I G K n :=
  (derivedTensorLeft K).map
    ((DerivedCategory.singleFunctor
      (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
        (liftedConstantRingSheaf.{u, v, w} (J := J) Λ)) (0 : ℤ)).map
      (IdealSheaf.PowerQuotientModule.step
        (liftedConstantIdealSheaf.{u, v, w} (J := J) Λ I G)
        (unitModule J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ)) n))

abbrev liftedConstantDerivedTower (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))]
    [UnivLE.{max u v, w + 1}]
    (K : RingedSiteDerived J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ)) :
    ℕᵒᵖ ⥤ RingedSiteDerived J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ) :=
  Functor.ofOpSequence (X := fun n ↦ liftedConstantDerivedStage Λ I G K (n + 1))
    (fun n ↦ liftedConstantDerivedStep Λ I G K (n + 1))

theorem liftedConstantDerivedTower_obj (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))]
    [UnivLE.{max u v, w + 1}]
    (K : RingedSiteDerived J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))
    (n : ℕ) :
    (liftedConstantDerivedTower Λ I G K).obj (op n) =
      liftedConstantDerivedStage Λ I G K (n + 1) := rfl

theorem liftedConstantDerivedTower_map_succ (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, w + 1, w + 1} J
      (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))]
    [UnivLE.{max u v, w + 1}]
    (K : RingedSiteDerived J (liftedConstantRingSheaf.{u, v, w} (J := J) Λ))
    (n : ℕ) :
    (liftedConstantDerivedTower Λ I G K).map (homOfLE n.le_succ).op =
      liftedConstantDerivedStep Λ I G K (n + 1) := by
  change (Functor.ofOpSequence
      (X := fun m ↦ liftedConstantDerivedStage Λ I G K (m + 1))
      (fun m ↦ liftedConstantDerivedStep Λ I G K (m + 1))).map
      (homOfLE n.le_succ).op = _
  exact Functor.ofOpSequence_map_homOfLE_succ
    (X := fun m ↦ liftedConstantDerivedStage Λ I G K (m + 1))
    (fun m ↦ liftedConstantDerivedStep Λ I G K (m + 1)) n

end LiftedDerivedStages

section LiftCoefficientsFirst

variable [J.HasSheafCompose (forget₂ CommRingCat.{max w z} RingCat.{max w z})]
variable [HasWeakSheafify J AddCommGrpCat.{max w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max w z}]
variable [HasWeakSheafify J CommRingCat.{max w z}]
variable [J.WEqualsLocallyBijective CommRingCat.{max w z}]

/-- Lift the coefficient ring before sheafification. This needs no sheafification
in the smaller coefficient universe, even when the site has larger objects. -/
abbrev constantLiftedRing (Λ : Type w) [CommRing Λ] :
    Sheaf J CommRingCat.{max w z} :=
  constantRingSheaf J (ULift.{z} Λ)

/-- Constant coefficients lifted before sheafification, with an independent
target universe. On a pro-étale site of schemes in universe `u`, take the lift
universe to contain `u + 1`; no bound on the original coefficient universe is needed. -/
abbrev liftedConstantRing (Λ : Type w) [CommRing Λ] :
    Sheaf J CommRingCat.{max w z} :=
  constantLiftedRing.{u, v, w, z} (J := J) Λ

/-- The ideal transported by the explicit `ULift.up` ring equivalence. -/
def liftedCoefficientIdeal {Λ : Type w} [CommRing Λ] (I : Ideal Λ) :
    Ideal (ULift.{z} Λ) :=
  I.map (ULift.ringEquiv : ULift.{z} Λ ≃+* Λ).symm.toRingHom

/-- Lift the supplied generators, retaining their number and order. -/
def liftedGeneratingFamily {Λ : Type w} [CommRing Λ] (I : Ideal Λ)
    (G : I.FiniteGeneratingFamily) :
    (liftedCoefficientIdeal.{w, z} I).FiniteGeneratingFamily where
  count := G.count
  generator i := ULift.up (G.generator i)
  generator_mem i := Ideal.mem_map_of_mem _ (G.mem i)
  span_eq := by
    change _ = Ideal.map _ I
    conv_rhs => rw [← G.span_eq, Ideal.map_span, ← Set.range_comp]
    rfl

/-- The constant ideal in the actual module universe, from the supplied finite family. -/
def constantLiftedIdeal (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, max w z, max w z} J
      (constantLiftedRing.{u, v, w, z} (J := J) Λ))] :
    Subobject (unitModule J (constantLiftedRing.{u, v, w, z} (J := J) Λ)) :=
  generatedIdealAt (fun i : G.Index ↦
    constantSection (J := J) (ULift.{z} Λ) (ULift.up (G.generator i)))

theorem constantLiftedIdeal_eq_image (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, max w z, max w z} J
      (constantLiftedRing.{u, v, w, z} (J := J) Λ))] :
    constantLiftedIdeal.{u, v, w, z} (J := J) Λ I G =
      imageSubobject (familyMapAt (fun i : G.Index ↦
        constantSection (J := J) (ULift.{z} Λ) (ULift.up (G.generator i)))).hom := rfl

/-- Restriction of the constant quotient by the transported ideal power. -/
abbrev constantLiftedQuotientModule (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (n : ℕ) :
    ringedSiteModuleCategory.{u, v, max w z, max w z} J
      (constantLiftedRing.{u, v, w, z} (J := J) Λ) :=
  constantQuotientModule (J := J) (ULift.{z} Λ)
    (I.map (ULift.ringEquiv : ULift.{z} Λ ≃+* Λ).symm.toRingHom) n

/-- The derived ideal-power stage over the actual lifted constant ring. -/
abbrev constantLiftedCompletionStage (Λ : Type w) [CommRing Λ]
    (I : Ideal Λ) (G : Ideal.FiniteGeneratingFamily I)
    [HasImages (ringedSiteModuleCategory.{u, v, max w z, max w z} J
      (constantLiftedRing.{u, v, w, z} (J := J) Λ))]
    [UnivLE.{max u v, max w z}]
    (K : RingedSiteDerived J (constantLiftedRing.{u, v, w, z} (J := J) Λ)) (n : ℕ) :
    RingedSiteDerived J (constantLiftedRing.{u, v, w, z} (J := J) Λ) :=
  completionQuotientStage (constantLiftedIdeal.{u, v, w, z} (J := J) Λ I G) K n

end LiftCoefficientsFirst

section SameUniverse

variable {D : Type q} [SmallCategory D] {T : GrothendieckTopology D}
variable [T.HasSheafCompose (forget₂ CommRingCat.{q} RingCat.{q})]
variable [T.HasSheafCompose (forget₂ RingCat.{q} AddCommGrpCat.{q})]
variable [HasWeakSheafify T AddCommGrpCat.{q}]
variable [T.WEqualsLocallyBijective AddCommGrpCat.{q}]
variable [HasWeakSheafify T CommRingCat.{q}]
variable [T.WEqualsLocallyBijective CommRingCat.{q}]

/-- With no increase in universe, the prelifted constant ring is canonically the old ring.
Both maps are induced by the explicit `ULift` ring equivalence. -/
def constantLiftedRing_sameUniverseIso (Λ : Type q) [CommRing Λ] :
    constantLiftedRing.{q, q, q, 0} (J := T) Λ ≅
      RingedSite.Hom.ModuleDerived.ConstantCompletion.constantRingSheaf T Λ :=
  (constantSheaf T CommRingCat.{q}).mapIso
    { hom := CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} Λ ≃+* Λ).toRingHom
      inv := CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} Λ ≃+* Λ).symm.toRingHom
      hom_inv_id := by ext x; rfl
      inv_hom_id := by ext x; rfl }

/-- Constant rings specialize to the original same-universe interface. -/
theorem constantRingSheaf_sameUniverse (Λ : Type q) [CommRing Λ] :
    constantRingSheaf T Λ =
      RingedSite.Hom.ModuleDerived.ConstantCompletion.constantRingSheaf T Λ := rfl

theorem constantSection_sameUniverse (Λ : Type q) [CommRing Λ] (a : Λ) :
    constantSection (J := T) Λ a =
      RingedSite.Hom.ModuleDerived.ConstantCompletion.constantSection T a := rfl

/-- The chosen-family old interface is recovered with its original generating family. -/
theorem constantIdealSheaf_sameUniverse (Λ : Type q) [CommRing Λ]
    [IsNoetherianRing Λ] (I : Ideal Λ) :
    constantIdealSheaf (J := T) Λ I
        (Ideal.FiniteGeneratingFamily.ofFG I I.fg_of_isNoetherianRing) =
      RingedSite.Hom.ModuleDerived.ConstantCompletion.constantIdealSheaf T I := rfl

/-- The new stage is definitionally the original stage on a same-universe site. -/
theorem completionQuotientStage_sameUniverse {R : Sheaf T CommRingCat.{q}}
    (I : Subobject (unitModule T R)) (K : RingedSiteDerived T R) (n : ℕ) :
    completionQuotientStage I K n =
      RingedSite.Hom.ModuleDerived.ConstantCompletion.completionQuotientStage I K n := rfl

theorem completionQuotientStep_sameUniverse {R : Sheaf T CommRingCat.{q}}
    (I : Subobject (unitModule T R)) (K : RingedSiteDerived T R) (n : ℕ) :
    completionQuotientStep I K n =
      RingedSite.Hom.ModuleDerived.ConstantCompletion.completionQuotientStep I K n := rfl

theorem completionQuotientTower_sameUniverse {R : Sheaf T CommRingCat.{q}}
    (I : Subobject (unitModule T R)) (K : RingedSiteDerived T R) :
    completionQuotientTower I K =
      RingedSite.Hom.ModuleDerived.ConstantCompletion.completionQuotientTower I K := rfl

end SameUniverse

end RingedSite.Hom.ModuleDerived.ConstantCompletion.Universe
