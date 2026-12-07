module

public import ReasLib.Algebra.Module.RelativeDualizing.TraceElement
public import ReasLib.AlgebraicGeometry.Scheme.Module.RelativeDualizing
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.FlatQuasiFinite

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

variable {X Y : Scheme.{u}} {f : Y ⟶ X}
variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
variable [LocallyOfFiniteType f] [LocallyQuasiFinite f] [Flat f]

/-- A global section of a relative dualizing sheaf is a trace section when its image in
every affine finite/open model is a ring-level universal trace element. -/
def IsTraceSection (W : f.RelativeDualizingSheaf)
    (τ : W.module.obj.sections) : Prop :=
  ∀ (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)),
    @Algebra.RelativeDualizingModule.TraceElement.IsUniversal
      Γ(X, U) P.finiteModel Γ(Y, V) _ _ _
      (IsLocallyNoetherian.component_noetherian U)
      (IsLocallyNoetherian.component_noetherian V)
      P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra
      (f.appLE U V hVU).hom.toAlgebra P.isScalarTower
      (Flat.flat_appLE f U.2 V.2 hVU)
      (f.affineQuasiFinite U V hVU) P.finite P.openImmersion
      ((W.sectionIso U V hVU P).hom (τ.1 (Opposite.op V.1)))

/-- A trace section is characterized by the ring-level universality condition on every
compatible affine model. -/
theorem isTraceSection_iff (W : f.RelativeDualizingSheaf)
    (τ : W.module.obj.sections) :
    W.IsTraceSection τ ↔
      ∀ (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
        (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)),
        @Algebra.RelativeDualizingModule.TraceElement.IsUniversal
          Γ(X, U) P.finiteModel Γ(Y, V) _ _ _
          (IsLocallyNoetherian.component_noetherian U)
          (IsLocallyNoetherian.component_noetherian V)
          P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra
          (f.appLE U V hVU).hom.toAlgebra P.isScalarTower
          (Flat.flat_appLE f U.2 V.2 hVU)
          (f.affineQuasiFinite U V hVU) P.finite P.openImmersion
          ((W.sectionIso U V hVU P).hom (τ.1 (Opposite.op V.1))) :=
  Iff.rfl

/-- Two trace sections of the same relative dualizing sheaf are equal. -/
theorem IsTraceSection.eq (W : f.RelativeDualizingSheaf)
    {τ₁ τ₂ : W.module.obj.sections} (hτ₁ : W.IsTraceSection τ₁)
    (hτ₂ : W.IsTraceSection τ₂) : τ₁ = τ₂ := by
  letI := RelativeDualizingSheaf.toStandard_isIso f W
  have hinj : Function.Injective
      (SheafOfModules.sectionsMap (RelativeDualizingSheaf.toStandard f W)) := by
    intro s t h
    have h' := congrArg
      (SheafOfModules.sectionsMap (asIso (RelativeDualizingSheaf.toStandard f W)).inv) h
    have hid : RelativeDualizingSheaf.toStandard f W ≫
        (asIso (RelativeDualizingSheaf.toStandard f W)).inv = 𝟙 _ :=
      (asIso (RelativeDualizingSheaf.toStandard f W)).hom_inv_id
    simpa only [← SheafOfModules.sectionsMap_comp, hid,
      SheafOfModules.sectionsMap_id] using h'
  apply hinj
  apply Subtype.ext
  funext O
  apply Subtype.ext
  funext c
  change (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
      (W.module.obj.val.map (homOfLE c.within).op (τ₁.1 O)) =
    (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
      (W.module.obj.val.map (homOfLE c.within).op (τ₂.1 O))
  have hr₁ : W.module.obj.val.map (homOfLE c.within).op (τ₁.1 O) =
      τ₁.1 (Opposite.op c.source.1) := τ₁.2 (homOfLE c.within).op
  have hr₂ : W.module.obj.val.map (homOfLE c.within).op (τ₂.1 O) =
      τ₂.1 (Opposite.op c.source.1) := τ₂.2 (homOfLE c.within).op
  have hu := @Algebra.RelativeDualizingModule.TraceElement.IsUniversal.eq
    Γ(X, c.base) c.finiteModel.presentation.finiteModel Γ(Y, c.source) _ _ _
    (IsLocallyNoetherian.component_noetherian c.base)
    (IsLocallyNoetherian.component_noetherian c.source)
    c.finiteModel.presentation.toFinite.hom.toAlgebra
    c.finiteModel.presentation.toTarget.hom.toAlgebra
    (f.appLE c.base c.source c.over).hom.toAlgebra
    c.finiteModel.presentation.isScalarTower
    (Flat.flat_appLE f c.base.2 c.source.2 c.over)
    (affineQuasiFinite f c.base c.source c.over)
    c.finiteModel.presentation.finite c.finiteModel.presentation.openImmersion _ _
    (hτ₁ c.base c.source c.over c.finiteModel.presentation)
    (hτ₂ c.base c.source c.over c.finiteModel.presentation)
  exact (congrArg (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom
    hr₁).trans (hu.trans
      (congrArg (W.sectionIso c.base c.source c.over c.finiteModel.presentation).hom hr₂).symm)

/-- A comparison preserving affine identifications carries universal trace sections
between the anchored models. -/
theorem IsTraceSection.map {W W' : f.RelativeDualizingSheaf}
    {τ : W.module.obj.sections} (hτ : W.IsTraceSection τ)
    (i : W.module.obj ≅ W'.module.obj) (hi : RelativeDualizingSheaf.Compatible f W W' i) :
    W'.IsTraceSection (SheafOfModules.sectionsMap i.hom τ) := by
  intro U V hVU P
  have hchart : (W'.sectionIso U V hVU P).hom
      ((SheafOfModules.sectionsMap i.hom τ).1 (Opposite.op V.1)) =
    (W.sectionIso U V hVU P).hom (τ.1 (Opposite.op V.1)) :=
    congrArg (fun g ↦ g (τ.1 (Opposite.op V.1))) (hi.1 U V hVU P)
  rw [hchart]
  exact hτ U V hVU P

/-- The module morphism associated to a supplied trace section. The trace
condition is retained in the interface; no section is selected from existence. -/
def traceSection (W : f.RelativeDualizingSheaf)
    (τ : W.module.obj.sections) (_hτ : W.IsTraceSection τ) :
    SheafOfModules.unit Y.ringCatSheaf ⟶ W.module.obj :=
  W.module.obj.unitHomEquiv.symm τ

/-- Evaluating the trace-section morphism on the unit recovers the supplied section. -/
@[simp] theorem traceSection_unitHomEquiv (W : f.RelativeDualizingSheaf)
    (τ : W.module.obj.sections) (hτ : W.IsTraceSection τ) :
    W.module.obj.unitHomEquiv (W.traceSection τ hτ) = τ :=
  W.module.obj.unitHomEquiv.apply_symm_apply τ

/-- The standard compatible-family trace satisfies the affine universal property. -/
theorem standardTraceSection_isTraceSection :
    (RelativeDualizingSheaf.standard f).IsTraceSection
      (RelativeDualizingSheaf.standardTraceSection f) := by
  intro U V hVU P
  change @Algebra.RelativeDualizingModule.TraceElement.IsUniversal
    Γ(X, U) P.finiteModel Γ(Y, V) _ _ _
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V)
    P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra
    (f.appLE U V hVU).hom.toAlgebra P.isScalarTower
    (Flat.flat_appLE f U.2 V.2 hVU)
    (f.affineQuasiFinite U V hVU) P.finite P.openImmersion
    (((RelativeDualizingSheaf.standard f).sectionIso U V hVU P).hom
      ((RelativeDualizingSheaf.standardTraceSection f).1 (Opposite.op V.1)))
  rw [standardTraceSection_sectionIso]
  exact @Algebra.RelativeDualizingModule.TraceElement.traceFromComparison_isUniversal
    Γ(X, U) P.finiteModel Γ(Y, V) _ _ _
    (IsLocallyNoetherian.component_noetherian U)
    (IsLocallyNoetherian.component_noetherian V)
    P.toFinite.hom.toAlgebra P.toTarget.hom.toAlgebra
    (f.appLE U V hVU).hom.toAlgebra P.isScalarTower
    (Flat.flat_appLE f U.2 V.2 hVU)
    (f.affineQuasiFinite U V hVU) P.finite P.openImmersion

/-- The canonical trace transported along the inverse of the specified comparison. -/
noncomputable def traceSectionOf (W : f.RelativeDualizingSheaf) :
    W.module.obj.sections :=
  SheafOfModules.sectionsMap (standardCompatibleIso f W).hom
    (RelativeDualizingSheaf.standardTraceSection f)

/-- The transported trace has the prescribed affine value in every finite/open model. -/
@[simp] theorem traceSectionOf_sectionIso (W : f.RelativeDualizingSheaf)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : V ≤ f ⁻¹ᵁ U)
    (P : Algebra.RelativeDualizingModule.Presentation (f.appLE U V hVU)) :
    (W.sectionIso U V hVU P).hom ((traceSectionOf W).1 (Opposite.op V.1)) =
      affineTraceElement f U V hVU P := by
  have h := congrArg (fun g ↦ g ((RelativeDualizingSheaf.standardTraceSection f).1
    (Opposite.op V.1))) ((standardCompatibleIso_compatible f W).1 U V hVU P)
  exact h.trans (standardTraceSection_sectionIso f U V hVU P)

theorem traceSectionOf_isTraceSection (W : f.RelativeDualizingSheaf) :
    W.IsTraceSection (traceSectionOf W) :=
  IsTraceSection.map standardTraceSection_isTraceSection (standardCompatibleIso f W)
    (standardCompatibleIso_compatible f W)

/-- A relative dualizing sheaf of a flat locally quasi-finite morphism of locally
Noetherian schemes admits a global trace section. -/
theorem exists_traceSection {X Y : Scheme.{u}} (f : Y ⟶ X)
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [Flat f]
    (W : f.RelativeDualizingSheaf) :
    ∃ τ : W.module.obj.sections, W.IsTraceSection τ :=
  ⟨traceSectionOf W, traceSectionOf_isTraceSection W⟩

end AlgebraicGeometry.Scheme.Hom.RelativeDualizingSheaf

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

/-- The derived trace of a supplied trace section of the degree-zero dualizing
module. `hW` fixes the underlying module to the specified degree-zero cohomology
module. The derived comparison is the canonical truncation comparison. Constructing the relative-dualizing affine identifications on this
specific cohomology module is a separate prerequisite for a parameter-free trace. -/
def traceDerived
    {S : Scheme.{u}} [IsNoetherian S]
    {U X : FiniteTypeSeparatedOver S} (h : U ⟶ X)
    [Flat h.hom.left] [Scheme.Hom.QuasiFinite h.hom.left]
    (P : Of X.obj.left (Over.mk h.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P))
    (W : h.hom.left.RelativeDualizingSheaf)
    (hW : W.module.obj = dualizingModule h P A)
    (τ : W.module.obj.sections) (hτ : W.IsTraceSection τ) :
    (DerivedCategory.singleFunctor U.obj.left.toRingedSpace.Modules 0).obj
        (SheafOfModules.unit U.obj.left.ringCatSheaf) ⟶
      (dualizingObject h P A).obj :=
  (DerivedCategory.singleFunctor U.obj.left.toRingedSpace.Modules 0).map
      (W.traceSection τ hτ ≫ eqToHom hW) ≫
    (dualizingObjectIsoSingle h P A).inv

/-- The derived trace recovers the single-functor image of the supplied trace
morphism under the canonical degree-zero comparison. -/
@[reassoc (attr := simp)] theorem traceDerived_comp_dualizingObjectToSingle
    {S : Scheme.{u}} [IsNoetherian S]
    {U X : FiniteTypeSeparatedOver S} (h : U ⟶ X)
    [Flat h.hom.left] [Scheme.Hom.QuasiFinite h.hom.left]
    (P : Of X.obj.left (Over.mk h.hom.left))
    (A : DerivedQCoh.PlusRightAdjoint (ambientMorphism P))
    (W : h.hom.left.RelativeDualizingSheaf)
    (hW : W.module.obj = dualizingModule h P A)
    (τ : W.module.obj.sections) (hτ : W.IsTraceSection τ) :
    traceDerived h P A W hW τ hτ ≫ dualizingObjectToSingle h P A =
      (DerivedCategory.singleFunctor U.obj.left.toRingedSpace.Modules 0).map
        (W.traceSection τ hτ ≫ eqToHom hW) := by
  change (_ ≫ (dualizingObjectIsoSingle h P A).inv) ≫
    (dualizingObjectIsoSingle h P A).hom = _
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun t ↦ _ ≫ t) (dualizingObjectIsoSingle h P A).inv_hom_id).trans
      (Category.comp_id _))

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
