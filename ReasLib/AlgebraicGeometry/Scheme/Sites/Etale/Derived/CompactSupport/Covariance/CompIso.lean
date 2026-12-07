module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.LowerShriek.ModuleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.LowerShriek.Compactification.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.CompactSupport.Transition
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.CompactSupport.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.InverseImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Constant
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Trace.Weighting.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting.FiberLength
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting.GenericSeparableDegree

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Sheaf
open CategoryTheory.Functor.RightDerived
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Compactification Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open etaleDerivedLowerShriek

-- The covariance and field-extension statements use the same categorical data.
section

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ]
variable {X Y : SchemeOverField k} (f : X ⟶ Y)
variable [IsSeparated X.hom] [Scheme.Hom.FiniteType X.hom]
variable [IsSeparated Y.hom] [Scheme.Hom.FiniteType Y.hom]
variable [IsSeparated f.left] [Scheme.Hom.QuasiFinite f.left]
variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]
variable [CompactSpace Y.left] [QuasiSeparatedSpace Y.left]
variable [CompactSpace (Spec (CommRingCat.of k))]
variable [QuasiSeparatedSpace (Spec (CommRingCat.of k))]
variable (C : CompDiagram ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom)
-- The compactification interiors and their base changes inherit their geometric
-- properties from `Of.instIsOpenImmersion` and the standard morphism instances.

variable [HasSheafify X.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : X.left.Etale,
  HasWeakSheafify (X.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify Y.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : Y.left.Etale,
  HasWeakSheafify (Y.left.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify (Spec (CommRingCat.of k)).smallEtaleTopology
  (ModuleCat.{u} Λ)]
variable [∀ U : (Spec (CommRingCat.of k)).Etale,
  HasWeakSheafify ((Spec (CommRingCat.of k)).smallEtaleTopology.over U)
    (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify
  (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology
    (ModuleCat.{u} Λ)]
variable [∀ U : (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).Etale,
  HasWeakSheafify
    ((CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology.over U)
      (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology
    (ModuleCat.{u} Λ))]
variable [HasSheafify C.P_bar.obj.right.left.smallEtaleTopology
  (ModuleCat.{u} Λ)]
variable [∀ U : C.P_bar.obj.right.left.Etale,
  HasWeakSheafify (C.P_bar.obj.right.left.smallEtaleTopology.over U)
    (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf C.P_bar.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify C.P_g.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : C.P_g.obj.right.left.Etale,
  HasWeakSheafify (C.P_g.obj.right.left.smallEtaleTopology.over U)
    (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf C.P_g.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))]

variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify
  (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology
    AddCommGrpCat.{u}]
variable [HasSheafify C.P_bar.obj.right.left.smallEtaleTopology
  AddCommGrpCat.{u}]
variable [HasSheafify C.P_g.obj.right.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [X.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [(CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [C.P_bar.obj.right.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [C.P_g.obj.right.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [Y.left.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [X.left.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [(CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [C.P_bar.obj.right.left.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [C.P_g.obj.right.left.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

variable [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))).op.HasLeftKanExtension F]
variable [∀ F : (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).op.HasLeftKanExtension F]
variable [hC_compKanModule : ∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))).op.HasLeftKanExtension F]
variable [hC_baseKanModule : ∀ F : Y.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Of.ι C.P_g)).op.HasLeftKanExtension F]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))).op.HasLeftKanExtension F]
variable [∀ F : (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).op.HasLeftKanExtension F]
variable [hC_compKanAdd : ∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))).op.HasLeftKanExtension F]
variable [hC_baseKanAdd : ∀ F : Y.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (Of.ι C.P_g)).op.HasLeftKanExtension F]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))).op]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).op]
variable [hC_compPreservesKan : (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))).op]
variable [hC_basePreservesKan : (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction (Of.ι C.P_g)).op]

variable [(etaleExtensionByZero (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits
  (etaleExtensionByZero (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))
    (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits
  (etaleExtensionByZero (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))
    (ModuleCat.{u} Λ))]
variable [(etaleExtensionByZero (Of.ι C.P_g)
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits
  (etaleExtensionByZero (Of.ι C.P_g)
    (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits
  (etaleExtensionByZero (Of.ι C.P_g)
    (ModuleCat.{u} Λ))]
variable [(etaleExtensionByZero (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits
  (etaleExtensionByZero (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)
    (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits
  (etaleExtensionByZero (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)
    (ModuleCat.{u} Λ))]
variable [(etaleExtensionByZero
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits (etaleExtensionByZero
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))
    (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits (etaleExtensionByZero
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))
    (ModuleCat.{u} Λ))]

variable [((smallEtalePullback
    (CompDiagram.toBase ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
      (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback (CompDiagram.toBase ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
      (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology
      (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback C.P_bar.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) C.P_g.obj.right.left.smallEtaleTopology
    C.P_bar.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback C.P_bar.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) C.P_g.obj.right.left.smallEtaleTopology
      C.P_bar.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf C.P_bar.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback C.P_g.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) (Spec (CommRingCat.of k)).smallEtaleTopology
    C.P_g.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback C.P_g.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (Spec (CommRingCat.of k)).smallEtaleTopology
      C.P_g.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf C.P_g.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback
    (CompDiagram.toComposite ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (Spec (CommRingCat.of k)).smallEtaleTopology
      C.P_bar.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback
        (CompDiagram.toComposite ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (Spec (CommRingCat.of k)).smallEtaleTopology
      C.P_bar.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf C.P_bar.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [PreservesFiniteLimits
  ((smallEtalePullback
      (CompDiagram.toBase ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
    (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology)]
variable [PreservesFiniteColimits
  ((smallEtalePullback
      (CompDiagram.toBase ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
    (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology)]
variable [(etaleModulePushforward
    (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).obj.right.hom Λ).Additive]

-- Cache the sheafification implication without adding separate hypotheses.
local instance covarianceWeakSheafify1 : HasWeakSheafify
  (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C).smallEtaleTopology
    AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance covarianceWeakSheafify2 : HasWeakSheafify X.left.smallEtaleTopology (ModuleCat.{u} Λ) :=
  HasSheafify.isRightAdjoint

local instance covarianceWeakSheafify3 : HasWeakSheafify Y.left.smallEtaleTopology (ModuleCat.{u} Λ) :=
  HasSheafify.isRightAdjoint

local instance covarianceWeakSheafify4 : HasWeakSheafify X.left.smallEtaleTopology AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

variable [∀ P : Y.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f.left).op.HasLeftKanExtension P]
variable [∀ P : Y.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (smallEtalePullback f.left).op.HasLeftKanExtension P]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (smallEtalePullback f.left).op]
variable [((smallEtalePullback f.left).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
    X.left.smallEtaleTopology).IsRightAdjoint]
variable [(Sheaf.smallEtaleInverseImage f.left (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits (Sheaf.smallEtaleInverseImage f.left (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits (Sheaf.smallEtaleInverseImage f.left (ModuleCat.{u} Λ))]

variable [HasDerivedCategory (ModuleCat.{u} Λ)]
variable [((sheafSections (Spec (CommRingCat.of k)).smallEtaleTopology
    (ModuleCat.{u} Λ)).obj
    (op (globalEtale (Spec (CommRingCat.of k))))).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((sheafSections (Spec (CommRingCat.of k)).smallEtaleTopology
        (ModuleCat.{u} Λ)).obj
      (op (globalEtale (Spec (CommRingCat.of k))))))
  (HomologicalComplex.quasiIso
    (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]

section Covariance

/-- Exact lower shriek followed by the base compactification agrees with the composite compactification. -/
@[irreducible]
def gammaCompactSupport_compIso (hΛ : AddMonoid.IsTorsion Λ) :
    lowerShriekModuleDerived f.left Λ ⋙ etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) Y C.P_g ≅
      etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)))) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left ≫ Y.hom } : SchemeOverField k)
        (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C) :=
  isoWhiskerRight
    (NatIso.ofComponents
      (fun K ↦ etaleDerivedLowerShriekModuleComparisonAppIso
        ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Λ (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C) K (Or.inr hΛ))
      (fun η ↦ (etaleDerivedLowerShriekModuleComparison
        ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Λ (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).naturality η))
    (etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) Y C.P_g) ≪≫
  eqToIso (compDomain_def ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ).symm ≪≫
  etaleDerivedLowerShriek.compIso ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ hΛ ≪≫
  eqToIso (compCodomain_def ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ)

/-- The composition identification is induced by the canonical lower-shriek and composition comparisons. -/
theorem gammaCompactSupport_compIso_hom (hΛ : AddMonoid.IsTorsion Λ) :
    (gammaCompactSupport_compIso (Λ := Λ) f C hΛ).hom =
      whiskerRight (etaleDerivedLowerShriekModuleComparison
        ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Λ (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C))
        (etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) Y C.P_g) ≫
      eqToHom (compDomain_def ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ).symm ≫
      etaleDerivedLowerShriek.comp ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ ≫
      eqToHom (compCodomain_def ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ) := sorry

/-- The objectwise canonical comparison to the composite compactification. -/
@[irreducible]
def gammaCompactSupport_compIso_of_isGE_isTorsion_hom
    (K : DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) Y C.P_g).obj
      ((lowerShriekModuleDerived f.left Λ).obj K) ⟶
    (etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)))) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left ≫ Y.hom } : SchemeOverField k)
      (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).obj K :=
  (etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) Y C.P_g).map
    ((etaleDerivedLowerShriekModuleComparison ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Λ
      (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).app K) ≫
  (eqToHom (compDomain_def ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ).symm).app K ≫
  etaleDerivedLowerShriek.comp_app ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ K ≫
  (eqToHom (compCodomain_def ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ)).app K

/-- The objectwise composition comparison has its specified canonical components. -/
theorem gammaCompactSupport_compIso_of_isGE_isTorsion_hom_eq
    (K : DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))) :
    gammaCompactSupport_compIso_of_isGE_isTorsion_hom (Λ := Λ) f C K =
    (etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) Y C.P_g).map
      ((etaleDerivedLowerShriekModuleComparison ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Λ
        (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).app K) ≫
    (eqToHom (compDomain_def ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ).symm).app K ≫
    etaleDerivedLowerShriek.comp_app ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ K ≫
    (eqToHom (compCodomain_def ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C Λ)).app K := by
  unfold gammaCompactSupport_compIso_of_isGE_isTorsion_hom
  rfl

/-- The canonical composition comparison is invertible on bounded-below torsion complexes. -/
theorem gammaCompactSupport_compIso_of_isGE_isTorsion_hom_isIso
    (K : DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))) (h_tors : etaleDerivedIsTorsion K)
    (n : ℤ) (hGE : K.IsGE n) :
    IsIso (gammaCompactSupport_compIso_of_isGE_isTorsion_hom (Λ := Λ) f C K) := sorry

/-- The canonical composition identification on bounded-below torsion complexes. -/
@[irreducible]
def gammaCompactSupport_compIso_of_isGE_isTorsion
    (K : DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))) (h_tors : etaleDerivedIsTorsion K)
    (n : ℤ) (hGE : K.IsGE n) :
    (etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) Y C.P_g).obj
      ((lowerShriekModuleDerived f.left Λ).obj K) ≅
    (etaleDerivedLowerShriek (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)))) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left ≫ Y.hom } : SchemeOverField k)
      (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).obj K :=
  @asIso _ _ _ _ (gammaCompactSupport_compIso_of_isGE_isTorsion_hom (Λ := Λ) f C K)
    (gammaCompactSupport_compIso_of_isGE_isTorsion_hom_isIso
      (Λ := Λ) f C K h_tors n hGE)

variable {w : X.left → ℤ} (hw : f.left.IsWeighting w)

/-- A weighting induces covariance of compactly supported cohomology over a torsion ring. -/
@[irreducible]
def gammaCompactSupportTrace (hΛ : AddMonoid.IsTorsion Λ) (K : DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))))
      (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).obj
        ((etaleModuleDerivedInverseImage f.left Λ).obj K) ⟶
      (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).obj K :=
  (etaleDerivedGamma (Spec (CommRingCat.of k)) Λ).map
    ((gammaCompactSupport_compIso (Λ := Λ) f C hΛ).inv.app
      ((etaleModuleDerivedInverseImage f.left Λ).obj K)) ≫
  (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).map (weightingTraceDerived f.left Λ hw K)

/-- Covariance is the inverse composition comparison followed by compactly supported sections of trace. -/
theorem gammaCompactSupportTrace_eq (hΛ : AddMonoid.IsTorsion Λ) (K : DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))) :
    gammaCompactSupportTrace f C hw hΛ K =
    (etaleDerivedGamma (Spec (CommRingCat.of k)) Λ).map
      ((gammaCompactSupport_compIso (Λ := Λ) f C hΛ).inv.app
        ((etaleModuleDerivedInverseImage f.left Λ).obj K)) ≫
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).map
      (weightingTraceDerived f.left Λ hw K) := by
  unfold gammaCompactSupportTrace
  rfl

/-- A weighting induces covariance on bounded-below torsion complexes over any ring. -/
@[irreducible]
def gammaCompactSupportTrace_of_isGE_isTorsion
    (K : DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))) (h_tors : etaleDerivedIsTorsion K)
    (n : ℤ) (hGE : K.IsGE n) :
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))))
      (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).obj
        ((etaleModuleDerivedInverseImage f.left Λ).obj K) ⟶
      (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).obj K :=
  (etaleDerivedGamma (Spec (CommRingCat.of k)) Λ).map
    (gammaCompactSupport_compIso_of_isGE_isTorsion (Λ := Λ) f C
      ((etaleModuleDerivedInverseImage f.left Λ).obj K)
      (etaleModuleDerivedInverseImage_isTorsion f.left Λ K h_tors) n
      (etaleModuleDerivedInverseImage_isGE f.left Λ K n (hK := hGE))).inv ≫
  (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).map (weightingTraceDerived f.left Λ hw K)

/-- The bounded-below covariance map is the same canonical comparison and trace composite. -/
theorem gammaCompactSupportTrace_of_isGE_isTorsion_eq
    (K : DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))) (h_tors : etaleDerivedIsTorsion K)
    (n : ℤ) (hGE : K.IsGE n) :
    gammaCompactSupportTrace_of_isGE_isTorsion f C hw K h_tors n hGE =
    (etaleDerivedGamma (Spec (CommRingCat.of k)) Λ).map
      (gammaCompactSupport_compIso_of_isGE_isTorsion (Λ := Λ) f C
        ((etaleModuleDerivedInverseImage f.left Λ).obj K)
        (etaleModuleDerivedInverseImage_isTorsion f.left Λ K h_tors) n
        (etaleModuleDerivedInverseImage_isGE f.left Λ K n (hK := hGE))).inv ≫
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).map
      (weightingTraceDerived f.left Λ hw K) := by
  unfold gammaCompactSupportTrace_of_isGE_isTorsion
  rfl

/-- Covariance is natural in the coefficient complex. -/
theorem gammaCompactSupportTrace_natural (hΛ : AddMonoid.IsTorsion Λ)
    {K L : DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))} (η : K ⟶ L) :
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))))
      (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).map
        ((etaleModuleDerivedInverseImage f.left Λ).map η) ≫
      gammaCompactSupportTrace f C hw hΛ L =
    gammaCompactSupportTrace f C hw hΛ K ≫
      (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).map η := sorry

/-- The canonical fibre weighting induces covariance for flat morphisms locally of finite presentation. -/
@[irreducible]
def gammaCompactSupportTrace_ofFiberWeight [Flat f.left] [LocallyOfFinitePresentation f.left]
    (hΛ : AddMonoid.IsTorsion Λ) (K : DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))) :
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))))
      (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).obj
        ((etaleModuleDerivedInverseImage f.left Λ).obj K) ⟶
      (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).obj K :=
  gammaCompactSupportTrace f C (fiberWeight_isPositiveWeighting f.left).1 hΛ K

/-- Fibre-weight covariance is the weighted covariance for the canonical fibre weighting. -/
theorem gammaCompactSupportTrace_ofFiberWeight_eq [Flat f.left] [LocallyOfFinitePresentation f.left]
    (hΛ : AddMonoid.IsTorsion Λ) (K : DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))) :
    gammaCompactSupportTrace_ofFiberWeight f C hΛ K =
      gammaCompactSupportTrace f C (fiberWeight_isPositiveWeighting f.left).1 hΛ K := by
  unfold gammaCompactSupportTrace_ofFiberWeight
  rfl

/-- A weighting induces covariance of the degree-zero constant coefficient complexes. -/
@[irreducible]
def gammaCompactSupportTrace_const (hΛ : AddMonoid.IsTorsion Λ) :
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)))) (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).obj ((DerivedCategory.singleFunctor (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj
      ((constantSheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ))) ⟶
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) C.P_g).obj ((DerivedCategory.singleFunctor (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj
      ((constantSheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ))) :=
  (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))))
    (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).map
      (etaleConstantModuleDerivedPullbackIso f.left Λ).inv ≫
  gammaCompactSupportTrace f C hw hΛ
    ((DerivedCategory.singleFunctor (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj
      ((constantSheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)))

/-- Constant covariance first identifies inverse image of constants and then applies weighted covariance. -/
theorem gammaCompactSupportTrace_const_eq (hΛ : AddMonoid.IsTorsion Λ) :
    gammaCompactSupportTrace_const f C hw hΛ =
    (etaleDerivedGammaCompactSupport (Λ := Λ) (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))))
      (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)).map
        (etaleConstantModuleDerivedPullbackIso f.left Λ).inv ≫
    gammaCompactSupportTrace f C hw hΛ
      ((DerivedCategory.singleFunctor (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)) (0 : ℤ)).obj
        ((constantSheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ))) := by
  unfold gammaCompactSupportTrace_const
  rfl


variable (D : CompDiagram ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom)
-- The compactification interiors and their base changes inherit their geometric
-- properties from `Of.instIsOpenImmersion` and the standard morphism instances.

variable [HasSheafify
  (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology
    (ModuleCat.{u} Λ)]
variable [∀ U : (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).Etale,
  HasWeakSheafify
    ((CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology.over U)
      (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology
    (ModuleCat.{u} Λ))]
variable [HasSheafify D.P_bar.obj.right.left.smallEtaleTopology
  (ModuleCat.{u} Λ)]
variable [∀ U : D.P_bar.obj.right.left.Etale,
  HasWeakSheafify (D.P_bar.obj.right.left.smallEtaleTopology.over U)
    (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf D.P_bar.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasSheafify D.P_g.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ U : D.P_g.obj.right.left.Etale,
  HasWeakSheafify (D.P_g.obj.right.left.smallEtaleTopology.over U)
    (ModuleCat.{u} Λ)]
variable [HasDerivedCategory
  (Sheaf D.P_g.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))]

variable [HasSheafify
  (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology
    AddCommGrpCat.{u}]
variable [HasSheafify D.P_bar.obj.right.left.smallEtaleTopology
  AddCommGrpCat.{u}]
variable [HasSheafify D.P_g.obj.right.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [(CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [D.P_bar.obj.right.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [D.P_g.obj.right.left.smallEtaleTopology.HasSheafCompose
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [(CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [D.P_bar.obj.right.left.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
variable [D.P_g.obj.right.left.smallEtaleTopology.PreservesSheafification
  (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]

variable [∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))).op.HasLeftKanExtension F]
variable [∀ F : (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).op.HasLeftKanExtension F]
variable [hD_compKanModule : ∀ F : X.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))).op.HasLeftKanExtension F]
variable [hD_baseKanModule : ∀ F : Y.left.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (etaleRestriction (Of.ι D.P_g)).op.HasLeftKanExtension F]
variable [∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))).op.HasLeftKanExtension F]
variable [∀ F : (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).op.HasLeftKanExtension F]
variable [hD_compKanAdd : ∀ F : X.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))).op.HasLeftKanExtension F]
variable [hD_baseKanAdd : ∀ F : Y.left.Etaleᵒᵖ ⥤ AddCommGrpCat.{u},
  (etaleRestriction (Of.ι D.P_g)).op.HasLeftKanExtension F]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))).op]
variable [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).op]
variable [hD_compPreservesKan : (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))).op]
variable [hD_basePreservesKan : (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions
  (etaleRestriction (Of.ι D.P_g)).op]

variable [(etaleExtensionByZero (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits
  (etaleExtensionByZero (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))
    (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits
  (etaleExtensionByZero (Of.ι (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))
    (ModuleCat.{u} Λ))]
variable [(etaleExtensionByZero (Of.ι D.P_g)
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits
  (etaleExtensionByZero (Of.ι D.P_g)
    (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits
  (etaleExtensionByZero (Of.ι D.P_g)
    (ModuleCat.{u} Λ))]
variable [(etaleExtensionByZero (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits
  (etaleExtensionByZero (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)
    (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits
  (etaleExtensionByZero (CompDiagram.openImmersion ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)
    (ModuleCat.{u} Λ))]
variable [(etaleExtensionByZero
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))
    (ModuleCat.{u} Λ)).Additive]
variable [PreservesFiniteLimits (etaleExtensionByZero
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))
    (ModuleCat.{u} Λ))]
variable [PreservesFiniteColimits (etaleExtensionByZero
    (Of.ι (CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D))
    (ModuleCat.{u} Λ))]

variable [((smallEtalePullback
    (CompDiagram.toBase ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
      (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback (CompDiagram.toBase ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
      (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology
      (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback D.P_bar.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) D.P_g.obj.right.left.smallEtaleTopology
    D.P_bar.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback D.P_bar.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) D.P_g.obj.right.left.smallEtaleTopology
      D.P_bar.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf D.P_bar.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback D.P_g.obj.right.hom).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) (Spec (CommRingCat.of k)).smallEtaleTopology
    D.P_g.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback D.P_g.obj.right.hom).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (Spec (CommRingCat.of k)).smallEtaleTopology
      D.P_g.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf D.P_g.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [((smallEtalePullback
    (CompDiagram.toComposite ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (Spec (CommRingCat.of k)).smallEtaleTopology
      D.P_bar.obj.right.left.smallEtaleTopology).Additive]
variable [HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback
        (CompDiagram.toComposite ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).sheafPushforwardContinuous
      (ModuleCat.{u} Λ) (Spec (CommRingCat.of k)).smallEtaleTopology
      D.P_bar.obj.right.left.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf D.P_bar.obj.right.left.smallEtaleTopology (ModuleCat.{u} Λ))
    (ComplexShape.up ℤ))]
variable [PreservesFiniteLimits
  ((smallEtalePullback
      (CompDiagram.toBase ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
    (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology)]
variable [PreservesFiniteColimits
  ((smallEtalePullback
      (CompDiagram.toBase ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)).sheafPushforwardContinuous
    (ModuleCat.{u} Λ) Y.left.smallEtaleTopology
    (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology)]
variable [(etaleModulePushforward
    (CompDiagram.ofInterior (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).obj.right.hom Λ).Additive]

-- Cache the sheafification implication without adding separate hypotheses.
local instance covarianceWeakSheafify5 : HasWeakSheafify
  (CompDiagram.interior ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D).smallEtaleTopology
    AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint


/-- Weighted compact-support covariance commutes with the transitions induced by a refinement of diagrams. -/
theorem gammaCompactSupportTrace_refinement
    (φ : CompDiagram.DiagramHom ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C D)
    (hΛ : AddMonoid.IsTorsion Λ) (K : DerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ))) :
    gammaCompactSupportTrace f D hw hΛ K ≫
      (etaleDerivedGammaCompactSupportTransition (hP_kanModule := hC_baseKanModule)
      (hP_preservesKan := hC_basePreservesKan)
      (hQ_preservesKan := hD_basePreservesKan)
      (hP_kanAdd := hC_baseKanAdd)
      (hQ_kanModule := hD_baseKanModule)
      (hQ_kanAdd := hD_baseKanAdd)
      (P := C.P_g) (Q := D.P_g)
        (hX := (inferInstance : HasDerivedCategory (Sheaf Y.left.smallEtaleTopology (ModuleCat.{u} Λ)))) Y Λ φ.homBase).app K =
    (etaleDerivedGammaCompactSupportTransition
      (hP_kanModule := hC_compKanModule)
      (hP_preservesKan := hC_compPreservesKan)
      (hQ_preservesKan := hD_compPreservesKan)
      (hP_kanAdd := hC_compKanAdd)
      (hQ_kanModule := hD_compKanModule)
      (hQ_kanAdd := hD_compKanAdd)
      (P := CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom C)
      (Q := CompDiagram.ofComposite (h_f_separated := (inferInstance : IsSeparated f.left)) (h_f_finiteType := (inferInstance : Scheme.Hom.FiniteType f.left)) ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left } : Over Y.left) Y.hom D)
      (hX := (inferInstance : HasDerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u} Λ))))
      ({ left := X.left, right := ⟨⟨⟩⟩, hom := f.left ≫ Y.hom } : SchemeOverField k) Λ
      φ.homComposite).app ((etaleModuleDerivedInverseImage f.left Λ).obj K) ≫
      gammaCompactSupportTrace f C hw hΛ K := sorry

end Covariance
end
end AlgebraicGeometry.Scheme.Etale
end
