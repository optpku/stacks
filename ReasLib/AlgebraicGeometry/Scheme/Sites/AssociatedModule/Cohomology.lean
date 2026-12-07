module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cech.Amitsur
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Functor
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.ULift
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.ModuleEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Equivalence
public import ReasLib.CategoryTheory.Sites.Cohomology.UniverseComparison
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Cohomology
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GlobalCohomology
public import Mathlib.Algebra.Module.ULift

/-!
# Cohomology of associated modules on standard sites

This module compares scheme-module cohomology with the cohomology of the
associated additive sheaf on the standard big and small sites.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule

/-!
The coefficient universe of a big site is one level above the universe of `S`.  The
facade statements below retain the source-facing `u`-coefficient presentation, while
the lifted interfaces use the canonical coefficient lift and the standard Ext universe.
This avoids asking an arbitrary big site for the unavailable `HasExt.{u}` instance.
-/

/-- Scheme cohomology, with its additive carrier lifted to the universe used by the
standard big-site comparison. -/
noncomputable abbrev largeSchemeCohomologyFunctor
    (S : Scheme.{u}) (q : ℕ) :
    Scheme.QCoh S ⥤ AddCommGrpCat.{u + 2} :=
  Scheme.QCoh.inclusion S ⋙ Scheme.Modules.cohomologyFunctor S q ⋙
    (forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}) ⋙
      AddCommGrpCat.uliftFunctor.{u + 2, u}

/-- The lifted scheme endpoint keeps its original global-section-ring action. -/
noncomputable instance largeSchemeCohomologyModule (S : Scheme.{u}) (q : ℕ)
    (F : Scheme.QCoh S) : Module Γ(S, ⊤) ((largeSchemeCohomologyFunctor S q).obj F) :=
  inferInstanceAs (Module Γ(S, ⊤) (ULift.{u + 2} (Scheme.Modules.cohomology F.obj q)))

/-- Big-site cohomology after the canonical `u`-to-`u+1` coefficient lift.  The
`u+2` output is the standard Ext universe for the resulting sheaf category. -/
noncomputable def largeBigSiteCohomologyFunctor
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) :
    Scheme.QCoh S ⥤ AddCommGrpCat.{u + 2} := by
  letI : HasSheafify (τ.overTopology S) AddCommGrpCat.{u + 1} := inferInstance
  letI : HasExt.{u + 2} (Sheaf (τ.overTopology S) AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  let d : Scheme.QCoh S ⥤ Sheaf (τ.overTopology S) AddCommGrpCat.{u + 1} :=
    bigFunctor τ S ⋙ ObjectProperty.ι
      (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)) ⋙
      SheafOfModules.toSheaf (bigStructureSheaf τ S) ⋙
      sheafCompose (τ.overTopology S) AddCommGrpCat.uliftFunctor.{u + 1, u}
  let H : Sheaf (τ.overTopology S) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 2} :=
    Sheaf.functorH (τ.overTopology S) q
  exact d ⋙ H

/-- Small-site cohomology after the canonical `u`-to-`u+1` coefficient lift. -/
noncomputable def largeSmallSiteCohomologyFunctor
    (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ) :
    Scheme.QCoh S ⥤ AddCommGrpCat.{u + 2} := by
  letI : HasSheafify (σ.topology S) AddCommGrpCat.{u + 1} := inferInstance
  letI : HasExt.{u + 2} (Sheaf (σ.topology S) AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  let d : Scheme.QCoh S ⥤ Sheaf (σ.topology S) AddCommGrpCat.{u + 1} :=
    smallFunctor σ S ⋙ ObjectProperty.ι
      (SheafOfModules.isQuasicoherent (smallStructureSheaf σ S)) ⋙
      SheafOfModules.toSheaf (smallStructureSheaf σ S) ⋙
      sheafCompose (σ.topology S) AddCommGrpCat.uliftFunctor.{u + 1, u}
  let H : Sheaf (σ.topology S) AddCommGrpCat.{u + 1} ⥤ AddCommGrpCat.{u + 2} :=
    Sheaf.functorH (σ.topology S) q
  exact d ⋙ H

/-- Associated quasi-coherent modules on the small Zariski site, before
applying the specified evaluation on opens. -/
noncomputable abbrev zariskiCoefficientFunctor (S : Scheme.{u}) :
    Scheme.QCoh S ⥤ SheafOfModules (smallStructureSheaf .zariski S) :=
  smallFunctor .zariski S ⋙ ObjectProperty.ι
    (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S))

/-- The original module maps to its associated module evaluated on opens
by the specified restriction/pullback unit, naturally in the coefficient. -/
noncomputable def zariskiCoefficientUnit (S : Scheme.{u}) :
    Scheme.QCoh.inclusion S ⟶ zariskiCoefficientFunctor S ⋙ smallZariskiOpensModules S where
  app F := (zariskiOpensUnit S F).hom
  naturality _ _ f := congrArg (fun k ↦ k.hom) (zariskiOpensUnit_naturality S f)

/-- Invertibility of this specified unit. The imported association-equivalence
owner supplies only the proof of invertibility, not the forward map. -/
theorem zariskiCoefficientUnit_isIso (S : Scheme.{u}) :
    IsIso (zariskiCoefficientUnit S) := by
  have h : zariskiCoefficientUnit S =
      (Functor.isoWhiskerRight (smallOpensEquivalence .zariski S).unitIso
        (Scheme.QCoh.inclusion S)).hom := by
    apply NatTrans.ext
    funext F
    change (zariskiOpensUnit S F).hom =
      ((smallOpensEquivalence .zariski S).unitIso.hom.app F).hom
    rw [smallOpensEquivalence_unit_hom]
    rfl
  rw [h]
  infer_instance

/-- The module-valued first leg of the ordinary/small-Zariski cohomology
comparison. Its forward map is obtained by applying ordinary module cohomology
to the actual restriction/pullback unit. The remaining leg to site `H'`
belongs to the small-Zariski cohomology owner. -/
noncomputable def zariskiOpensModuleCohomologyComparison (S : Scheme.{u}) (q : ℕ) :
    Scheme.QCoh.inclusion S ⋙ Scheme.Modules.cohomologyFunctor S q ⟶
      zariskiCoefficientFunctor S ⋙ smallZariskiOpensModules S ⋙
        Scheme.Modules.cohomologyFunctor S q :=
  Functor.whiskerRight (zariskiCoefficientUnit S) (Scheme.Modules.cohomologyFunctor S q)

/-- The first leg is the cohomology of the specified coefficient unit. -/
theorem zariskiOpensModuleCohomologyComparison_app
    (S : Scheme.{u}) (q : ℕ) (F : Scheme.QCoh S) :
    (zariskiOpensModuleCohomologyComparison S q).app F =
      (Scheme.Modules.cohomologyFunctor S q).map (zariskiOpensUnit S F).hom := rfl

/-- Invertibility of this particular module-cohomology comparison. -/
theorem zariskiOpensModuleCohomologyComparison_isIso (S : Scheme.{u}) (q : ℕ) :
    IsIso (zariskiOpensModuleCohomologyComparison S q) := by
  letI := zariskiCoefficientUnit_isIso S
  letI : ∀ F, IsIso ((zariskiOpensModuleCohomologyComparison S q).app F) := fun F ↦ by
    change IsIso ((Scheme.Modules.cohomologyFunctor S q).map
      ((zariskiCoefficientUnit S).app F))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- The standard global-section-ring action is retained by the first leg:
both cohomology objects carry their native module structures. -/
theorem zariskiOpensModuleCohomologyComparison_smul
    (S : Scheme.{u}) (q : ℕ) (F : Scheme.QCoh S)
    (a : Γ(S, ⊤)) (x : Scheme.Modules.cohomology F.obj q) :
    (zariskiOpensModuleCohomologyComparison S q).app F (a • x) =
      a • (zariskiOpensModuleCohomologyComparison S q).app F x :=
  ((zariskiOpensModuleCohomologyComparison S q).app F).hom.map_smul a x

/-- Degree zero extends precisely the original restriction/pullback unit on
sections. This normalization does not assert a site-cohomology comparison. -/
theorem zariskiOpensModuleCohomologyComparison_zero
    (S : Scheme.{u}) (F : Scheme.QCoh S) :
    (RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.app F.obj ≫
        (zariskiOpensModuleCohomologyComparison S 0).app F =
      (RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).map
        (zariskiOpensUnit S F).hom ≫
      (RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.app
        ((smallZariskiOpensModules S).obj ((zariskiCoefficientFunctor S).obj F)) :=
  ((RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.naturality
    (zariskiOpensUnit S F).hom).symm

section ZariskiLifted

open CategoryTheory.Sheaf.CoefficientUniverse

variable (S : Scheme.{u})

/-- The original additive coefficient before universe lifting. -/
noncomputable abbrev zariskiAdditiveCoefficientFunctor :
    Scheme.QCoh S ⥤ Sheaf S.smallZariskiTopology AddCommGrpCat.{u} :=
  zariskiCoefficientFunctor S ⋙ SheafOfModules.toSheaf (smallStructureSheaf .zariski S)

/-- From scheme cohomology to original-coefficient global small-Zariski cohomology.
The middle factor is the existing comparison at the top open subscheme; the last
factor is the canonical terminal-representable/integer comparison. -/
noncomputable def zariskiGlobalCohomologyComparison (q : ℕ) :
    Scheme.QCoh.inclusion S ⋙ Scheme.Modules.cohomologyFunctor S q ⋙
        forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u} ⟶
      zariskiAdditiveCoefficientFunctor S ⋙
        Sheaf.functorH.{u, u, u, u + 1} S.smallZariskiTopology q :=
  Functor.whiskerRight (zariskiOpensModuleCohomologyComparison S q)
      (forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}) ≫
    Functor.whiskerLeft (zariskiCoefficientFunctor S)
      (smallZariskiCohomologyComparison S q) ≫
    Functor.whiskerLeft (zariskiAdditiveCoefficientFunctor S)
      ((Abelian.extFunctor q).mapIso
        (Iso.op (GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger
          S.smallZariskiTopology _ (smallZariskiCohomologyTerminal S)).symm)).hom

/-- The specified comparison to the original lifted endpoint. Coefficients
are actually lifted inside the sheaf category before taking global cohomology. -/
noncomputable def zariskiCohomologyComparisonLarge (q : ℕ) :
    largeSchemeCohomologyFunctor S q ⟶ largeSmallSiteCohomologyFunctor .zariski S q := by
  letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  exact Functor.whiskerRight (zariskiGlobalCohomologyComparison S q)
      AddCommGrpCat.uliftFunctor.{u + 2, u} ≫
    Functor.whiskerLeft (zariskiAdditiveCoefficientFunctor S)
      (globalLiftMap S.smallZariskiTopology (smallZariskiCohomologyTerminal S) q)

/-- Naturality of the final map in the original quasi-coherent coefficient. -/
theorem zariskiCohomologyComparisonLarge_naturality (q : ℕ)
    {F G : Scheme.QCoh S} (f : F ⟶ G) :
    (largeSchemeCohomologyFunctor S q).map f ≫
        (zariskiCohomologyComparisonLarge S q).app G =
      (zariskiCohomologyComparisonLarge S q).app F ≫
        (largeSmallSiteCohomologyFunctor .zariski S q).map f :=
  (zariskiCohomologyComparisonLarge S q).naturality f

/-- All-degree invertibility of the specified comparison. This includes invariance
under coefficient-universe enlargement, which does not follow merely from full
faithfulness of the sectionwise lift. No inverse of this assertion defines the map. -/
theorem zariskiCohomologyComparisonLarge_isIso (q : ℕ) :
    IsIso (zariskiCohomologyComparisonLarge S q) := sorry

/-- The native global-function action on the lifted endpoint: apply global
cohomology to the sectionwise map `ULift.up x ↦ ULift.up (a|_U • x)`.
It is defined on the coefficient, independently of the comparison. -/
noncomputable def zariskiLiftedCohomologySMul (q : ℕ) (F : Scheme.QCoh S)
    (a : Γ(S, ⊤)) :
    (largeSmallSiteCohomologyFunctor .zariski S q).obj F ⟶
      (largeSmallSiteCohomologyFunctor .zariski S q).obj F := by
  letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  exact (Sheaf.functorH.{u + 2, u + 1, u, u + 1} S.smallZariskiTopology q).map
    ((abelian.{u, u + 1, u, u + 1} S.smallZariskiTopology).map
      (smallZariskiCoefficientMul S ((zariskiCoefficientFunctor S).obj F) a))

/-- In degree zero the lifted endpoint action is actual multiplication of
sections by the pulled-back global function, followed by `ULift.up`. -/
theorem zariskiLiftedCohomologySMul_zero (F : Scheme.QCoh S) (a : Γ(S, ⊤))
    (x : (largeSmallSiteCohomologyFunctor .zariski S 0).obj F) :
    letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
      HasExt.standard _
    Sheaf.H.equiv₀
        ((abelian.{u, u + 1, u, u + 1} S.smallZariskiTopology).obj
          ((zariskiAdditiveCoefficientFunctor S).obj F))
        (smallZariskiCohomologyTerminal S) (zariskiLiftedCohomologySMul S 0 F a x) =
      ULift.up (smallZariskiSectionSMul S ((zariskiCoefficientFunctor S).obj F)
        (Opposite.op ((smallZariskiOpenFunctor S).obj ⊤)) a
        (Sheaf.H.equiv₀
          ((abelian.{u, u + 1, u, u + 1} S.smallZariskiTopology).obj
            ((zariskiAdditiveCoefficientFunctor S).obj F))
          (smallZariskiCohomologyTerminal S) x).down) := by
  letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  exact (Sheaf.H.equiv₀_naturality.{u + 2, u + 1, u, u + 1}
    (smallZariskiCohomologyTerminal S)
    ((abelian.{u, u + 1, u, u + 1} S.smallZariskiTopology).map
      (smallZariskiCoefficientMul S ((zariskiCoefficientFunctor S).obj F) a)) x).symm

/-- The native action, bundled as a ring homomorphism into additive
endomorphisms. The ring laws follow directly from coefficient multiplication. -/
noncomputable def zariskiLiftedCohomologyAction (q : ℕ) (F : Scheme.QCoh S) :
    Γ(S, ⊤) →+* AddMonoid.End ((largeSmallSiteCohomologyFunctor .zariski S q).obj F) := by
  letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  let L := abelian.{u, u + 1, u, u + 1} S.smallZariskiTopology
  let H := Sheaf.functorH.{u + 2, u + 1, u, u + 1} S.smallZariskiTopology q
  refine { toFun := fun a ↦ (zariskiLiftedCohomologySMul S q F a).hom
           map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }
  · change (H.map (L.map (smallZariskiCoefficientMul S ((zariskiCoefficientFunctor S).obj F) 1))).hom = AddMonoidHom.id _
    rw [smallZariskiCoefficientMul_one, L.map_id, H.map_id]
    rfl
  · intro a b
    change (H.map (L.map (smallZariskiCoefficientMul S ((zariskiCoefficientFunctor S).obj F) (a * b)))).hom = _
    rw [smallZariskiCoefficientMul_mul, L.map_comp, H.map_comp]
    rfl
  · change (H.map (L.map (smallZariskiCoefficientMul S ((zariskiCoefficientFunctor S).obj F) 0))).hom = 0
    rw [smallZariskiCoefficientMul_zero, L.map_zero, H.map_zero]
    rfl
  · intro a b
    change (H.map (L.map (smallZariskiCoefficientMul S ((zariskiCoefficientFunctor S).obj F) (a + b)))).hom = _
    rw [smallZariskiCoefficientMul_add, L.map_add, H.map_add]
    rfl

/-- The global section ring acts through the original coefficient
multiplications, independently of any cohomology comparison or inverse. -/
noncomputable instance zariskiLiftedCohomologyModule (q : ℕ) (F : Scheme.QCoh S) :
    Module Γ(S, ⊤) ((largeSmallSiteCohomologyFunctor .zariski S q).obj F) :=
  Module.compHom _ (zariskiLiftedCohomologyAction S q F)

/-- Computation of the native scalar action in every degree. -/
theorem zariskiLiftedCohomology_smul (q : ℕ) (F : Scheme.QCoh S) (a : Γ(S, ⊤))
    (x : (largeSmallSiteCohomologyFunctor .zariski S q).obj F) :
    a • x = zariskiLiftedCohomologySMul S q F a x := rfl

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- Linearity for the native scheme action and the native lifted coefficient
multiplication action, without transporting scalars along an unproved inverse. -/
theorem zariskiCohomologyComparisonLarge_smul (q : ℕ) (F : Scheme.QCoh S)
    (a : Γ(S, ⊤)) (x : (largeSchemeCohomologyFunctor S q).obj F) :
    (zariskiCohomologyComparisonLarge S q).app F
        (ULift.up (a • (show Scheme.Modules.cohomology F.obj q from x.down))) =
      zariskiLiftedCohomologySMul S q F a
        ((zariskiCohomologyComparisonLarge S q).app F x) := by
  letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  let x₀ : Scheme.Modules.cohomology F.obj q := x.down
  let M := (zariskiCoefficientFunctor S).obj F
  let f := smallZariskiCoefficientMul S M a
  let t : Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj ⊤) q ⟶
        Sheaf.functorH.{u, u, u, u + 1} S.smallZariskiTopology q :=
    ((Abelian.extFunctor q).mapIso
    (Iso.op (GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger
      S.smallZariskiTopology _ (smallZariskiCohomologyTerminal S)).symm)).hom
  let y : Scheme.Modules.cohomology ((smallZariskiOpensModules S).obj M) q :=
    ((Scheme.Modules.cohomologyFunctor S q).map (zariskiOpensUnit S F).hom).hom x₀
  have ht := ConcreteCategory.congr_hom (t.naturality f)
    ((smallZariskiCohomologyComparison S q).app M y)
  have hg : (zariskiGlobalCohomologyComparison S q).app F (show Scheme.Modules.cohomology F.obj q from a • x₀) =
      (Sheaf.functorH S.smallZariskiTopology q).map f
        ((zariskiGlobalCohomologyComparison S q).app F x.down) := by
    change t.app _ ((smallZariskiCohomologyComparison S q).app M
      (((Scheme.Modules.cohomologyFunctor S q).map
        (zariskiOpensUnit S F).hom).hom (show Scheme.Modules.cohomology F.obj q from a • x₀))) = _
    rw [map_smul]
    exact (congrArg (fun z ↦ t.app _ z)
      (smallZariskiCohomologyComparison_smul S M q a y)).trans ht
  let g := globalLiftMap S.smallZariskiTopology (smallZariskiCohomologyTerminal S) q
  have hn := ConcreteCategory.congr_hom (g.naturality f)
    (ULift.up ((zariskiGlobalCohomologyComparison S q).app F x.down))
  change g.app _
      (ULift.up ((zariskiGlobalCohomologyComparison S q).app F
        (show Scheme.Modules.cohomology F.obj q from a • x₀))) =
    (Sheaf.functorH.{u + 2, u + 1, u, u + 1} S.smallZariskiTopology q).map
      ((abelian.{u, u + 1, u, u + 1} S.smallZariskiTopology).map f)
      (g.app _ (ULift.up ((zariskiGlobalCohomologyComparison S q).app F x.down)))
  exact (congrArg (fun z ↦ g.app _ (ULift.up z)) hg).trans hn

/-- The final specified comparison as a linear map for the native actions. -/
noncomputable def zariskiCohomologyLinearComparisonLarge (q : ℕ) (F : Scheme.QCoh S) :
    (largeSchemeCohomologyFunctor S q).obj F →ₗ[Γ(S, ⊤)]
      (largeSmallSiteCohomologyFunctor .zariski S q).obj F where
  toFun := fun x ↦ (zariskiCohomologyComparisonLarge S q).app F x
  map_add' := ((zariskiCohomologyComparisonLarge S q).app F).hom.map_add
  map_smul' := zariskiCohomologyComparisonLarge_smul S q F

end ZariskiLifted

section StandardLifted

open SiteRestriction

set_option backward.isDefEq.respectTransparency false

/-- The actual associated additive coefficient, lifted before taking cohomology. -/
abbrev largeBigCoefficientFunctor (τ : StandardTopology) (S : Scheme.{u}) :
    Scheme.QCoh S ⥤ Sheaf (τ.overTopology S) AddCommGrpCat.{u + 1} :=
  bigFunctor τ S ⋙ ObjectProperty.ι
    (SheafOfModules.isQuasicoherent (bigStructureSheaf τ S)) ⋙
    SheafOfModules.toSheaf (bigStructureSheaf τ S) ⋙
    sheafCompose (τ.overTopology S) AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- The same coefficient construction on either canonical small site. -/
abbrev largeSmallCoefficientFunctor (σ : SmallStandardTopology) (S : Scheme.{u}) :
    Scheme.QCoh S ⥤ Sheaf (σ.topology S) AddCommGrpCat.{u + 1} :=
  smallFunctor σ S ⋙ ObjectProperty.ι
    (SheafOfModules.isQuasicoherent (smallStructureSheaf σ S)) ⋙
    SheafOfModules.toSheaf (smallStructureSheaf σ S) ⋙
    sheafCompose (σ.topology S) AddCommGrpCat.uliftFunctor.{u + 1, u}

/-- On open subschemes the associated big coefficient is literally the
small-Zariski coefficient. The section maps are identities. -/
def bigZariskiCoefficientUnit (τ : StandardTopology) (S : Scheme.{u}) :
    largeSmallCoefficientFunctor .zariski S ⟶
      largeBigCoefficientFunctor τ S ⋙
        S.smallZariskiForget.sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          S.smallZariskiTopology (τ.overTopology S) where
  app F := ⟨{ app := fun U ↦ 𝟙 _
              naturality := fun _ _ i ↦
                (Category.comp_id _).trans (Category.id_comp _).symm }⟩
  naturality _ _ f := by ext U x; rfl

/-- The coefficient map is the adjoint transpose of actual restriction on
open subschemes, using the additive inverse image. -/
def bigZariskiCoefficientMap (τ : StandardTopology) (S : Scheme.{u}) :
    largeSmallCoefficientFunctor .zariski S ⋙ bigZariskiAdditivePullback τ S ⟶
      largeBigCoefficientFunctor τ S :=
  Functor.whiskerRight (bigZariskiCoefficientUnit τ S) (bigZariskiAdditivePullback τ S) ≫
    Functor.whiskerLeft (largeBigCoefficientFunctor τ S)
      (S.smallZariskiForget.sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
        S.smallZariskiTopology (τ.overTopology S)).counit

/-- Pullback of the terminal free abelian generator, expressed as the
constant integer sheaf. Both directions come from uniqueness of left
adjoints to evaluation at the specified terminal objects. -/
def bigZariskiCohomologyGenerator (τ : StandardTopology) (S : Scheme.{u}) :
    constantIntegerSheaf.{u + 1, u, u + 1} (τ.overTopology S) ⟶
      (bigZariskiAdditivePullback τ S).obj
        (constantIntegerSheaf.{u + 1, u, u + 1} S.smallZariskiTopology) :=
  (S.smallZariskiForget.constantSheafPullbackIso.{u + 1, u, 0} S.smallZariskiTopology
    (τ.overTopology S) (smallZariskiCohomologyTerminal S)
    ((smallZariskiCohomologyTerminal S).isTerminalObj S.smallZariskiForget _)
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv

/-- The remaining big-site leg is the actual exact-inverse-image Ext map.
It is not asserted to be invertible for arbitrary additive coefficients. -/
def bigZariskiCohomologyComparisonLarge
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) :
    largeSmallSiteCohomologyFunctor .zariski S q ⟶
      largeBigSiteCohomologyFunctor τ S q := by
  letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  letI : HasExt.{u + 2} (Sheaf (τ.overTopology S) AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  exact Sheaf.Cohomology.natTransOfExactPullback
    (bigZariskiAdditivePullback τ S) (bigZariskiCohomologyGenerator τ S)
    (largeSmallCoefficientFunctor .zariski S) (largeBigCoefficientFunctor τ S)
    (bigZariskiCoefficientMap τ S) q

/-- The final specified comparison for all five standard big topologies. -/
def cohomologyComparison_big_large (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) :
    largeSchemeCohomologyFunctor S q ⟶ largeBigSiteCohomologyFunctor τ S q :=
  zariskiCohomologyComparisonLarge S q ≫ bigZariskiCohomologyComparisonLarge τ S q

/-- Restricting the small étale associated coefficient to open subschemes
again gives identity maps on the actual pullback sections. -/
def smallEtaleZariskiCoefficientUnit (S : Scheme.{u}) :
    largeSmallCoefficientFunctor .zariski S ⟶
      largeSmallCoefficientFunctor .etale S ⋙
        (smallZariskiToSmallEtale S).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
          S.smallZariskiTopology S.smallEtaleTopology where
  app F := ⟨{ app := fun U ↦ 𝟙 _
              naturality := fun _ _ i ↦
                (Category.comp_id _).trans (Category.id_comp _).symm }⟩
  naturality _ _ f := by ext U x; rfl

def smallEtaleZariskiCoefficientMap (S : Scheme.{u}) :
    largeSmallCoefficientFunctor .zariski S ⋙ smallEtaleZariskiAdditivePullback S ⟶
      largeSmallCoefficientFunctor .etale S :=
  Functor.whiskerRight (smallEtaleZariskiCoefficientUnit S)
      (smallEtaleZariskiAdditivePullback S) ≫
    Functor.whiskerLeft (largeSmallCoefficientFunctor .etale S)
      ((smallZariskiToSmallEtale S).sheafAdjunctionContinuous AddCommGrpCat.{u + 1}
        S.smallZariskiTopology S.smallEtaleTopology).counit

def smallEtaleZariskiCohomologyGenerator (S : Scheme.{u}) :
    constantIntegerSheaf.{u + 1, u, u + 1} S.smallEtaleTopology ⟶
      (smallEtaleZariskiAdditivePullback S).obj
        (constantIntegerSheaf.{u + 1, u, u + 1} S.smallZariskiTopology) :=
  ((smallZariskiToSmallEtale S).constantSheafPullbackIso.{u + 1, u, 0} S.smallZariskiTopology
    S.smallEtaleTopology (smallZariskiCohomologyTerminal S)
    ((smallZariskiCohomologyTerminal S).isTerminalObj (smallZariskiToSmallEtale S) _)
    (AddCommGrpCat.of (ULift.{u + 1} ℤ))).inv

/-- The small étale leg applies exact additive inverse image to Ext and
then the specified adjoint coefficient map. -/
def smallEtaleZariskiCohomologyComparisonLarge (S : Scheme.{u}) (q : ℕ) :
    largeSmallSiteCohomologyFunctor .zariski S q ⟶
      largeSmallSiteCohomologyFunctor .etale S q := by
  letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  letI : HasExt.{u + 2} (Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  exact Sheaf.Cohomology.natTransOfExactPullback
    (smallEtaleZariskiAdditivePullback S) (smallEtaleZariskiCohomologyGenerator S)
    (largeSmallCoefficientFunctor .zariski S) (largeSmallCoefficientFunctor .etale S)
    (smallEtaleZariskiCoefficientMap S) q

/-- The specified comparison on either small site; its Zariski branch is
the already specified first leg, without a redundant identity-site pullback. -/
def cohomologyComparison_small_large
    (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ) :
    largeSchemeCohomologyFunctor S q ⟶ largeSmallSiteCohomologyFunctor σ S q :=
  match σ with
  | .zariski => zariskiCohomologyComparisonLarge S q
  | .etale => zariskiCohomologyComparisonLarge S q ≫
      smallEtaleZariskiCohomologyComparisonLarge S q

theorem cohomologyComparison_big_large_naturality
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ)
    {F G : Scheme.QCoh S} (f : F ⟶ G) :
    (largeSchemeCohomologyFunctor S q).map f ≫
        (cohomologyComparison_big_large τ S q).app G =
      (cohomologyComparison_big_large τ S q).app F ≫
        (largeBigSiteCohomologyFunctor τ S q).map f :=
  (cohomologyComparison_big_large τ S q).naturality f

theorem cohomologyComparison_small_large_naturality
    (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ)
    {F G : Scheme.QCoh S} (f : F ⟶ G) :
    (largeSchemeCohomologyFunctor S q).map f ≫
        (cohomologyComparison_small_large σ S q).app G =
      (cohomologyComparison_small_large σ S q).app F ≫
        (largeSmallSiteCohomologyFunctor σ S q).map f :=
  (cohomologyComparison_small_large σ S q).naturality f

/-- Quasi-coherence is part of the coefficient category. This assertion
concerns the specified map and supplies no arbitrary comparison data. -/
theorem cohomologyComparison_big_large_isIso
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) :
    IsIso (cohomologyComparison_big_large τ S q) := sorry

theorem cohomologyComparison_small_large_isIso
    (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ) :
    IsIso (cohomologyComparison_small_large σ S q) := by
  cases σ with
  | zariski => exact zariskiCohomologyComparisonLarge_isIso S q
  | etale => sorry

@[simp]
theorem cohomologyComparison_small_large_zariski (S : Scheme.{u}) (q : ℕ) :
    cohomologyComparison_small_large .zariski S q =
      zariskiCohomologyComparisonLarge S q := rfl

/-- The canonical all-degree big-site isomorphism. Its forward map is the
specified comparison; only its unique inverse uses the named invertibility
theorem. -/
def cohomologyIso_big_large (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) :
    largeSchemeCohomologyFunctor S q ≅ largeBigSiteCohomologyFunctor τ S q := by
  letI := cohomologyComparison_big_large_isIso τ S q
  exact asIso (cohomologyComparison_big_large τ S q)

/-- The canonical all-degree small-site isomorphism, with the specified
forward comparison and its unique inverse. -/
def cohomologyIso_small_large (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ) :
    largeSchemeCohomologyFunctor S q ≅ largeSmallSiteCohomologyFunctor σ S q := by
  letI := cohomologyComparison_small_large_isIso σ S q
  exact asIso (cohomologyComparison_small_large σ S q)

@[simp]
theorem cohomologyIso_big_large_hom (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) :
    (cohomologyIso_big_large τ S q).hom = cohomologyComparison_big_large τ S q := rfl

@[simp]
theorem cohomologyIso_small_large_hom
    (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ) :
    (cohomologyIso_small_large σ S q).hom =
      cohomologyComparison_small_large σ S q := rfl

/-- Degree zero is the actual restriction/pullback map on sections. The
terminal object is the top open subscheme, included in the big site. -/
theorem cohomologyComparison_big_large_zero
    (τ : StandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S)
    (x : F.obj.val.obj (Opposite.op ⊤)) :
    letI : HasExt.{u + 2} (Sheaf (τ.overTopology S) AddCommGrpCat.{u + 1}) :=
      HasExt.standard _
    Sheaf.H.equiv₀.{u + 2, u + 1, u, u + 1} ((largeBigCoefficientFunctor τ S).obj F)
        ((smallZariskiCohomologyTerminal S).isTerminalObj S.smallZariskiForget _)
        ((cohomologyComparison_big_large τ S 0).app F
          (ULift.up (((RingedSpace.moduleSectionsEvaluationFunctor
            S.toRingedSpace ⊤).toRightDerivedZero.app F.obj).hom x))) =
      ULift.up (zariskiOpensUnitFunction S F (Opposite.op ⊤) x) := sorry

/-- The small étale endpoint has the same normalization on actual sections.
The small Zariski branch is `zariskiCohomologyComparisonLarge_zero`. -/
theorem cohomologyComparison_small_large_zero_etale
    (S : Scheme.{u}) (F : Scheme.QCoh S) (x : F.obj.val.obj (Opposite.op ⊤)) :
    letI : HasExt.{u + 2}
        (Sheaf (SmallStandardTopology.etale.topology S) AddCommGrpCat.{u + 1}) :=
      HasExt.standard _
    Sheaf.H.equiv₀.{u + 2, u + 1, u, u + 1} ((largeSmallCoefficientFunctor .etale S).obj F)
        ((smallZariskiCohomologyTerminal S).isTerminalObj (smallZariskiToSmallEtale S) _)
        ((cohomologyComparison_small_large .etale S 0).app F
          (ULift.up (((RingedSpace.moduleSectionsEvaluationFunctor
            S.toRingedSpace ⊤).toRightDerivedZero.app F.obj).hom x))) =
      ULift.up (zariskiOpensUnitFunction S F (Opposite.op ⊤) x) := sorry

section Scalars

open SheafOfModules.GlobalCohomology

variable {C : Type (u + 1)} [Category.{u} C] (S : Scheme.{u})
  (p : C ⥤ Over S) (J : GrothendieckTopology C)
  (hR : Presheaf.IsSheaf J (Scheme.Over.structurePresheaf p))

/-- A global function on `S` gives its actual pullback on every object of
the site, as a compatible family of ring sections. -/
def siteGlobalFunctions (S : Scheme.{u}) (p : C ⥤ Over S)
    (J : GrothendieckTopology C)
    (hR : Presheaf.IsSheaf J (Scheme.Over.structurePresheaf p)) :
    Γ(S, ⊤) →+* sectionsRing (⟨Scheme.Over.structurePresheaf p, hR⟩ : Sheaf J RingCat.{u}) :=
  (RingHom.pi (fun U ↦ (p.obj U.unop).hom.appTop.hom)).codRestrict
    (RingCat.sectionsSubring (Scheme.Over.structurePresheaf p)) (fun a U V i ↦ by
      change (p.map i.unop).left.appTop.hom ((p.obj U.unop).hom.appTop.hom a) =
        (p.obj V.unop).hom.appTop.hom a
      exact congrArg (fun f : (p.obj V.unop).left ⟶ S ↦ f.appTop.hom a)
        (Over.w (p.map i.unop)))

variable (M : SheafOfModules (⟨Scheme.Over.structurePresheaf p, hR⟩ : Sheaf J RingCat.{u}))

/-- Scalar endomorphisms of the original additive coefficient, before
universe lifting or cohomology. Their values are `x ↦ f^*a • x`. -/
def siteCoefficientAction :
    Γ(S, ⊤) →+* CategoryTheory.End ((SheafOfModules.toSheaf _).obj M) where
  toFun a := scalarEndomorphism _ M (siteGlobalFunctions S p J hR a)
  map_one' := by
    apply CategoryTheory.End.ext
    ext U x
    change (p.obj U.unop).hom.appTop.hom 1 • (show M.val.obj U from x) = x
    rw [map_one, _root_.one_smul]
  map_mul' a b := by
    apply CategoryTheory.End.ext
    ext U x
    change (p.obj U.unop).hom.appTop.hom (a * b) • (show M.val.obj U from x) =
      (p.obj U.unop).hom.appTop.hom a •
        ((p.obj U.unop).hom.appTop.hom b • (show M.val.obj U from x))
    rw [map_mul, SemigroupAction.mul_smul]
  map_zero' := by
    apply CategoryTheory.End.ext
    ext U x
    change (p.obj U.unop).hom.appTop.hom 0 • (show M.val.obj U from x) = 0
    rw [map_zero, _root_.zero_smul]
  map_add' a b := by
    apply CategoryTheory.End.ext
    ext U x
    change (p.obj U.unop).hom.appTop.hom (a + b) • (show M.val.obj U from x) =
      (p.obj U.unop).hom.appTop.hom a • (show M.val.obj U from x) +
        (p.obj U.unop).hom.appTop.hom b • (show M.val.obj U from x)
    rw [map_add, _root_.add_smul]

/-- The native lifted cohomology action applies cohomology to lifted
coefficient multiplication. It is independent of the comparison and its inverse. -/
def siteLiftedCohomologyAction (q : ℕ) :
    letI : HasExt.{u + 2} (Sheaf J AddCommGrpCat.{u + 1}) := HasExt.standard _
    Γ(S, ⊤) →+* AddMonoid.End
      ((Sheaf.functorH J q).obj
        ((Sheaf.CoefficientUniverse.abelian.{u, u + 1, u, u + 1} J).obj
          ((SheafOfModules.toSheaf _).obj M))) := by
  letI : HasExt.{u + 2} (Sheaf J AddCommGrpCat.{u + 1}) := HasExt.standard _
  let L := Sheaf.CoefficientUniverse.abelian.{u, u + 1, u, u + 1} J
  let H := Sheaf.functorH.{u + 2, u + 1, u, u + 1} J q
  let A := siteCoefficientAction S p J hR M
  refine { toFun := fun a ↦ (H.map (L.map (CategoryTheory.End.asHom (A a)))).hom
           map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }
  · rw [A.map_one]
    change (H.map (L.map (𝟙 _))).hom = _
    rw [L.map_id, H.map_id]
    rfl
  · intro a b
    rw [A.map_mul]
    change (H.map (L.map (A b ≫ A a))).hom = _
    rw [L.map_comp, H.map_comp]
    rfl
  · rw [A.map_zero]
    change (H.map (L.map (0 : (SheafOfModules.toSheaf _).obj M ⟶ _))).hom = 0
    rw [L.map_zero, H.map_zero]
    rfl
  · intro a b
    rw [A.map_add]
    change (H.map (L.map (CategoryTheory.End.asHom (A a) +
      CategoryTheory.End.asHom (A b)))).hom = _
    rw [L.map_add, H.map_add]
    rfl

end Scalars

/-- Native big-site scalars come from multiplication by pulled-back global
functions on the associated coefficient. -/
def bigLiftedCohomologyAction (τ : StandardTopology) (S : Scheme.{u})
    (q : ℕ) (F : Scheme.QCoh S) :
    Γ(S, ⊤) →+* AddMonoid.End ((largeBigSiteCohomologyFunctor τ S q).obj F) :=
  siteLiftedCohomologyAction S (𝟭 (Over S)) (τ.overTopology S)
    (bigStructurePresheaf_isSheaf τ S) ((bigFunctor τ S).obj F).obj q

def smallLiftedCohomologyAction (σ : SmallStandardTopology) (S : Scheme.{u})
    (q : ℕ) (F : Scheme.QCoh S) :
    Γ(S, ⊤) →+* AddMonoid.End ((largeSmallSiteCohomologyFunctor σ S q).obj F) :=
  siteLiftedCohomologyAction S (σ.toOver S) (σ.topology S)
    (smallStructurePresheaf_isSheaf σ S) ((smallFunctor σ S).obj F).obj q

/-- Keep the native scalar structure explicit at this interface. -/
abbrev bigLiftedCohomologyModule (τ : StandardTopology) (S : Scheme.{u})
    (q : ℕ) (F : Scheme.QCoh S) :
    Module Γ(S, ⊤) ((largeBigSiteCohomologyFunctor τ S q).obj F) :=
  Module.compHom _ (bigLiftedCohomologyAction τ S q F)

abbrev smallLiftedCohomologyModule (σ : SmallStandardTopology) (S : Scheme.{u})
    (q : ℕ) (F : Scheme.QCoh S) :
    Module Γ(S, ⊤) ((largeSmallSiteCohomologyFunctor σ S q).obj F) :=
  Module.compHom _ (smallLiftedCohomologyAction σ S q F)

theorem cohomologyComparison_big_large_smul
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) (F : Scheme.QCoh S)
    (a : Γ(S, ⊤)) (x : (largeSchemeCohomologyFunctor S q).obj F) :
    (cohomologyComparison_big_large τ S q).app F (a • x) =
      bigLiftedCohomologyAction τ S q F a
        ((cohomologyComparison_big_large τ S q).app F x) := sorry

theorem cohomologyComparison_small_large_smul
    (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ) (F : Scheme.QCoh S)
    (a : Γ(S, ⊤)) (x : (largeSchemeCohomologyFunctor S q).obj F) :
    (cohomologyComparison_small_large σ S q).app F (a • x) =
      smallLiftedCohomologyAction σ S q F a
        ((cohomologyComparison_small_large σ S q).app F x) := sorry

/-- The final map bundled over the original global-section ring. -/
def cohomologyLinearComparison_big_large
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) (F : Scheme.QCoh S) :
    letI := bigLiftedCohomologyModule τ S q F
    (largeSchemeCohomologyFunctor S q).obj F →ₗ[Γ(S, ⊤)]
      (largeBigSiteCohomologyFunctor τ S q).obj F := by
  letI := bigLiftedCohomologyModule τ S q F
  exact
    { toFun := (cohomologyComparison_big_large τ S q).app F
      map_add' := ((cohomologyComparison_big_large τ S q).app F).hom.map_add
      map_smul' := cohomologyComparison_big_large_smul τ S q F }

def cohomologyLinearComparison_small_large
    (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ) (F : Scheme.QCoh S) :
    letI := smallLiftedCohomologyModule σ S q F
    (largeSchemeCohomologyFunctor S q).obj F →ₗ[Γ(S, ⊤)]
      (largeSmallSiteCohomologyFunctor σ S q).obj F := by
  letI := smallLiftedCohomologyModule σ S q F
  exact
    { toFun := (cohomologyComparison_small_large σ S q).app F
      map_add' := ((cohomologyComparison_small_large σ S q).app F).hom.map_add
      map_smul' := cohomologyComparison_small_large_smul σ S q F }

end StandardLifted

/-! Compatibility facade for the pre-lifted small-Zariski API.  These names
remain available to existing Stacks-facing consumers; the lifted comparison
above is the new endpoint used by the universe-aware interface. -/

noncomputable abbrev schemeCohomologyFunctor (S : Scheme.{u}) (q : ℕ) :
    Scheme.QCoh S ⥤ AddCommGrpCat.{u} :=
  Scheme.QCoh.inclusion S ⋙ Scheme.Modules.cohomologyFunctor S q ⋙
    forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}

noncomputable abbrev zariskiSiteCohomologyFunctor (S : Scheme.{u}) (q : ℕ) :
    Scheme.QCoh S ⥤ AddCommGrpCat.{u} :=
  smallFunctor .zariski S ⋙ ObjectProperty.ι
    (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S)) ⋙
    SheafOfModules.toSheaf (smallStructureSheaf .zariski S) ⋙
    Sheaf.cohomologyAtObjectFunctor S.smallZariskiTopology
      ((smallZariskiOpenFunctor S).obj ⊤) q

def zariskiOpensUnitNatTrans (S : Scheme.{u}) :
    𝟭 (Scheme.QCoh S) ⟶ smallFunctor .zariski S ⋙ zariskiOpens S where
  app := zariskiOpensUnit S
  naturality _ _ f := zariskiOpensUnit_naturality S f

theorem zariskiOpensUnitNatTrans_isIso (S : Scheme.{u}) :
    IsIso (zariskiOpensUnitNatTrans S) := by
  letI : ∀ F, IsIso ((zariskiOpensUnitNatTrans S).app F) := fun F ↦ by
    change IsIso (smallOpensUnit .zariski S F)
    rw [← smallOpensEquivalence_unit_hom .zariski S F]
    exact NatIso.hom_app_isIso _ _
  exact NatIso.isIso_of_isIso_app _

noncomputable def zariskiCohomologyComparison (S : Scheme.{u}) (q : ℕ) :
    schemeCohomologyFunctor S q ⟶ zariskiSiteCohomologyFunctor S q :=
  Functor.whiskerRight (zariskiOpensUnitNatTrans S)
      (schemeCohomologyFunctor S q) ≫
    Functor.whiskerLeft
      (smallFunctor .zariski S ⋙ ObjectProperty.ι
        (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S)))
      (smallZariskiCohomologyComparison S q)

theorem zariskiCohomologyComparison_isIso (S : Scheme.{u}) (q : ℕ) :
    IsIso (zariskiCohomologyComparison S q) := by
  letI := zariskiOpensUnitNatTrans_isIso S
  letI := smallZariskiCohomologyComparison_isIso S q
  unfold zariskiCohomologyComparison
  exact IsIso.comp_isIso'
    (Functor.isIso_whiskerRight _ _) (Functor.isIso_whiskerLeft _ _)

theorem zariskiCohomologyComparison_smul (S : Scheme.{u}) (F : Scheme.QCoh S)
    (q : ℕ) (a : Γ(S, ⊤)) (x : Scheme.Modules.cohomology F.obj q) :
    (zariskiCohomologyComparison S q).app F (a • x) =
      a • (show (smallZariskiModuleAdditiveSheaf S
        ((smallFunctor .zariski S).obj F).obj).H' q
          ((smallZariskiOpenFunctor S).obj ⊤) from
            (zariskiCohomologyComparison S q).app F x) := by
  change (smallZariskiCohomologyComparison S q).app _
      (((Scheme.Modules.cohomologyFunctor S q).map
        (zariskiOpensUnit S F).hom).hom (a • x)) = _
  rw [map_smul]
  exact smallZariskiCohomologyComparison_smul S _ q a _

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
theorem zariskiCohomologyComparison_zero (S : Scheme.{u}) (F : Scheme.QCoh S)
    (x : F.obj.val.obj (Opposite.op ⊤)) :
    Sheaf.cohomologyZeroEquivSections S.smallZariskiTopology
      ((SheafOfModules.toSheaf (smallStructureSheaf .zariski S)).obj
        ((smallFunctor .zariski S).obj F).obj)
      ((smallZariskiOpenFunctor S).obj ⊤)
      ((zariskiCohomologyComparison S 0).app F
        (((RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.app
          F.obj).hom x)) = zariskiOpensUnitFunction S F (Opposite.op ⊤) x := by
  let M := ((smallFunctor .zariski S).obj F).obj
  let y := ((RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).map
    (zariskiOpensUnit S F).hom).hom x
  have h :
      ((Scheme.Modules.cohomologyFunctor S 0).map (zariskiOpensUnit S F).hom).hom
          (((RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.app
            F.obj).hom x) =
        (((RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.app
          ((smallZariskiOpensModules S).obj M)).hom y) :=
    (ConcreteCategory.congr_hom
      ((RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.naturality
        (zariskiOpensUnit S F).hom) x).symm
  exact (congrArg (fun z ↦ Sheaf.cohomologyZeroEquivSections S.smallZariskiTopology
    ((SheafOfModules.toSheaf (smallStructureSheaf .zariski S)).obj M)
    ((smallZariskiOpenFunctor S).obj ⊤)
    ((smallZariskiCohomologyComparison S 0).app M z)) h).trans
      (smallZariskiCohomologyComparison_zero S M y)

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- In degree zero, the comparison is restriction/pullback on actual sections,
followed by `ULift.up`. The target is evaluated at the terminal open subscheme. -/
theorem zariskiCohomologyComparisonLarge_zero (S : Scheme.{u}) (F : Scheme.QCoh S)
    (x : F.obj.val.obj (Opposite.op ⊤)) :
    letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
      HasExt.standard _
    Sheaf.H.equiv₀
        ((CategoryTheory.Sheaf.CoefficientUniverse.abelian.{u, u + 1, u, u + 1} S.smallZariskiTopology).obj
          ((zariskiAdditiveCoefficientFunctor S).obj F))
        (smallZariskiCohomologyTerminal S)
        ((zariskiCohomologyComparisonLarge S 0).app F
          (ULift.up (((RingedSpace.moduleSectionsEvaluationFunctor
            S.toRingedSpace ⊤).toRightDerivedZero.app F.obj).hom x))) =
      ULift.up (zariskiOpensUnitFunction S F (Opposite.op ⊤) x) := by
  letI : HasExt.{u + 2} (Sheaf S.smallZariskiTopology AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  let A := (zariskiAdditiveCoefficientFunctor S).obj F
  let y : Scheme.Modules.cohomology F.obj 0 :=
    ((RingedSpace.moduleSectionsEvaluationFunctor S.toRingedSpace ⊤).toRightDerivedZero.app F.obj).hom x
  change Sheaf.H.equiv₀ _ (smallZariskiCohomologyTerminal S)
    ((CategoryTheory.Sheaf.CoefficientUniverse.globalLiftMap S.smallZariskiTopology
      (smallZariskiCohomologyTerminal S) 0).app A
        (ULift.up ((zariskiGlobalCohomologyComparison S 0).app F y))) = _
  rw [CategoryTheory.Sheaf.CoefficientUniverse.globalLiftMap_sections]
  apply congrArg ULift.up
  change Sheaf.H.equiv₀ A (smallZariskiCohomologyTerminal S)
    (((Abelian.extFunctor 0).mapIso
      (Iso.op (GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger
        S.smallZariskiTopology _ (smallZariskiCohomologyTerminal S)).symm)).hom.app A
          ((zariskiCohomologyComparison S 0).app F y)) = _
  rw [CategoryTheory.Sheaf.CoefficientUniverse.globalTerminalComparison_sections]
  exact zariskiCohomologyComparison_zero S F x

noncomputable def zariskiCohomologyLinearComparison (S : Scheme.{u})
    (F : Scheme.QCoh S) (q : ℕ) :
    Scheme.Modules.cohomology F.obj q →ₗ[Γ(S, ⊤)]
      (smallZariskiModuleAdditiveSheaf S
        ((smallFunctor .zariski S).obj F).obj).H' q
          ((smallZariskiOpenFunctor S).obj ⊤) where
  toFun := (zariskiCohomologyComparison S q).app F
  map_add' := ((zariskiCohomologyComparison S q).app F).hom.map_add
  map_smul' := zariskiCohomologyComparison_smul S F q

noncomputable def zariskiGlobalCohomologyComparisonNative (S : Scheme.{u}) (q : ℕ) :
    schemeCohomologyFunctor S q ⟶
      smallFunctor .zariski S ⋙ ObjectProperty.ι
        (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S)) ⋙
        SheafOfModules.toSheaf (smallStructureSheaf .zariski S) ⋙
        Sheaf.functorH.{u, u} S.smallZariskiTopology q :=
  zariskiCohomologyComparison S q ≫
    Functor.whiskerLeft
      (smallFunctor .zariski S ⋙ ObjectProperty.ι
        (SheafOfModules.isQuasicoherent (smallStructureSheaf .zariski S)) ⋙
        SheafOfModules.toSheaf (smallStructureSheaf .zariski S))
      ((Abelian.extFunctor q).mapIso
        (Iso.op (GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger
          S.smallZariskiTopology ((smallZariskiOpenFunctor S).obj ⊤)
            (smallZariskiCohomologyTerminal S)).symm)).hom

theorem zariskiGlobalCohomologyComparisonNative_isIso (S : Scheme.{u}) (q : ℕ) :
    IsIso (zariskiGlobalCohomologyComparisonNative S q) := by
  letI := zariskiCohomologyComparison_isIso S q
  unfold zariskiGlobalCohomologyComparisonNative
  exact IsIso.comp_isIso' (zariskiCohomologyComparison_isIso S q)
    (Functor.isIso_whiskerLeft _ _)

/-- The original public invertibility theorem for global small-Zariski cohomology. -/
theorem zariskiGlobalCohomologyComparison_isIso (S : Scheme.{u}) (q : ℕ) :
    IsIso (zariskiGlobalCohomologyComparison S q) :=
  zariskiGlobalCohomologyComparisonNative_isIso S q

theorem cohomology_isomorphic_zariski (S : Scheme.{u}) (F : S.Modules)
    [F.IsQuasicoherent] (q : ℕ) :
    IsIsomorphic
      ((forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}).obj
        (Scheme.Modules.cohomology F q))
      ((Sheaf.functorH.{u, u} S.smallZariskiTopology q).obj
        ((SheafOfModules.toSheaf (smallStructureSheaf .zariski S)).obj
          (small .zariski S F))) := by
  letI := zariskiGlobalCohomologyComparisonNative_isIso S q
  exact ⟨(asIso (zariskiGlobalCohomologyComparisonNative S q)).app
    ⟨F, inferInstance⟩⟩

/-- Canonical big-site comparison contract in the standard lifted universe.

This compatibility contract is a consequence of the specified comparison. -/
theorem cohomologyComparison_big_large_exists
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) :
    Nonempty (largeSchemeCohomologyFunctor S q ≅
      largeBigSiteCohomologyFunctor τ S q) :=
  ⟨cohomologyIso_big_large τ S q⟩

/-- Canonical small-site comparison contract in the standard lifted universe. -/
theorem cohomologyComparison_small_large_exists
    (σ : SmallStandardTopology) (S : Scheme.{u}) (q : ℕ) :
    Nonempty (largeSchemeCohomologyFunctor S q ≅
      largeSmallSiteCohomologyFunctor σ S q) :=
  ⟨cohomologyIso_small_large σ S q⟩

/-- Objectwise form of the lifted canonical big-site comparison. -/
theorem cohomology_isomorphic_big_large
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
    (q : ℕ) :
    IsIsomorphic
      ((largeSchemeCohomologyFunctor S q).obj ⟨F, inferInstance⟩)
      ((largeBigSiteCohomologyFunctor τ S q).obj ⟨F, inferInstance⟩) :=
  ⟨(cohomologyIso_big_large τ S q).app ⟨F, inferInstance⟩⟩

/-- Objectwise form of the lifted canonical small-site comparison. -/
theorem cohomology_isomorphic_small_large
    (σ : SmallStandardTopology) (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
    (q : ℕ) :
    IsIsomorphic
      ((largeSchemeCohomologyFunctor S q).obj ⟨F, inferInstance⟩)
      ((largeSmallSiteCohomologyFunctor σ S q).obj ⟨F, inferInstance⟩) :=
  ⟨(cohomologyIso_small_large σ S q).app ⟨F, inferInstance⟩⟩

/-- Structure-sheaf specialization in the standard lifted coefficient universe. -/
theorem structureSheaf_cohomology_isomorphic_big_large
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ) :
    IsIsomorphic
      ((largeSchemeCohomologyFunctor S q).obj
        ⟨(SheafOfModules.unit S.ringCatSheaf : S.Modules), inferInstance⟩)
      ((largeBigSiteCohomologyFunctor τ S q).obj
        ⟨(SheafOfModules.unit S.ringCatSheaf : S.Modules), inferInstance⟩) :=
  cohomology_isomorphic_big_large τ S
    (SheafOfModules.unit S.ringCatSheaf : S.Modules) q

/-- Scheme cohomology of a quasi-coherent module agrees with cohomology of its
associated additive sheaf on each standard big site. -/
theorem cohomology_isomorphic_big
    (τ : StandardTopology) (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
    (q : ℕ) [HasSheafify (τ.overTopology S) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (τ.overTopology S) AddCommGrpCat.{u})] :
    IsIsomorphic
      ((forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}).obj
        (Scheme.Modules.cohomology F q))
      ((Sheaf.functorH (τ.overTopology S) q).obj
        ((SheafOfModules.toSheaf (bigStructureSheaf τ S)).obj (big τ S F))) := sorry

/-- Scheme cohomology of the structure sheaf agrees with cohomology of its
associated additive sheaf on each standard big site. -/
theorem structureSheaf_cohomology_isomorphic_big
    (τ : StandardTopology) (S : Scheme.{u}) (q : ℕ)
    [HasSheafify (τ.overTopology S) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (τ.overTopology S) AddCommGrpCat.{u})] :
    IsIsomorphic
      ((forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}).obj
        (Scheme.Modules.cohomology (SheafOfModules.unit S.ringCatSheaf : S.Modules) q))
      ((Sheaf.functorH (τ.overTopology S) q).obj
        ((SheafOfModules.toSheaf (bigStructureSheaf τ S)).obj
          (big τ S (SheafOfModules.unit S.ringCatSheaf : S.Modules)))) :=
  cohomology_isomorphic_big τ S (SheafOfModules.unit S.ringCatSheaf : S.Modules) q

/-- Scheme cohomology of a quasi-coherent module agrees with cohomology of its
associated additive sheaf on the small Zariski or small étale site. -/
theorem cohomology_isomorphic_small
    (σ : SmallStandardTopology) (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]
    (q : ℕ) [HasSheafify (σ.topology S) AddCommGrpCat.{u}]
    [HasExt.{u} (Sheaf (σ.topology S) AddCommGrpCat.{u})] :
    IsIsomorphic
      ((forget₂ (ModuleCat Γ(S, ⊤)) AddCommGrpCat.{u}).obj
        (Scheme.Modules.cohomology F q))
      ((Sheaf.functorH (σ.topology S) q).obj
        ((SheafOfModules.toSheaf (smallStructureSheaf σ S)).obj (small σ S F))) := by
  cases σ with
  | zariski => exact cohomology_isomorphic_zariski S F q
  | etale => sorry

end AlgebraicGeometry.Scheme.AssociatedModule
