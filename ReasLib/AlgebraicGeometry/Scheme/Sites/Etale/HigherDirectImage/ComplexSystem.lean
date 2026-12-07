module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage.Complex
public import ReasLib.CategoryTheory.Category.PreorderWithAdjoinedIdentities
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.FilteredColimit
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Definition

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

namespace HigherDirectImage

namespace ComplexSystem

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (DX DS : OrderDual I ⥤ Scheme.{u})
variable [∀ i : I, HasSheafify (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasSheafify (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I,
    HasDerivedCategory (Sheaf (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ i : I,
    HasDerivedCategory (Sheaf (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T)
    (G : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
    (smallEtalePullback f).op.HasLeftKanExtension G]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T),
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      T.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T),
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      T.smallEtaleTopology U.smallEtaleTopology).Additive]
variable [∀ {i j : I} (hij : i ≤ j),
    IsAffineHom (OrderDualInverseSystem.transitionMap DX hij)]
variable [∀ {i j : I} (hij : i ≤ j),
    IsAffineHom (OrderDualInverseSystem.transitionMap DS hij)]
variable (g : ∀ i : I, DX.obj (OrderDual.toDual i) ⟶ DS.obj (OrderDual.toDual i))
variable (hg : ∀ {i j : I} (hij : i ≤ j),
    OrderDualInverseSystem.transitionMap DX hij ≫ g i =
      g j ≫ OrderDualInverseSystem.transitionMap DS hij)
variable [∀ i : I, QuasiCompact (g i)]
variable [∀ i : I, QuasiSeparated (g i)]
variable (cX : Cone DX) (cS : Cone DS)
variable (gX : cX.pt ⟶ cS.pt)
variable (hgX : ∀ i : I,
    cX.π.app (OrderDual.toDual i) ≫ g i = gX ≫ cS.π.app (OrderDual.toDual i))
variable [HasSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify cS.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify cS.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasDerivedCategory (Sheaf cX.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf cS.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable [((smallEtalePullback gX).sheafPushforwardContinuous AddCommGrpCat.{u}
    cS.pt.smallEtaleTopology cX.pt.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((smallEtalePullback gX).sheafPushforwardContinuous AddCommGrpCat.{u}
        cS.pt.smallEtaleTopology cX.pt.smallEtaleTopology))
    (HomologicalComplex.quasiIso
      (Sheaf cX.pt.smallEtaleTopology AddCommGrpCat.{u}) (up ℤ))]
variable [∀ i : I, Functor.HasRightDerivedFunctor
    (RightDerived.Cochain.toDerived
      ((smallEtalePullback (g i)).sheafPushforwardContinuous AddCommGrpCat.{u}
        (DS.obj (OrderDual.toDual i)).smallEtaleTopology
        (DX.obj (OrderDual.toDual i)).smallEtaleTopology))
    (HomologicalComplex.quasiIso
      (Sheaf (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}) (up ℤ))]
variable (F : AbelianSheafComplexSystem DX) (p : ℤ)

/-- The degree-`p` total-derived higher direct image at a stage. -/
def stage (i : I) : Sheaf (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u} :=
  Complex.value (g i) (F.obj i) p

/-- The stage higher direct image pulled back to the limit base. -/
def pullbackStage (i : I) : Sheaf cS.pt.smallEtaleTopology AddCommGrpCat.{u} :=
  (conePullback DS cS i).obj (stage DX DS g F p i)

/-- The derived base-change transition between two stage higher direct images. -/
def transition {i j : I} (hij : i ≤ j) :
    pullbackStage DX DS g cS F p i ⟶ pullbackStage DX DS g cS F p j :=
  (conePullbackCompIso DS cS hij).inv.app _ ≫
    (conePullback DS cS j).map
      (Complex.baseChange (g i) (g j)
        (OrderDualInverseSystem.transitionMap DX hij)
        (OrderDualInverseSystem.transitionMap DS hij) (hg hij) (F.obj i) p ≫
        Complex.map (g j) (F.transition hij) p)

/-- Derived higher-direct-image transitions compose through every intermediate stage. -/
theorem transition_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    transition DX DS g hg cS F p (le_trans hij hjk) =
      transition DX DS g hg cS F p hij ≫ transition DX DS g hg cS F p hjk := sorry

/-- The identity-adjoined diagram of pulled-back derived higher direct images. -/
def diagram :
    PreorderWithAdjoinedIdentities I ⥤ Sheaf cS.pt.smallEtaleTopology AddCommGrpCat.{u} :=
  PreorderWithAdjoinedIdentities.lift
    (pullbackStage DX DS g cS F p)
    (fun {_ _} hij => transition DX DS g hg cS F p hij)
    (fun {_ _ _} hij hjk => transition_comp DX DS g hg cS F p hij hjk)

/-- The object of the identity-adjoined diagram at an original index. -/
theorem diagram_obj (i : I) :
    (diagram DX DS g hg cS F p).obj i = pullbackStage DX DS g cS F p i := rfl

variable [HasColimit (AbelianSheafComplexSystem.inverseImageComplexDiagram (D := DX) cX F)]

/-- The stage map into the higher direct image of the inverse-image colimit. -/
def stageMap (i : I) :
    pullbackStage DX DS g cS F p i ⟶
      Complex.value gX
        (AbelianSheafComplexSystem.colimitInverseImageComplex cX F) p :=
  Complex.baseChange (g i) gX (cX.π.app (OrderDual.toDual i))
      (cS.π.app (OrderDual.toDual i)) (hgX i) (F.obj i) p ≫
    Complex.map gX
      (AbelianSheafComplexSystem.colimitInverseImageComplex_ι cX F i) p

/-- The stage maps are compatible with all supplied transition maps. -/
theorem stageMap_naturality {i j : I} (hij : i ≤ j) :
    transition DX DS g hg cS F p hij ≫ stageMap DX DS g cX cS gX hgX F p j =
      stageMap DX DS g cX cS gX hgX F p i := sorry

/-- The compatible stage maps form a cocone over the identity-adjoined diagram. -/
def cocone : Cocone (diagram DX DS g hg cS F p) :=
  let compatibility : ∀ {i j : PreorderWithAdjoinedIdentities I} (arrow : i ⟶ j),
      (diagram DX DS g hg cS F p).map arrow ≫
          stageMap DX DS g cX cS gX hgX F p j =
        stageMap DX DS g cX cS gX hgX F p i :=
    (PreorderWithAdjoinedIdentities.lift_cocone_iff
      (pullbackStage DX DS g cS F p)
      (fun {_ _} hij => transition DX DS g hg cS F p hij)
      (fun {_ _ _} hij hjk => transition_comp DX DS g hg cS F p hij hjk)
      (Complex.value gX
        (AbelianSheafComplexSystem.colimitInverseImageComplex cX F) p)
      (stageMap DX DS g cX cS gX hgX F p)).mpr
      (fun {_ _} hij => stageMap_naturality DX DS g hg cX cS gX hgX F p hij)
  { pt := Complex.value gX
      (AbelianSheafComplexSystem.colimitInverseImageComplex cX F) p
    ι :=
      { app := stageMap DX DS g cX cS gX hgX F p
        naturality := fun i _ arrow =>
          (compatibility arrow).trans
            (Category.comp_id (stageMap DX DS g cX cS gX hgX F p i)).symm } }

variable [HasColimit (diagram DX DS g hg cS F p)]

/-- The canonical colimit comparison for derived higher direct images. -/
def comparison :
    colimit (diagram DX DS g hg cS F p) ⟶
      Complex.value gX
        (AbelianSheafComplexSystem.colimitInverseImageComplex cX F) p :=
  colimit.desc (diagram DX DS g hg cS F p)
    (cocone DX DS g hg cX cS gX hgX F p)

/-- The colimit comparison restricts to its named stage map on every summand. -/
theorem comparison_ι (i : I) :
    colimit.ι (diagram DX DS g hg cS F p) i ≫
        comparison DX DS g hg cX cS gX hgX F p =
      stageMap DX DS g cX cS gX hgX F p i :=
  colimit.ι_desc (cocone DX DS g hg cX cS gX hgX F p) i

/-- Uniform bounded-below affine-transition systems have isomorphic derived colimit comparison. -/
theorem isIso_comparison
    (hcX : IsLimit cX) (hcS : IsLimit cS)
    (hF : ∀ i, (F.obj i).IsStrictlyGE a) :
    IsIso (comparison DX DS g hg cX cS gX hgX F p) := sorry

end ComplexSystem


namespace ModuleComplexColimit

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [CommRing Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
  Y.smallEtaleTopology X.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
  (RightDerived.Cochain.toDerived
    ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology))
  (HomologicalComplex.quasiIso
    (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ))]
set_option backward.isDefEq.respectTransparency false in
/-- The actual total derived module pushforward preserves every lower cohomological
bound. Resolve a strictly bounded-below representative by injectives with the same
bound, then use uniqueness of the total derived model. This needs no qcqs assumption. -/
theorem preservesDerivedLowerBounds :
    RightDerived.Cochain.PreservesDerivedLowerBounds
      ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
        Y.smallEtaleTopology X.smallEtaleTopology) := by
  let push := (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  letI : IsGrothendieckAbelian.{u} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{u} Λ)
  intro M a hM
  letI := hM
  obtain ⟨K, hK, ⟨eK⟩⟩ := M.exists_iso_Q_obj_of_isGE a
  obtain ⟨I, hI, _⟩ :=
    CochainComplex.InjectiveResolution.exists_strictlyGE_with_termwise_mono a hK
  letI := hI
  let T := Functor.KInjectiveModel.derived.{u} push
  let α := Functor.KInjectiveModel.unit.{u} push
  let e := Functor.rightDerivedUnique (RF := T) (RF' := RightDerived.Cochain.functor push)
    (α := α) (α'₂ := RightDerived.Cochain.unit push)
    (W := HomologicalComplex.quasiIso _ (up ℤ))
  letI : IsIso (α.app I.complex) := RightDerived.Homotopy.modelUnit_isIso push I.complex
  have he : α.app I.complex ≫ e.hom.app (DerivedCategory.Q.obj I.complex) =
      (RightDerived.Cochain.unit push).app I.complex := by
    simpa only [e, Functor.rightDerivedUnique, Functor.rightDerivedNatIso_hom,
      Iso.refl_hom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.id_comp] using NatTrans.congr_app
        (Functor.rightDerivedNatTrans_fac T (RightDerived.Cochain.functor push) α
          (RightDerived.Cochain.unit push) (HomologicalComplex.quasiIso _ (up ℤ))
          (𝟙 _)) I.complex
  letI : IsIso ((RightDerived.Cochain.unit push).app I.complex) := by
    rw [← he]
    infer_instance
  let eValue := (RightDerived.Cochain.functor push).mapIso eK ≪≫
    (RightDerived.Cochain.functor push).mapIso (asIso (DerivedCategory.Q.map I.ι)) ≪≫
      (asIso ((RightDerived.Cochain.unit push).app I.complex)).symm
  letI : ((RightDerived.Cochain.toDerived push).obj I.complex).IsGE a := by
    change (DerivedCategory.Q.obj
      ((push.mapHomologicalComplex (up ℤ)).obj I.complex)).IsGE a
    infer_instance
  exact DerivedCategory.TStructure.t.isGE_of_iso eValue.symm a

variable {J : Type u} [Category.{u} J]
variable (K : J ⥤ CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
variable [HasColimit K] (p : ℤ)

/-- The map induced by a stage injection for a fixed scheme morphism and general
module coefficients. The construction applies in particular to filtered diagrams. -/
abbrev stageMap (j : J) :=
  RightDerived.Cochain.colimitStageMap
    ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology) K p j

variable [HasColimit (K ⋙ Complex.moduleHomology f Λ p)]

/-- Canonical comparison for a diagram of module-sheaf complexes on a fixed
scheme. Its construction requires neither boundedness nor geometric hypotheses;
those hypotheses are needed for the separate invertibility assertion. -/
abbrev comparison :=
  RightDerived.Cochain.colimitComparison
    ((smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology) K p

/-- The comparison restricts to the actual stage map on every colimit injection. -/
@[reassoc]
theorem comparison_ι (j : J) :
    colimit.ι (K ⋙ Complex.moduleHomology f Λ p) j ≫ comparison f Λ K p =
      stageMap f Λ K p j :=
  RightDerived.Cochain.ι_colimitComparison _ K p j

set_option backward.isDefEq.respectTransparency false in
/-- For a qcqs morphism and arbitrary module coefficients, a common termwise
lower bound gives invertibility of the existing total-derived comparison in every
integer degree. The ordinary comparisons used here are the specified
`ModuleFilteredColimit.comparison`, not separately supplied isomorphisms. -/
theorem isIso_comparison [QuasiCompact f] [QuasiSeparated f] [IsFiltered J]
    (a : ℤ) (hK : ∀ j, (K.obj j).IsStrictlyGE a) :
    IsIso (comparison f Λ K p) := by
  let A := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)
  let push := (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u} Λ)
    Y.smallEtaleTopology X.smallEtaleTopology
  letI : IsGrothendieckAbelian.{u} A :=
    AlgebraicGeometry.Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology X (ModuleCat.{u} Λ)
  letI : HasColimitsOfSize.{u, u} A := IsGrothendieckAbelian.hasColimits A
  letI : HasColimitsOfShape J A := HasColimitsOfSize.has_colimits_of_shape J
  letI (D : J ⥤ A) : HasColimit D := HasColimitsOfShape.has_colimit D
  letI : HasExactColimitsOfShape J A := AB5OfSize.ofShape J
  letI : HasColimitsOfSize.{u, u} (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    IsGrothendieckAbelian.hasColimits _
  letI : HasColimitsOfShape J (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    HasColimitsOfSize.has_colimits_of_shape J
  letI (D : J ⥤ Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) : HasColimit D :=
    HasColimitsOfShape.has_colimit D
  letI : HasExactColimitsOfShape J (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    AB5OfSize.ofShape J
  letI : RightDerived.EverywhereDefined (Functor.Homotopy.toDerived push)
      (HomotopyCategory.quasiIso A (up ℤ)) :=
    Functor.KInjective.RightDerived.EverywhereDefined.of_kInjective_resolutions _ (fun L =>
      ⟨CochainComplex.KInjectiveResolution.mk
        ((CochainComplex.KInjectiveResolution.Construction.replacement.{u} A).obj L)
        (CochainComplex.KInjectiveResolution.Construction.replacement_isKInjective A L)
        ((CochainComplex.KInjectiveResolution.Construction.augmentation.{u} A).app L)
        (CochainComplex.KInjectiveResolution.Construction.augmentation_quasiIso A L)⟩)
  letI : (RightDerived.KInjective.functor push).IsRightDerivedFunctor
      (RightDerived.KInjective.unit push) (HomologicalComplex.quasiIso A (up ℤ)) :=
    RightDerived.KInjective.isRightDerived push
  let e := Functor.rightDerivedUnique
    (RF := RightDerived.KInjective.functor push) (RF' := RightDerived.Cochain.functor push)
    (α := RightDerived.KInjective.unit push) (α'₂ := RightDerived.Cochain.unit push)
    (W := HomologicalComplex.quasiIso A (up ℤ))
  letI : (RightDerived.Cochain.functor push).CommShift ℤ := Functor.CommShift.ofIso e ℤ
  letI : NatTrans.CommShift e.hom ℤ := Functor.CommShift.ofIso_compatibility e ℤ
  letI : (RightDerived.Cochain.functor push).IsTriangulated := Functor.isTriangulated_of_iso e
  let e := RightDerived.Cochain.commonLowerBoundColimitIso push K a p hK
    (preservesDerivedLowerBounds f Λ)
    (fun q D => ModuleFilteredColimit.comparison_isIso f Λ D q)
  have he : e.hom = comparison f Λ K p :=
    RightDerived.Cochain.colimitComparison_unique push K p e.hom
      (fun j => RightDerived.Cochain.ι_commonLowerBoundColimitIso push K a p hK
        (preservesDerivedLowerBounds f Λ)
        (fun q D => ModuleFilteredColimit.comparison_isIso f Λ D q) j)
  rw [← he]
  infer_instance

end ModuleComplexColimit

end HigherDirectImage

end AlgebraicGeometry.Scheme.Etale

end
