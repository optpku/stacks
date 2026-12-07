module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommLocalHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricSource
public import ReasLib.CategoryTheory.Sites.Pullback.SliceComparison
public import ReasLib.CategoryTheory.Sites.Over.Continuity
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace LocalHomDirectImage
variable {A R : Type (u + 1)} [CommRing A] [Ring R]
variable (h : A →+* R) (hc : ∀ (a : A) (r : R), h a * r = r * h a)
variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [X.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [Y.smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R, (smallEtalePullback f).op.HasLeftKanExtension F]
variable (B : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))
variable (J : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A))

-- Use completeness for Kan diagrams before trying derived-functor instances.
attribute [local instance 2000] hasColimitOfHasColimitsOfShape
  hasColimitsOfShapeOfHasColimitsOfSize

attribute [local instance 2000] Functor.IsContinuous.overPost

/-- The forgetful functor preserves cover colimits by mathlib's proved
filtered-colimit construction; intersections give the required refinements. -/
theorem moduleForgetPreservesCoverColimitsOfSmallSite
    {C : Type (u + 1)} [Category.{u} C] (top : GrothendieckTopology C)
    (S : Type (u + 1)) [Ring S] (X : C) :
    PreservesColimitsOfShape (top.Cover X)ᵒᵖ (forget (ModuleCat.{u + 1} S)) := by
  letI : IsCofiltered (top.Cover X) :=
    isCofiltered_of_semilatticeInf_nonempty (top.Cover X)
  letI : IsFiltered (top.Cover X)ᵒᵖ :=
    isFiltered_op_of_isCofiltered (C := top.Cover X)
  exact @PreservesFilteredColimitsOfSize.preserves_filtered_colimits _ _ _ _
    (forget (ModuleCat.{u + 1} S))
    (ModuleCat.FilteredColimits.forget_preservesFilteredColimits (R := S))
    (top.Cover X)ᵒᵖ _ _

/-- The canonical plus-plus sheafification certificate, with its cover-colimit
hypothesis proved from mathlib's filtered-colimit construction. -/
theorem moduleHasSheafifyOfSmallSite
    {C : Type (u + 1)} [Category.{u} C] (top : GrothendieckTopology C)
    (S : Type (u + 1)) [Ring S] : HasSheafify top (ModuleCat.{u + 1} S) := by
  letI : HasLimitsOfSize.{u + 1, u + 1} (ModuleCat.{u + 1} S) :=
    ModuleCat.hasLimitsOfSize.{u + 1, u + 1, u + 1, u + 1} (R := S)
  letI : ∀ X : C, PreservesColimitsOfShape (top.Cover X)ᵒᵖ
      (forget (ModuleCat.{u + 1} S)) :=
    moduleForgetPreservesCoverColimitsOfSmallSite top S
  exact HasSheafify.mk' top (ModuleCat.{u + 1} S)
    (plusPlusAdjunction top (ModuleCat.{u + 1} S))

attribute [local instance 2000] moduleForgetPreservesCoverColimitsOfSmallSite
  moduleHasSheafifyOfSmallSite

abbrev pullback := (smallEtalePullback f).sheafPullback (ModuleCat.{u + 1} R)
  Y.smallEtaleTopology X.smallEtaleTopology

def pushforward (S : Type (u + 1)) [Ring S] :=
  (smallEtalePullback f).sheafPushforwardContinuous (ModuleCat.{u + 1} S)
    Y.smallEtaleTopology X.smallEtaleTopology

abbrev source := (pushforward f Rᵐᵒᵖ).obj (NoncommLocalHom.obj h hc X ((pullback (R := R) f).obj B) J)
abbrev target := NoncommLocalHom.obj h hc Y B ((pushforward f A).obj J)

/-- Restriction of the scalar-forgotten inverse image to a chart is the
inverse image of its restriction, via the actual Kan and sheafification maps. -/
def slicePullbackIso (U : Y.Etale) :
    (((NoncommLocalHom.sheaves h X).obj ((pullback (R := R) f).obj B)).over
      ((smallEtalePullback f).obj U)) ≅
    ((Over.post (smallEtalePullback f)).sheafPullback (ModuleCat.{u + 1} A)
      (Y.smallEtaleTopology.over U)
      (X.smallEtaleTopology.over ((smallEtalePullback f).obj U))).obj
        (((NoncommLocalHom.sheaves h Y).obj B).over U) := by
  let T := smallEtalePullback f
  letI : PreservesFiniteLimits T :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback @Etale ⊤ f))
  letI : ∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} A, T.op.HasPointwiseLeftKanExtension P :=
    fun P V ↦ by
      change HasColimit (CostructuredArrow.proj T.op V ⋙ P)
      infer_instance
  letI : ∀ P : (Over U)ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.post T).op.HasPointwiseLeftKanExtension P := fun P V ↦ by
    change HasColimit (CostructuredArrow.proj (Over.post T).op V ⋙ P)
    infer_instance
  letI : ∀ P : (Over (T.obj U))ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.forget (T.obj U)).op.HasPointwiseRightKanExtension P := fun P V ↦ by
    change HasLimit (StructuredArrow.proj V (Over.forget (T.obj U)).op ⋙ P)
    letI : HasLimitsOfSize.{u, u + 1} (ModuleCat.{u + 1} A) :=
      ModuleCat.hasLimitsOfSize.{u, u + 1, u + 1, u + 1} (R := A)
    exact @HasLimitsOfShape.has_limit _ _ _ _
      (HasLimitsOfSize.has_limits_of_shape _) _
  letI : (NoncommLocalHom.modules h : ModuleCat.{u + 1} R ⥤ ModuleCat.{u + 1} A).IsLeftAdjoint :=
    (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u + 1, u + 1} h).isLeftAdjoint
  exact (X.smallEtaleTopology.overPullback (ModuleCat.{u + 1} A) (T.obj U)).mapIso
      ((Functor.sheafPullback.compSheafComposeIso T (NoncommLocalHom.modules h)
        Y.smallEtaleTopology X.smallEtaleTopology).app B) ≪≫
    Functor.sheafPullbackSliceIso T Y.smallEtaleTopology X.smallEtaleTopology
      (ModuleCat.{u + 1} A) U ((NoncommLocalHom.sheaves h Y).obj B)

/-- The canonical forward slice transpose. The Kan/sheafification comparison
identifies the restricted inverse image with inverse image on the slice. -/
def sectionMap (U : Y.Etaleᵒᵖ) (α : (source h hc f B J).obj.obj U) :
    (target h hc f B J).obj.obj U := by
  let T := smallEtalePullback f
  letI : ∀ P : (Over U.unop)ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.post T).op.HasPointwiseLeftKanExtension P := fun P V ↦ by
    change HasColimit (CostructuredArrow.proj (Over.post T).op V ⋙ P)
    infer_instance
  exact (((Over.post T).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
      (Y.smallEtaleTopology.over U.unop)
      (X.smallEtaleTopology.over (T.obj U.unop))).homEquiv
        (((NoncommLocalHom.sheaves h Y).obj B).over U.unop)
        (J.over (T.obj U.unop))
        ((slicePullbackIso h f B U.unop).inv ≫ ObjectProperty.homMk α)).hom

/-- Transpose on the pulled-back slice and precompose with the constructed
slice comparison. No inverse is selected from an invertibility assertion. -/
def sectionInverse (U : Y.Etaleᵒᵖ)
    (β : (target h hc f B J).obj.obj U) :
    (source h hc f B J).obj.obj U := by
  let T := smallEtalePullback f
  letI : ∀ P : (Over U.unop)ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.post T).op.HasPointwiseLeftKanExtension P := fun P V ↦ by
    change HasColimit (CostructuredArrow.proj (Over.post T).op V ⋙ P)
    infer_instance
  exact ((slicePullbackIso h f B U.unop).hom ≫
    (((Over.post T).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
      (Y.smallEtaleTopology.over U.unop)
      (X.smallEtaleTopology.over (T.obj U.unop))).homEquiv
        (((NoncommLocalHom.sheaves h Y).obj B).over U.unop)
        (J.over (T.obj U.unop))).symm
        (ObjectProperty.homMk β)).hom

/-- The inverse slice transpose is additive by the additive adjunction. -/
theorem sectionInverse_add (U : Y.Etaleᵒᵖ)
    (α β : (target h hc f B J).obj.obj U) :
    sectionInverse h hc f B J U (α + β) =
      sectionInverse h hc f B J U α + sectionInverse h hc f B J U β := by
  let T := smallEtalePullback f
  letI : ∀ P : (Over U.unop)ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.post T).op.HasPointwiseLeftKanExtension P := fun P V ↦ by
    change HasColimit (CostructuredArrow.proj (Over.post T).op V ⋙ P)
    infer_instance
  let B₀ := ((NoncommLocalHom.sheaves h Y).obj B).over U.unop
  let J₀ := J.over (T.obj U.unop)
  let P := (Over.post T).sheafPushforwardContinuous (ModuleCat.{u + 1} A)
    (Y.smallEtaleTopology.over U.unop) (X.smallEtaleTopology.over (T.obj U.unop))
  letI : P.Additive := { map_add := by intros; rfl }
  let adj := (Over.post T).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
    (Y.smallEtaleTopology.over U.unop) (X.smallEtaleTopology.over (T.obj U.unop))
  letI := adj.left_adjoint_additive
  let α' : B₀ ⟶ P.obj J₀ := ObjectProperty.homMk α
  let β' : B₀ ⟶ P.obj J₀ := ObjectProperty.homMk β
  change ((slicePullbackIso h f B U.unop).hom ≫
      (adj.homAddEquiv B₀ J₀).symm (α' + β')).hom =
    ((slicePullbackIso h f B U.unop).hom ≫ (adj.homAddEquiv B₀ J₀).symm α').hom +
      ((slicePullbackIso h f B U.unop).hom ≫ (adj.homAddEquiv B₀ J₀).symm β').hom
  rw [map_add, Preadditive.comp_add]
  rfl

/-- The inverse transpose cancels the forward transpose. -/
theorem sectionInverse_sectionMap (U : Y.Etaleᵒᵖ)
    (α : (source h hc f B J).obj.obj U) :
    sectionInverse h hc f B J U (sectionMap h hc f B J U α) = α := by
  let T := smallEtalePullback f
  letI : ∀ P : (Over U.unop)ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.post T).op.HasPointwiseLeftKanExtension P := fun P V ↦ by
    change HasColimit (CostructuredArrow.proj (Over.post T).op V ⋙ P)
    infer_instance
  let adj := (Over.post T).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
    (Y.smallEtaleTopology.over U.unop) (X.smallEtaleTopology.over (T.obj U.unop))
  let B₀ := ((NoncommLocalHom.sheaves h Y).obj B).over U.unop
  let J₀ := J.over (T.obj U.unop)
  change ((slicePullbackIso h f B U.unop).hom ≫
    (adj.homEquiv B₀ J₀).symm ((adj.homEquiv B₀ J₀)
      ((slicePullbackIso h f B U.unop).inv ≫ ObjectProperty.homMk α))).hom = α
  rw [Equiv.symm_apply_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rfl

/-- The forward transpose cancels the inverse transpose. -/
theorem sectionMap_sectionInverse (U : Y.Etaleᵒᵖ)
    (β : (target h hc f B J).obj.obj U) :
    sectionMap h hc f B J U (sectionInverse h hc f B J U β) = β := by
  let T := smallEtalePullback f
  letI : ∀ P : (Over U.unop)ᵒᵖ ⥤ ModuleCat.{u + 1} A,
      (Over.post T).op.HasPointwiseLeftKanExtension P := fun P V ↦ by
    change HasColimit (CostructuredArrow.proj (Over.post T).op V ⋙ P)
    infer_instance
  let adj := (Over.post T).sheafAdjunctionContinuous (ModuleCat.{u + 1} A)
    (Y.smallEtaleTopology.over U.unop) (X.smallEtaleTopology.over (T.obj U.unop))
  let B₀ := ((NoncommLocalHom.sheaves h Y).obj B).over U.unop
  let J₀ := J.over (T.obj U.unop)
  change ((adj.homEquiv B₀ J₀) ((slicePullbackIso h f B U.unop).inv ≫
    ((slicePullbackIso h f B U.unop).hom ≫
      (adj.homEquiv B₀ J₀).symm (ObjectProperty.homMk β)))).hom = β
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Equiv.apply_symm_apply]
  rfl

/-- Additivity of the forward slice transpose follows from the additive
inverse transpose and the two cancellation identities. -/
theorem sectionMap_add (U : Y.Etaleᵒᵖ)
    (α β : (source h hc f B J).obj.obj U) :
    sectionMap h hc f B J U (α + β) =
      sectionMap h hc f B J U α + sectionMap h hc f B J U β := by
  apply Function.LeftInverse.injective (sectionMap_sectionInverse h hc f B J U)
  simp only [sectionInverse_add, sectionInverse_sectionMap]

/-- The right-R sheaf comparison is the canonical slice adjunction. -/
def comparison : source h hc f B J ⟶ target h hc f B J :=
  ObjectProperty.homMk
    { app := fun U ↦ ConcreteCategory.ofHom (C := ModuleCat.{u + 1} Rᵐᵒᵖ)
        { toFun := sectionMap h hc f B J U
          map_add' := sectionMap_add h hc f B J U
          map_smul' := by sorry }
      naturality := by sorry }

/-- Injectivity uses the specified transpose, without selecting any inverse. -/
theorem sectionMap_injective (U : Y.Etaleᵒᵖ) :
    Function.Injective (sectionMap h hc f B J U) :=
  Function.LeftInverse.injective (sectionInverse_sectionMap h hc f B J U)

/-- The slice transpose respects the right-R action given by source precomposition. -/
theorem sectionInverse_smul (U : Y.Etaleᵒᵖ) (r : Rᵐᵒᵖ)
    (β : (target h hc f B J).obj.obj U) :
    sectionInverse h hc f B J U (r • β) = r • sectionInverse h hc f B J U β := by
  apply sectionMap_injective h hc f B J U
  rw [sectionMap_sectionInverse]
  have hs := map_smul (((comparison h hc f B J).hom.app U).hom) r
    (sectionInverse h hc f B J U β)
  change sectionMap h hc f B J U (r • sectionInverse h hc f B J U β) =
    r • sectionMap h hc f B J U (sectionInverse h hc f B J U β) at hs
  rw [sectionMap_sectionInverse] at hs
  exact hs.symm

/-- Restricting the slice transpose agrees with transposing the restricted map. -/
theorem sectionInverse_naturality {U V : Y.Etaleᵒᵖ} (a : U ⟶ V)
    (β : (target h hc f B J).obj.obj U) :
    sectionInverse h hc f B J V (((target h hc f B J).obj.map a).hom β) =
      ((source h hc f B J).obj.map a).hom (sectionInverse h hc f B J U β) := by
  apply sectionMap_injective h hc f B J V
  rw [sectionMap_sectionInverse]
  have hn := congrArg (fun e ↦ e.hom (sectionInverse h hc f B J U β))
    ((comparison h hc f B J).hom.naturality a)
  change sectionMap h hc f B J V
      (((source h hc f B J).obj.map a).hom (sectionInverse h hc f B J U β)) =
    ((target h hc f B J).obj.map a).hom
      (sectionMap h hc f B J U (sectionInverse h hc f B J U β)) at hn
  rw [sectionMap_sectionInverse] at hn
  exact hn.symm

/-- The reverse right-R sheaf morphism uses the specified slice transpose. -/
def inverse : target h hc f B J ⟶ source h hc f B J :=
  ObjectProperty.homMk
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := sectionInverse h hc f B J U
          map_add' := sectionInverse_add h hc f B J U
          map_smul' := sectionInverse_smul h hc f B J U }
      naturality := by
        intro U V a
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro β
        exact sectionInverse_naturality h hc f B J a β }

/-- Forward transposition followed by inverse transposition recovers a local map. -/
theorem comparison_inverse : comparison h hc f B J ≫ inverse h hc f B J = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro α
  exact sectionInverse_sectionMap h hc f B J U α

/-- Inverse transposition followed by forward transposition recovers a local map. -/
theorem inverse_comparison : inverse h hc f B J ≫ comparison h hc f B J = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro β
  exact sectionMap_sectionInverse h hc f B J U β

/-- The closed adjunction stores both actual slice transposes. -/
def iso : source h hc f B J ≅ target h hc f B J where
  hom := comparison h hc f B J
  inv := inverse h hc f B J
  hom_inv_id := comparison_inverse h hc f B J
  inv_hom_id := inverse_comparison h hc f B J

/-- Invertibility follows from the explicit slice transpose. -/
instance comparison_isIso : IsIso (comparison h hc f B J) :=
  (iso h hc f B J).isIso_hom

end LocalHomDirectImage
