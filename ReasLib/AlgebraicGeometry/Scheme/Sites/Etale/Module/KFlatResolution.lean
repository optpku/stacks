module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.BoundedAbove
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Stalk
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Functor
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Colimit
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Isomorphism
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.QuasiIso
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Localization.Prod

/-!
# Fixed coefficient cell resolutions on the small étale site

The cell construction in this file is the fixed coefficient specialization of
`PresheafOfModules.CellReplacement`.  All maps are induced by the displayed
cell tower; no resolution-existence choice is used.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape
open CategoryTheory.MonoidalCategory
open scoped ZeroObject

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u

namespace AlgebraicGeometry.Scheme.Etale.Module.KFlatResolution

variable {Λ : Type u} [CommRing Λ] (X : Scheme.{u})

/-- The constant ring presheaf on the small étale site. -/
abbrev coefficientRing (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    X.Etaleᵒᵖ ⥤ RingCat.{u} :=
  (Functor.const X.Etaleᵒᵖ).obj (RingCat.of Λ)

/-- Complexes of modules over the fixed coefficient ring presheaf. -/
abbrev PresheafComplex (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :=
  CochainComplex (PresheafOfModules.{u} (coefficientRing X Λ)) ℤ

/-- The actual functorial cell replacement, inherited from the displayed tower. -/
noncomputable abbrev presheafFunctor (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    PresheafComplex X Λ ⥤ PresheafComplex X Λ :=
  PresheafOfModules.CellReplacement.functor (R := coefficientRing X Λ)

/-- The canonical augmentation of the displayed cell replacement. -/
noncomputable abbrev presheafAugmentation (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :
    presheafFunctor X Λ ⟶ 𝟭 (PresheafComplex X Λ) :=
  PresheafOfModules.CellReplacement.augmentationNatTrans
    (R := coefficientRing X Λ)

/-- The fixed coefficient resolution of a complex, before sheafification. -/
noncomputable abbrev presheafResolution (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (K : PresheafComplex X Λ) : PresheafComplex X Λ :=
  (presheafFunctor X Λ).obj K

/-- The canonical augmentation at a fixed complex. -/
noncomputable abbrev presheafResolutionAugmentation (X : Scheme.{u}) (Λ : Type u) [CommRing Λ]
    (K : PresheafComplex X Λ) :
    presheafResolution X Λ K ⟶ K :=
  (presheafAugmentation X Λ).app K

/-- The existing cell augmentation is a quasi-isomorphism before sheafification. -/
theorem presheafResolution_quasiIso (K : PresheafComplex X Λ) :
    QuasiIso (presheafResolutionAugmentation X Λ K) :=
  PresheafOfModules.CellReplacement.augmentation_quasiIso K

/-- The fixed-coefficient augmentation reuses the displayed cell owner's epi. -/
theorem presheafResolution_epi
    (G : PresheafComplex X Λ) (n : ℤ) :
    Epi ((presheafResolutionAugmentation X Λ G).f n) := by
  change Epi ((PresheafOfModules.CellReplacement.augmentation G).f n)
  infer_instance

/-- The actual stage terms have free sections; no freeness of sheafified sections is asserted. -/
theorem stage_sections_free (K : PresheafComplex X Λ) (s : ℕ) (n : ℤ) (U : X.Etaleᵒᵖ) :
    Module.Free (Λ)
      (((PresheafOfModules.CellReplacement.stage K s).complex.X n).obj U) := by
  induction s with
  | zero =>
      let E := HomologicalComplex.eval (PresheafOfModules.{u} (coefficientRing X Λ)) (ComplexShape.up ℤ) n ⋙
        PresheafOfModules.evaluation (coefficientRing X Λ) U
      letI : Subsingleton ((E.obj 0) : ModuleCat (Λ)) :=
        ModuleCat.subsingleton_of_isZero (E.map_isZero (isZero_zero _))
      change Module.Free (Λ) (E.obj 0)
      infer_instance
  | succ s ih =>
      let P := (PresheafOfModules.CellReplacement.stage K s).complex.X n
      let Q := PresheafOfModules.CellReplacement.freeCells
        (PresheafOfModules.CellReplacement.stage K s).augmentation n
      letI : Module.Free (Λ) (P.obj U) := ih
      letI : Module.Free (Λ) (Q.obj U) := by
        change Module.Free (Λ)
          (((PresheafOfModules.CellReplacement.cells
            (PresheafOfModules.CellReplacement.stage K s).augmentation n).obj U)
              →₀ Λ)
        infer_instance
      letI : PreservesBinaryBiproducts (PresheafOfModules.evaluation.{u} (coefficientRing X Λ) U) :=
        preservesBinaryBiproducts_of_preservesBinaryCoproducts _
      letI : PreservesBinaryBiproduct P Q (PresheafOfModules.evaluation.{u} (coefficientRing X Λ) U) :=
        PreservesBinaryBiproducts.preserves
      let e := (PresheafOfModules.evaluation.{u} (coefficientRing X Λ) U).mapBiprod P Q ≪≫
        ModuleCat.biprodIsoProd (P.obj U) (Q.obj U)
      exact Module.Free.of_equiv' (inferInstance : Module.Free Λ (P.obj U × Q.obj U))
        e.symm.toLinearEquiv

section RawPresentation

universe v w

variable (C : Type v) [Category.{w} C] (Λ : Type u) [CommRing Λ]


/- The canonical owner for the raw fixed-coefficient presentation is the
  explicit identity-on-sections equivalence in `Sheaf.Constant`.  These local
  names only specialize that owner to the universe used by the étale leaf. -/
abbrev toRingPresheaf : (Cᵒᵖ ⥤ ModuleCat.{u} Λ) ⥤
    PresheafOfModules.{u} ((Functor.const Cᵒᵖ).obj (RingCat.of Λ)) :=
  CategoryTheory.Sheaf.ConstantModule.Presheaf.fromFunctor (C := C) (Λ := Λ)

abbrev fromRingPresheaf :
    PresheafOfModules.{u} ((Functor.const Cᵒᵖ).obj (RingCat.of Λ)) ⥤
      (Cᵒᵖ ⥤ ModuleCat.{u} Λ) :=
  CategoryTheory.Sheaf.ConstantModule.Presheaf.toFunctor (C := C) (Λ := Λ)

instance : (toRingPresheaf C Λ).Additive where
  map_add := by intros; rfl

instance : (fromRingPresheaf C Λ).Additive where
  map_add := by intros; rfl

/-- The raw presentation returns the original sections and restrictions, by identity maps. -/
def presentationCounit : toRingPresheaf C Λ ⋙ fromRingPresheaf C Λ ≅ 𝟭 _ :=
  NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro U V f
    ext x
    rfl)) (by intro F G a; ext U x; rfl)

/-- The two presentations are equivalent by the identity on every section.
Both directions and both comparison maps are explicit. -/
def presentationEquivalence : (Cᵒᵖ ⥤ ModuleCat.{u} Λ) ≌
    PresheafOfModules.{u} ((Functor.const Cᵒᵖ).obj (RingCat.of Λ)) where
  functor := toRingPresheaf C Λ
  inverse := fromRingPresheaf C Λ
  unitIso := (presentationCounit C Λ).symm
  counitIso := NatIso.ofComponents (fun M ↦ PresheafOfModules.isoMk
    (fun _ ↦ Iso.refl _) (by intro U V f; ext x; rfl))
    (by intro M N a; ext U x; rfl)

instance : (toRingPresheaf C Λ).IsEquivalence :=
  (presentationEquivalence C Λ).isEquivalence_functor

instance : (fromRingPresheaf C Λ).IsEquivalence :=
  (presentationEquivalence C Λ).isEquivalence_inverse

end RawPresentation

/-- Complexes in the original fixed-coefficient sheaf category, with no coefficient lift. -/
abbrev Complex (X : Scheme.{u}) (Λ : Type u) [CommRing Λ] :=
  CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ

local instance moduleSmallAB5 : AB5OfSize.{0, 0} (ModuleCat.{u} Λ) :=
  AB5OfSize_of_univLE.{0, 0, u, u} _

variable (Λ)
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]

/-- The raw presentation of the underlying sheaf complex. -/
def underlyingFunctor : Complex X Λ ⥤ PresheafComplex X Λ :=
  ((sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ⋙
    toRingPresheaf X.Etale Λ).mapHomologicalComplex (up ℤ)

/-- Realization uses the original ModuleCat-valued sheafification, not ringed-site modules. -/
def realization : PresheafOfModules.{u} (coefficientRing X Λ) ⥤
    Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ) :=
  fromRingPresheaf X.Etale Λ ⋙ presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)

instance : (realization Λ X).Additive := inferInstanceAs
  (fromRingPresheaf X.Etale Λ ⋙
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).Additive

instance realization_isLeftAdjoint : (realization Λ X).IsLeftAdjoint := inferInstanceAs
  (fromRingPresheaf X.Etale Λ ⋙
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).IsLeftAdjoint

instance realization_preservesFiniteLimits : PreservesFiniteLimits (realization Λ X) :=
  inferInstanceAs (PreservesFiniteLimits (fromRingPresheaf X.Etale Λ ⋙
    presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))

/-- The actual cochain replacement functor: raw presentation, cell tower, then sheafification. -/
def functor : Complex X Λ ⥤ Complex X Λ :=
  underlyingFunctor Λ X ⋙ presheafFunctor X Λ ⋙
    (realization Λ X).mapHomologicalComplex (up ℤ)

/-- Realizing an underlying complex maps back by the specified sheafification counit. -/
def realizationCounit : underlyingFunctor Λ X ⋙
    (realization Λ X).mapHomologicalComplex (up ℤ) ⟶ 𝟭 (Complex X Λ) where
  app K :=
    { f := fun n ↦
        (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).counit.app (K.X n)
      comm' := fun i j _ ↦
        ((sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).counit.naturality
          (K.d i j)).symm }
  naturality := by
    intro K L f
    ext n : 1
    exact (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).counit.naturality
      (f.f n)

/-- Natural augmentation, obtained by sheafifying the actual cell augmentation and
then applying the original sheafification counit. -/
def augmentation : functor Λ X ⟶ 𝟭 (Complex X Λ) :=
  Functor.whiskerLeft (underlyingFunctor Λ X)
    (Functor.whiskerRight (presheafAugmentation X Λ)
      ((realization Λ X).mapHomologicalComplex (up ℤ))) ≫ realizationCounit Λ X

/-- The actual replacement of a fixed-coefficient sheaf complex. -/
abbrev resolution (K : Complex X Λ) : Complex X Λ := (functor Λ X).obj K

/-- Its specified augmentation to the original input. -/
abbrev resolutionAugmentation (K : Complex X Λ) : resolution Λ X K ⟶ K :=
  (augmentation Λ X).app K

/-- A term is obtained by the original ModuleCat-valued sheafification. -/
@[simp]
theorem resolution_X (K : Complex X Λ) (n : ℤ) :
    (resolution Λ X K).X n = (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).obj
      ((fromRingPresheaf X.Etale Λ).obj
        ((presheafResolution X Λ ((underlyingFunctor Λ X).obj K)).X n)) := rfl

/-- Replacement maps are the realization of the specified free-cell maps. -/
@[simp]
theorem resolutionMap_f {K L : Complex X Λ} (f : K ⟶ L) (n : ℤ) :
    ((functor Λ X).map f).f n = (realization Λ X).map
      (((presheafFunctor X Λ).map ((underlyingFunctor Λ X).map f)).f n) := rfl

/-- The displayed augmentation is exactly the realized cell augmentation followed
by the original sheafification counit; the raw presentation is identity on sections. -/
@[simp]
theorem resolutionAugmentation_f (K : Complex X Λ) (n : ℤ) :
    (resolutionAugmentation Λ X K).f n =
      (realization Λ X).map
        ((presheafResolutionAugmentation X Λ ((underlyingFunctor Λ X).obj K)).f n) ≫
        (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).counit.app (K.X n) := rfl

/-- The actual stage diagram, realized using the same raw presentation and sheafification. -/
def stageDiagram (K : Complex X Λ) : ℕ ⥤ Complex X Λ :=
  PresheafOfModules.CellReplacement.diagram ((underlyingFunctor Λ X).obj K) ⋙
    (realization Λ X).mapHomologicalComplex (up ℤ)

/-- The stages retain the original free-cell attaching filtration. -/
abbrev stage (K : Complex X Λ) (s : ℕ) : Complex X Λ :=
  ((realization Λ X).mapHomologicalComplex (up ℤ)).obj
    (PresheafOfModules.CellReplacement.stage ((underlyingFunctor Λ X).obj K) s).complex

@[reassoc]
theorem augmentation_naturality {K L : Complex X Λ} (f : K ⟶ L) :
    (functor Λ X).map f ≫ resolutionAugmentation Λ X L =
      resolutionAugmentation Λ X K ≫ f := (augmentation Λ X).naturality f

/-- The model is the colimit of its actual realized stages, via the canonical
colimit-preservation comparison for raw presentation and sheafification. -/
def resolutionColimitIso (K : Complex X Λ) :
    resolution Λ X K ≅ colimit (stageDiagram Λ X K) := by
  let L := realization Λ X
  letI : PreservesColimitsOfShape ℕ (L.mapHomologicalComplex (up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun n ↦ by
      change PreservesColimitsOfShape ℕ
        (HomologicalComplex.eval _ (up ℤ) n ⋙ L)
      exact comp_preservesColimitsOfShape _ _)
  exact preservesColimitIso (L.mapHomologicalComplex (up ℤ))
    (PresheafOfModules.CellReplacement.diagram ((underlyingFunctor Λ X).obj K))

/-- The old-summand stage inclusion is the image of the original cell transition. -/
def stageMap (K : Complex X Λ) (s : ℕ) : stage Λ X K s ⟶ stage Λ X K (s + 1) :=
  ((realization Λ X).mapHomologicalComplex (up ℤ)).map
    (PresheafOfModules.CellReplacement.transition ((underlyingFunctor Λ X).obj K) s)

/-- The new-cell layer has the actual free-cell terms and zero differential. -/
def stageLayer (K : Complex X Λ) (s : ℕ) : Complex X Λ :=
  CochainComplex.of (fun n ↦ (realization Λ X).obj
    (PresheafOfModules.CellReplacement.freeCells
      (PresheafOfModules.CellReplacement.stage ((underlyingFunctor Λ X).obj K) s).augmentation n))
    (fun _ ↦ 0) (fun _ ↦ by simp)

/-- Projection to the newly attached cells is a complex map: their differential
lands in the old stage. -/
def stageProjection (K : Complex X Λ) (s : ℕ) :
    stage Λ X K (s + 1) ⟶ stageLayer Λ X K s where
  f _ := (realization Λ X).map biprod.snd
  comm' := by
    intro i j hij
    obtain rfl : i + 1 = j := hij
    dsimp only [stageLayer, stage, stageDiagram, Functor.comp_obj,
      Functor.mapHomologicalComplex_obj_d,
      PresheafOfModules.CellReplacement.diagram,
      PresheafOfModules.CellReplacement.stage, PresheafOfModules.CellReplacement.Stage.next]
    rw [CochainComplex.of_d]
    dsimp only [PresheafOfModules.CellReplacement.nextComplex]
    rw [CochainComplex.of_d]
    change (realization Λ X).map biprod.snd ≫ 0 =
      (realization Λ X).map
        (PresheafOfModules.CellReplacement.nextDifferential
          (PresheafOfModules.CellReplacement.stage ((underlyingFunctor Λ X).obj K) s).augmentation i) ≫
        (realization Λ X).map biprod.snd
    rw [comp_zero, ← Functor.map_comp]
    have hd : PresheafOfModules.CellReplacement.nextDifferential
        (PresheafOfModules.CellReplacement.stage ((underlyingFunctor Λ X).obj K) s).augmentation i ≫
        biprod.snd = 0 := by
      apply biprod.hom_ext' <;>
        simp [PresheafOfModules.CellReplacement.nextDifferential]
    rw [hd, Functor.map_zero]

/-- The short complex in each degree uses the actual inclusion and projection. -/
def stageTermSequence (K : Complex X Λ) (s : ℕ) (n : ℤ) :
    ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  ShortComplex.mk ((stageMap Λ X K s).f n) ((stageProjection Λ X K s).f n) (by
    change (realization Λ X).map biprod.inl ≫ (realization Λ X).map biprod.snd = 0
    rw [← Functor.map_comp, biprod.inl_snd, Functor.map_zero])

/-- The literal old projection and new inclusion give a splitting after realization. -/
def stageTermSplitting (K : Complex X Λ) (s : ℕ) (n : ℤ) :
    (stageTermSequence Λ X K s n).Splitting := by
  let L := realization Λ X
  refine
    { r := L.map biprod.fst
      s := L.map biprod.inr
      f_r := ?_
      s_g := ?_
      id := ?_ }
  · change L.map biprod.inl ≫ L.map biprod.fst = 𝟙 _
    rw [← L.map_comp, biprod.inl_fst, L.map_id]
  · change L.map biprod.inr ≫ L.map biprod.snd = 𝟙 _
    rw [← L.map_comp, biprod.inr_snd, L.map_id]
  · change L.map biprod.fst ≫ L.map biprod.inl +
      L.map biprod.snd ≫ L.map biprod.inr = 𝟙 _
    rw [← L.map_comp, ← L.map_comp, ← L.map_add, biprod.total, L.map_id]
    rfl

/-- The attaching filtration is split short exact in every degree. -/
theorem stageTermSequence_shortExact (K : Complex X Λ) (s : ℕ) (n : ℤ) :
    (stageTermSequence Λ X K s n).ShortExact := (stageTermSplitting Λ X K s n).shortExact

/-- Sequential colimits of the original module sheaves are exact, by exact
pointwise module colimits and the exact sheafification reflection. -/
theorem exactSequentialColimits :
    HasExactColimitsOfShape ℕ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) := by
  letI : AB5OfSize.{0, 0} (ModuleCat.{u} Λ) := AB5OfSize_of_univLE.{0, 0, u, u} _
  letI : HasExactColimitsOfShape ℕ (X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ) := inferInstance
  exact (sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).hasExactColimitsOfShape ℕ

/-- Both factors of each realized counit component are canonical isomorphisms. -/
theorem realizationCounit_isIso (K : Complex X Λ) :
    IsIso ((realizationCounit Λ X).app K) := by
  haveI : ∀ n, IsIso (((realizationCounit Λ X).app K).f n) := fun n ↦ by
    change IsIso ((sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).counit.app (K.X n))
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The specified augmentation is epimorphic in each degree. -/
theorem resolutionAugmentation_epi (K : Complex X Λ) (n : ℤ) :
    Epi ((resolutionAugmentation Λ X K).f n) := by
  let α := (presheafAugmentation X Λ).app ((underlyingFunctor Λ X).obj K)
  haveI : Epi (α.f n) := presheafResolution_epi X ((underlyingFunctor Λ X).obj K) n
  haveI : Epi ((realization Λ X).map (α.f n)) := Functor.map_epi _ _
  haveI : IsIso (((realizationCounit Λ X).app K).f n) := by
    change IsIso ((sheafificationAdjunction X.smallEtaleTopology (ModuleCat.{u} Λ)).counit.app (K.X n))
    infer_instance
  change Epi ((realization Λ X).map (α.f n) ≫ ((realizationCounit Λ X).app K).f n)
  infer_instance

/-- Exact realization carries the actual cell quasi-isomorphism to the displayed augmentation. -/
theorem resolutionAugmentation_quasiIso (K : Complex X Λ) :
    QuasiIso (resolutionAugmentation Λ X K) := by
  letI := presheafResolution_quasiIso X ((underlyingFunctor Λ X).obj K)
  letI := realizationCounit_isIso Λ X K
  haveI : QuasiIso (((realization Λ X).mapHomologicalComplex (up ℤ)).map
      ((presheafAugmentation X Λ).app ((underlyingFunctor Λ X).obj K))) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ (realization Λ X)
  change QuasiIso (((realization Λ X).mapHomologicalComplex (up ℤ)).map
    ((presheafAugmentation X Λ).app ((underlyingFunctor Λ X).obj K)) ≫
    (realizationCounit Λ X).app K)
  infer_instance

/-- Naturality of the actual augmentation makes the cell replacement preserve
quasi-isomorphisms. No descent of the replacement through homotopy is asserted. -/
theorem resolutionMap_quasiIso {K L : Complex X Λ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((functor Λ X).map f) := by
  letI := resolutionAugmentation_quasiIso Λ X K
  letI := resolutionAugmentation_quasiIso Λ X L
  apply (quasiIso_iff_comp_right ((functor Λ X).map f)
    (resolutionAugmentation Λ X L)).mp
  rw [augmentation_naturality]
  infer_instance

local instance sheafSmallColimits :
    HasColimitsOfSize.{0, 0} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  hasColimits_of_reflective (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ))

/-- Enough geometric points detect the zero fixed-coefficient module sheaf. -/
theorem moduleSheaf_isZero_iff_stalk
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsZero F ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        IsZero ((Scheme.pointSmallEtale geometricPoint).sheafFiber.obj F) := by
  constructor
  · intro h Ω _ _ geometricPoint
    exact (Scheme.pointSmallEtale geometricPoint).sheafFiber.map_isZero h
  · intro h
    letI := CategoryTheory.Sheaf.moduleForget_hasSheafCompose X.smallEtaleTopology Λ
    rw [IsZero.iff_id_eq_zero]
    apply (GeometricPoint.isConservativeFamily_toSmallEtalePoint X).jointlyFaithful
      (ModuleCat.{u} Λ) |>.map_injective
    rintro ⟨point, ⟨s⟩⟩
    letI := s.field
    letI := s.isAlgClosed
    exact (h s.K s.hom).eq_of_src _ _

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)] in
/-- The canonical geometric fiber preserves acyclicity. -/
theorem moduleStalkComplex_acyclic {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : K.Acyclic) : (moduleStalkComplex geometricPoint K).Acyclic := by
  intro j
  exact (hK j).map (Scheme.pointSmallEtale geometricPoint).sheafFiber

/-- A complex of fixed-coefficient module sheaves is acyclic exactly when all
its geometric stalk complexes are acyclic. -/
theorem moduleComplex_acyclic_iff_stalk
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ) :
    K.Acyclic ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        (moduleStalkComplex geometricPoint K).Acyclic := by
  constructor
  · exact fun h Ω _ _ geometricPoint ↦ moduleStalkComplex_acyclic Λ X geometricPoint K h
  · intro h j
    rw [HomologicalComplex.exactAt_iff_isZero_homology, moduleSheaf_isZero_iff_stalk]
    intro Ω _ _ geometricPoint
    let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
    letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
      ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
    exact IsZero.of_iso ((h Ω geometricPoint j).isZero_homology)
      ((K.sc j).mapHomologyIso P).symm

/-- Exactness of a short complex of fixed-coefficient sheaves is detected at
geometric points, using exactness of fibers and the conservative family. -/
theorem moduleShortComplex_exact_iff_stalk
    (S : ShortComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    S.Exact ↔ ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        (S.map (Scheme.pointSmallEtale geometricPoint).sheafFiber).Exact := by
  constructor
  · intro h Ω _ _ geometricPoint
    let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
    letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
      ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
    exact h.map P
  · intro h
    rw [ShortComplex.exact_iff_isZero_homology, moduleSheaf_isZero_iff_stalk]
    intro Ω _ _ geometricPoint
    let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
    letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
      ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
    exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h Ω geometricPoint))
      (S.mapHomologyIso P).symm


section Flatness

variable [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
variable [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]

local instance sheafGradedTensor
    (G₁ G₂ : GradedObject ℤ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :
    GradedObject.HasTensor G₁ G₂ := by
  intro j
  letI : HasColimitsOfShape
      (Discrete ((up ℤ).π (up ℤ) (up ℤ) ⁻¹' {j}))
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    hasColimitsOfShape_of_reflective
      (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
  exact HasColimitsOfShape.has_colimit _

/-- Geometric stalks commute with the unbounded direct-sum tensor totalization.
The comparison is the inverse of the canonical totalized fiber tensorator;
its invertibility follows from preservation of colimits by the fiber functor. -/
def moduleTensorStalkComplexIso {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K L : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    [HomologicalComplex.HasTensor K L] :
    moduleStalkComplex geometricPoint (HomologicalComplex.tensorObj K L) ≅
      HomologicalComplex.tensorObj (moduleStalkComplex geometricPoint K)
        (moduleStalkComplex geometricPoint L) := by
  let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
  letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
    ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
  letI : ∀ M : ModuleCat.{u} Λ, PreservesColimits (tensorRight M) := fun M ↦
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  letI := Functor.Cochain.tensorComparison_isIso_of_preservesColimits P K L
  exact (asIso (Functor.Cochain.tensorComparison P K L)).symm

/-- Categorical flatness of a fixed-coefficient sheaf is equivalent to flatness
of all geometric stalks. -/
theorem moduleSheaf_isFlat_iff_stalkwise
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :
    IsFlat F ↔ IsStalkwiseFlatModule F := by
  constructor
  · intro h Ω _ _ geometricPoint
    letI := h
    exact flat_sheafFiber_of_isFlat F (Scheme.pointSmallEtale geometricPoint)
  · intro h
    constructor
    rw [exactFunctor_iff]
    apply (Functor.exact_tfae (tensorRight F)).out 1 3 |>.mp
    intro S hS
    apply (moduleShortComplex_exact_iff_stalk Λ X _).mpr
    intro Ω _ _ geometricPoint
    let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
    letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
      ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
    letI : ∀ M : ModuleCat.{u} Λ, PreservesColimits (tensorRight M) := fun M ↦
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
    letI : PreservesFiniteLimits (tensorRight (P.obj F)) :=
      (Module.Flat.iff_preservesFiniteLimits_tensorRight (P.obj F)).mp (h Ω geometricPoint)
    letI : PreservesFiniteColimits (tensorRight (P.obj F)) :=
      PreservesColimits.preservesFiniteColimits _
    exact ShortComplex.exact_of_iso
      (S.mapNatIso (Functor.Monoidal.commTensorRight P F))
      ((hS.map P).map (tensorRight (P.obj F)))

/-- Stalkwise K-flatness implies K-flatness of the fixed-coefficient sheaf
complex, by tensor/stalk compatibility and detection of acyclicity. -/
theorem moduleComplex_isKFlat_of_stalk
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
      (geometricPoint : Spec (.of Ω) ⟶ X),
        (moduleStalkComplex geometricPoint K).IsKFlat) : K.IsKFlat := by
  intro M _ hM
  apply (moduleComplex_acyclic_iff_stalk Λ X _).mpr
  intro Ω _ _ geometricPoint j
  exact ((hK Ω geometricPoint (moduleStalkComplex_acyclic Λ X geometricPoint M hM)) j).of_iso
    (moduleTensorStalkComplexIso Λ X geometricPoint M K).symm



/-- A K-flat sheaf complex has K-flat geometric stalks. Constant sheaves lift
acyclic module test complexes and their fibers recover those test complexes. -/
theorem moduleStalkComplex_isKFlat {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (geometricPoint : Spec (.of Ω) ⟶ X)
    (K : CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ℤ)
    (hK : K.IsKFlat) : (moduleStalkComplex geometricPoint K).IsKFlat := by
  intro M _ hM
  let C := constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)
  let P := (Scheme.pointSmallEtale geometricPoint).sheafFiber (A := ModuleCat.{u} Λ)
  letI : PreservesFiniteLimits C := comp_preservesFiniteLimits _ _
  letI : PreservesFiniteColimits C := comp_preservesFiniteColimits _ _
  letI : C.Additive := exactFunctor_le_additiveFunctor _ _ _
    ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
  have hC : ((C.mapHomologicalComplex (up ℤ)).obj M).Acyclic := fun j ↦ (hM j).map C
  have hT := moduleStalkComplex_acyclic Λ X geometricPoint _ (hK hC)
  let e : moduleStalkComplex geometricPoint ((C.mapHomologicalComplex (up ℤ)).obj M) ≅ M :=
    (NatIso.mapHomologicalComplex
      ((Scheme.pointSmallEtale geometricPoint).constantSheafCompFiberIso (A := ModuleCat.{u} Λ))
      (up ℤ)).app M ≪≫ (Functor.mapHomologicalComplexIdIso _ (up ℤ)).app M
  let eT := moduleTensorStalkComplexIso Λ X geometricPoint
    ((C.mapHomologicalComplex (up ℤ)).obj M) K ≪≫
      tensorIso e (Iso.refl (moduleStalkComplex geometricPoint K))
  exact fun j ↦ (hT j).of_iso eT


/-- Termwise flatness is the canonical categorical predicate for the original sheaf tensor. -/
abbrev FixedCoefficientTermwiseFlat (K : Complex X Λ) : Prop :=
  HomologicalComplex.IsTermwiseFlat K

/-- K-flatness refers to the actual totalized tensor of original fixed-coefficient sheaves. -/
abbrev FixedCoefficientKFlat (K : Complex X Λ) : Prop := K.IsKFlat

omit [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
  [(X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal]
  [MonoidalPreadditive (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))] in
/-- The stalk of a sectionwise-flat module presheaf is flat. The comparison
uses the monoidal presheaf fiber and its value on constant presheaves. -/
theorem presheafFiber_flat (P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ)
    (hP : ∀ U, Module.Flat Λ (P.obj U))
    (p : GrothendieckTopology.Point.{u} X.smallEtaleTopology) :
    Module.Flat Λ ((p.presheafFiber (A := ModuleCat.{u} Λ)).obj P) := by
  letI : ∀ M : ModuleCat.{u} Λ, PreservesColimits (tensorRight M) := fun M ↦
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
  letI : PreservesFiniteLimits (tensorRight P) :=
    ⟨fun _ _ _ ↦ ⟨⟨fun hc ↦ ⟨evaluationJointlyReflectsLimits _ (fun U ↦ by
      letI := hP U
      exact isLimitOfPreserves (tensorRight (P.obj U))
        (isLimitOfPreserves ((CategoryTheory.evaluation _ _).obj U) hc))⟩⟩⟩⟩
  let C := (Functor.const X.Etaleᵒᵖ : ModuleCat.{u} Λ ⥤ _)
  letI : PreservesFiniteLimits (C ⋙ tensorRight P ⋙ (p.presheafFiber (A := ModuleCat.{u} Λ))) :=
    comp_preservesFiniteLimits _ _
  let e : C ⋙ tensorRight P ⋙ (p.presheafFiber (A := ModuleCat.{u} Λ)) ≅
      tensorRight ((p.presheafFiber (A := ModuleCat.{u} Λ)).obj P) :=
    Functor.isoWhiskerLeft C
        (Functor.Monoidal.commTensorRight (p.presheafFiber (A := ModuleCat.{u} Λ)) P).symm ≪≫
      Functor.isoWhiskerRight p.constantPresheafCompFiberIso
        (tensorRight ((p.presheafFiber (A := ModuleCat.{u} Λ)).obj P))
  exact (Module.Flat.iff_preservesFiniteLimits_tensorRight ((p.presheafFiber (A := ModuleCat.{u} Λ)).obj P)).mpr
    (preservesFiniteLimits_of_natIso e)

/-- Realization of a sectionwise-flat raw presheaf is flat for the original tensor.
Sheafification preserves the stalks used in the preceding tensor comparison. -/
theorem realization_isFlat (P : PresheafOfModules.{u} (coefficientRing X Λ))
    (hP : ∀ U, Module.Flat Λ (P.obj U)) : IsFlat ((realization Λ X).obj P) := by
  apply (moduleSheaf_isFlat_iff_stalkwise Λ X _).mpr
  intro Ω _ _ geometricPoint
  let p := Scheme.pointSmallEtale geometricPoint
  let Q := (fromRingPresheaf X.Etale Λ).obj P
  letI : Module.Flat Λ ((p.presheafFiber (A := ModuleCat.{u} Λ)).obj Q) := presheafFiber_flat Λ X Q hP p
  exact Module.Flat.of_linearEquiv
    (((p.presheafToSheafCompSheafFiberIso (ModuleCat.{u} Λ)).app Q).toLinearEquiv)

/-- Each actual finite cell stage has flat terms. -/
theorem stage_termwiseFlat (K : Complex X Λ) (s : ℕ) :
    HomologicalComplex.IsTermwiseFlat (stage Λ X K s) := by
  intro n
  change IsFlat ((realization Λ X).obj
    ((PresheafOfModules.CellReplacement.stage ((underlyingFunctor Λ X).obj K) s).complex.X n))
  apply realization_isFlat
  intro U
  letI := stage_sections_free X ((underlyingFunctor Λ X).obj K) s n U
  infer_instance

/-- Each stage is K-flat by its finite filtration with zero-differential flat layers. -/
theorem stage_isKFlat (K : Complex X Λ) (s : ℕ) : (stage Λ X K s).IsKFlat := by
  letI := exactSequentialColimits Λ X
  letI : HasFiniteBiproducts (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  letI : HasCountableCoproducts (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) := by
    constructor
    intro I hI
    exact hasColimitsOfShape_of_reflective
      (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{u} Λ))
  letI : CountableAB4 (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
    CountableAB4.of_countableAB5 _
  induction s with
  | zero =>
      intro M _ hM
      apply HomologicalComplex.acyclic_of_isZero
      rw [IsZero.iff_id_eq_zero]
      ext n : 1
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q h
      have hz : IsZero ((stage Λ X K 0).X q) :=
        (realization Λ X).map_isZero
          ((HomologicalComplex.eval (PresheafOfModules.{u} (coefficientRing X Λ))
            (up ℤ) q).map_isZero (isZero_zero _))
      exact ((tensorLeft (M.X p)).map_isZero hz).eq_of_src _ _
  | succ s ih =>
      let S := ShortComplex.mk (stageMap Λ X K s) (stageProjection Λ X K s) (by
        ext n : 1
        exact (stageTermSequence Λ X K s n).zero)
      apply CochainComplex.IsKFlat.obj₂_of_degreewiseSplitting S
        (stageTermSplitting Λ X K s) ih
      change (GradedObject.zeroDifferential (fun n ↦ (stageLayer Λ X K s).X n)).IsKFlat
      apply CochainComplex.IsKFlat.zeroDifferential
      intro n
      apply realization_isFlat
      intro U
      change Module.Flat Λ
        (((PresheafOfModules.CellReplacement.cells
          (PresheafOfModules.CellReplacement.stage ((underlyingFunctor Λ X).obj K) s).augmentation n).obj U)
            →₀ Λ)
      infer_instance

/-- Every term of the realized cell resolution is flat. Exact stalks commute
with the actual sequential colimit, whose stage terms are flat. -/
theorem resolution_termwiseFlat (K : Complex X Λ) :
    HomologicalComplex.IsTermwiseFlat (resolution Λ X K) := by
  intro n
  apply (moduleSheaf_isFlat_iff_stalkwise Λ X _).mpr
  intro Ω _ _ geometricPoint
  let p := Scheme.pointSmallEtale geometricPoint
  let E := HomologicalComplex.eval (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ) n
  let F := stageDiagram Λ X K ⋙ E
  let e := (p.sheafFiber (A := ModuleCat.{u} Λ)).mapIso (E.mapIso (resolutionColimitIso Λ X K)) ≪≫
    (p.sheafFiber (A := ModuleCat.{u} Λ)).mapIso (preservesColimitIso E (stageDiagram Λ X K)) ≪≫
    preservesColimitIso (p.sheafFiber (A := ModuleCat.{u} Λ)) F
  have hflat : ∀ s, IsFlat ((F ⋙ p.sheafFiber (A := ModuleCat.{u} Λ)).obj s) := by
    intro s
    let M : ModuleCat.{u} Λ := (p.sheafFiber (A := ModuleCat.{u} Λ)).obj (F.obj s)
    letI : IsFlat (F.obj s) := stage_termwiseFlat Λ X K s n
    have hM : Module.Flat Λ M := flat_sheafFiber_of_isFlat (F.obj s) p
    letI : PreservesColimits (tensorRight M) :=
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight M)
    exact ⟨⟨(Module.Flat.iff_preservesFiniteLimits_tensorRight M).mp hM,
      inferInstanceAs (PreservesFiniteColimits (tensorRight M))⟩⟩
  let N : ModuleCat.{u} Λ := colimit (F ⋙ p.sheafFiber (A := ModuleCat.{u} Λ))
  have hN : IsFlat N := IsFlat.colimit_of_exact
    (F ⋙ p.sheafFiber (A := ModuleCat.{u} Λ)) hflat
  letI : Module.Flat Λ N :=
    (Module.Flat.iff_preservesFiniteLimits_tensorRight N).mpr hN.exact_tensor.1
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

/-- The realized cell resolution is K-flat. The actual stage filtration is
sent by each geometric stalk to an exact sequential colimit of K-flat complexes. -/
theorem resolution_isKFlat (K : Complex X Λ) : (resolution Λ X K).IsKFlat := by
  apply moduleComplex_isKFlat_of_stalk Λ X
  intro Ω _ _ geometricPoint
  let p := Scheme.pointSmallEtale geometricPoint
  let P := p.sheafFiber (A := ModuleCat.{u} Λ)
  let F := stageDiagram Λ X K
  letI : P.Additive := exactFunctor_le_additiveFunctor _ _ _
    ((exactFunctor_iff _).mpr ⟨inferInstance, inferInstance⟩)
  letI : PreservesColimitsOfShape ℕ (P.mapHomologicalComplex (up ℤ)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ (fun n ↦ by
      change PreservesColimitsOfShape ℕ (HomologicalComplex.eval _ (up ℤ) n ⋙ P)
      exact comp_preservesColimitsOfShape _ _)
  let e := (P.mapHomologicalComplex (up ℤ)).mapIso (resolutionColimitIso Λ X K) ≪≫
    preservesColimitIso (P.mapHomologicalComplex (up ℤ)) F
  have hF : ∀ s, ((F ⋙ P.mapHomologicalComplex (up ℤ)).obj s).IsKFlat := by
    intro s
    exact moduleStalkComplex_isKFlat Λ X geometricPoint (stage Λ X K s) (stage_isKFlat Λ X K s)
  exact CochainComplex.IsKFlat.of_iso (CochainComplex.IsKFlat.colimit_of_exact _ hF) e.symm


section TensorCalculation

local instance sheafSymmetric :
    SymmetricCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  Sheaf.symmetricCategory _ _

variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)),
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]

/-- The double augmentation factors through `K ⊗ resolution L`, using the
two specified cell augmentations. -/
theorem tensorAugmentation_fac (K L : Complex X Λ) :
    HomologicalComplex.tensorHom (resolutionAugmentation Λ X K)
        (resolutionAugmentation Λ X L) =
      HomologicalComplex.tensorHom (resolutionAugmentation Λ X K)
          (𝟙 (resolution Λ X L)) ≫
        HomologicalComplex.tensorHom (𝟙 K) (resolutionAugmentation Λ X L) := by
  change (resolutionAugmentation Λ X K ⊗ₘ resolutionAugmentation Λ X L) =
    ((resolutionAugmentation Λ X K ⊗ₘ 𝟙 (resolution Λ X L)) ≫
      (𝟙 K ⊗ₘ resolutionAugmentation Λ X L))
  simp only [MonoidalCategory.tensorHom_id]
  exact MonoidalCategory.tensorHom_def _ _

/-- A K-flat left input makes the tensor of the actual cell augmentations a
quasi-isomorphism. Both steps use a fixed K-flat factor. -/
theorem tensorAugmentation_quasiIso_of_isKFlat_left (K L : Complex X Λ)
    (hK : K.IsKFlat) :
    QuasiIso (HomologicalComplex.tensorHom (resolutionAugmentation Λ X K)
      (resolutionAugmentation Λ X L)) := by
  letI := resolutionAugmentation_quasiIso Λ X K
  letI := resolutionAugmentation_quasiIso Λ X L
  letI := CochainComplex.IsKFlat.quasiIso_tensorHom_left
    (resolution_isKFlat Λ X L) (resolutionAugmentation Λ X K)
  letI := CochainComplex.IsKFlat.quasiIso_tensorHom_fixedLeft hK
    (resolutionAugmentation Λ X L)
  rw [tensorAugmentation_fac]
  infer_instance

/-- With a K-flat right input, first augment the right factor, then the left. -/
theorem tensorAugmentation_quasiIso_of_isKFlat_right (K L : Complex X Λ)
    (hL : L.IsKFlat) :
    QuasiIso (HomologicalComplex.tensorHom (resolutionAugmentation Λ X K)
      (resolutionAugmentation Λ X L)) := by
  letI := resolutionAugmentation_quasiIso Λ X K
  letI := resolutionAugmentation_quasiIso Λ X L
  letI := CochainComplex.IsKFlat.quasiIso_tensorHom_fixedLeft
    (resolution_isKFlat Λ X K) (resolutionAugmentation Λ X L)
  letI := CochainComplex.IsKFlat.quasiIso_tensorHom_left hL
    (resolutionAugmentation Λ X K)
  change QuasiIso (resolutionAugmentation Λ X K ⊗ₘ resolutionAugmentation Λ X L)
  rw [MonoidalCategory.tensorHom_def']
  infer_instance

universe wD

variable [HasDerivedCategory.{wD} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- Localized ordinary tensor of the two actual fixed-coefficient replacements. -/
def tensorCochain : Complex X Λ × Complex X Λ ⥤
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  (functor Λ X).prod (functor Λ X) ⋙ tensor (Complex X Λ) ⋙ DerivedCategory.Q

/-- The pair replacement and its componentwise augmentation, exposed as the input data for the
two-variable deformation. -/
def replacementFunctor : Complex X Λ × Complex X Λ ⥤ Complex X Λ × Complex X Λ :=
  (functor Λ X).prod (functor Λ X)

def replacementAugmentation : replacementFunctor Λ X ⟶ 𝟭 _ :=
  (augmentation Λ X).prod (augmentation Λ X)

/-- The replacement tensor inverts pairs of quasi-isomorphisms. This proof
uses the actual replacement maps and their K-flat targets. -/
theorem tensorCochain_inverts :
    ((HomologicalComplex.quasiIso _ (up ℤ)).prod
      (HomologicalComplex.quasiIso _ (up ℤ))).IsInvertedBy (tensorCochain Λ X) := by
  intro A B f hf
  letI : QuasiIso f.1 := hf.1
  letI : QuasiIso f.2 := hf.2
  let a := (functor Λ X).map f.1
  let b := (functor Λ X).map f.2
  letI : QuasiIso a := resolutionMap_quasiIso Λ X f.1
  letI : QuasiIso b := resolutionMap_quasiIso Λ X f.2
  letI := CochainComplex.IsKFlat.quasiIso_tensorHom_left
    (resolution_isKFlat Λ X A.2) a
  letI := CochainComplex.IsKFlat.quasiIso_tensorHom_fixedLeft
    (resolution_isKFlat Λ X B.1) b
  have ht : QuasiIso (HomologicalComplex.tensorHom a b) := by
    change QuasiIso (a ⊗ₘ b)
    rw [MonoidalCategory.tensorHom_def]
    infer_instance
  exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
    (HomologicalComplex.tensorHom a b) ht

/-- The localized replacement tensor, before identifying it with the canonical
left-derived tensor. Its data use only localization and the proved inversion law. -/
def tensorFunctor :
    DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ×
        DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ⥤
      DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  Localization.lift (tensorCochain Λ X) (tensorCochain_inverts Λ X)
    ((DerivedCategory.Q (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).prod
      DerivedCategory.Q)

/-- This is the localization computation comparison, with target the
localized tensor of the two actual cell replacements. -/
def tensorComputation :
    ((DerivedCategory.Q (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).prod
        DerivedCategory.Q) ⋙ tensorFunctor Λ X ≅ tensorCochain Λ X :=
  Localization.fac (tensorCochain Λ X) (tensorCochain_inverts Λ X)
    ((DerivedCategory.Q (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).prod
      DerivedCategory.Q)

/-- The model comparison is the localization computation followed by the
tensor of the original augmentations. No universal-property certificate is used
to define this map. -/
def tensorCounit :
    ((DerivedCategory.Q (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).prod
        DerivedCategory.Q) ⋙ tensorFunctor Λ X ⟶
      tensor (Complex X Λ) ⋙ DerivedCategory.Q :=
  (tensorComputation Λ X).hom ≫ Functor.whiskerRight
    ((augmentation Λ X).prod (augmentation Λ X))
    (tensor (Complex X Λ) ⋙ DerivedCategory.Q)

/-- The model counit retains exactly the specified double augmentation. -/
@[reassoc]
theorem tensorCounit_app (K L : Complex X Λ) :
    (tensorCounit Λ X).app (K, L) = (tensorComputation Λ X).hom.app (K, L) ≫
      DerivedCategory.Q.map (HomologicalComplex.tensorHom
        (resolutionAugmentation Λ X K) (resolutionAugmentation Λ X L)) := rfl

/-- This is the starting computation for the actual model counit on K-flat
inputs, before any comparison with the canonical derived-tensor counit. -/
theorem tensorCounit_isIso_of_isKFlat_left (K L : Complex X Λ) (hK : K.IsKFlat) :
    IsIso ((tensorCounit Λ X).app (K, L)) := by
  rw [tensorCounit_app]
  letI := Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
    _ (tensorAugmentation_quasiIso_of_isKFlat_left Λ X K L hK)
  infer_instance

/-- The actual model counit is also invertible with a K-flat right input. -/
theorem tensorCounit_isIso_of_isKFlat_right (K L : Complex X Λ) (hL : L.IsKFlat) :
    IsIso ((tensorCounit Λ X).app (K, L)) := by
  rw [tensorCounit_app]
  letI := Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (up ℤ))
    _ (tensorAugmentation_quasiIso_of_isKFlat_right Λ X K L hL)
  infer_instance

/-- The augmentation on every replacement pair is a quasi-isomorphism in each variable. -/
theorem replacementAugmentation_quasiIso (A : Complex X Λ × Complex X Λ) :
    (HomologicalComplex.quasiIso _ (up ℤ)).prod
      (HomologicalComplex.quasiIso _ (up ℤ))
      ((replacementAugmentation Λ X).app A) := by
  constructor
  · change QuasiIso (resolutionAugmentation Λ X A.1)
    exact resolutionAugmentation_quasiIso Λ X A.1
  · change QuasiIso (resolutionAugmentation Λ X A.2)
    exact resolutionAugmentation_quasiIso Λ X A.2

/-- The localized tensor of the two actual replacement augmentations is invertible.  Both
replacement objects are K-flat, so the preceding tensor calculation applies at every input. -/
theorem replacementAugmentation_tensor_isIso (A : Complex X Λ × Complex X Λ) :
    IsIso ((tensor (Complex X Λ) ⋙ DerivedCategory.Q).map
      ((replacementAugmentation Λ X).app ((replacementFunctor Λ X).obj A))) := by
  change IsIso (DerivedCategory.Q.map
    (HomologicalComplex.tensorHom
      (resolutionAugmentation Λ X ((replacementFunctor Λ X).obj A).1)
      (resolutionAugmentation Λ X ((replacementFunctor Λ X).obj A).2)))
  letI := Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (up ℤ))
    (HomologicalComplex.tensorHom
      (resolutionAugmentation Λ X ((replacementFunctor Λ X).obj A).1)
      (resolutionAugmentation Λ X ((replacementFunctor Λ X).obj A).2))
    (tensorAugmentation_quasiIso_of_isKFlat_left Λ X
      ((replacementFunctor Λ X).obj A).1 ((replacementFunctor Λ X).obj A).2
      (by exact resolution_isKFlat Λ X A.1))
  infer_instance

universe wM

variable [HasDerivedCategory.{wM} (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]

/-- The actual fixed-coefficient replacement gives an explicit model for the derived tensor
bifunctor.  Its functor, comparison, and augmentation are all the displayed constructions above. -/
noncomputable def replacementTensorModel :
    Functor.LeftDerived.Model
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctor
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.localization
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.qis
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) := by
  letI : ((HomotopyCategory.quotient
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).prod
      (HomotopyCategory.quotient
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)) ⋙
      CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.localization
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).IsLocalization
      ((HomologicalComplex.quasiIso
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).prod
        (HomologicalComplex.quasiIso
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ))) :=
    Functor.IsLocalization.of_iso _
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).symm
  exact CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.replacementModel
    (replacementFunctor Λ X) (replacementAugmentation Λ X)
    (replacementAugmentation_quasiIso Λ X)
    (tensorFunctor Λ X) (tensorComputation Λ X)
    (replacementAugmentation_tensor_isIso Λ X)

instance replacementTensorModel_has :
    CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Has
      (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) :=
  letI : (replacementTensorModel Λ X).functor.IsLeftDerivedFunctor
      (replacementTensorModel Λ X).counit
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.qis
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :=
    (replacementTensorModel Λ X).isLeftDerived
  CategoryTheory.Functor.HasLeftDerivedFunctor.mk'
    (replacementTensorModel Λ X).functor
    (replacementTensorModel Λ X).counit

/-- The actual model counit is invertible at a pair of K-flat complex inputs. -/
theorem replacementTensorModel_counit_isIso (K L : Complex X Λ)
    (hK : K.IsKFlat) (hL : L.IsKFlat) :
    IsIso ((replacementTensorModel Λ X).counit.app
      ((HomotopyCategory.quotient
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj K,
       (HomotopyCategory.quotient
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj L)) := by
  let M := replacementTensorModel Λ X
  have h := CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.replacementModel_counit_app
    (replacementFunctor Λ X) (replacementAugmentation Λ X)
    (replacementAugmentation_quasiIso Λ X) (tensorFunctor Λ X) (tensorComputation Λ X)
    (replacementAugmentation_tensor_isIso Λ X) K L
  letI : IsIso ((tensor (Complex X Λ) ⋙ DerivedCategory.Q).map
      ((replacementAugmentation Λ X).app ((replacementFunctor Λ X).obj (K, L)))) :=
    replacementAugmentation_tensor_isIso Λ X (K, L)
  have hc : (tensorFunctor Λ X).map
      ((CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).inv.app (K, L)) ≫
      M.counit.app
        ((HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj K,
         (HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj L) ≫
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom =
    (tensorComputation Λ X).hom.app (K, L) ≫
      (tensor (Complex X Λ) ⋙ DerivedCategory.Q).map
        ((replacementAugmentation Λ X).app (K, L)) := by
    simpa [M, replacementTensorModel] using h
  haveI : IsIso ((tensor (Complex X Λ) ⋙ DerivedCategory.Q).map
      ((replacementAugmentation Λ X).app (K, L))) := by
    change IsIso (DerivedCategory.Q.map
      (HomologicalComplex.tensorHom (resolutionAugmentation Λ X K)
        (resolutionAugmentation Λ X L)))
    letI := Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso _ (up ℤ))
      (HomologicalComplex.tensorHom (resolutionAugmentation Λ X K)
        (resolutionAugmentation Λ X L))
      (tensorAugmentation_quasiIso_of_isKFlat_left Λ X K L hK)
    infer_instance
  haveI : IsIso ((tensorFunctor Λ X).map
      ((CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).inv.app (K, L))) :=
    Functor.map_isIso _ _
  haveI : IsIso ((CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso
      (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) K L).hom) := inferInstance
  haveI : IsIso ((tensorFunctor Λ X).map
      ((CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).inv.app (K, L)) ≫
      M.counit.app
        ((HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj K,
         (HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj L) ≫
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom) := by
    rw [hc]
    infer_instance
  change IsIso (M.counit.app
    ((HomotopyCategory.quotient
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj K,
     (HomotopyCategory.quotient
      (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj L))
  haveI : IsIso (M.counit.app
        ((HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj K,
         (HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj L) ≫
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom) :=
    IsIso.of_isIso_comp_left
      ((tensorFunctor Λ X).map
        ((CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
          (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).inv.app (K, L)))
      (M.counit.app
        ((HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj K,
         (HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj L) ≫
        (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom)
  exact IsIso.of_isIso_comp_right
    (M.counit.app
      ((HomotopyCategory.quotient
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj K,
       (HomotopyCategory.quotient
        (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj L))
    (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom

/-- The replacement model's localized counit agrees with the canonical `counitAppOfQ` after the
unique left-derived transport. -/
noncomputable def replacementTensorModelIso
    (hM : (replacementTensorModel Λ X).functor.IsLeftDerivedFunctor
      (replacementTensorModel Λ X).counit
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.qis
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)))) :
    CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.functor
        (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) ≅
      (replacementTensorModel Λ X).functor := by
  letI := hM
  exact CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.modelIso
    (replacementTensorModel Λ X).functor (replacementTensorModel Λ X).counit

theorem replacementTensorModel_counitAppOfQ (K L : Complex X Λ) :
    (replacementTensorModelIso Λ X (replacementTensorModel Λ X).isLeftDerived).hom.app
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≫
      (replacementTensorModel Λ X).functor.map
        ((CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.complexLocalizationIso
          (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))).inv.app (K, L)) ≫
      (replacementTensorModel Λ X).counit.app
        ((HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj K,
         (HomotopyCategory.quotient
          (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) (up ℤ)).obj L) ≫
      (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.sourceFunctorObjIso K L).hom =
    CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.counitAppOfQ K L :=
    by
      letI : (replacementTensorModel Λ X).functor.IsLeftDerivedFunctor
          (replacementTensorModel Λ X).counit
          (CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.qis
            (C := Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))) :=
        (replacementTensorModel Λ X).isLeftDerived
      exact CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.modelIso_counitAppOfQ
        (replacementTensorModel Λ X) K L

end TensorCalculation

/-! ## Native coefficient facade

The fixed-coefficient interface above deliberately keeps both the coefficient
ring and module carriers in `Type u`.  The following interface is independent
of it: the site universe is `u`, the coefficient ring is in `Type w`, and the
module carriers are in `Type z`.  In particular, the modulus coefficient
`ZMod (etaleCoefficientModulus Λ)` remains in `Type 0`; it is never lifted to
the site universe.  The constructions are the canonical sectionwise ones from
`Sheaf.ConstantModule.Carrier`.
-/
namespace NativeCoefficient

universe w z

/-- The canonical additive-order modulus used by the native coefficient facade. -/
def etaleCoefficientModulus (Λ : Type u) [Ring Λ] : ℕ :=
  addOrderOf (1 : Λ)

variable {R : Type w} [Ring R]

/-- The constant coefficient ring presheaf, with its coefficient universe exposed. -/
abbrev coefficientRing (X : Scheme.{u}) (R : Type w) [Ring R] :
    X.Etaleᵒᵖ ⥤ RingCat.{w} :=
  CategoryTheory.Sheaf.ConstantModule.Presheaf.ring (C := X.Etale) (Λ := R)

/-- Actual module-valued presheaves with carrier universe `z`. -/
abbrev PresheafModule (X : Scheme.{u}) (R : Type w) [Ring R] :=
  PresheafOfModules.{z} (coefficientRing X R)

/-- Actual complexes of the preceding presheaves. -/
abbrev PresheafComplex (X : Scheme.{u}) (R : Type w) [Ring R] :=
  CochainComplex (PresheafOfModules.{z} (coefficientRing X R)) ℤ

/-- The sheaf category with the coefficient and carrier universes separated. -/
abbrev SheafModule (X : Scheme.{u}) (R : Type w) [Ring R] :=
  Sheaf X.smallEtaleTopology (ModuleCat.{z} R)

/-- Actual complexes of native module sheaves. -/
abbrev SheafComplex (X : Scheme.{u}) (R : Type w) [Ring R] :=
  CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{z} R)) ℤ

/-- The canonical underlying module presheaf of a native module sheaf. -/
abbrev sheafModulePresheaf (X : Scheme.{u}) (R : Type w) [Ring R]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{z} R)) :
      PresheafOfModules.{z} (coefficientRing X R) :=
  CategoryTheory.Sheaf.ConstantModule.Carrier.modulePresheaf F

/-- The sectionwise module functor of a native module presheaf. -/
abbrev sections (X : Scheme.{u}) (R : Type w) [Ring R]
    (M : PresheafOfModules.{z} (coefficientRing X R)) : X.Etaleᵒᵖ ⥤ ModuleCat.{z} R :=
  CategoryTheory.Sheaf.ConstantModule.Carrier.toObj M

/-- The ringed-site sheaf facade supplied by the independent-carrier owner. -/
abbrev ringedSheaf (X : Scheme.{u}) (R : Type w) [Ring R]
    [HasWeakSheafify X.smallEtaleTopology RingCat.{w}] :=
  SheafOfModules.{z}
    ((constantSheaf X.smallEtaleTopology RingCat.{w}).obj (RingCat.of R))

noncomputable abbrev toRinged
    (X : Scheme.{u}) (R : Type w) [Ring R]
    [HasWeakSheafify X.smallEtaleTopology RingCat.{w}]
    [X.smallEtaleTopology.WEqualsLocallyBijective RingCat.{w}]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{z}]
    [X.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    Sheaf X.smallEtaleTopology (ModuleCat.{z} R) ⥤
      SheafOfModules.{z} ((constantSheaf X.smallEtaleTopology RingCat.{w}).obj
        (RingCat.of R)) :=
  CategoryTheory.Sheaf.ConstantModule.Carrier.toNative X.smallEtaleTopology R

noncomputable abbrev fromRinged
    (X : Scheme.{u}) (R : Type w) [Ring R]
    [HasWeakSheafify X.smallEtaleTopology RingCat.{w}]
    [X.smallEtaleTopology.WEqualsLocallyBijective RingCat.{w}]
    [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{z}]
    [X.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{z}] :
    SheafOfModules.{z} ((constantSheaf X.smallEtaleTopology RingCat.{w}).obj
      (RingCat.of R)) ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{z} R) :=
  CategoryTheory.Sheaf.ConstantModule.Carrier.fromNative X.smallEtaleTopology R

/-- The section map is the original presheaf restriction map. -/
theorem sections_map_apply (X : Scheme.{u}) (R : Type w) [Ring R]
    (M : PresheafOfModules.{z} (coefficientRing X R)) {U V : X.Etaleᵒᵖ} (f : U ⟶ V)
    (x : M.obj U) : (sections X R M).map f x = M.map f x := rfl

/-- The sheaf facade keeps the original section carrier at every object. -/
theorem sheafModulePresheaf_obj (X : Scheme.{u}) (R : Type w) [Ring R]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{z} R)) (U : X.Etaleᵒᵖ) :
    (sheafModulePresheaf X R F).obj U = F.obj.obj U := rfl

/-- The native modulus coefficient, whose carrier universe is definitionally `0`. -/
abbrev modulus (Λ : Type u) [Ring Λ] : Type 0 :=
  ZMod (etaleCoefficientModulus Λ)

abbrev NativePresheafModule (X : Scheme.{u}) (Λ : Type u) [Ring Λ] :=
  PresheafOfModules.{0} (coefficientRing X (modulus Λ))

abbrev NativePresheafComplex (X : Scheme.{u}) (Λ : Type u) [Ring Λ] :=
  CochainComplex (PresheafOfModules.{0} (coefficientRing X (modulus Λ))) ℤ

noncomputable abbrev nativePresheafFunctor (X : Scheme.{u}) (Λ : Type u) [Ring Λ] :
    NativePresheafComplex X Λ ⥤ NativePresheafComplex X Λ :=
  PresheafOfModules.CellReplacement.functor
    (R := coefficientRing X (modulus Λ))

noncomputable abbrev nativePresheafAugmentation (X : Scheme.{u}) (Λ : Type u) [Ring Λ] :
    nativePresheafFunctor X Λ ⟶ 𝟭 (NativePresheafComplex X Λ) :=
  PresheafOfModules.CellReplacement.augmentationNatTrans
    (R := coefficientRing X (modulus Λ))

abbrev nativePresheafResolution (X : Scheme.{u}) (Λ : Type u) [Ring Λ]
    (K : NativePresheafComplex X Λ) : NativePresheafComplex X Λ :=
  (nativePresheafFunctor X Λ).obj K

abbrev nativePresheafResolutionAugmentation (X : Scheme.{u}) (Λ : Type u) [Ring Λ]
    (K : NativePresheafComplex X Λ) : nativePresheafResolution X Λ K ⟶ K :=
  (nativePresheafAugmentation X Λ).app K

theorem nativePresheafResolution_quasiIso (X : Scheme.{u}) (Λ : Type u) [Ring Λ]
    (K : NativePresheafComplex X Λ) :
    QuasiIso (nativePresheafResolutionAugmentation X Λ K) :=
  PresheafOfModules.CellReplacement.augmentation_quasiIso K

abbrev NativeSheafModule (X : Scheme.{u}) (Λ : Type u) [Ring Λ] :=
  Sheaf X.smallEtaleTopology (ModuleCat.{0} (modulus Λ))

abbrev NativeSheafComplex (X : Scheme.{u}) (Λ : Type u) [Ring Λ] :=
  CochainComplex (Sheaf X.smallEtaleTopology (ModuleCat.{0} (modulus Λ))) ℤ

end NativeCoefficient

end Flatness

end AlgebraicGeometry.Scheme.Etale.Module.KFlatResolution


/-! The bounded-above native coefficient entry uses the explicit flat cover,
not the unbounded cell tower. Module carriers contain the site object universe `u + 1` so that
all local-section generators fit; the coefficient ring is still `ZMod n` in `Type 0`. -/
namespace AlgebraicGeometry.Scheme.Etale.Module.KFlatResolution.NativeBoundedAbove

variable (X : Scheme.{u}) (n : ℕ)
variable [HasWeakSheafify X.smallEtaleTopology CommRingCat.{0}]
variable [X.smallEtaleTopology.HasSheafCompose (forget₂ CommRingCat.{0} RingCat.{0})]
variable [X.smallEtaleTopology.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [X.smallEtaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- The original modulus ring, without any lift of its coefficients. -/
abbrev coefficientSheaf : Sheaf X.smallEtaleTopology CommRingCat.{0} :=
  (constantSheaf X.smallEtaleTopology CommRingCat.{0}).obj (CommRingCat.of (ZMod n))

abbrev Complex := CochainComplex
  (SheafOfModules.RingedSite.ringedSiteModuleCategory.{u + 1, u, u + 1, 0}
    X.smallEtaleTopology (coefficientSheaf X n)) ℤ

/-- Descending flat replacement for an explicitly bounded native modulus complex. -/
abbrev resolution (a : ℤ) (K : Complex X n) : Complex X n :=
  SheafOfModules.RingedSite.BoundedAboveFlatReplacement.complex.{u + 1, u, 0, 0}
    (coefficientSheaf X n) a K

abbrev augmentation (a : ℤ) (K : Complex X n) (hK : K.IsStrictlyLE a) :
    resolution X n a K ⟶ K :=
  SheafOfModules.RingedSite.BoundedAboveFlatReplacement.comparison.{u + 1, u, 0, 0}
    (coefficientSheaf X n) a K hK

theorem resolution_strictlyLE (a : ℤ) (K : Complex X n) :
    (resolution X n a K).IsStrictlyLE a :=
  SheafOfModules.RingedSite.BoundedAboveFlatReplacement.complex_strictlyLE.{u + 1, u, 0, 0} _ _ _

theorem augmentation_quasiIso (a : ℤ) (K : Complex X n) (hK : K.IsStrictlyLE a) :
    QuasiIso (augmentation X n a K hK) :=
  SheafOfModules.RingedSite.BoundedAboveFlatReplacement.comparison_quasiIso.{u + 1, u, 0, 0} _ _ _ _

theorem augmentation_epi_f (a : ℤ) (K : Complex X n) (hK : K.IsStrictlyLE a) (i : ℤ) :
    Epi ((augmentation X n a K hK).f i) :=
  SheafOfModules.RingedSite.BoundedAboveFlatReplacement.comparison_epi_f.{u + 1, u, 0, 0} _ _ _ _ _

theorem resolution_termwiseFlat (a : ℤ) (K : Complex X n) :
    letI := SheafOfModules.RingedSite.Tensor.CoefficientChange.monoidalCategory.{u + 1, u, 0, u + 1}
      (coefficientSheaf X n)
    HomologicalComplex.IsTermwiseFlat (resolution X n a K) :=
  SheafOfModules.RingedSite.BoundedAboveFlatReplacement.complex_termwiseFlat.{u + 1, u, 0, 0} _ _ _

theorem resolution_isKFlat (a : ℤ) (K : Complex X n) :
    letI := SheafOfModules.RingedSite.Tensor.CoefficientChange.monoidalCategory.{u + 1, u, 0, u + 1}
      (coefficientSheaf X n)
    letI := SheafOfModules.RingedSite.BoundedAboveFlatReplacement.canonicalTensor_preadditive.{u + 1, u, 0, 0}
      (coefficientSheaf X n)
    (resolution X n a K).IsKFlat :=
  SheafOfModules.RingedSite.BoundedAboveFlatReplacement.complex_isKFlat.{u + 1, u, 0, 0} _ _ _

end AlgebraicGeometry.Scheme.Etale.Module.KFlatResolution.NativeBoundedAbove
