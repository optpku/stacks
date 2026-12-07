module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Sheafification
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Sheafification.Big
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.FiniteEvaluation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Functor
public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections.Sheaf

/-!
# Associated modules on small standard scheme sites

This module constructs the structure sheaf and associated-module equivalence
on the small presentation of each of the five standard scheme sites.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry TensorProduct ChangeOfRings

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AssociatedModule.StandardSmall

/-- The global-functions presheaf on the small `τ`-site of `S`. -/
abbrev structurePresheaf (τ : StandardTopology) (S : Scheme.{u}) :
    (StandardTopology.Small.site τ S)ᵒᵖ ⥤ RingCat.{u} :=
  Scheme.Over.structurePresheaf (StandardTopology.Small.toOver τ S)

/-- The small standard structure presheaf is obtained from the canonical
functor to `Over S`. -/
theorem structurePresheaf_def (τ : StandardTopology) (S : Scheme.{u}) :
    structurePresheaf τ S =
      Scheme.Over.structurePresheaf (StandardTopology.Small.toOver τ S) := rfl

/-- The global-functions presheaf is a sheaf on every small standard site. -/
theorem structurePresheafIsSheaf (τ : StandardTopology) (S : Scheme.{u}) :
    Presheaf.IsSheaf (StandardTopology.Small.topology τ S)
      (structurePresheaf τ S) := by
  let X : Over S := Over.mk (𝟙 S)
  letI : (StandardTopology.BigSheafification.Local.inclusion τ X).IsContinuous
      (StandardTopology.Small.topology τ S) (τ.overTopology S) := by
    exact StandardTopology.BigSheafification.Local.inclusion_isContinuous τ X
  have h := Functor.op_comp_isSheaf_of_isSheaf
      (F := StandardTopology.BigSheafification.Local.inclusion τ X)
      (J := StandardTopology.Small.topology τ S)
      (K := τ.overTopology S)
      (P := Scheme.Site.structurePresheaf (Over.forget S))
      (h := AlgebraicGeometry.StandardTopology.Big.structurePresheaf_isSheaf τ S)
  have eincl : StandardTopology.BigSheafification.Local.inclusion τ X =
      StandardTopology.Small.toOver τ S := by
    dsimp [StandardTopology.BigSheafification.Local.inclusion, X]
    rfl
  rw [eincl] at h
  exact h

/-- The structure sheaf on the small `τ`-site of `S`. -/
noncomputable def structureSheaf (τ : StandardTopology) (S : Scheme.{u}) :
    Sheaf (StandardTopology.Small.topology τ S) RingCat.{u} :=
  ⟨structurePresheaf τ S, structurePresheafIsSheaf τ S⟩

/-- The underlying presheaf of the small standard structure sheaf is the
global-functions presheaf. -/
theorem structureSheaf_obj (τ : StandardTopology) (S : Scheme.{u}) :
    (structureSheaf τ S).obj = structurePresheaf τ S := rfl

/-- Pullback sections of a quasi-coherent module form a sheaf on every small
standard site. -/
theorem modulePresheafIsSheaf (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    Presheaf.IsSheaf (StandardTopology.Small.topology τ S)
      (Scheme.Modules.pullbackSectionsPresheaf
        (StandardTopology.Small.toOver τ S) F).presheaf := sorry

/-- The module sheaf on the small `τ`-site associated to `F`. -/
noncomputable def module (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] : SheafOfModules (structureSheaf τ S) :=
  ⟨Scheme.Modules.pullbackSectionsPresheaf
      (StandardTopology.Small.toOver τ S) F,
    modulePresheafIsSheaf τ S F⟩

/-- The underlying module presheaf is the pullback-sections presheaf. -/
theorem module_val (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    (module τ S F).val = Scheme.Modules.pullbackSectionsPresheaf
      (StandardTopology.Small.toOver τ S) F := rfl

/-- The associated module of a quasi-coherent module is quasi-coherent on
every small standard site. -/
theorem moduleIsQuasicoherent (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    (module τ S F).IsQuasicoherent := sorry

/-- The functor sending a quasi-coherent module on `S` to its associated
quasi-coherent module on the small `τ`-site. -/
noncomputable def functor (τ : StandardTopology) (S : Scheme.{u}) :
    Scheme.QCoh S ⥤
      (SheafOfModules.isQuasicoherent (structureSheaf τ S)).FullSubcategory where
  obj F := ⟨module τ S F.obj, moduleIsQuasicoherent τ S F.obj⟩
  map {F G} φ :=
    ⟨⟨(Scheme.Modules.pullbackSectionsFunctor
      (StandardTopology.Small.toOver τ S)).map φ.hom⟩⟩
  map_id F := by
    apply ObjectProperty.hom_ext
    apply SheafOfModules.hom_ext
    exact (Scheme.Modules.pullbackSectionsFunctor
      (StandardTopology.Small.toOver τ S)).map_id F.obj
  map_comp φ ψ := by
    apply ObjectProperty.hom_ext
    apply SheafOfModules.hom_ext
    exact (Scheme.Modules.pullbackSectionsFunctor
      (StandardTopology.Small.toOver τ S)).map_comp φ.hom ψ.hom

/-- The underlying sheaf of `functor τ S` is the associated module. -/
theorem functor_obj (τ : StandardTopology) (S : Scheme.{u}) (F : Scheme.QCoh S) :
    ((functor τ S).obj F).obj = module τ S F.obj := rfl

/-- The underlying presheaf morphism of `functor τ S` is the canonical
pullback-sections morphism. -/
theorem functor_map (τ : StandardTopology) (S : Scheme.{u})
    {F G : Scheme.QCoh S} (φ : F ⟶ G) :
    ((functor τ S).map φ).hom.val =
      (Scheme.Modules.pullbackSectionsFunctor
        (StandardTopology.Small.toOver τ S)).map φ.hom := rfl

/-- The open subscheme as an actual étale object over the original base. -/
abbrev etaleOpenChart {S : Scheme.{u}} (p : S.Etale) (W : p.left.Opens) : S.Etale :=
  MorphismProperty.Over.mk (P := @Etale) ⊤ (W.ι ≫ p.hom) inferInstance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual open subschemes of an arbitrary étale chart, regarded as
objects over that chart in the small étale site. -/
def etaleOpensToOver {S : Scheme.{u}} (p : S.Etale) :
    p.left.Opens ⥤ Over p where
  obj W := Over.mk (MorphismProperty.Over.homMk
    (A := etaleOpenChart p W) (B := p) W.ι rfl)
  map {V W} i := Over.homMk
    (MorphismProperty.Over.homMk
      (A := etaleOpenChart p V) (B := etaleOpenChart p W)
      (p.left.homOfLE i.le) (by
        change p.left.homOfLE i.le ≫ (W.ι ≫ p.hom) = V.ι ≫ p.hom
        rw [← Category.assoc, Scheme.homOfLE_ι])) (by
      apply MorphismProperty.Over.Hom.ext
      exact Scheme.homOfLE_ι p.left i.le)
  map_id W := by
    apply Over.OverMorphism.ext
    apply MorphismProperty.Over.Hom.ext
    exact Scheme.homOfLE_rfl _ _
  map_comp i j := by
    apply Over.OverMorphism.ext
    apply MorphismProperty.Over.Hom.ext
    exact (Scheme.homOfLE_homOfLE p.left i.le j.le).symm

/-- Evaluate the actual small-site slice on every Zariski open of the chart. -/
abbrev etaleOpenEvaluation {S : Scheme.{u}} (F : Scheme.QCoh S) (p : S.Etale) :=
  (etaleOpensToOver p).op ⋙ (((functor .etale S).obj F).obj.over p).val.presheaf

/-- Forgetting the slice module structure gives exactly the pullback-sections
presheaf of the composite open chart. The comparison is the identity on sections. -/
def etaleOpenEvaluationOverIso {S : Scheme.{u}} (F : Scheme.QCoh S) (p : S.Etale) :
    etaleOpenEvaluation F p ≅
      p.left.restrictFunctor.op ⋙ (Over.map p.hom).op ⋙
        Modules.PullbackSections.over S F.obj :=
  NatIso.ofComponents (fun W ↦ Iso.refl _) (by
    intro V W i
    ext s
    rfl)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Comparison with the raw sections of the scheme pullback on an arbitrary
étale chart. Its components use pullback composition and open restriction. -/
def etaleOpenEvaluationIso {S : Scheme.{u}} (F : Scheme.QCoh S) (p : S.Etale) :
    etaleOpenEvaluation F p ≅ ((Modules.pullback p.hom).obj F.obj).presheaf :=
  etaleOpenEvaluationOverIso F p ≪≫
    (Functor.isoWhiskerLeft p.left.restrictFunctor.op
      (Modules.PullbackSections.baseChangeIso p.hom F.obj).symm) ≪≫
      Modules.PullbackSections.openRestrictionIso ((Modules.pullback p.hom).obj F.obj)

/-- The component is the inverse pullback-composition comparison followed by
open restriction, rather than an independently chosen isomorphism. -/
theorem etaleOpenEvaluationIso_hom {S : Scheme.{u}} (F : Scheme.QCoh S)
    (p : S.Etale) (W : p.left.Opens) :
    (etaleOpenEvaluationIso F p).hom.app (Opposite.op W) =
      Modules.globalSectionsMap ((Modules.pullbackComp W.ι p.hom).inv.app F.obj) ≫
        (Modules.PullbackSections.openValueIso
          ((Modules.pullback p.hom).obj F.obj) W).hom := by
  change 𝟙 _ ≫ _ = _
  exact Category.id_comp _

/-- All slice restrictions become the original module's restriction maps. -/
theorem etaleOpenEvaluationIso_restrict {S : Scheme.{u}} (F : Scheme.QCoh S)
    (p : S.Etale) {V W : p.left.Opens} (i : V ⟶ W) :
    (etaleOpenEvaluation F p).map i.op ≫
        (etaleOpenEvaluationIso F p).hom.app (Opposite.op V) =
      (etaleOpenEvaluationIso F p).hom.app (Opposite.op W) ≫
        ((Modules.pullback p.hom).obj F.obj).presheaf.map i.op :=
  (etaleOpenEvaluationIso F p).hom.naturality i.op

set_option backward.isDefEq.respectTransparency false in
/-- The open evaluation comparison transports scalars by the inverse open
immersion coefficient isomorphism, followed by the specified image-open equality. -/
theorem etaleOpenEvaluationIso_smul {S : Scheme.{u}} (F : Scheme.QCoh S)
    (p : S.Etale) (W : p.left.Opens) (r : Γ(W.toScheme, ⊤))
    (s : (((functor .etale S).obj F).obj.over p).val.obj
      (Opposite.op ((etaleOpensToOver p).obj W))) :
    ((etaleOpenEvaluationIso F p).hom.app (Opposite.op W)).hom (r • s) =
      (p.left.presheaf.map (eqToHom W.ι_image_top.symm).op)
          ((W.ι.appIso ⊤).inv r) •
        ((etaleOpenEvaluationIso F p).hom.app (Opposite.op W)).hom s := by
  rw [etaleOpenEvaluationIso_hom]
  let M := (Modules.pullback p.hom).obj F.obj
  change M.val.map (eqToHom W.ι_image_top.symm).op
      ((((Modules.restrictFunctorIsoPullback W.ι).inv.app M).val.app
        (Opposite.op ⊤)).hom
          ((((Modules.pullbackComp W.ι p.hom).inv.app F.obj).val.app
            (Opposite.op ⊤)).hom (r • s))) = _
  rw [LinearMap.map_smul, LinearMap.map_smul]
  exact PresheafOfModules.map_smul _ _ _ _

/-- The specified affine comparison for the value of the small-site associated module.
The base scheme and the selected chart are both required to be affine. -/
noncomputable def affineValueIso (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left] :
    (ModuleCat.extendScalars
      ((StandardTopology.Small.toOver τ S).obj U.unop).hom.appTop.hom).obj
        (Scheme.Modules.PullbackSections.sectionModule F) ≅
      (module τ S F).val.obj U :=
  Scheme.Modules.pullbackSectionsAffineIso (StandardTopology.Small.toOver τ S) F U

/-- Read an actual local generator on the slice at the chart identity, then express it
in the specified affine tensor coordinates. The index type is retained verbatim. -/
noncomputable def affineLocalGenerator (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (G : ((module τ S F).over U.unop).GeneratingSections) (i : G.I) :=
  (affineValueIso τ S F U).inv.hom
    ((G.s i).eval (Opposite.op (Over.mk (𝟙 U.unop))))

/-- The transported generator gives back precisely the supplied section at the chart identity. -/
@[simp] theorem affineLocalGenerator_spec (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (G : ((module τ S F).over U.unop).GeneratingSections) (i : G.I) :
    (affineValueIso τ S F U).hom.hom (affineLocalGenerator τ S F U G i) =
      (G.s i).eval (Opposite.op (Over.mk (𝟙 U.unop))) :=
  ConcreteCategory.congr_hom (affineValueIso τ S F U).inv_hom_id _

/-- The actual `Fin g` presentation on an affine chart, obtained from the supplied slice
sections and a supplied enumeration of their indices. No generators or inverses are chosen. -/
noncomputable def affineLocalPresentation (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (G : ((module τ S F).over U.unop).GeneratingSections)
    (g : ℕ) (b : G.I ≃ Fin g) :
    ModuleCat.of Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤)
      (Fin g →₀ Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤)) ⟶
      (module τ S F).val.obj U :=
  ModuleCat.ofHom (Finsupp.linearCombination _
    (fun i : Fin g ↦ affineLocalGenerator τ S F U G (b.symm i))) ≫
      (affineValueIso τ S F U).hom

/-! The following comparison makes the preceding presentation map visibly
invertible when the supplied sheaf presentation is an isomorphism. -/

/-- Reindex a finite free coordinate module by the supplied enumeration. -/
noncomputable def affineLocalCoordinateEquiv
    (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (G : ((module τ S F).over U.unop).GeneratingSections)
    (g : ℕ) (b : G.I ≃ Fin g) :
    (Fin g →₀ Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤)) ≃ₗ[
      Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤)]
      (G.I → Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤)) := by
  let A := Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤)
  let e : (Fin g →₀ A) ≃ₗ[A] (G.I → A) :=
    { toFun := fun x i => x (b i)
      invFun := fun y => Finsupp.equivFunOnFinite.symm (fun j => y (b.symm j))
      left_inv := by
        intro x
        ext j
        simp
      right_inv := by
        intro y
        funext i
        simp
      map_add' := by
        intro x y
        funext i
        simp
      map_smul' := by
        intro a x
        funext i
        simp }
  exact e

/-- The canonical comparison from explicit `Fin g` coordinates to the value of the
finite free sheaf on the slice terminal object. -/
noncomputable def affineLocalFreeEvaluationIso
    (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (G : ((module τ S F).over U.unop).GeneratingSections)
    (g : ℕ) (b : G.I ≃ Fin g) :
    ModuleCat.of Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤)
        (Fin g →₀ Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤)) ≅
      (SheafOfModules.evaluation ((structureSheaf τ S).over U.unop)
        (Opposite.op (Over.mk (𝟙 U.unop)))).obj
        (SheafOfModules.free G.I) := by
  let R := (structureSheaf τ S).over U.unop
  let W := Opposite.op (Over.mk (𝟙 U.unop))
  letI : Finite G.I := Finite.of_equiv (Fin g) b.symm
  exact (affineLocalCoordinateEquiv τ S F U G g b).toModuleIso ≪≫
    (SheafOfModules.freeEvaluationIso R G.I W).symm

theorem affineLocalPresentation_eq_evaluation
    (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (G : ((module τ S F).over U.unop).GeneratingSections)
    (g : ℕ) (b : G.I ≃ Fin g) :
    affineLocalPresentation τ S F U G g b =
      (affineLocalFreeEvaluationIso τ S F U G g b).hom ≫
        (SheafOfModules.evaluation ((structureSheaf τ S).over U.unop)
          (Opposite.op (Over.mk (𝟙 U.unop)))).map G.π := by
  classical
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro i a
  let R := (structureSheaf τ S).over U.unop
  let W := Opposite.op (Over.mk (𝟙 U.unop))
  letI : Finite G.I := Finite.of_equiv (Fin g) b.symm
  have he1 :
      (affineLocalFreeEvaluationIso τ S F U G g b).hom (Finsupp.single i 1) =
        (SheafOfModules.freeSection (R := R) (b.symm i)).val W := by
    apply (SheafOfModules.freeEvaluationIso R G.I W).toLinearEquiv.injective
    change (SheafOfModules.freeEvaluationIso R G.I W).hom.hom
        ((SheafOfModules.freeEvaluationIso R G.I W).inv.hom
          ((affineLocalCoordinateEquiv τ S F U G g b).toModuleIso.hom.hom
            (Finsupp.single i 1))) = _
    rw [← ModuleCat.comp_apply]
    rw [Iso.inv_hom_id]
    simp only [ModuleCat.id_apply]
    change (affineLocalCoordinateEquiv τ S F U G g b) (Finsupp.single i 1) =
      (SheafOfModules.freeEvaluationIso R G.I W).hom.hom
        ((SheafOfModules.freeSection (R := R) (b.symm i)).val W)
    rw [SheafOfModules.freeEvaluationIso_freeSection]
    ext j
    by_cases h : b j = i
    · subst i
      dsimp [affineLocalCoordinateEquiv]
      simp only [Finsupp.single_eq_same]
      rw [Pi.basisFun_apply]
      simp [b.symm_apply_apply]
      rfl
    · dsimp [affineLocalCoordinateEquiv]
      simp only [Finsupp.single_apply, if_neg h]
      rw [Pi.basisFun_apply]
      have h' : b.symm i ≠ j := by
        intro q
        apply h
        rw [← q, b.apply_symm_apply]
      have h'' : i ≠ b j := Ne.symm h
      rw [Pi.single_apply, if_neg h'', if_neg (Ne.symm h')]
      rfl
  rw [← Finsupp.smul_single_one i a]
  simp only [map_smul]
  congr 1
  change (affineLocalPresentation τ S F U G g b).hom (Finsupp.single i 1) =
    ((SheafOfModules.evaluation R W).map G.π).hom
      ((affineLocalFreeEvaluationIso τ S F U G g b).hom (Finsupp.single i 1))
  rw [he1]
  change (affineValueIso τ S F U).hom.hom
      (Finsupp.linearCombination _
        (fun i : Fin g ↦ affineLocalGenerator τ S F U G (b.symm i))
        (Finsupp.single i 1)) = _
  rw [Finsupp.linearCombination_single, one_smul, affineLocalGenerator_spec]
  change (G.s (b.symm i)).eval W =
    (((((module τ S F).over U.unop).freeHomEquiv.symm G.s).val.app W)
      ((SheafOfModules.freeSection (R := R) (b.symm i)).val W))
  exact (congrArg (fun t ↦ t.val W)
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection (G.s) (b.symm i))).symm

instance affineLocalPresentation_isIso
    (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (G : ((module τ S F).over U.unop).GeneratingSections)
    (g : ℕ) (b : G.I ≃ Fin g) [IsIso G.π] :
    IsIso (affineLocalPresentation τ S F U G g b) := by
  rw [affineLocalPresentation_eq_evaluation]
  exact IsIso.comp_isIso'
    (affineLocalFreeEvaluationIso τ S F U G g b).isIso_hom
    (Functor.map_isIso (SheafOfModules.evaluation ((structureSheaf τ S).over U.unop)
      (Opposite.op (Over.mk (𝟙 U.unop)))) G.π)

/-- Each standard basis vector maps to the corresponding original local section. -/
@[simp] theorem affineLocalPresentation_single (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (G : ((module τ S F).over U.unop).GeneratingSections)
    (g : ℕ) (b : G.I ≃ Fin g) (i : Fin g) :
    (affineLocalPresentation τ S F U G g b).hom (Finsupp.single i 1) =
      (G.s (b.symm i)).eval (Opposite.op (Over.mk (𝟙 U.unop))) := by
  change (affineValueIso τ S F U).hom.hom
    (Finsupp.linearCombination _
      (fun j : Fin g ↦ affineLocalGenerator τ S F U G (b.symm j))
        (Finsupp.single i 1)) = _
  rw [Finsupp.linearCombination_single, one_smul, affineLocalGenerator_spec]

/-- Transport a supplied finite free presentation to the actual affine chart value.
No basis or comparison is chosen: the final map is the canonical tensor-to-sections map. -/
noncomputable def affinePresentationMap (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (g : ℕ) (π : ModuleCat.of Γ(S, ⊤) (Fin g → Γ(S, ⊤)) ⟶
      Scheme.Modules.PullbackSections.sectionModule F) :=
  (ModuleCat.extendScalars
    ((StandardTopology.Small.toOver τ S).obj U.unop).hom.appTop.hom).map π ≫
      (affineValueIso τ S F U).hom

/-- A supplied free trivialization stays invertible after transport to the chart. -/
instance affinePresentationMap_isIso (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (g : ℕ) (π : ModuleCat.of Γ(S, ⊤) (Fin g → Γ(S, ⊤)) ⟶
      Scheme.Modules.PullbackSections.sectionModule F) [IsIso π] :
    IsIso (affinePresentationMap τ S F U g π) := by
  dsimp only [affinePresentationMap]
  infer_instance

/-- Computation of the transported presentation in the specified affine coordinates. -/
theorem affinePresentationMap_eq (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (g : ℕ) (π : ModuleCat.of Γ(S, ⊤) (Fin g → Γ(S, ⊤)) ⟶
      Scheme.Modules.PullbackSections.sectionModule F) :
    affinePresentationMap τ S F U g π =
      (ModuleCat.extendScalars
        ((StandardTopology.Small.toOver τ S).obj U.unop).hom.appTop.hom).map π ≫
          Scheme.Modules.PullbackSections.tensorToSections
            ((StandardTopology.Small.toOver τ S).obj U.unop).hom F := rfl

/-- On a pure tensor of a vector in the supplied `Fin g` presentation, the chart map
pulls back that vector's section and multiplies by the chart coefficient. -/
@[simp] theorem affinePresentationMap_tmul (τ : StandardTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent]
    (U : (StandardTopology.Small.site τ S)ᵒᵖ)
    [IsAffine S] [IsAffine ((StandardTopology.Small.toOver τ S).obj U.unop).left]
    (g : ℕ) (π : ModuleCat.of Γ(S, ⊤) (Fin g → Γ(S, ⊤)) ⟶
      Scheme.Modules.PullbackSections.sectionModule F)
    (a : Γ(((StandardTopology.Small.toOver τ S).obj U.unop).left, ⊤))
    (v : Fin g → Γ(S, ⊤)) :
    (affinePresentationMap τ S F U g π).hom
      (a ⊗ₜ[Γ(S, ⊤), ((StandardTopology.Small.toOver τ S).obj U.unop).hom.appTop.hom] v) =
        a • (Scheme.Modules.globalSectionsPullback
          ((StandardTopology.Small.toOver τ S).obj U.unop).hom F).hom (π.hom v) := by
  change (Scheme.Modules.PullbackSections.tensorToSections
    ((StandardTopology.Small.toOver τ S).obj U.unop).hom F).hom
      (a ⊗ₜ[Γ(S, ⊤), ((StandardTopology.Small.toOver τ S).obj U.unop).hom.appTop.hom]
        (π.hom v)) = _
  exact Scheme.Modules.PullbackSections.tensorToSections_tmul _ _ _ _

namespace functor

/-- The associated-module functor to every small standard site is an
equivalence. -/
instance isEquivalence (τ : StandardTopology) (S : Scheme.{u}) :
    (functor τ S).IsEquivalence := sorry

end functor

end AlgebraicGeometry.Scheme.AssociatedModule.StandardSmall
