module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.Presentation.Homotopy
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical presentation maps for a tower of ring sheaves

For a tower `O₁ ⟶ O₂ ⟶ O₃`, the canonical polynomial presentations are related in two
independent ways.  The first changes the generators along `O₂ ⟶ O₃` while keeping the
coefficient ring `O₁`; the second changes coefficients from `O₁` to `O₂` while keeping the
generators `O₃`.  Keeping these maps separate exposes the two functorial directions needed by
transitivity constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf

noncomputable section

universe u

namespace SheafOfModules.RingedSite.NaiveCotangent.Presentation

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable {O₁ O₂ O₃ : Sheaf J CommRingCat.{u}}

/-- Lemma 17.31.5 (0E1Y): the canonical map `O₁[O₂] ⟶ O₁[O₃]` obtained by
sending each generator from `O₂` through `alpha : O₂ ⟶ O₃`. -/
@[stacks 0E1Y "generator map between canonical presentations"]
noncomputable abbrev generatorMap (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    FreeAlgebra.Presentation.underlying O₁ (Under.mk phi) ⟶
      FreeAlgebra.Presentation.underlying O₁ (Under.mk (phi ≫ alpha)) :=
  (FreeAlgebra.evaluation
    (Under.mk (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha))))
    (FreeAlgebra.Presentation.generators (Under.mk phi))
    ((sheafForget J).map alpha ≫
      FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha)))).right

/-- The generator map preserves the structure maps from `O₁`. -/
theorem generatorMap_baseSq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CommSq (𝟙 O₁) (FreeAlgebra.Presentation.base O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha)))
        (generatorMap phi alpha) := by
  refine ⟨?_⟩
  exact (Category.id_comp _).trans
    (FreeAlgebra.evaluation_base
      (Under.mk (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha))))
      (FreeAlgebra.Presentation.generators (Under.mk phi))
      ((sheafForget J).map alpha ≫
        FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha)))).symm

/-- Evaluation after the generator map agrees with evaluation followed by `alpha`. -/
theorem generatorMap_targetSq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CommSq (generatorMap phi alpha) (FreeAlgebra.Presentation.map O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha))) alpha := by
  refine ⟨?_⟩
  have hb₁ : FreeAlgebra.Presentation.base O₁ (Under.mk phi) ≫
      (generatorMap phi alpha ≫ FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha))) =
      phi ≫ alpha := by
    rw [← Category.assoc, ← (generatorMap_baseSq phi alpha).w]
    rw [Category.id_comp, FreeAlgebra.Presentation.base_map]
    rfl
  have hb₂ : FreeAlgebra.Presentation.base O₁ (Under.mk phi) ≫
      (FreeAlgebra.Presentation.map O₁ (Under.mk phi) ≫ alpha) = phi ≫ alpha := by
    rw [← Category.assoc, FreeAlgebra.Presentation.base_map]
    rfl
  apply congrArg Under.Hom.right
    (CategoryTheory.Sheaf.FreeAlgebra.hom_ext (Under.homMk _ hb₁) (Under.homMk _ hb₂) ?_)
  change FreeAlgebra.Presentation.generator O₁ (Under.mk phi) ≫
      (sheafForget J).map (generatorMap phi alpha ≫
        FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha))) =
    FreeAlgebra.Presentation.generator O₁ (Under.mk phi) ≫
      (sheafForget J).map (FreeAlgebra.Presentation.map O₁ (Under.mk phi) ≫ alpha)
  have hg : FreeAlgebra.Presentation.generator O₁ (Under.mk phi) ≫
      (sheafForget J).map (generatorMap phi alpha) =
      (sheafForget J).map alpha ≫
        FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha)) :=
    FreeAlgebra.evaluation_generator
    (Under.mk (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha))))
    (FreeAlgebra.Presentation.generators (Under.mk phi))
    ((sheafForget J).map alpha ≫
      FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha)))
  simp only [Functor.map_comp, ← Category.assoc]
  rw [hg]
  have hl : ((sheafForget J).map alpha ≫
      FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha))) ≫
        (sheafForget J).map (FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha))) =
      (sheafForget J).map alpha :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun f ↦ (sheafForget J).map alpha ≫ f)
        (FreeAlgebra.Presentation.generator_map O₁ (Under.mk (phi ≫ alpha)))).trans
          (Category.comp_id _))
  have hr : (FreeAlgebra.Presentation.generator O₁ (Under.mk phi) ≫
      (sheafForget J).map (FreeAlgebra.Presentation.map O₁ (Under.mk phi))) ≫
        (sheafForget J).map alpha = (sheafForget J).map alpha :=
    (congrArg (fun f ↦ f ≫ (sheafForget J).map alpha)
      (FreeAlgebra.Presentation.generator_map O₁ (Under.mk phi))).trans
        (Category.id_comp _)
  exact hl.trans hr.symm

/-- Lemma 17.31.5 (0E1Y): the canonical map `O₁[O₃] ⟶ O₂[O₃]` obtained by
changing coefficients along `phi : O₁ ⟶ O₂` and fixing every generator from `O₃`. -/
@[stacks 0E1Y "coefficient map between canonical presentations"]
noncomputable abbrev coefficientMap (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    FreeAlgebra.Presentation.underlying O₁ (Under.mk (phi ≫ alpha)) ⟶
      FreeAlgebra.Presentation.underlying O₂ (Under.mk alpha) :=
  (FreeAlgebra.evaluation
    (Under.mk (phi ≫ FreeAlgebra.Presentation.base O₂ (Under.mk alpha)))
    (FreeAlgebra.Presentation.generators (Under.mk (phi ≫ alpha)))
    (FreeAlgebra.Presentation.generator O₂ (Under.mk alpha))).right

/-- The coefficient map intertwines the structure maps from `O₁` and `O₂`. -/
theorem coefficientMap_baseSq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CommSq phi (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha)))
      (FreeAlgebra.Presentation.base O₂ (Under.mk alpha)) (coefficientMap phi alpha) := by
  exact ⟨(FreeAlgebra.evaluation_base
    (Under.mk (phi ≫ FreeAlgebra.Presentation.base O₂ (Under.mk alpha)))
    (FreeAlgebra.Presentation.generators (Under.mk (phi ≫ alpha)))
    (FreeAlgebra.Presentation.generator O₂ (Under.mk alpha))).symm⟩

/-- Evaluation is unchanged by the coefficient map. -/
theorem coefficientMap_targetSq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CommSq (coefficientMap phi alpha)
      (FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha)))
      (FreeAlgebra.Presentation.map O₂ (Under.mk alpha)) (𝟙 O₃) := by
  refine ⟨?_⟩
  erw [Category.comp_id]
  have hb : FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha)) ≫
      (coefficientMap phi alpha ≫ FreeAlgebra.Presentation.map O₂ (Under.mk alpha)) =
      phi ≫ alpha := by
    rw [← Category.assoc, ← (coefficientMap_baseSq phi alpha).w,
      Category.assoc, FreeAlgebra.Presentation.base_map]
    rfl
  apply congrArg Under.Hom.right
    (CategoryTheory.Sheaf.FreeAlgebra.hom_ext (Under.homMk _ hb)
      (FreeAlgebra.Presentation.hom O₁ (Under.mk (phi ≫ alpha))) ?_)
  change FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha)) ≫
      (sheafForget J).map (coefficientMap phi alpha ≫
        FreeAlgebra.Presentation.map O₂ (Under.mk alpha)) =
    FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha)) ≫
      (sheafForget J).map (FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha)))
  have hg : FreeAlgebra.Presentation.generator O₁ (Under.mk (phi ≫ alpha)) ≫
      (sheafForget J).map (coefficientMap phi alpha) =
      FreeAlgebra.Presentation.generator O₂ (Under.mk alpha) :=
    FreeAlgebra.evaluation_generator
    (Under.mk (phi ≫ FreeAlgebra.Presentation.base O₂ (Under.mk alpha)))
    (FreeAlgebra.Presentation.generators (Under.mk (phi ≫ alpha)))
    (FreeAlgebra.Presentation.generator O₂ (Under.mk alpha))
  rw [Functor.map_comp, ← Category.assoc, hg]
  exact (FreeAlgebra.Presentation.generator_map O₂ (Under.mk alpha)).trans
    (FreeAlgebra.Presentation.generator_map O₁ (Under.mk (phi ≫ alpha))).symm

/-- Lemma 17.31.5 (0E1Y): the morphism from the canonical presentation of
`O₁ ⟶ O₂` to that of `O₁ ⟶ O₃`, induced by `alpha : O₂ ⟶ O₃`. -/
@[stacks 0E1Y "generator morphism of canonical presentations"]
noncomputable def generatorHom (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    Hom (FreeAlgebra.Presentation.base O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.map O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha)))
      (FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha))) where
  base := 𝟙 O₁
  middle := generatorMap phi alpha
  target := alpha
  baseSq := generatorMap_baseSq phi alpha
  targetSq := generatorMap_targetSq phi alpha

/-- Lemma 17.31.5 (0E1Y): the morphism from the canonical presentation of
`O₁ ⟶ O₃` to that of `O₂ ⟶ O₃`, induced by changing coefficients along
`phi : O₁ ⟶ O₂`. -/
@[stacks 0E1Y "coefficient morphism of canonical presentations"]
noncomputable def coefficientHom (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    Hom (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha)))
      (FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha)))
      (FreeAlgebra.Presentation.base O₂ (Under.mk alpha))
      (FreeAlgebra.Presentation.map O₂ (Under.mk alpha)) where
  base := phi
  middle := coefficientMap phi alpha
  target := 𝟙 O₃
  baseSq := coefficientMap_baseSq phi alpha
  targetSq := coefficientMap_targetSq phi alpha

variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Lemma 17.31.5 (0E1Y): the base-change map
`O₃ ⊗[O₂] NL(O₂/O₁) ⟶ NL(O₃/O₁)` induced by the generator morphism of canonical
presentations. -/
@[stacks 0E1Y "left map in naive-cotangent transitivity"]
noncomputable abbrev left (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    (extendComplex alpha).obj (NaiveCotangent.obj O₁ (Under.mk phi)) ⟶
      NaiveCotangent.obj O₁ (Under.mk (phi ≫ alpha)) :=
  Hom.map (generatorHom phi alpha)

/-- Lemma 17.31.5 (0E1Y): the comparison
`NL(O₃/O₁) ⟶ NL(O₃/O₂)` induced by changing coefficients between the canonical
presentations. -/
@[stacks 0E1Y "comparison map in naive-cotangent transitivity"]
noncomputable def comparison (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    NaiveCotangent.obj O₁ (Under.mk (phi ≫ alpha)) ⟶
      NaiveCotangent.obj O₂ (Under.mk alpha) :=
  (extendComplexIdIso O₃).inv.app (NaiveCotangent.obj O₁ (Under.mk (phi ≫ alpha))) ≫
    Hom.map (coefficientHom phi alpha)

/-- The presentation map factoring through `O₂`, regarded as a morphism between the canonical
presentations of `O₁ ⟶ O₂` and `O₂ ⟶ O₃`. -/
noncomputable abbrev constantMap (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    FreeAlgebra.Presentation.underlying O₁ (Under.mk phi) ⟶
      FreeAlgebra.Presentation.underlying O₂ (Under.mk alpha) :=
  FreeAlgebra.Presentation.map O₁ (Under.mk phi) ≫
    FreeAlgebra.Presentation.base O₂ (Under.mk alpha)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The generator-coefficient presentation map is compatible with the base map `phi`. -/
theorem compositeMap_baseSq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CommSq phi (FreeAlgebra.Presentation.base O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.base O₂ (Under.mk alpha))
        (generatorMap phi alpha ≫ coefficientMap phi alpha) := by
  have hg : FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha)) =
      FreeAlgebra.Presentation.base O₁ (Under.mk phi) ≫ generatorMap phi alpha :=
    (Category.id_comp _).symm.trans (generatorMap_baseSq phi alpha).w
  exact ⟨(coefficientMap_baseSq phi alpha).w.trans
    ((congrArg (fun f ↦ f ≫ coefficientMap phi alpha) hg).trans
      (Category.assoc _ _ _))⟩

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The presentation map factoring through `O₂` is compatible with the base map `phi`. -/
theorem constantMap_baseSq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CommSq phi (FreeAlgebra.Presentation.base O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.base O₂ (Under.mk alpha)) (constantMap phi alpha) := by
  exact ⟨(congrArg
    (fun f ↦ f ≫ FreeAlgebra.Presentation.base O₂ (Under.mk alpha))
    (FreeAlgebra.Presentation.base_map O₁ (Under.mk phi))).symm.trans
      (Category.assoc _ _ _)⟩

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The generator-coefficient presentation map is compatible with the target map `alpha`. -/
theorem compositeMap_targetSq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CommSq (generatorMap phi alpha ≫ coefficientMap phi alpha)
      (FreeAlgebra.Presentation.map O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.map O₂ (Under.mk alpha)) alpha := by
  have hc : coefficientMap phi alpha ≫ FreeAlgebra.Presentation.map O₂ (Under.mk alpha) =
      FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha)) :=
    (coefficientMap_targetSq phi alpha).w.trans (Category.comp_id _)
  exact ⟨(Category.assoc _ _ _).trans
    ((congrArg (fun f ↦ generatorMap phi alpha ≫ f) hc).trans
      (generatorMap_targetSq phi alpha).w)⟩

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The presentation map factoring through `O₂` is compatible with the target map `alpha`. -/
theorem constantMap_targetSq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    CommSq (constantMap phi alpha) (FreeAlgebra.Presentation.map O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.map O₂ (Under.mk alpha)) alpha := by
  exact ⟨(Category.assoc _ _ _).trans
    (congrArg (fun f ↦ FreeAlgebra.Presentation.map O₁ (Under.mk phi) ≫ f)
      (FreeAlgebra.Presentation.base_map O₂ (Under.mk alpha)))⟩

/-- Lemma 17.31.5 (0E1Y): the two canonical parallel morphisms from the presentation of
`O₁ ⟶ O₂` to the presentation of `O₂ ⟶ O₃`. -/
@[stacks 0E1Y "canonical parallel morphisms for transitivity"]
noncomputable def towerParallel (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    Hom.Parallel (FreeAlgebra.Presentation.base O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.map O₁ (Under.mk phi))
      (FreeAlgebra.Presentation.base O₂ (Under.mk alpha))
      (FreeAlgebra.Presentation.map O₂ (Under.mk alpha)) where
  base := phi
  first := generatorMap phi alpha ≫ coefficientMap phi alpha
  second := constantMap phi alpha
  target := alpha
  firstBaseSq := compositeMap_baseSq phi alpha
  secondBaseSq := constantMap_baseSq phi alpha
  firstTargetSq := compositeMap_targetSq phi alpha
  secondTargetSq := constantMap_targetSq phi alpha

section PresentationMapCalculations

variable {A P B A' P' B' : Sheaf J CommRingCat.{u}}
variable {φ : A ⟶ P} {α : P ⟶ B} {φ' : A' ⟶ P'} {α' : P' ⟶ B'}

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem extend_adj_unit_apply
    (f : Hom φ α φ' α')
    {M : SheafOfModules (ringSheaf J P)} {M' : SheafOfModules (ringSheaf J P')}
    (g : M ⟶ (restrictionAlong f.middle).obj M') (U : Cᵒᵖ) (x : M.val.obj U) :
    (((extendRestrictAdj f.target).homEquiv _ _ (Hom.extend f g)).val.app U)
      (((extendRestrictAdj α).unit.app M).val.app U x) =
      ((extendRestrictAdj α').unit.app M').val.app U (g.val.app U x) := by
  dsimp only [Hom.extend]
  rw [Equiv.apply_symm_apply]
  have h := ((extendRestrictAdj α).homEquiv _ _).apply_symm_apply
    (g ≫ (restrictionAlong f.middle).map ((extendRestrictAdj α').unit.app M') ≫
      (Hom.restrictionIso f).hom.app ((extendAlong α').obj M'))
  have hx := congrArg (fun k ↦ k.val.app U x) h
  change _ = ((extendRestrictAdj α').unit.app M').val.app U (g.val.app U x) at hx
  exact hx

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem identity_extension_inv_apply
    (B : Sheaf J CommRingCat.{u}) (M N : SheafOfModules (ringSheaf J B))
    (k : (extendAlong (𝟙 B)).obj M ⟶ N) (U : Cᵒᵖ) (x : M.val.obj U) :
    ((extendIdIso B).inv.app M ≫ k).val.app U x =
      (((extendRestrictAdj (𝟙 B)).homEquiv M N k).val.app U) x := by
  have hi : (extendRestrictAdj (𝟙 B)).homEquiv _ _ ((extendIdIso B).hom.app M) =
      (SheafOfModules.Restriction.idIso' (ringSheafMap (𝟙 B))
        (ringSheafMap_id B)).hom.app M := by
    dsimp only [extendIdIso]
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
    change 𝟙 M ≫ _ = _
    exact Category.id_comp _
  have h := (extendRestrictAdj (𝟙 B)).homEquiv_naturality_right
    ((extendIdIso B).hom.app M) ((extendIdIso B).inv.app M ≫ k)
  rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp, hi] at h
  have hx := congrArg (fun l ↦ l.val.app U x) h
  exact hx.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem relative_map_d (f : Hom φ α φ' α') (U : Cᵒᵖ) (x : P.obj.obj U) :
    (RelativeDifferentials.map f.baseSq).val.app U (((relativeDifferential φ).app U).d x) =
      ((relativeDifferential φ').app U).d (f.middle.hom.app U x) := by
  have h := PresheafOfModules.Derivation.congr_d
    (relativeDifferentialDesc_fac φ (RelativeDifferentials.mapDerivation f.baseSq)) x
  change _ =
    (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J P').obj)).unit.app
      (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' φ'.hom)).app U)
        (CommRingCat.KaehlerDifferential.map (RelativeDifferentials.squareApp f.baseSq U)
          (CommRingCat.KaehlerDifferential.d x)) at h
  rw [CommRingCat.KaehlerDifferential.map_d] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem conormal_overMiddle_unit_apply
    (f : Hom φ α φ' α') (U : Cᵒᵖ) (x : conormalObj α U) :
    (Hom.Conormal.overMiddle f).val.app U
      (((moduleSheafificationUnit P).app (conormalPresheaf α)).app U x) =
      ((moduleSheafificationUnit P').app (conormalPresheaf α')).app U
        (Hom.Conormal.app f U x) := by
  have h := ((moduleSheafificationAdjunction P).homEquiv (conormalPresheaf α)
    ((restrictionAlong f.middle).obj ((moduleSheafification P').obj (conormalPresheaf α')))).apply_symm_apply
    (Hom.Conormal.presheafMap f ≫
      (PresheafOfModules.restrictScalars (ringSheafMap f.middle).hom).map
        ((moduleSheafificationUnit P').app (conormalPresheaf α')))
  have hx := congrArg (fun k ↦ k.app U x) h
  exact hx

end PresentationMapCalculations

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem first_conormal_map_eq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    Hom.Conormal.map (generatorHom phi alpha) ≫
      (extendIdIso O₃).inv.app
        (conormalSource (FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha)))) ≫
      Hom.Conormal.map (coefficientHom phi alpha) =
    Hom.Conormal.map (Hom.Parallel.firstHom (towerParallel phi alpha)) := by
  let f := generatorHom phi alpha
  let g := coefficientHom phi alpha
  let h := Hom.Parallel.firstHom (towerParallel phi alpha)
  let ε₁ := FreeAlgebra.Presentation.map O₁ (Under.mk phi)
  let ε₂ := FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha))
  let M₁ := conormalSourceOverSource ε₁
  apply ((extendRestrictAdj alpha).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  apply ((extendRestrictAdj ε₁).homEquiv _ _).injective
  simp only [(extendRestrictAdj ε₁).homEquiv_unit]
  apply ((moduleSheafificationAdjunction
    (FreeAlgebra.Presentation.underlying O₁ (Under.mk phi))).homEquiv _ _).injective
  ext U x
  obtain ⟨x, rfl⟩ := (conormalIdeal ε₁ U).toCotangent_surjective x
  let x₀ := ((moduleSheafificationUnit
    (FreeAlgebra.Presentation.underlying O₁ (Under.mk phi))).app
      (conormalPresheaf ε₁)).app U ((conormalIdeal ε₁ U).toCotangent x)
  change ((extendIdIso O₃).inv.app (conormalSource ε₂) ≫ Hom.Conormal.map g).val.app U
      ((((extendRestrictAdj alpha).homEquiv _ _ (Hom.Conormal.map f)).val.app U)
        (((extendRestrictAdj ε₁).unit.app M₁).val.app U x₀)) =
    (((extendRestrictAdj alpha).homEquiv _ _ (Hom.Conormal.map h)).val.app U)
      (((extendRestrictAdj ε₁).unit.app M₁).val.app U x₀)
  let ε₃ := FreeAlgebra.Presentation.map O₂ (Under.mk alpha)
  let η₂ := ((extendRestrictAdj ε₂).unit.app (conormalSourceOverSource ε₂)).val.app U
  let η₃ := ((extendRestrictAdj ε₃).unit.app (conormalSourceOverSource ε₃)).val.app U
  let t := ((extendIdIso O₃).inv.app (conormalSource ε₂) ≫ Hom.Conormal.map g).val.app U
  have hc : (Hom.Conormal.overMiddle g).val.app U
      ((Hom.Conormal.overMiddle f).val.app U x₀) =
      (Hom.Conormal.overMiddle h).val.app U x₀ := by
    have hf := conormal_overMiddle_unit_apply f U ((conormalIdeal ε₁ U).toCotangent x)
    have hg := conormal_overMiddle_unit_apply g U
      (Hom.Conormal.app f U ((conormalIdeal ε₁ U).toCotangent x))
    have hh := conormal_overMiddle_unit_apply h U ((conormalIdeal ε₁ U).toCotangent x)
    have he : Hom.Conormal.app g U
        (Hom.Conormal.app f U ((conormalIdeal ε₁ U).toCotangent x)) =
        Hom.Conormal.app h U ((conormalIdeal ε₁ U).toCotangent x) := rfl
    exact (congrArg (fun y ↦ (Hom.Conormal.overMiddle g).val.app U y) hf).trans
      (hg.trans ((congrArg
        (((moduleSheafificationUnit (FreeAlgebra.Presentation.underlying O₂ (Under.mk alpha))).app
          (conormalPresheaf ε₃)).app U) he).trans hh.symm))
  calc
    _ = t (η₂ ((Hom.Conormal.overMiddle f).val.app U x₀)) :=
      congrArg t (extend_adj_unit_apply f (Hom.Conormal.overMiddle f) U x₀)
    _ = (((extendRestrictAdj (𝟙 O₃)).homEquiv _ _ (Hom.Conormal.map g)).val.app U)
        (η₂ ((Hom.Conormal.overMiddle f).val.app U x₀)) :=
      identity_extension_inv_apply O₃ _ _ (Hom.Conormal.map g) U _
    _ = η₃ ((Hom.Conormal.overMiddle g).val.app U
        ((Hom.Conormal.overMiddle f).val.app U x₀)) :=
      extend_adj_unit_apply g (Hom.Conormal.overMiddle g) U _
    _ = η₃ ((Hom.Conormal.overMiddle h).val.app U x₀) := congrArg η₃ hc
    _ = _ := (extend_adj_unit_apply h (Hom.Conormal.overMiddle h) U x₀).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem first_differentials_map_eq (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    Hom.Differentials.map (generatorHom phi alpha) ≫
      (extendIdIso O₃).inv.app
        (conormalTensorTerm (FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha)))
          (FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha)))) ≫
      Hom.Differentials.map (coefficientHom phi alpha) =
    Hom.Differentials.map (Hom.Parallel.firstHom (towerParallel phi alpha)) := by
  let f := generatorHom phi alpha
  let g := coefficientHom phi alpha
  let h := Hom.Parallel.firstHom (towerParallel phi alpha)
  let ε₁ := FreeAlgebra.Presentation.map O₁ (Under.mk phi)
  let β₁ := FreeAlgebra.Presentation.base O₁ (Under.mk phi)
  let ε₂ := FreeAlgebra.Presentation.map O₁ (Under.mk (phi ≫ alpha))
  let β₂ := FreeAlgebra.Presentation.base O₁ (Under.mk (phi ≫ alpha))
  let M₁ := relativeDifferentials β₁
  apply ((extendRestrictAdj alpha).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  apply ((extendRestrictAdj ε₁).homEquiv _ _).injective
  simp only [(extendRestrictAdj ε₁).homEquiv_unit]
  apply relativeDifferential_postcomp_injective β₁
  ext U x
  change ((extendIdIso O₃).inv.app (conormalTensorTerm β₂ ε₂) ≫ Hom.Differentials.map g).val.app U
      ((((extendRestrictAdj alpha).homEquiv _ _ (Hom.Differentials.map f)).val.app U)
        (((extendRestrictAdj ε₁).unit.app M₁).val.app U
          (((relativeDifferential β₁).app U).d x))) =
    (((extendRestrictAdj alpha).homEquiv _ _ (Hom.Differentials.map h)).val.app U)
      (((extendRestrictAdj ε₁).unit.app M₁).val.app U
        (((relativeDifferential β₁).app U).d x))
  let ε₃ := FreeAlgebra.Presentation.map O₂ (Under.mk alpha)
  let β₃ := FreeAlgebra.Presentation.base O₂ (Under.mk alpha)
  let r := ((relativeDifferential β₁).app U).d x
  let η₂ := ((extendRestrictAdj ε₂).unit.app (relativeDifferentials β₂)).val.app U
  let η₃ := ((extendRestrictAdj ε₃).unit.app (relativeDifferentials β₃)).val.app U
  let t := ((extendIdIso O₃).inv.app (conormalTensorTerm β₂ ε₂) ≫ Hom.Differentials.map g).val.app U
  have hc : (RelativeDifferentials.map g.baseSq).val.app U
      ((RelativeDifferentials.map f.baseSq).val.app U r) =
      (RelativeDifferentials.map h.baseSq).val.app U r :=
    (congrArg (fun y ↦ (RelativeDifferentials.map g.baseSq).val.app U y)
      (relative_map_d f U x)).trans
        ((relative_map_d g U (f.middle.hom.app U x)).trans (relative_map_d h U x).symm)
  calc
    _ = t (η₂ ((RelativeDifferentials.map f.baseSq).val.app U r)) :=
      congrArg t (extend_adj_unit_apply f (RelativeDifferentials.map f.baseSq) U r)
    _ = (((extendRestrictAdj (𝟙 O₃)).homEquiv _ _ (Hom.Differentials.map g)).val.app U)
        (η₂ ((RelativeDifferentials.map f.baseSq).val.app U r)) :=
      identity_extension_inv_apply O₃ _ _ (Hom.Differentials.map g) U _
    _ = η₃ ((RelativeDifferentials.map g.baseSq).val.app U
        ((RelativeDifferentials.map f.baseSq).val.app U r)) :=
      extend_adj_unit_apply g (RelativeDifferentials.map g.baseSq) U _
    _ = η₃ ((RelativeDifferentials.map h.baseSq).val.app U r) := congrArg η₃ hc
    _ = _ := (extend_adj_unit_apply h (RelativeDifferentials.map h.baseSq) U r).symm

private theorem identity_complex_inv_f
    (B : Sheaf J CommRingCat.{u})
    (K : CochainComplex (SheafOfModules (ringSheaf J B)) ℤ) (n : ℤ) :
    ((extendComplexIdIso B).inv.app K).f n = (extendIdIso B).inv.app (K.X n) := by
  change 𝟙 (K.X n) ≫ (extendIdIso B).inv.app (K.X n) = _
  exact Category.id_comp _

/-- The map induced by the first canonical parallel presentation morphism is the composite of
the left and comparison maps. -/
theorem left_comp_comparison_eq_firstMap (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    left phi alpha ≫ comparison phi alpha =
      Hom.Parallel.firstMap (towerParallel phi alpha) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (Hom.map (generatorHom phi alpha)).f n ≫
      ((extendComplexIdIso O₃).inv.app
        (NaiveCotangent.obj O₁ (Under.mk (phi ≫ alpha)))).f n ≫
      (Hom.map (coefficientHom phi alpha)).f n =
    (Hom.map (Hom.Parallel.firstHom (towerParallel phi alpha))).f n
  rw [identity_complex_inv_f]
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact first_differentials_map_eq phi alpha
    | succ n => exact CategoryTheory.Limits.zero_comp
  | negSucc n =>
    cases n with
    | zero => exact first_conormal_map_eq phi alpha
    | succ n => exact CategoryTheory.Limits.zero_comp

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem conormal_overMiddle_eq_zero_of_factor
    {A P B A' P' B' : Sheaf J CommRingCat.{u}}
    {φ : A ⟶ P} {α : P ⟶ B} {φ' : A' ⟶ P'} {α' : P' ⟶ B'}
    (f : Hom φ α φ' α') (q : B ⟶ P') (hq : f.middle = α ≫ q) :
    Hom.Conormal.overMiddle f = 0 := by
  have hp : Hom.Conormal.presheafMap f = 0 := by
    ext U x
    obtain ⟨x, rfl⟩ := (conormalIdeal α U).toCotangent_surjective x
    have hz : f.middle.hom.app U x = 0 := by
      rw [hq]
      change q.hom.app U (α.hom.app U x) = 0
      rw [show α.hom.app U x = 0 from x.2, map_zero]
    change (conormalIdeal α' U).toCotangent _ = 0
    trans (conormalIdeal α' U).toCotangent 0
    · apply congrArg (conormalIdeal α' U).toCotangent
      exact Subtype.ext hz
    · exact map_zero _
  apply ((moduleSheafificationAdjunction P).homEquiv _ _).injective
  dsimp only [Hom.Conormal.overMiddle, ModuleSheafification.mapToRestriction]
  erw [Equiv.apply_symm_apply]
  rw [hp, CategoryTheory.Limits.zero_comp]
  ext U x
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
private theorem differentials_overMiddle_eq_zero_of_factor
    {A P B A' P' B' : Sheaf J CommRingCat.{u}}
    {φ : A ⟶ P} {α : P ⟶ B} {φ' : A' ⟶ P'} {α' : P' ⟶ B'}
    (f : Hom φ α φ' α') (q : P ⟶ A') (hq : f.middle = q ≫ φ') :
    RelativeDifferentials.map f.baseSq = 0 := by
  apply relativeDifferential_postcomp_injective φ
  rw [RelativeDifferentials.map, relativeDifferentialDesc_fac]
  ext U x
  change
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf J P').obj)).unit.app
        (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' φ'.hom)).app U)
      (CommRingCat.KaehlerDifferential.map (RelativeDifferentials.squareApp f.baseSq U)
        (CommRingCat.KaehlerDifferential.d x)) = 0
  rw [CommRingCat.KaehlerDifferential.map_d, hq]
  change
    (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (ringSheaf J P').obj)).unit.app
        (PresheafOfModules.DifferentialsConstruction.relativeDifferentials' φ'.hom)).app U)
      ((CommRingCat.KaehlerDifferential.D (φ'.hom.app U)).d
        (φ'.hom.app U (q.hom.app U x))) = 0
  rw [ModuleCat.Derivation.d_map, map_zero]

/-- The map induced by the canonical presentation morphism factoring through `O₂` is zero. -/
theorem secondMap_eq_zero (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    Hom.Parallel.secondMap (towerParallel phi alpha) = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  change Hom.component (Hom.Parallel.secondHom (towerParallel phi alpha)) n = 0
  cases n with
  | ofNat n =>
    cases n with
    | zero =>
      change Hom.Differentials.map (Hom.Parallel.secondHom (towerParallel phi alpha)) = 0
      have hd := differentials_overMiddle_eq_zero_of_factor
        (Hom.Parallel.secondHom (towerParallel phi alpha))
        (FreeAlgebra.Presentation.map O₁ (Under.mk phi)) rfl
      simp only [Hom.Differentials.map, Hom.extend, hd, CategoryTheory.Limits.zero_comp,
        Adjunction.homAddEquiv_symm_zero]
    | succ n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change Hom.Conormal.map (Hom.Parallel.secondHom (towerParallel phi alpha)) = 0
      have hc := conormal_overMiddle_eq_zero_of_factor
        (Hom.Parallel.secondHom (towerParallel phi alpha))
        (FreeAlgebra.Presentation.base O₂ (Under.mk alpha)) rfl
      simp only [Hom.Conormal.map, Hom.extend, hc, CategoryTheory.Limits.zero_comp,
        Adjunction.homAddEquiv_symm_zero]
    | succ n => rfl

/-- Lemma 17.31.5 (0E1Y): the canonical null-homotopy of the composite of the left and
comparison maps in naive-cotangent transitivity. -/
@[stacks 0E1Y "naive-cotangent transitivity null-homotopy"]
noncomputable def nullHomotopy (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    Homotopy (left phi alpha ≫ comparison phi alpha) 0 :=
  (Homotopy.ofEq (left_comp_comparison_eq_firstMap phi alpha)).trans
    ((Hom.Parallel.mapHomotopy (towerParallel phi alpha)).trans
      (Homotopy.ofEq (secondMap_eq_zero phi alpha)))

/-- Lemma 17.31.5 (0E1Y): the canonical map from the base-changed naive cotangent complex to
the mapping cocone of the transitivity comparison. -/
@[stacks 0E1Y "naive-cotangent transitivity cocone map"]
noncomputable def toCocone (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    (extendComplex alpha).obj (NaiveCotangent.obj O₁ (Under.mk phi)) ⟶
      CochainComplex.mappingCocone (comparison phi alpha) :=
  CochainComplex.MappingCoconeFactorization.map
    (left phi alpha) (comparison phi alpha) (nullHomotopy phi alpha)

/-- The canonical cocone map projects to the left map. -/
@[simp]
theorem toCocone_fst (phi : O₁ ⟶ O₂) (alpha : O₂ ⟶ O₃) :
    toCocone phi alpha ≫ CochainComplex.mappingCocone.fst (comparison phi alpha) =
      left phi alpha := by
  unfold toCocone CochainComplex.MappingCoconeFactorization.map
  apply CochainComplex.mappingCocone.lift_fst

-- The polynomial-presentation maps, compatibility squares, composite-map identity and zero
-- identity are constructed and proved above.
-- Imported functoriality and homotopy identities also retain `sorryAx` dependencies.

end SheafOfModules.RingedSite.NaiveCotangent.Presentation
