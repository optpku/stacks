module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Subobject
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.AlgebraicGeometry.Scheme.Sheaf.AffineBasis
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Global sections of scheme modules

This leaf specializes the additive section-object interface to schemes and
adds the pullback map supplied by the pullback–pushforward adjunction.
-/

@[expose] public section

open CategoryTheory
open Opposite
open TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

namespace Hom

variable {M N : X.Modules}

/-- Module morphisms are determined by their values on the affine basis. -/
theorem ext_affineBasis (f g : M ⟶ N)
    (h : ∀ U : X.affineOpens, f.app U.1 = g.app U.1) : f = g := by
  apply (toPresheaf X).map_injective
  exact TopCat.Sheaf.hom_ext M.presheaf
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X.toTopCat)
    (AffineSheaf.affineBasis X) h

variable
    (f : ∀ U : X.affineOpens, Γ(M, U.1) →ₗ[Γ(X, U.1)] Γ(N, U.1))
    (hf : ∀ (U V : X.affineOpens) (i : U.1 ⟶ V.1) (s : Γ(M, V.1)),
      f U (M.presheaf.map i.op s) = N.presheaf.map i.op (f V s))

set_option backward.privateInPublic true in
/-- Forget scalars before extending a compatible family from the affine basis. -/
private def affineBasisAdditiveMap :
    (AffineSheaf.affineInclusion X).op ⋙ M.presheaf ⟶
      (AffineSheaf.affineInclusion X).op ⋙ N.presheaf where
  app U := AddCommGrpCat.ofHom (f U.unop).toAddMonoidHom
  naturality {U V} i := by
    ext s
    exact hf V.unop U.unop ((AffineSheaf.affineInclusion X).map i.unop) s

set_option backward.privateInPublic true in
private def affineBasisExtension : M.presheaf ⟶ N.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom M.presheaf
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X.toTopCat)
    (AffineSheaf.affineBasis X) (affineBasisAdditiveMap f hf)

set_option backward.privateInPublic true in
private theorem affineBasisExtension_app (U : X.affineOpens) :
    (affineBasisExtension f hf).app (op U.1) =
      AddCommGrpCat.ofHom (f U).toAddMonoidHom :=
  TopCat.Sheaf.extend_hom_app _ _ (AffineSheaf.affineBasis X) _ U

set_option backward.privateInPublic true in
/-- Linearity of the additive extension is local on the affine basis. -/
private theorem affineBasisExtension_smul (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(M, U)) :
    (affineBasisExtension f hf).app (op U) (r • s) =
      r • (affineBasisExtension f hf).app (op U) s := by
  obtain ⟨ι, V, hV⟩ := (AffineSheaf.affineBasis X).exists_iSup_eq U
  let i : ∀ k : ι, (V k).1 ⟶ U :=
    fun k ↦ homOfLE (hV ▸ le_iSup (fun k ↦ (V k).1) k)
  apply TopCat.Sheaf.eq_of_locally_eq'
    (⟨N.presheaf, N.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X.toTopCat)
    (fun k ↦ (V k).1) U i (le_of_eq hV)
  intro k
  change N.presheaf.map (i k).op
      ((affineBasisExtension f hf).app (op U) (r • s)) =
    N.presheaf.map (i k).op (r • (affineBasisExtension f hf).app (op U) s)
  have hn (t : Γ(M, U)) :
      N.presheaf.map (i k).op ((affineBasisExtension f hf).app (op U) t) =
        (affineBasisExtension f hf).app (op (V k).1) (M.presheaf.map (i k).op t) :=
    (CategoryTheory.congr_fun ((affineBasisExtension f hf).naturality (i k).op) t).symm
  rw [hn, N.map_smul, hn, M.map_smul, affineBasisExtension_app]
  exact (f (V k)).map_smul _ _

-- The exposed constructor retains its private additive implementation.
set_option backward.privateInPublic true in
/-- A compatible family of section maps, linear over the structure ring on every
affine open, extends canonically to a morphism of arbitrary scheme modules.
No quasi-coherence assumption is needed. -/
noncomputable def ofAffineBasisSections : M ⟶ N :=
  ⟨PresheafOfModules.homMk (affineBasisExtension f hf)
    (fun U ↦ affineBasisExtension_smul f hf U.unop)⟩

/-- The extension has the prescribed value on every affine open. -/
@[simp]
theorem ofAffineBasisSections_app (U : X.affineOpens) :
    (ofAffineBasisSections f hf).app U.1 =
      AddCommGrpCat.ofHom (f U).toAddMonoidHom :=
  affineBasisExtension_app f hf U

/-- The sectionwise computation rule for the affine-basis extension. -/
@[simp]
theorem ofAffineBasisSections_app_apply (U : X.affineOpens) (s : Γ(M, U.1)) :
    (ofAffineBasisSections f hf).app U.1 s = f U s := by
  rw [ofAffineBasisSections_app]
  rfl

/-- The prescribed affine section maps uniquely determine the extension. -/
theorem ofAffineBasisSections_unique (g : M ⟶ N)
    (hg : ∀ (U : X.affineOpens) (s : Γ(M, U.1)), g.app U.1 s = f U s) :
    g = ofAffineBasisSections f hf := by
  apply ext_affineBasis
  intro U
  ext s
  rw [ofAffineBasisSections_app_apply]
  exact hg U s

end Hom

/-- The section submodule on an affine open cut out by a subobject of a scheme module. -/
@[stacks 01YL "submodule of affine-open sections associated to a subobject",
  stacks 0AXT "affine-open sections of a submodule"]
abbrev subobjectSectionsSubmoduleOnAffineOpen
    {ℱ : X.Modules} (𝒢 : Subobject ℱ) (U : X.affineOpens) :
    Submodule Γ(X, U.1) (ℱ.val.obj (op U.1)) :=
  RingedSpace.Modules.subobjectSectionsSubmodule 𝒢 U.1

/-- The additive group of global sections of a scheme module. -/
abbrev globalSections (F : X.Modules) : AddCommGrpCat :=
  RingedSpace.moduleGlobalSections F

/-- The map on global sections induced by a morphism of scheme modules. -/
abbrev globalSectionsMap {F G : X.Modules} (φ : F ⟶ G) :
    globalSections F ⟶ globalSections G :=
  RingedSpace.moduleGlobalSectionsMap φ

/-- Global sections of a scheme module with scalars restricted along an explicit
ring map `R →+* Γ(X, ⊤)`. -/
@[stacks 01BH "scheme global-section scalars along an explicit map"]
noncomputable abbrev globalSectionsModuleAlong
    (R : Type u) [CommRing R] (X : Scheme.{u})
    (α : R →+* Γ(X, ⊤)) (F : X.Modules) : Module R Γ(F, ⊤) :=
  Module.compHom Γ(F, ⊤) α

/-- The pullback map on global sections induced by the unit
`F ⟶ f_* f^* F` of the canonical scheme-module adjunction. -/
@[stacks 01BH "pullback on module global sections"]
abbrev globalSectionsPullback (f : X ⟶ Y) (F : Y.Modules) :
    globalSections F ⟶ globalSections ((pullback f).obj F) :=
  Hom.app ((pullbackPushforwardAdjunction f).unit.app F) ⊤

/-- Pullback of a compatible global section along a scheme morphism. This is the section-level
form of `globalSectionsPullback`, reconstructed from its value on the top open. -/
@[stacks 01BH "pullback of a compatible module section"]
noncomputable def sectionsPullback (f : X ⟶ Y) (F : Y.Modules) :
    F.sections → ((pullback f).obj F).sections :=
  fun s ↦ RingedSpace.sectionFromTop ((pullback f).obj F)
    ((globalSectionsPullback f F).hom (s.1 (Opposite.op ⊤)))

/-- Evaluating a pulled-back compatible section is restriction of its pulled-back top value. -/
@[simp, stacks 01BH "pulled-back section evaluation"]
theorem sectionsPullback_apply
    (f : X ⟶ Y) (F : Y.Modules) (s : F.sections) (U : (X.Opens)ᵒᵖ) :
    (sectionsPullback f F s).1 U =
      ((pullback f).obj F).val.map (RingedSpace.topOpenRestriction U)
        ((globalSectionsPullback f F).hom (s.1 (Opposite.op ⊤))) := sorry

/-- Evaluation at the top open recovers the pullback map on top-open module values. -/
@[simp, stacks 01BH "pulled-back section top evaluation"]
theorem sectionsPullback_apply_top
    (f : X ⟶ Y) (F : Y.Modules) (s : F.sections) :
    (sectionsPullback f F s).1 (Opposite.op (⊤ : X.Opens)) =
      (globalSectionsPullback f F).hom (s.1 (Opposite.op ⊤)) := sorry

section UnitComparison

attribute [local instance] CategoryTheory.final_of_representablyFlat

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of a compatible section agrees with pullback of its classified unit morphism,
using the inverse of the canonical structure-module comparison. The required finality of
`Opens.map f.base` is supplied by its canonical representably flat structure. -/
theorem sectionsPullback_eq_unitHomEquiv (f : X ⟶ Y) (M : Y.Modules) (s : M.sections) :
    Scheme.Modules.sectionsPullback f M s =
      ((Scheme.Modules.pullback f).obj M).unitHomEquiv
        ((asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).inv ≫
          (Scheme.Modules.pullback f).map (M.unitHomEquiv.symm s)) := by
  let φ := f.toRingCatSheafHom
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  let e := asIso (SheafOfModules.pullbackObjUnitToUnit φ)
  let t := M.unitHomEquiv.symm s
  have hs : SheafOfModules.pushforwardSections φ
      (Scheme.Modules.sectionsPullback f M s) =
      SheafOfModules.sectionsMap (adj.unit.app M) s := by
    apply (RingedSpace.sectionsEquivTop _).injective
    change (((Scheme.Modules.pullback f).obj M).presheaf.map (𝟙 _)) _ = _
    simp
    rfl
  apply (SheafOfModules.bijective_pushforwardSections φ _).injective
  rw [hs, SheafOfModules.pushforwardSections_unitHomEquiv]
  change SheafOfModules.sectionsMap (adj.unit.app M) s =
    ((Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj M)).unitHomEquiv
      (SheafOfModules.unitToPushforwardObjUnit φ ≫
        (SheafOfModules.pushforward φ).map (e.inv ≫ (SheafOfModules.pullback φ).map t))
  have h : SheafOfModules.unitToPushforwardObjUnit φ ≫
      (SheafOfModules.pushforward φ).map (e.inv ≫ (SheafOfModules.pullback φ).map t) =
      t ≫ adj.unit.app M := by
    calc
      _ = adj.homEquiv _ _ (e.hom ≫ e.inv ≫ (SheafOfModules.pullback φ).map t) := by
        rw [Adjunction.homEquiv_naturality_right]
        change _ = (SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv _ _
          (SheafOfModules.pullbackObjUnitToUnit φ) ≫ _
        rw [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
      _ = t ≫ adj.unit.app M := by
        simp only [Iso.hom_inv_id_assoc]
        rw [Adjunction.homEquiv_unit, ← adj.unit_naturality]
  rw [h, SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]

end UnitComparison

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {R : Type u} [CommRing R]
variable {X : Scheme.{u}}

/-- The global-sections functor with scalars restricted along the map induced by
`f : X ⟶ Spec R`. This bundled functor is the primary module-valued owner. -/
@[stacks 01BH "scheme global-sections functor over an affine base"]
noncomputable abbrev globalSectionsFunctor
    (f : X ⟶ Spec (CommRingCat.of R)) : X.Modules ⥤ ModuleCat R :=
  RingedSpace.moduleGlobalSectionsRestrictionFunctor
    X.toRingedSpace (globalSectionsMap f)

/-- Global sections of `F`, bundled as an `R`-module through `f : X ⟶ Spec R`. -/
@[stacks 01BH "bundled scheme global sections over an affine base"]
noncomputable abbrev globalSectionsMod
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) : ModuleCat R :=
  (globalSectionsFunctor f).obj F

/-- The global sections of a scheme module, as an `R`-module induced by the explicit
map `globalSectionsMap f`. This is the unbundled compatibility view of
`globalSectionsMod f F`. -/
@[stacks 01BH "scheme global-section module along an affine map"]
noncomputable abbrev globalSectionsModule
    (f : X ⟶ Spec (CommRingCat.of R)) (F : X.Modules) :
    Module R Γ(F, ⊤) :=
  Scheme.Modules.globalSectionsModuleAlong R X (globalSectionsMap f) F

/-- The module structure on sections of `F` over `U`, induced by `f : X ⟶ Y` over an inclusion
`U ⊆ f⁻¹(V)` of open subsets. -/
@[stacks 01BH "scheme section module along a morphism"]
noncomputable abbrev sectionsModule
    (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ V)
    (F : X.Modules) : Module Γ(Y, V) Γ(F, U) :=
  Module.compHom Γ(F, U) (sectionsMapAlong f V U hU)

/-- Sections of `F` on `U`, bundled as a module over `Γ(Y, V)` through `f`. -/
@[stacks 01BH "bundled scheme section module along a morphism"]
noncomputable def sectionsMod
    (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ V)
    (F : X.Modules) : ModuleCat Γ(Y, V) :=
  @ModuleCat.of Γ(Y, V) _ Γ(F, U) _ (sectionsModule f V U hU F)

/-- The bundled section module is independent of the proof of the open containment. -/
@[stacks 01BH "bundled section module proof independence"]
theorem sectionsMod_proof_irrel
    (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens) (hU hU' : U ≤ f ⁻¹ᵁ V)
    (F : X.Modules) :
    sectionsMod f V U hU F = sectionsMod f V U hU' F := sorry

/-- Sections of `F` on `U`, bundled as an `R`-module through `f : X ⟶ Spec R`. -/
@[stacks 01BH "bundled scheme section module over an affine base"]
noncomputable def sectionsModOverSpec
    (f : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens)
    (F : X.Modules) : ModuleCat R :=
  @ModuleCat.of R _ Γ(F, U) _
    (Module.compHom Γ(F, U) (sectionsMap f U))

/-- The scalar actions on `Γ(F, U)` induced by `Γ(Y, V) → Γ(X, U)` form a scalar tower. -/
@[stacks 01BH "scheme section scalar tower"]
theorem sectionsModule_isScalarTower
    (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ V)
    (F : X.Modules) :
    @IsScalarTower Γ(Y, V) Γ(X, U) Γ(F, U)
      (sectionsAlgebra f V U hU).toSMul
      (inferInstance : SMul Γ(X, U) Γ(F, U))
      (sectionsModule f V U hU F).toSMul := sorry

end AlgebraicGeometry.Scheme.Hom
