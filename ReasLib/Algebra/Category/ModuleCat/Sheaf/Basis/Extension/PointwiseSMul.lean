module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import ReasLib.Topology.Sheaves.Basis.Comparison
public import ReasLib.Topology.Sheaves.Basis.Algebraic.Restriction
public import ReasLib.Algebra.Category.Ring.Sheaf

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Extension.LocallyRepresentable

/-!
# Local representability of pointwise scalar multiplication

Filtered colimits equip basis stalks with module structures, and the pointwise scalar product
of families arising from extension sections is locally representable.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open BasisSiteSheaf

noncomputable section

universe u

section

variable {X : TopCat.{u}} {B : Set (Opens X)}
variable [basisFact : Fact (Opens.IsBasis B)]

namespace BasisSiteSheaf

/-- The basis stalk of the underlying additive sheaf carries the
canonical module structure over the basis stalk of the ring sheaf, obtained by taking the filtered
colimit of the module structures on basis neighborhoods. -/
public noncomputable instance instModuleStalk
    (𝒪 : BasisSiteSheaf RingCat B) (ℱ : SheafOfModules 𝒪) (x : X) :
    Module (𝒪.stalk x) ((moduleAddSheaf 𝒪 ℱ).stalk x) := by
  -- Local instance justification (proof-local temporary data): filteredness is used only to construct the stalk-module colimit inside this instance proof.
  letI : IsFiltered ((BasisOpenNhds B x)ᵒᵖ) :=
    basisOpenNhds_isFiltered (B := B) basisFact.out x
  -- Local instance justification (proof-local temporary data): this canonical RingCat colimit witness is scoped to the stalk-module construction.
  letI : HasColimit (𝒪.stalkDiagram x) :=
    (RingCat.Colimits.hasColimits_ringCat.has_colimits_of_shape
      ((BasisOpenNhds B x)ᵒᵖ)).has_colimit (𝒪.stalkDiagram x)
  -- Local instance justification (proof-local temporary data): this canonical AddCommGrpCat colimit witness is scoped to the stalk-module construction.
  letI : HasColimit ((moduleAddSheaf 𝒪 ℱ).stalkDiagram x) :=
    AddCommGrpCat.hasColimit ((moduleAddSheaf 𝒪 ℱ).stalkDiagram x)
  -- Local instance justification (proof-local temporary data): the objectwise module instances are required only by `Limits.IsColimit.module` in this proof.
  letI (i : (BasisOpenNhds B x)ᵒᵖ) :
      Module ((𝒪.stalkDiagram x).obj i) (((moduleAddSheaf 𝒪 ℱ).stalkDiagram x).obj i) := by
    -- Each basis neighborhood carries the original module structure from `ℱ`.
    change Module (𝒪.1.obj (op (unop i).obj)) (ℱ.val.obj (op (unop i).obj))
    infer_instance
  -- The basis stalk is the filtered colimit of the module fibers on basis neighborhoods.
  exact Limits.IsColimit.module (𝒪.stalkDiagram x) ((moduleAddSheaf 𝒪 ℱ).stalkDiagram x)
    (fun {i j} f r m ↦ by
      -- On each basis neighborhood, semilinearity is exactly the original presheaf module axiom.
      change (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) (r • m) =
        (ConcreteCategory.hom (𝒪.1.map f.unop.hom.op)) r •
          (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) m
      exact ℱ.val.map_smul f.unop.hom.op r m)
    (Limits.colimit.isColimit _) (Limits.colimit.isColimit _)

/-- An arbitrary-open section of the extended ring sheaf determines a
family of basis stalk elements by transporting its germs back along the canonical stalk
comparison. -/
public abbrev extendRingSectionToStalkFamily
    (𝒪 : BasisSiteSheaf RingCat B) (U : Opens X) :
    (𝒪.extend basisFact.out).presheaf.obj (op U) → ∀ x : U, 𝒪.stalk x.1 :=
  fun r x ↦
    inv (BasisSiteSheaf.stalkComparison 𝒪 basisFact.out x.1) ((𝒪.extend basisFact.out).presheaf.germ U x.1 x.2 r)

/-- Reapplying the stalk comparison to the extracted ring stalk family
recovers the original germ. -/
private theorem stalkComparison_extendRingSectionToStalkFamily
    (𝒪 : BasisSiteSheaf RingCat B)
    (U : Opens X) (r : (𝒪.extend basisFact.out).presheaf.obj (op U)) (x : U) :
    BasisSiteSheaf.stalkComparison 𝒪 basisFact.out x.1 (extendRingSectionToStalkFamily 𝒪 U r x) =
      (𝒪.extend basisFact.out).presheaf.germ U x.1 x.2 r := by
  -- This is the inverse-after-forward cancellation for the ring stalk comparison isomorphism.
  simp [extendRingSectionToStalkFamily]

/-- The stalk comparison sends the basis-open representative of a
section to the corresponding germ of its extension on that basis neighborhood. -/
private theorem stalkComparison_basisOpen_eq_germ
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    (W : BasisOpen B) (y : W.1) (sW : G.presheaf.obj (op W)) :
    BasisSiteSheaf.stalkComparison G basisFact.out y.1
      (colimit.ι (G.stalkDiagram y.1) (op ⟨W, y.2⟩) sW) =
        (G.extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op W) sW) := by
  exact ConcreteCategory.congr_hom (stalkComparison_ι G basisFact.out W y) sW

/-- On a basis open, the extracted module stalk family is exactly the
stalk class of the original basis section. -/
private theorem extendSectionToStalkFamily_restrictExtend_eq_colimit_ι
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    (W : BasisOpen B) (sW : G.presheaf.obj (op W)) (y : W.1) :
    extendSectionToStalkFamily G W.1
        (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op W) sW) y =
      colimit.ι (G.stalkDiagram y.1) (op ⟨W, y.2⟩) sW := by
  -- Both sides become the same germ after applying the stalk comparison isomorphism.
  simpa [extendSectionToStalkFamily] using
    (congrArg (inv (BasisSiteSheaf.stalkComparison G basisFact.out y.1))
      (stalkComparison_basisOpen_eq_germ G W y sW)).symm

/-- On a basis open, the extracted ring stalk family is exactly the
stalk class of the original basis ring section. -/
private theorem extendRingSectionToStalkFamily_restrictExtend_eq_colimit_ι
    (𝒪 : BasisSiteSheaf RingCat B)
    (W : BasisOpen B) (rW : 𝒪.presheaf.obj (op W)) (y : W.1) :
    -- Local instance justification (defeq pin): the canonical RingCat colimit instance fixes the colimit injection occurring in this private law's type.
    letI : HasColimit (𝒪.stalkDiagram y.1) :=
      (RingCat.Colimits.hasColimits_ringCat.has_colimits_of_shape
        ((BasisOpenNhds B y.1)ᵒᵖ)).has_colimit (𝒪.stalkDiagram y.1)
    extendRingSectionToStalkFamily 𝒪 W.1
        (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W) rW) y =
      colimit.ι (𝒪.stalkDiagram y.1) (op ⟨W, y.2⟩) rW := by
  have h :
      stalkComparison 𝒪 basisFact.out y.1
          (colimit.ι (𝒪.stalkDiagram y.1) (op ⟨W, y.2⟩) rW) =
        (𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (𝒪.restrictExtendComponentHom basisFact.out (op W) rW) :=
    ConcreteCategory.congr_hom (stalkComparison_ι 𝒪 basisFact.out W y) rW
  simpa [extendRingSectionToStalkFamily] using
    (congrArg (inv (BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1)) h).symm

/-- Every actual section of `𝒪.extend basisFact.out` admits a basis-open local ring
witness describing its extracted ring stalk family. -/
private theorem existsBasisRingWitnessOfExtendSection
    (𝒪 : BasisSiteSheaf RingCat B)
    (U : Opens X) (r : (𝒪.extend basisFact.out).presheaf.obj (op U)) (x : U) :
    ∃ (V : BasisOpen B) (hVU : V.1 ≤ U) (_ : x.1 ∈ V.1) (rV : 𝒪.presheaf.obj (op V)),
      ∀ y : V.1,
        BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1
          (extendRingSectionToStalkFamily 𝒪 U r ⟨y.1, hVU y.2⟩) =
            (𝒪.extend basisFact.out).presheaf.germ V.1 y.1 y.2
              (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op V) rV) := by
  obtain ⟨_, ⟨V, hVB, rfl⟩, hxV, hVU⟩ :=
    (basisFact.out).exists_subset_of_mem_open x.2 U.2
  let Vb : BasisOpen B := ⟨V, hVB⟩
  let iVU : V ⟶ U := homOfLE hVU
  let rV : 𝒪.presheaf.obj (op Vb) :=
    BasisSiteSheaf.restrictExtendComponentInv 𝒪 basisFact.out (op Vb)
      ((𝒪.extend basisFact.out).presheaf.map iVU.op r)
  refine ⟨Vb, hVU, hxV, rV, ?_⟩
  intro y
  have hrV :
      BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op Vb) rV =
        (𝒪.extend basisFact.out).presheaf.map iVU.op r := by
    dsimp [rV]
    simpa using
      CategoryTheory.congr_fun
        (BasisSiteSheaf.restrictExtend_component_inv_hom_id 𝒪 basisFact.out (op Vb))
        ((𝒪.extend basisFact.out).presheaf.map iVU.op r)
  -- On the chosen basis neighborhood, the restricted extension section has the same germs as `r`.
  calc
    BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1
        (extendRingSectionToStalkFamily 𝒪 U r ⟨y.1, hVU y.2⟩) =
      (𝒪.extend basisFact.out).presheaf.germ U y.1 (hVU y.2) r := by
        simpa using
          stalkComparison_extendRingSectionToStalkFamily 𝒪 U r ⟨y.1, hVU y.2⟩
    _ = (𝒪.extend basisFact.out).presheaf.germ V y.1 y.2 ((𝒪.extend basisFact.out).presheaf.map iVU.op r) := by
        symm
        simpa [iVU] using (𝒪.extend basisFact.out).presheaf.germ_res_apply iVU y.1 y.2 r
    _ = (𝒪.extend basisFact.out).presheaf.germ V y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op Vb) rV) := by
        rw [hrV]

/-- On a common basis open, the pointwise product of the extracted ring
and module stalk families is represented by the basis section `rW • mW`. -/
private theorem basisOpenSMulWitness
    (𝒪 : BasisSiteSheaf RingCat B) (ℱ : SheafOfModules 𝒪)
    (W : BasisOpen B) (rW : 𝒪.presheaf.obj (op W))
    (mW : ℱ.val.obj (op W))
    (y : W.1) :
    BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1
        (extendRingSectionToStalkFamily 𝒪 W.1
            (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W) rW) y •
          extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) W.1
            (BasisSiteSheaf.restrictExtendComponentHom
              (moduleAddSheaf 𝒪 ℱ) basisFact.out (op W) mW) y) =
      ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.germ W.1 y.1 y.2
        (BasisSiteSheaf.restrictExtendComponentHom (moduleAddSheaf 𝒪 ℱ) basisFact.out
          (op W) (rW • mW)) := by
  letI : IsFiltered ((BasisOpenNhds B y.1)ᵒᵖ) := basisOpenNhds_isFiltered (B := B) basisFact.out y.1
  letI (i : (BasisOpenNhds B y.1)ᵒᵖ) :
      Module ((𝒪.stalkDiagram y.1).obj i)
        (((moduleAddSheaf 𝒪 ℱ).stalkDiagram y.1).obj i) := by
    change Module (𝒪.1.obj (op (unop i).obj))
      (ℱ.val.obj (op (unop i).obj))
    infer_instance
  let j : (BasisOpenNhds B y.1)ᵒᵖ := op ⟨W, y.2⟩
  -- Replace both extracted families by the corresponding colimit generators on `W`.
  calc
    BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1
        (extendRingSectionToStalkFamily 𝒪 W.1
            (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W) rW) y •
          extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) W.1
            (BasisSiteSheaf.restrictExtendComponentHom
              (moduleAddSheaf 𝒪 ℱ) basisFact.out (op W) mW) y) =
      BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1
        (colimit.ι ((moduleAddSheaf 𝒪 ℱ).stalkDiagram y.1) j (rW • mW)) := by
          rw [extendRingSectionToStalkFamily_restrictExtend_eq_colimit_ι 𝒪 W rW y]
          rw [extendSectionToStalkFamily_restrictExtend_eq_colimit_ι
            (moduleAddSheaf 𝒪 ℱ) W mW y]
          -- The filtered-colimit module structure is generated by the literal basis-open formula.
          have hsmul :
              colimit.ι ((moduleAddSheaf 𝒪 ℱ).stalkDiagram y.1) j (rW • mW) =
                colimit.ι (𝒪.stalkDiagram y.1) j rW •
                  colimit.ι ((moduleAddSheaf 𝒪 ℱ).stalkDiagram y.1) j mW := by
            exact (Limits.IsColimit.ι_smul (𝒪.stalkDiagram y.1)
              ((moduleAddSheaf 𝒪 ℱ).stalkDiagram y.1)
              (fun {i j} f r m ↦ by
                change (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) (r • m) =
                  (ConcreteCategory.hom (𝒪.1.map f.unop.hom.op)) r •
                    (ConcreteCategory.hom (ℱ.val.map f.unop.hom.op)) m
                exact ℱ.val.map_smul f.unop.hom.op r m)
              (Limits.colimit.isColimit _) (Limits.colimit.isColimit _) j rW mW)
          exact congrArg
            (BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1)
            hsmul.symm
    _ = ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom (moduleAddSheaf 𝒪 ℱ) basisFact.out
            (op W) (rW • mW)) := by
          simpa [j] using
            stalkComparison_basisOpen_eq_germ (moduleAddSheaf 𝒪 ℱ) W y (rW • mW)

/-- Restricting a ring witness to a smaller basis open preserves the
same local representation statement. -/
private theorem restrictLocalRingWitness
    (𝒪 : BasisSiteSheaf RingCat B)
    {U : Opens X} {t : ∀ x : U, 𝒪.stalk x.1}
    {V W : BasisOpen B}
    (hVU : V.1 ≤ U) (hWV : W.1 ≤ V.1)
    (rV : 𝒪.presheaf.obj (op V))
    (hrV : ∀ y : V.1,
      BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1 (t ⟨y.1, hVU y.2⟩) =
        (𝒪.extend basisFact.out).presheaf.germ V.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op V) rV)) :
    ∀ y : W.1,
      BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1 (t ⟨y.1, hVU (hWV y.2)⟩) =
        (𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W)
            (𝒪.presheaf.map
              ((ObjectProperty.homMk (P := fun Z : Opens X ↦ Z ∈ B) (homOfLE hWV)).op) rV)) := by
  intro y
  let iWV : W ⟶ V :=
    ObjectProperty.homMk (P := fun Z : Opens X ↦ Z ∈ B) (homOfLE hWV)
  have hnat :
      𝒪.restrictExtendComponentHom basisFact.out (op W) (𝒪.presheaf.map iWV.op rV) =
        (𝒪.extend basisFact.out).presheaf.map iWV.hom.op
          (𝒪.restrictExtendComponentHom basisFact.out (op V) rV) :=
    ConcreteCategory.congr_hom
      (restrictExtendHom_naturality 𝒪 basisFact.out (i := iWV.op)) rV
  exact (hrV ⟨y.1, hWV y.2⟩).trans
    (((𝒪.extend basisFact.out).presheaf.germ_res_apply iWV.hom y.1 y.2
      (𝒪.restrictExtendComponentHom basisFact.out (op V) rV)).symm.trans
        (congrArg ((𝒪.extend basisFact.out).presheaf.germ W.1 y.1 y.2) hnat.symm))

/-- The pointwise product of the ring and module stalk families coming
from actual extension sections is again locally representable on a common basis refinement. -/
public theorem isLocallyRepresentable_pointwiseSMul
    (𝒪 : BasisSiteSheaf RingCat B) (ℱ : SheafOfModules 𝒪)
    (U : Opens X)
    (r : (𝒪.extend basisFact.out).presheaf.obj (op U))
    (m : ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.obj (op U)) :
    IsLocallyRepresentable (moduleAddSheaf 𝒪 ℱ) U
      (fun x ↦ extendRingSectionToStalkFamily 𝒪 U r x •
        extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) U m x) := by
  intro x
  obtain ⟨Vr, hVrU, hxVr, rVr, hrVr⟩ := existsBasisRingWitnessOfExtendSection 𝒪 U r x
  obtain ⟨Vm, hVmU, hxVm, mVm, hmVm⟩ :=
    extendSectionToStalkFamily_isLocallyRepresentable
      (moduleAddSheaf 𝒪 ℱ) U m x
  obtain ⟨_, ⟨W', hWB, rfl⟩, hxW, hWsub⟩ := (basisFact.out).exists_subset_of_mem_open
    (show x.1 ∈ (Vr.1 ⊓ Vm.1 : Opens X) from ⟨hxVr, hxVm⟩)
    (Vr.1 ⊓ Vm.1).2
  let W : BasisOpen B := ⟨W', hWB⟩
  have hWVr : W.1 ≤ Vr.1 := le_trans hWsub inf_le_left
  have hWVm : W.1 ≤ Vm.1 := le_trans hWsub inf_le_right
  have hWU : W.1 ≤ U := le_trans hWVr hVrU
  let iWVr : W ⟶ Vr :=
    ObjectProperty.homMk (P := fun Z : Opens X ↦ Z ∈ B) (homOfLE hWVr)
  let iWVm : W ⟶ Vm :=
    ObjectProperty.homMk (P := fun Z : Opens X ↦ Z ∈ B) (homOfLE hWVm)
  let rW : 𝒪.presheaf.obj (op W) := 𝒪.presheaf.map iWVr.op rVr
  let mW : ℱ.val.obj (op W) := ℱ.val.map iWVm.op mVm
  refine ⟨W, hWU, hxW, rW • mW, ?_⟩
  intro y
  have hrW := restrictLocalRingWitness 𝒪 hVrU hWVr rVr hrVr y
  have hmW := restrictLocalRepresentabilityWitness
    (moduleAddSheaf 𝒪 ℱ) hVmU hWVm mVm hmVm y
  have hrEq :
      extendRingSectionToStalkFamily 𝒪 U r ⟨y.1, hWU y.2⟩ =
        extendRingSectionToStalkFamily 𝒪 W.1
          (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W) rW) y := by
    -- The restricted ring witness on `W` represents the same stalk family as the original one.
    simpa [rW, extendRingSectionToStalkFamily] using
      congrArg (inv (BasisSiteSheaf.stalkComparison 𝒪 basisFact.out y.1))
        ((hrW.trans
          (stalkComparison_extendRingSectionToStalkFamily 𝒪 W.1
            (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W) rW) y).symm))
  have hmEq :
      extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) U m ⟨y.1, hWU y.2⟩ =
        extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) W.1
          (BasisSiteSheaf.restrictExtendComponentHom (moduleAddSheaf 𝒪 ℱ) basisFact.out (op W) mW) y := by
    -- The same argument identifies the module stalk family with the restricted basis witness.
    simpa [mW, extendSectionToStalkFamily] using
      congrArg (inv (BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1))
        ((hmW.trans
          (stalkComparison_extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) W.1
            (BasisSiteSheaf.restrictExtendComponentHom (moduleAddSheaf 𝒪 ℱ) basisFact.out (op W) mW) y).symm))
  -- On the common basis refinement, both factors come from honest basis sections, so the local
  -- product is represented by their ordinary product section.
  calc
    BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1
        (extendRingSectionToStalkFamily 𝒪 U r ⟨y.1, hWU y.2⟩ •
          extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) U m
            ⟨y.1, hWU y.2⟩) =
      BasisSiteSheaf.stalkComparison (moduleAddSheaf 𝒪 ℱ) basisFact.out y.1
        (extendRingSectionToStalkFamily 𝒪 W.1
            (BasisSiteSheaf.restrictExtendComponentHom 𝒪 basisFact.out (op W) rW) y •
          extendSectionToStalkFamily (moduleAddSheaf 𝒪 ℱ) W.1
            (BasisSiteSheaf.restrictExtendComponentHom
              (moduleAddSheaf 𝒪 ℱ) basisFact.out (op W) mW) y) := by
          rw [hrEq, hmEq]
    _ = ((moduleAddSheaf 𝒪 ℱ).extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom (moduleAddSheaf 𝒪 ℱ) basisFact.out
            (op W) (rW • mW)) := by
          simpa [rW, mW] using basisOpenSMulWitness 𝒪 ℱ W rW mW y

end BasisSiteSheaf

end
