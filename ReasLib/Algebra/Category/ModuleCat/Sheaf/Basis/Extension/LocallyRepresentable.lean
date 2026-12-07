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

/-!
# Locally representable basis-stalk families

Sections of the additive extension correspond to locally representable families of basis stalks.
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

/-- The underlying additive basis sheaf of a sheaf of `𝒪`-modules. -/
public abbrev moduleAddSheaf
    (𝒪 : BasisSiteSheaf RingCat B) (ℱ : SheafOfModules 𝒪) :
    BasisSiteSheaf AddCommGrpCat B :=
  ((SheafOfModules.toSheaf 𝒪).obj ℱ)

/-- A section of the extension sheaf on an arbitrary open determines a
family of basis stalk elements by taking its germs and transporting them back along the canonical
stalk comparison isomorphism. -/
public abbrev extendSectionToStalkFamily
    (G : BasisSiteSheaf AddCommGrpCat.{u} B) (U : Opens X) :
    (G.extend basisFact.out).presheaf.obj (op U) → ∀ x : U, G.stalk x.1 :=
  fun s x ↦
    inv (BasisSiteSheaf.stalkComparison G basisFact.out x.1) ((G.extend basisFact.out).presheaf.germ U x.1 x.2 s)

/-- A family of basis stalk elements on an arbitrary open is locally
representable if every point admits a basis neighborhood inside the open on which the family is
induced by an honest basis section. We record the witness after applying `stalkComparison`, since
that is the bridge used by the extension sheaf germs. -/
public def IsLocallyRepresentable
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    (U : Opens X) (t : ∀ x : U, G.stalk x.1) : Prop :=
  ∀ x : U,
    ∃ (V : BasisOpen B) (hVU : V.1 ≤ U) (_ : x.1 ∈ V.1) (sV : G.presheaf.obj (op V)),
      ∀ y : V.1,
        BasisSiteSheaf.stalkComparison G basisFact.out y.1 (t ⟨y.1, hVU y.2⟩) =
          (G.extend basisFact.out).presheaf.germ V.1 y.1 y.2
            (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op V) sV)

/-- After reapplying `stalkComparison`, the stalk family extracted from a
global section recovers the original germ of that section. -/
theorem stalkComparison_extendSectionToStalkFamily
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    (U : Opens X) (s : (G.extend basisFact.out).presheaf.obj (op U)) (x : U) :
    BasisSiteSheaf.stalkComparison G basisFact.out x.1 (extendSectionToStalkFamily G U s x) =
      (G.extend basisFact.out).presheaf.germ U x.1 x.2 s := by
  -- This is the inverse-after-forward cancellation for the stalk comparison isomorphism.
  simp [extendSectionToStalkFamily]

/-- Two sections of the additive extension are equal once their induced
basis-stalk families agree pointwise. -/
private theorem extendSections_ext
    (G : BasisSiteSheaf AddCommGrpCat.{u} B) {U : Opens X}
    {s t : (G.extend basisFact.out).presheaf.obj (op U)}
    (hst : extendSectionToStalkFamily G U s = extendSectionToStalkFamily G U t) :
    s = t := by
  -- Compare germs pointwise after transporting back to ordinary stalks via `stalkComparison`.
  apply TopCat.Presheaf.section_ext (G.extend basisFact.out) U s t
  intro x hx
  have hpoint := congrFun hst ⟨x, hx⟩
  simpa [extendSectionToStalkFamily] using
    congrArg (BasisSiteSheaf.stalkComparison G basisFact.out x) hpoint

/-- The arbitrary-open basis-stalk-family map is injective. -/
public theorem extendSectionToStalkFamily_injective
    (G : BasisSiteSheaf AddCommGrpCat.{u} B) (U : Opens X) :
    Function.Injective (extendSectionToStalkFamily G U) := by
  intro s t hst
  exact extendSections_ext G hst

/-- Every actual section of `G.extend basisFact.out` yields a locally representable
basis-stalk family by restricting to a basis neighborhood and then pulling back along the
comparison isomorphism on that basis open. -/
theorem extendSectionToStalkFamily_isLocallyRepresentable
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    (U : Opens X) (s : (G.extend basisFact.out).presheaf.obj (op U)) :
    IsLocallyRepresentable G U (extendSectionToStalkFamily G U s) := by
  intro x
  -- Choose a basis neighborhood inside `U`, then use the inverse basis comparison there.
  obtain ⟨_, ⟨V, hVB, rfl⟩, hxV, hVU⟩ :=
    (basisFact.out).exists_subset_of_mem_open x.2 U.2
  let Vb : BasisOpen B := ⟨V, hVB⟩
  let iVU : V ⟶ U := homOfLE hVU
  let sV : G.presheaf.obj (op Vb) :=
    BasisSiteSheaf.restrictExtendComponentInv G basisFact.out (op Vb)
      ((G.extend basisFact.out).presheaf.map iVU.op s)
  refine ⟨Vb, hVU, hxV, sV, ?_⟩
  intro y
  -- On this basis neighborhood, the restricted extension section has the same germs as `s`.
  have hsV :
      BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op Vb) sV =
        (G.extend basisFact.out).presheaf.map iVU.op s := by
    dsimp [sV]
    simpa using
      CategoryTheory.congr_fun
        (BasisSiteSheaf.restrictExtend_component_inv_hom_id G basisFact.out (op Vb))
        ((G.extend basisFact.out).presheaf.map iVU.op s)
  calc
    BasisSiteSheaf.stalkComparison G basisFact.out y.1
        (extendSectionToStalkFamily G U s ⟨y.1, hVU y.2⟩) =
      (G.extend basisFact.out).presheaf.germ U y.1 (hVU y.2) s := by
        simpa using
          stalkComparison_extendSectionToStalkFamily G U s ⟨y.1, hVU y.2⟩
    _ = (G.extend basisFact.out).presheaf.germ V y.1 y.2 ((G.extend basisFact.out).presheaf.map iVU.op s) := by
        symm
        simpa [iVU] using (G.extend basisFact.out).presheaf.germ_res_apply iVU y.1 y.2 s
    _ = (G.extend basisFact.out).presheaf.germ V y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op Vb) sV) := by
        rw [hsV]

/-- A locally representable basis-stalk family on an arbitrary open
glues to a unique section of the extension sheaf. -/
public theorem existsUniqueSectionOfIsLocallyRepresentable
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    (U : Opens X) (t : ∀ x : U, G.stalk x.1)
    (ht : IsLocallyRepresentable G U t) :
    ∃! s : (G.extend basisFact.out).presheaf.obj (op U), extendSectionToStalkFamily G U s = t := by
  classical
  choose V hVU hxV sV hsV using ht
  let W : U → Opens X := fun x ↦ (V x).1
  let iWU : ∀ x : U, W x ⟶ U := fun x ↦ homOfLE (hVU x)
  let sf : ∀ x : U, (G.extend basisFact.out).presheaf.obj (op (W x)) := fun x ↦
    BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op (V x)) (sV x)
  have hcover : U ≤ iSup W := by
    intro x hxU
    exact (le_iSup W ⟨x, hxU⟩) (hxV ⟨x, hxU⟩)
  have hcompat : TopCat.Presheaf.IsCompatible (G.extend basisFact.out).presheaf W sf := by
    intro x y
    -- Equality on overlaps is checked on germs, where both local sections realize the same family.
    apply TopCat.Presheaf.section_ext (G.extend basisFact.out) (W x ⊓ W y)
    intro z hz
    have hzWx : z ∈ W x := (inf_le_left : W x ⊓ W y ≤ W x) hz
    have hzWy : z ∈ W y := (inf_le_right : W x ⊓ W y ≤ W y) hz
    have hxy :
        (⟨z, hVU x hzWx⟩ : U) = ⟨z, hVU y hzWy⟩ := Subtype.ext rfl
    calc
      (G.extend basisFact.out).presheaf.germ (W x ⊓ W y) z hz
          ((G.extend basisFact.out).presheaf.map (Opens.infLELeft (W x) (W y)).op (sf x)) =
        (G.extend basisFact.out).presheaf.germ (W x) z hzWx (sf x) := by
          simpa using
            (G.extend basisFact.out).presheaf.germ_res_apply (Opens.infLELeft (W x) (W y)) z hz (sf x)
      _ = BasisSiteSheaf.stalkComparison G basisFact.out z (t ⟨z, hVU x hzWx⟩) := by
          symm
          exact hsV x ⟨z, hzWx⟩
      _ = BasisSiteSheaf.stalkComparison G basisFact.out z (t ⟨z, hVU y hzWy⟩) := by
          cases hxy
          rfl
      _ = (G.extend basisFact.out).presheaf.germ (W y) z hzWy (sf y) := by
          exact hsV y ⟨z, hzWy⟩
      _ = (G.extend basisFact.out).presheaf.germ (W x ⊓ W y) z hz
          ((G.extend basisFact.out).presheaf.map (Opens.infLERight (W x) (W y)).op (sf y)) := by
          symm
          simpa using
            (G.extend basisFact.out).presheaf.germ_res_apply (Opens.infLERight (W x) (W y)) z hz (sf y)
  obtain ⟨s, hs, hs_unique⟩ := (G.extend basisFact.out).existsUnique_gluing' W U iWU hcover sf hcompat
  have hs_eq : extendSectionToStalkFamily G U s = t := by
    funext x
    -- The glued section has the prescribed germ on the chosen basis neighborhood around `x`.
    have hcompare :
        BasisSiteSheaf.stalkComparison G basisFact.out x.1 (t x) =
          (G.extend basisFact.out).presheaf.germ U x.1 x.2 s := by
      calc
        BasisSiteSheaf.stalkComparison G basisFact.out x.1 (t x) =
            (G.extend basisFact.out).presheaf.germ (W x) x.1 (hxV x) (sf x) := by
              simpa [W, sf, iWU] using hsV x ⟨x.1, hxV x⟩
        _ = (G.extend basisFact.out).presheaf.germ (W x) x.1 (hxV x)
              ((G.extend basisFact.out).presheaf.map (iWU x).op s) := by
              rw [← hs x]
        _ = (G.extend basisFact.out).presheaf.germ U x.1 x.2 s := by
              simpa [W, iWU] using
                (G.extend basisFact.out).presheaf.germ_res_apply (iWU x) x.1 (hxV x) s
    change inv (BasisSiteSheaf.stalkComparison G basisFact.out x.1)
        ((G.extend basisFact.out).presheaf.germ U x.1 x.2 s) = t x
    rw [← hcompare]
    simp
  refine ⟨s, hs_eq, ?_⟩
  · intro s' hs'
    exact extendSectionToStalkFamily_injective G U (by rw [hs', hs_eq])

/-- Reconstructing the basis-stalk family coming from a basis section
returns the canonical extension section on that basis open. -/
private theorem sectionOfIsLocallyRepresentable_eq_restrictExtend
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    (V : BasisOpen B) (sV : G.presheaf.obj (op V)) :
    let t := extendSectionToStalkFamily G V.1
      (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op V) sV)
    ∃! s : (G.extend basisFact.out).presheaf.obj (op V.1), extendSectionToStalkFamily G V.1 s = t := by
  let t := extendSectionToStalkFamily G V.1
    (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op V) sV)
  have ht :
      IsLocallyRepresentable G V.1 t :=
    extendSectionToStalkFamily_isLocallyRepresentable G V.1
      (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op V) sV)
  simpa [t] using
    existsUniqueSectionOfIsLocallyRepresentable G V.1 t ht

/-- A basis-open witness for local representability stays valid after
restricting the witnessing section to a smaller basis open. -/
theorem restrictLocalRepresentabilityWitness
    (G : BasisSiteSheaf AddCommGrpCat.{u} B)
    {U : Opens X} {t : ∀ x : U, G.stalk x.1}
    {V W : BasisOpen B}
    (hVU : V.1 ≤ U) (hWV : W.1 ≤ V.1)
    (sV : G.presheaf.obj (op V))
    (hsV : ∀ y : V.1,
      BasisSiteSheaf.stalkComparison G basisFact.out y.1 (t ⟨y.1, hVU y.2⟩) =
        (G.extend basisFact.out).presheaf.germ V.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op V) sV)) :
    ∀ y : W.1,
      BasisSiteSheaf.stalkComparison G basisFact.out y.1 (t ⟨y.1, hVU (hWV y.2)⟩) =
        (G.extend basisFact.out).presheaf.germ W.1 y.1 y.2
          (BasisSiteSheaf.restrictExtendComponentHom G basisFact.out (op W)
            (G.presheaf.map
              ((ObjectProperty.homMk (P := fun Z : Opens X ↦ Z ∈ B) (homOfLE hWV)).op) sV)) := by
  intro y
  let iWV : W ⟶ V :=
    ObjectProperty.homMk (P := fun Z : Opens X ↦ Z ∈ B) (homOfLE hWV)
  have hnat :
      G.restrictExtendComponentHom basisFact.out (op W) (G.presheaf.map iWV.op sV) =
        (G.extend basisFact.out).presheaf.map iWV.hom.op
          (G.restrictExtendComponentHom basisFact.out (op V) sV) :=
    ConcreteCategory.congr_hom
      (restrictExtendHom_naturality G basisFact.out (i := iWV.op)) sV
  exact (hsV ⟨y.1, hWV y.2⟩).trans
    (((G.extend basisFact.out).presheaf.germ_res_apply iWV.hom y.1 y.2
      (G.restrictExtendComponentHom basisFact.out (op V) sV)).symm.trans
        (congrArg ((G.extend basisFact.out).presheaf.germ W.1 y.1 y.2) hnat.symm))

end BasisSiteSheaf

end
