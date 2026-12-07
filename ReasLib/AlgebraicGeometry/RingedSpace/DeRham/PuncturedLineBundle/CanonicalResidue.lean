module

public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle.Presentation
public import ReasLib.RingTheory.Kaehler.DeRham.Laurent.Compatibility
public import Mathlib.CategoryTheory.InducedCategory

/-!
# The canonical weight-zero residue

The positive-degree maps glue the second frame component over all framed
subopens. No frame, presentation, or local residue is an input. Degree zero
and negative degrees map to zero. The target shift supplies the minus sign
in the differential. Stalk logarithmic wedge is induced from actual local
wedge maps over all framed representatives of the specified generator.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ComplexShape Opposite TopologicalSpace

namespace AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle

universe u
variable {S X : Scheme.{u}} (f : X ⟶ S) (ℒ : X.Modules)
variable [Scheme.Modules.Invertible ℒ]
variable (P : Scheme.RelativeSpectrumOver (Scheme.SymmetricAlgebra.qcAlgebra ℒ))
variable [Scheme.IsRelativeSpectrumOver P]

namespace WeightZeroDeRham

/-- Every framed subopen is retained; no trivialization is selected. -/
structure ResiduePatch (U : X.Opens) where
  openSet : X.Opens
  le : openSet ≤ U
  section_ : ℒ.val.obj (op openSet)
  isFrame : IsLocalFrame ℒ openSet section_

/-- Local freeness of the invertible sheaf makes the family of all frames a cover. -/
theorem residuePatch_cover (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ]
    (U : X.Opens) :
    Sieve.ofArrows (fun i : ResiduePatch ℒ U => i.openSet)
      (fun i => homOfLE i.le) ∈ Opens.grothendieckTopology X U := by
  sorry

/-- Remove only the canonical extension-to-integer-degrees identification. -/
def residueAmbientSection (n : ℕ) (U : X.Opens)
    (ω : ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) :
    (puncturedAmbientForm f ℒ P (n + 1)).obj.val.obj (op U) :=
  ((((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl)).hom.val.app
        (op U)) ω.val

/-- The degree identification preserves the independently generated homogeneous image. -/
theorem residueAmbientSection_mem (n : ℕ) (U : X.Opens)
    (ω : ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) :
    residueAmbientSection f ℒ P n U ω ∈ FrameWeightZero f ℒ P n U := by
  have hω : ω.val ∈ SheafOfModules.Subobject.sections
      (puncturedWeightSubobject f ℒ P ((n + 1 : ℕ) : ℤ) 0) (op U) := ω.property
  have hmem := (congrArg
    (fun T : Set (((pushedForwardDeRham f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) =>
      ω.val ∈ T) (puncturedWeightSubobject_sections_nat f ℒ P (n + 1) 0 U)).mp hω
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, ?_⟩
  let e := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl)
  change _ = (e.hom.val.app (op U)).hom ω.val
  rw [← ha]
  change _ = (e.hom.val.app (op U)).hom
    ((e.inv.val.app (op U)).hom ((puncturedPiece f ℒ P (n + 1) 0).arrow.val.app (op U) a))
  exact (congrArg (fun k => k.val.app (op U)
    ((puncturedPiece f ℒ P (n + 1) 0).arrow.val.app (op U) a)) e.inv_hom_id).symm

/-- The actual canonical section, expressed in the geometric ambient form sheaf. -/
def residueFrameSection (n : ℕ) (U : X.Opens)
    (ω : ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) :
    FrameWeightZero f ℒ P n U :=
  ⟨residueAmbientSection f ℒ P n U ω, residueAmbientSection_mem f ℒ P n U ω⟩

/-- The ambient identification and subtype restriction are additive. -/
theorem residueFrameSection_add (n : ℕ) (U : X.Opens)
    (a b : ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) :
    residueFrameSection f ℒ P n U (a + b) =
      residueFrameSection f ℒ P n U a + residueFrameSection f ℒ P n U b := by
  apply Subtype.ext
  exact (((((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl)).hom.val.app
        (op U)).hom.map_add a.val b.val)

/-- Passing to geometric ambient sections commutes with restriction. -/
theorem residueFrameSection_restrict (n : ℕ) {U V : X.Opens} (h : V ≤ U)
    (ω : ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) :
    residueFrameSection f ℒ P n V
        (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map (homOfLE h).op ω) =
      frameWeightZeroRestrict f ℒ P n h (residueFrameSection f ℒ P n U ω) := by
  apply Subtype.ext
  exact PresheafOfModules.naturality_apply
    (((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
      (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
        embeddingUpNat (show embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl)).hom.val
      (homOfLE h).op ω.val

/-- The local map is the second component of the fixed assembly inverse. -/
def residuePatchMap (n : ℕ) (U : X.Opens) (i : ResiduePatch ℒ U) :
    ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.presheaf.obj (op U) ⟶
      (RingedSpace.DeRham.term f.toShHom n).val.presheaf.obj (op i.openSet) :=
  AddCommGrpCat.ofHom
    { toFun := fun ω => frameResidue f ℒ P n i.openSet i.section_ i.isFrame
        (residueFrameSection f ℒ P n i.openSet
          (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map (homOfLE i.le).op ω))
      map_zero' := by
        change frameResidue f ℒ P n i.openSet i.section_ i.isFrame _ = 0
        have hz : residueFrameSection f ℒ P n i.openSet 0 = 0 := by
          apply Subtype.ext
          exact map_zero _
        rw [map_zero, hz, map_zero]
      map_add' := by
        intro a b
        rw [map_add, residueFrameSection_add, map_add] }

/-- Overlap agreement uses restriction and frame independence of the second component. -/
theorem residuePatchMap_compatible (n : ℕ) (U : X.Opens)
    {W : X.Opens} {i j : ResiduePatch ℒ U}
    (a : W ⟶ i.openSet) (b : W ⟶ j.openSet)
    (h : a ≫ homOfLE i.le = b ≫ homOfLE j.le) :
    residuePatchMap f ℒ P n U i ≫
        (RingedSpace.DeRham.term f.toShHom n).val.presheaf.map a.op =
      residuePatchMap f ℒ P n U j ≫
        (RingedSpace.DeRham.term f.toShHom n).val.presheaf.map b.op := by
  ext ω
  let t := ℒ.val.map a.op i.section_
  have ht : IsLocalFrame ℒ W t := IsLocalFrame.restrict ℒ i.isFrame a.le
  let ωi := ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map (homOfLE i.le).op ω
  let ωj := ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map (homOfLE j.le).op ω
  have hi := frameResidue_restrict f ℒ P n a.le i.section_ i.isFrame t ht
    (residueFrameSection f ℒ P n i.openSet ωi)
  have hj := frameResidue_restrict f ℒ P n b.le j.section_ j.isFrame t ht
    (residueFrameSection f ℒ P n j.openSet ωj)
  have hei := residueFrameSection_restrict f ℒ P n a.le ωi
  have hej := residueFrameSection_restrict f ℒ P n b.le ωj
  have heω : ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map (homOfLE a.le).op ωi =
      ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map (homOfLE b.le).op ωj := by
    let M := ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val
    exact (M.map_comp_apply (homOfLE i.le).op (homOfLE a.le).op ω).symm.trans
      ((congrArg (fun k : op U ⟶ op W => M.map k ω) (Subsingleton.elim _ _)).trans
        (M.map_comp_apply (homOfLE j.le).op (homOfLE b.le).op ω))
  have he := hei.symm.trans ((congrArg (residueFrameSection f ℒ P n W) heω).trans hej)
  exact hi.symm.trans ((congrArg (frameResidue f ℒ P n W t ht) he).trans hj)

/-- Matching families on all framed subopens, with their actual restrictions. -/
def residueMatchingGroup (n : ℕ) (U : X.Opens) :
    AddSubgroup (∀ i : ResiduePatch ℒ U,
      (RingedSpace.DeRham.term f.toShHom n).val.presheaf.obj (op i.openSet)) where
  carrier := {z | ∀ {W : X.Opens} {i j : ResiduePatch ℒ U}
    (a : W ⟶ i.openSet) (b : W ⟶ j.openSet),
    a ≫ homOfLE i.le = b ≫ homOfLE j.le →
      ((RingedSpace.DeRham.term f.toShHom n).val.presheaf.map a.op).hom (z i) =
        ((RingedSpace.DeRham.term f.toShHom n).val.presheaf.map b.op).hom (z j)}
  zero_mem' := by
    intro W i j a b h
    exact ((RingedSpace.DeRham.term f.toShHom n).val.presheaf.map a.op).hom.map_zero.trans
      ((RingedSpace.DeRham.term f.toShHom n).val.presheaf.map b.op).hom.map_zero.symm
  add_mem' := by
    intro z w hz hw W i j a b h
    exact (((RingedSpace.DeRham.term f.toShHom n).val.presheaf.map a.op).hom.map_add _ _).trans
      ((congrArg₂ (· + ·) (hz a b h) (hw a b h)).trans
        (((RingedSpace.DeRham.term f.toShHom n).val.presheaf.map b.op).hom.map_add _ _).symm)
  neg_mem' := by
    intro z hz W i j a b h
    exact (((RingedSpace.DeRham.term f.toShHom n).val.presheaf.map a.op).hom.map_neg _).trans
      ((congrArg Neg.neg (hz a b h)).trans
        (((RingedSpace.DeRham.term f.toShHom n).val.presheaf.map b.op).hom.map_neg _).symm)

/-- The fixed restriction assembly from global ordinary sections to matching families. -/
def residueRestrictionAssembly (n : ℕ) (U : X.Opens) :
    (RingedSpace.DeRham.term f.toShHom n).val.presheaf.obj (op U) ⟶
      AddCommGrpCat.of (residueMatchingGroup f ℒ n U) :=
  AddCommGrpCat.ofHom
    { toFun := fun ω => ⟨fun i =>
        (RingedSpace.DeRham.term f.toShHom n).val.presheaf.map (homOfLE i.le).op ω, by
          intro W i j a b h
          let F := (RingedSpace.DeRham.term f.toShHom n).val.presheaf
          have hh := congrArg (fun k => F.map k.op ω) h
          simpa only [F, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using hh⟩
      map_zero' := by apply Subtype.ext; funext i; exact map_zero _
      map_add' := by intro z w; apply Subtype.ext; funext i; exact map_add _ _ _ }

/-- The sheaf gluing property for the specified restriction assembly (D1).
The inverse is unique and its source records every overlap equation. -/
theorem residueRestrictionAssembly_isIso (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ]
    (n : ℕ) (U : X.Opens) : IsIso (residueRestrictionAssembly f ℒ n U) := by
  let F := (RingedSpace.DeRham.term f.toShHom n).val.presheaf
  have hF := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ F (forget AddCommGrpCat)).mp
      (RingedSpace.DeRham.term f.toShHom n).isSheaf)
  have hglue := (Presieve.isSheafFor_arrows_iff
    (F ⋙ forget AddCommGrpCat) (fun i : ResiduePatch ℒ U => homOfLE i.le)).mp
    ((Presieve.isSheafFor_iff_generate _).mpr
      (hF _ (residuePatch_cover ℒ U)))
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    exact (hglue _ (fun i j W g h e =>
      (residueRestrictionAssembly f ℒ n U a).property g h e)).unique
        (fun i => rfl) (fun i => congrArg (fun z => z.val i) hab.symm)
  · intro z
    obtain ⟨a, ha, _⟩ := hglue z.val (fun i j W g h e => z.property g h e)
    exact ⟨a, Subtype.ext (funext ha)⟩

/-- The actual local second projections, bundled as a matching family. -/
def residueMatchingMap (n : ℕ) (U : X.Opens) :
    ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.presheaf.obj (op U) ⟶
      AddCommGrpCat.of (residueMatchingGroup f ℒ n U) :=
  AddCommGrpCat.ofHom
    { toFun := fun ω => ⟨fun i => residuePatchMap f ℒ P n U i ω, by
        intro W i j a b h
        exact congrArg (fun k => k.hom ω) (residuePatchMap_compatible f ℒ P n U a b h)⟩
      map_zero' := by apply Subtype.ext; funext i; exact (residuePatchMap f ℒ P n U i).hom.map_zero
      map_add' := by
        intro z w
        apply Subtype.ext
        funext i
        exact (residuePatchMap f ℒ P n U i).hom.map_add z w }

/-- Sheaf gluing is the unique inverse of the specified restriction assembly,
applied to the actual compatible local residues. No local map is selected. -/
def residueSectionMap (n : ℕ) (U : X.Opens) :
    ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.presheaf.obj (op U) ⟶
      (RingedSpace.DeRham.term f.toShHom n).val.presheaf.obj (op U) :=
  letI := residueRestrictionAssembly_isIso f ℒ n U
  residueMatchingMap f ℒ P n U ≫ inv (residueRestrictionAssembly f ℒ n U)

/-- The gluing retains the local residue, rather than merely asserting existence. -/
theorem residueSectionMap_restrict_patch (n : ℕ) (U : X.Opens)
    (i : ResiduePatch ℒ U) :
    residueSectionMap f ℒ P n U ≫
        (RingedSpace.DeRham.term f.toShHom n).val.presheaf.map (homOfLE i.le).op =
      residuePatchMap f ℒ P n U i := by
  letI := residueRestrictionAssembly_isIso f ℒ n U
  have he : residueSectionMap f ℒ P n U ≫ residueRestrictionAssembly f ℒ n U =
      residueMatchingMap f ℒ P n U := by
    dsimp only [residueSectionMap]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  ext ω
  exact congrArg (fun k => (k.hom ω).val i) he

/-- Relative coefficient linearity can be checked on every framed subopen. -/
theorem residueSectionMap_smul (n : ℕ) (U : X.Opens)
    (r : (TopCat.Sheaf.ringSheafOfComm
      (RingedSpace.DeRham.coefficients f.toShHom)).obj.obj (op U))
    (ω : ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) :
    residueSectionMap f ℒ P n U (r • ω) =
      r • residueSectionMap f ℒ P n U ω := by
  sorry

/-- Naturality follows from the restriction formula for the local residues. -/
theorem residueSectionMap_naturality (n : ℕ) {U V : X.Opensᵒᵖ} (a : U ⟶ V)
    (ω : ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj U) :
    residueSectionMap f ℒ P n V.unop
        (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map a ω) =
      (RingedSpace.DeRham.term f.toShHom n).val.map a
        (residueSectionMap f ℒ P n U.unop ω) := by
  letI := residueRestrictionAssembly_isIso f ℒ n V.unop
  apply (ConcreteCategory.bijective_of_isIso
    (residueRestrictionAssembly f ℒ n V.unop)).injective
  apply Subtype.ext
  funext i
  let j : ResiduePatch ℒ U.unop :=
    ⟨i.openSet, i.le.trans a.unop.le, i.section_, i.isFrame⟩
  have hv := congrArg (fun k => k.hom
    (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map a ω))
      (residueSectionMap_restrict_patch f ℒ P n V.unop i)
  have hu := congrArg (fun k => k.hom ω)
    (residueSectionMap_restrict_patch f ℒ P n U.unop j)
  change (RingedSpace.DeRham.term f.toShHom n).val.map (homOfLE i.le).op
      (residueSectionMap f ℒ P n V.unop
        (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map a ω)) =
    residuePatchMap f ℒ P n V.unop i
      (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map a ω) at hv
  change (RingedSpace.DeRham.term f.toShHom n).val.map (homOfLE j.le).op
      (residueSectionMap f ℒ P n U.unop ω) =
    residuePatchMap f ℒ P n U.unop j ω at hu
  change (RingedSpace.DeRham.term f.toShHom n).val.map (homOfLE i.le).op
      (residueSectionMap f ℒ P n V.unop
        (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map a ω)) =
    (RingedSpace.DeRham.term f.toShHom n).val.map (homOfLE i.le).op
      ((RingedSpace.DeRham.term f.toShHom n).val.map a
        (residueSectionMap f ℒ P n U.unop ω))
  rw [hv]
  rw [← (RingedSpace.DeRham.term f.toShHom n).val.map_comp_apply]
  change residuePatchMap f ℒ P n V.unop i
      (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map a ω) =
    (RingedSpace.DeRham.term f.toShHom n).val.map (homOfLE j.le).op
      (residueSectionMap f ℒ P n U.unop ω)
  rw [hu]
  change frameResidue f ℒ P n i.openSet i.section_ i.isFrame
      (residueFrameSection f ℒ P n i.openSet
        (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map (homOfLE i.le).op
          (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map a ω))) =
    frameResidue f ℒ P n i.openSet i.section_ i.isFrame
      (residueFrameSection f ℒ P n i.openSet
        (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map (homOfLE j.le).op ω))
  apply congrArg (frameResidue f ℒ P n i.openSet i.section_ i.isFrame)
  apply congrArg (residueFrameSection f ℒ P n i.openSet)
  exact (((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.map_comp_apply
    a (homOfLE i.le).op ω).symm

/-- The glued residue in positive degree, before extension and shift. -/
def canonicalResiduePositive (n : ℕ) :
    (canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ) ⟶
      RingedSpace.DeRham.term f.toShHom n where
  val :=
    { app U := ModuleCat.ofHom
        (X := ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj U)
        (Y := (RingedSpace.DeRham.term f.toShHom n).val.obj U)
        { toFun := residueSectionMap f ℒ P n U.unop
          map_add' := (residueSectionMap f ℒ P n U.unop).hom.map_add
          map_smul' := residueSectionMap_smul f ℒ P n U.unop }
      naturality {U V} a := by
        ext ω
        exact residueSectionMap_naturality f ℒ P n a ω }

/-- All nonpositive components are zero. Positive components are the glued
second projection followed by the canonical degree and shift identifications. -/
def canonicalResidueComponent (p : ℤ) :
    (canonicalComplex f ℒ P).X p ⟶ ((ordinaryComplex f)⟦(-1 : ℤ)⟧).X p :=
  if h : 0 < p then
    let n := (p - 1).toNat
    eqToHom (congrArg (fun k => (canonicalComplex f ℒ P).X k)
      (show p = ((n + 1 : ℕ) : ℤ) by dsimp [n]; omega)) ≫
    canonicalResiduePositive f ℒ P n ≫
    ((RingedSpace.DeRham.complex f.toShHom).extendXIso embeddingUpNat
      (show embeddingUpNat.f n = (n : ℤ) from rfl)).inv ≫
    ((ordinaryComplex f).shiftFunctorObjXIso (-1 : ℤ) p (n : ℤ)
      (by dsimp [n]; omega)).inv
  else 0

/-- In positive degrees this is the local `(d,-d)` computation; at zero it
uses vanishing residue on ordinary differentials. Negative terms are zero. -/
theorem canonicalResidueComponent_comm (p q : ℤ) :
    (canonicalComplex f ℒ P).d p q ≫ canonicalResidueComponent f ℒ P q =
      canonicalResidueComponent f ℒ P p ≫ ((ordinaryComplex f)⟦(-1 : ℤ)⟧).d p q := by
  sorry

/-- The canonical residue needs only the geometric inputs. -/
def canonicalResidue : canonicalComplex f ℒ P ⟶ (ordinaryComplex f)⟦(-1 : ℤ)⟧ where
  f := canonicalResidueComponent f ℒ P
  comm' p q _ := (canonicalResidueComponent_comm f ℒ P p q).symm

@[simp] theorem canonicalResidue_f_nonpos (p : ℤ) (hp : p ≤ 0) :
    (canonicalResidue f ℒ P).f p = 0 := by
  simp [canonicalResidue, canonicalResidueComponent, not_lt.mpr hp]

/-- Actual logarithmic wedge, transported into the integer-indexed ambient term. -/
def logarithmicAmbientSection (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : ((ordinaryComplex f).X (n : ℤ)).val.obj (op U)) :
    ((pushedForwardDeRham f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U) :=
  let e := (RingedSpace.DeRham.complex f.toShHom).extendXIso embeddingUpNat
    (show embeddingUpNat.f n = (n : ℤ) from rfl)
  let eP := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl)
  eP.inv.val.app (op U)
    (frameHomogeneousAssembly f ℒ P n U s hs (0, e.hom.val.app (op U) ω)).val

/-- Tautological logarithmic wedge has weight zero. -/
theorem logarithmicAmbientSection_mem (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : ((ordinaryComplex f).X (n : ℤ)).val.obj (op U)) :
    logarithmicAmbientSection f ℒ P n U s hs ω ∈
      (puncturedWeightSubmodule f ℒ P ((n + 1 : ℕ) : ℤ) 0).obj (op U) := by
  let e := (RingedSpace.DeRham.complex f.toShHom).extendXIso embeddingUpNat
    (show embeddingUpNat.f n = (n : ℤ) from rfl)
  let eP := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl)
  let ζ := frameHomogeneousAssembly f ℒ P n U s hs (0, e.hom.val.app (op U) ω)
  obtain ⟨a, ha⟩ := ζ.property
  have he := congrArg
    (fun T : Set (((pushedForwardDeRham f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U)) =>
      logarithmicAmbientSection f ℒ P n U s hs ω ∈ T)
    (puncturedWeightSubobject_sections_nat f ℒ P (n + 1) 0 U)
  apply he.mpr
  refine ⟨a, ?_⟩
  exact congrArg (fun z => eP.inv.val.app (op U) z) ha

/-- No lift is selected: the canonical term is an ambient section subtype. -/
def logarithmicCanonicalSection (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (ω : ((ordinaryComplex f).X (n : ℤ)).val.obj (op U)) :
    ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.obj (op U) :=
  ⟨logarithmicAmbientSection f ℒ P n U s hs ω,
    logarithmicAmbientSection_mem f ℒ P n U s hs ω⟩

/-- Additivity of the actual wedge section. -/
theorem logarithmicCanonicalSection_add (n : ℕ) (U : X.Opens)
    (s : ℒ.val.obj (op U)) (hs : IsLocalFrame ℒ U s)
    (a b : ((ordinaryComplex f).X (n : ℤ)).val.obj (op U)) :
    logarithmicCanonicalSection f ℒ P n U s hs (a + b) =
      logarithmicCanonicalSection f ℒ P n U s hs a +
        logarithmicCanonicalSection f ℒ P n U s hs b := by
  apply Subtype.ext
  let e := (RingedSpace.DeRham.complex f.toShHom).extendXIso embeddingUpNat
    (show embeddingUpNat.f n = (n : ℤ) from rfl)
  let eP := ((RingedSpace.DeRham.pushforwardComplex (deRhamSquare f ℒ P)).obj
    (RingedSpace.DeRham.complex (puncturedProjection ℒ P ≫ f).toShHom)).extendXIso
      embeddingUpNat (show embeddingUpNat.f (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl)
  have hp : ((0 : (RingedSpace.DeRham.form f.toShHom (n + 1)).val.obj (op U)),
      e.hom.val.app (op U) (a + b)) =
      (0, e.hom.val.app (op U) a) + (0, e.hom.val.app (op U) b) := by
    ext <;> simp
  change eP.inv.val.app (op U)
      (frameHomogeneousAssembly f ℒ P n U s hs (0, e.hom.val.app (op U) (a + b))).val = _
  rw [hp, map_add]
  exact (eP.inv.val.app (op U)).hom.map_add _ _


/-- All framed neighborhood representatives of a specified stalk generator. -/
structure LogarithmicPatch (x : X) (s : RingedSpace.stalkModuleCat ℒ x) where
  openSet : X.Opens
  mem : x ∈ openSet
  section_ : ℒ.val.obj (op openSet)
  isFrame : IsLocalFrame ℒ openSet section_
  germ_eq : TopCat.Presheaf.germ ℒ.val.presheaf openSet x mem section_ = s

/-- The neighborhood category retains every representative; arrows are restrictions. -/
abbrev LogarithmicIndex (x : X) (s : RingedSpace.stalkModuleCat ℒ x) :=
  InducedCategory (OpenNhds x)ᵒᵖ
    (fun i : LogarithmicPatch ℒ x s => op (⟨i.openSet, i.mem⟩ : OpenNhds x))

/-- The forgetful functor is fixed, without selecting a representative. -/
def logarithmicNeighborhoods (x : X) (s : RingedSpace.stalkModuleCat ℒ x) :
    LogarithmicIndex ℒ x s ⥤ (OpenNhds x)ᵒᵖ :=
  inducedFunctor (fun i : LogarithmicPatch ℒ x s => op (⟨i.openSet, i.mem⟩ : OpenNhds x))

/-- Ordinary sections on all the framed representatives. -/
def logarithmicSourceDiagram (n : ℕ) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) : LogarithmicIndex ℒ x s ⥤ AddCommGrpCat.{u} :=
  logarithmicNeighborhoods ℒ x s ⋙ (OpenNhds.inclusion x).op ⋙
    ((ordinaryComplex f).X (n : ℤ)).val.presheaf

/-- The specified assembly is induced by the ordinary germ maps. -/
def logarithmicGermAssembly (n : ℕ) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) :
    Limits.colimit (logarithmicSourceDiagram f ℒ n x s) ⟶
      TopCat.Presheaf.stalk ((ordinaryComplex f).X (n : ℤ)).val.presheaf x :=
  Limits.colimit.desc _
    ((Limits.colimit.cocone ((OpenNhds.inclusion x).op ⋙
      ((ordinaryComplex f).X (n : ℤ)).val.presheaf)).whisker
        (logarithmicNeighborhoods ℒ x s))

/-- Framed representatives of a generating germ are cofinal among neighborhoods.
Only the unique inverse of the specified germ assembly is used below (D1). -/
theorem logarithmicGermAssembly_isIso (ℒ : X.Modules) [Scheme.Modules.Invertible ℒ]
    (n : ℕ) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (hs : IsStalkGenerator ℒ x s) :
    IsIso (logarithmicGermAssembly f ℒ n x s) := by
  sorry

/-- Wedge on each representative, followed by the actual germ in the canonical term. -/
def logarithmicWedgeLeg (n : ℕ) (x : X) (s : RingedSpace.stalkModuleCat ℒ x)
    (i : LogarithmicIndex ℒ x s) :
    (logarithmicSourceDiagram f ℒ n x s).obj i ⟶
      TopCat.Presheaf.stalk
        ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.presheaf x :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (logarithmicCanonicalSection f ℒ P n i.openSet i.section_ i.isFrame)
    (logarithmicCanonicalSection_add f ℒ P n i.openSet i.section_ i.isFrame)) ≫
      TopCat.Presheaf.germ
        ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.presheaf i.openSet x i.mem

/-- Representatives have the same generator germ, so their actual wedge germs agree. -/
theorem logarithmicWedgeLeg_naturality (n : ℕ) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) {i j : LogarithmicIndex ℒ x s} (a : i ⟶ j) :
    (logarithmicSourceDiagram f ℒ n x s).map a ≫ logarithmicWedgeLeg f ℒ P n x s j =
      logarithmicWedgeLeg f ℒ P n x s i := by
  sorry

/-- The cocone of actual logarithmic wedge germs. -/
def logarithmicWedgeCocone (n : ℕ) (x : X) (s : RingedSpace.stalkModuleCat ℒ x) :
    Limits.Cocone (logarithmicSourceDiagram f ℒ n x s) where
  pt := TopCat.Presheaf.stalk
    ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.presheaf x
  ι := { app := logarithmicWedgeLeg f ℒ P n x s
         naturality := fun i j a => by
           change (logarithmicSourceDiagram f ℒ n x s).map a ≫
               logarithmicWedgeLeg f ℒ P n x s j =
             logarithmicWedgeLeg f ℒ P n x s i ≫ 𝟙 _
           rw [Category.comp_id]
           exact logarithmicWedgeLeg_naturality f ℒ P n x s a }

/-- Actual stalk wedge: invert the specified germ assembly, then apply the
colimit map of actual wedge germs. No generator representative is selected. -/
def logarithmicStalkAddMap (n : ℕ) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (hs : IsStalkGenerator ℒ x s) :
    TopCat.Presheaf.stalk ((ordinaryComplex f).X (n : ℤ)).val.presheaf x ⟶
      TopCat.Presheaf.stalk
        ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)).val.presheaf x :=
  letI := logarithmicGermAssembly_isIso f ℒ n x s hs
  inv (logarithmicGermAssembly f ℒ n x s) ≫
    Limits.colimit.desc _ (logarithmicWedgeCocone f ℒ P n x s)

/-- Relative scalar linearity of left logarithmic wedge on the stalk. -/
theorem logarithmicStalkAddMap_smul (n : ℕ) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (hs : IsStalkGenerator ℒ x s)
    (r : (RingedSpace.DeRham.coefficients f.toShHom).presheaf.stalk x)
    (ω : (stalkFunctor f x).obj ((ordinaryComplex f).X (n : ℤ))) :
    logarithmicStalkAddMap f ℒ P n x s hs (r • ω) =
      r • logarithmicStalkAddMap f ℒ P n x s hs ω := by
  sorry

/-- The positive-degree stalk splitting, as a linear morphism. -/
def canonicalDlogWedgePositive (n : ℕ) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (hs : IsStalkGenerator ℒ x s) :
    (stalkFunctor f x).obj ((ordinaryComplex f).X (n : ℤ)) ⟶
      (stalkFunctor f x).obj ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)) :=
  ModuleCat.ofHom
    (X := (stalkFunctor f x).obj ((ordinaryComplex f).X (n : ℤ)))
    (Y := (stalkFunctor f x).obj ((canonicalComplex f ℒ P).X ((n + 1 : ℕ) : ℤ)))
    { toFun := logarithmicStalkAddMap f ℒ P n x s hs
      map_add' := (logarithmicStalkAddMap f ℒ P n x s hs).hom.map_add
      map_smul' := logarithmicStalkAddMap_smul f ℒ P n x s hs }

/-- There are no negative ordinary-degree forms. In nonnegative degree this
is the actual tautological logarithmic wedge just constructed. -/
def canonicalDlogWedge (q p : ℤ) (hqp : q = p + (-1 : ℤ)) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (hs : IsStalkGenerator ℒ x s) :
    (stalkFunctor f x).obj ((ordinaryComplex f).X q) ⟶
      (stalkFunctor f x).obj ((canonicalComplex f ℒ P).X p) :=
  if h : 0 ≤ q then
    (stalkFunctor f x).map (eqToHom (congrArg (fun k => (ordinaryComplex f).X k)
      (show q = (q.toNat : ℤ) by omega))) ≫
    canonicalDlogWedgePositive f ℒ P q.toNat x s hs ≫
    (stalkFunctor f x).map (eqToHom
      (congrArg (fun k => (canonicalComplex f ℒ P).X k)
        (show ((q.toNat + 1 : ℕ) : ℤ) = p by omega)))
  else 0

/-- Normalization by the actual tautological logarithmic section. -/
theorem canonicalLogarithmicNormalization :
    IsLogarithmicWedge f ℒ P (canonicalComplex f ℒ P) (canonicalZeroInclusion f ℒ P)
      (canonicalDlogWedge f ℒ P) := by
  sorry

/-- Invertibility supplies a generator at every stalk; no generator is chosen as data. -/
theorem canonicalLocalGenerator_exists (ℒ : X.Modules)
    [Scheme.Modules.Invertible ℒ] (x : X) :
    ∃ s : RingedSpace.stalkModuleCat ℒ x, IsStalkGenerator ℒ x s := by
  obtain ⟨V, a, ha, hx⟩ := residuePatch_cover ℒ (⊤ : X.Opens) x (by trivial)
  obtain ⟨i, b, _⟩ := (Sieve.mem_ofArrows_iff _ _ a).mp ha
  exact ⟨TopCat.Presheaf.germ ℒ.val.presheaf i.openSet x (b.le hx) i.section_,
    i.isFrame x (b.le hx)⟩

/-- The ordinary and actual logarithmic summands give the local decomposition. -/
theorem canonicalLocalDecomposition (q p : ℤ) (hqp : q = p + (-1 : ℤ)) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (hs : IsStalkGenerator ℒ x s) :
    IsIso (Limits.biprod.desc
      ((stalkFunctor f x).map ((canonicalOrdinaryInclusion f ℒ P).f p))
      (canonicalDlogWedge f ℒ P q p hqp x s hs)) := by
  sorry

/-- Changing the generator adds an ordinary left wedge term. -/
theorem canonicalChangeGenerator (q p : ℤ) (hqp : q = p + (-1 : ℤ)) (x : X)
    (s t : RingedSpace.stalkModuleCat ℒ x)
    (hs : IsStalkGenerator ℒ x s) (ht : IsStalkGenerator ℒ x t) :
    ∃ correction : (stalkFunctor f x).obj ((ordinaryComplex f).X q) ⟶
        (stalkFunctor f x).obj ((ordinaryComplex f).X p),
      canonicalDlogWedge f ℒ P q p hqp x s hs =
        correction ≫ (stalkFunctor f x).map ((canonicalOrdinaryInclusion f ℒ P).f p) +
          canonicalDlogWedge f ℒ P q p hqp x t ht := by
  sorry

/-- The local residue is the positive second component under the shift identification. -/
theorem canonicalResidue_dlogWedge (q p : ℤ) (hqp : q = p + (-1 : ℤ)) (x : X)
    (s : RingedSpace.stalkModuleCat ℒ x) (hs : IsStalkGenerator ℒ x s) :
    canonicalDlogWedge f ℒ P q p hqp x s hs ≫
        (stalkFunctor f x).map ((canonicalResidue f ℒ P).f p) =
      (shiftedFormIso f q p hqp x).inv := by
  sorry

/-- Ordinary pullbacks have zero logarithmic component. -/
theorem canonicalInclusion_residue :
    canonicalOrdinaryInclusion f ℒ P ≫ canonicalResidue f ℒ P = 0 := by
  sorry

/-- Canonical presentation assembled entirely from the geometric inputs. -/
def canonicalPresentation : WeightZeroDeRham f ℒ P where
  complex := canonicalComplex f ℒ P
  zeroInclusion := canonicalZeroInclusion f ℒ P
  zeroInclusion_mono := canonicalZeroInclusion_mono f ℒ P
  zeroInclusion_range := canonicalZeroInclusion_range f ℒ P
  ordinaryInclusion := canonicalOrdinaryInclusion f ℒ P
  ordinaryInclusion_zeroInclusion := canonicalOrdinaryInclusion_zeroInclusion f ℒ P
  residue := canonicalResidue f ℒ P
  localGenerator_exists := canonicalLocalGenerator_exists ℒ
  dlogWedge := canonicalDlogWedge f ℒ P
  logarithmicNormalization := canonicalLogarithmicNormalization f ℒ P
  localDecomposition := canonicalLocalDecomposition f ℒ P
  changeGenerator := canonicalChangeGenerator f ℒ P
  residue_dlogWedge := canonicalResidue_dlogWedge f ℒ P
  inclusion_residue := canonicalInclusion_residue f ℒ P

end WeightZeroDeRham
end AlgebraicGeometry.RingedSpace.DeRham.PuncturedLineBundle
