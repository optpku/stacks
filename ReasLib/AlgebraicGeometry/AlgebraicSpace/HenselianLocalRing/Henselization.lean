module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Cofiltered
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Henselization

/-!
# Henselian local rings along elementary étale neighbourhoods

The henselian local ring of a decent algebraic space at a point identifies with the
henselization of the Zariski local ring of any elementary étale neighbourhood.
-/

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicSpace EtaleNeighborhood
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X] {x : Points X}

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace henselianLocalRingCat

/-- Fixed-neighbourhood composition preserves every section ring and restriction
map. The comparison is the identity at each stage. -/
def schemeSectionsDiagramIso (U : Elementary X x) :
    AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary.sections U.obj.scheme U.obj.point ≅
      AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeSectionsIndex U ⋙ EtaleNeighborhood.Elementary.sections X x :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro V W f
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp only [Category.comp_id, Category.id_comp]; rfl)

/-- Reindex the defining colimit along the final fixed-neighbourhood functor.
No henselization comparison or existence theorem is used to select this iso. -/
def isoSchemeSections (U : Elementary X x) :
    colimit (AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary.sections U.obj.scheme U.obj.point) ≅ henselianLocalRingCat X x := by
  letI := AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeSectionsIndex_final U
  exact HasColimit.isoOfNatIso (schemeSectionsDiagramIso U) ≪≫
    Functor.Final.colimitIso (AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeSectionsIndex U)
      (EtaleNeighborhood.Elementary.sections X x)

@[reassoc (attr := simp)]
theorem isoSchemeSections_ι_hom (U : Elementary X x)
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) :
    colimit.ι (AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary.sections U.obj.scheme U.obj.point) (ULiftHom.objUp (Opposite.op V)) ≫
        (isoSchemeSections U).hom =
      colimit.ι (EtaleNeighborhood.Elementary.sections X x)
        (ULiftHom.objUp (Opposite.op ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V))) := by
  letI := AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeSectionsIndex_final U
  simp [isoSchemeSections, schemeSectionsDiagramIso,
    AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeSectionsIndex]

@[reassoc (attr := simp)]
theorem isoSchemeSections_ι_inv (U : Elementary X x)
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) :
    colimit.ι (EtaleNeighborhood.Elementary.sections X x)
        (ULiftHom.objUp (Opposite.op ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V))) ≫
        (isoSchemeSections U).inv =
      colimit.ι (AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary.sections U.obj.scheme U.obj.point) (ULiftHom.objUp (Opposite.op V)) := by
  rw [← isoSchemeSections_ι_hom U V, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- General consumer of a scheme sections cocone, descended by the fixed
neighbourhood comparison. -/
def descSchemeCocone (U : Elementary X x)
    (c : Cocone (AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary.sections U.obj.scheme U.obj.point)) :
    henselianLocalRingCat X x ⟶ c.pt :=
  (isoSchemeSections U).inv ≫ colimit.desc _ c

@[reassoc (attr := simp)]
theorem descSchemeCocone_fac (U : Elementary X x)
    (c : Cocone (AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary.sections U.obj.scheme U.obj.point))
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) :
    colimit.ι (EtaleNeighborhood.Elementary.sections X x)
        (ULiftHom.objUp (Opposite.op ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V))) ≫
        descSchemeCocone U c = c.ι.app (ULiftHom.objUp (Opposite.op V)) := by
  simp [descSchemeCocone]

/-- Uniqueness tests the whole reindexed cocone, not just its identity stage. -/
theorem descSchemeCocone_unique (U : Elementary X x)
    (c : Cocone (AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary.sections U.obj.scheme U.obj.point))
    (f : henselianLocalRingCat X x ⟶ c.pt)
    (hf : ∀ V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point,
      colimit.ι (EtaleNeighborhood.Elementary.sections X x)
        (ULiftHom.objUp (Opposite.op ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V))) ≫ f =
          c.ι.app (ULiftHom.objUp (Opposite.op V))) :
    f = descSchemeCocone U c := by
  apply (cancel_epi (isoSchemeSections U).hom).mp
  apply colimit.hom_ext
  intro V
  change colimit.ι _ (ULiftHom.objUp (Opposite.op V.unop)) ≫
      ((isoSchemeSections U).hom ≫ f) =
    colimit.ι _ (ULiftHom.objUp (Opposite.op V.unop)) ≫
      ((isoSchemeSections U).hom ≫ descSchemeCocone U c)
  simp only [← Category.assoc, isoSchemeSections_ι_hom]
  exact (hf V.unop).trans (descSchemeCocone_fac U c V.unop).symm

end henselianLocalRingCat

namespace henselianLocalRing

variable (U : Elementary X x) (Rh : Type u) [CommRing Rh]
variable [Algebra (U.obj.scheme.presheaf.stalk U.obj.point) Rh]
variable [IsHenselizationOf (U.obj.scheme.presheaf.stalk U.obj.point) Rh]

/-- The specified automatic comparison. Its only inputs are the fixed
neighbourhood and the prescribed henselization of its stalk. -/
def comparisonHom : henselianLocalRingCat X x ⟶
    (CommRingCat.universeLift.{u, u + 1}).obj (CommRingCat.of Rh) :=
  henselianLocalRingCat.descSchemeCocone U
    (Scheme.EtaleNeighborhood.Elementary.sectionsCocone
      (S := U.obj.scheme) (s := U.obj.point) (Rh := Rh))

/-- The complete descended space cocone, supplied automatically from the
scheme cocone. -/
def comparisonCocone : Cocone (EtaleNeighborhood.Elementary.sections X x) :=
  (colimit.cocone (EtaleNeighborhood.Elementary.sections X x)).extend
    (comparisonHom U Rh)

@[simp] theorem comparisonCocone_app (V : Elementary X x) :
    (comparisonCocone U Rh).ι.app (ULiftHom.objUp (Opposite.op V)) =
      colimit.ι (EtaleNeighborhood.Elementary.sections X x)
        (ULiftHom.objUp (Opposite.op V)) ≫ comparisonHom U Rh := rfl

/-- Every space stage is obtained by composing the actual colimit coprojection
with the specified comparison. -/
def comparisonStage (V : Elementary X x) : Γ(V.obj.scheme, ⊤) →+* Rh :=
  (ULift.ringEquiv : ULift.{u + 1} Rh ≃+* Rh).toRingHom.comp
    ((comparisonHom U Rh).hom.comp (ι X x V))

/-- Calculation on all scheme stages over the fixed neighbourhood. -/
theorem comparisonHom_scheme_fac
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) :
    colimit.ι (EtaleNeighborhood.Elementary.sections X x)
        (ULiftHom.objUp (Opposite.op ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V))) ≫
        comparisonHom U Rh =
      (Scheme.EtaleNeighborhood.Elementary.sectionsCocone
        (S := U.obj.scheme) (s := U.obj.point) (Rh := Rh)).ι.app
          (ULiftHom.objUp (Opposite.op V)) :=
  henselianLocalRingCat.descSchemeCocone_fac U _ V

/-- The descended stage on a composed scheme neighbourhood is the existing
canonical scheme stage, including all its affine-refinement calculation rules. -/
theorem comparisonStage_scheme
    (V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point) :
    comparisonStage U Rh ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V) =
      Scheme.EtaleNeighborhood.Elementary.canonicalStage (Rh := Rh) V := by
  ext a
  exact congrArg ULift.down
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (comparisonHom_scheme_fac U Rh V)) (ULift.up a))

/-- Restriction along every space neighbourhood morphism preserves the stage. -/
theorem comparisonStage_naturality {V W : Elementary X x} (f : V ⟶ W) :
    (comparisonStage U Rh V).comp (EtaleNeighborhood.Elementary.Hom.schemeHom f).appTop.hom =
      comparisonStage U Rh W := by
  have hι := ι_naturality X x f
  rw [Scheme.Γ_map_op] at hι
  simp only [comparisonStage, RingHom.comp_assoc, hι]

/-- At the specified neighbourhood, the stage is the actual germ followed by
its given stalk algebra map. -/
theorem comparisonStage_self : comparisonStage U Rh U =
    (algebraMap (U.obj.scheme.presheaf.stalk U.obj.point) Rh).comp
      (U.obj.scheme.presheaf.germ ⊤ U.obj.point trivial).hom := by
  let V := Scheme.EtaleNeighborhood.Elementary.identityNeighborhood
    U.obj.scheme U.obj.point
  have h := comparisonStage_naturality U Rh (AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeOverObj U V).hom
  have h' : comparisonStage U Rh ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V) =
      comparisonStage U Rh U := by
    change (comparisonStage U Rh ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V)).comp
      (Scheme.Hom.appTop (𝟙 U.obj.scheme)).hom = comparisonStage U Rh U at h
    simpa only [Scheme.Hom.id_appTop, CommRingCat.hom_id, RingHom.comp_id] using h
  rw [← h', comparisonStage_scheme]
  exact Scheme.EtaleNeighborhood.Elementary.canonicalStage_identity

/-- All space stages compute the specified comparison on coprojections. -/
theorem comparisonHom_ι (V : Elementary X x) (a : Γ(V.obj.scheme, ⊤)) :
    comparisonHom U Rh (ι X x V a) = ULift.up (comparisonStage U Rh V a) := rfl

/-- The coprojection of the fixed neighbourhood computes by the actual germ. -/
theorem comparisonHom_self (a : Γ(U.obj.scheme, ⊤)) :
    comparisonHom U Rh (ι X x U a) =
      ULift.up (algebraMap (U.obj.scheme.presheaf.stalk U.obj.point) Rh
        (U.obj.scheme.presheaf.germ ⊤ U.obj.point trivial a)) := by
  rw [comparisonHom_ι, comparisonStage_self]
  rfl

/-- The complete reindexed cocone characterizes the comparison uniquely. -/
theorem comparisonHom_unique (f : henselianLocalRingCat X x ⟶
    (CommRingCat.universeLift.{u, u + 1}).obj (CommRingCat.of Rh))
    (hf : ∀ V : Scheme.EtaleNeighborhood.Elementary U.obj.scheme U.obj.point,
      colimit.ι (EtaleNeighborhood.Elementary.sections X x)
        (ULiftHom.objUp (Opposite.op ((AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Elementary.fixedSchemeComposition U).obj V))) ≫ f =
      (Scheme.EtaleNeighborhood.Elementary.sectionsCocone
        (S := U.obj.scheme) (s := U.obj.point) (Rh := Rh)).ι.app
          (ULiftHom.objUp (Opposite.op V))) : f = comparisonHom U Rh :=
  henselianLocalRingCat.descSchemeCocone_unique U
    (Scheme.EtaleNeighborhood.Elementary.sectionsCocone
      (S := U.obj.scheme) (s := U.obj.point) (Rh := Rh)) f hf

/-- Invertibility of the specified comparison. This is a certificate for this
map, not an existence statement used to select an unspecified isomorphism. -/
theorem comparisonHom_isIso : IsIso (comparisonHom U Rh) := by
  letI := Scheme.EtaleNeighborhood.Elementary.sectionsComparison_isIso
    (S := U.obj.scheme) (s := U.obj.point) (Rh := Rh)
  change IsIso ((henselianLocalRingCat.isoSchemeSections U).inv ≫
    Scheme.EtaleNeighborhood.Elementary.sectionsComparison
      (S := U.obj.scheme) (s := U.obj.point) (Rh := Rh))
  infer_instance

/-- The unique inverse of the specified comparison, using its named
invertibility certificate. -/
def comparisonIso : henselianLocalRingCat X x ≅
    (CommRingCat.universeLift.{u, u + 1}).obj (CommRingCat.of Rh) := by
  letI := comparisonHom_isIso U Rh
  exact asIso (comparisonHom U Rh)

@[simp] theorem comparisonIso_hom : (comparisonIso U Rh).hom = comparisonHom U Rh := rfl

end henselianLocalRing

/-- The colimit of global-section rings of elementary étale neighbourhoods of
`(scheme U.obj, point U.obj)` is isomorphic to `henselianLocalRingCat X x`. -/
theorem henselianLocalRingCat.nonempty_iso_schemeSections (U : Elementary X x) :
    Nonempty
      (colimit (AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary.sections (scheme U.obj) (point U.obj)) ≅
        henselianLocalRingCat X x) :=
  ⟨henselianLocalRingCat.isoSchemeSections U⟩

/-- A henselization of the Zariski stalk of an elementary étale neighbourhood of a
point of a decent algebraic space is isomorphic, after universe lift, to the
henselian local ring of the algebraic space at that point. -/
theorem henselianLocalRing.nonempty_iso_henselization (U : Elementary X x)
    (Rh : Type u) [CommRing Rh]
    [Algebra ((scheme U.obj).presheaf.stalk (point U.obj)) Rh]
    [IsHenselizationOf ((scheme U.obj).presheaf.stalk (point U.obj)) Rh] :
    Nonempty
      ((CommRingCat.universeLift.{u, u + 1}).obj (CommRingCat.of Rh) ≅
        henselianLocalRingCat X x) :=
  ⟨(henselianLocalRing.comparisonIso U Rh).symm⟩

/-- A henselization of the Zariski stalk of an elementary étale neighbourhood is
ring-equivalent, after `ULift`, to the henselian local ring of the algebraic space. -/
theorem henselianLocalRing.nonempty_ringEquiv_henselization (U : Elementary X x)
    (Rh : Type u) [CommRing Rh]
    [Algebra ((scheme U.obj).presheaf.stalk (point U.obj)) Rh]
    [IsHenselizationOf ((scheme U.obj).presheaf.stalk (point U.obj)) Rh] :
    Nonempty (ULift.{u + 1} Rh ≃+* henselianLocalRing X x) :=
  ⟨(henselianLocalRing.comparisonIso U Rh).symm.commRingCatIsoToRingEquiv⟩

end

end AlgebraicGeometry.AlgebraicSpace
