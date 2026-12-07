module

public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint.SeparableClosure
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.ResidueGalois
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.RingTheory.Henselian.StrictHenselization.ResidueCoordinate
public import ReasLib.RingTheory.Henselian.StrictHenselization.Presentation.PointedEtale
public import ReasLib.Algebra.Category.CommAlgCat.Over.Etale
public import Mathlib.Algebra.Category.Ring.Colimits

open CategoryTheory Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme.Etale.Small

universe u v

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme

namespace GeometricPoint

variable {S : Scheme.{u}} (s : GeometricPoint S)

/-- The two image conventions use the unique point of the same field spectrum. -/
theorem image_eq_fieldValuedPoint_image : s.image = s.toFieldValuedPoint.image := by
  exact congrArg s.hom (Subsingleton.elim _ _)

/-- The specified embedding κ(s) → κ(s)^sep. -/
def residueSeparableClosureMap : S.residueField s.image →+* s.separableClosure :=
  (algebraMap (S.residueField s.toFieldValuedPoint.image) s.separableClosure).comp
    (S.residueFieldCongr (image_eq_fieldValuedPoint_image s)).hom.hom

/-- The inclusion κ(s)^sep → κ(s̄). -/
def residueSeparableClosureInclusion : s.separableClosure →+* s.K :=
  s.separableClosure.subtype

/-- The two geometric residue embeddings compose to the original point's embedding. -/
@[simp]
theorem residueSeparableClosure_comp :
    s.residueSeparableClosureInclusion.comp s.residueSeparableClosureMap =
      s.toFieldValuedPoint.residueFieldHom.hom.comp
        (S.residueFieldCongr (image_eq_fieldValuedPoint_image s)).hom.hom := rfl

/-- A coordinate on a chosen strict henselization relative to this geometric point.
This specializes the shared coordinate owner and does not choose an identification. -/
abbrev StrictHenselizationCoordinate
    (Rsh : Type v) [CommRing Rsh] [Algebra (S.presheaf.stalk s.image) Rsh]
    [IsStrictHenselizationOf (S.presheaf.stalk s.image) Rsh] :=
  IsStrictHenselizationOf.ResidueField.Coordinate (S := Rsh)
    s.residueSeparableClosureMap

/-- The actual étale stalk at the geometric point. -/
abbrev etaleStructureSheafStalk : RingCat.{u} :=
  ((@Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).presheafFiber :
    (S.Etaleᵒᵖ ⥤ RingCat) ⥤ RingCat).obj (structureSheaf S).obj

/-- Evaluate an étale section germ in the field of the geometric point. -/
def etaleStructureSheafStalkEvaluation : s.etaleStructureSheafStalk →+* s.K :=
  ((@Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).presheafFiberDesc
      (fun U x => RingCat.ofHom
        ((Scheme.ΓSpecIso (.of s.K)).hom.hom.comp x.left.appTop.hom))
      (by
        intro U V f x
        apply RingCat.hom_ext
        apply RingHom.ext
        intro a
        exact congrArg (Scheme.ΓSpecIso (.of s.K)).hom.hom
          (congrArg (fun k => k.hom a) (Scheme.Hom.comp_appTop x.left f.left)).symm)).hom

/-- Evaluation of a section germ is evaluation along the chosen geometric lift. -/
theorem etaleStructureSheafStalkEvaluation_toPresheafFiber (U : S.Etale)
    (x : (@Scheme.pointSmallEtale S s.K inferInstance
      (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).fiber.obj U)
    (a : (structureSheaf S).obj.obj (op U)) :
    s.etaleStructureSheafStalkEvaluation
      (((@Scheme.pointSmallEtale S s.K inferInstance
        (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).toPresheafFiber
          U x (structureSheaf S).obj).hom a) =
      (Scheme.ΓSpecIso (.of s.K)).hom.hom (x.left.appTop.hom a) := by
  have h := (@Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).toPresheafFiber_presheafFiberDesc
      (P := (structureSheaf S).obj)
      (φ := fun U x => RingCat.ofHom
        ((Scheme.ΓSpecIso (.of s.K)).hom.hom.comp x.left.appTop.hom))
      (hφ := by
        intro U V f x
        apply RingCat.hom_ext
        apply RingHom.ext
        intro a
        exact congrArg (Scheme.ΓSpecIso (.of s.K)).hom.hom
          (congrArg (fun k => k.hom a) (Scheme.Hom.comp_appTop x.left f.left)).symm) U x
  exact congrArg (fun k => k.hom a) h

namespace EtaleStalkComparison

open CategoryTheory.Limits

variable {R : Type u} [CommRing R] [Algebra R s.separableClosure]
variable (j : Spec (.of R) ⟶ S) [IsOpenImmersion j]
variable (hpoint : Spec.map (CommRingCat.ofHom
    (s.residueSeparableClosureInclusion.comp (algebraMap R s.separableClosure))) ≫
      j = s.hom)

/-- The point of the affine chart selected by the geometric residue embedding. -/
def chartPoint : Spec (.of R) :=
  letI : IsLocalRing s.K := Field.instIsLocalRing s.K
  (Spec.map (CommRingCat.ofHom
    (s.residueSeparableClosureInclusion.comp (algebraMap R s.separableClosure))))
      (IsLocalRing.closedPoint s.K)

omit [IsOpenImmersion j] in
include hpoint in
/-- The selected chart point lies above the original point. -/
theorem chartPoint_image : j (chartPoint s) = s.image := by
  letI : IsLocalRing s.K := Field.instIsLocalRing s.K
  have h := congrArg (fun f : Spec (.of s.K) ⟶ S =>
    f (IsLocalRing.closedPoint s.K)) hpoint
  exact h.trans (congrArg s.hom (Subsingleton.elim _ _))

/-- The chart ring maps to the local ring by taking germs and transporting
along the open immersion's stalk isomorphism.  The inverse here is Mathlib's
proved open-immersion stalk inverse, independently of any strict-henselization
or comparison existence assertion. -/
def chartLocalMap : R →+* S.presheaf.stalk s.image :=
  ((S.presheaf.stalkCongr (.of_eq (chartPoint_image s j hpoint))).hom.hom).comp
    ((inv (j.stalkMap (chartPoint s))).hom.comp
      (((Spec (.of R)).presheaf.germ ⊤ (chartPoint s) trivial).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom))

/-- The étale scheme associated to a pointed étale algebra in an affine chart. -/
def stage (A : CommAlgCat.Over.Etale.category R s.separableClosure) : S.Etale :=
  letI : Etale (Spec.map (CommRingCat.ofHom (algebraMap R A.obj.left))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr A.property
  (AffineEtale.Spec S).obj
    (AffineEtale.mk (Spec.map (CommRingCat.ofHom (algebraMap R A.obj.left)) ≫ j))

/-- The lift of the original geometric point, using the specified inclusion of κ(s)^sep. -/
def stageLift (A : CommAlgCat.Over.Etale.category R s.separableClosure) :
    Spec (.of s.K) ⟶ (stage s j A).left :=
  Spec.map (CommRingCat.ofHom
    (s.residueSeparableClosureInclusion.comp A.obj.hom.hom.toRingHom))

include hpoint in
/-- The pointed algebra really gives a neighborhood of the original geometric point. -/
theorem stageLift_fac (A : CommAlgCat.Over.Etale.category R s.separableClosure) :
    stageLift s j A ≫ (stage s j A).hom = s.hom := by
  change Spec.map _ ≫ (Spec.map _ ≫ j) = _
  rw [← Category.assoc, ← Spec.map_comp]
  rw [← hpoint]
  apply congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of s.K => Spec.map φ ≫ j)
  ext r
  exact congrArg s.residueSeparableClosureInclusion (A.obj.hom.hom.commutes r)

/-- An element of a pointed étale algebra is sent to its section germ, with the
geometric lift fixed by the residue embedding. -/
def stageMap (A : CommAlgCat.Over.Etale.category R s.separableClosure) :
    A.obj.left →+* s.etaleStructureSheafStalk :=
  ((@Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).toPresheafFiber
      (stage s j A) (Over.homMk (stageLift s j A) (stageLift_fac s j hpoint A))
      (structureSheaf S).obj).hom.comp (Scheme.ΓSpecIso (.of A.obj.left)).inv.hom

/-- Restriction of section germs along a pointed étale algebra map. -/
theorem stageMap_naturality
    {A B : CommAlgCat.Over.Etale.category R s.separableClosure} (f : A ⟶ B) :
    (stageMap s j hpoint B).comp f.hom.left.hom.toRingHom = stageMap s j hpoint A := by
  let g : stage s j B ⟶ stage s j A :=
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom))
      (by
        change Spec.map _ ≫ (Spec.map _ ≫ j) = Spec.map _ ≫ j
        rw [← Category.assoc, ← Spec.map_comp]
        apply congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of B.obj.left => Spec.map φ ≫ j)
        ext r
        exact f.hom.left.hom.commutes r)
  have hlift : stageLift s j B ≫ g.left = stageLift s j A := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact congrArg s.residueSeparableClosureInclusion
      (congrArg (fun k => k.hom a) f.hom.w)
  have hw := (@Scheme.pointSmallEtale S s.K inferInstance
    (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).toPresheafFiber_w
      g (Over.homMk (stageLift s j B) (stageLift_fac s j hpoint B)) (structureSheaf S).obj
  have hx : (@Scheme.pointSmallEtale S s.K inferInstance
      (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).fiber.map g
      (Over.homMk (stageLift s j B) (stageLift_fac s j hpoint B)) =
      Over.homMk (stageLift s j A) (stageLift_fac s j hpoint A) := by
    apply Over.OverMorphism.ext
    exact hlift
  rw [hx] at hw
  have hΓ := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.hom.left.hom.toRingHom)
  apply RingHom.ext
  intro a
  have hh := congrArg (fun k => k.hom a) hΓ
  exact (congrArg
    ((@Scheme.pointSmallEtale S s.K inferInstance
      (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).toPresheafFiber
        (stage s j B) (Over.homMk (stageLift s j B) (stageLift_fac s j hpoint B))
        (structureSheaf S).obj).hom hh).trans
    (congrArg (fun k => k.hom ((Scheme.ΓSpecIso (.of A.obj.left)).inv.hom a)) hw)

/-- The pointed étale ring diagram.  The universe lift allows its colimit to be
constructed directly, without choosing an essentially-small model from a deferred theorem. -/
def diagram : CommAlgCat.Over.Etale.category R s.separableClosure ⥤ RingCat.{u+1} where
  obj A := RingCat.of (ULift.{u+1} A.obj.left)
  map f := RingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp
      (f.hom.left.hom.toRingHom.comp ULift.ringEquiv.toRingHom))

local instance : HasColimitsOfShape
    (CommAlgCat.Over.Etale.category R s.separableClosure) RingCat.{u+1} :=
  HasColimitsOfShape.of_small _ _

/-- The cocone recording the specified residue of each pointed element. -/
def residueCocone : Cocone (diagram (R := R) s) where
  pt := RingCat.of (ULift.{u+1} s.separableClosure)
  ι :=
    { app := fun A => RingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp
          (A.obj.hom.hom.toRingHom.comp ULift.ringEquiv.toRingHom))
      naturality := by
        intro A B f
        apply RingCat.hom_ext
        apply RingHom.ext
        intro a
        exact congrArg ULift.up (congrArg (fun k => k.hom a.down) f.hom.w) }

/-- The residue coordinate on the actual pointed-etale colimit. -/
def residue : ↥(colimit (diagram (R := R) s) : RingCat) →+* s.separableClosure :=
  ULift.ringEquiv.toRingHom.comp (colimit.desc _ (residueCocone (R := R) s)).hom

@[simp]
theorem residue_ι (A : CommAlgCat.Over.Etale.category R s.separableClosure)
    (a : A.obj.left) :
    residue s ((colimit.ι (diagram (R := R) s) A).hom (ULift.up a)) = A.obj.hom.hom a := by
  have h := congrArg (fun k => k.hom (ULift.up a))
    (colimit.ι_desc (residueCocone (R := R) s) A)
  exact congrArg ULift.down h

/-- The cocone of actual section germs. -/
def cocone : Cocone (diagram (R := R) s) where
  pt := RingCat.of (ULift.{u+1} s.etaleStructureSheafStalk)
  ι :=
    { app := fun A => RingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp
          ((stageMap s j hpoint A).comp ULift.ringEquiv.toRingHom))
      naturality := by
        intro A B f
        apply RingCat.hom_ext
        apply RingHom.ext
        intro a
        exact congrArg ULift.up (DFunLike.congr_fun (stageMap_naturality s j hpoint f) a.down) }

/-- The actual pointed-etale colimit-to-stalk map.  Its data comes from the
ring colimit and the section-germ cocone, not from invertibility or abstract existence. -/
def comparison : ↥(colimit (diagram (R := R) s) : RingCat) →+* s.etaleStructureSheafStalk :=
  ULift.ringEquiv.toRingHom.comp (colimit.desc _ (cocone s j hpoint)).hom

/-- Computation on each pointed-etale stage. -/
@[simp]
theorem comparison_ι (A : CommAlgCat.Over.Etale.category R s.separableClosure)
    (a : A.obj.left) :
    comparison s j hpoint ((colimit.ι (diagram (R := R) s) A).hom (ULift.up a)) =
      stageMap s j hpoint A a := by
  have h := congrArg (fun k => k.hom (ULift.up a))
    (colimit.ι_desc (cocone s j hpoint) A)
  exact congrArg ULift.down h

/-- The geometric value of a stage element is its prescribed pointed residue. -/
theorem evaluation_stageMap
    (A : CommAlgCat.Over.Etale.category R s.separableClosure) (a : A.obj.left) :
    s.etaleStructureSheafStalkEvaluation (stageMap s j hpoint A a) =
      s.residueSeparableClosureInclusion (A.obj.hom.hom a) := by
  rw [stageMap, RingHom.comp_apply,
    etaleStructureSheafStalkEvaluation_toPresheafFiber]
  have h : (Scheme.ΓSpecIso (.of A.obj.left)).inv ≫
      (stageLift s j A).appTop ≫ (Scheme.ΓSpecIso (.of s.K)).hom =
      CommRingCat.ofHom (s.residueSeparableClosureInclusion.comp A.obj.hom.hom.toRingHom) := by
    exact (congrArg (fun k => (Scheme.ΓSpecIso (.of A.obj.left)).inv ≫ k)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
        (s.residueSeparableClosureInclusion.comp A.obj.hom.hom.toRingHom)))).trans
          (Iso.inv_hom_id_assoc _ _)
  exact congrArg (fun k => k.hom a) h

/-- The comparison respects the embedding in the field of the geometric point. -/
theorem evaluation_comp_comparison :
    s.etaleStructureSheafStalkEvaluation.comp (comparison s j hpoint) =
      s.residueSeparableClosureInclusion.comp (residue (R := R) s) := by
  have h : RingCat.ofHom
      (ULift.ringEquiv.symm.toRingHom.comp
        (s.etaleStructureSheafStalkEvaluation.comp (comparison s j hpoint))) =
      (RingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp
          (s.residueSeparableClosureInclusion.comp (residue (R := R) s))) :
        (colimit (diagram (R := R) s) : RingCat) ⟶ RingCat.of (ULift.{u+1} s.K)) := by
    apply colimit.hom_ext
    intro A
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨a⟩ := a
    change ULift.up (s.etaleStructureSheafStalkEvaluation
        (comparison s j hpoint ((colimit.ι (diagram (R := R) s) A).hom (ULift.up a)))) =
      ULift.up (s.residueSeparableClosureInclusion
        (residue s ((colimit.ι (diagram (R := R) s) A).hom (ULift.up a))))
    rw [comparison_ι, residue_ι, evaluation_stageMap]
  apply RingHom.ext
  intro a
  exact congrArg ULift.down (congrArg (fun k => k.hom a) h)

/-- 04HX: with the geometric residue embedding fixed, the section-germ comparison
is invertible.  The hypothesis is an actual affine chart containing the given point.
No inverse is extracted from this proposition. -/
@[stacks 04HX "invertibility of the geometric section-germ comparison"]
theorem comparison_bijective : Function.Bijective (comparison s j hpoint) := sorry

/-! The same pointed colimit also maps to a supplied strict henselization.
The chart's residue compatibility is explicit below; no colimit witness or
inverse is selected from a deferred proposition. -/

section StrictHenselization

variable {Rsh : Type u} [CommRing Rsh]
variable [Algebra (S.presheaf.stalk s.image) Rsh]
variable [IsStrictHenselizationOf (S.presheaf.stalk s.image) Rsh]
variable (coordinate : s.StrictHenselizationCoordinate Rsh)
variable (hchart : (s.residueSeparableClosureMap.comp
    (IsLocalRing.residue (S.presheaf.stalk s.image))).comp
      (chartLocalMap s j hpoint) = algebraMap R s.separableClosure)

/-- Restriction of the strict-henselization algebra structure along the actual
chart-to-local-ring map.  This is a named value, not a global instance. -/
abbrev chartAlgebra : Algebra R Rsh :=
  ((algebraMap (S.presheaf.stalk s.image) Rsh).comp
    (chartLocalMap s j hpoint)).toAlgebra

/-- The residue map of a pointed stage, expressed in the supplied coordinate. -/
def strictHenselizationStageResidue
    (A : CommAlgCat.Over.Etale.category R s.separableClosure) :
    letI := chartAlgebra s j hpoint (Rsh := Rsh)
    A.obj.left →ₐ[R] IsLocalRing.ResidueField Rsh := by
  letI := chartAlgebra s j hpoint (Rsh := Rsh)
  exact
    { toRingHom := coordinate.equiv.symm.toRingHom.comp A.obj.hom.hom.toRingHom
      commutes' := fun r => by
        apply coordinate.equiv.injective
        change coordinate.equiv (coordinate.equiv.symm
          (A.obj.hom.hom (algebraMap R A.obj.left r))) = _
        rw [RingEquiv.apply_symm_apply]
        change A.obj.hom.hom (algebraMap R A.obj.left r) =
          coordinate.equiv (IsLocalRing.residue Rsh
            (algebraMap (S.presheaf.stalk s.image) Rsh (chartLocalMap s j hpoint r)))
        have hc := DFunLike.congr_fun coordinate.commutes
          (IsLocalRing.residue (S.presheaf.stalk s.image) (chartLocalMap s j hpoint r))
        rw [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue] at hc
        exact (A.obj.hom.hom.commutes r).trans
          ((DFunLike.congr_fun hchart r).symm.trans hc.symm) }

/-- The actual lift to the supplied strict henselization, constructed by the
proved standard-étale henselian lifting theorem. -/
def strictHenselizationStageMap
    (A : CommAlgCat.Over.Etale.category R s.separableClosure) :
    letI := chartAlgebra s j hpoint (Rsh := Rsh)
    A.obj.left →ₐ[R] Rsh := by
  letI := chartAlgebra s j hpoint (Rsh := Rsh)
  letI : Algebra.Etale R A.obj.left := RingHom.etale_algebraMap.mp A.property
  exact IsStrictHenselizationOf.PointedEtale.etaleResidueLift
    (strictHenselizationStageResidue s j hpoint coordinate hchart A)

/-- Stage lifts have exactly the prescribed pointed residue. -/
theorem strictHenselizationStageMap_residue
    (A : CommAlgCat.Over.Etale.category R s.separableClosure) (a : A.obj.left) :
    coordinate.equiv (IsLocalRing.residue Rsh
      (strictHenselizationStageMap s j hpoint coordinate hchart A a)) =
        A.obj.hom.hom a := by
  letI := chartAlgebra s j hpoint (Rsh := Rsh)
  letI : Algebra.Etale R A.obj.left := RingHom.etale_algebraMap.mp A.property
  rw [strictHenselizationStageMap,
    IsStrictHenselizationOf.PointedEtale.etaleResidueLift_spec]
  exact coordinate.equiv.apply_symm_apply _

/-- Naturality follows from the proved uniqueness of étale residue lifts. -/
theorem strictHenselizationStageMap_naturality
    {A B : CommAlgCat.Over.Etale.category R s.separableClosure} (f : A ⟶ B) :
    letI := chartAlgebra s j hpoint (Rsh := Rsh)
    (strictHenselizationStageMap s j hpoint coordinate hchart B).comp f.hom.left.hom =
      strictHenselizationStageMap s j hpoint coordinate hchart A := by
  letI := chartAlgebra s j hpoint (Rsh := Rsh)
  letI : Algebra.Etale R A.obj.left := RingHom.etale_algebraMap.mp A.property
  apply IsStrictHenselizationOf.PointedEtale.etaleResidueLift_unique
  intro a
  apply coordinate.equiv.injective
  change coordinate.equiv (IsLocalRing.residue Rsh
    (strictHenselizationStageMap s j hpoint coordinate hchart B (f.hom.left.hom a))) = _
  rw [strictHenselizationStageMap_residue, strictHenselizationStageMap_residue]
  exact congrArg (fun k => k.hom a) f.hom.w

/-- The cocone to the coordinate-equipped strict henselization has actual stage
maps and uses no admitted presentation or colimit assertion. -/
def strictHenselizationCocone : Cocone (diagram (R := R) s) :=
  letI := chartAlgebra s j hpoint (Rsh := Rsh)
  { pt := RingCat.of (ULift.{u+1} Rsh)
    ι :=
    { app := fun A => RingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp
          ((strictHenselizationStageMap s j hpoint coordinate hchart A).toRingHom.comp
            ULift.ringEquiv.toRingHom))
      naturality := by
        intro A B f
        apply RingCat.hom_ext
        apply RingHom.ext
        intro a
        exact congrArg ULift.up
          (AlgHom.congr_fun (strictHenselizationStageMap_naturality
            s j hpoint coordinate hchart f) a.down) } }

/-- The other leg of the specified 04HX comparison: the same pointed-etale
colimit maps to the chosen strict henselization using its actual coordinate. -/
def strictHenselizationComparison :
    ↥(colimit (diagram (R := R) s) : RingCat) →+* Rsh :=
  ULift.ringEquiv.toRingHom.comp
    (colimit.desc _ (strictHenselizationCocone s j hpoint coordinate hchart)).hom

/-- Computation of the coordinate-equipped comparison on every stage. -/
@[simp]
theorem strictHenselizationComparison_ι
    (A : CommAlgCat.Over.Etale.category R s.separableClosure) (a : A.obj.left) :
    strictHenselizationComparison s j hpoint coordinate hchart
      ((colimit.ι (diagram (R := R) s) A).hom (ULift.up a)) =
        strictHenselizationStageMap s j hpoint coordinate hchart A a := by
  have h := congrArg (fun k => k.hom (ULift.up a))
    (colimit.ι_desc (strictHenselizationCocone s j hpoint coordinate hchart) A)
  exact congrArg ULift.down h

/-- Both legs of the comparison agree in the field of the geometric point,
with the specified strict-henselization residue coordinate. -/
theorem evaluation_comp_strictHenselizationComparison :
    (s.residueSeparableClosureInclusion.comp
      (coordinate.equiv.toRingHom.comp (IsLocalRing.residue Rsh))).comp
        (strictHenselizationComparison s j hpoint coordinate hchart) =
      s.etaleStructureSheafStalkEvaluation.comp (comparison s j hpoint) := by
  rw [evaluation_comp_comparison]
  have h : RingCat.ofHom
      (ULift.ringEquiv.symm.toRingHom.comp
        ((coordinate.equiv.toRingHom.comp (IsLocalRing.residue Rsh)).comp
          (strictHenselizationComparison s j hpoint coordinate hchart))) =
      (RingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp (residue (R := R) s)) :
        (colimit (diagram (R := R) s) : RingCat) ⟶
          RingCat.of (ULift.{u+1} s.separableClosure)) := by
    apply colimit.hom_ext
    intro A
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨a⟩ := a
    change ULift.up (coordinate.equiv (IsLocalRing.residue Rsh
        (strictHenselizationComparison s j hpoint coordinate hchart
          ((colimit.ι (diagram (R := R) s) A).hom (ULift.up a))))) =
      ULift.up (residue s ((colimit.ι (diagram (R := R) s) A).hom (ULift.up a)))
    rw [strictHenselizationComparison_ι, strictHenselizationStageMap_residue, residue_ι]
  apply RingHom.ext
  intro a
  exact congrArg s.residueSeparableClosureInclusion
    (congrArg ULift.down (congrArg (fun k => k.hom a) h))

end StrictHenselization

end EtaleStalkComparison
end GeometricPoint

/-- Intrinsic existence of a ring isomorphism.  This statement does not specify a
residue coordinate and does not select the canonical comparison of Stacks 04HX;
`GeometricPoint.EtaleStalkComparison.comparison` constructs the section-germ map. -/
theorem strictHenselization_iso_etaleStructureSheafStalk
    (S : Scheme.{u}) (s : GeometricPoint S)
    (Rsh : Type v) [CommRing Rsh]
    [Algebra (S.presheaf.stalk s.image) Rsh]
    [IsStrictHenselizationOf (S.presheaf.stalk s.image) Rsh] :
    Nonempty (Rsh ≃+*
      ((@Scheme.pointSmallEtale S s.K inferInstance
        (@IsSepClosed.of_isAlgClosed s.K inferInstance s.isAlgClosed) s.hom).presheafFiber :
        (S.Etaleᵒᵖ ⥤ RingCat) ⥤ RingCat).obj
        (structureSheaf S).obj) := sorry

end AlgebraicGeometry.Scheme
