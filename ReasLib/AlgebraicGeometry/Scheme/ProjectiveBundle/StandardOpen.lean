module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.QuotientChart
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.OpenRestriction
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Presentation

/-!
# Standard-open coordinates for symmetric projective bundles

A standard-open factorization records an arbitrary affine refinement of a
test scheme, an affine open in the base-changed projective bundle, and
symmetric-algebra coordinates identifying the restricted section with the
augmentation.  The associated conormal morphism is constructed from the
induced map on augmentation ideals.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation.SymmetricOpenCoordinates

open Opposite RelativeProjAffineSectionRing
open RelativeProjAffineSectionRing.SymmetricBaseChange

variable {X T P : Scheme.{u}} {π : P ⟶ X}
variable (E : X.Modules) (f : T ⟶ X) (U : T.Opens)

/-- The affine test model uses sections of the actual pulled-back module. -/
abbrev generators := ((Scheme.Modules.pullback f).obj E).val.obj (op U)

abbrev symmetricRing := _root_.SymmetricAlgebra (T.presheaf.obj (op U)) (generators E f U)

abbrev symmetricGrading := _root_.SymmetricAlgebra.grading
  (T.presheaf.obj (op U)) (generators E f U)

/-- Restrict the actual module to the test open, then use the canonical pullback composition
comparison. No section, quotient splitting or choice of coordinates enters this map. -/
def sectionMap : generators E f U →+
    SectionCoordinates.generators ((Scheme.Modules.pullback (U.ι ≫ f)).obj E) :=
  (((Scheme.Modules.pullbackComp U.ι f).hom.app E).val.app (op ⊤)).hom.toAddMonoidHom.comp
    ((((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app
      ((Scheme.Modules.pullback f).obj E)).val.app (op ⊤)).hom.toAddMonoidHom.comp
        ((((Scheme.Modules.pullback f).obj E).presheaf.map
          (eqToHom (show op U = op (U.ι ''ᵁ ⊤) by simp))).hom))

/-- Restriction carries the scalar ring along the canonical top-open isomorphism. -/
theorem sectionMap_smul (r : T.presheaf.obj (op U)) (x : generators E f U) :
    sectionMap E f U (r • x) = U.topIso.inv.hom r • sectionMap E f U x := sorry

/-- The bundled semilinear map on the actual sections. -/
def generatorMap : ModuleCat.of (T.presheaf.obj (op U)) (generators E f U) ⟶
    (ModuleCat.restrictScalars U.topIso.inv.hom).obj
      (ModuleCat.of (baseRing U.toScheme)
        (SectionCoordinates.generators ((Scheme.Modules.pullback (U.ι ≫ f)).obj E))) :=
  ModuleCat.semilinearMapAddEquiv U.topIso.inv.hom _ _
    { toFun := sectionMap E f U
      map_add' := map_add _
      map_smul' := sectionMap_smul E f U }

/-- The universal symmetric lift of the specified restriction map. -/
def ringMap : symmetricRing E f U →+*
    SectionCoordinates.symmetricRing ((Scheme.Modules.pullback (U.ι ≫ f)).obj E) :=
  ModuleCat.symmetricAlgebra.mapRestrictScalarsRingHom U.topIso.inv.hom (generatorMap E f U)

@[simp]
theorem ringMap_algebraMap (r : T.presheaf.obj (op U)) :
    ringMap E f U (algebraMap _ (symmetricRing E f U) r) =
      algebraMap (baseRing U.toScheme) _ (U.topIso.inv.hom r) := by
  letI : Algebra (T.presheaf.obj (op U))
      (SectionCoordinates.symmetricRing ((Scheme.Modules.pullback (U.ι ≫ f)).obj E)) :=
    Algebra.compHom _ U.topIso.inv.hom
  exact (_root_.SymmetricAlgebra.lift _).commutes r

@[simp]
theorem ringMap_ι (x : generators E f U) :
    ringMap E f U (_root_.SymmetricAlgebra.ι _ _ x) =
      _root_.SymmetricAlgebra.ι _ _ (sectionMap E f U x) := by
  letI : Algebra (T.presheaf.obj (op U))
      (SectionCoordinates.symmetricRing ((Scheme.Modules.pullback (U.ι ≫ f)).obj E)) :=
    Algebra.compHom _ U.topIso.inv.hom
  exact _root_.SymmetricAlgebra.lift_ι_apply _ x

/-- The actual symmetric restriction preserves homogeneous degree. -/
theorem ringMap_mem (n : ℕ) (x : symmetricRing E f U)
    (hx : x ∈ symmetricGrading E f U n) :
    ringMap E f U x ∈
      SectionCoordinates.symmetricGrading ((Scheme.Modules.pullback (U.ι ≫ f)).obj E) n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [ringMap_algebraMap]
    exact (SectionCoordinates.baseToZero _ _).property
  | add x y i hx hy ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | mem_mul m hm i x hx ih =>
    obtain ⟨m, rfl⟩ := hm
    rw [map_mul, ringMap_ι]
    simpa only [Nat.add_comm, Nat.add_one] using
      SetLike.mul_mem_graded (_root_.SymmetricAlgebra.generator_mem_degreeOne
        (sectionMap E f U m)) ih

def gradedMap : symmetricGrading E f U →+*ᵍ
    SectionCoordinates.symmetricGrading ((Scheme.Modules.pullback (U.ι ≫ f)).obj E) where
  toRingHom := ringMap E f U
  map_mem := fun {n x} hx ↦ ringMap_mem E f U n x hx

/-- Restriction to an open and the composition comparison are invertible on these sections. -/
theorem domain_eq_top : projMapDomain (gradedMap E f U) = ⊤ := sorry

/-- The forward comparison is fixed by restriction of coefficients and generators. -/
def comparison : SectionCoordinates.proj ((Scheme.Modules.pullback (U.ι ≫ f)).obj E) ⟶
    Proj (symmetricGrading E f U) :=
  Proj.AssociatedModule.GradedMap.fullMap (gradedMap E f U) (domain_eq_top E f U)

/-- D1: the inverse is unique for the already specified section-restriction comparison. -/
theorem comparison_isIso : IsIso (comparison E f U) := sorry

variable (D : RelativeProjPresentation π)
variable (e : ∀ n : ℕ, SymmetricPower.sheaf X.sheaf E n ≅ D.algebra (n : ℤ))
variable (he : PiecesCompatible E D.algebra e)

/-- The algebra on the affine test scheme is the canonical symmetric algebra sheaf. -/
abbrev testAlgebra := Scheme.ProjectiveBundle.canonicalIntGraded
  ((Scheme.Modules.pullback (U.ι ≫ f)).obj E)

local instance testAlgebra_isCommutative : (testAlgebra E f U).IsCommutative :=
  Scheme.ProjectiveBundle.canonicalIntGraded_isCommutative _

/-- The prescribed affine comparison followed by actual base change of the open inclusion.
The only inverse used here is the unique inverse of the section-restriction comparison. -/
def toPullback (hE : E.IsQuasicoherent) (hU : IsAffineOpen U) (x : X)
    (h : ⊤ ≤ (U.ι ≫ f) ⁻¹ᵁ ((D.affineChart x).baseOpen : X.Opens)) :
    Proj (symmetricGrading E f U) ⟶ pullback π f := by
  letI : IsAffine U.toScheme := hU
  letI := comparison_isIso E f U
  exact inv (comparison E f U) ≫
    Displayed.symmetricComparison (U.ι ≫ f) E D.algebra (testAlgebra E f U)
      e (fun _ ↦ Iso.refl _) (D.affineChart x) he ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ HEq.rfl⟩
      hE h ≫ Displayed.pullbackTestMap f U.ι

/-- Base change of an open inclusion remains an open immersion in the actual fibre product. -/
theorem toPullback_isOpenImmersion (hE : E.IsQuasicoherent) (hU : IsAffineOpen U) (x : X)
    (h : ⊤ ≤ (U.ι ≫ f) ⁻¹ᵁ ((D.affineChart x).baseOpen : X.Opens)) :
    IsOpenImmersion (toPullback E f U D e he hE hU x h) := by
  letI : IsAffine U.toScheme := hU
  letI := comparison_isIso E f U
  letI := Displayed.symmetricComparison_isIso (U.ι ≫ f) E D.algebra (testAlgebra E f U)
    e (fun _ ↦ Iso.refl _) (D.affineChart x) he
    ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ HEq.rfl⟩ hE h
  letI : IsOpenImmersion (Displayed.pullbackTestMap (p := π) f U.ι) := by
    have hmap : Displayed.pullbackTestMap (p := π) f U.ι =
        (pullbackLeftPullbackSndIso π f U.ι).inv ≫ pullback.fst _ _ := by
      apply pullback.hom_ext
      · simp [Displayed.pullbackTestMap, pullback.lift_fst, pullback.lift_snd]
      · simp [Displayed.pullbackTestMap, pullback.lift_fst, pullback.lift_snd]
    rw [hmap]
    infer_instance
  unfold toPullback
  infer_instance

end AlgebraicGeometry.Scheme.Hom.RelativeProjPresentation.SymmetricOpenCoordinates

namespace AlgebraicGeometry.Scheme.ProjectiveBundle.SymmetricPresentation

variable {X P : Scheme.{u}} {ℰ : X.Modules} [ℰ.IsQuasicoherent]
variable {π : P ⟶ X}

/-- The basic open determined by an element in an explicit affine relative-Proj model. -/
def relativeProjBasicOpen (D : Scheme.Hom.AbsoluteProjModel)
    (a : D.ring) : D.proj.Opens :=
  @AlgebraicGeometry.Proj.basicOpen D.grade D.ring D.ring.commRing
    D.gradeSetLike D.gradeAddSubgroupClass D.grading D.grading_inst a

/-- The degree-zero homogeneous-localization ring of an explicit affine relative-Proj model. -/
noncomputable def relativeProjAwayRing (D : Scheme.Hom.AbsoluteProjModel)
    (a : D.ring) : CommRingCat.{u} := by
  -- Local instance justification (defeq pin): expose the stored homogeneous carriers.
  letI : SetLike D.grade D.ring := D.gradeSetLike
  -- Local instance justification (defeq pin): expose the stored additive subgroup structures.
  letI : AddSubgroupClass D.grade D.ring := D.gradeAddSubgroupClass
  -- Local instance justification (defeq pin): expose the stored graded-ring structure.
  letI : GradedRing D.grading := D.grading_inst
  exact CommRingCat.of (HomogeneousLocalization.Away D.grading a)

/-- The canonical spectrum coordinate of a positive-degree basic open in an explicit affine
relative-Proj model. -/
noncomputable def relativeProjBasicOpenIsoSpec (D : Scheme.Hom.AbsoluteProjModel)
    (a : D.ring)
    (ha : a ∈ @SetLike.coe D.grade D.ring D.gradeSetLike (D.grading 1)) :
    (relativeProjBasicOpen D a).toScheme ≅ Spec (relativeProjAwayRing D a) := by
  -- Local instance justification (defeq pin): expose the stored homogeneous carriers.
  letI : SetLike D.grade D.ring := D.gradeSetLike
  -- Local instance justification (defeq pin): expose the stored additive subgroup structures.
  letI : AddSubgroupClass D.grade D.ring := D.gradeAddSubgroupClass
  -- Local instance justification (defeq pin): expose the stored graded-ring structure.
  letI : GradedRing D.grading := D.grading_inst
  exact AlgebraicGeometry.Proj.basicOpenIsoSpec D.grading a ha (by omega)

/-- The ring of ambient functions pulled back to an open in the source of a projective-bundle
section. -/
abbrev ambientSectionRing {T : Scheme.{u}} {f : T ⟶ X} (σ : Lift π f) (U : T.Opens) :=
  ((TopCat.Sheaf.pullback CommRingCat.{u} σ.baseChangeSection.toShHom.hom.base).obj
    (pullback π f).sheaf).obj.obj (op U)

/-- The inverse-image structure-sheaf map of a projective-bundle section. -/
abbrev sectionStructureMap {T : Scheme.{u}} {f : T ⟶ X} (σ : Lift π f) :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm σ.baseChangeSection.toShHom

/-- The symmetric coordinates of the supplied presentation preserve its graded algebra. -/
theorem symmetricPieces_compatible (S : SymmetricPresentation π ℰ) :
    Scheme.RelativeProjAffineSectionRing.SymmetricBaseChange.PiecesCompatible
      ℰ S.relativeProj.algebra S.symmetricPieceIso :=
  ⟨S.symmetricUnit_compatible, S.symmetricMul_compatible⟩

namespace StandardOpenCoordinates

variable (S : SymmetricPresentation π ℰ) {T : Scheme.{u}} (f : T ⟶ X) (U : T.Opens)
variable (C : AlgebraicGeometry.Proj.SymmetricQuotientChart
  (T.presheaf.obj (op U)) (((Scheme.Modules.pullback f).obj ℰ).val.obj (op U)))

/-- The genuine basic open of `Proj(Sym Γ(U, f*E))` at the chosen quotient generator. -/
def basicOpen : (Proj (SymmetricAlgebra.grading (T.presheaf.obj (op U))
    (((Scheme.Modules.pullback f).obj ℰ).val.obj (op U)))).Opens :=
  Proj.basicOpen _ C.denominator

/-- The standard spectrum coordinate of the homogeneous localization, with no free iso. -/
def basicOpenIsoSpec : (basicOpen f U C).toScheme ≅ Spec (CommRingCat.of C.away) :=
  Proj.basicOpenIsoSpec _ C.denominator (C.denominatorAt_mem_degreeOne C.generatorLift)
    (by omega)

/-- The map of the actual basic open into the actual base-changed projective bundle. -/
def ambientMap (hU : IsAffineOpen U) (x : X)
    (h : ⊤ ≤ (U.ι ≫ f) ⁻¹ᵁ ((S.relativeProj.affineChart x).baseOpen : X.Opens)) :
    (basicOpen f U C).toScheme ⟶ pullback π f :=
  (basicOpen f U C).ι ≫
    Scheme.Hom.RelativeProjPresentation.SymmetricOpenCoordinates.toPullback
      ℰ f U S.relativeProj S.symmetricPieceIso S.symmetricPieces_compatible
      (inferInstance : ℰ.IsQuasicoherent) hU x h

instance ambientMap_isOpenImmersion (hU : IsAffineOpen U) (x : X)
    (h : ⊤ ≤ (U.ι ≫ f) ⁻¹ᵁ ((S.relativeProj.affineChart x).baseOpen : X.Opens)) :
    IsOpenImmersion (ambientMap S f U C hU x h) := by
  letI := Scheme.Hom.RelativeProjPresentation.SymmetricOpenCoordinates.toPullback_isOpenImmersion
    ℰ f U S.relativeProj S.symmetricPieceIso S.symmetricPieces_compatible
    (inferInstance : ℰ.IsQuasicoherent) hU x h
  unfold ambientMap
  infer_instance

/-- The ambient open is the image of the prescribed base-changed basic-open map. -/
def ambientOpen (hU : IsAffineOpen U) (x : X)
    (h : ⊤ ≤ (U.ι ≫ f) ⁻¹ᵁ ((S.relativeProj.affineChart x).baseOpen : X.Opens)) :
    (pullback π f).Opens := (ambientMap S f U C hU x h).opensRange

/-- The target coordinate is fixed by the actual standard-open equivalence: kernel
coordinates are sent to `k/s`, then along the specified base-change comparison. -/
def targetCoordinate (hU : IsAffineOpen U) (x : X)
    (h : ⊤ ≤ (U.ι ≫ f) ⁻¹ᵁ ((S.relativeProj.affineChart x).baseOpen : X.Opens)) :
    Spec (CommRingCat.of (SymmetricAlgebra (T.presheaf.obj (op U))
      (LinearMap.ker C.quotient))) ≅ (ambientOpen S f U C hU x h).toScheme :=
  (Scheme.Spec.mapIso
    (C.standardOpenEquiv C.generatorLift C.generatorLift_spec).toRingEquiv.toCommRingCatIso.op) ≪≫
    (basicOpenIsoSpec f U C).symm ≪≫ (ambientMap S f U C hU x h).isoOpensRange

/-- The source coordinate uses the canonical affinization of the affine test open. -/
def sourceCoordinate (hU : IsAffineOpen U) :
    Spec (CommRingCat.of
      (SymmetricAlgebra (T.presheaf.obj (op U)) (LinearMap.ker C.quotient) ⧸
        SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
          (LinearMap.ker C.quotient))) ≅ U.toScheme :=
  (Scheme.Spec.mapIso
    (SymmetricAlgebra.augmentationQuotientEquiv
      (T.presheaf.obj (op U)) (LinearMap.ker C.quotient)).toCommRingCatIso.op).symm ≪≫
    hU.isoSpec.symm

end StandardOpenCoordinates

/-- An affine test open refining a presentation chart, with the section's factorization
through its prescribed base-changed symmetric standard open. The ambient open and all
coordinates are derived, rather than supplied as arbitrary isomorphisms. -/
structure StandardOpenFactorization (S : SymmetricPresentation π ℰ)
    {T : Scheme.{u}} (f : T ⟶ X) (σ : Lift π f) (U : T.Opens)
    (C : AlgebraicGeometry.Proj.SymmetricQuotientChart
      (T.presheaf.obj (op U)) (((Scheme.Modules.pullback f).obj ℰ).val.obj (op U))) where
  baseIsAffine : IsAffineOpen U
  relativeProjPoint : X
  lands : ⊤ ≤ (U.ι ≫ f) ⁻¹ᵁ
    ((S.relativeProj.affineChart relativeProjPoint).baseOpen : X.Opens)
  restrictedSection : U.toScheme ⟶
    (StandardOpenCoordinates.ambientOpen S f U C baseIsAffine relativeProjPoint lands).toScheme
  restrictedSection_comm : restrictedSection ≫
      (StandardOpenCoordinates.ambientOpen S f U C baseIsAffine relativeProjPoint lands).ι =
    U.ι ≫ σ.baseChangeSection
  coordinateSquare :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
          (LinearMap.ker C.quotient)))) ≫
      (StandardOpenCoordinates.targetCoordinate S f U C baseIsAffine relativeProjPoint lands).hom =
    (StandardOpenCoordinates.sourceCoordinate f U C baseIsAffine).hom ≫ restrictedSection

namespace StandardOpenFactorization

variable {S : SymmetricPresentation π ℰ} {T : Scheme.{u}} {f : T ⟶ X}
variable {σ : Lift π f} {U : T.Opens}
variable {C : AlgebraicGeometry.Proj.SymmetricQuotientChart
  (T.presheaf.obj (op U)) (((Scheme.Modules.pullback f).obj ℰ).val.obj (op U))}

/-- The internal constructor uses the prescribed base-change coordinates. -/
abbrev ofCoordinates := @StandardOpenFactorization.mk

/-- The genuine ambient open, in the actual fibre product over the test scheme. -/
def ambientOpen (F : StandardOpenFactorization S f σ U C) : (pullback π f).Opens :=
  StandardOpenCoordinates.ambientOpen S f U C F.baseIsAffine F.relativeProjPoint F.lands

def baseCoordinate (F : StandardOpenFactorization S f σ U C) :
    Spec (CommRingCat.of (T.presheaf.obj (op U))) ≅ U.toScheme := F.baseIsAffine.isoSpec.symm

/-- The standard open in the symmetric algebra of the actual test-open sections. -/
def relativeProjOpen (_F : StandardOpenFactorization S f σ U C) :=
  StandardOpenCoordinates.basicOpen f U C

def relativeProjOpenIsoSpec (_F : StandardOpenFactorization S f σ U C) :=
  StandardOpenCoordinates.basicOpenIsoSpec f U C

/-- The canonical algebra equivalence sends a kernel generator to the actual `k/s`. -/
def standardOpenAlgebraEquiv (_F : StandardOpenFactorization S f σ U C) :=
  (C.standardOpenEquiv C.generatorLift C.generatorLift_spec).symm

@[simp]
theorem standardOpenAlgebraEquiv_ι (F : StandardOpenFactorization S f σ U C)
    (k : LinearMap.ker C.quotient) :
    F.standardOpenAlgebraEquiv (SymmetricAlgebra.ι _ _ k) =
      C.symmetricQuotientFraction k :=
  C.standardOpenInv_ι C.generatorLift k

def targetCoordinate (F : StandardOpenFactorization S f σ U C) :
    Spec (CommRingCat.of
      (SymmetricAlgebra (T.presheaf.obj (op U)) (LinearMap.ker C.quotient))) ≅
      F.ambientOpen.toScheme :=
  StandardOpenCoordinates.targetCoordinate S f U C F.baseIsAffine F.relativeProjPoint F.lands

def sourceCoordinate (F : StandardOpenFactorization S f σ U C) :=
  StandardOpenCoordinates.sourceCoordinate f U C F.baseIsAffine

/-- The closed immersion defined by symmetric-algebra augmentation. -/
def augmentationMorphism (_ : StandardOpenFactorization S f σ U C) :
    Spec (CommRingCat.of
      (SymmetricAlgebra (T.presheaf.obj (op U)) (LinearMap.ker C.quotient) ⧸
        SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
          (LinearMap.ker C.quotient))) ⟶
      Spec (CommRingCat.of
        (SymmetricAlgebra (T.presheaf.obj (op U)) (LinearMap.ker C.quotient))) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
    (SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
      (LinearMap.ker C.quotient))))

/-- The source coordinate is fixed by the augmentation quotient and canonical affinization. -/
theorem sourceCoordinate_eq_augmentation (F : StandardOpenFactorization S f σ U C) :
    F.sourceCoordinate =
      (Scheme.Spec.mapIso
        (SymmetricAlgebra.augmentationQuotientEquiv
          (T.presheaf.obj (op U)) (LinearMap.ker C.quotient)).toCommRingCatIso.op).symm ≪≫
        F.baseCoordinate := rfl

/-- The prescribed source and target coordinates identify the section with augmentation. -/
theorem sectionAugmentation_comm (F : StandardOpenFactorization S f σ U C) :
    F.augmentationMorphism ≫ F.targetCoordinate.hom =
      F.sourceCoordinate.hom ≫ F.restrictedSection := F.coordinateSquare

/-- The restricted-section square in the standard-open coordinates is cartesian. -/
theorem restrictedSection_pullback (F : StandardOpenFactorization S f σ U C) :
    IsPullback F.sourceCoordinate.hom F.augmentationMorphism
      F.restrictedSection F.targetCoordinate.hom := sorry

/-- The source open lies in the inverse image of the ambient chart. -/
theorem source_le_preimage (F : StandardOpenFactorization S f σ U C) :
    U ≤ σ.baseChangeSection ⁻¹ᵁ F.ambientOpen := by
  intro x hx
  change (U.ι ≫ σ.baseChangeSection) ⟨x, hx⟩ ∈ F.ambientOpen
  rw [← F.restrictedSection_comm]
  exact (F.restrictedSection ⟨x, hx⟩).property

/-- Restrict a function on the affine ambient chart to its germ along the section.
This is a ring map, not an equivalence: even over a point the target can be a local ring. -/
noncomputable def ambientSectionsMap (F : StandardOpenFactorization S f σ U C) :
    SymmetricAlgebra (T.presheaf.obj (op U)) (LinearMap.ker C.quotient) →+*
      ambientSectionRing σ U :=
  ((Scheme.ΓSpecIso (CommRingCat.of
      (SymmetricAlgebra (T.presheaf.obj (op U)) (LinearMap.ker C.quotient)))).inv ≫
    F.targetCoordinate.inv.appTop ≫ F.ambientOpen.topIso.hom ≫
    (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u}
      σ.baseChangeSection.toShHom.hom.base).unit.app
        (pullback π f).sheaf).hom.app (op F.ambientOpen)) ≫
    ((TopCat.Sheaf.pullback CommRingCat.{u} σ.baseChangeSection.toShHom.hom.base).obj
      (pullback π f).sheaf).obj.map (homOfLE F.source_le_preimage).op).hom

/-- The germ of an ambient coordinate pulls back along the section by augmentation. -/
theorem ambientSections_comm (F : StandardOpenFactorization S f σ U C) (x) :
    ((sectionStructureMap σ).hom.app (op U)).hom (F.ambientSectionsMap x) =
      SymmetricAlgebra.algebraMapInv x := sorry

/-- The augmentation ideal maps to the sectionwise conormal ideal through the actual ambient
coordinate ring map. -/
def coordinateIdealMap (F : StandardOpenFactorization S f σ U C) :
    SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
        (LinearMap.ker C.quotient) →+
      conormalIdeal (sectionStructureMap σ) (op U) where
  toFun x :=
    ⟨F.ambientSectionsMap x.1, by
      change ((sectionStructureMap σ).hom.app (op U)).hom
          (F.ambientSectionsMap x.1) = 0
      rw [F.ambientSections_comm]
      exact x.2⟩
  map_zero' := by
    apply Subtype.ext
    exact F.ambientSectionsMap.map_zero
  map_add' x y := by
    apply Subtype.ext
    exact F.ambientSectionsMap.map_add x.1 y.1

/-- The additive generator map from the augmentation ideal to local conormal sections. -/
noncomputable def conormalGenerator (F : StandardOpenFactorization S f σ U C) :
    SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
        (LinearMap.ker C.quotient) →+
      (Scheme.Hom.conormalSheaf σ.baseChangeSection).val.obj (op U) :=
  ((conormalSourcePresheafUnit (sectionStructureMap σ)).app (op U)).hom.toAddMonoidHom.comp
    ((conormalIdeal (sectionStructureMap σ) (op U)).toCotangent.toAddMonoidHom.comp
      F.coordinateIdealMap)

set_option maxHeartbeats 1000000 in
/-- The additive augmentation-cotangent map underlying the standard-open conormal comparison. -/
noncomputable def conormalTransportAdd (F : StandardOpenFactorization S f σ U C) :
    (SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
      (LinearMap.ker C.quotient)).Cotangent →+
      (Scheme.Hom.conormalSheaf σ.baseChangeSection).val.obj (op U) :=
  (Ideal.Cotangent.lift
    { toFun := F.conormalGenerator
      map_add' := F.conormalGenerator.map_add
      map_smul' := fun n x => F.conormalGenerator.map_zsmul n x }
    (fun x y => by
      change F.conormalGenerator (x * y) = 0
      change ((conormalSourcePresheafUnit (sectionStructureMap σ)).app
          (op U)).hom ((conormalIdeal (sectionStructureMap σ) (op U)).toCotangent
            (F.coordinateIdealMap (x * y))) = 0
      rw [← map_zero ((conormalSourcePresheafUnit (sectionStructureMap σ)).app
        (op U)).hom]
      apply congrArg ((conormalSourcePresheafUnit (sectionStructureMap σ)).app
        (op U)).hom
      apply ((conormalIdeal (sectionStructureMap σ) (op U)).toCotangent_eq_zero _).2
      change F.ambientSectionsMap (x.1 * y.1) ∈
        conormalIdeal (sectionStructureMap σ) (op U) ^ 2
      rw [pow_two, map_mul]
      exact Ideal.mul_mem_mul
        (F.coordinateIdealMap x).2 (F.coordinateIdealMap y).2)).toAddMonoidHom

/-- The additive standard-open conormal comparison is linear over the source-open section ring. -/
theorem conormalTransport_naturality (F : StandardOpenFactorization S f σ U C)
    (r : T.presheaf.obj (op U))
    (x : (SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
      (LinearMap.ker C.quotient)).Cotangent) :
    F.conormalTransportAdd (r • x) = r • F.conormalTransportAdd x := sorry

/-- The conormal comparison derived from the augmentation coordinate of a standard-open
factorization. -/
noncomputable def conormalTransport (F : StandardOpenFactorization S f σ U C) :
    ModuleCat.of (T.presheaf.obj (op U))
        (SymmetricAlgebra.augmentationIdeal (T.presheaf.obj (op U))
          (LinearMap.ker C.quotient)).Cotangent ⟶
      (Scheme.Hom.conormalSheaf σ.baseChangeSection).val.obj (op U) :=
  ModuleCat.ofHom
    { toFun := F.conormalTransportAdd
      map_add' := F.conormalTransportAdd.map_add
      map_smul' := F.conormalTransport_naturality }

/-- The standard-open conormal comparison is an isomorphism. -/
theorem conormalTransport_isIso (F : StandardOpenFactorization S f σ U C) :
    IsIso F.conormalTransport := sorry

/-- The factorization uses the prescribed symmetric basic-open coordinates and the actual
section square. In particular no augmentation-preserving coordinate twist is allowed. -/
theorem spec (F : StandardOpenFactorization S f σ U C) :
    (∀ k : LinearMap.ker C.quotient,
      F.standardOpenAlgebraEquiv (SymmetricAlgebra.ι _ _ k) =
        C.symmetricQuotientFraction k) ∧
      F.augmentationMorphism ≫ F.targetCoordinate.hom =
        F.sourceCoordinate.hom ≫ F.restrictedSection ∧
      (∀ x,
        ((sectionStructureMap σ).hom.app (op U)).hom (F.ambientSectionsMap x) =
          SymmetricAlgebra.algebraMapInv x) ∧
      F.restrictedSection ≫ F.ambientOpen.ι = U.ι ≫ σ.baseChangeSection :=
  ⟨F.standardOpenAlgebraEquiv_ι, F.sectionAugmentation_comm,
    F.ambientSections_comm, F.restrictedSection_comm⟩

end StandardOpenFactorization

end AlgebraicGeometry.Scheme.ProjectiveBundle.SymmetricPresentation
