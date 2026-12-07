module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.NaiveCotangent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.SquareZeroRealization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.Free
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Sheafification.CommRing
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open CategoryTheory.Sheaf
open SheafOfModules.RingedSite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Hom.GeometricNL
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- The canonical free-algebra sheaf on the small étale site. -/
abbrev polynomialSheaf := FreeAlgebra.Presentation.underlying
  (commInverseImageStructureSheaf f) (Under.mk (commInverseImageStructureSheafMap f))

/-- Evaluate a polynomial in local sections at the universal sheaf generators.
This is the actual map from the geometric presentation to the ringed-topos presentation. -/
def polynomialComparison (U : (smallEtaleSite X)ᵒᵖ) :
    MvPolynomial ((commStructureSheaf X).obj.obj U)
      ((commInverseImageStructureSheaf f).obj.obj U) →+* (polynomialSheaf f).obj.obj U :=
  MvPolynomial.eval₂Hom
    ((FreeAlgebra.Presentation.base (commInverseImageStructureSheaf f)
      (Under.mk (commInverseImageStructureSheafMap f))).hom.app U).hom
    (fun x ↦ (FreeAlgebra.Presentation.generator (commInverseImageStructureSheaf f)
      (Under.mk (commInverseImageStructureSheafMap f))).hom.app U x)

/-- The polynomial comparison sends constants to the coefficient algebra map. -/
@[simp] theorem polynomialComparison_C (U : (smallEtaleSite X)ᵒᵖ)
    (a : (commInverseImageStructureSheaf f).obj.obj U) :
    polynomialComparison f U (MvPolynomial.C a) =
      ((FreeAlgebra.Presentation.base (commInverseImageStructureSheaf f)
        (Under.mk (commInverseImageStructureSheafMap f))).hom.app U).hom a := by
  simp [polynomialComparison]

/-- The polynomial comparison sends variables to the canonical sheaf generators. -/
@[simp] theorem polynomialComparison_X (U : (smallEtaleSite X)ᵒᵖ)
    (x : (commStructureSheaf X).obj.obj U) :
    polynomialComparison f U (MvPolynomial.X x) =
      (FreeAlgebra.Presentation.generator (commInverseImageStructureSheaf f)
        (Under.mk (commInverseImageStructureSheafMap f))).hom.app U x := by
  simp [polynomialComparison]

/-- Evaluation in O_X agrees with the original polynomial presentation. -/
theorem polynomialComparison_evaluation (U : (smallEtaleSite X)ᵒᵖ) :
    (((FreeAlgebra.Presentation.map (commInverseImageStructureSheaf f)
      (Under.mk (commInverseImageStructureSheafMap f))).hom.app U).hom).comp
        (polynomialComparison f U) =
      MvPolynomial.eval₂Hom ((commInverseImageStructureSheafMap f).hom.app U).hom id := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, polynomialComparison_C]
    have h := congrArg (fun q => (q.hom.app U).hom a)
      (FreeAlgebra.evaluation_base (Under.mk (commInverseImageStructureSheafMap f))
        (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))) (𝟙 _))
    exact h.trans (MvPolynomial.eval₂Hom_C _ id a).symm
  · intro x
    simp only [RingHom.comp_apply, polynomialComparison_X]
    have h := congrArg (fun q => q.hom.app U x)
      (FreeAlgebra.evaluation_generator (Under.mk (commInverseImageStructureSheafMap f))
        (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))) (𝟙 _))
    exact h.trans (MvPolynomial.eval₂Hom_X' _ id x).symm

end AlgebraicGeometry.AlgebraicSpace.Hom.GeometricNL

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom CategoryTheory.Sheaf
open SheafOfModules.RingedSite Algebra Algebra.Extension
open scoped TensorProduct ZeroObject
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace AlgebraicGeometry.AlgebraicSpace.Hom.GeometricNL
variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)

/-- The coefficient map of the canonical free-algebra sheaf presentation. -/
abbrev sheafBase := FreeAlgebra.Presentation.base (commInverseImageStructureSheaf f)
  (Under.mk (commInverseImageStructureSheafMap f))
/-- The evaluation map of the canonical free-algebra sheaf presentation. -/
abbrev sheafEvaluation := FreeAlgebra.Presentation.map (commInverseImageStructureSheaf f)
  (Under.mk (commInverseImageStructureSheafMap f))

/-- Polynomial comparison commutes with restriction on the small étale site. -/
theorem polynomialComparison_naturality
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    ((polynomialSheaf f).obj.map i).hom.comp (polynomialComparison f U) =
      (polynomialComparison f V).comp (presentationRingHom f i) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa [presentationRingHom] using
      (CategoryTheory.congr_fun
        ((FreeAlgebra.Presentation.base (commInverseImageStructureSheaf f)
          (Under.mk (commInverseImageStructureSheafMap f))).hom.naturality i) a).symm
  · intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, polynomialComparison_X]
    have hx : presentationRingHom f i (MvPolynomial.X x) =
        MvPolynomial.X ((commStructureSheaf X).obj.map i x) := by
      simp [presentationRingHom]
    rw [hx, polynomialComparison_X]
    exact (RelativeDifferentials.Free.ringAssignment_naturality
      (polynomialSheaf f)
      (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))
      (FreeAlgebra.Presentation.generator (commInverseImageStructureSheaf f)
        (Under.mk (commInverseImageStructureSheafMap f))).hom i x).symm


/-- The polynomial comparison sends the geometric presentation kernel to the sheaf kernel. -/
theorem kernelComparison_mem (U : (smallEtaleSite X)ᵒᵖ) :
    -- Local instance justification (noncanonical choice): use the coefficient algebra specified by this morphism f and site object U.
    letI := inverseImageAlgebra f U
    (presentation f U).ker ≤
      (conormalIdeal (sheafEvaluation f) U).comap (polynomialComparison f U) := by
  letI := inverseImageAlgebra f U
  intro p hp
  change (sheafEvaluation f).hom.app U (polynomialComparison f U p) = 0
  exact (RingHom.congr_fun (polynomialComparison_evaluation f U) p).trans hp

set_option backward.isDefEq.respectTransparency false in
/-- The actual map on conormal classes induced by the polynomial comparison and
by the unit of conormal sheafification and scalar extension. -/
def conormalComponent (U : (smallEtaleSite X)ᵒᵖ) :
    cotangentObj f U ⟶ (conormalSource.{u + 1, u, u} (sheafEvaluation f)).val.obj U :=
  -- Local instance justification (noncanonical choice): use the coefficient algebra specified by this morphism f and site object U.
  letI := inverseImageAlgebra f U
  -- Local instance justification (noncanonical choice): scalar restriction is along the explicit polynomialComparison, not an ambient algebra instance.
  letI : Algebra (MvPolynomial ((commStructureSheaf X).obj.obj U)
      ((commInverseImageStructureSheaf f).obj.obj U)) ((polynomialSheaf f).obj.obj U) :=
    (polynomialComparison f U).toAlgebra
  let q := (conormalSourcePresheafUnit.{u + 1, u, u} (sheafEvaluation f)).app U
  let k := Ideal.mapCotangent (presentation f U).ker (conormalIdeal (sheafEvaluation f) U)
    (Algebra.ofId _ _) (kernelComparison_mem f U)
  ModuleCat.ofHom (X := cotangentObj f U)
    (Y := (conormalSource.{u + 1, u, u} (sheafEvaluation f)).val.obj U)
    { toFun := fun x ↦ q (k (Cotangent.val x))
      map_add' := by
        intro x y
        exact (congrArg (fun z ↦ q z) (k.map_add x.val y.val)).trans
          (q.hom.map_add (k x.val) (k y.val))
      map_smul' := by
        intro r x
        let N : ModuleCat ((commStructureSheaf X).obj.obj U) :=
          (conormalSource.{u + 1, u, u} (sheafEvaluation f)).val.obj U
        let q' : (conormalIdeal (sheafEvaluation f) U).Cotangent → N := fun z ↦ q z
        change q' (k (Cotangent.val (r • x))) = r • q' (k x.val)
        rw [Cotangent.val_smul, k.map_smul]
        change q' (polynomialComparison f U ((presentation f U).toExtension.σ r) • k x.val) = _
        have h := q.hom.map_smul
          (polynomialComparison f U ((presentation f U).toExtension.σ r)) (k x.val)
        change q' (polynomialComparison f U ((presentation f U).toExtension.σ r) • k x.val) =
          (sheafEvaluation f).hom.app U
            (polynomialComparison f U ((presentation f U).toExtension.σ r)) • q' (k x.val) at h
        exact h.trans (congrArg (fun b : (commStructureSheaf X).obj.obj U ↦ b • q' (k x.val))
          ((RingHom.congr_fun (polynomialComparison_evaluation f U)
            ((presentation f U).toExtension.σ r)).trans
              ((presentation f U).toExtension.algebraMap_σ r))) }

/-- The specified component sends a kernel class to the class of its polynomial image. -/
@[simp] theorem conormalComponent_mk (U : (smallEtaleSite X)ᵒᵖ) :
    letI := inverseImageAlgebra f U
    ∀ p : (presentation f U).ker,
      conormalComponent f U (Cotangent.mk p) =
        (conormalSourcePresheafUnit.{u + 1, u, u} (sheafEvaluation f)).app U
          ((conormalIdeal (sheafEvaluation f) U).toCotangent
            ⟨polynomialComparison f U p.1, kernelComparison_mem f U p.2⟩) := by
  letI := inverseImageAlgebra f U
  intro p
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The conormal components assemble into a morphism of module presheaves. -/
def conormalPresheafComparison :
    cotangentPresheaf f ⟶ (conormalSource.{u + 1, u, u} (sheafEvaluation f)).val where
  app := conormalComponent f
  naturality := by
    intro U V i
    letI := inverseImageAlgebra f U
    letI := inverseImageAlgebra f V
    ext x
    obtain ⟨p, rfl⟩ := Cotangent.mk_surjective (P := (presentation f U).toExtension) x
    have h := PresheafOfModules.naturality_apply
      (conormalSourcePresheafUnit.{u + 1, u, u} (sheafEvaluation f)) i
      ((conormalIdeal (sheafEvaluation f) U).toCotangent
        ⟨polynomialComparison f U p.1, kernelComparison_mem f U p.2⟩)
    change (conormalSourcePresheafUnit.{u + 1, u, u} (sheafEvaluation f)).app V
      ((conormalIdeal (sheafEvaluation f) V).toCotangent
        ⟨(polynomialSheaf f).obj.map i (polynomialComparison f U p.1), _⟩) = _ at h
    change (conormalSourcePresheafUnit.{u + 1, u, u} (sheafEvaluation f)).app V
      ((conormalIdeal (sheafEvaluation f) V).toCotangent
        ⟨polynomialComparison f V (presentationRingHom f i p.1), _⟩) = _
    refine Eq.trans ?_ h
    congr 2
    apply Subtype.ext
    exact (RingHom.congr_fun (polynomialComparison_naturality f i) p.1).symm

/-- The sheafified geometric conormal comparison. -/
def conormalComparison : cotangentSheaf f ⟶ conormalSource.{u + 1, u, u} (sheafEvaluation f) :=
  (PresheafOfModules.sheafificationHomEquiv.{u} (𝟙 (structureSheaf X).obj)).symm
    (conormalPresheafComparison f)

/-- The sheaf comparison carries the class of `p` to the class of the specified
polynomial comparison of `p`, including the scalar-extension unit. -/
theorem conormalComparison_unit_mk (U : (smallEtaleSite X)ᵒᵖ) :
    letI := inverseImageAlgebra f U
    ∀ p : (presentation f U).ker,
      (conormalComparison f).val.app U
        (((PresheafOfModules.sheafificationAdjunction.{u}
          (𝟙 (structureSheaf X).obj)).unit.app (cotangentPresheaf f)).app U
            (Cotangent.mk p)) =
        (conormalSourcePresheafUnit.{u + 1, u, u} (sheafEvaluation f)).app U
          ((conormalIdeal (sheafEvaluation f) U).toCotangent
            ⟨polynomialComparison f U p.1, kernelComparison_mem f U p.2⟩) := by
  letI := inverseImageAlgebra f U
  intro p
  have h := (PresheafOfModules.sheafificationHomEquiv.{u}
    (𝟙 (structureSheaf X).obj)).apply_symm_apply (conormalPresheafComparison f)
  exact (congrArg (fun k ↦ k.app U (Cotangent.mk p)) h).trans
    (conormalComponent_mk f U p)

section ConormalIso

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance : HasWeakSheafify (smallEtaleTopology X) AddCommGrpCat.{u} :=
  smallEtaleTopology_hasWeakSheafify_addCommGrp X
local instance : (smallEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  smallEtaleTopology_wEqualsLocallyBijective X

/-- The ordinary polynomial presentation, before passing to sheaves. -/
abbrev polynomialPresheaf := FreeAlgebra.polynomialPresheaf (commInverseImageStructureSheaf f)
  (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))

/-- The ordinary objectwise polynomial evaluation. -/
abbrev polynomialAugmentation := FreeAlgebra.Presentation.polynomialEvaluation
  (commInverseImageStructureSheaf f) (Under.mk (commInverseImageStructureSheafMap f))

/-- The designated polynomial-to-free-sheaf unit, as a presheaf morphism. -/
abbrev polynomialUnit := FreeAlgebra.polynomialUnit (commInverseImageStructureSheaf f)
  (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))

/-- The original polynomial formula is the component of the designated unit. -/
theorem polynomialComparison_eq_polynomialUnit (U : (smallEtaleSite X)ᵒᵖ) :
    polynomialComparison f U = ((polynomialUnit f).app U).hom := rfl

/-- Both polynomial presentations evaluate to the same section of `O_X`. -/
theorem polynomialSquare : CommSq (polynomialUnit f) (polynomialAugmentation f)
    (sheafEvaluation f).hom (𝟙 (commStructureSheaf X).obj) :=
  ⟨by
    simpa using (FreeAlgebra.Presentation.polynomialUnit_evaluation
      (commInverseImageStructureSheaf f) (Under.mk (commInverseImageStructureSheafMap f)))⟩

private abbrev polynomialRingUnit :=
  Functor.whiskerRight (polynomialUnit f) (forget₂ CommRingCat.{u} RingCat.{u})

private theorem polynomialRingUnit_locallyInjective :
    Presheaf.IsLocallyInjective (smallEtaleTopology X) (polynomialRingUnit f) := by
  infer_instance

private theorem polynomialRingUnit_locallySurjective :
    Presheaf.IsLocallySurjective (smallEtaleTopology X) (polynomialRingUnit f) := by
  infer_instance

attribute [local instance] polynomialRingUnit_locallyInjective polynomialRingUnit_locallySurjective

private theorem polynomialTarget_locallyInjective :
    Presheaf.IsLocallyInjective (smallEtaleTopology X) (𝟙 (commStructureSheaf X).obj) :=
  Presheaf.isLocallyInjective_of_injective (smallEtaleTopology X) _
    (fun _ _ _ h ↦ h)

attribute [local instance] polynomialTarget_locallyInjective

private abbrev rawConormal :=
  PresheafOfModules.KernelCotangent.presheaf (polynomialAugmentation f)

private abbrev rawConormalSheaf :=
  (PresheafOfModules.sheafification.{u}
    (R := ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (polynomialSheaf f))
    (polynomialRingUnit f)).obj (rawConormal f)

/-- The locally bijective kernel-class comparison, followed by the module sheaf unit. -/
private def rawConormalMap : rawConormal f ⟶
    (PresheafOfModules.restrictScalars (polynomialRingUnit f)).obj
      (conormalSourceOverSource.{u + 1, u, u} (sheafEvaluation f)).val :=
  PresheafOfModules.KernelCotangent.mapOfSquare (polynomialSquare f) ≫
    (PresheafOfModules.restrictScalars (polynomialRingUnit f)).map
      ((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (polynomialSheaf f)).obj)).unit.app
          (conormalPresheaf.{u + 1, u, u} (sheafEvaluation f)))

private theorem rawConormalMap_locallyInjective :
    Presheaf.IsLocallyInjective (smallEtaleTopology X)
      ((PresheafOfModules.toPresheaf _).map (rawConormalMap f)) := by
  haveI := PresheafOfModules.KernelCotangent.mapOfSquare_isLocallyInjective
    (smallEtaleTopology X) (polynomialSquare f)
  change Presheaf.IsLocallyInjective (smallEtaleTopology X)
    (((PresheafOfModules.toPresheaf _).map
      (PresheafOfModules.KernelCotangent.mapOfSquare (polynomialSquare f))) ≫
      CategoryTheory.toSheafify (smallEtaleTopology X)
        (conormalPresheaf.{u + 1, u, u} (sheafEvaluation f)).presheaf)
  letI : Presheaf.IsLocallyInjective (smallEtaleTopology X)
      (CategoryTheory.toSheafify (smallEtaleTopology X)
        (conormalPresheaf.{u + 1, u, u} (sheafEvaluation f)).presheaf) :=
    ((smallEtaleTopology X).W_toSheafify _).isLocallyInjective
  exact Presheaf.isLocallyInjective_comp _ _ _

private theorem rawConormalMap_locallySurjective :
    Presheaf.IsLocallySurjective (smallEtaleTopology X)
      ((PresheafOfModules.toPresheaf _).map (rawConormalMap f)) := by
  haveI := PresheafOfModules.KernelCotangent.mapOfSquare_isLocallySurjective
    (smallEtaleTopology X) (polynomialSquare f)
  change Presheaf.IsLocallySurjective (smallEtaleTopology X)
    (((PresheafOfModules.toPresheaf _).map
      (PresheafOfModules.KernelCotangent.mapOfSquare (polynomialSquare f))) ≫
      CategoryTheory.toSheafify (smallEtaleTopology X)
        (conormalPresheaf.{u + 1, u, u} (sheafEvaluation f)).presheaf)
  letI : Presheaf.IsLocallySurjective (smallEtaleTopology X)
      (CategoryTheory.toSheafify (smallEtaleTopology X)
        (conormalPresheaf.{u + 1, u, u} (sheafEvaluation f)).presheaf) :=
    ((smallEtaleTopology X).W_toSheafify _).isLocallySurjective
  exact Presheaf.isLocallySurjective_comp _ _ _

private def rawConormalDesc : rawConormalSheaf f ⟶
    conormalSourceOverSource.{u + 1, u, u} (sheafEvaluation f) :=
  (PresheafOfModules.sheafificationHomEquiv.{u}
    (R := ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (polynomialSheaf f))
    (P := rawConormal f) (F := conormalSourceOverSource.{u + 1, u, u} (sheafEvaluation f))
    (polynomialRingUnit f)).symm (rawConormalMap f)

private theorem rawConormalDesc_isIso : IsIso (rawConormalDesc f) := by
  letI := rawConormalMap_locallyInjective f
  letI := rawConormalMap_locallySurjective f
  exact isIso_sheafificationDesc
    (R := ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (polynomialSheaf f))
    (M := rawConormal f) (N := conormalSourceOverSource.{u + 1, u, u} (sheafEvaluation f))
    (polynomialRingUnit f) (rawConormalMap f)

set_option backward.isDefEq.respectTransparency false in
/-- The geometric sheaf unit, regarded over the ordinary polynomial presentation.
Its coefficient action is transported by the actual evaluation square. -/
private def rawGeometricUnit : rawConormal f ⟶
    (PresheafOfModules.restrictScalars (polynomialRingUnit f)).obj
      ((restrictionAlong.{u + 1, u, u} (sheafEvaluation f)).obj (cotangentSheaf f)).val where
  app U := by
    letI := inverseImageAlgebra f U
    let η := ((PresheafOfModules.sheafificationAdjunction.{u}
      (𝟙 (structureSheaf X).obj)).unit.app (cotangentPresheaf f)).app U
    let N : ModuleCat ((commStructureSheaf X).obj.obj U) := (cotangentSheaf f).val.obj U
    let η' : cotangentObj f U → N := fun x ↦ η x
    exact ModuleCat.ofHom (X := (rawConormal f).obj U)
      (Y := ((PresheafOfModules.restrictScalars (polynomialRingUnit f)).obj
        ((restrictionAlong.{u + 1, u, u} (sheafEvaluation f)).obj (cotangentSheaf f)).val).obj U)
      { toFun := fun x ↦ η' (Cotangent.of (P := (presentation f U).toExtension) x)
        map_add' := fun x y ↦ η.hom.map_add _ _
        map_smul' := by
          intro r x
          change η' (Cotangent.of (P := (presentation f U).toExtension) (r • x)) =
            (sheafEvaluation f).hom.app U (polynomialComparison f U r) • η' (Cotangent.of (P := (presentation f U).toExtension) x)
          have he := RingHom.congr_fun (polynomialComparison_evaluation f U) r
          change (sheafEvaluation f).hom.app U (polynomialComparison f U r) =
            MvPolynomial.eval₂Hom ((commInverseImageStructureSheafMap f).hom.app U).hom id r at he
          have hx : (Cotangent.of (P := (presentation f U).toExtension) (r • x) : cotangentObj f U) =
              MvPolynomial.eval₂Hom ((commInverseImageStructureSheafMap f).hom.app U).hom id r •
                Cotangent.of (P := (presentation f U).toExtension) x := Cotangent.ext (Cotangent.val_smul' r (Cotangent.of (P := (presentation f U).toExtension) x)).symm
          exact (congrArg η' hx).trans ((η.hom.map_smul _ _).trans
            (congrArg (fun b : (commStructureSheaf X).obj.obj U ↦ b • η' (Cotangent.of (P := (presentation f U).toExtension) x)) he.symm)) }
  naturality := by
    intro U V i
    letI := inverseImageAlgebra f U
    letI := inverseImageAlgebra f V
    ext x
    exact PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).unit.app (cotangentPresheaf f)) i (Cotangent.of (P := (presentation f U).toExtension) x)

private theorem rawGeometricUnit_underlying :
    (PresheafOfModules.toPresheaf _).map (rawGeometricUnit f) =
      CategoryTheory.toSheafify (smallEtaleTopology X) (cotangentPresheaf f).presheaf := by
  ext U x
  rfl

private def rawGeometricDesc : rawConormalSheaf f ⟶
    (restrictionAlong.{u + 1, u, u} (sheafEvaluation f)).obj (cotangentSheaf f) :=
  (PresheafOfModules.sheafificationHomEquiv.{u}
    (R := ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (polynomialSheaf f))
    (P := rawConormal f)
    (F := (restrictionAlong.{u + 1, u, u} (sheafEvaluation f)).obj (cotangentSheaf f))
    (polynomialRingUnit f)).symm (rawGeometricUnit f)

private theorem rawGeometricDesc_isIso : IsIso (rawGeometricDesc f) := by
  haveI : Presheaf.IsLocallyInjective (smallEtaleTopology X)
      ((PresheafOfModules.toPresheaf _).map (rawGeometricUnit f)) := by
    rw [rawGeometricUnit_underlying]
    exact ((smallEtaleTopology X).W_toSheafify _).isLocallyInjective
  haveI : Presheaf.IsLocallySurjective (smallEtaleTopology X)
      ((PresheafOfModules.toPresheaf _).map (rawGeometricUnit f)) := by
    rw [rawGeometricUnit_underlying]
    exact ((smallEtaleTopology X).W_toSheafify _).isLocallySurjective
  exact isIso_sheafificationDesc
    (R := ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (polynomialSheaf f))
    (M := rawConormal f)
    (N := (restrictionAlong.{u + 1, u, u} (sheafEvaluation f)).obj (cotangentSheaf f))
    (polynomialRingUnit f) (rawGeometricUnit f)

/-- The two sheafification comparisons identify the conormal over its presenting sheaf
with the restriction of the geometric conormal. -/
private def conormalOverPolynomialIso :
    conormalSourceOverSource.{u + 1, u, u} (sheafEvaluation f) ≅
      (restrictionAlong.{u + 1, u, u} (sheafEvaluation f)).obj (cotangentSheaf f) :=
  letI := rawConormalDesc_isIso f
  letI := rawGeometricDesc_isIso f
  (asIso (rawConormalDesc f)).symm ≪≫ asIso (rawGeometricDesc f)

private theorem rawGeometricDesc_comparison :
    rawGeometricDesc f ≫ (restrictionAlong (sheafEvaluation f)).map (conormalComparison f) =
      rawConormalDesc f ≫ conormalSourceUnit (sheafEvaluation f) := by
  apply (PresheafOfModules.sheafificationHomEquiv.{u}
    (R := ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (polynomialSheaf f))
    (P := rawConormal f)
    (F := (restrictionAlong.{u + 1, u, u} (sheafEvaluation f)).obj
      (conormalSource.{u + 1, u, u} (sheafEvaluation f)))
    (polynomialRingUnit f)).injective
  rw [← PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
    Adjunction.homEquiv_naturality_right,
    PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
    rawGeometricDesc, Equiv.apply_symm_apply]
  rw [← PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
    Adjunction.homEquiv_naturality_right,
    PresheafOfModules.sheafificationAdjunction_homEquiv_apply,
    rawConormalDesc, Equiv.apply_symm_apply]
  ext U x
  letI := inverseImageAlgebra f U
  obtain ⟨p, rfl⟩ :=
    (PresheafOfModules.KernelCotangent.ideal (polynomialAugmentation f) U).toCotangent_surjective x
  exact conormalComparison_unit_mk f U p

/-- The specified conormal comparison is invertible. The inverse used here is
the adjoint of the identified kernel-class map, along the given evaluation. -/
theorem conormalComparison_isIso : IsIso (conormalComparison f) := by
  let a := sheafEvaluation f
  let R := restrictionAlong.{u + 1, u, u} a
  let adj := extendRestrictAdj.{u + 1, u, u} a
  letI : Presheaf.IsLocallySurjective (smallEtaleTopology X) (ringSheafMap a).hom :=
    ⟨fun x ↦ Presheaf.imageSieve_mem (smallEtaleTopology X) a.hom x⟩
  letI : R.Full :=
    { map_surjective := by
        intro M N g
        let e := PresheafOfModules.restrictHomEquivOfIsLocallySurjective
          (ringSheafMap a).hom (M₁ := M.val) (M₂ := N.val) N.isSheaf
        refine ⟨⟨e.symm g.val⟩, ?_⟩
        exact SheafOfModules.hom_ext (e.apply_symm_apply g.val) }
  letI : R.Faithful :=
    { map_injective := by
        intro M N g h heq
        apply SheafOfModules.hom_ext
        exact (PresheafOfModules.restrictScalars (ringSheafMap a).hom).map_injective
          (congrArg SheafOfModules.Hom.val heq) }
  let e := conormalOverPolynomialIso f
  let g : conormalSource.{u + 1, u, u} a ⟶ cotangentSheaf f := (adj.homEquiv _ _).symm e.hom
  haveI : IsIso g := by
    dsimp only [g]
    rw [Adjunction.homEquiv_counit]
    infer_instance
  have h : e.hom ≫ R.map (conormalComparison f) = conormalSourceUnit a := by
    letI := rawConormalDesc_isIso f
    change (inv (rawConormalDesc f) ≫ rawGeometricDesc f) ≫
      R.map (conormalComparison f) = _
    rw [Category.assoc, rawGeometricDesc_comparison]
    simp [a]
  have hg : g ≫ conormalComparison f = 𝟙 _ := by
    apply (adj.homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    exact h
  have hc : conormalComparison f = inv g := by
    apply (cancel_epi g).mp
    rw [hg, IsIso.hom_inv_id]
  rw [hc]
  infer_instance

end ConormalIso

set_option backward.isDefEq.respectTransparency false in
/-- Restriction carries the basis vector `d[x]` to `d[x|V]`. -/
theorem cotangentSpaceObj_map_basis
    {U V : (smallEtaleSite X)ᵒᵖ} (i : U ⟶ V) :
    letI := inverseImageAlgebra f U
    letI := inverseImageAlgebra f V
    ∀ x : (commStructureSheaf X).obj.obj U,
      cotangentSpaceObj_map f i ((presentation f U).cotangentSpaceBasis x) =
        (presentation f V).cotangentSpaceBasis ((commStructureSheaf X).obj.map i x) := by
  letI := inverseImageAlgebra f U
  letI := inverseImageAlgebra f V
  letI := inverseImageRestrictionAlgebra f i
  letI := structureRestrictionAlgebra i
  letI : Algebra ((commInverseImageStructureSheaf f).obj.obj U)
      ((commStructureSheaf X).obj.obj V) :=
    RingHom.toAlgebra
      (((commInverseImageStructureSheafMap f).hom.app V).hom.comp
        ((commInverseImageStructureSheaf f).obj.map i).hom)
  letI : IsScalarTower
      ((commInverseImageStructureSheaf f).obj.obj U)
      ((commInverseImageStructureSheaf f).obj.obj V)
      ((commStructureSheaf X).obj.obj V) :=
    IsScalarTower.of_algebraMap_eq (inverseImageRestriction_algebraMap_eq f i)
  letI : IsScalarTower
      ((commInverseImageStructureSheaf f).obj.obj U)
      ((commStructureSheaf X).obj.obj U)
      ((commStructureSheaf X).obj.obj V) :=
    IsScalarTower.of_algebraMap_eq (structureRestriction_algebraMap_eq f i)
  intro x
  rw [Generators.cotangentSpaceBasis_apply, Generators.cotangentSpaceBasis_apply]
  have h := CotangentSpace.map_tmul (presentationRestrictHom f i) 1 (MvPolynomial.X x)
  change cotangentSpaceObj_map f i
      (1 ⊗ₜ KaehlerDifferential.D ((commInverseImageStructureSheaf f).obj.obj U)
        (presentation f U).toExtension.Ring (MvPolynomial.X x)) =
    ((commStructureSheaf X).obj.map i).hom 1 ⊗ₜ
      KaehlerDifferential.D ((commInverseImageStructureSheaf f).obj.obj V)
        (presentation f V).toExtension.Ring (presentationRingHom f i (MvPolynomial.X x)) at h
  simpa [presentationRingHom, Generators.toExtension] using h

/-- The cotangent-space basis identifies its objectwise term with the free module. -/
def cotangentSpaceFreeComponentIso (U : (smallEtaleSite X)ᵒᵖ) :
    (ModuleCat.free ((commStructureSheaf X).obj.obj U)).obj
      ((commStructureSheaf X).obj.obj U) ≅ cotangentSpaceObj f U :=
  letI := inverseImageAlgebra f U
  (presentation f U).cotangentSpaceBasis.repr.symm.toModuleIso

/-- Send each formal free-module generator to its cotangent-space basis vector. -/
def cotangentSpaceFreePresheafHom :
    SheafOfModules.freePresheafOnSheaf.{u + 1, u, u}
      (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))
      (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))) ⟶
        cotangentSpacePresheaf f :=
  PresheafOfModules.freeObjDesc
    { app := fun U ↦ letI := inverseImageAlgebra f U
        ↾fun x ↦ (presentation f U).cotangentSpaceBasis x
      naturality := by
        intro U V i
        letI := inverseImageAlgebra f U
        letI := inverseImageAlgebra f V
        ext x
        exact (cotangentSpaceObj_map_basis f i x).symm }

/-- The descended free map is the pointwise basis equivalence. -/
theorem cotangentSpaceFreePresheafHom_app (U : (smallEtaleSite X)ᵒᵖ) :
    (cotangentSpaceFreePresheafHom f).app U = (cotangentSpaceFreeComponentIso f U).hom := by
  letI := inverseImageAlgebra f U
  apply ModuleCat.free_hom_ext
  intro x
  change ModuleCat.freeDesc (M := cotangentSpaceObj f U)
    (↾fun y ↦ (presentation f U).cotangentSpaceBasis y) (ModuleCat.freeMk x) =
    (presentation f U).cotangentSpaceBasis.repr.symm (Finsupp.single x 1)
  rw [ModuleCat.freeDesc_apply]
  simp only [Module.Basis.repr_symm_single, one_smul]
  rfl

/-- The pointwise cotangent-space basis gives an explicit presheaf isomorphism. -/
def cotangentSpaceFreePresheafIso :
    SheafOfModules.freePresheafOnSheaf.{u + 1, u, u}
      (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))
      (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))) ≅
        cotangentSpacePresheaf f :=
  PresheafOfModules.isoMk
    (M₁ := SheafOfModules.freePresheafOnSheaf.{u + 1, u, u}
      (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))
      (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))))
    (M₂ := cotangentSpacePresheaf f)
    (cotangentSpaceFreeComponentIso f)
    (by
      intro U V i
      simpa only [cotangentSpaceFreePresheafHom_app] using
        (cotangentSpaceFreePresheafHom f).naturality i)

/-- The explicit degree-zero isomorphism, through the free module on local generators.
Both inverses come from linear equivalences or the free-differential universal property. -/
def differentialsIso : cotangentSpaceSheaf f ≅
    conormalTensorTerm.{u + 1, u, u} (sheafBase f) (sheafEvaluation f) :=
  (PresheafOfModules.sheafification.{u} (𝟙 (structureSheaf X).obj)).mapIso
      (cotangentSpaceFreePresheafIso f).symm ≪≫
    (RelativeDifferentials.Free.extendedIso.{u + 1, u, u} (commInverseImageStructureSheaf f)
      (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))
      (commStructureSheaf X) (sheafEvaluation f)).symm

/-- Send the basis vector indexed by x to d[x] in the scalar-extended relative
Kähler differentials of the canonical free-algebra sheaf. -/
def differentialsComponent (U : (smallEtaleSite X)ᵒᵖ) :
    cotangentSpaceObj f U ⟶ (conormalTensorTerm.{u + 1, u, u} (sheafBase f) (sheafEvaluation f)).val.obj U :=
  -- Local instance justification (noncanonical choice): use the coefficient algebra specified by this morphism f and site object U.
  letI := inverseImageAlgebra f U
  ModuleCat.ofHom ((presentation f U).cotangentSpaceBasis.constr
    ((commStructureSheaf X).obj.obj U) (fun x ↦
      ((extendRestrictAdj.{u + 1, u, u} (sheafEvaluation f)).unit.app
        (relativeDifferentials.{u + 1, u, u} (sheafBase f))).val.app U
          (((relativeDifferential.{u + 1, u, u} (sheafBase f)).app U).d
            ((FreeAlgebra.Presentation.generator (commInverseImageStructureSheaf f)
              (Under.mk (commInverseImageStructureSheafMap f))).hom.app U x))))

/-- The degree-zero component sends `d[x]` to the extended differential of `[x]`. -/
@[simp] theorem differentialsComponent_basis (U : (smallEtaleSite X)ᵒᵖ) :
    letI := inverseImageAlgebra f U
    ∀ x : (commStructureSheaf X).obj.obj U,
      differentialsComponent f U ((presentation f U).cotangentSpaceBasis x) =
        ((extendRestrictAdj.{u + 1, u, u} (sheafEvaluation f)).unit.app
          (relativeDifferentials.{u + 1, u, u} (sheafBase f))).val.app U
            (((relativeDifferential.{u + 1, u, u} (sheafBase f)).app U).d
              ((FreeAlgebra.Presentation.generator (commInverseImageStructureSheaf f)
                (Under.mk (commInverseImageStructureSheafMap f))).hom.app U x)) := by
  letI := inverseImageAlgebra f U
  intro x
  change ((presentation f U).cotangentSpaceBasis.constr
    ((commStructureSheaf X).obj.obj U) _)
      ((presentation f U).cotangentSpaceBasis x) = _
  exact (presentation f U).cotangentSpaceBasis.constr_basis _ _ x

set_option backward.isDefEq.respectTransparency false in
/-- Polynomial differentiation commutes with the fixed degree-zero comparison. -/
theorem differentialsComponent_one_tmul (U : (smallEtaleSite X)ᵒᵖ) :
    letI := inverseImageAlgebra f U
    ∀ p : (presentation f U).Ring,
      differentialsComponent f U
        (1 ⊗ₜ KaehlerDifferential.D ((commInverseImageStructureSheaf f).obj.obj U)
          (presentation f U).Ring p) =
        ((extendRestrictAdj.{u + 1, u, u} (sheafEvaluation f)).unit.app
          (relativeDifferentials.{u + 1, u, u} (sheafBase f))).val.app U
            (((relativeDifferential.{u + 1, u, u} (sheafBase f)).app U).d
              (polynomialComparison f U p)) := by
  letI := inverseImageAlgebra f U
  let A := (commInverseImageStructureSheaf f).obj.obj U
  let B := (commStructureSheaf X).obj.obj U
  let P := (presentation f U).toExtension
  let N : ModuleCat B :=
    (conormalTensorTerm.{u + 1, u, u} (sheafBase f) (sheafEvaluation f)).val.obj U
  letI : Module P.Ring N := Module.compHom N (algebraMap P.Ring B)
  letI : IsScalarTower P.Ring B N := IsScalarTower.of_compHom P.Ring B N
  letI : Module A N := Module.compHom N (algebraMap A P.Ring)
  letI : IsScalarTower A P.Ring N := IsScalarTower.of_compHom A P.Ring N
  let q₀ := ((extendRestrictAdj.{u + 1, u, u} (sheafEvaluation f)).unit.app
    (relativeDifferentials.{u + 1, u, u} (sheafBase f))).val.app U
  let q : (relativeDifferentials.{u + 1, u, u} (sheafBase f)).val.obj U → N := fun z ↦ q₀ z
  let δ := (relativeDifferential.{u + 1, u, u} (sheafBase f)).app U
  have hqa (z z' : (relativeDifferentials.{u + 1, u, u} (sheafBase f)).val.obj U) :
      q (z + z') = q z + q z' := q₀.hom.map_add z z'
  have hqz : q 0 = 0 := q₀.hom.map_zero
  have hs (p : P.Ring) (z : (relativeDifferentials.{u + 1, u, u} (sheafBase f)).val.obj U) :
      q (polynomialComparison f U p • z) = p • q z := by
    have h := q₀.hom.map_smul (polynomialComparison f U p) z
    change q (polynomialComparison f U p • z) =
      (sheafEvaluation f).hom.app U (polynomialComparison f U p) • q z at h
    change q (polynomialComparison f U p • z) =
      algebraMap P.Ring B p • q z
    exact h.trans (congrArg (fun b : B ↦ b • q z)
      (RingHom.congr_fun (polynomialComparison_evaluation f U) p))
  have hc (a : A) : δ.d (polynomialComparison f U (MvPolynomial.C a)) = 0 := by
    rw [polynomialComparison_C]
    exact δ.d_map a
  let D₂ : Derivation A P.Ring N :=
    { toFun := fun p ↦ q (δ.d (polynomialComparison f U p))
      map_add' := by
        intro p r
        simp only [map_add, ModuleCat.Derivation.d_add, hqa]
      map_smul' := by
        intro a p
        rw [Algebra.smul_def, map_mul, ModuleCat.Derivation.d_mul, hqa]
        change q (polynomialComparison f U (MvPolynomial.C a) •
          δ.d (polynomialComparison f U p)) +
            q (polynomialComparison f U p • δ.d (polynomialComparison f U (MvPolynomial.C a))) = _
        rw [hc, smul_zero, hqz, add_zero]
        exact hs (algebraMap A P.Ring a) (δ.d (polynomialComparison f U p))
      map_one_eq_zero' := by
        change q (δ.d (polynomialComparison f U 1)) = 0
        simpa only [map_one] using (congrArg q (hc 1)).trans hqz
      leibniz' := by
        intro p r
        change q (δ.d (polynomialComparison f U (p * r))) =
          p • q (δ.d (polynomialComparison f U r)) +
            r • q (δ.d (polynomialComparison f U p))
        simp only [map_mul, ModuleCat.Derivation.d_mul, hqa, hs] }
  letI : Module (MvPolynomial B A) N := (inferInstance : Module P.Ring N)
  letI : IsScalarTower A (MvPolynomial B A) N :=
    (inferInstance : IsScalarTower A P.Ring N)
  let L : P.CotangentSpace →ₗ[B] N := (differentialsComponent f U).hom
  have hD : (L.restrictScalars P.Ring).compDer
      ((TensorProduct.mk P.Ring B _ 1).compDer (KaehlerDifferential.D A P.Ring)) = D₂ := by
    apply MvPolynomial.derivation_ext
    intro x
    change differentialsComponent f U
      (1 ⊗ₜ KaehlerDifferential.D A P.Ring (MvPolynomial.X x)) =
        q (δ.d (polynomialComparison f U (MvPolynomial.X x)))
    exact (congrArg L ((presentation f U).cotangentSpaceBasis_apply x).symm).trans
      ((differentialsComponent_basis f U x).trans
        (congrArg (fun z ↦ q (δ.d z)) (polynomialComparison_X f U x).symm))
  intro p
  exact Derivation.congr_fun hD p

universe c v w

private theorem sheafificationHomEquiv_app
    {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (O : Sheaf J RingCat.{w}) {P : PresheafOfModules.{w} O.obj}
    {F : SheafOfModules.{w} O}
    (g : (PresheafOfModules.sheafification (𝟙 O.obj)).obj P ⟶ F)
    (U : Cᵒᵖ) (x : P.obj U) :
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 O.obj)) g).app U x =
      g.val.app U (((PresheafOfModules.sheafificationAdjunction
        (𝟙 O.obj)).unit.app P).app U x) := rfl

private theorem free_moduleGenerator_unit
    {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (B : Sheaf J CommRingCat.{w}) (E : Sheaf J (Type w))
    (U : Cᵒᵖ) (x : E.obj.obj U) :
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf J B).obj)).unit.app
      (SheafOfModules.freePresheafOnSheaf (ringSheaf J B) E)).app U (ModuleCat.freeMk x) =
      (RelativeDifferentials.Free.moduleGenerator B E).app U x := rfl

private theorem geometric_free_generator_unit (U : (smallEtaleSite X)ᵒᵖ)
    (x : (commStructureSheaf X).obj.obj U) :
    ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (structureSheaf X).obj)).unit.app
      (SheafOfModules.freePresheafOnSheaf.{u + 1, u, u}
        (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))
        (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))))).app U
          (ModuleCat.freeMk x) =
      (RelativeDifferentials.Free.moduleGenerator (commStructureSheaf X)
        (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))).app U x :=
  free_moduleGenerator_unit (commStructureSheaf X)
    (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))) U x

/-- The explicit degree-zero isomorphism commutes with the sheafification units. -/
theorem differentialsIso_hom_unit (U : (smallEtaleSite X)ᵒᵖ) :
    letI := inverseImageAlgebra f U
    ∀ x : cotangentSpaceObj f U,
      (differentialsIso f).hom.val.app U
        (((PresheafOfModules.sheafificationAdjunction.{u}
          (𝟙 (structureSheaf X).obj)).unit.app (cotangentSpacePresheaf f)).app U x) =
        (RelativeDifferentials.Free.extendedIso.{u + 1, u, u} (commInverseImageStructureSheaf f)
          (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))
          (commStructureSheaf X) (sheafEvaluation f)).inv.val.app U
            (((PresheafOfModules.sheafificationAdjunction.{u}
              (𝟙 (structureSheaf X).obj)).unit.app
                (SheafOfModules.freePresheafOnSheaf.{u + 1, u, u}
                  (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))
                  (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))))).app U
                    ((presentation f U).cotangentSpaceBasis.repr x)) := by
  letI := inverseImageAlgebra f U
  intro x
  have h := congrArg (fun k ↦ k.app U x)
    ((PresheafOfModules.sheafificationAdjunction.{u}
      (𝟙 (structureSheaf X).obj)).unit.naturality (cotangentSpaceFreePresheafIso f).inv)
  exact congrArg
    ((RelativeDifferentials.Free.extendedIso.{u + 1, u, u} (commInverseImageStructureSheaf f)
      (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))
      (commStructureSheaf X) (sheafEvaluation f)).inv.val.app U) h.symm

set_option maxHeartbeats 800000 in
/-- The explicit isomorphism induces the originally specified component maps. -/
theorem differentialsIso_adj_app (U : (smallEtaleSite X)ᵒᵖ) :
    ((PresheafOfModules.sheafificationHomEquiv.{u} (𝟙 (structureSheaf X).obj))
      (differentialsIso f).hom).app U = differentialsComponent f U := by
  letI := inverseImageAlgebra f U
  apply ModuleCat.hom_ext
  apply (presentation f U).cotangentSpaceBasis.ext
  intro x
  have h := congrArg (fun z ↦
    (RelativeDifferentials.Free.extendedIso.{u + 1, u, u} (commInverseImageStructureSheaf f)
      (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))
      (commStructureSheaf X) (sheafEvaluation f)).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (structureSheaf X).obj)).unit.app
          (SheafOfModules.freePresheafOnSheaf.{u + 1, u, u}
            (ringSheaf.{u + 1, u, u} (smallEtaleTopology X) (commStructureSheaf X))
            (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f))))).app U z))
      ((presentation f U).cotangentSpaceBasis.repr_self x)
  exact (sheafificationHomEquiv_app (P := cotangentSpacePresheaf f)
    (F := conormalTensorTerm.{u + 1, u, u} (sheafBase f) (sheafEvaluation f))
    (structureSheaf X) (differentialsIso f).hom U
    ((presentation f U).cotangentSpaceBasis x)).trans
      ((differentialsIso_hom_unit f U ((presentation f U).cotangentSpaceBasis x)).trans
        (h.trans ((congrArg
          ((RelativeDifferentials.Free.extendedIso.{u + 1, u, u} (commInverseImageStructureSheaf f)
            (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))
            (commStructureSheaf X) (sheafEvaluation f)).inv.val.app U)
          (geometric_free_generator_unit f U x)).trans
            ((RelativeDifferentials.Free.extendedIso_inv_generator.{u + 1, u, u}
              (commInverseImageStructureSheaf f)
              (FreeAlgebra.Presentation.generators (Under.mk (commInverseImageStructureSheafMap f)))
              (commStructureSheaf X) (sheafEvaluation f) U x).trans
                (differentialsComponent_basis f U x).symm))))

/-- The differential components assemble into a morphism of module presheaves. -/
def differentialsPresheafComparison :
    cotangentSpacePresheaf f ⟶
      (conormalTensorTerm.{u + 1, u, u} (sheafBase f) (sheafEvaluation f)).val where
  app := differentialsComponent f
  naturality := by
    intro U V i
    have h := ((PresheafOfModules.sheafificationHomEquiv.{u}
      (𝟙 (structureSheaf X).obj)) (differentialsIso f).hom).naturality i
    rw [differentialsIso_adj_app, differentialsIso_adj_app] at h
    ext x
    exact congrArg (fun k ↦ k x) h

/-- The sheafified comparison of relative differentials. -/
def differentialsComparison : cotangentSpaceSheaf f ⟶
    conormalTensorTerm.{u + 1, u, u} (sheafBase f) (sheafEvaluation f) :=
  (PresheafOfModules.sheafificationHomEquiv.{u} (𝟙 (structureSheaf X).obj)).symm
    (differentialsPresheafComparison f)

/-- The fixed differential comparison extends its prescribed presheaf components. -/
theorem differentialsComparison_unit (U : (smallEtaleSite X)ᵒᵖ) (x : cotangentSpaceObj f U) :
    (differentialsComparison f).val.app U
      (((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).unit.app (cotangentSpacePresheaf f)).app U x) =
      differentialsComponent f U x := by
  exact congrArg (fun k ↦ k.app U x)
    ((PresheafOfModules.sheafificationHomEquiv.{u}
      (𝟙 (structureSheaf X).obj)).apply_symm_apply (differentialsPresheafComparison f))

/-- The geometric differential commutes with the sheafification units. -/
theorem cotangentDifferential_unit (U : (smallEtaleSite X)ᵒᵖ) (x : cotangentObj f U) :
    (cotangentDifferential f).val.app U
      (((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).unit.app (cotangentPresheaf f)).app U x) =
      ((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).unit.app (cotangentSpacePresheaf f)).app U
          (cotangentComplex_app f U x) := by
  exact (congrArg (fun k ↦ k.app U x)
    ((PresheafOfModules.sheafificationAdjunction.{u}
      (𝟙 (structureSheaf X).obj)).unit.naturality (cotangentDifferentialPresheaf f))).symm

/-- The forward map of the degree-zero isomorphism is the fixed comparison arrow. -/
@[simp] theorem differentialsIso_hom :
    (differentialsIso f).hom = differentialsComparison f := by
  apply (PresheafOfModules.sheafificationHomEquiv.{u} (𝟙 (structureSheaf X).obj)).injective
  rw [differentialsComparison, Equiv.apply_symm_apply]
  apply PresheafOfModules.hom_ext
  intro U
  exact differentialsIso_adj_app f U

/-- The explicit degree-zero isomorphism sends a sheafified basis vector to `d[x]`. -/
theorem differentialsIso_hom_basis (U : (smallEtaleSite X)ᵒᵖ) :
    letI := inverseImageAlgebra f U
    ∀ x : (commStructureSheaf X).obj.obj U,
      (differentialsIso f).hom.val.app U
        (((PresheafOfModules.sheafificationAdjunction.{u}
          (𝟙 (structureSheaf X).obj)).unit.app (cotangentSpacePresheaf f)).app U
            ((presentation f U).cotangentSpaceBasis x)) =
        ((extendRestrictAdj.{u + 1, u, u} (sheafEvaluation f)).unit.app
          (relativeDifferentials.{u + 1, u, u} (sheafBase f))).val.app U
            (((relativeDifferential.{u + 1, u, u} (sheafBase f)).app U).d
              ((FreeAlgebra.Presentation.generator (commInverseImageStructureSheaf f)
                (Under.mk (commInverseImageStructureSheafMap f))).hom.app U x)) := by
  letI := inverseImageAlgebra f U
  intro x
  exact (congrArg (fun k ↦ k ((presentation f U).cotangentSpaceBasis x))
    (differentialsIso_adj_app f U)).trans (differentialsComponent_basis f U x)

/-- The explicit inverse returns `d[x]` to the same sheafified basis vector. -/
theorem differentialsIso_inv_d (U : (smallEtaleSite X)ᵒᵖ) :
    letI := inverseImageAlgebra f U
    ∀ x : (commStructureSheaf X).obj.obj U,
      (differentialsIso f).inv.val.app U
        (((extendRestrictAdj.{u + 1, u, u} (sheafEvaluation f)).unit.app
          (relativeDifferentials.{u + 1, u, u} (sheafBase f))).val.app U
            (((relativeDifferential.{u + 1, u, u} (sheafBase f)).app U).d
              ((FreeAlgebra.Presentation.generator (commInverseImageStructureSheaf f)
                (Under.mk (commInverseImageStructureSheafMap f))).hom.app U x))) =
        ((PresheafOfModules.sheafificationAdjunction.{u}
          (𝟙 (structureSheaf X).obj)).unit.app (cotangentSpacePresheaf f)).app U
            ((presentation f U).cotangentSpaceBasis x) := by
  letI := inverseImageAlgebra f U
  intro x
  rw [← differentialsIso_hom_basis f U x]
  exact congrArg (fun k ↦ k.val.app U
    (((PresheafOfModules.sheafificationAdjunction.{u}
      (𝟙 (structureSheaf X).obj)).unit.app (cotangentSpacePresheaf f)).app U
        ((presentation f U).cotangentSpaceBasis x))) (differentialsIso f).hom_inv_id

/-- The specified comparison of differentials is invertible. -/
theorem differentialsComparison_isIso : IsIso (differentialsComparison f) := by
  rw [← differentialsIso_hom]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Given the kernel-class formula, the fixed comparison maps respect the conormal differential. -/
theorem conormalComparison_comp_conormalMap_of_generator
    (h_generator : ∀ (U : (smallEtaleSite X)ᵒᵖ) (p : conormalIdeal (sheafEvaluation f) U),
      (conormalMap (sheafBase f) (sheafEvaluation f)).val.app U
        ((conormalSourcePresheafUnit.{u + 1, u, u} (sheafEvaluation f)).app U
          ((conormalIdeal (sheafEvaluation f) U).toCotangent p)) =
        conormalGenerator (sheafBase f) (sheafEvaluation f) U p) :
    conormalComparison f ≫ conormalMap (sheafBase f) (sheafEvaluation f) =
      cotangentDifferential f ≫ differentialsComparison f := by
  apply (PresheafOfModules.sheafificationHomEquiv.{u} (𝟙 (structureSheaf X).obj)).injective
  apply PresheafOfModules.hom_ext
  intro U
  letI := inverseImageAlgebra f U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨p, rfl⟩ := Cotangent.mk_surjective (P := (presentation f U).toExtension) x
  change (conormalMap (sheafBase f) (sheafEvaluation f)).val.app U
    ((conormalComparison f).val.app U
      (((PresheafOfModules.sheafificationAdjunction.{u}
        (𝟙 (structureSheaf X).obj)).unit.app (cotangentPresheaf f)).app U (Cotangent.mk p))) =
    (differentialsComparison f).val.app U
      ((cotangentDifferential f).val.app U
        (((PresheafOfModules.sheafificationAdjunction.{u}
          (𝟙 (structureSheaf X).obj)).unit.app (cotangentPresheaf f)).app U (Cotangent.mk p)))
  have hl := (congrArg ((conormalMap (sheafBase f) (sheafEvaluation f)).val.app U)
    (conormalComparison_unit_mk f U p)).trans
      (h_generator U ⟨polynomialComparison f U p.1, kernelComparison_mem f U p.2⟩)
  have hr := (congrArg ((differentialsComparison f).val.app U)
    (cotangentDifferential_unit f U (Cotangent.mk p))).trans
      (differentialsComparison_unit f U (cotangentComplex_app f U (Cotangent.mk p)))
  exact hl.trans ((differentialsComponent_one_tmul f U p.1).symm.trans hr.symm)

/-- The specified comparisons commute with the conormal differential. -/
theorem conormalComparison_comp_conormalMap :
    conormalComparison f ≫ conormalMap (sheafBase f) (sheafEvaluation f) =
      cotangentDifferential f ≫ differentialsComparison f :=
  conormalComparison_comp_conormalMap_of_generator f
    (conormalMap_presheafUnit_toCotangent (sheafBase f) (sheafEvaluation f))

/-- The fixed components form a chain map once their sole nonzero differential
square commutes. All remaining degrees use the zero differentials. -/
theorem complexComparison_comm_of_conormal
    (h_conormal : conormalComparison f ≫ conormalMap (sheafBase f) (sheafEvaluation f) =
      cotangentDifferential f ≫ differentialsComparison f)
    (i j : ℤ) : (ComplexShape.up ℤ).Rel i j →
    (show (naiveCotangent f).X i ⟶
        (NaiveCotangent.obj (commInverseImageStructureSheaf f)
          (Under.mk (commInverseImageStructureSheafMap f))).X i from match i with
      | Int.negSucc 0 => conormalComparison f
      | Int.ofNat 0 => differentialsComparison f
      | _ => 0) ≫
        (NaiveCotangent.obj (commInverseImageStructureSheaf f)
          (Under.mk (commInverseImageStructureSheafMap f))).d i j =
      (naiveCotangent f).d i j ≫
        (show (naiveCotangent f).X j ⟶
            (NaiveCotangent.obj (commInverseImageStructureSheaf f)
              (Under.mk (commInverseImageStructureSheafMap f))).X j from match j with
          | Int.negSucc 0 => conormalComparison f
          | Int.ofNat 0 => differentialsComparison f
          | _ => 0) := by
  intro hij
  have hj : i + 1 = j := hij
  subst j
  change _ ≫ CochainComplex.of.d _ _ i (i + 1) =
    CochainComplex.of.d _ _ i (i + 1) ≫ _
  rw [CochainComplex.of_d, CochainComplex.of_d]
  rcases i with n | n
  · dsimp only [naiveCotangentDifferential, NaiveCotangent.Presentation.differential]
    simp only [CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]
  · cases n with
    | zero => exact h_conormal
    | succ n =>
      dsimp only [naiveCotangentDifferential, NaiveCotangent.Presentation.differential]
      simp only [CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]


/-- Comparison of the actual geometric and ringed-topos two-term complexes. -/
def complexComparison : naiveCotangent f ⟶
    NaiveCotangent.obj (commInverseImageStructureSheaf f)
      (Under.mk (commInverseImageStructureSheafMap f)) where
  f i := match i with
    | Int.negSucc 0 => conormalComparison f
    | Int.ofNat 0 => differentialsComparison f
    | _ => 0
  comm' := complexComparison_comm_of_conormal f
    (conormalComparison_comp_conormalMap f)

/-- The geometric term outside degrees `-1` and `0` is a zero object. -/
theorem zeroModuleSheaf_isZero : CategoryTheory.Limits.IsZero (zeroModuleSheaf X) := by
  let L := PresheafOfModules.sheafification.{u} (𝟙 (structureSheaf X).obj)
  letI : L.IsLeftAdjoint :=
    (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 (structureSheaf X).obj)).isLeftAdjoint
  exact L.map_isZero (CategoryTheory.Limits.isZero_zero _)

/-- Each specified comparison component is invertible; outside degrees `-1` and `0`
it is the unique map between zero objects. -/
theorem comparison_components_isIso (n : ℤ) : IsIso ((complexComparison f).f n) := by
  rcases n with n | n
  · cases n with
    | zero => exact differentialsComparison_isIso f
    | succ n =>
      change IsIso (0 : zeroModuleSheaf X ⟶ 0)
      exact (zeroModuleSheaf_isZero (X := X)).isIso
        (CategoryTheory.Limits.isZero_zero _) _
  · cases n with
    | zero => exact conormalComparison_isIso f
    | succ n =>
      change IsIso (0 : zeroModuleSheaf X ⟶ 0)
      exact (zeroModuleSheaf_isZero (X := X)).isIso
        (CategoryTheory.Limits.isZero_zero _) _

/-- Sheafification of the polynomial presheaf is the free-algebra sheaf; conormal
and differential sheafification give the component isomorphisms of this explicit map. -/
theorem complexComparison_isIso : IsIso (complexComparison f) := by
  letI (n : ℤ) := comparison_components_isIso f n
  exact HomologicalComplex.Hom.isIso_of_components (complexComparison f)

/-- The isomorphism is tied to the polynomial comparison, not chosen from Nonempty. -/
def complexIso : naiveCotangent f ≅
    NaiveCotangent.obj (commInverseImageStructureSheaf f)
      (Under.mk (commInverseImageStructureSheafMap f)) :=
  @asIso _ _ _ _ (complexComparison f) (complexComparison_isIso f)

/-- The forward cotangent isomorphism is the polynomial comparison chain map. -/
@[simp] theorem complexIso_hom : (complexIso f).hom = complexComparison f := rfl
end AlgebraicGeometry.AlgebraicSpace.Hom.GeometricNL
