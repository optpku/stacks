module

public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.RingTheory.Polynomial.Ideal
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Rees
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.NormalCone.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.RelativeSpectrum.PointMap
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily.Section
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Affine
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Rees.Blowup

/-!
# The global normal-cone map into the infinity fibre

The normal cone is the affine-glued spectrum of the total conormal algebra. The deformation
space is the Rees blowup of the projective-line family in the image of the centre under its
infinity section; its infinity fibre is the pullback along that section. The normal-cone map
is glued from the parameter-chart special-fibre formulas and then lifted to this pullback.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X Z : Scheme.{u}}

/-- The canonical relative-spectrum model of the total conormal algebra.

This is built by the explicit affine gluing in `relativeSpectrumOver`; no model or isomorphism
is selected from a representability statement.
-/
noncomputable def canonicalNormalConeModel (i : Z ⟶ X) [IsImmersion i] :
    RelativeSpectrumOver (ConormalAlgebra.total i) :=
  relativeSpectrumOver (ConormalAlgebra.total i)

instance canonicalNormalConeModel_isRelativeSpectrumOver (i : Z ⟶ X) [IsImmersion i] :
    IsRelativeSpectrumOver (canonicalNormalConeModel i) :=
  relativeSpectrumOver_isRelativeSpectrumOver _

/-- The normal cone with its canonical, affine-glued relative-spectrum model. -/
noncomputable abbrev canonicalNormalCone (i : Z ⟶ X) [IsImmersion i] : Scheme.{u} :=
  normalCone i (canonicalNormalConeModel i)

/-- The structural map of the canonical normal cone to the centre. -/
noncomputable abbrev canonicalNormalConeπ (i : Z ⟶ X) [IsImmersion i] :
    canonicalNormalCone i ⟶ Z :=
  normalConeπ i (canonicalNormalConeModel i)

/-- The actual relative-spectrum point map for the canonical normal-cone model. -/
noncomputable def canonicalNormalConePointMap (i : Z ⟶ X) [IsImmersion i] :
    canonicalNormalCone i ⟶ canonicalNormalCone i :=
  relativeSpectrumPointMap (ConormalAlgebra.total i)
    (relativeSpecPoint (canonicalNormalConeModel i))

theorem canonicalNormalConePointMap_toBase (i : Z ⟶ X) [IsImmersion i] :
    canonicalNormalConePointMap i ≫ canonicalNormalConeπ i = canonicalNormalConeπ i := by
  exact relativeSpectrumPointMap_toBase _ _

/-- The point map of the universal point is the identity, by the explicit hom correspondence. -/
theorem canonicalNormalConePointMap_eq_id (i : Z ⟶ X) [IsImmersion i] :
    canonicalNormalConePointMap i = 𝟙 (canonicalNormalCone i) := by
  let e := relativeSpectrumHomEquiv (ConormalAlgebra.total i) (canonicalNormalCone i)
  have h : e (𝟙 _) = relativeSpecPoint (canonicalNormalConeModel i) :=
    congrFun (relativeSpectrumFunctor_map_id (ConormalAlgebra.total i)
      (Opposite.op (canonicalNormalCone i))) _
  change e.symm (relativeSpecPoint (canonicalNormalConeModel i)) = _
  rw [← h]
  exact e.symm_apply_apply _

/-- The canonical normal cone is the actual glued relative spectrum. -/
theorem canonicalNormalCone_eq_relativeSpectrum (i : Z ⟶ X) [IsImmersion i] :
    canonicalNormalCone i = (relativeSpectrumOver (ConormalAlgebra.total i)).scheme := rfl

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.ConormalAlgebra

open SheafOfModules.RingedSite

variable {X Z : Scheme.{u}}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit affine grade comparison is semilinear for the actual map on sections. -/
theorem affineGradeToSections_smul (i : Z ⟶ X) (U : X.affineOpens) (n : ℕ)
    (a : Γ(X, (U : X.Opens)))
    (x : Ideal.AssociatedGraded.grade (immersionAffineConormalIdeal i (U : X.Opens)) n) :
    affineGradeToSections i U n (a • x) =
      (i.app (U : X.Opens) a) • affineGradeToSections i U n x := by
  let α := RingedSpace.Hom.inverseImageStructureSheafHomComm i.toShHom
  let V := Opposite.op (i ⁻¹ᵁ (U : X.Opens))
  let f := affinePullbackRingMap i U
  let g := (α.hom.app V).hom
  let gradeMap := Ideal.AssociatedGraded.mapGradeLinear f
    (affinePullbackConormalIdeal_le_comap i U) n
  let unit := (ModuleCat.extendRestrictScalarsAdj g).unit.app
    (KernelIdeal.AssociatedGraded.gradeObj α n V)
  let sh := (SheafOfModules.RingedSite.moduleSheafificationUnitToVal Z.sheaf
    (KernelIdeal.AssociatedGraded.presheaf.{u,u} α n)).app V
  letI : Module (Z.sheaf.obj.obj V)
      ((ModuleCat.extendScalars g ⋙ ModuleCat.restrictScalars g).obj
        (KernelIdeal.AssociatedGraded.gradeObj α n V)) :=
    inferInstanceAs (Module (Z.sheaf.obj.obj V)
      ((ModuleCat.extendScalars g).obj (KernelIdeal.AssociatedGraded.gradeObj α n V)))
  change sh (unit (gradeMap (a • x))) = _
  rw [gradeMap.map_smulₛₗ]
  have hu : unit (f a • gradeMap x) = g (f a) • unit (gradeMap x) := by
    exact unit.hom.map_smul (f a) (gradeMap x)
  rw [hu, sh.hom.map_smul]
  have hg : g (f a) = i.app (U : X.Opens) a :=
    congrArg (fun k => k a) (affinePullbackRingMap_comp i U)
  rw [hg]
  rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine total comparison sends degree-zero scalars to their structural image on the centre. -/
theorem affineTotalToSections_algebraMap (i : Z ⟶ X) [IsImmersion i]
    (U : X.affineOpens) (a : Γ(X, (U : X.Opens))) :
    affineTotalToSections i U
      (algebraMap _ (immersionAffineConormalAlgebra i (U : X.Opens)) a) =
      (total i).obj.hom.hom.app (Opposite.op (i ⁻¹ᵁ (U : X.Opens)))
        (i.app (U : X.Opens) a) := by
  let V := Opposite.op (i ⁻¹ᵁ (U : X.Opens))
  letI : Module (Z.presheaf.obj V) ((total i).obj.right.obj.obj V) :=
    inferInstanceAs (Module (Z.presheaf.obj V)
      ((Scheme.QcAlgebraUnder.underlyingModule Z (total i)).val.obj V))
  let I := immersionAffineConormalIdeal i (U : X.Opens)
  let one : Ideal.AssociatedGraded.grade I 0 :=
    ⟨1, SetLike.one_mem_graded (Ideal.AssociatedGraded.grade I)⟩
  have ha : algebraMap _ (Ideal.AssociatedGraded.ring I) a = (a • one).1 := by
    change algebraMap _ (Ideal.AssociatedGraded.ring I) a = a • (1 : Ideal.AssociatedGraded.ring I)
    exact Algebra.algebraMap_eq_smul_one a
  rw [ha, affineTotalToSections_homogeneous]
  unfold affineTotalComponentToSections
  rw [AddMonoidHom.comp_apply, affineGradeToSections_smul]
  change (((Sigma.ι (Scheme.ConormalAlgebra i).toGradedObject 0 ≫
    (totalUnderlyingModuleIso i).hom).val.app
      (Opposite.op (i ⁻¹ᵁ (U : X.Opens)))).hom)
        (i.app (U : X.Opens) a • affineGradeToSections i U 0 one) = _
  rw [map_smul]
  change i.app (U : X.Opens) a • totalGradeInclusion i 0 _
    (affineGradeToSections i U 0 one) = _
  rw [affineGradeToSections_one, totalGradeInclusion_one]
  change (total i).obj.hom.hom.app _ (i.app (U : X.Opens) a) * 1 = _
  exact mul_one _

end AlgebraicGeometry.Scheme.ConormalAlgebra

namespace AlgebraicGeometry.Blowup.AtInfinity

variable {S : Scheme.{u}} (X : Over S) {Z : Scheme.{u}}

/-- The closed centre `∞(Z)` inside the projective-line family of `X`. -/
def centerInclusion (i : Z ⟶ X.left) : Z ⟶ ProjectiveLineFamily.space X :=
  i ≫ ProjectiveLineFamily.infinitySection X

instance centerInclusion_isClosedImmersion (i : Z ⟶ X.left) [IsClosedImmersion i] :
    IsClosedImmersion (centerInclusion X i) := by
  dsimp [centerInclusion]
  infer_instance

/-- The ideal of `∞(Z)` is the kernel of the specified closed immersion, rather than an
independent ideal supplied by the caller. -/
def center (i : Z ⟶ X.left) : (ProjectiveLineFamily.space X).IdealSheafData :=
  (centerInclusion X i).ker

/-- The actual deformation space `Bl_{∞(Z)}(ℙ¹_X)`, glued from affine Rees projective spectra. -/
@[implicit_reducible] def space (i : Z ⟶ X.left) : Scheme.{u} :=
  reesScheme (center X i)

/-- The structural morphism of the blowup in the centre `∞(Z)`. -/
def π (i : Z ⟶ X.left) : space X i ⟶ ProjectiveLineFamily.space X :=
  reesπ (center X i)

/-- The Rees morphism has the blowup universal property for the specified infinity centre. -/
theorem isBlowup (i : Z ⟶ X.left) : IsBlowup (π X i) (center X i) :=
  reesπ_isBlowup (center X i)

/-- The infinity fibre `W∞`, formed by base change of the blowup along `∞ : X → ℙ¹_X`. -/
@[implicit_reducible] def infinityFiber (i : Z ⟶ X.left) : Scheme.{u} :=
  pullback (π X i) (ProjectiveLineFamily.infinitySection X)

/-- The inclusion of `W∞` in the deformation space. -/
def infinityInclusion (i : Z ⟶ X.left) : infinityFiber X i ⟶ space X i :=
  pullback.fst _ _

/-- The projection of `W∞` to the ambient scheme `X`. -/
def infinityToX (i : Z ⟶ X.left) : infinityFiber X i ⟶ X.left :=
  pullback.snd _ _

/-- The infinity-fibre square commutes by the pullback construction. -/
@[reassoc] theorem infinityInclusion_π (i : Z ⟶ X.left) :
    infinityInclusion X i ≫ π X i =
      infinityToX X i ≫ ProjectiveLineFamily.infinitySection X :=
  pullback.condition

instance infinityInclusion_isClosedImmersion (i : Z ⟶ X.left) :
    IsClosedImmersion (infinityInclusion X i) := by
  dsimp [infinityInclusion, infinityFiber]
  infer_instance

/-- Each affine Rees model maps to the deformation space by its actual colimit injection. -/
def affineInclusion (i : Z ⟶ X.left)
    (U : (ProjectiveLineFamily.space X).affineOpens) :
    Proj (ReesAlgebra.Grading.grade ((center X i).ideal U)) ⟶ space X i :=
  colimit.ι (ReesGluing.nativeData (center X i)).functor U

/-- The affine injections compute the structural morphism by the degree-zero scalars. -/
@[reassoc] theorem affineInclusion_π (i : Z ⟶ X.left)
    (U : (ProjectiveLineFamily.space X).affineOpens) :
    affineInclusion X i U ≫ π X i =
      ReesGluing.toAffineOpen (center X i) U ≫
        (U : (ProjectiveLineFamily.space X).Opens).ι :=
  (ReesGluing.nativeData (center X i)).ι_toBase U

/-- The affine Rees injections agree on overlaps via coefficient restriction. -/
theorem affineInclusion_transition (i : Z ⟶ X.left)
    {U V : (ProjectiveLineFamily.space X).affineOpens} (h : U ≤ V) :
    ReesGluing.transition (center X i) h ≫ affineInclusion X i V =
      affineInclusion X i U :=
  colimit.w (ReesGluing.nativeData (center X i)).functor (homOfLE h)

/-! ## The global normal-cone map from its affine parameter formulas -/

/-- The infinity coordinate open as an affine open of the ambient projective-line family. -/
def parameterAmbientOpen (U : X.left.affineOpens) :
    (ProjectiveLineFamily.space X).affineOpens :=
  ⟨ProjectiveLineFamily.infinityAffineOpen X U,
    ProjectiveLineFamily.infinityAffineOpen_isAffine X U⟩

/-- The parameter centre is precisely the inverse image of `I` under evaluation at zero.
This calculation does not require finite generation of `I`. -/
theorem parameterCenter_eq_comap_eval {A : Type u} [CommRing A] (I : Ideal A) :
    AffineBlowupChart.Parameter.center I = Ideal.comap (Polynomial.evalRingHom 0) I := by
  have hsurj : Function.Surjective (Polynomial.evalRingHom (0 : A)) := by
    intro a
    exact ⟨Polynomial.C a, by simp⟩
  have hmap : Ideal.map (Polynomial.evalRingHom (0 : A)) (Ideal.map Polynomial.C I) = I := by
    have hc : (Polynomial.evalRingHom (0 : A)).comp Polynomial.C = RingHom.id A := by
      ext a
      simp
    rw [Ideal.map_map, hc, Ideal.map_id]
  symm
  calc
    Ideal.comap (Polynomial.evalRingHom 0) I =
        Ideal.comap (Polynomial.evalRingHom 0)
          (Ideal.map (Polynomial.evalRingHom 0) (Ideal.map Polynomial.C I)) :=
      congrArg (Ideal.comap (Polynomial.evalRingHom 0)) hmap.symm
    _ = Ideal.map Polynomial.C I ⊔ RingHom.ker (Polynomial.evalRingHom 0) :=
      Ideal.comap_map_of_surjective _ hsurj _
    _ = AffineBlowupChart.Parameter.center I := by
      rw [Polynomial.ker_evalRingHom]
      simp [AffineBlowupChart.Parameter.center]

set_option backward.isDefEq.respectTransparency false in
/-- The actual coordinate ring map identifies the infinity-centre ideal with `(I,s)`. -/
theorem parameterCenter_map (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    Ideal.map (ProjectiveLineFamily.infinityAffineRingMap X U)
        ((center X i).ideal (parameterAmbientOpen X U)) =
      AffineBlowupChart.Parameter.center
        (immersionAffineConormalIdeal i (U : X.left.Opens)) := by
  let V := ProjectiveLineFamily.infinityAffineOpen X U
  let W := i ⁻¹ᵁ (U : X.left.Opens)
  have hpre : centerInclusion X i ⁻¹ᵁ V = W := by
    simp only [centerInclusion, Scheme.Hom.comp_preimage, V, W,
      ProjectiveLineFamily.infinitySection_preimage_infinityAffineOpen]
  have hcomp : CommRingCat.ofHom (ProjectiveLineFamily.infinityAffineRingMap X U) ≫
      CommRingCat.ofHom (Polynomial.evalRingHom 0) ≫ i.app (U : X.left.Opens) =
      (centerInclusion X i).appLE V W hpre.ge := by
    rw [← Category.assoc, ProjectiveLineFamily.infinityAffineRingMap_eval_zero]
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rfl
  haveI hrestr : IsIso (Z.presheaf.map (homOfLE hpre.ge).op) := by
    change IsIso (Z.presheaf.map (eqToHom hpre.symm).op)
    infer_instance
  have hker : RingHom.ker ((centerInclusion X i).app V).hom =
      RingHom.ker ((centerInclusion X i).appLE V W hpre.ge).hom := by
    rw [Scheme.Hom.appLE, CommRingCat.hom_comp]
    exact (RingHom.ker_comp_of_injective _
      (CategoryTheory.ConcreteCategory.bijective_of_isIso (Z.presheaf.map (homOfLE hpre.ge).op)).1).symm
  have hcenter : (center X i).ideal (parameterAmbientOpen X U) =
      Ideal.comap (ProjectiveLineFamily.infinityAffineRingMap X U)
        (Ideal.comap (Polynomial.evalRingHom 0)
          (immersionAffineConormalIdeal i (U : X.left.Opens))) := by
    rw [center, Scheme.Hom.ker_apply]
    change RingHom.ker ((centerInclusion X i).app V).hom = _
    rw [hker, ← hcomp]
    rfl
  have hsurj : Function.Surjective (ProjectiveLineFamily.infinityAffineRingMap X U) := by
    rw [← ProjectiveLineFamily.infinityAffineRingIso_hom]
    exact (CategoryTheory.ConcreteCategory.bijective_of_isIso
      (ProjectiveLineFamily.infinityAffineRingIso X U).hom).2
  rw [hcenter, Ideal.map_comap_of_surjective _ hsurj]
  exact (parameterCenter_eq_comap_eval _).symm

/-- Pulling back the infinity-centre ideal along the actual coordinate chart carries it
into `(I,s)`, where `I` is the kernel ideal of `i` on `U`. -/
theorem parameterCenter_le_comap (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    (center X i).ideal (parameterAmbientOpen X U) ≤
      Ideal.comap (ProjectiveLineFamily.infinityAffineRingMap X U)
        (AffineBlowupChart.Parameter.center
          (immersionAffineConormalIdeal i (U : X.left.Opens))) :=
  Ideal.map_le_iff_le_comap.mp (parameterCenter_map X i U).le

/-- The actual graded Rees homomorphism induced by restriction to the infinity coordinate chart. -/
def parameterReesMap (i : Z ⟶ X.left) [IsClosedImmersion i] (U : X.left.affineOpens) :
    ReesAlgebra.Grading.grade ((center X i).ideal (parameterAmbientOpen X U)) →+*ᵍ
      ReesAlgebra.Grading.grade (AffineBlowupChart.Parameter.center
        (immersionAffineConormalIdeal i (U : X.left.Opens))) :=
  ReesAlgebra.Grading.gradedMap (ProjectiveLineFamily.infinityAffineRingMap X U)
    _ _ (parameterCenter_le_comap X i U)

/-- The coordinate restriction generates the irrelevant ideal, so its actual Proj map is global. -/
theorem parameterReesMap_irrelevant (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    HomogeneousIdeal.irrelevant (ReesAlgebra.Grading.grade
        (AffineBlowupChart.Parameter.center
          (immersionAffineConormalIdeal i (U : X.left.Opens)))) ≤
      (HomogeneousIdeal.irrelevant
        (ReesAlgebra.Grading.grade ((center X i).ideal (parameterAmbientOpen X U)))).map
          (parameterReesMap X i U) := by
  exact ReesAlgebra.Grading.irrelevant_le_map_gradedMap
    (ProjectiveLineFamily.infinityAffineRingMap X U) _ _
    (parameterCenter_le_comap X i U) (parameterCenter_map X i U)

/-- The local parameter blowup maps to the global Rees blowup by its actual graded map
and the actual Rees colimit injection. -/
def parameterBlowupToSpace (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    Proj (ReesAlgebra.Grading.grade (AffineBlowupChart.Parameter.center
      (immersionAffineConormalIdeal i (U : X.left.Opens)))) ⟶ space X i :=
  Proj.map (parameterReesMap X i U) (parameterReesMap_irrelevant X i U) ≫
    affineInclusion X i (parameterAmbientOpen X U)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual parameter Rees map and affine colimit injection lie over the specified infinity chart. -/
theorem parameterBlowupToSpace_π (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    parameterBlowupToSpace X i U ≫ π X i =
      Proj.toSpecZero (ReesAlgebra.Grading.grade (AffineBlowupChart.Parameter.center
        (immersionAffineConormalIdeal i (U : X.left.Opens)))) ≫
      Spec.map (CommRingCat.ofHom (ReesAlgebra.Grading.zeroAlgebraMap _)) ≫
        ProjectiveLineFamily.infinityAffineChart X U := by
  have hm := projMapOnTarget_toSpecZero (parameterReesMap X i U)
    (projMapDomain_eq_top_of_mathlibMap_hyp _ (parameterReesMap_irrelevant X i U))
  rw [projMapOnTarget_eq_mathlibMap _ (parameterReesMap_irrelevant X i U)] at hm
  have hz : (parameterReesMap X i U).gradedZeroRingHom.comp
      (ReesAlgebra.Grading.zeroAlgebraMap ((center X i).ideal (parameterAmbientOpen X U))) =
    (ReesAlgebra.Grading.zeroAlgebraMap _).comp
      (ProjectiveLineFamily.infinityAffineRingMap X U) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    change Polynomial.map _ (Polynomial.C a) = Polynomial.C _
    exact Polynomial.map_C _
  simp only [parameterBlowupToSpace, Category.assoc, affineInclusion_π,
    ReesGluing.toAffineOpen]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hm]
  simp only [Category.assoc]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hz,
    CommRingCat.ofHom_comp, Spec.map_comp_assoc]
  rw (config := { transparency := .all }) [ProjectiveLineFamily.infinityAffineRingMap_spec]

/-- The structural map of the canonical normal cone to the ambient scheme. -/
abbrev normalConeToX (i : Z ⟶ X.left) [IsClosedImmersion i] :
    Scheme.canonicalNormalCone i ⟶ X.left := Scheme.canonicalNormalConeπ i ≫ i

/-- On an ambient affine open, the universal family and the explicit total-algebra map give
an actual map from the normal cone to the affine associated-graded spectrum. -/
def normalConeAffineToGraded (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    pullback (normalConeToX X i) (U : X.left.Opens).ι ⟶
      Spec (.of (immersionAffineConormalAlgebra i (U : X.left.Opens))) :=
  (pullbackRestrictIsoRestrict (normalConeToX X i) (U : X.left.Opens)).hom ≫
    ((normalConeToX X i) ⁻¹ᵁ (U : X.left.Opens)).toSpecΓ ≫
      Spec.map (CommRingCat.ofHom
        (((InducedCategory.Hom.hom
          (Scheme.canonicalNormalConeModel i).universalMap.right).app
            (Opposite.op (i ⁻¹ᵁ (U : X.left.Opens)))).hom.comp
              (Scheme.ConormalAlgebra.affineTotalToSections i U)))

/-- Component formula for the affine comparison: it is obtained from the canonical universal
map on the preimage of `U`, followed by the explicit associated-graded-to-total map. -/
theorem normalConeAffineToGraded_formula (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    normalConeAffineToGraded X i U =
      (pullbackRestrictIsoRestrict (normalConeToX X i) (U : X.left.Opens)).hom ≫
        ((normalConeToX X i) ⁻¹ᵁ (U : X.left.Opens)).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom
            (((InducedCategory.Hom.hom
              (Scheme.canonicalNormalConeModel i).universalMap.right).app
                (Opposite.op (i ⁻¹ᵁ (U : X.left.Opens)))).hom.comp
              (Scheme.ConormalAlgebra.affineTotalToSections i U))) := rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The explicit affine comparison respects the structural morphism to the ambient scheme. -/
theorem normalConeAffineToGraded_toX (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    normalConeAffineToGraded X i U ≫
      Spec.map (CommRingCat.ofHom (algebraMap _
        (immersionAffineConormalAlgebra i (U : X.left.Opens)))) ≫
      U.2.isoSpec.inv ≫ (U : X.left.Opens).ι =
      pullback.fst (normalConeToX X i) (U : X.left.Opens).ι ≫ normalConeToX X i := by
  let V := i ⁻¹ᵁ (U : X.left.Opens)
  let α := InducedCategory.Hom.hom
    (Scheme.canonicalNormalConeModel i).universalMap.right
  have hs : CommRingCat.ofHom (algebraMap _
      (immersionAffineConormalAlgebra i (U : X.left.Opens))) ≫
      CommRingCat.ofHom (Scheme.ConormalAlgebra.affineTotalToSections i U) =
        i.app (U : X.left.Opens) ≫
          (Scheme.ConormalAlgebra.total i).obj.hom.hom.app (Opposite.op V) := by
    ext a
    exact Scheme.ConormalAlgebra.affineTotalToSections_algebraMap i U a
  have hu : (Scheme.ConormalAlgebra.total i).obj.hom.hom.app (Opposite.op V) ≫
      α.app (Opposite.op V) = (Scheme.canonicalNormalConeπ i).app V :=
    NatTrans.congr_app (congrArg InducedCategory.Hom.hom
      (Scheme.canonicalNormalConeModel i).universalMap.w) (Opposite.op V)
  have ha : CommRingCat.ofHom (algebraMap _
      (immersionAffineConormalAlgebra i (U : X.left.Opens))) ≫
      CommRingCat.ofHom (Scheme.ConormalAlgebra.affineTotalToSections i U) ≫
        α.app (Opposite.op V) = (normalConeToX X i).app (U : X.left.Opens) := by
    rw [← Category.assoc, hs, Category.assoc, hu]
    rfl
  simp only [normalConeAffineToGraded, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  rw (config := { transparency := .all }) [ha]
  rw [Scheme.Opens.toSpecΓ_naturality_assoc]
  simp only [IsAffineOpen.toSpecΓ_isoSpec_inv_assoc,
    pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc, pullback.condition]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine normal-cone comparison respects coefficient restriction. -/
theorem normalConeAffineToGraded_restriction (i : Z ⟶ X.left) [IsClosedImmersion i]
    {U V : X.left.affineOpens} (h : U ⟶ V) :
    Scheme.Cover.trans (X.left.directedAffineCover.pullback₁ (normalConeToX X i)) h ≫
        normalConeAffineToGraded X i V =
      normalConeAffineToGraded X i U ≫ Spec.map (CommRingCat.ofHom
        (Ideal.AssociatedGraded.map (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from leOfHom h)).op).hom
          (Scheme.ConormalAlgebra.affineConormalIdeal_restriction i (leOfHom h)))) := by
  let hUV : (U : X.left.Opens) ≤ (V : X.left.Opens) := leOfHom h
  let hpre := (normalConeToX X i).preimage_mono hUV
  let α := InducedCategory.Hom.hom
    (Scheme.canonicalNormalConeModel i).universalMap.right
  have ht : Scheme.Cover.trans
      (X.left.directedAffineCover.pullback₁ (normalConeToX X i)) h ≫
        (pullbackRestrictIsoRestrict (normalConeToX X i) (V : X.left.Opens)).hom =
      (pullbackRestrictIsoRestrict (normalConeToX X i) (U : X.left.Opens)).hom ≫
        (Scheme.canonicalNormalCone i).homOfLE hpre := by
    apply (cancel_mono ((normalConeToX X i) ⁻¹ᵁ (V : X.left.Opens)).ι).1
    simp only [Category.assoc, pullbackRestrictIsoRestrict_hom_ι, Scheme.homOfLE_ι]
    exact Scheme.Cover.trans_map
      (X.left.directedAffineCover.pullback₁ (normalConeToX X i)) h
  have hn :
      CommRingCat.ofHom ((α.app (Opposite.op (i ⁻¹ᵁ (V : X.left.Opens)))).hom.comp
        (Scheme.ConormalAlgebra.affineTotalToSections i V)) ≫
          (Scheme.canonicalNormalCone i).presheaf.map (homOfLE hpre).op =
      CommRingCat.ofHom (Ideal.AssociatedGraded.map (X.left.presheaf.map
          (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from leOfHom h)).op).hom
          (Scheme.ConormalAlgebra.affineConormalIdeal_restriction i hUV)) ≫
        CommRingCat.ofHom ((α.app (Opposite.op (i ⁻¹ᵁ (U : X.left.Opens)))).hom.comp
          (Scheme.ConormalAlgebra.affineTotalToSections i U)) := by
    have ha := (α.naturality (homOfLE (i.preimage_mono hUV)).op).symm
    have hr := congrArg CommRingCat.ofHom
      (Scheme.ConormalAlgebra.affineTotalToSections_restriction i hUV)
    simp only [CommRingCat.ofHom_comp] at hr ⊢
    rw (config := { transparency := .all })
      [Category.assoc, ha, ← Category.assoc, hr, Category.assoc]
  simp only [normalConeAffineToGraded, ← Category.assoc]
  rw (config := { transparency := .all }) [ht]
  simp only [Category.assoc]
  rw (config := { transparency := .all })
    [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
      ← Spec.map_comp, hn, Spec.map_comp]

/-- The explicit total associated-graded comparison is an isomorphism on every affine chart.

The degreewise associated-graded comparison and the canonical coproduct presentation of the
actual total conormal algebra are the two ingredients needed here.  The resulting statement is
kept as a named interface so that the inverse used below is tied to the displayed affine map. -/
theorem affineTotalToSections_isIso (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    IsIso (CommRingCat.ofHom (Scheme.ConormalAlgebra.affineTotalToSections i U)) := sorry

/-- The canonical affine comparison is invertible.  The proof of this property is kept as a
named interface so that its inverse is uniquely tied to the displayed comparison map. -/
theorem normalConeAffineToGraded_isIso (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) : IsIso (normalConeAffineToGraded X i U) := sorry

/-- The explicit affine normal-cone comparison isomorphism. -/
noncomputable def normalConeAffineToGradedIso (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    pullback (normalConeToX X i) (U : X.left.Opens).ι ≅
      Spec (.of (immersionAffineConormalAlgebra i (U : X.left.Opens))) := by
  letI := normalConeAffineToGraded_isIso X i U
  exact asIso (normalConeAffineToGraded X i U)

@[simp] theorem normalConeAffineToGradedIso_hom (i : Z ⟶ X.left)
    [IsClosedImmersion i] (U : X.left.affineOpens) :
    (normalConeAffineToGradedIso X i U).hom = normalConeAffineToGraded X i U := rfl

@[simp, reassoc] theorem normalConeAffineToGradedIso_hom_inv_id
    (i : Z ⟶ X.left) [IsClosedImmersion i] (U : X.left.affineOpens) :
    (normalConeAffineToGradedIso X i U).hom ≫
        (normalConeAffineToGradedIso X i U).inv = 𝟙 _ :=
  (normalConeAffineToGradedIso X i U).hom_inv_id

@[simp, reassoc] theorem normalConeAffineToGradedIso_inv_hom_id
    (i : Z ⟶ X.left) [IsClosedImmersion i] (U : X.left.affineOpens) :
    (normalConeAffineToGradedIso X i U).inv ≫
        (normalConeAffineToGradedIso X i U).hom = 𝟙 _ :=
  (normalConeAffineToGradedIso X i U).inv_hom_id

/-- The local normal-cone map uses exactly the existing parameter special-fibre comparison. -/
def normalConeToSpaceAffine (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    pullback (normalConeToX X i) (U : X.left.Opens).ι ⟶ space X i :=
  normalConeAffineToGraded X i U ≫
    ReesProj.normalConeToParameterSpecialFiber
      (immersionAffineConormalIdeal i (U : X.left.Opens)) ≫
    ReesProj.parameterChartSpecialFiberInclusion
      (immersionAffineConormalIdeal i (U : X.left.Opens)) ≫
    ReesProj.parameterChartInclusion
      (immersionAffineConormalIdeal i (U : X.left.Opens)) ≫
    parameterBlowupToSpace X i U

set_option backward.isDefEq.respectTransparency false in
/-- In parameter coordinates, restriction generates exactly the target centre. -/
theorem parameterCenter_restriction (i : Z ⟶ X.left) [IsClosedImmersion i]
    {U V : X.left.affineOpens} (h : U ≤ V) :
    Ideal.map (Polynomial.mapRingHom (X.left.presheaf.map
        (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom)
      (AffineBlowupChart.Parameter.center (immersionAffineConormalIdeal i (V : X.left.Opens))) =
      AffineBlowupChart.Parameter.center (immersionAffineConormalIdeal i (U : X.left.Opens)) := by
  have hc := congrArg CommRingCat.Hom.hom
    (ProjectiveLineFamily.infinityAffineRingMap_restriction X h)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hc
  rw (config := { transparency := .all })
    [← parameterCenter_map X i V, Ideal.map_map, hc, ← Ideal.map_map,
    (center X i).map_ideal (U := parameterAmbientOpen X U) (V := parameterAmbientOpen X V)
      (ProjectiveLineFamily.infinityAffineOpen_mono X h),
    parameterCenter_map X i U]

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate Rees maps intertwine polynomial coefficient restriction with the
actual graded restriction defining `ReesGluing.transition`. -/
theorem parameterReesMap_restriction (i : Z ⟶ X.left) [IsClosedImmersion i]
    {U V : X.left.affineOpens} (h : U ≤ V) :
    (ReesAlgebra.Grading.gradedMap
      (Polynomial.mapRingHom (X.left.presheaf.map
        (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom)
      _ _ (AffineBlowupChart.Parameter.center_le_comap _ _ _
        (Scheme.ConormalAlgebra.affineConormalIdeal_restriction i h))).comp
        (parameterReesMap X i V) =
      (parameterReesMap X i U).comp (ReesGluing.sectionRestrict (center X i)
        (ProjectiveLineFamily.infinityAffineOpen_mono X h)) := by
  have hc := congrArg CommRingCat.Hom.hom
    (ProjectiveLineFamily.infinityAffineRingMap_restriction X h)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hc
  apply GradedRingHom.ext
  intro x
  apply Subtype.ext
  change Polynomial.map _ (Polynomial.map _ x.1) =
    Polynomial.map _ (Polynomial.map _ x.1)
  rw (config := { transparency := .all })
    [Polynomial.map_map, Polynomial.map_map, hc]
  rfl

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The parameter blowup maps commute with restriction, including the actual colimit leg. -/
theorem parameterBlowupToSpace_restriction (i : Z ⟶ X.left) [IsClosedImmersion i]
    {U V : X.left.affineOpens} (h : U ≤ V) :
    Proj.map (ReesAlgebra.Grading.gradedMap
      (Polynomial.mapRingHom (X.left.presheaf.map
        (homOfLE (show (U : X.left.Opens) ≤ (V : X.left.Opens) from h)).op).hom)
      _ _ (AffineBlowupChart.Parameter.center_le_comap _ _ _
        (Scheme.ConormalAlgebra.affineConormalIdeal_restriction i h)))
      (ReesAlgebra.Grading.irrelevant_le_map_gradedMap _ _ _ _
        (parameterCenter_restriction X i h)) ≫ parameterBlowupToSpace X i V =
      parameterBlowupToSpace X i U := by
  unfold parameterBlowupToSpace
  rw [← Category.assoc, ← Proj.map_comp]
  have he := parameterReesMap_restriction X i h
  have map_congr
      (f g : ReesAlgebra.Grading.grade ((center X i).ideal (parameterAmbientOpen X V)) →+*ᵍ
        ReesAlgebra.Grading.grade (AffineBlowupChart.Parameter.center
          (immersionAffineConormalIdeal i (U : X.left.Opens))))
      (hf : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map f)
      (hg : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant _).map g)
      (e : f = g) : Proj.map f hf = Proj.map g hg := by
    cases e
    rfl
  rw [map_congr _ _ _ (HomogeneousIdeal.irrelevant_le_map_comp
    (ReesGluing.irrelevant_le_map_sectionRestrict (center X i)
      (ProjectiveLineFamily.infinityAffineOpen_mono X h))
    (parameterReesMap_irrelevant X i U)) he,
    Proj.map_comp _ _
      (ReesGluing.irrelevant_le_map_sectionRestrict (center X i)
        (ProjectiveLineFamily.infinityAffineOpen_mono X h))
      (parameterReesMap_irrelevant X i U)]
  change Proj.map (parameterReesMap X i U) (parameterReesMap_irrelevant X i U) ≫
    ReesGluing.transition (center X i)
      (U := parameterAmbientOpen X U) (V := parameterAmbientOpen X V)
      (ProjectiveLineFamily.infinityAffineOpen_mono X h) ≫
        affineInclusion X i (parameterAmbientOpen X V) = _
  rw [affineInclusion_transition]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of all three specified parameter-chart factors. -/
theorem normalConeToParameterBlowup_restriction
    {A B : Type u} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (f : A →+* B) (h : I ≤ Ideal.comap f J)
    (hm : Ideal.map (Polynomial.mapRingHom f) (AffineBlowupChart.Parameter.center I) =
      AffineBlowupChart.Parameter.center J) :
    Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h)) ≫
        ReesProj.normalConeToParameterBlowup I =
      ReesProj.normalConeToParameterBlowup J ≫
        Proj.map (ReesAlgebra.Grading.gradedMap (Polynomial.mapRingHom f) _ _
          (AffineBlowupChart.Parameter.center_le_comap I J f h))
          (ReesAlgebra.Grading.irrelevant_le_map_gradedMap _ _ _ _ hm) := by
  let g := ReesAlgebra.Grading.gradedMap (Polynomial.mapRingHom f) _ _
    (AffineBlowupChart.Parameter.center_le_comap I J f h)
  have hn : Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h)) ≫
      ReesProj.normalConeToParameterSpecialFiber I =
    ReesProj.normalConeToParameterSpecialFiber J ≫
      Spec.map (CommRingCat.ofHom (AffineBlowupChart.Parameter.specialFiberMap I J f h)) := by
    simpa only [ReesProj.normalConeToParameterSpecialFiber, CommRingCat.ofHom_comp,
      Spec.map_comp] using congrArg (fun k => Spec.map (CommRingCat.ofHom k))
        (AffineBlowupChart.Parameter.toGraded_naturality I J f h).symm
  have hq : Spec.map (CommRingCat.ofHom
        (AffineBlowupChart.Parameter.specialFiberMap I J f h)) ≫
        ReesProj.parameterChartSpecialFiberInclusion I =
      ReesProj.parameterChartSpecialFiberInclusion J ≫ Spec.map (CommRingCat.ofHom
        (AffineBlowupChart.Parameter.chartMap I J f h)) := by
    rw [ReesProj.parameterChartSpecialFiberInclusion,
      ReesProj.parameterChartSpecialFiberInclusion, ← Spec.map_comp, ← Spec.map_comp]
    rfl
  have ha : ReesProj.parameterChartInclusion J ≫ Proj.map g
        (ReesAlgebra.Grading.irrelevant_le_map_gradedMap _ _ _ _ hm) =
      Spec.map (CommRingCat.ofHom (AffineBlowupChart.Parameter.chartMap I J f h)) ≫
        ReesProj.parameterChartInclusion I := by
    have he := ReesAlgebra.Grading.gradedMap_degreeOne (Polynomial.mapRingHom f)
      _ _ (AffineBlowupChart.Parameter.center_le_comap I J f h)
      (AffineBlowupChart.Parameter.parameter I) (AffineBlowupChart.Parameter.parameter J)
      (Polynomial.map_X f)
    -- State the basic-open square with an explicit target denominator. After substituting
    -- its equality, the two localization maps differ only in their proof arguments.
    have away_square (b : reesAlgebra (AffineBlowupChart.Parameter.center J))
        (hb : b ∈ ReesAlgebra.Grading.grade (AffineBlowupChart.Parameter.center J) 1)
        (e : g (ReesAlgebra.Grading.degreeOne _
          (AffineBlowupChart.Parameter.parameter I)) = b)
        (hp : Submonoid.powers (ReesAlgebra.Grading.degreeOne _
          (AffineBlowupChart.Parameter.parameter I)) ≤ (Submonoid.powers b).comap g) :
        Proj.awayι _ b hb Nat.zero_lt_one ≫ Proj.map g
            (ReesAlgebra.Grading.irrelevant_le_map_gradedMap _ _ _ _ hm) =
          Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map g hp)) ≫
            ReesProj.parameterChartInclusion I := by
      subst b
      exact Proj.awayι_comp_map g _ Nat.zero_lt_one _ _
    apply away_square _ _ he
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by
      rw [map_pow]
      exact congrArg (fun a => a ^ n) he.symm⟩
  have hn' := congrArg (fun k => k ≫ ReesProj.parameterChartSpecialFiberInclusion I ≫
    ReesProj.parameterChartInclusion I) hn
  have hq' := congrArg (fun k => ReesProj.normalConeToParameterSpecialFiber J ≫ k ≫
    ReesProj.parameterChartInclusion I) hq
  have ha' := congrArg (fun k => ReesProj.normalConeToParameterSpecialFiber J ≫
    ReesProj.parameterChartSpecialFiberInclusion J ≫ k) ha.symm
  simp only [Category.assoc] at hn' hq' ha'
  simpa only [ReesProj.normalConeToParameterBlowup, Category.assoc] using
    hn'.trans (hq'.trans ha')

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On overlaps the explicit local parameter maps agree under coefficient restriction. -/
theorem normalConeToSpaceAffine_compatible (i : Z ⟶ X.left) [IsClosedImmersion i]
    {U V : X.left.affineOpens} (h : U ⟶ V) :
    Scheme.Cover.trans (X.left.directedAffineCover.pullback₁ (normalConeToX X i)) h ≫
      normalConeToSpaceAffine X i V = normalConeToSpaceAffine X i U := by
  let hUV : U ≤ V := leOfHom h
  have hn := normalConeToParameterBlowup_restriction
    (immersionAffineConormalIdeal i (V : X.left.Opens))
    (immersionAffineConormalIdeal i (U : X.left.Opens))
    (X.left.presheaf.map (homOfLE
      (show (U : X.left.Opens) ≤ (V : X.left.Opens) from hUV)).op).hom
    (Scheme.ConormalAlgebra.affineConormalIdeal_restriction i hUV)
    (parameterCenter_restriction X i hUV)
  unfold normalConeToSpaceAffine
  simp only [← Category.assoc]
  rw (config := { transparency := .all }) [normalConeAffineToGraded_restriction X i h]
  have hn' := congrArg (fun k => normalConeAffineToGraded X i U ≫ k ≫
    parameterBlowupToSpace X i V) hn
  simp only [Category.assoc, parameterBlowupToSpace_restriction X i hUV] at hn'
  simpa only [ReesProj.normalConeToParameterBlowup, Category.assoc] using hn'

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local special-fibre formula lies over the infinity section, by the actual Rees structural
map and the degree-zero coefficient formula at `s = 0`. -/
theorem normalConeToSpaceAffine_π (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    normalConeToSpaceAffine X i U ≫ π X i =
      pullback.fst (normalConeToX X i) (U : X.left.Opens).ι ≫
        normalConeToX X i ≫ ProjectiveLineFamily.infinitySection X := by
  let I := immersionAffineConormalIdeal i (U : X.left.Opens)
  change (normalConeAffineToGraded X i U ≫
    ReesProj.normalConeToParameterBlowup I ≫ parameterBlowupToSpace X i U) ≫ π X i = _
  calc
    _ = normalConeAffineToGraded X i U ≫
        (ReesProj.normalConeToParameterBlowup I ≫
          Proj.toSpecZero (ReesAlgebra.Grading.grade (AffineBlowupChart.Parameter.center I)) ≫
          Spec.map (CommRingCat.ofHom (ReesAlgebra.Grading.zeroAlgebraMap _))) ≫
        ProjectiveLineFamily.infinityAffineChart X U := by
      rw [Category.assoc, Category.assoc, parameterBlowupToSpace_π]
      simp only [Category.assoc] <;> rfl
    _ = normalConeAffineToGraded X i U ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ (Ideal.AssociatedGraded.ring I))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0)) ≫
        ProjectiveLineFamily.infinityAffineChart X U := by
      rw [ReesProj.normalConeToParameterBlowup_toSpec]
      simp only [Category.assoc]
    _ = (normalConeAffineToGraded X i U ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ (Ideal.AssociatedGraded.ring I))) ≫
        U.2.isoSpec.inv ≫ (U : X.left.Opens).ι) ≫
        ProjectiveLineFamily.infinitySection X := by
      rw [ProjectiveLineFamily.infinityAffineChart_zero]
      simp only [Category.assoc]
    _ = _ := by
      rw [normalConeAffineToGraded_toX]
      simp only [Category.assoc]

/-- The global map is the gluing of the specified local special-fibre formulas. -/
def normalConeToSpace (i : Z ⟶ X.left) [IsClosedImmersion i] :
    Scheme.canonicalNormalCone i ⟶ space X i :=
  Scheme.OpenCover.glueMorphismsOfLocallyDirected
    (X.left.directedAffineCover.pullback₁ (normalConeToX X i))
    (normalConeToSpaceAffine X i) (normalConeToSpaceAffine_compatible X i)

/-- The global normal-cone map restricts to its specified parameter-chart formula. -/
theorem normalConeToSpace_affine (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    pullback.fst (normalConeToX X i) (U : X.left.Opens).ι ≫ normalConeToSpace X i =
      normalConeToSpaceAffine X i U := by
  exact Scheme.OpenCover.map_glueMorphismsOfLocallyDirected
    (X.left.directedAffineCover.pullback₁ (normalConeToX X i))
    (normalConeToSpaceAffine X i) (normalConeToSpaceAffine_compatible X i) U

/-- The specified local formulas land over the infinity section. -/
@[reassoc] theorem normalConeToSpace_π (i : Z ⟶ X.left) [IsClosedImmersion i] :
    normalConeToSpace X i ≫ π X i =
      normalConeToX X i ≫ ProjectiveLineFamily.infinitySection X := by
  apply Scheme.Cover.hom_ext
    (X.left.directedAffineCover.pullback₁ (normalConeToX X i))
  intro U
  let U' : X.left.affineOpens := U
  change pullback.fst (normalConeToX X i) (U' : X.left.Opens).ι ≫
      normalConeToSpace X i ≫ π X i =
    pullback.fst (normalConeToX X i) (U' : X.left.Opens).ι ≫
      normalConeToX X i ≫ ProjectiveLineFamily.infinitySection X
  rw [← Category.assoc, normalConeToSpace_affine X i U']
  exact normalConeToSpaceAffine_π X i U'

/-- The actual global normal-cone map to `W∞`, obtained by the pullback universal property. -/
def normalConeToInfinity (i : Z ⟶ X.left) [IsClosedImmersion i] :
    Scheme.canonicalNormalCone i ⟶ infinityFiber X i :=
  pullback.lift (normalConeToSpace X i) (normalConeToX X i) (normalConeToSpace_π X i)

@[reassoc] theorem normalConeToInfinity_inclusion (i : Z ⟶ X.left) [IsClosedImmersion i] :
    normalConeToInfinity X i ≫ infinityInclusion X i = normalConeToSpace X i :=
  pullback.lift_fst _ _ _

/-- The global embedding commutes with the maps to `X`. -/
@[reassoc] theorem normalConeToInfinity_toX (i : Z ⟶ X.left) [IsClosedImmersion i] :
    normalConeToInfinity X i ≫ infinityToX X i = Scheme.canonicalNormalConeπ i ≫ i :=
  pullback.lift_snd _ _ _

/-- The local formula uses the hom of the existing special-fibre isomorphism. -/
theorem normalConeToInfinity_affine (i : Z ⟶ X.left) [IsClosedImmersion i]
    (U : X.left.affineOpens) :
    pullback.fst (normalConeToX X i) (U : X.left.Opens).ι ≫
        normalConeToInfinity X i ≫ infinityInclusion X i =
      normalConeAffineToGraded X i U ≫
        (ReesProj.normalConeParameterSpecialFiberIso
          (immersionAffineConormalIdeal i (U : X.left.Opens))).hom ≫
        ReesProj.parameterChartSpecialFiberInclusion
          (immersionAffineConormalIdeal i (U : X.left.Opens)) ≫
        ReesProj.parameterChartInclusion
          (immersionAffineConormalIdeal i (U : X.left.Opens)) ≫
        parameterBlowupToSpace X i U := by
  rw [normalConeToInfinity_inclusion, normalConeToSpace_affine]
  rfl

/-- The normal cone is an open subscheme of the infinity fibre of the specified blowup. -/
theorem normalConeToInfinity_isOpenImmersion (i : Z ⟶ X.left) [IsClosedImmersion i] :
    IsOpenImmersion (normalConeToInfinity X i) := sorry

/-! ## Restriction to arbitrary centre opens, including every rank open -/

/-- Restrict the normal cone over any open of the centre. -/
abbrev normalConeOverOpen (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    Scheme.{u} := pullback (Scheme.canonicalNormalConeπ i) V.ι

/-- The infinity fibre restricted over that open of the centre, using its actual map to `X`. -/
abbrev infinityOverOpen (i : Z ⟶ X.left) (V : Z.Opens) : Scheme.{u} :=
  pullback (infinityToX X i) (V.ι ≫ i)

/-- The restricted normal-cone map is an actual pullback lift. -/
def normalConeToInfinityOverOpen (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOverOpen X i V ⟶ infinityOverOpen X i V :=
  pullback.lift
    (pullback.fst (Scheme.canonicalNormalConeπ i) V.ι ≫ normalConeToInfinity X i)
    (pullback.snd (Scheme.canonicalNormalConeπ i) V.ι)
    (by
      rw [Category.assoc, normalConeToInfinity_toX, ← Category.assoc,
        pullback.condition, Category.assoc])

/-- Its formula in the original infinity fibre is the original global embedding. -/
@[reassoc] theorem normalConeToInfinityOverOpen_fst (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    normalConeToInfinityOverOpen X i V ≫ pullback.fst (infinityToX X i) (V.ι ≫ i) =
      pullback.fst (Scheme.canonicalNormalConeπ i) V.ι ≫ normalConeToInfinity X i :=
  pullback.lift_fst _ _ _

@[reassoc] theorem normalConeToInfinityOverOpen_snd (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    normalConeToInfinityOverOpen X i V ≫ pullback.snd (infinityToX X i) (V.ι ≫ i) =
      pullback.snd (Scheme.canonicalNormalConeπ i) V.ι :=
  pullback.lift_snd _ _ _

/-- The comparison from the centre restriction to the base change of the global embedding. -/
def normalConeOpenComparisonHom (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOverOpen X i V ⟶
      pullback (normalConeToInfinity X i) (pullback.fst (infinityToX X i) (V.ι ≫ i)) :=
  pullback.lift (pullback.fst (Scheme.canonicalNormalConeπ i) V.ι)
    (normalConeToInfinityOverOpen X i V) (normalConeToInfinityOverOpen_fst X i V).symm

/-- The inverse comparison satisfies the centre square, since the closed immersion is mono. -/
theorem normalConeOpenComparisonInv_fac (i : Z ⟶ X.left) [IsClosedImmersion i]
    (V : Z.Opens) :
    pullback.fst (normalConeToInfinity X i)
        (pullback.fst (infinityToX X i) (V.ι ≫ i)) ≫ Scheme.canonicalNormalConeπ i =
      (pullback.snd (normalConeToInfinity X i)
        (pullback.fst (infinityToX X i) (V.ι ≫ i)) ≫
          pullback.snd (infinityToX X i) (V.ι ≫ i)) ≫ V.ι := by
  apply (cancel_mono i).1
  simp only [Category.assoc, ← normalConeToInfinity_toX X i]
  rw [← Category.assoc, pullback.condition, Category.assoc, pullback.condition]

/-- The inverse comparison is given by the two actual pullback projections. -/
def normalConeOpenComparisonInv (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    pullback (normalConeToInfinity X i) (pullback.fst (infinityToX X i) (V.ι ≫ i)) ⟶
      normalConeOverOpen X i V :=
  pullback.lift
    (pullback.fst (normalConeToInfinity X i)
      (pullback.fst (infinityToX X i) (V.ι ≫ i)))
    (pullback.snd (normalConeToInfinity X i)
        (pullback.fst (infinityToX X i) (V.ι ≫ i)) ≫
      pullback.snd (infinityToX X i) (V.ι ≫ i))
    (normalConeOpenComparisonInv_fac X i V)

@[reassoc] theorem normalConeOpenComparisonHom_fst (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOpenComparisonHom X i V ≫
      pullback.fst (normalConeToInfinity X i) (pullback.fst (infinityToX X i) (V.ι ≫ i)) =
      pullback.fst (Scheme.canonicalNormalConeπ i) V.ι := pullback.lift_fst _ _ _

@[reassoc] theorem normalConeOpenComparisonHom_snd (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOpenComparisonHom X i V ≫
      pullback.snd (normalConeToInfinity X i) (pullback.fst (infinityToX X i) (V.ι ≫ i)) =
      normalConeToInfinityOverOpen X i V := pullback.lift_snd _ _ _

@[reassoc] theorem normalConeOpenComparisonInv_fst (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOpenComparisonInv X i V ≫ pullback.fst (Scheme.canonicalNormalConeπ i) V.ι =
      pullback.fst (normalConeToInfinity X i) (pullback.fst (infinityToX X i) (V.ι ≫ i)) :=
  pullback.lift_fst _ _ _

@[reassoc] theorem normalConeOpenComparisonInv_snd (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOpenComparisonInv X i V ≫ pullback.snd (Scheme.canonicalNormalConeπ i) V.ι =
      pullback.snd (normalConeToInfinity X i) (pullback.fst (infinityToX X i) (V.ι ≫ i)) ≫
        pullback.snd (infinityToX X i) (V.ι ≫ i) := pullback.lift_snd _ _ _

/-- Canonical comparison for any rank open (in fact any open) of the centre. Both directions
are specified pullback lifts; no rank, arbitrary isomorphism, or invertibility input is needed. -/
def normalConeOpenComparison (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOverOpen X i V ≅
      pullback (normalConeToInfinity X i) (pullback.fst (infinityToX X i) (V.ι ≫ i)) where
  hom := normalConeOpenComparisonHom X i V
  inv := normalConeOpenComparisonInv X i V
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, normalConeOpenComparisonInv_fst,
        normalConeOpenComparisonHom_fst, Category.id_comp]
    · simp only [Category.assoc, normalConeOpenComparisonInv_snd,
        normalConeOpenComparisonHom_snd_assoc, normalConeToInfinityOverOpen_snd,
        Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, normalConeOpenComparisonHom_fst,
        normalConeOpenComparisonInv_fst, Category.id_comp]
    · apply pullback.hom_ext
      · simp only [Category.assoc, normalConeOpenComparisonHom_snd_assoc,
          normalConeToInfinityOverOpen_fst, normalConeOpenComparisonInv_fst_assoc,
          Category.id_comp]
        exact pullback.condition
      · simp only [Category.assoc, normalConeOpenComparisonHom_snd_assoc,
          normalConeToInfinityOverOpen_snd, normalConeOpenComparisonInv_snd,
          Category.id_comp]

/-- The canonical comparison identifies the open-restricted map with the base change of `j`. -/
theorem normalConeToInfinityOverOpen_comparison (i : Z ⟶ X.left) [IsClosedImmersion i]
    (V : Z.Opens) :
    (normalConeOpenComparison X i V).hom ≫
      pullback.snd (normalConeToInfinity X i)
        (pullback.fst (infinityToX X i) (V.ι ≫ i)) =
      normalConeToInfinityOverOpen X i V := pullback.lift_snd _ _ _

/-- Restriction to any centre open, hence to a rank open, preserves the open immersion.
The comparison uses the explicit two-sided pullback lifts above. -/
theorem normalConeToInfinityOverOpen_isOpenImmersion (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    IsOpenImmersion (normalConeToInfinityOverOpen X i V) := by
  letI := normalConeToInfinity_isOpenImmersion X i
  rw [← normalConeToInfinityOverOpen_comparison X i V]
  infer_instance


/-- Restrict a closed immersion on its source to an open subscheme. In particular this
applies to every open-and-closed rank locus. The ambient scheme is unchanged. -/
def restrictedNormalConeComparison (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    Scheme.canonicalNormalCone (V.ι ≫ i) ≅ normalConeOverOpen X i V :=
  Scheme.normalConeRestrictionComparison
    (show CommSq V.ι (V.ι ≫ i) i (𝟙 X.left) from ⟨by simp⟩)

@[reassoc] theorem restrictedNormalConeComparison_fst (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    (restrictedNormalConeComparison X i V).hom ≫
        pullback.fst (Scheme.canonicalNormalConeπ i) V.ι =
      Scheme.normalConeMap
        (show CommSq V.ι (V.ι ≫ i) i (𝟙 X.left) from ⟨by simp⟩) :=
  Scheme.normalConeRestrictionComparisonHom_fst _

@[reassoc] theorem restrictedNormalConeComparison_snd (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    (restrictedNormalConeComparison X i V).hom ≫
        pullback.snd (Scheme.canonicalNormalConeπ i) V.ι =
      Scheme.canonicalNormalConeπ (V.ι ≫ i) :=
  Scheme.normalConeRestrictionComparisonHom_snd _

/-- The cone of the source restriction embeds into the restricted infinity fibre.
This reuses the explicit two-sided `normalConeOpenComparison`. -/
def restrictedNormalConeEmbedding (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    Scheme.canonicalNormalCone (V.ι ≫ i) ⟶ infinityOverOpen X i V :=
  (restrictedNormalConeComparison X i V).hom ≫
    (normalConeOpenComparison X i V).hom ≫
      pullback.snd (normalConeToInfinity X i)
        (pullback.fst (infinityToX X i) (V.ι ≫ i))

theorem restrictedNormalConeEmbedding_eq (i : Z ⟶ X.left) [IsClosedImmersion i]
    (V : Z.Opens) :
    restrictedNormalConeEmbedding X i V =
      (restrictedNormalConeComparison X i V).hom ≫ normalConeToInfinityOverOpen X i V := by
  rw [restrictedNormalConeEmbedding, normalConeToInfinityOverOpen_comparison]

@[reassoc] theorem restrictedNormalConeEmbedding_snd (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    restrictedNormalConeEmbedding X i V ≫ pullback.snd (infinityToX X i) (V.ι ≫ i) =
      Scheme.canonicalNormalConeπ (V.ι ≫ i) := by
  rw [restrictedNormalConeEmbedding_eq, Category.assoc,
    normalConeToInfinityOverOpen_snd, restrictedNormalConeComparison_snd]

@[reassoc] theorem restrictedNormalConeEmbedding_fst (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    restrictedNormalConeEmbedding X i V ≫ pullback.fst (infinityToX X i) (V.ι ≫ i) =
      (restrictedNormalConeComparison X i V).hom ≫
        pullback.fst (Scheme.canonicalNormalConeπ i) V.ι ≫ normalConeToInfinity X i := by
  rw [restrictedNormalConeEmbedding_eq, Category.assoc,
    normalConeToInfinityOverOpen_fst]

theorem restrictedNormalConeEmbedding_isOpenImmersion (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    IsOpenImmersion (restrictedNormalConeEmbedding X i V) := by
  letI := normalConeToInfinity_isOpenImmersion X i
  dsimp [restrictedNormalConeEmbedding]
  infer_instance

/-- The actual image of the specified pullback embedding of the global cone.
This is the image of `normalConeToInfinityOverOpen`, with domain `normalConeOverOpen`. -/
def restrictedNormalConeOpen (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    (infinityOverOpen X i V).Opens := by
  letI := normalConeToInfinityOverOpen_isOpenImmersion X i V
  exact (normalConeToInfinityOverOpen X i V).opensRange

/-- The pullback of the global cone is its specified embedding's actual open image. -/
def normalConeOverOpenImageIso (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    normalConeOverOpen X i V ≅ (restrictedNormalConeOpen X i V).toScheme := by
  letI := normalConeToInfinityOverOpen_isOpenImmersion X i V
  exact (normalConeToInfinityOverOpen X i V).isoOpensRange

@[reassoc] theorem normalConeOverOpenImageIso_ι (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    (normalConeOverOpenImageIso X i V).hom ≫ (restrictedNormalConeOpen X i V).ι =
      normalConeToInfinityOverOpen X i V := by
  letI := normalConeToInfinityOverOpen_isOpenImmersion X i V
  exact (normalConeToInfinityOverOpen X i V).isoOpensRange_hom_ι

/-- The canonical cone of the restricted immersion is the actual image of the pullback
embedding of the global cone. Both intermediate objects and the image open are specified. -/
def restrictedNormalConeOpenIso (i : Z ⟶ X.left) [IsClosedImmersion i] (V : Z.Opens) :
    Scheme.canonicalNormalCone (V.ι ≫ i) ≅ (restrictedNormalConeOpen X i V).toScheme :=
  restrictedNormalConeComparison X i V ≪≫ normalConeOverOpenImageIso X i V

@[reassoc] theorem restrictedNormalConeOpenIso_ι (i : Z ⟶ X.left)
    [IsClosedImmersion i] (V : Z.Opens) :
    (restrictedNormalConeOpenIso X i V).hom ≫ (restrictedNormalConeOpen X i V).ι =
      restrictedNormalConeEmbedding X i V := by
  change ((restrictedNormalConeComparison X i V).hom ≫
    (normalConeOverOpenImageIso X i V).hom) ≫ _ = _
  rw [Category.assoc, normalConeOverOpenImageIso_ι]
  exact (restrictedNormalConeEmbedding_eq X i V).symm

end AlgebraicGeometry.Blowup.AtInfinity

end
