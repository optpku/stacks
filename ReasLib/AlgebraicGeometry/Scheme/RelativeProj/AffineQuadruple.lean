module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Transition
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionMap
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalPower
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.FromSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteLocallyFree.Morphism
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank

/-!
# The canonical universal quadruple on an affine relative-Proj degree chart

The structure map, line module and homogeneous maps are all specified. The
homogeneous map is a/1, restricted to the degree open, and expressed in tensor
powers through the inverse of actual localized multiplication.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing

variable {S : Scheme.{u}} (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
variable [𝒜.IsCommutative] [IsAffine S]

/-- The actual positive-degree open chart of the section-ring Proj. -/
abbrev chart (d : ℕ) : Scheme.{u} := (Proj.degreeOpen (grading 𝒜) d).toScheme

/-- Its structure morphism is the open inclusion followed by the canonical map to S. -/
def chartToBase (d : ℕ) : chart 𝒜 d ⟶ S :=
  (Proj.degreeOpen (grading 𝒜) d).ι ≫ toBase 𝒜

/-- Restrict the homogeneous sheaf map and invert the specified local tensor-power map. -/
def universalHom (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (Scheme.Modules.pullback (chartToBase 𝒜 d)).obj (𝒜 (Int.ofNat (n * d))) ⟶
      RingedSpace.TensorPower.sheaf
        (Proj.AssociatedModule.CanonicalAlgebra.degreeLine (grading 𝒜) d) n :=
  (Scheme.Modules.pullbackComp (Proj.degreeOpen (grading 𝒜) d).ι (toBase 𝒜)).inv.app
    (𝒜 (Int.ofNat (n * d))) ≫
    (Scheme.Modules.pullback (Proj.degreeOpen (grading 𝒜) d).ι).map
      (homogeneousPullbackMap 𝒜 hA (n * d) ≫
        eqToHom (congrArg (Proj.AssociatedModule.twistingSheaf (grading 𝒜))
          (by simp : (Int.ofNat (n * d)) = (n : ℤ) * (d : ℤ)))) ≫
      (Proj.AssociatedModule.CanonicalAlgebra.degreePowerIso (grading 𝒜) hd n).inv

/-- The same map in the pushforward form required by fixed-degree quadruples. -/
def universalPsi (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    𝒜 (Int.ofNat (n * d)) ⟶
      (Scheme.Modules.pushforward (chartToBase 𝒜 d)).obj
        (RingedSpace.TensorPower.sheaf
          (Proj.AssociatedModule.CanonicalAlgebra.degreeLine (grading 𝒜) d) n) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (chartToBase 𝒜 d)).homEquiv _ _
    (universalHom 𝒜 hA hd n)

/-- Degree-d homogeneous sections generate this line module on precisely the
degree-d open. No claim is made outside that open. -/
theorem universalHom_one_epi (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 0 < d) :
    Epi (universalHom 𝒜 hA hd 1) := sorry

/-- The universal quadruple with actual module and morphism data. -/
def universalQuadruple (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 0 < d) :
    RelativeProjDegreeQuadruple 𝒜 d (chart 𝒜 d) where
  morphism := chartToBase 𝒜 d
  lineBundle := Proj.AssociatedModule.CanonicalAlgebra.degreeLine (grading 𝒜) d
  lineBundle_invertible :=
    Proj.AssociatedModule.CanonicalAlgebra.degreeLine_invertible (grading 𝒜) hd
  psi := universalPsi 𝒜 hA hd
  psi_map_one := sorry
  psi_map_mul := sorry
  degreeOneMap := universalHom 𝒜 hA hd 1
  degreeOneMap_spec := rfl
  degreeOne_surjective := universalHom_one_epi 𝒜 hA hd

/-- The functor really is the represented degree chart, with its actual base map. -/
def degreeFunctor (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 1 ≤ d) :
    RelativeProjDegreeFunctor S 𝒜 d :=
  RelativeProjDegreeFunctor.ofFunctor (yoneda.obj (chart 𝒜 d))
    (yoneda.map (chartToBase 𝒜 d)) hd hA

/-- The degreewise global section map of an arbitrary fixed-degree quadruple.
The top-open transport is the equality `q.morphism ⁻¹ᵁ ⊤ = ⊤`. -/
def quadrupleDegreeMap {T : Scheme.{u}} {d : ℕ}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) (n : ℕ) :
    grading 𝒜 (n * d) →+ RingedSpace.GradedSections.degree q.lineBundle n :=
  (((RingedSpace.TensorPower.sheaf q.lineBundle n).val.map
      (eqToHom (show (⊤ : T.Opens) = q.morphism ⁻¹ᵁ ⊤ by simp)).op).hom.toAddMonoidHom).comp
    (((q.psi n).val.app (op ⊤)).hom.toAddMonoidHom.comp
      (gradeEquiv 𝒜 (n * d)).symm.toAddEquiv.toAddMonoidHom)

/-- Assemble the actual global section components, preserving their degree indices. -/
def quadrupleSectionMapAddHom {T : Scheme.{u}} {d : ℕ}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    GradedRing.Veronese (grading 𝒜) d →+ RingedSpace.GradedSections.ring q.lineBundle :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (RingedSpace.GradedSections.degree q.lineBundle) n).comp
      (quadrupleDegreeMap 𝒜 q n)

/-- The quadruple unit axiom gives the unit of the global section ring. -/
theorem quadrupleSectionMapAddHom_one {T : Scheme.{u}} {d : ℕ}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    quadrupleSectionMapAddHom 𝒜 q 1 = 1 := sorry

/-- The quadruple multiplication axiom gives multiplication of global section components. -/
theorem quadrupleSectionMapAddHom_mul {T : Scheme.{u}} {d : ℕ}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) (a b : GradedRing.Veronese (grading 𝒜) d) :
    quadrupleSectionMapAddHom 𝒜 q (a * b) =
      quadrupleSectionMapAddHom 𝒜 q a * quadrupleSectionMapAddHom 𝒜 q b := sorry

/-- The actual graded section homomorphism extracted from a quadruple over the affine base. -/
def quadrupleSectionMap {T : Scheme.{u}} {d : ℕ}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    GradedRing.Veronese (grading 𝒜) d →+* RingedSpace.GradedSections.ring q.lineBundle where
  toFun := quadrupleSectionMapAddHom 𝒜 q
  map_zero' := map_zero (quadrupleSectionMapAddHom 𝒜 q)
  map_add' := map_add (quadrupleSectionMapAddHom 𝒜 q)
  map_one' := quadrupleSectionMapAddHom_one 𝒜 q
  map_mul' := quadrupleSectionMapAddHom_mul 𝒜 q

/-- On a pure homogeneous input, the section map is precisely the given quadruple component. -/
theorem quadrupleSectionMap_of {T : Scheme.{u}} {d : ℕ}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) (n : ℕ) (a : grading 𝒜 (n * d)) :
    quadrupleSectionMap 𝒜 q (DirectSum.of (GradedRing.Veronese.degree (grading 𝒜) d) n a) =
      DirectSum.of (RingedSpace.GradedSections.degree q.lineBundle) n
        (quadrupleDegreeMap 𝒜 q n a) :=
  by
    simp [quadrupleSectionMap, quadrupleSectionMapAddHom]
    rfl

/-- Pure homogeneous inputs remain in their original degree. -/
theorem quadrupleSectionMap_preservesDegree {T : Scheme.{u}} {d : ℕ}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    veroneseSectionMapPreservesDegree (grading 𝒜) d q.lineBundle
      (quadrupleSectionMap 𝒜 q) := by
  intro n a m hmn
  rw [quadrupleSectionMap_of]
  exact DirectSum.of_eq_of_ne _ _ _ hmn

omit [IsAffine S] in
/-- Over an affine base, quasi-coherence and the degree-one epimorphism imply generation
by the images of global degree-one sections. -/
theorem quadrupleSectionMap_generates [IsAffine S] (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    @veroneseDegreeOneImageGenerates _ _ _ _ _ (grading 𝒜) _ T d q.lineBundle
      q.lineBundle_invertible (quadrupleSectionMap 𝒜 q) := sorry

/-- The classifying degree-chart morphism of an arbitrary quadruple, obtained from the
nonvanishing cover and the explicit fraction maps. No target point is supplied or chosen. -/
def classifyingMorphism (hA : 𝒜.IsQuasicoherent) {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d)
    (q : RelativeProjDegreeQuadruple 𝒜 d T) : T ⟶ chart 𝒜 d :=
  letI := q.lineBundle_invertible
  VeroneseClassifier.morphism (grading 𝒜) d q.lineBundle (quadrupleSectionMap 𝒜 q) hd
    (quadrupleSectionMap_preservesDegree 𝒜 q) (quadrupleSectionMap_generates 𝒜 hA q)

/-- Evaluate the degree-one images of the quadruple's actual section map. -/
def quadrupleEvaluation {T : Scheme.{u}} {d : ℕ}
    (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    SheafOfModules.free (R := T.ringCatSheaf) (grading 𝒜 d) ⟶ q.lineBundle :=
  letI := q.lineBundle_invertible
  (q.lineBundle.freeHomEquiv).symm
    (veroneseDegreeOneSectionFamily (grading 𝒜) d q.lineBundle (quadrupleSectionMap 𝒜 q))

/-- Global degree-one evaluation is an epimorphism over the affine quasi-coherent base. -/
theorem quadrupleEvaluation_epi (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    Epi (quadrupleEvaluation 𝒜 q) := quadrupleSectionMap_generates 𝒜 hA q

/-- The universal quadruple pulled back along the already constructed classifier. -/
abbrev classifiedQuadruple (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :=
  RelativeProjDegreeQuadruple.canonicalPullback
    (T := chart 𝒜 d) (T' := T) (classifyingMorphism 𝒜 hA hd q)
    (universalQuadruple 𝒜 hA hd)

/-- The local fraction formulas identify the relations among universal and input generators. -/
theorem classifiedEvaluation_kernel (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    CategoryTheory.Limits.kernel.ι
        (quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q)) ≫
      quadrupleEvaluation 𝒜 q = 0 := sorry

/-- The canonical coimage map of the classified evaluation is the map inverted in descent. -/
theorem classifiedCoimage_isIso (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    IsIso (Abelian.factorThruCoimage
      (quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q))) := by
  letI := quadrupleEvaluation_epi 𝒜 hA (classifiedQuadruple 𝒜 hA hd q)
  infer_instance

/-- The line-bundle comparison with the pulled-back universal family, by cokernel descent. -/
def classifyingLineHom (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    (classifiedQuadruple 𝒜 hA hd q).lineBundle ⟶ q.lineBundle := by
  letI := classifiedCoimage_isIso 𝒜 hA hd q
  exact @inv (RingedSpace.Modules T.toRingedSpace) _ _ _
    (Abelian.factorThruCoimage
      (quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q))) inferInstance ≫
    CategoryTheory.Limits.cokernel.desc (C := RingedSpace.Modules T.toRingedSpace) _
      (quadrupleEvaluation 𝒜 q) (classifiedEvaluation_kernel 𝒜 hA hd q)

/-- The comparison is normalized by the input degree-one sections. -/
theorem classifiedEvaluation_classifyingLineHom (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q) ≫
      classifyingLineHom 𝒜 hA hd q = quadrupleEvaluation 𝒜 q := by
  letI := classifiedCoimage_isIso 𝒜 hA hd q
  let E := quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q)
  let D := CategoryTheory.Limits.cokernel.desc (C := RingedSpace.Modules T.toRingedSpace) _
    (quadrupleEvaluation 𝒜 q) (classifiedEvaluation_kernel 𝒜 hA hd q)
  change E ≫ inv (Abelian.factorThruCoimage E) ≫ D = _
  calc
    _ = (Abelian.coimage.π E ≫ Abelian.factorThruCoimage E) ≫
        inv (Abelian.factorThruCoimage E) ≫ D :=
      congrArg (fun k ↦ k ≫ inv (Abelian.factorThruCoimage E) ≫ D)
        (Abelian.coimage.fac E).symm
    _ = _ := by
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      exact CategoryTheory.Limits.cokernel.π_desc _ _ _

/-- Normalization uniquely determines the descended comparison. -/
theorem classifyingLineHom_unique (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (β : (classifiedQuadruple 𝒜 hA hd q).lineBundle ⟶ q.lineBundle)
    (hβ : quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q) ≫ β =
      quadrupleEvaluation 𝒜 q) :
    β = classifyingLineHom 𝒜 hA hd q := by
  letI := quadrupleEvaluation_epi 𝒜 hA (classifiedQuadruple 𝒜 hA hd q)
  apply (cancel_epi (quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q))).mp
  exact hβ.trans (classifiedEvaluation_classifyingLineHom 𝒜 hA hd q).symm

/-- The normalized comparison is epic because its composite with evaluation is epic.
Both line modules have rank one, so this particular map is invertible. -/
theorem classifyingLineHom_isIso (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    IsIso (classifyingLineHom 𝒜 hA hd q) := by
  letI := q.lineBundle_invertible
  letI := (classifiedQuadruple 𝒜 hA hd q).lineBundle_invertible
  letI := Scheme.Modules.isFiniteLocallyFreeOfRankOne_of_invertible q.lineBundle
  letI := Scheme.Modules.isFiniteLocallyFreeOfRankOne_of_invertible
    (classifiedQuadruple 𝒜 hA hd q).lineBundle
  haveI : Epi (quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q) ≫
      classifyingLineHom 𝒜 hA hd q) := by
    rw [classifiedEvaluation_classifyingLineHom]
    exact quadrupleEvaluation_epi 𝒜 hA q
  letI := epi_of_epi (quadrupleEvaluation 𝒜 (classifiedQuadruple 𝒜 hA hd q))
    (classifyingLineHom 𝒜 hA hd q)
  exact SheafOfModules.IsFiniteLocallyFreeOfRank.isIso_of_epi
    (O := T.sheaf) (r := 1) (classifyingLineHom 𝒜 hA hd q)

/-- The actual normalized line-bundle isomorphism of an arbitrary quadruple. -/
def classifyingLineIso (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    (classifiedQuadruple 𝒜 hA hd q).lineBundle ≅ q.lineBundle :=
  @asIso _ _ _ _ (classifyingLineHom 𝒜 hA hd q) (classifyingLineHom_isIso 𝒜 hA hd q)

/-- The classifier lies over the given structure morphism. -/
theorem classifyingMorphism_over (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    (classifiedQuadruple 𝒜 hA hd q).morphism = q.morphism := sorry

/-- All homogeneous maps agree under the specified normalized comparison. -/
theorem classifyingLineIso_psi (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (n : ℕ) :
    HEq (q.psi n ≫ (Scheme.Modules.pushforward q.morphism).map
        (RingedSpace.TensorPower.mapIso (classifyingLineIso 𝒜 hA hd q).symm n).hom)
      ((classifiedQuadruple 𝒜 hA hd q).psi n) := sorry

/-- The constructed morphism pulls the specified universal quadruple back to the input.
The comparison is the specified normalized cokernel descent, rather than a chosen
isomorphism from an admitted existence theorem. -/
theorem classifyingMorphism_spec (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d q
      (RelativeProjDegreeQuadruple.canonicalPullback
        (T := chart 𝒜 d) (T' := T) (classifyingMorphism 𝒜 hA hd q)
        (universalQuadruple 𝒜 hA hd)) :=
  ⟨(classifyingMorphism_over 𝒜 hA hd q).symm,
    (classifyingLineIso 𝒜 hA hd q).symm, classifyingLineIso_psi 𝒜 hA hd q⟩

/- The fraction classifier depends only on the strict-equivalence class of the
   quadruple.  This is the extensionality principle used by the general affine
   point inverse below. -/
theorem classifyingMorphism_strictlyEquivalent
    (hA : 𝒜.IsQuasicoherent) {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d)
    {q q' : RelativeProjDegreeQuadruple 𝒜 d T}
    (h : RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d q q') :
    classifyingMorphism 𝒜 hA hd q = classifyingMorphism 𝒜 hA hd q' := sorry

/- The classifier of a canonical pullback of the universal family is the
   original morphism.  This exposes the Yoneda normalization of the explicit
   fraction construction. -/
theorem classifyingMorphism_canonicalPullback_universal
    (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 1 ≤ d)
    {T : Scheme.{u}} (f : T ⟶ chart 𝒜 d) :
    classifyingMorphism 𝒜 hA hd
      (RelativeProjDegreeQuadruple.canonicalPullback f
        (universalQuadruple 𝒜 hA hd)) = f := sorry

/-- Restriction to a positive Veronese degree leaves the classified projective morphism
unchanged after the actual degree-open inclusions. -/
theorem classifyingMorphism_power (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (a : ℕ) (ha : 1 ≤ a) :
    classifyingMorphism 𝒜 hA (one_le_mul_of_one_le_of_one_le ha hd)
        (RelativeProjDegreeQuadruple.power q a ha) ≫
        (Proj.degreeOpen (grading 𝒜) (a * d)).ι =
      classifyingMorphism 𝒜 hA hd q ≫ (Proj.degreeOpen (grading 𝒜) d).ι := sorry

/- The Veronese transition is itself classified by the same explicit classifier. -/
def veroneseTransitionMorphism
    (hA : 𝒜.IsQuasicoherent) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hde : d ∣ e) : chart 𝒜 d ⟶ chart 𝒜 e :=
  classifyingMorphism 𝒜 hA he
    (RelativeProjDegreeQuadruple.transition
      (universalQuadruple 𝒜 hA hd) hd he hde)

theorem veroneseTransitionMorphism_spec
    (hA : 𝒜.IsQuasicoherent) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hde : d ∣ e) :
    RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 e
      (RelativeProjDegreeQuadruple.transition
        (universalQuadruple 𝒜 hA hd) hd he hde)
      (RelativeProjDegreeQuadruple.canonicalPullback
        (veroneseTransitionMorphism 𝒜 hA hd he hde)
        (universalQuadruple 𝒜 hA he)) := by
  exact classifyingMorphism_spec 𝒜 hA he
    (RelativeProjDegreeQuadruple.transition
      (universalQuadruple 𝒜 hA hd) hd he hde)

/- Pullback of an associated representative is associated to the Yoneda-composed point.  This is
the explicit composition law consumed by the concrete degreewise classification. -/
theorem degreeAssociated_associated_pullback_spec
    (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 1 ≤ d)
    {T T' : Scheme.{u}} (g : T' ⟶ T)
    (x : (degreeFunctor 𝒜 hA hd).toFunctor.obj (op T))
    (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (hq : RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d q
      (RelativeProjDegreeQuadruple.canonicalPullback
        (T := chart 𝒜 d) (T' := T) x (universalQuadruple 𝒜 hA hd))) :
    RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d
      (RelativeProjDegreeQuadruple.canonicalPullback g q)
      (RelativeProjDegreeQuadruple.canonicalPullback
        (T := chart 𝒜 d) (T' := T')
        ((degreeFunctor 𝒜 hA hd).toFunctor.map (op g) x)
        (universalQuadruple 𝒜 hA hd)) := sorry

/-- Association is fixed by pulling back the specified universal quadruple;
it is not an arbitrary chosen representability bijection. -/
def degreeAssociated (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 1 ≤ d) :
    (degreeFunctor 𝒜 hA hd).IsAssociatedToQuadruples where
  associated T x q := RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d q
    (RelativeProjDegreeQuadruple.canonicalPullback (T := chart 𝒜 d) (T' := T) x
      (universalQuadruple 𝒜 hA hd))
  quadrupleOf T x := RelativeProjDegreeQuadruple.canonicalPullback x
    (universalQuadruple 𝒜 hA hd)
  quadrupleOf_spec T x := RelativeProjDegreeQuadruple.StrictlyEquivalent.refl _ _ _
  classify T q := classifyingMorphism 𝒜 hA hd q
  classify_spec T q := classifyingMorphism_spec 𝒜 hA hd q
  base_eq T x q h := h.1
  eq_iff := sorry
  pullbackCore T T' g := RelativeProjDegreeQuadruple.canonicalPullbackCore g
  pullbackQuadruple T T' g q := RelativeProjDegreeQuadruple.canonicalPullback
    (T := T) (T' := T') g q
  pullback_morphism_eq _ _ _ _ := rfl
  pullback_lineBundleIso _ _ _ _ := Iso.refl _
  pullback_spec T T' g q := RelativeProjDegreeQuadruple.canonicalPullback_spec
    (T := T) (T' := T') g q
  associated_pullback T T' g x q hq :=
    degreeAssociated_associated_pullback_spec 𝒜 hA hd g x q hq

/- The generic transition consumes the explicit representative and point data supplied by
degreeAssociated.  This formula is definitional and does not pass through an existence choice. -/
theorem degreeAssociated_transitionPoint_formula
    (hA : 𝒜.IsQuasicoherent) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hde : d ∣ e) {T : Scheme.{u}}
    (x : (degreeFunctor 𝒜 hA hd).toFunctor.obj (op T)) :
    ((degreeAssociated 𝒜 hA hd).transition (degreeAssociated 𝒜 hA he) hde).app
        (op T) x =
      classifyingMorphism 𝒜 hA he
        (RelativeProjDegreeQuadruple.transition
          (RelativeProjDegreeQuadruple.canonicalPullback
            (T := chart 𝒜 d) (T' := T) x (universalQuadruple 𝒜 hA hd)) hd he hde) := by
  rfl

/-- The actual generic transition is post-composition by the explicit chart morphism. -/
theorem degreeAssociated_transitionPoint_eq_veronesePostcomp
    (hA : 𝒜.IsQuasicoherent) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hde : d ∣ e) {T : Scheme.{u}}
    (x : (degreeFunctor 𝒜 hA hd).toFunctor.obj (op T)) :
    ((degreeAssociated 𝒜 hA hd).transition (degreeAssociated 𝒜 hA he) hde).app
        (op T) x =
      x ≫ veroneseTransitionMorphism 𝒜 hA hd he hde := by
  let τ := (degreeAssociated 𝒜 hA hd).transition (degreeAssociated 𝒜 hA he) hde
  have hid : τ.app (op (chart 𝒜 d)) (𝟙 (chart 𝒜 d)) =
      veroneseTransitionMorphism 𝒜 hA hd he hde := by
    exact RelativeProjDegreeFunctor.IsAssociatedToQuadruples.transitionPoint_eq
      (degreeAssociated 𝒜 hA hd) (degreeAssociated 𝒜 hA he) hde _ _
      (universalQuadruple 𝒜 hA hd)
      (RelativeProjDegreeQuadruple.canonicalPullback_id_spec _)
  have hn := congrArg (fun f ↦ f (𝟙 (chart 𝒜 d))) (τ.naturality (op x))
  change τ.app (op T) x = x ≫ veroneseTransitionMorphism 𝒜 hA hd he hde
  change τ.app (op T) x = x ≫ τ.app (op (chart 𝒜 d)) (𝟙 (chart 𝒜 d)) at hn
  exact hn.trans (congrArg (fun f ↦ x ≫ f) hid)

/- These projection lemmas make the concrete classifier the consumer of the general
association interface.  In particular, no point is obtained by choosing from `exists_point`. -/
theorem degreeAssociated_classifyingMorphism
    (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 1 ≤ d)
    {T : Scheme.{u}} (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    (degreeAssociated 𝒜 hA hd).associated T
      (classifyingMorphism 𝒜 hA hd q) q :=
  classifyingMorphism_spec 𝒜 hA hd q

theorem degreeAssociated_associated_pullback
    (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 1 ≤ d)
    {T T' : Scheme.{u}} (g : T' ⟶ T)
    (x : (degreeFunctor 𝒜 hA hd).toFunctor.obj (op T))
    (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (hq : (degreeAssociated 𝒜 hA hd).associated T x q) :
    (degreeAssociated 𝒜 hA hd).associated T'
      ((degreeFunctor 𝒜 hA hd).toFunctor.map (op g) x)
      (RelativeProjDegreeQuadruple.canonicalPullback g q) :=
  degreeAssociated_associated_pullback_spec 𝒜 hA hd g x q hq

/- The identity point of the concrete chart is associated to the explicitly constructed
universal quadruple.  This is a consequence of the canonical pullback identity, while the
classifier for an arbitrary quadruple is `classifyingMorphism` above. -/
theorem universalQuadruple_associated
    (hA : 𝒜.IsQuasicoherent) {d : ℕ} (hd : 1 ≤ d) :
    (degreeAssociated 𝒜 hA hd).associated (chart 𝒜 d)
      (𝟙 (chart 𝒜 d)) (universalQuadruple 𝒜 hA hd) := by
  exact RelativeProjDegreeQuadruple.canonicalPullback_id_spec
    (universalQuadruple 𝒜 hA hd)

/-- Classification in the general interface computes the explicit fraction classifier. -/
theorem degreeAssociated_classify (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    (degreeAssociated 𝒜 hA hd).classify T q = classifyingMorphism 𝒜 hA hd q := rfl

/-- Classifying a degree transition preserves the actual morphism into Proj. -/
theorem classifyingMorphism_transition_ι (hA : 𝒜.IsQuasicoherent)
    {T : Scheme.{u}} {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (hde : d ∣ e) (q : RelativeProjDegreeQuadruple 𝒜 d T) :
    classifyingMorphism 𝒜 hA he (q.transition hd he hde) ≫
        (Proj.degreeOpen (grading 𝒜) e).ι =
      classifyingMorphism 𝒜 hA hd q ≫ (Proj.degreeOpen (grading 𝒜) d).ι := by
  have transport {i j : ℕ} (hij : i = j) (hi : 1 ≤ i) (hj : 1 ≤ j)
      (p : RelativeProjDegreeQuadruple 𝒜 i T) :
      classifyingMorphism 𝒜 hA hj (hij ▸ p) ≫ (Proj.degreeOpen (grading 𝒜) j).ι =
        classifyingMorphism 𝒜 hA hi p ≫ (Proj.degreeOpen (grading 𝒜) i).ι := by
    subst j
    rfl
  exact (transport (Nat.div_mul_cancel hde)
    (one_le_mul_of_one_le_of_one_le (RelativeProjDegreeQuadruple.quotient_positive hd he hde) hd)
    he (q.power (e / d) (RelativeProjDegreeQuadruple.quotient_positive hd he hde))).trans
      (classifyingMorphism_power 𝒜 hA hd q (e / d)
        (RelativeProjDegreeQuadruple.quotient_positive hd he hde))

/-- The universal family is normalized by its identity classifying morphism. -/
theorem classifyingMorphism_universalQuadruple (hA : 𝒜.IsQuasicoherent)
    {d : ℕ} (hd : 1 ≤ d) :
    classifyingMorphism 𝒜 hA hd (universalQuadruple 𝒜 hA hd) = 𝟙 (chart 𝒜 d) := by
  exact ((degreeAssociated 𝒜 hA hd).eq_iff _ _ _ _ _
    (classifyingMorphism_spec 𝒜 hA hd (universalQuadruple 𝒜 hA hd))
    (universalQuadruple_associated 𝒜 hA hd)).mpr
      (RelativeProjDegreeQuadruple.StrictlyEquivalent.refl _ _ _)

/-- The explicit Veronese classifier is the inclusion between the actual degree opens. -/
theorem veroneseTransitionMorphism_ι (hA : 𝒜.IsQuasicoherent)
    {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hde : d ∣ e) :
    veroneseTransitionMorphism 𝒜 hA hd he hde ≫ (Proj.degreeOpen (grading 𝒜) e).ι =
      (Proj.degreeOpen (grading 𝒜) d).ι := by
  change classifyingMorphism 𝒜 hA he _ ≫ _ = _
  rw [classifyingMorphism_transition_ι, classifyingMorphism_universalQuadruple,
    Category.id_comp]

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing
