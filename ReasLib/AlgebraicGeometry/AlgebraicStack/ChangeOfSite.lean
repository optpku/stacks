module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChosenFppf
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChosenFppf.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.ChangeOfSite
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver

/-!
# Preservation of geometric stack properties under enlargement of big sites
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v uX vX uY vY

namespace AlgebraicGeometry.ChosenBigFppfSite

variable (𝒮 𝒯 : ChosenBigFppfSite.{u, v})
variable (inclusion : 𝒮.carrier ⥤ 𝒯.carrier)
variable (e : inclusion ⋙ 𝒯.toScheme ≅ 𝒮.toScheme) (S : 𝒮.carrier)
variable [hFull : inclusion.Full] [hFaithful : inclusion.Faithful]
variable [hLimits : PreservesLimitsOfShape WalkingCospan inclusion]
variable [hContinuous : (Over.post (X := S) inclusion).IsContinuous
  (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))]
variable [hCocontinuous : (Over.post (X := S) inclusion).IsCocontinuous
  (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))]
variable [hSheafify : HasWeakSheafify (𝒮.bigTopology S) (Type (max u v))]
variable [hSheafify' : HasWeakSheafify (𝒯.bigTopology (inclusion.obj S)) (Type (max u v))]
variable [hKan : ∀ P : (Over S)ᵒᵖ ⥤ Type (max u v),
  (Over.post (X := S) inclusion).op.HasLeftKanExtension P]
variable [hFiniteLimits : PreservesFiniteLimits
  ((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
    (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)))]
variable [hSheafPullbacks : HasPullbacks (Sheaf (𝒮.bigTopology S) (Type (max u v)))]
variable [hSheafPullbacks' : HasPullbacks
  (Sheaf (𝒯.bigTopology (inclusion.obj S)) (Type (max u v)))]
variable [hPullbacks : HasPullbacks (Over S)] [hEqualizers : HasEqualizers (Over S)]
variable [hPostPullbacks : PreservesLimitsOfShape WalkingCospan (Over.post (X := S) inclusion)]
variable [hPostEqualizers : PreservesLimitsOfShape WalkingParallelPair
  (Over.post (X := S) inclusion)]

include e hFull hFaithful hLimits hContinuous hCocontinuous
  hSheafify hSheafify' hKan hFiniteLimits hSheafPullbacks hSheafPullbacks'
  hPullbacks hEqualizers hPostPullbacks hPostEqualizers

/-! The groupoid below is the actual left-exact inverse image. The data
constructions stop at its quotient and at the pushforward of the original
presentation map. Equivalences to a specified `I.target` are used only in Prop
proofs until the local models required by stackification have been proved. -/

noncomputable section

/-- The sheaf inverse image used on all the carriers and endpoint maps. -/
abbrev presentationSheafPullback :=
  (Over.post (X := S) inclusion).sheafPullback (Type (max u v))
    (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))

/-- Transport the internal operations, including composition through the
canonical preserved-pullback comparison. -/
abbrev presentationGroupoid
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B) :=
  SheafGroupoid.inverseImage (Over.post (X := S) inclusion)
    (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G

omit e hFull hFaithful hLimits hCocontinuous hSheafify
  hPullbacks hEqualizers hPostPullbacks hPostEqualizers in
@[simp] theorem presentationGroupoid_objects
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B) :
    (presentationGroupoid 𝒮 𝒯 inclusion S G).U.left =
      (presentationSheafPullback 𝒮 𝒯 inclusion S).obj G.U.left := rfl

omit e hFull hFaithful hLimits hCocontinuous hSheafify
  hPullbacks hEqualizers hPostPullbacks hPostEqualizers in
@[simp] theorem presentationGroupoid_arrows
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B) :
    (presentationGroupoid 𝒮 𝒯 inclusion S G).R.left =
      (presentationSheafPullback 𝒮 𝒯 inclusion S).obj G.R.left := rfl

omit e hFull hFaithful hLimits hCocontinuous hSheafify
  hPullbacks hEqualizers hPostPullbacks hPostEqualizers in
@[simp] theorem presentationGroupoid_source
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B) :
    (presentationGroupoid 𝒮 𝒯 inclusion S G).s.left =
      (presentationSheafPullback 𝒮 𝒯 inclusion S).map G.s.left := rfl

omit e hFull hFaithful hLimits hCocontinuous hSheafify
  hPullbacks hEqualizers hPostPullbacks hPostEqualizers in
@[simp] theorem presentationGroupoid_target
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B) :
    (presentationGroupoid 𝒮 𝒯 inclusion S G).t.left =
      (presentationSheafPullback 𝒮 𝒯 inclusion S).map G.t.left := rfl

/-- Smoothness of a map of algebraic spaces survives enlargement. -/
theorem presentation_inverseImage_smooth
    {F H : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (f : F ⟶ H) (hF : IsAlgebraicSpace F) (hH : IsAlgebraicSpace H)
    (hf : IsSmooth 𝒮 S f) :
    IsSmooth 𝒯 (inclusion.obj S)
      ((presentationSheafPullback 𝒮 𝒯 inclusion S).map f) := sorry

/-- The corresponding étale preservation obligation. -/
theorem presentation_inverseImage_etale
    {F H : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (f : F ⟶ H) (hF : IsAlgebraicSpace F) (hH : IsAlgebraicSpace H)
    (hf : IsEtale f) :
    IsEtale ((presentationSheafPullback 𝒮 𝒯 inclusion S).map f) := sorry

/-- Smooth presentation of the quotient of the actual transported groupoid.
Its comparison is the identity of this quotient, with no inverse selected. -/
def inverseImageSmoothQuotient
    {X : StackOver.{_, _, uX, vX} (𝒮.bigTopology S)}
    (P : SmoothQuotientPresentation 𝒮 S X) :
    SmoothQuotientPresentation 𝒯 (inclusion.obj S)
      (presentationGroupoid 𝒮 𝒯 inclusion S P.groupoid).quotientStack.toStackOver where
  base := (presentationSheafPullback 𝒮 𝒯 inclusion S).obj P.base
  groupoid := presentationGroupoid 𝒮 𝒯 inclusion S P.groupoid
  base_isAlgebraicSpace := by
    letI := P.base_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.base
  objects_isAlgebraicSpace := by
    letI := P.objects_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.groupoid.U.left
  arrows_isAlgebraicSpace := by
    letI := P.arrows_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.groupoid.R.left
  source_smooth := presentation_inverseImage_smooth 𝒮 𝒯 inclusion e S _
    P.arrows_isAlgebraicSpace P.objects_isAlgebraicSpace P.source_smooth
  target_smooth := presentation_inverseImage_smooth 𝒮 𝒯 inclusion e S _
    P.arrows_isAlgebraicSpace P.objects_isAlgebraicSpace P.target_smooth
  comparison := CartesianBasedFunctor.id _
  comparison_isEquivalence := BasedFunctor.isEquivalence_refl _

/-- Étale presentation of the quotient of the same actual inverse-image
construction, retaining its original object and arrow sheaves. -/
def inverseImageEtaleQuotient
    {X : StackOver.{_, _, uX, vX} (𝒮.bigTopology S)}
    (P : EtaleQuotientPresentation 𝒮 S X) :
    EtaleQuotientPresentation 𝒯 (inclusion.obj S)
      (presentationGroupoid 𝒮 𝒯 inclusion S P.groupoid).quotientStack.toStackOver where
  base := (presentationSheafPullback 𝒮 𝒯 inclusion S).obj P.base
  groupoid := presentationGroupoid 𝒮 𝒯 inclusion S P.groupoid
  base_isAlgebraicSpace := by
    letI := P.base_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.base
  objects_isAlgebraicSpace := by
    letI := P.objects_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.groupoid.U.left
  arrows_isAlgebraicSpace := by
    letI := P.arrows_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.groupoid.R.left
  source_etale := presentation_inverseImage_etale 𝒮 𝒯 inclusion e S _
    P.arrows_isAlgebraicSpace P.objects_isAlgebraicSpace P.source_etale
  target_etale := presentation_inverseImage_etale 𝒮 𝒯 inclusion e S _
    P.arrows_isAlgebraicSpace P.objects_isAlgebraicSpace P.target_etale
  comparison := CartesianBasedFunctor.id _
  comparison_isEquivalence := BasedFunctor.isEquivalence_refl _

@[simp] theorem inverseImageSmoothQuotient_comparison
    {X : StackOver.{_, _, uX, vX} (𝒮.bigTopology S)}
    (P : SmoothQuotientPresentation 𝒮 S X) :
    (inverseImageSmoothQuotient 𝒮 𝒯 inclusion e S P).comparison =
      CartesianBasedFunctor.id _ := rfl

@[simp] theorem inverseImageEtaleQuotient_comparison
    {X : StackOver.{_, _, uX, vX} (𝒮.bigTopology S)}
    (P : EtaleQuotientPresentation 𝒮 S X) :
    (inverseImageEtaleQuotient 𝒮 𝒯 inclusion e S P).comparison =
      CartesianBasedFunctor.id _ := rfl

/-! The comparison on the prelocalized source has the explicit
unit-and-restriction formula.  It requires no local essential-image choices.
The map to a specified inverse image below is the actual localized pushforward
of the original presentation map, followed by the comparison stored in `I`.
We do not extend this map across an unproved stackification assertion. -/

/-- The prelocalized map into the actual inverse-image section groupoid. -/
abbrev presentationPrelocalizedComparison
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B) :=
  SheafGroupoid.pushforwardSourceToInverseImageFunctor
    (Over.post (X := S) inclusion) (𝒮.bigTopology S)
    (𝒯.bigTopology (inclusion.obj S)) G

omit e hFull hFaithful hLimits hCocontinuous hSheafify
  hPullbacks hEqualizers hPostPullbacks hPostEqualizers in
@[simp] theorem presentationPrelocalizedComparison_obj_base
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    (Y : Functor.pushforwardSource (Over.post (X := S) inclusion) G.prestack.p) :
    ((presentationPrelocalizedComparison 𝒮 𝒯 inclusion S G).obj Y).base =
      Y.fst.left := rfl

omit e hFull hFaithful hLimits hCocontinuous hSheafify
  hPullbacks hEqualizers hPostPullbacks hPostEqualizers in
@[simp] theorem presentationPrelocalizedComparison_obj_section
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    (Y : Functor.pushforwardSource (Over.post (X := S) inclusion) G.prestack.p) :
    ((presentationPrelocalizedComparison 𝒮 𝒯 inclusion S G).obj Y).fiber =
      SheafGroupoid.inverseImageSection (Over.post (X := S) inclusion)
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G.U.left Y.fst.hom
        (G.U.left.obj.map Y.iso.hom.op Y.snd.fiber) := rfl

omit e hFull hFaithful hLimits hCocontinuous hSheafify
  hPullbacks hEqualizers hPostPullbacks hPostEqualizers in
@[simp] theorem presentationPrelocalizedComparison_map_section
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    {Y Z : Functor.pushforwardSource (Over.post (X := S) inclusion) G.prestack.p}
    (f : Y ⟶ Z) :
    ((presentationPrelocalizedComparison 𝒮 𝒯 inclusion S G).map f).fiber.arrow =
      SheafGroupoid.inverseImageSection (Over.post (X := S) inclusion)
        (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S)) G.R.left Y.fst.hom
        (G.R.left.obj.map Y.iso.hom.op f.snd.fiber.arrow) := rfl

/-- Push forward the specified presentation map and compose with the actual
comparison stored in the specified inverse-image stack. Its source is the
localized pushforward of the original section prestack. -/
def presentationPushforwardComparison
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    (E : CartesianBasedFunctor G.quotientStack.p X.p) :
    CartesianBasedFunctor
      (SheafGroupoid.inverseImagePrestack (Over.post (X := S) inclusion)
        (𝒮.bigTopology S) G).p I.target.p :=
  StackOver.InverseImage.Cartesian.pushforwardComparison I
    (Functor.Pushforward.ProjectionChoice.canonical
      (Over.post (X := S) inclusion) G.prestack.p)
    (G.quotientStackPresentation.comparison.comp E)
    (Functor.Pushforward.sourceMap.inverts.spec (Over.post (X := S) inclusion)
      (G.quotientStackPresentation.comparison.comp E))

omit e hFull hFaithful hLimits hContinuous hCocontinuous hSheafify hSheafify'
  hKan hFiniteLimits hSheafPullbacks' in
/-- The total comparison is exactly the localized presentation map followed
by the given inverse-image comparison. -/
@[simp] theorem presentationPushforwardComparison_toFunctor
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    {B : Sheaf (𝒮.bigTopology S) (Type (max u v))}
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    (E : CartesianBasedFunctor G.quotientStack.p X.p) :
    (presentationPushforwardComparison 𝒮 𝒯 inclusion S X I G E).toFunctor =
      Functor.Pushforward.map (Over.post (X := S) inclusion)
        (G.quotientStackPresentation.comparison.comp E)
        (Functor.Pushforward.sourceMap.inverts.spec (Over.post (X := S) inclusion)
          (G.quotientStackPresentation.comparison.comp E)) ⋙ I.comparison.toFunctor := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Compare the actual transported quotient with the specified inverse
image using stackification uniqueness and the canonical quotient comparison.
This proof eliminates the comparison witnesses only into Prop. -/
theorem inverseImage_presentation_comparison_of_quotientComparison
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (B : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    [IsAlgebraicSpace B] [IsAlgebraicSpace G.U.left] [IsAlgebraicSpace G.R.left]
    (hComparison : Nonempty (BasedFunctor.QuasiInverse
      (quotientStackInverseImageHom.{u, v, max u v} 𝒮 𝒯 inclusion e S B G).toBasedFunctor))
    (E : CartesianBasedFunctor G.quotientStack.p X.p)
    (hE : E.toBasedFunctor.IsEquivalence) :
    ∃ E' : CartesianBasedFunctor
      (presentationGroupoid 𝒮 𝒯 inclusion S G).quotientStack.p I.target.p,
      E'.toBasedFunctor.IsEquivalence := by
  let JQ : StackOver.InverseImage.{_, _, _, _, max u v, max u v, max u v, max u v}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion)
      G.quotientStack.toStackOver :=
    SheafGroupoid.quotientInverseImage.{max u v, u, max u v, u, max u v, max u v}
      (Over.post (X := S) inclusion) (𝒮.bigTopology S)
      (𝒯.bigTopology (inclusion.obj S)) G
  let hp := JQ.sourceChoice.raw
  let hInv := Functor.Pushforward.sourceMap.inverts.spec (Over.post (X := S) inclusion) E
  let F := StackOver.InverseImage.Cartesian.pushforwardComparison I hp E hInv
  letI : E.toBasedFunctor.IsEquivalence := hE
  have hEStack : CartesianBasedFunctor.IsStackification (𝒮.bigTopology S) E :=
    ⟨CartesianBasedFunctor.IsLocalEquivalence.of_isEquivalence (𝒮.bigTopology S) E,
      X.property⟩
  have hFStack : CartesianBasedFunctor.IsStackification
      (𝒯.bigTopology (inclusion.obj S)) F :=
    StackOver.InverseImage.Cartesian.pushforwardComparison.isStackification I hEStack hp hInv
  obtain ⟨L, hL, _⟩ := CartesianBasedFunctor.IsStackification.existsComparisonEquivalence
    JQ.comparison F JQ.isStackification hFStack
  obtain ⟨q⟩ := hComparison
  letI : q.inverse.IsEquivalence := q.symm.isEquivalence
  refine ⟨(CartesianBasedFunctor.ofIsEquivalence q.inverse).comp L, ?_⟩
  change (q.inverse.comp L.toBasedFunctor).IsEquivalence
  exact BasedFunctor.IsEquivalence.comp q.symm.isEquivalence hL

/-- Apply the actual quotient/inverse-image comparison, then transport the
specified equivalence of the source presentation in Prop. -/
theorem inverseImage_presentation_comparison
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (B : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    (hB : IsAlgebraicSpace B) (hU : IsAlgebraicSpace G.U.left)
    (hR : IsAlgebraicSpace G.R.left)
    (E : CartesianBasedFunctor G.quotientStack.p X.p)
    (hE : E.toBasedFunctor.IsEquivalence) :
    ∃ E' : CartesianBasedFunctor
      (presentationGroupoid 𝒮 𝒯 inclusion S G).quotientStack.p I.target.p,
      E'.toBasedFunctor.IsEquivalence := by
  letI := hB
  letI := hU
  letI := hR
  exact inverseImage_presentation_comparison_of_quotientComparison
    𝒮 𝒯 inclusion e S X I B G
    (quotientStackInverseImage_equivalence.{u, v, max u v} 𝒮 𝒯 inclusion e S B G) E hE

/-! The preceding theorem is the thin, proposition-valued facade.  The
following owner keeps the comparison itself as data.  The inverse of the
canonical quotient comparison is obtained through `BasedFunctor.inv`; its
only proof input is the named equivalence theorem above. -/

noncomputable def inverseImage_presentation_comparison_data
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (B : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    [IsAlgebraicSpace B] [IsAlgebraicSpace G.U.left] [IsAlgebraicSpace G.R.left]
    (E : CartesianBasedFunctor G.quotientStack.p X.p)
    (hE : E.toBasedFunctor.IsEquivalence) :
    CartesianBasedFunctor
      (presentationGroupoid 𝒮 𝒯 inclusion S G).quotientStack.p I.target.p := by
  let JQ : StackOver.InverseImage.{_, _, _, _, max u v, max u v, max u v, max u v}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion)
      G.quotientStack.toStackOver :=
    SheafGroupoid.quotientInverseImage.{max u v, u, max u v, u, max u v, max u v}
      (Over.post (X := S) inclusion) (𝒮.bigTopology S)
      (𝒯.bigTopology (inclusion.obj S)) G
  let hp := JQ.sourceChoice.raw
  let hInv := Functor.Pushforward.sourceMap.inverts.spec (Over.post (X := S) inclusion) E
  let F := StackOver.InverseImage.Cartesian.pushforwardComparison I hp E hInv
  letI : E.toBasedFunctor.IsEquivalence := hE
  have hEStack : CartesianBasedFunctor.IsStackification (𝒮.bigTopology S) E :=
    ⟨CartesianBasedFunctor.IsLocalEquivalence.of_isEquivalence (𝒮.bigTopology S) E,
      X.property⟩
  have hFStack : CartesianBasedFunctor.IsStackification
      (𝒯.bigTopology (inclusion.obj S)) F :=
    StackOver.InverseImage.Cartesian.pushforwardComparison.isStackification I hEStack hp hInv
  let C := CartesianBasedFunctor.IsStackification.comparisonChoice
    JQ.isStackification hFStack
  let q := (quotientStackInverseImageHom 𝒮 𝒯 inclusion e S B G).toBasedFunctor
  letI : q.IsEquivalence :=
    (BasedFunctor.isEquivalence_iff_nonempty_quasiInverse q).2
      (quotientStackInverseImage_equivalence.{u, v, max u v} 𝒮 𝒯 inclusion e S B G)
  let qinv := q.inv
  letI : qinv.IsEquivalence := inferInstance
  exact (CartesianBasedFunctor.ofIsEquivalence qinv).comp C.comparison

theorem inverseImage_presentation_comparison_data_isEquivalence
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (B : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (G : SheafGroupoid (𝒮.bigTopology S) B)
    [IsAlgebraicSpace B] [IsAlgebraicSpace G.U.left] [IsAlgebraicSpace G.R.left]
    (E : CartesianBasedFunctor G.quotientStack.p X.p)
    (hE : E.toBasedFunctor.IsEquivalence) :
    (inverseImage_presentation_comparison_data 𝒮 𝒯 inclusion e S X I B G E hE).toBasedFunctor.IsEquivalence := by
  sorry

def inverseImageSmoothPresentation
    {X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S)}
    (P : SmoothQuotientPresentation 𝒮 S X.toStackOver)
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver) :
    SmoothQuotientPresentation 𝒯 (inclusion.obj S) I.target where
  base := (presentationSheafPullback 𝒮 𝒯 inclusion S).obj P.base
  groupoid := presentationGroupoid 𝒮 𝒯 inclusion S P.groupoid
  base_isAlgebraicSpace := by
    letI := P.base_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.base
  objects_isAlgebraicSpace := by
    letI := P.objects_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.groupoid.U.left
  arrows_isAlgebraicSpace := by
    letI := P.arrows_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.groupoid.R.left
  source_smooth := presentation_inverseImage_smooth 𝒮 𝒯 inclusion e S _
    P.arrows_isAlgebraicSpace P.objects_isAlgebraicSpace P.source_smooth
  target_smooth := presentation_inverseImage_smooth 𝒮 𝒯 inclusion e S _
    P.arrows_isAlgebraicSpace P.objects_isAlgebraicSpace P.target_smooth
  comparison := by
    letI := P.base_isAlgebraicSpace
    letI := P.objects_isAlgebraicSpace
    letI := P.arrows_isAlgebraicSpace
    exact inverseImage_presentation_comparison_data 𝒮 𝒯 inclusion e S X I
      P.base P.groupoid P.comparison P.comparison_isEquivalence
  comparison_isEquivalence := by
    letI := P.base_isAlgebraicSpace
    letI := P.objects_isAlgebraicSpace
    letI := P.arrows_isAlgebraicSpace
    exact inverseImage_presentation_comparison_data_isEquivalence
      𝒮 𝒯 inclusion e S X I P.base P.groupoid P.comparison P.comparison_isEquivalence

def inverseImageEtalePresentation
    {X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S)}
    (P : EtaleQuotientPresentation 𝒮 S X.toStackOver)
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver) :
    EtaleQuotientPresentation 𝒯 (inclusion.obj S) I.target where
  base := (presentationSheafPullback 𝒮 𝒯 inclusion S).obj P.base
  groupoid := presentationGroupoid 𝒮 𝒯 inclusion S P.groupoid
  base_isAlgebraicSpace := by
    letI := P.base_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.base
  objects_isAlgebraicSpace := by
    letI := P.objects_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.groupoid.U.left
  arrows_isAlgebraicSpace := by
    letI := P.arrows_isAlgebraicSpace
    exact inverseImage_isAlgebraicSpace 𝒮 𝒯 inclusion e S P.groupoid.R.left
  source_etale := presentation_inverseImage_etale 𝒮 𝒯 inclusion e S _
    P.arrows_isAlgebraicSpace P.objects_isAlgebraicSpace P.source_etale
  target_etale := presentation_inverseImage_etale 𝒮 𝒯 inclusion e S _
    P.arrows_isAlgebraicSpace P.objects_isAlgebraicSpace P.target_etale
  comparison := by
    letI := P.base_isAlgebraicSpace
    letI := P.objects_isAlgebraicSpace
    letI := P.arrows_isAlgebraicSpace
    exact inverseImage_presentation_comparison_data 𝒮 𝒯 inclusion e S X I
      P.base P.groupoid P.comparison P.comparison_isEquivalence
  comparison_isEquivalence := by
    letI := P.base_isAlgebraicSpace
    letI := P.objects_isAlgebraicSpace
    letI := P.arrows_isAlgebraicSpace
    exact inverseImage_presentation_comparison_data_isEquivalence
      𝒮 𝒯 inclusion e S X I P.base P.groupoid P.comparison P.comparison_isEquivalence

section Ambient

variable [(FixedAtlasComparison.restriction 𝒯 (inclusion.obj S)).IsContinuous
  (𝒯.bigTopology (inclusion.obj S))
  (Scheme.fppfTopology.over (𝒯.toScheme.obj (inclusion.obj S)))]
variable [HasPullbacks (𝒯.bigSite (inclusion.obj S))]
variable [PreservesLimitsOfShape WalkingCospan
  (FixedAtlasComparison.restriction 𝒯 (inclusion.obj S))]

/-- Consume the actual smooth inverse-image groupoid and the given chart
through the ambient comparison. All existential comparison data are eliminated
inside this Prop proof; this theorem supplies no chosen comparison functor. -/
theorem inverseImage_algebraicStack_model
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (P : SmoothQuotientPresentation 𝒮 S X.toStackOver)
    (Y : GroupoidsOver (𝒯.toScheme.obj (inclusion.obj S)))
    [IsStack.InGroupoids (Scheme.fppfTopology.over
      (𝒯.toScheme.obj (inclusion.obj S))) Y.p]
    (K : CartesianBasedFunctor I.target.p
      (FixedAtlasComparison.restrictionStack 𝒯 (inclusion.obj S) Y).p)
    (hK : K.toBasedFunctor.IsEquivalence)
    (W : 𝒯.bigSite (inclusion.obj S))
    (a : (𝒯.bigTopology (inclusion.obj S)).sheafifiedRepresentable W ⟶
      (presentationGroupoid 𝒮 𝒯 inclusion S P.groupoid).U.left)
    (χ : Y.p.Cleavage)
    (hsite : (FixedAtlasComparison.restriction 𝒯 (inclusion.obj S)).IsDenseSubsite
      (𝒯.bigTopology (inclusion.obj S))
      (Scheme.fppfTopology.over (𝒯.toScheme.obj (inclusion.obj S))))
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    AlgebraicStack Y := by
  let Q := inverseImageSmoothPresentation 𝒮 𝒯 inclusion e S P I
  let Q' : SmoothQuotientPresentation 𝒯 (inclusion.obj S)
      (FixedAtlasComparison.restrictionStack 𝒯 (inclusion.obj S) Y).toStackOver :=
    { base := Q.base
      groupoid := Q.groupoid
      base_isAlgebraicSpace := Q.base_isAlgebraicSpace
      objects_isAlgebraicSpace := Q.objects_isAlgebraicSpace
      arrows_isAlgebraicSpace := Q.arrows_isAlgebraicSpace
      source_smooth := Q.source_smooth
      target_smooth := Q.target_smooth
      comparison := Q.comparison.comp K
      comparison_isEquivalence :=
        BasedFunctor.IsEquivalence.comp Q.comparison_isEquivalence hK }
  exact QuotientToAmbient.algebraicStack 𝒯 (inclusion.obj S) Y Q' W a χ hsite het hsur

/-- Consume the actual étale inverse-image groupoid and the given chart
through the ambient comparison. All existential comparison data are eliminated
inside this Prop proof; this theorem supplies no chosen comparison functor. -/
theorem inverseImage_deligneMumford_model
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (P : EtaleQuotientPresentation 𝒮 S X.toStackOver)
    (Y : GroupoidsOver (𝒯.toScheme.obj (inclusion.obj S)))
    [IsStack.InGroupoids (Scheme.fppfTopology.over
      (𝒯.toScheme.obj (inclusion.obj S))) Y.p]
    (K : CartesianBasedFunctor I.target.p
      (FixedAtlasComparison.restrictionStack 𝒯 (inclusion.obj S) Y).p)
    (hK : K.toBasedFunctor.IsEquivalence)
    (W : 𝒯.bigSite (inclusion.obj S))
    (a : (𝒯.bigTopology (inclusion.obj S)).sheafifiedRepresentable W ⟶
      (presentationGroupoid 𝒮 𝒯 inclusion S P.groupoid).U.left)
    (χ : Y.p.Cleavage)
    (hsite : (FixedAtlasComparison.restriction 𝒯 (inclusion.obj S)).IsDenseSubsite
      (𝒯.bigTopology (inclusion.obj S))
      (Scheme.fppfTopology.over (𝒯.toScheme.obj (inclusion.obj S))))
    (het : relativelyEtale a) (hsur : Sheaf.IsLocallySurjective a) :
    DeligneMumfordStack Y := by
  let Q := inverseImageEtalePresentation 𝒮 𝒯 inclusion e S P I
  let Q' : EtaleQuotientPresentation 𝒯 (inclusion.obj S)
      (FixedAtlasComparison.restrictionStack 𝒯 (inclusion.obj S) Y).toStackOver :=
    { base := Q.base
      groupoid := Q.groupoid
      base_isAlgebraicSpace := Q.base_isAlgebraicSpace
      objects_isAlgebraicSpace := Q.objects_isAlgebraicSpace
      arrows_isAlgebraicSpace := Q.arrows_isAlgebraicSpace
      source_etale := Q.source_etale
      target_etale := Q.target_etale
      comparison := Q.comparison.comp K
      comparison_isEquivalence :=
        BasedFunctor.IsEquivalence.comp Q.comparison_isEquivalence hK }
  exact QuotientToAmbient.deligneMumford 𝒯 (inclusion.obj S) Y Q' W a χ hsite het hsur

end Ambient

end

/-- Inverse image along a scheme-compatible enlargement of big fppf sites
preserves representation by the specified scheme, viewed in the larger site. -/
theorem inverseImage_representable_scheme
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (U : 𝒮.bigSite S)
    (hX : IsRepresentedBySheaf 𝒮 S X.toStackOver
      ((𝒮.bigTopology S).sheafifiedRepresentable U)) :
    IsRepresentedBySheaf 𝒯 (inclusion.obj S) I.target
      ((𝒯.bigTopology (inclusion.obj S)).sheafifiedRepresentable
        ((Over.post (X := S) inclusion).obj U)) := sorry

/-- Inverse image of a stack represented by an algebraic-space sheaf is
represented by the actual inverse-image sheaf, which is an algebraic space. -/
theorem inverseImage_representable_algebraicSpace
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (F : Sheaf (𝒮.bigTopology S) (Type (max u v)))
    (hF : IsAlgebraicSpace F) (hX : IsRepresentedBySheaf 𝒮 S X.toStackOver F) :
    IsAlgebraicSpace
        (((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
          (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))).obj F) ∧
      IsRepresentedBySheaf 𝒯 (inclusion.obj S) I.target
        (((Over.post (X := S) inclusion).sheafPullback (Type (max u v))
          (𝒮.bigTopology S) (𝒯.bigTopology (inclusion.obj S))).obj F) := sorry

/-- Inverse image along a scheme-compatible enlargement of big fppf sites
preserves algebraicity of stacks. -/
theorem inverseImage_algebraicStack
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (hX : IsAlgebraicStack 𝒮 S X.toStackOver) :
    IsAlgebraicStack 𝒯 (inclusion.obj S) I.target  := by
  obtain ⟨B, G, hB, hU, hR, hs, ht, E, hE⟩ := hX
  let P : SmoothQuotientPresentation 𝒮 S X.toStackOver :=
    ⟨B, G, hB, hU, hR, hs, ht, E, hE⟩
  let Q := inverseImageSmoothPresentation 𝒮 𝒯 inclusion e S P I
  exact ⟨Q.base, Q.groupoid, Q.base_isAlgebraicSpace,
    Q.objects_isAlgebraicSpace, Q.arrows_isAlgebraicSpace,
    Q.source_smooth, Q.target_smooth, Q.comparison, Q.comparison_isEquivalence⟩

/-- Inverse image along a scheme-compatible enlargement of big fppf sites
preserves the Deligne–Mumford property. -/
theorem inverseImage_deligneMumford
    (X : StackOver.Groupoids.{_, _, uX, vX} (𝒮.bigTopology S))
    (I : StackOver.InverseImage.{_, _, _, _, uX, vX, uY, vY}
      (𝒯.bigTopology (inclusion.obj S)) (Over.post (X := S) inclusion) X.toStackOver)
    (hX : IsDeligneMumfordStack 𝒮 S X.toStackOver) :
    IsDeligneMumfordStack 𝒯 (inclusion.obj S) I.target  := by
  obtain ⟨B, G, hB, hU, hR, hs, ht, E, hE⟩ := hX
  let P : EtaleQuotientPresentation 𝒮 S X.toStackOver :=
    ⟨B, G, hB, hU, hR, hs, ht, E, hE⟩
  let Q := inverseImageEtalePresentation 𝒮 𝒯 inclusion e S P I
  exact ⟨Q.base, Q.groupoid, Q.base_isAlgebraicSpace,
    Q.objects_isAlgebraicSpace, Q.arrows_isAlgebraicSpace,
    Q.source_etale, Q.target_etale, Q.comparison, Q.comparison_isEquivalence⟩

end AlgebraicGeometry.ChosenBigFppfSite
