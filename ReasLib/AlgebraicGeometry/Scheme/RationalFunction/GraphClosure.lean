module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Divisor
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.MorphismProperties
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections.RelativeRepresentability
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Section
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveLineFamily
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RationalFunctionGraph

variable {S : Scheme.{u}} (X : Over S) (U : X.left.Opens) (s : Γ(X.left, U)ˣ)

/-- The affine-line morphism whose coordinate is the section `s` on `U`. -/
noncomputable def affineMap :
    U.toScheme ⟶ ProjectiveLine.affineLine (ULift.{u} ℤ) :=
  AffineSpace.homOfVector (specULiftZIsTerminal.from U.toScheme)
    (fun _ ↦ U.topIso.inv (s : Γ(X.left, U)))

/-- The affine coordinate of `affineMap X U s` is the transported section `s`. -/
theorem affineMap_coordinate :
    (affineMap X U s).appTop
        (AffineSpace.coord (Spec (CommRingCat.of (ULift.{u} ℤ)))
          (ULift.up (0 : Fin 1))) = U.topIso.inv (s : Γ(X.left, U)) := by
  exact AffineSpace.homOfVector_appTop_coord _ _ _

/-- The morphism from `U` to the integral projective line obtained through its `X`-chart. -/
noncomputable def integralSection :
    U.toScheme ⟶ ProjectiveLine.scheme (ULift.{u} ℤ) :=
  affineMap X U s ≫
    (ProjectiveSpace.CoordinateChart.iso (R := ULift.{u} ℤ) 1 0).inv ≫
    (ProjectiveLine.chartX (ULift.{u} ℤ)).ι

/-- The integral projective-line section is the explicit composite through the `X`-chart. -/
theorem integralSection_def :
    integralSection X U s =
      affineMap X U s ≫
        (ProjectiveSpace.CoordinateChart.iso (R := ULift.{u} ℤ) 1 0).inv ≫
        (ProjectiveLine.chartX (ULift.{u} ℤ)).ι := rfl

/-- The morphism from `U` to the relative projective line whose affine coordinate is `s`. -/
noncomputable def sectionMap : U.toScheme ⟶ ProjectiveSpace 1 S :=
  pullback.lift (U.ι ≫ X.hom)
    (integralSection X U s) (Subsingleton.elim _ _)

/-- The projective-line section lies over the original structure map to `S`. -/
theorem sectionMap_toBase :
    sectionMap X U s ≫ ProjectiveSpace.toBase 1 S = U.ι ≫ X.hom := by
  exact pullback.lift_fst _ _ _

/-- The graph of `s`, as a morphism into `X ×ₛ ℙ¹ₛ`. -/
noncomputable def graph :
    U.toScheme ⟶ pullback X.hom (ProjectiveSpace.toBase 1 S) :=
  pullback.lift U.ι (sectionMap X U s) (sectionMap_toBase X U s).symm

/-- The first projection of the graph is the open immersion `U.ι`. -/
theorem graph_fst :
    graph X U s ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S) = U.ι := by
  exact pullback.lift_fst _ _ _

/-- The second projection of the graph is `sectionMap X U s`. -/
theorem graph_snd :
    graph X U s ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S) =
      sectionMap X U s := by
  exact pullback.lift_snd _ _ _

/-- The scheme-theoretic closure of the graph of `s` in `X ×ₛ ℙ¹ₛ`. -/
abbrev closure : Scheme.{u} := (graph X U s).image

/-- The projection `p : Y ⟶ X` from the graph closure. -/
noncomputable def fst : closure X U s ⟶ X.left :=
  (graph X U s).imageι ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S)

/-- The first projection is induced by the first projection of `X ×ₛ ℙ¹ₛ`. -/
theorem fst_def :
    fst X U s =
      (graph X U s).imageι ≫ pullback.fst X.hom (ProjectiveSpace.toBase 1 S) := rfl

/-- The projection `q : Y ⟶ ℙ¹ₛ` from the graph closure. -/
noncomputable def snd : closure X U s ⟶ ProjectiveSpace 1 S :=
  (graph X U s).imageι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S)

/-- The second projection is induced by the second projection of `X ×ₛ ℙ¹ₛ`. -/
theorem snd_def :
    snd X U s =
      (graph X U s).imageι ≫ pullback.snd X.hom (ProjectiveSpace.toBase 1 S) := rfl

/-- The graph closure of an invertible section on a nonempty open of an integral scheme is
integral. -/
instance instIsIntegralClosure [IsIntegral X.left] [Nonempty U] :
    IsIntegral (closure X U s) := by
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have hker : (graph X U s).ker = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (Set.range (graph X U s))) := by
    simpa only [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
      Scheme.IdealSheafData.map_bot, TopologicalSpace.Closeds.coe_top,
      Set.image_univ] using
      Scheme.IdealSheafData.map_vanishingIdeal (graph X U s) ⊤
  change IsIntegral (graph X U s).ker.subscheme
  rw [hker]
  haveI : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (Set.range (graph X U s)))).subscheme := by
    change IrreducibleSpace ↥(Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (Set.range (graph X U s)))).support
    rw [Scheme.IdealSheafData.support_vanishingIdeal]
    apply Subtype.irreducibleSpace
    simpa only [Set.image_univ, TopologicalSpace.Closeds.coe_closure] using
      ((IrreducibleSpace.isIrreducible_univ U.toScheme).image
        (graph X U s) (graph X U s).continuous.continuousOn).closure
  exact isIntegral_of_irreducibleSpace_of_isReduced _

attribute [-instance] RingedSpace.IsClosedImmersion.toScheme in
/-- Properness of the relative projective line, obtained from its integral model. -/
private theorem projectiveLine_toBase_isProper (S : Scheme.{u}) :
    IsProper (ProjectiveSpace.toBase 1 S) := by
  classical
  haveI : Algebra.FiniteType (ProjectiveSpace.grading (ULift.{u} ℤ) 1 0)
      (MvPolynomial (Fin 2) (ULift.{u} ℤ)) := by
    refine ⟨⟨Finset.univ.image (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ULift.{u} ℤ)),
      ?_⟩⟩
    simpa using ProjectiveSpace.coordinates_generate (R := ULift.{u} ℤ) 1
  let e := specULiftZIsTerminal.uniqueUpToIso (terminalIsTerminal (C := Scheme.{u}))
  haveI : IsProper (ProjectiveLine.toSpec (ULift.{u} ℤ)) := by
    dsimp [ProjectiveLine.toSpec, ProjectiveSpace.toSpec]
    infer_instance
  haveI : IsProper (terminal.from (ProjectiveSpace.scheme (ULift.{u} ℤ) 1)) := by
    rw [show terminal.from (ProjectiveSpace.scheme (ULift.{u} ℤ) 1) =
      ProjectiveLine.toSpec (ULift.{u} ℤ) ≫ e.hom from Subsingleton.elim _ _]
    infer_instance
  haveI : IsProper (ProjectiveSpace.toBase 1 S) := by
    change IsProper (pullback.fst (terminal.from S)
      (terminal.from (ProjectiveSpace.scheme (ULift.{u} ℤ) 1)))
    infer_instance
  infer_instance

attribute [-instance] RingedSpace.IsClosedImmersion.toScheme in
/-- The projection from the graph closure to `X` is proper. -/
instance instIsProperFst : IsProper (fst X U s) := by
  letI : IsProper (ProjectiveSpace.toBase 1 S) := projectiveLine_toBase_isProper S
  unfold fst
  infer_instance

/-- The projection from the graph closure to an integral `X` is dominant. -/
instance instIsDominantFst [IsIntegral X.left] [Nonempty U] :
    IsDominant (fst X U s) := by
  have hU : (U : Set X.left).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty U)
    exact ⟨x.1, x.2⟩
  haveI : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hU)
  haveI : IsDominant ((graph X U s).toImage ≫ fst X U s) := by
    simpa only [fst, ← Category.assoc, Scheme.Hom.toImage_imageι, graph_fst] using
      (inferInstance : IsDominant U.ι)
  exact IsDominant.of_comp (graph X U s).toImage (fst X U s)

attribute [-instance] RingedSpace.IsClosedImmersion.toScheme in
/-- The graph closure is locally of finite type over `S` when `X` is. -/
instance instLocallyOfFiniteTypeClosure [LocallyOfFiniteType X.hom] :
    LocallyOfFiniteType (fst X U s ≫ X.hom) := by
  infer_instance

attribute [-instance] RingedSpace.IsClosedImmersion.toScheme in
/-- A section over a quasi-compact open of a separated morphism has image equal to that
open after restriction. Closedness of the restricted section follows from separatedness. -/
private theorem image_section_restrict_isIso
    {A B : Scheme.{u}} (p : A ⟶ B) [IsSeparated p] (V : B.Opens)
    [QuasiCompact V.ι] (t : V.toScheme ⟶ A) (ht : t ≫ p = V.ι) :
    IsIso ((t.imageι ≫ p) ∣_ V) := by
  let W := p ⁻¹ᵁ V
  let r : V.toScheme ⟶ W.toScheme :=
    pullback.lift t (𝟙 _) (by simpa using ht) ≫
      (pullbackRestrictIsoRestrict p V).hom
  have hr : r ≫ (p ∣_ V) = 𝟙 _ := by
    simp only [r, Category.assoc,
      pullbackRestrictIsoRestrict_hom_morphismRestrict, pullback.lift_snd]
  have hrι : r ≫ W.ι = t := by
    change r ≫ (p ⁻¹ᵁ V).ι = t
    simp only [r, Category.assoc, pullbackRestrictIsoRestrict_hom_ι,
      pullback.lift_fst]
  haveI : IsClosedImmersion (r ≫ (p ∣_ V)) := by
    rw [hr]
    infer_instance
  haveI : IsClosedImmersion r := IsClosedImmersion.of_comp r (p ∣_ V)
  haveI : QuasiCompact W.ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact)
      (isPullback_morphismRestrict p V) inferInstance
  haveI : QuasiCompact t := by
    rw [← hrι]
    infer_instance
  have htW : t ⁻¹ᵁ W = ⊤ := by
    dsimp only [W]
    rw [← Scheme.Hom.comp_preimage, ht]
    simp
  haveI : IsIso (t ⁻¹ᵁ W).ι :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simpa using htW)
  have hrestrict : t ∣_ W = (t ⁻¹ᵁ W).ι ≫ r := by
    rw [← cancel_mono W.ι, morphismRestrict_ι, Category.assoc, hrι]
  haveI : IsClosedImmersion (t ∣_ W) := by
    rw [hrestrict]
    infer_instance
  have hrsection : (t ∣_ W) ≫ (p ∣_ V) = (t ⁻¹ᵁ W).ι := by
    rw [hrestrict, Category.assoc, hr, Category.comp_id]
  haveI : IsIso ((t ∣_ W).imageι ≫ (p ∣_ V)) := by
    apply IsIso.of_isIso_fac_left
      (f := (t ∣_ W).toImage)
      (g := (t ∣_ W).imageι ≫ (p ∣_ V))
      (h := (t ⁻¹ᵁ W).ι)
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, hrsection]
  have hlocal : IsIso ((t.imageι ∣_ W) ≫ (p ∣_ V)) := by
    rw [← isIso_comp_left_iff
      (Scheme.Hom.imageMorphismRestrictIso t W).hom
      ((t.imageι ∣_ W) ≫ (p ∣_ V))]
    rw [← Category.assoc, Scheme.Hom.imageMorphismRestrictIso_hom_imageι]
    infer_instance
  exact (morphismRestrict_comp t.imageι p V).symm ▸ hlocal

/-- Over the open on which `s` is defined, the graph-closure projection is an isomorphism. -/
instance instIsIsoRestrictFst
    [UniversallyCatenary S] [LocallyOfFiniteType X.hom] [IsIntegral X.left]
    [Nonempty U] : IsIso (fst X U s ∣_ U) := by
  letI : IsSeparated (ProjectiveSpace.toBase 1 S) :=
    (projectiveLine_toBase_isProper S).toIsSeparated
  letI : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact image_section_restrict_isIso
    (pullback.fst X.hom (ProjectiveSpace.toBase 1 S)) U
    (graph X U s) (graph_fst X U s)

/-- The pullback of `f` from `X` to the function field of the graph closure. -/
noncomputable def function [IsIntegral X.left] [Nonempty U]
    (f : X.left.functionFieldˣ) : (closure X U s).functionFieldˣ :=
  (fst X U s).functionFieldUnitsMap
    (fst X U s).map_genericPoint_eq_of_isDominant f

/-- The rational function on the graph closure is induced by the first projection. -/
theorem function_def [IsIntegral X.left] [Nonempty U]
    (f : X.left.functionFieldˣ) :
    function X U s f =
      (fst X U s).functionFieldUnitsMap
        (fst X U s).map_genericPoint_eq_of_isDominant f := rfl

/-- The pullback `Y₀ = q⁻¹D₀` on the graph closure. -/
noncomputable def zeroDivisor : (closure X U s).IdealSheafData :=
  (ProjectiveLine.Relative.zeroDivisor S).comap (snd X U s)

/-- The zero divisor is the ideal-sheaf pullback of `D₀`. -/
theorem zeroDivisor_def :
    zeroDivisor X U s =
      (ProjectiveLine.Relative.zeroDivisor S).comap (snd X U s) := rfl

/-- The pullback `Y∞ = q⁻¹D∞` on the graph closure. -/
noncomputable def infinityDivisor : (closure X U s).IdealSheafData :=
  (ProjectiveLine.Relative.infinityDivisor S).comap (snd X U s)

/-- The infinity divisor is the ideal-sheaf pullback of `D∞`. -/
theorem infinityDivisor_def :
    infinityDivisor X U s =
      (ProjectiveLine.Relative.infinityDivisor S).comap (snd X U s) := rfl

/-- The pullback of `D₀` along the second graph-closure projection is defined. -/
instance instIsEffectiveCartierZeroDivisor
    [IsIntegral X.left] [Nonempty U] :
    IsEffectiveCartierDivisor (zeroDivisor X U s).subschemeι := sorry

/-- The pullback of `D∞` along the second graph-closure projection is defined. -/
instance instIsEffectiveCartierInfinityDivisor
    [IsIntegral X.left] [Nonempty U] :
    IsEffectiveCartierDivisor (infinityDivisor X U s).subschemeι := sorry

/-- The zero divisor viewed as its scheme-theoretic image in `X`. -/
noncomputable def zeroImage : X.left.IdealSheafData :=
  ((zeroDivisor X U s).subschemeι ≫ fst X U s).ker

/-- The zero image is the kernel ideal of its composite map to `X`. -/
theorem zeroImage_def :
    zeroImage X U s = ((zeroDivisor X U s).subschemeι ≫ fst X U s).ker := rfl

/-- The infinity divisor viewed as its scheme-theoretic image in `X`. -/
noncomputable def infinityImage : X.left.IdealSheafData :=
  ((infinityDivisor X U s).subschemeι ≫ fst X U s).ker

/-- The infinity image is the kernel ideal of its composite map to `X`. -/
theorem infinityImage_def :
    infinityImage X U s =
      ((infinityDivisor X U s).subschemeι ≫ fst X U s).ker := rfl

/-- The zero divisor maps to `X` as a closed immersion. -/
instance instIsClosedImmersionZeroToSource :
    IsClosedImmersion ((zeroDivisor X U s).subschemeι ≫ fst X U s) := by
  exact inferInstanceAs
    (IsClosedImmersion (ProjectiveLineFamily.zeroToX X (graph X U s).ker))

/-- The infinity divisor maps to `X` as a closed immersion. -/
instance instIsClosedImmersionInfinityToSource :
    IsClosedImmersion ((infinityDivisor X U s).subschemeι ≫ fst X U s) := by
  exact inferInstanceAs
    (IsClosedImmersion (ProjectiveLineFamily.infinityToX X (graph X U s).ker))

end AlgebraicGeometry.RationalFunctionGraph
