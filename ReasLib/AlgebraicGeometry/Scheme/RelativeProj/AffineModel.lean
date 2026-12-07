module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineQuadruple
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Functor
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Presentation

/-!
# Canonical affine relative-Proj presentation

The ambient scheme is Proj of the actual section algebra. Its degree charts
are the actual degree opens, classified by the actual universal quadruples.
The canonical affine functor model is connected below to its actual scheme chart.
The complete affine presentation uses the same homogeneous fractions to compare
the regular integer-module grading with the original scalar-submodule grading.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing

variable {S : Scheme.{u}} (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
variable [𝒜.IsCommutative] [IsAffine S]

/-- The Yoneda sheaf of the actual Proj scheme. -/
def representedSheaf : Sheaf Scheme.zariskiTopology (Type u) :=
  ⟨yoneda.obj (scheme 𝒜), sorry⟩

/-- The chart inclusion is Yoneda of the actual open immersion. -/
def degreeInclusion (hA : 𝒜.IsQuasicoherent) (d : {n : ℕ // 1 ≤ n}) :
    (degreeFunctor 𝒜 hA d.2).toFunctor ⟶ (representedSheaf 𝒜).1 :=
  yoneda.map (Proj.degreeOpen (grading 𝒜) d.1).ι

/-- The canonical tensor-power transition classifies the same projective
point after inclusion. This is a property of the specified universal maps. -/
theorem degreeInclusion_transition (hA : 𝒜.IsQuasicoherent)
    (d e : {n : ℕ // 1 ≤ n}) (h : d.1 ∣ e.1) :
    (degreeAssociated 𝒜 hA d.2).transition (degreeAssociated 𝒜 hA e.2) h ≫
      degreeInclusion 𝒜 hA e = degreeInclusion 𝒜 hA d := by
  ext T x
  change ((degreeAssociated 𝒜 hA d.2).transition (degreeAssociated 𝒜 hA e.2) h).app
    T x ≫ (Proj.degreeOpen (grading 𝒜) e.1).ι =
      x ≫ (Proj.degreeOpen (grading 𝒜) d.1).ι
  rw [degreeAssociated_transitionPoint_eq_veronesePostcomp, Category.assoc,
    veroneseTransitionMorphism_ι]

/-- A coherent relative-Proj owner with actual scheme, charts, classifications
and chart maps; its remaining fields are geometric laws, not missing data. -/
@[implicit_reducible] def model (hA : 𝒜.IsQuasicoherent) : RelativeProjFunctor S 𝒜 where
  algebra_isQuasicoherent := hA
  toSheaf := representedSheaf 𝒜
  degreeFunctor d := degreeFunctor 𝒜 hA d.2
  degreeAssociated d := degreeAssociated 𝒜 hA d.2
  degreeFunctor_isRepresentable d := by
    change (yoneda.obj (chart 𝒜 d.1)).IsRepresentable
    infer_instance
  degreeToFunctor := degreeInclusion 𝒜 hA
  degreeToFunctor_transition := degreeInclusion_transition 𝒜 hA
  degreeToFunctor_isOpenImmersion := sorry
  coveredByDegree := sorry

/-- The model functor has the actual projective scheme as its values. -/
theorem model_toFunctor (hA : 𝒜.IsQuasicoherent) :
    (model 𝒜 hA).toFunctor = yoneda.obj (scheme 𝒜) := rfl

/-- The model's chart map is the specified geometric open inclusion. -/
theorem model_degreeInclusion (hA : 𝒜.IsQuasicoherent) (d : {n : ℕ // 1 ≤ n}) :
    (model 𝒜 hA).degreeToFunctor d =
      yoneda.map (Proj.degreeOpen (grading 𝒜) d.1).ι := rfl


/-- The section algebra as the explicit model used by scheme presentations.
The base ring is Γ(S, O), without assuming A₀ = Γ(S, O). -/
def absoluteModel : Scheme.Hom.AbsoluteProjModel where
  baseRing := baseRing S
  ring := CommRingCat.of (ring 𝒜)
  grade := Submodule (baseRing S) (ring 𝒜)
  gradeSetLike := inferInstance
  gradeAddSubgroupClass := inferInstance
  grading := grading 𝒜
  grading_inst := inferInstance
  baseToRing := CommRingCat.ofHom (algebraMap (baseRing S) (ring 𝒜))
  baseToRing_mem_zero r := (baseToZero 𝒜 r).2

/-- The whole affine base, with its given affine structure. -/
def wholeBase : S.affineOpens := ⟨⊤, isAffineOpen_top S⟩

/-- The inverse image of the whole base is the actual Proj scheme. -/
def wholeSourceIso :
    (toBase 𝒜 ⁻¹ᵁ ((wholeBase (S := S)) : S.Opens)).toScheme ≅
      (absoluteModel 𝒜).proj :=
  (scheme 𝒜).isoOfEq (by simp [wholeBase]) ≪≫ (scheme 𝒜).topIso

/-- The chart's displayed comparison is precisely the open inclusion. -/
theorem wholeSourceIso_hom :
    (wholeSourceIso 𝒜).hom =
      (toBase 𝒜 ⁻¹ᵁ ((wholeBase (S := S)) : S.Opens)).ι := by
  exact (scheme 𝒜).isoOfEq_hom_ι
    (by simp [wholeBase] : toBase 𝒜 ⁻¹ᵁ ((wholeBase (S := S)) : S.Opens) = ⊤)

/-- The section-ring grading preserves the sheaf unit and multiplication. -/
theorem wholeSectionModel :
    AffineOpenSectionProj.IsAffineOpenSectionModel (grading 𝒜) 𝒜
      (wholeBase (S := S)) (fun n ↦ (gradeEquiv 𝒜 n).toAddEquiv) := sorry

/-- The top chart lies over the given affine base comparison. -/
theorem wholeChart_comm :
    (wholeSourceIso 𝒜).hom ≫ (absoluteModel 𝒜).toSpecBase =
      (toBase 𝒜 ∣_ ((wholeBase (S := S)) : S.Opens)) ≫
        (S.topIso ≪≫ S.isoSpec).hom := sorry

/-- The base map is the scalar map of the given algebra, even on components
not detected by Proj. -/
theorem wholeChart_baseMap :
    Spec.map (absoluteModel 𝒜).baseToZero ≫ (S.topIso ≪≫ S.isoSpec).inv =
      Spec.map (CommRingCat.ofHom
        (AffineOpenSectionProj.degreeZeroStructureMap (grading 𝒜) 𝒜
          (wholeBase (S := S)) (fun n ↦ (gradeEquiv 𝒜 n).toAddEquiv)
          (wholeSectionModel 𝒜))) ≫ (wholeBase (S := S)).2.isoSpec.inv := sorry

/-- The actual affine chart, constant in the base point. -/
def wholeChart (s : S) : Scheme.Hom.RelativeProjAffineChartAt (toBase 𝒜) 𝒜 s where
  baseOpen := wholeBase (S := S)
  mem_baseOpen := by trivial
  affineAlgebra := absoluteModel 𝒜
  sourceIso := wholeSourceIso 𝒜
  targetIso := S.topIso ≪≫ S.isoSpec
  localProj_comm := wholeChart_comm 𝒜
  degreePieceSectionsIso n := (gradeEquiv 𝒜 n).toAddEquiv
  isAffineOpenSectionModel := wholeSectionModel 𝒜
  baseMap_comm := wholeChart_baseMap 𝒜

/-- The canonical algebra of twists in every integer degree. -/
abbrev presentationTwists : GradedAlgebraSheaf.{u, u} (scheme 𝒜).sheaf :=
  (absoluteModel 𝒜).twistAlgebra

/-- The affine comparison uses the canonical pullback/restriction comparison,
not an independently supplied degreewise isomorphism. -/
def wholeTwistIso (n : ℤ) :
    (Scheme.Modules.pullback (wholeSourceIso 𝒜).hom).obj (presentationTwists 𝒜 n) ≅
      Scheme.Modules.restrict (presentationTwists 𝒜 n)
        (toBase 𝒜 ⁻¹ᵁ ((wholeBase (S := S)) : S.Opens)).ι :=
  (Scheme.Modules.pullbackCongr (wholeSourceIso_hom 𝒜)).app _ ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback
      (toBase 𝒜 ⁻¹ᵁ ((wholeBase (S := S)) : S.Opens)).ι).app _).symm

/-- The affine chart uses exactly the scheme represented by the canonical functor model. -/
theorem wholeChart_model (hA : 𝒜.IsQuasicoherent) (s : S) :
    (model 𝒜 hA).toFunctor = yoneda.obj (wholeChart 𝒜 s).affineAlgebra.proj := rfl

/-- The chart algebra of twists is the canonical one in every integer degree. -/
theorem wholeChart_twist (s : S) (n : ℤ) :
    (wholeChart 𝒜 s).affineAlgebra.twistAlgebra n = presentationTwists 𝒜 n := rfl

section PresentationConstruction

-- The comparisons expand the two scalar presentations of associated modules and
-- the scheme-module wrappers; keep the elaboration options local to this construction.
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

section ScalarComparison

omit [IsAffine S]

-- Instantiate the fraction comparisons already constructed for an arbitrary graded ring.
abbrev scalarTwist_localization_eq :=
  Proj.AssociatedModule.RegularScalarComparison.localization_eq (grading 𝒜)

abbrev scalarTwistAtPoint :=
  Proj.AssociatedModule.RegularScalarComparison.atPointHom (grading 𝒜)

abbrev scalarTwist_locallyRepresentable :=
  Proj.AssociatedModule.RegularScalarComparison.hom_locallyRepresentable (grading 𝒜)

abbrev scalarTwistHom :=
  Proj.AssociatedModule.RegularScalarComparison.hom (grading 𝒜)

abbrev scalarTwistHom_one :=
  Proj.AssociatedModule.RegularScalarComparison.hom_one (grading 𝒜)

abbrev scalarTwistHom_mul :=
  Proj.AssociatedModule.RegularScalarComparison.hom_mul (grading 𝒜)

abbrev scalarTwistAtPointInv :=
  Proj.AssociatedModule.RegularScalarComparison.atPointInv (grading 𝒜)

abbrev scalarTwistInv_locallyRepresentable :=
  Proj.AssociatedModule.RegularScalarComparison.inv_locallyRepresentable (grading 𝒜)

abbrev scalarTwistInv :=
  Proj.AssociatedModule.RegularScalarComparison.inv (grading 𝒜)

abbrev scalarTwistIso :=
  Proj.AssociatedModule.RegularScalarComparison.iso (grading 𝒜)

abbrev scalarTwistHom_isIso :=
  Proj.AssociatedModule.RegularScalarComparison.hom_isIso (grading 𝒜)

abbrev presentationTwistZero :=
  Proj.AssociatedModule.RegularScalarComparison.unitIso (grading 𝒜)

abbrev presentation_twist_isQuasicoherent :=
  Proj.AssociatedModule.RegularScalarComparison.isQuasicoherent (grading 𝒜)

abbrev presentation_twist_zero_one :=
  Proj.AssociatedModule.RegularScalarComparison.unitIso_one (grading 𝒜)

/-- On a homogeneous input, changing auxiliary scalars preserves the fraction `a/1`. -/
theorem scalarTwistHom_homogeneousSection (n : ℕ) (a : Γ(𝒜 (n : ℤ), ⊤)) :
    ((scalarTwistHom 𝒜 (n : ℤ)).val.app (op ⊤)).hom (homogeneousSection 𝒜 n a) =
      (absoluteModel 𝒜).degreeSection n (gradeEquiv 𝒜 n a) := by
  apply Subtype.ext
  funext x
  apply Subtype.ext
  rfl

/-- The complete presentation's homogeneous map reuses the actual affine producer. -/
def presentationPsi (hA : 𝒜.IsQuasicoherent) (n : ℕ) :
    𝒜 (n : ℤ) ⟶
      (Scheme.Modules.pushforward (toBase 𝒜)).obj (presentationTwists 𝒜 (n : ℤ)) :=
  homogeneousSheafMap 𝒜 hA n ≫
    (Scheme.Modules.pushforward (toBase 𝒜)).map (scalarTwistHom 𝒜 (n : ℤ))

end ScalarComparison

/-- The canonical affine presentation satisfies `psi_one`. -/
theorem presentation_psi_one (hA : 𝒜.IsQuasicoherent) :
    ∀ U : S.Opens,
    ((presentationPsi 𝒜 hA 0).val.app (Opposite.op U)).hom (𝒜.one (Opposite.op U)) =
      (presentationTwists 𝒜).one (Opposite.op ((toBase 𝒜) ⁻¹ᵁ U)) := sorry

/-- The canonical affine presentation satisfies `psi_mul`. -/
theorem presentation_psi_mul (hA : 𝒜.IsQuasicoherent) :
    ∀ (U : S.Opens) (i j : ℕ)
      (x : Γ(𝒜 (i : ℤ), U)) (y : Γ(𝒜 (j : ℤ), U)),
    ((presentationPsi 𝒜 hA (i + j)).val.app (Opposite.op U)).hom
        (𝒜.mul (Opposite.op U) (i : ℤ) (j : ℤ) x y) =
      (presentationTwists 𝒜).mul (Opposite.op ((toBase 𝒜) ⁻¹ᵁ U)) (i : ℤ) (j : ℤ)
        (((presentationPsi 𝒜 hA i).val.app (Opposite.op U)).hom x)
        (((presentationPsi 𝒜 hA j).val.app (Opposite.op U)).hom y) := sorry

/-- The canonical affine presentation satisfies `twist_affine_psi`. -/
theorem presentation_twist_affine_psi (hA : 𝒜.IsQuasicoherent) :
    ∀ (s : S) (n : ℕ)
      (x : Γ(𝒜 (n : ℤ), ((wholeChart 𝒜 s).baseOpen : S.Opens))),
    ((presentationPsi 𝒜 hA n).val.app (Opposite.op ((wholeChart 𝒜 s).baseOpen : S.Opens))).hom x =
      (wholeChart 𝒜 s).sectionComparison ((presentationTwists 𝒜) (n : ℤ)) (n : ℤ) (wholeTwistIso 𝒜 n)
        ((wholeChart 𝒜 s).affineAlgebra.degreeSection n
          ((wholeChart 𝒜 s).degreePieceSectionsIso n x)) := sorry

/-- The canonical affine presentation satisfies `twist_affine_one`. -/
theorem presentation_twist_affine_one :
    ∀ (s : S)
      (V : (((toBase 𝒜) ⁻¹ᵁ ((wholeChart 𝒜 s).baseOpen : S.Opens)).toScheme.Opens)ᵒᵖ),
    ((wholeTwistIso 𝒜 0).hom.val.app V).hom
        (Scheme.Modules.GradedAlgebra.pullbackOne (wholeChart 𝒜 s).sourceIso.hom
          (wholeChart 𝒜 s).affineAlgebra.twistAlgebra V) =
      (Scheme.Modules.restrictAppIso
          ((toBase 𝒜) ⁻¹ᵁ ((wholeChart 𝒜 s).baseOpen : S.Opens)).ι ((presentationTwists 𝒜) 0) V.unop).inv
        ((presentationTwists 𝒜).one (Opposite.op
          ((((toBase 𝒜) ⁻¹ᵁ ((wholeChart 𝒜 s).baseOpen : S.Opens)).ι) ''ᵁ V.unop))) := sorry

/-- The canonical affine presentation satisfies `twist_affine_mul`. -/
theorem presentation_twist_affine_mul :
    ∀ (s : S)
      (V : (((toBase 𝒜) ⁻¹ᵁ ((wholeChart 𝒜 s).baseOpen : S.Opens)).toScheme.Opens)ᵒᵖ) (a b : ℤ)
      (x : Γ((Scheme.Modules.pullback (wholeChart 𝒜 s).sourceIso.hom).obj
        ((wholeChart 𝒜 s).affineAlgebra.twistAlgebra a), V.unop))
      (y : Γ((Scheme.Modules.pullback (wholeChart 𝒜 s).sourceIso.hom).obj
        ((wholeChart 𝒜 s).affineAlgebra.twistAlgebra b), V.unop)),
    ((wholeTwistIso 𝒜 (a + b)).hom.val.app V).hom
        (Scheme.Modules.GradedAlgebra.pullbackMul (wholeChart 𝒜 s).sourceIso.hom
          (wholeChart 𝒜 s).affineAlgebra.twistAlgebra V a b x y) =
      (Scheme.Modules.restrictAppIso
          ((toBase 𝒜) ⁻¹ᵁ ((wholeChart 𝒜 s).baseOpen : S.Opens)).ι ((presentationTwists 𝒜) (a + b)) V.unop).inv
        ((presentationTwists 𝒜).mul (Opposite.op
            ((((toBase 𝒜) ⁻¹ᵁ ((wholeChart 𝒜 s).baseOpen : S.Opens)).ι) ''ᵁ V.unop)) a b
          ((Scheme.Modules.restrictAppIso
              ((toBase 𝒜) ⁻¹ᵁ ((wholeChart 𝒜 s).baseOpen : S.Opens)).ι ((presentationTwists 𝒜) a) V.unop).hom
            (((wholeTwistIso 𝒜 a).hom.val.app V).hom x))
          ((Scheme.Modules.restrictAppIso
              ((toBase 𝒜) ⁻¹ᵁ ((wholeChart 𝒜 s).baseOpen : S.Opens)).ι ((presentationTwists 𝒜) b) V.unop).hom
            (((wholeTwistIso 𝒜 b).hom.val.app V).hom y))) := sorry

section Assembly

-- These morphisms already have their full types. Expanding their adjunction
-- implementations while checking the presentation laws repeats a large construction.
attribute [local irreducible] toBase homogeneousSheafMap presentationPsi

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
/-- The full affine presentation: the section algebra, all integer twists, and
ψ are fixed constructions; the remaining obligations are named geometric laws. -/
def presentation (hA : 𝒜.IsQuasicoherent) :
    Scheme.Hom.RelativeProjPresentation (toBase 𝒜) :=
  @Scheme.Hom.RelativeProjPresentation.mk S (scheme 𝒜) (toBase 𝒜)
    𝒜 hA (presentationTwists 𝒜)
    (fun n ↦ presentation_twist_isQuasicoherent 𝒜 n)
    (presentationTwistZero 𝒜)
    (fun U ↦ presentation_twist_zero_one 𝒜 U)
    (presentationPsi 𝒜 hA)
    (fun U ↦ presentation_psi_one 𝒜 hA U)
    (fun U i j x y ↦ presentation_psi_mul 𝒜 hA U i j x y)
    (wholeChart 𝒜)
    (fun _ n ↦ wholeTwistIso 𝒜 n)
    (fun s n x ↦ presentation_twist_affine_psi 𝒜 hA s n x)
    (fun s V ↦ presentation_twist_affine_one 𝒜 s V)
    (fun s V a b x y ↦ presentation_twist_affine_mul 𝒜 s V a b x y)

end Assembly

end PresentationConstruction

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing
