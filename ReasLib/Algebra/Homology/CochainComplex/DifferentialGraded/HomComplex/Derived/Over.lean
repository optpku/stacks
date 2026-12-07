module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Derived.Complexes
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex.Derived
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.CategoryTheory.MorphismProperty.Product
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Right
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Over
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.HomComplex.KInjective.Over

/-!
# Derived enriched Hom over an explicit base ring

This leaf is the reusable cochain-complex facade for an arbitrary commutative base ring `R`.
The cochain complexes still have integer cohomological grading, while their enriched Hom
objects live in `D(R)`.  Every call to the generic DG construction pins the canonical
`CochainComplex.differentialGradedCategory C R` owner explicitly; this keeps the `R`-linear
enrichment visible without installing a competing global instance.
-/

@[expose] public section

noncomputable section

universe r u v w x

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over.RHom

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

/-- The homotopy-level enriched Hom bifunctor for `R`-linear cochain complexes. -/
@[stacks 0CS6 "derived enriched Hom source over a base ring"]
noncomputable abbrev source :
    (DifferentialGradedCategory.K R (CochainComplex C ℤ))ᵒᵖ ×
        DifferentialGradedCategory.K R (CochainComplex C ℤ) ⥤
      DerivedCategory.{max r (v + 1)} (ModuleCat.{v} R) :=
  DifferentialGradedCategory.HomComplex.Derived.functor
    (R := R) (A := CochainComplex C ℤ)
    (DA := CochainComplex.differentialGradedCategory C R)

/-- The product quasi-isomorphism property used to derive both variables of `source`. -/
@[stacks 0CS6 "product quasi-isomorphisms for derived enriched Hom"]
abbrev qis :
    MorphismProperty
      ((DifferentialGradedCategory.K R (CochainComplex C ℤ))ᵒᵖ ×
        DifferentialGradedCategory.K R (CochainComplex C ℤ)) :=
  DifferentialGradedCategory.HomComplex.Derived.qis
    (DA := CochainComplex.differentialGradedCategory C R)
    (Over.quasiIso (R := R) (A := C))

/-- The localization of the two homotopy variables into an arbitrary derived category of `C`. -/
@[stacks 0CS6 "derived localization pair for enriched Hom"]
noncomputable abbrev localization [HasDerivedCategory.{w} C] :
    (DifferentialGradedCategory.K R (CochainComplex C ℤ))ᵒᵖ ×
        DifferentialGradedCategory.K R (CochainComplex C ℤ) ⥤
      (DerivedCategory.{w} C)ᵒᵖ × DerivedCategory.{w} C :=
  DifferentialGradedCategory.HomComplex.Derived.localization
    (DA := CochainComplex.differentialGradedCategory C R)
    (Over.derivedQ (R := R) (A := C))

/-- The existence condition for the total right-derived enriched Hom bifunctor. -/
@[stacks 0CS6 "existence of total derived enriched Hom"]
abbrev Has : Prop :=
  (source (R := R) (C := C)).HasPointwiseRightDerivedFunctor (qis (R := R) (C := C))

/-- On strict maps the existing homotopy Hom action is exactly localization of precomposition
followed by postcomposition. -/
@[simp] theorem source_map_ofHom
    {K₁ K₂ I₁ I₂ : CochainComplex C ℤ} (f : K₂ ⟶ K₁) (g : I₁ ⟶ I₂) :
    (source (R := R) (C := C)).map
      (X := (Opposite.op (⟨K₁⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)),
        (⟨I₁⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ))))
      (Y := (Opposite.op (⟨K₂⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)),
        (⟨I₂⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ))))
      (Quiver.Hom.op (@DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
          (CochainComplex.differentialGradedCategory C R) _ _ (Over.ofHom (R := R) f)),
        @DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
          (CochainComplex.differentialGradedCategory C R) _ _ (Over.ofHom (R := R) g)) =
      DerivedCategory.Q.map (homComplexMap (R := R) f g) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified Hom precomposition map inverts a quasi-isomorphism into a K-injective
target. This source-specific certificate keeps the canonical map visible. -/
theorem resolvingPrecomp_quasiIso {K₁ K₂ : CochainComplex C ℤ} (f : K₂ ⟶ K₁)
    [QuasiIso f] (I : CochainComplex C ℤ) [I.IsKInjective] :
    QuasiIso (homComplexMap (R := R) f (𝟙 I)) := by
  letI := HasDerivedCategory.standard C
  rw [_root_.quasiIso_iff]
  intro n
  rw [_root_.quasiIsoAt_iff_isIso_homologyMap,
    ConcreteCategory.isIso_iff_bijective]
  let e₁ := injectiveDerivedHomLinearEquiv_self (R := R) K₁ I n
  let e₂ := injectiveDerivedHomLinearEquiv_self (R := R) K₂ I n
  let e := Iso.homCongr (asIso (DerivedCategory.Q.map f)).symm
    (Iso.refl ((DerivedCategory.Q.obj I)⟦n⟧))
  have h : Function.Bijective (fun x => e₂.symm (e (e₁ x))) :=
    e₂.symm.bijective.comp (e.bijective.comp e₁.bijective)
  convert h using 1
  funext x
  apply e₂.injective
  simp only [LinearEquiv.apply_symm_apply]
  simpa [e₁, e₂, e, injectiveDerivedHomLinearEquiv_self,
    injectiveDerivedHomOfHomology, Iso.homCongr] using
      derivedHomOfHomology_naturality_source (R := R) f n x

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition between resolving targets is invertible because the target map already
has an inverse in the actual homotopy category. -/
theorem resolvingPostcomp_isIso (K : CochainComplex C ℤ)
    {I₁ I₂ : CochainComplex C ℤ} [I₁.IsKInjective] [I₂.IsKInjective]
    (g : I₁ ⟶ I₂) [QuasiIso g] :
    IsIso (DerivedCategory.Q.map (homComplexMap (R := R) (𝟙 K) g)) := by
  rw [← source_map_ofHom (R := R) (𝟙 K) g]
  letI : (⟨I₁⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)).obj.IsKInjective := by
    change I₁.IsKInjective
    infer_instance
  letI : (⟨I₂⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)).obj.IsKInjective := by
    change I₂.IsKInjective
    infer_instance
  haveI hg : IsIso (@DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
      (CochainComplex.differentialGradedCategory C R) _ _ (Over.ofHom (R := R) g)) := by
    refine Over.isIso_of_quasiIso_of_kInjective
      (X := (⟨I₁⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)))
      (Y := (⟨I₂⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)))
      (@DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
        (CochainComplex.differentialGradedCategory C R) _ _ (Over.ofHom (R := R) g)) ?_
    change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (_root_.CochainComplex.HomComplex.Cocycle.homOf
          (_root_.CochainComplex.HomComplex.Cocycle.ofHom g)))
    simpa only [_root_.CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self] using
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr (show QuasiIso g by infer_instance)
  let t :
      (Opposite.op (⟨K⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)),
        (⟨I₁⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ))) ⟶
      (Opposite.op (⟨K⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)),
        (⟨I₂⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ))) :=
    (𝟙 _,
      @DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
        (CochainComplex.differentialGradedCategory C R) _ _ (Over.ofHom (R := R) g))
  haveI : IsIso t := (isIso_prod_iff _ _ (f := t)).mpr
    ⟨(show IsIso (𝟙 (Opposite.op
      (⟨K⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)))) from inferInstance), hg⟩
  change IsIso ((source (R := R) (C := C)).map t)
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- On the good subcategory the existing Hom action inverts both denominators. -/
theorem source_map_isIso
    {X Y : (DifferentialGradedCategory.K R (CochainComplex C ℤ))ᵒᵖ ×
      DifferentialGradedCategory.K R (CochainComplex C ℤ)}
    (f : X ⟶ Y) [X.2.obj.IsKInjective] [Y.2.obj.IsKInjective]
    (hf : qis (R := R) (C := C) f) :
    IsIso ((source (R := R) (C := C)).map f) := by
  have h : ∀ (a : Y.1.unop ⟶ X.1.unop) (b : X.2 ⟶ Y.2),
      qis (R := R) (C := C) (a.op, b) →
      IsIso (DifferentialGradedCategory.HomComplex.Derived.mapHomotopy
        (DA := CochainComplex.differentialGradedCategory C R) a b) := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro a b hab
    have ha := hab.1
    have hb := hab.2
    change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (Over.toHom (R := R) a)) at ha
    change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (Over.toHom (R := R) b)) at hb
    letI : QuasiIso (Over.toHom (R := R) a) := (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp ha
    letI : QuasiIso (Over.toHom (R := R) b) := (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mp hb
    letI := resolvingPrecomp_quasiIso (R := R) (Over.toHom (R := R) a) X.2.obj
    letI := resolvingPostcomp_isIso (R := R) Y.1.unop.obj (Over.toHom (R := R) b)
    have heq : homComplexMap (R := R) (Over.toHom (R := R) a) (Over.toHom (R := R) b) =
        homComplexMap (R := R) (Over.toHom (R := R) a) (𝟙 X.2.obj) ≫
          homComplexMap (R := R) (𝟙 Y.1.unop.obj) (Over.toHom (R := R) b) := by
      simpa only [Category.id_comp, Category.comp_id] using
        (_root_.CochainComplex.HomComplex.map_comp R (Over.toHom (R := R) a) (𝟙 _)
          (𝟙 _) (Over.toHom (R := R) b))
    haveI : IsIso (DerivedCategory.Q.map
        (homComplexMap (R := R) (Over.toHom (R := R) a) (Over.toHom (R := R) b))) := by
      rw [heq, Functor.map_comp]
      infer_instance
    have hmap : DifferentialGradedCategory.HomComplex.Derived.mapHomotopy
        (DA := CochainComplex.differentialGradedCategory C R)
        (@DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
          (CochainComplex.differentialGradedCategory C R) _ _ a)
        (@DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
          (CochainComplex.differentialGradedCategory C R) _ _ b) =
        DerivedCategory.Q.map (homComplexMap (R := R) (Over.toHom (R := R) a) (Over.toHom (R := R) b)) := by
      rw [DifferentialGradedCategory.HomComplex.Derived.mapHomotopy_mk
        (DA := CochainComplex.differentialGradedCategory C R)]
      change DerivedCategory.Q.map
          (DifferentialGradedCategory.HomComplex.Derived.compMap
            (DA := CochainComplex.differentialGradedCategory C R) a b) =
        DerivedCategory.Q.map
          (DifferentialGradedCategory.HomComplex.Derived.compMap
            (DA := CochainComplex.differentialGradedCategory C R)
            (Over.ofHom (R := R) (Over.toHom (R := R) a)) (Over.ofHom (R := R) (Over.toHom (R := R) b)))
      rw [show Over.ofHom (R := R) (Over.toHom (R := R) a) = a from
        _root_.CochainComplex.HomComplex.Cocycle.ofHom_homOf_eq_self a,
        show Over.ofHom (R := R) (Over.toHom (R := R) b) = b from
          _root_.CochainComplex.HomComplex.Cocycle.ofHom_homOf_eq_self b]
    exact Eq.mpr (congrArg (fun m => IsIso m) hmap) (by infer_instance)
  exact h f.1.unop f.2 hf


/-- Replace only the covariant entry by the supplied strict functorial resolution. -/
def resolutionPair (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :=
  (𝟭 (DifferentialGradedCategory.K R (CochainComplex C ℤ))).op.prod
    (DifferentialGradedCategory.Representable.Complexes.resolving (R := R) J)

/-- The pair augmentation retains the actual strict augmentation in its second entry. -/
def resolutionPairUnit (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    𝟭 _ ⟶ resolutionPair (R := R) J where
  app X := (𝟙 _, (DifferentialGradedCategory.Representable.Complexes.augmentation (R := R) J).app X.2)
  naturality X Y f := by
    apply Prod.ext
    · change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
      simp
    · exact (DifferentialGradedCategory.Representable.Complexes.augmentation (R := R) J).naturality f.2

/-- Pair augmentation is a denominator, using the actual quasi-isomorphism to the resolution. -/
theorem resolutionPairUnit_mem
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    qis (R := R) (C := C) ((resolutionPairUnit (R := R) J).app X) := by
  constructor
  · exact MorphismProperty.id_mem _ _
  · exact DifferentialGradedCategory.Representable.Complexes.augmentation_mem J X.2

/-- The replacement Hom functor inverts denominators by the two K-injective Hom computations. -/
theorem resolutionPair_inverts
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    (qis (R := R) (C := C)).IsInvertedBy
      (resolutionPair (R := R) J ⋙ source (R := R) (C := C)) := by
  intro X Y f hf
  letI : ((resolutionPair (R := R) J).obj X).2.obj.IsKInjective := J.isKInjective X.2.obj
  letI : ((resolutionPair (R := R) J).obj Y).2.obj.IsKInjective := J.isKInjective Y.2.obj
  exact source_map_isIso ((resolutionPair (R := R) J).map f)
    ⟨hf.1, DifferentialGradedCategory.Representable.Complexes.comparison_mem J f.2 hf.2⟩

/-- Augmentation on a replacement value is the specified Hom-complex isomorphism. -/
theorem resolutionPairUnit_isIso
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    IsIso ((source (R := R) (C := C)).map
      ((resolutionPairUnit (R := R) J).app ((resolutionPair (R := R) J).obj X))) := by
  letI : ((resolutionPair (R := R) J).obj X).2.obj.IsKInjective := J.isKInjective X.2.obj
  letI : ((resolutionPair (R := R) J).obj ((resolutionPair (R := R) J).obj X)).2.obj.IsKInjective :=
    J.isKInjective (J.toFunctor.obj X.2.obj)
  exact source_map_isIso
    (X := (resolutionPair (R := R) J).obj X)
    (Y := (resolutionPair (R := R) J).obj ((resolutionPair (R := R) J).obj X))
    ((resolutionPairUnit (R := R) J).app ((resolutionPair (R := R) J).obj X))
    (resolutionPairUnit_mem J _)

/-- The actual pointwise Kan cocone at a strict pair, using the supplied resolving complex. -/
def resolutionCocone
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :=
  let W := qis (R := R) (C := C)
  let F := source (R := R) (C := C)
  let G := resolutionPair (R := R) J ⋙ F
  let e := Localization.fac G (resolutionPair_inverts J) W.Q
  let η := Functor.whiskerRight (resolutionPairUnit (R := R) J) F ≫ e.inv
  ((Functor.LeftExtension.mk _ η).coconeAt (W.Q.obj X)).extend (e.hom.app X)

/-- The vertex of the Kan cocone is the strict Hom complex into the actual resolution. -/
@[simp] theorem resolutionCocone_pt
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    (resolutionCocone (R := R) J X).pt =
      DerivedCategory.Q.obj (homComplex (R := R) X.1.unop.obj (J.toFunctor.obj X.2.obj)) := rfl

/-- Descent from the actual Hom resolution cocone is evaluation at the inverse augmentation. -/
def resolutionDesc
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X)
    (s : CategoryTheory.Limits.Cocone
      (CostructuredArrow.proj (qis (R := R) (C := C)).Q
        ((qis (R := R) (C := C)).Q.obj X) ⋙ source (R := R) (C := C))) :=
  s.ι.app (CostructuredArrow.mk
    (Localization.isoOfHom (qis (R := R) (C := C)).Q (qis (R := R) (C := C))
      ((resolutionPairUnit (R := R) J).app X) (resolutionPairUnit_mem J X)).inv)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two pair augmentations agree because only the covariant complex is resolved. -/
theorem resolutionPair_map_unit
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    (resolutionPair (R := R) J).map ((resolutionPairUnit (R := R) J).app X) =
      (resolutionPairUnit (R := R) J).app ((resolutionPair (R := R) J).obj X) := by
  apply Prod.ext
  · simp [resolutionPair, resolutionPairUnit]
  · exact DifferentialGradedCategory.Representable.Complexes.resolving_map_augmentation J X.2

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- At the inverse pair augmentation the specified cocone leg is the identity. -/
@[simp] theorem resolutionCocone_ι_augmentation
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    (resolutionCocone (R := R) J X).ι.app (CostructuredArrow.mk
      (Localization.isoOfHom (qis (R := R) (C := C)).Q (qis (R := R) (C := C))
        ((resolutionPairUnit (R := R) J).app X) (resolutionPairUnit_mem J X)).inv) = 𝟙 _ := by
  let W := qis (R := R) (C := C)
  let F := source (R := R) (C := C)
  let G := resolutionPair (R := R) J ⋙ F
  let T := Localization.lift G (resolutionPair_inverts J) W.Q
  let e := Localization.fac G (resolutionPair_inverts J) W.Q
  let i := Localization.isoOfHom W.Q W ((resolutionPairUnit (R := R) J).app X)
    (resolutionPairUnit_mem J X)
  change ((F.map ((resolutionPairUnit (R := R) J).app
      ((resolutionPair (R := R) J).obj X)) ≫ e.inv.app _) ≫ T.map i.inv) ≫ e.hom.app X = _
  simp only [Category.assoc]
  rw [← resolutionPair_map_unit J X]
  change G.map ((resolutionPairUnit (R := R) J).app X) ≫
    e.inv.app _ ≫ T.map i.inv ≫ e.hom.app X = _
  rw [e.inv.naturality_assoc]
  change e.inv.app X ≫ T.map i.hom ≫ T.map i.inv ≫ e.hom.app X = _
  rw [← T.map_comp_assoc, i.hom_inv_id]
  change e.inv.app X ≫ T.map (𝟙 _) ≫ e.hom.app X = 𝟙 _
  rw [T.map_id]
  change e.inv.app X ≫ (𝟙 _ ≫ e.hom.app X) = 𝟙 _
  rw [Category.id_comp]
  exact e.inv_hom_id_app X

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The displayed pair descent factors every leg of the actual resolution cocone. -/
theorem resolutionDesc_fac
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X)
    (s : CategoryTheory.Limits.Cocone
      (CostructuredArrow.proj (qis (R := R) (C := C)).Q
        ((qis (R := R) (C := C)).Q.obj X) ⋙ source (R := R) (C := C)))
    (j : CostructuredArrow (qis (R := R) (C := C)).Q ((qis (R := R) (C := C)).Q.obj X)) :
    (resolutionCocone (R := R) J X).ι.app j ≫ resolutionDesc (R := R) J X s = s.ι.app j := by
  let W := qis (R := R) (C := C)
  let L := W.Q
  let F := source (R := R) (C := C)
  let η := resolutionPairUnit (R := R) J
  let i := Localization.isoOfHom L W (η.app X) (resolutionPairUnit_mem J X)
  letI := Over.QuasiIso.isSaturatedMultiplicativeSystem (R := R) (A := C)
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W j.hom
  obtain ⟨χ, hχ⟩ :=
    (MorphismProperty.RightFraction.mk (η.app X) (resolutionPairUnit_mem J X) φ.s).exists_leftFraction
  change φ.s ≫ χ.s = η.app X ≫ χ.f at hχ
  let r := η.app χ.Y'
  let δ := φ.s ≫ χ.s ≫ r
  have hδ : W δ := W.comp_mem _ _ φ.hs
    (W.comp_mem _ _ χ.hs (resolutionPairUnit_mem J χ.Y'))
  let v := CostructuredArrow.mk (Localization.isoOfHom L W δ hδ).inv
  have hηa : η.app X ≫ (χ.f ≫ r) = δ := by
    calc
      η.app X ≫ (χ.f ≫ r) = (η.app X ≫ χ.f) ≫ r := (Category.assoc _ _ _).symm
      _ = (φ.s ≫ χ.s) ≫ r := congrArg (fun z => z ≫ r) hχ.symm
      _ = δ := Category.assoc _ _ _
  have ha : W (χ.f ≫ r) := by
    have hh : W (η.app X ≫ (χ.f ≫ r)) := by rw [hηa]; exact hδ
    constructor
    · change Over.quasiIso (R := R) (A := C) (χ.f ≫ r).1.unop
      have h₁ := hh.1
      change Over.quasiIso (R := R) (A := C) ((χ.f ≫ r).1.unop ≫ 𝟙 _) at h₁
      simpa only [Category.comp_id] using h₁
    · intro n
      let H := Over.toMathlib (R := R) (C := C) ⋙
        HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n
      change IsIso (H.map (χ.f ≫ r).2)
      haveI : IsIso (H.map (η.app X).2) := (resolutionPairUnit_mem J X).2 n
      haveI : IsIso (H.map (η.app X).2 ≫ H.map (χ.f ≫ r).2) := by
        have hn := hh.2 n
        change IsIso (H.map ((η.app X).2 ≫ (χ.f ≫ r).2)) at hn
        simpa only [H.map_comp] using hn
      exact (MorphismProperty.isomorphisms C).of_precomp
        (W' := MorphismProperty.isomorphisms C)
        (H.map (η.app X).2) (H.map (χ.f ≫ r).2)
        (by infer_instance) (by infer_instance)
  let a : CostructuredArrow.mk i.inv ⟶ v := CostructuredArrow.homMk (χ.f ≫ r) (by
    change L.map (χ.f ≫ r) ≫ (Localization.isoOfHom L W δ hδ).inv = i.inv
    haveI := Localization.inverts L W (η.app X) (resolutionPairUnit_mem J X)
    apply (cancel_epi (L.map (η.app X))).mp
    rw [← L.map_comp_assoc, hηa]
    change (Localization.isoOfHom L W δ hδ).hom ≫
        (Localization.isoOfHom L W δ hδ).inv = i.hom ≫ i.inv
    simp only [Iso.hom_inv_id]
    rfl)
  have hbL : L.map (χ.s ≫ r) ≫ (Localization.isoOfHom L W δ hδ).inv =
      (Localization.isoOfHom L W φ.s φ.hs).inv := by
    haveI := Localization.inverts L W φ.s φ.hs
    apply (cancel_epi (L.map φ.s)).mp
    rw [← L.map_comp_assoc]
    change (Localization.isoOfHom L W δ hδ).hom ≫
        (Localization.isoOfHom L W δ hδ).inv =
      (Localization.isoOfHom L W φ.s φ.hs).hom ≫ (Localization.isoOfHom L W φ.s φ.hs).inv
    simp only [Iso.hom_inv_id]
  let b : j ⟶ v := CostructuredArrow.homMk (φ.f ≫ χ.s ≫ r) (by
    change L.map (φ.f ≫ χ.s ≫ r) ≫ (Localization.isoOfHom L W δ hδ).inv = j.hom
    rw [L.map_comp, Category.assoc, hbL]
    exact hφ.symm)
  letI : ((resolutionPair (R := R) J).obj X).2.obj.IsKInjective := J.isKInjective X.2.obj
  letI : ((resolutionPair (R := R) J).obj χ.Y').2.obj.IsKInjective := J.isKInjective χ.Y'.2.obj
  haveI : IsIso (F.map (χ.f ≫ r)) := source_map_isIso (χ.f ≫ r) ha
  have hc := (resolutionCocone (R := R) J X).ι.naturality a
  change F.map (χ.f ≫ r) ≫ (resolutionCocone (R := R) J X).ι.app v =
    (resolutionCocone (R := R) J X).ι.app (CostructuredArrow.mk i.inv) ≫ 𝟙 _ at hc
  have hc' : F.map (χ.f ≫ r) ≫ (resolutionCocone (R := R) J X).ι.app v = 𝟙 _ := by
    dsimp only [i, η, L, W] at hc
    rw [resolutionCocone_ι_augmentation] at hc
    exact hc.trans (Category.comp_id _)
  have hv : (resolutionCocone (R := R) J X).ι.app v ≫ resolutionDesc (R := R) J X s =
      s.ι.app v := by
    apply (cancel_epi (F.map (χ.f ≫ r))).mp
    rw [← Category.assoc, hc', Category.id_comp]
    have h := s.ι.naturality a
    change F.map (χ.f ≫ r) ≫ s.ι.app v = resolutionDesc (R := R) J X s ≫ 𝟙 _ at h
    exact (h.trans (Category.comp_id _)).symm
  have hcb := (resolutionCocone (R := R) J X).ι.naturality b
  change F.map (φ.f ≫ χ.s ≫ r) ≫ (resolutionCocone (R := R) J X).ι.app v =
    (resolutionCocone (R := R) J X).ι.app j ≫ 𝟙 _ at hcb
  have hcb' : F.map (φ.f ≫ χ.s ≫ r) ≫ (resolutionCocone (R := R) J X).ι.app v =
      (resolutionCocone (R := R) J X).ι.app j := hcb.trans (Category.comp_id _)
  rw [← hcb', Category.assoc, hv]
  have h := s.ι.naturality b
  change F.map (φ.f ≫ χ.s ≫ r) ≫ s.ι.app v = s.ι.app j ≫ 𝟙 _ at h
  exact h.trans (Category.comp_id _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The displayed pair descent is the unique map factoring the cocone legs. -/
theorem resolutionDesc_uniq
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X)
    (s : CategoryTheory.Limits.Cocone
      (CostructuredArrow.proj (qis (R := R) (C := C)).Q
        ((qis (R := R) (C := C)).Q.obj X) ⋙ source (R := R) (C := C)))
    (m : (resolutionCocone (R := R) J X).pt ⟶ s.pt)
    (hm : ∀ j, (resolutionCocone (R := R) J X).ι.app j ≫ m = s.ι.app j) :
    m = resolutionDesc (R := R) J X s := by
  have h := hm (CostructuredArrow.mk
    (Localization.isoOfHom (qis (R := R) (C := C)).Q (qis (R := R) (C := C))
      ((resolutionPairUnit (R := R) J).app X) (resolutionPairUnit_mem J X)).inv)
  simpa only [resolutionCocone_ι_augmentation, Category.id_comp, resolutionDesc] using h

/-- The colimit witness retains the explicit pair descent as its data field. -/
def resolutionIsColimit
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    CategoryTheory.Limits.IsColimit (resolutionCocone (R := R) J X) where
  desc := resolutionDesc (R := R) J X
  fac := resolutionDesc_fac J X
  uniq := resolutionDesc_uniq J X

/-- The pointwise derived value is compared with the actual resolution cocone, whose
descent is evaluation at the inverse augmentation. Neither map is selected from an
existence assertion about isomorphic objects. -/
def resolutionValueIso [Has (R := R) (C := C)]
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    DerivedCategory.Q.obj
        (homComplex (R := R) X.1.unop.obj (J.toFunctor.obj X.2.obj)) ≅
      Functor.RightDerived.Value.obj (source (R := R) (C := C))
        (qis (R := R) (C := C)) X :=
  (resolutionIsColimit (R := R) J X).coconePointUniqueUpToIso
    (Limits.colimit.isColimit
      (CostructuredArrow.proj (qis (R := R) (C := C)).Q
        ((qis (R := R) (C := C)).Q.obj X) ⋙ source (R := R) (C := C)))

/-- The forward comparison is the explicit resolution descent. -/
@[simp]
theorem resolutionValueIso_hom [Has (R := R) (C := C)]
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    (resolutionValueIso (R := R) J X).hom = resolutionDesc (R := R) J X
      (Limits.colimit.cocone
        (CostructuredArrow.proj (qis (R := R) (C := C)).Q
          ((qis (R := R) (C := C)).Q.obj X) ⋙ source (R := R) (C := C))) := rfl

/-- The inverse comparison is induced by the displayed resolution cocone. -/
@[simp]
theorem resolutionValueIso_inv [Has (R := R) (C := C)]
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X) :
    (resolutionValueIso (R := R) J X).inv = Limits.colimit.desc
      (CostructuredArrow.proj (qis (R := R) (C := C)).Q
        ((qis (R := R) (C := C)).Q.obj X) ⋙ source (R := R) (C := C))
      (resolutionCocone (R := R) J X) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A K-injective covariant entry computes simultaneous `R`-linear derived Hom independently of
the contravariant entry. -/
@[stacks 070Y "K-injective computation of explicit-base-ring derived Hom"]
theorem computesAt_of_kInjective (M I : CochainComplex C ℤ) [I.IsKInjective] :
    Functor.RightDerived.ComputesAt (source (R := R) (C := C)) (qis (R := R) (C := C))
      (Opposite.op
          (⟨M⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)),
        (⟨I⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ))) := by
  letI := Over.QuasiIso.isSaturatedMultiplicativeSystem (R := R) (A := C)
  apply Functor.RightDerived.ComputesAt.of_denominator_refinements
  intro Y s hs
  let I' : DifferentialGradedCategory.K R (CochainComplex C ℤ) := ⟨I⟩
  letI : I'.obj.IsKInjective := ‹I.IsKInjective›
  obtain ⟨r, hr⟩ := (Over.quasiIso_precomp_bijective_to_kInjective
    (R := R) s.2 hs.2 I').surjective (𝟙 I')
  change s.2 ≫ r = 𝟙 I' at hr
  have hrq : Over.quasiIso (R := R) (A := C) r := by
    intro n
    let H := Over.toMathlib (R := R) (C := C) ⋙
      HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n
    change IsIso (H.map r)
    haveI : IsIso (H.map s.2) := hs.2 n
    haveI : IsIso (H.map s.2 ≫ H.map r) := by
      rw [← H.map_comp, hr, H.map_id]
      infer_instance
    exact IsIso.of_isIso_comp_left (H.map s.2) (H.map r)
  let Z := (Y.1, I')
  let t : Y ⟶ Z := (𝟙 _, r)
  have ht : qis (R := R) (C := C) t := ⟨MorphismProperty.id_mem _ _, hrq⟩
  refine ⟨Z, t, ht, ?_⟩
  exact source_map_isIso (s ≫ t) ((qis (R := R) (C := C)).comp_mem _ _ hs ht)

/-- Objectwise K-injective resolutions suffice for explicit-base-ring enriched derived Hom to
exist. -/
@[stacks 0CS6 "explicit-base-ring derived Hom from K-injective resolutions"]
theorem ofResolutions
    (h : ∀ K : CochainComplex C ℤ,
      Nonempty (_root_.CochainComplex.KInjectiveResolution K)) :
    Has (R := R) (C := C) := by
  apply Functor.RightDerived.EverywhereDefined.hasPointwise_of_exists_computesAt
  intro X
  obtain ⟨I⟩ := h X.2.obj
  let f : X.2 ⟶ (⟨I.complex⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)) :=
    @DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
      (CochainComplex.differentialGradedCategory C R) _ _ (Over.ofHom (R := R) I.ι)
  refine ⟨(X.1, ⟨I.complex⟩), (𝟙 _, f), ⟨MorphismProperty.id_mem _ _, ?_⟩,
    computesAt_of_kInjective X.1.unop.obj I.complex⟩
  change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      (_root_.CochainComplex.HomComplex.Cocycle.homOf
        (_root_.CochainComplex.HomComplex.Cocycle.ofHom I.ι)))
  simpa only [_root_.CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self] using
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr
      (show QuasiIso I.ι by infer_instance)

/-- A functorial K-injective resolution makes explicit-base-ring enriched derived Hom exist. -/
@[stacks 0CS6 "explicit-base-ring derived Hom from functorial resolutions"]
theorem ofFunctorialResolution
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    Has (R := R) (C := C) :=
  fun X => ⟨⟨⟨resolutionCocone (R := R) J X, resolutionIsColimit J X⟩⟩⟩

/-- A Grothendieck abelian `R`-linear category has simultaneous derived enriched Hom. -/
@[stacks 0CS6 "existence of generic derived enriched Hom in a Grothendieck category"]
theorem hasRightDerivedFunctor [IsGrothendieckAbelian.{x} C] :
    Has (R := R) (C := C) :=
  ofFunctorialResolution (_root_.CochainComplex.KInjectiveResolution.Construction.functorial C)

/-- The explicit K-injective cocones also provide the total right-derived-functor
existence certificate used by `RHom.functor`.  This is exposed separately from
`hasRightDerivedFunctor`, whose historical `Has` abbreviation records the pointwise
Kan-extension data. -/
@[stacks 0CS6 "total right-derived existence from explicit K-injective cocones"]
theorem hasTotalRightDerivedFunctor [IsGrothendieckAbelian.{x} C] :
    (source (R := R) (C := C)).HasRightDerivedFunctor
      (qis (R := R) (C := C)) := by
  letI : Has (R := R) (C := C) := hasRightDerivedFunctor (R := R) (C := C)
  infer_instance

/-- The same actual Grothendieck replacement supplies enriched representable Hom with its
endomorphism-DGA action. This is the K-injective branch, not the general 09LK criterion. -/
theorem hasEnrichedRepresentable [IsGrothendieckAbelian.{x} C] (M : CochainComplex C ℤ) :
    @DifferentialGradedCategory.Representable.HasDerivedFunctor R _ (CochainComplex C ℤ)
      (CochainComplex.differentialGradedCategory C R) M
      (Over.quasiIso (R := R) (A := C)) :=
  DifferentialGradedCategory.Representable.Complexes.hasDerivedFunctor M
    (_root_.CochainComplex.KInjectiveResolution.Construction.functorial C)

/-- The total derived enriched Hom bifunctor on arbitrary objects of `D(C)`. -/
@[stacks 0CS6 "total derived enriched Hom bifunctor"]
noncomputable abbrev functor [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] :
    (DerivedCategory.{w} C)ᵒᵖ × DerivedCategory.{w} C ⥤
      DerivedCategory.{max r (v + 1)} (ModuleCat.{v} R) :=
  DifferentialGradedCategory.HomComplex.Derived.RHom.functor
    (Over.derivedQ (R := R) (A := C))
    (Over.quasiIso (R := R) (A := C))
    (DA := CochainComplex.differentialGradedCategory C R)

/-- The curried total derived enriched Hom functor, with source variable first. -/
@[stacks 0CS6 "curried total derived enriched Hom"]
noncomputable abbrev curried [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] :
    (DerivedCategory.{w} C)ᵒᵖ ⥤ DerivedCategory.{w} C ⥤
      DerivedCategory.{max r (v + 1)} (ModuleCat.{v} R) :=
  DifferentialGradedCategory.HomComplex.Derived.RHom.curried
    (Over.derivedQ (R := R) (A := C))
    (Over.quasiIso (R := R) (A := C))
    (DA := CochainComplex.differentialGradedCategory C R)

/-- The total derived enriched Hom functor with a fixed target and varying source. -/
@[stacks 0CS6 "source-variable total derived enriched Hom"]
noncomputable abbrev sourceFunctor [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] (N : DerivedCategory.{w} C) :
    (DerivedCategory.{w} C)ᵒᵖ ⥤
      DerivedCategory.{max r (v + 1)} (ModuleCat.{v} R) :=
  DifferentialGradedCategory.HomComplex.Derived.RHom.sourceFunctor
    (Over.derivedQ (R := R) (A := C))
    (Over.quasiIso (R := R) (A := C)) N
    (DA := CochainComplex.differentialGradedCategory C R)

/-- The total derived enriched Hom functor with a fixed source and varying target. -/
@[stacks 0CS6 "target-variable total derived enriched Hom"]
noncomputable abbrev targetFunctor [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] (M : (DerivedCategory.{w} C)ᵒᵖ) :
    DerivedCategory.{w} C ⥤
      DerivedCategory.{max r (v + 1)} (ModuleCat.{v} R) :=
  DifferentialGradedCategory.HomComplex.Derived.RHom.targetFunctor
    (Over.derivedQ (R := R) (A := C))
    (Over.quasiIso (R := R) (A := C)) M
    (DA := CochainComplex.differentialGradedCategory C R)

/-- The universal map from homotopy-level enriched Hom to total derived enriched Hom. -/
@[stacks 0CS6 "unit for total derived enriched Hom"]
noncomputable abbrev unit [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] :
    source (R := R) (C := C) ⟶
      localization (R := R) (C := C) ⋙ functor (R := R) (C := C) :=
  DifferentialGradedCategory.HomComplex.Derived.RHom.unit
    (Over.derivedQ (R := R) (A := C))
    (Over.quasiIso (R := R) (A := C))
    (DA := CochainComplex.differentialGradedCategory C R)

/-- The explicit-base-ring derived-Hom unit evaluated on strict cochain complexes. -/
@[stacks 0CS6 "strict-complex component of explicit-base-ring derived Hom"]
noncomputable abbrev unitApp [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] (M N : CochainComplex C ℤ) :=
  (unit (R := R) (C := C)).app
    (Opposite.op
        (⟨M⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)),
      (⟨N⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)))

/-- A K-injective covariant entry makes the explicit-base-ring derived-Hom unit invertible. -/
@[stacks 070Y "K-injective explicit-base-ring derived-Hom unit isomorphism"]
theorem unitApp_isIso_of_kInjective [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] (M I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (unitApp (R := R) (C := C) M I) :=
  (Functor.RightDerived.ComputesAt.unitIso
    (source (R := R) (C := C)) (qis (R := R) (C := C))
    (localization (R := R) (C := C)) _
    (computesAt_of_kInjective (R := R) (C := C) M I)).isIso_hom

/-- The canonical isomorphism from strict `R`-linear Hom into a K-injective target to derived
enriched Hom. -/
@[stacks 070Y "K-injective strict model of explicit-base-ring derived Hom"]
noncomputable def unitAppIsoOfKInjective [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] (M I : CochainComplex C ℤ) [I.IsKInjective] :=
  @asIso _ _ _ _ (unitApp (R := R) (C := C) M I)
    (unitApp_isIso_of_kInjective (R := R) (C := C) M I)

/-- Replace the covariant member of a pair by a chosen K-injective resolution. -/
@[stacks 090Y "K-injective replacement for explicit-base-ring derived Hom"]
def replacement (M : CochainComplex C ℤ) {N : CochainComplex C ℤ}
    (I : _root_.CochainComplex.KInjectiveResolution N) :
    (Opposite.op
          (⟨M⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)),
        (⟨N⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ))) ⟶
      (Opposite.op
          (⟨M⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ)),
        (⟨I.complex⟩ : DifferentialGradedCategory.K R (CochainComplex C ℤ))) :=
  (𝟙 _,
    @DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
      (CochainComplex.differentialGradedCategory C R) _ _ (Over.ofHom (R := R) I.ι))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- K-injective replacement belongs to the product quasi-isomorphism system. -/
@[stacks 090Y "K-injective replacement is an explicit-base-ring RHom denominator"]
theorem replacement_mem (M : CochainComplex C ℤ) {N : CochainComplex C ℤ}
    (I : _root_.CochainComplex.KInjectiveResolution N) :
    qis (R := R) (C := C) (replacement (R := R) M I) := by
  constructor
  · exact MorphismProperty.id_mem _ _
  · change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
        (CochainComplex.HomComplex.Cocycle.homOf
          (CochainComplex.HomComplex.Cocycle.ofHom I.ι)))
    simpa only [CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self] using
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr I.hw

/-- A K-injective resolution gives the strict Hom-complex model of explicit-base-ring derived
Hom. -/
@[stacks 0CS6 "K-injective resolution model of explicit-base-ring derived Hom"]
noncomputable def resolutionModelIso [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] (M : CochainComplex C ℤ) {N : CochainComplex C ℤ}
    (I : _root_.CochainComplex.KInjectiveResolution N) :
    DerivedCategory.Q.obj (Over.homComplex (R := R) M I.complex) ≅
      (functor (R := R) (C := C)).obj
        (Opposite.op (DerivedCategory.Q.obj M), DerivedCategory.Q.obj N) :=
  unitAppIsoOfKInjective (R := R) (C := C) M I.complex ≪≫
    (functor (R := R) (C := C)).mapIso
      (Localization.isoOfHom (localization (R := R) (C := C))
        (qis (R := R) (C := C)) (replacement (R := R) M I)
        (replacement_mem (R := R) M I)).symm ≪≫
    (functor (R := R) (C := C)).mapIso
      (Iso.prod
        (Over.derivedQObjIso (R := R) (A := C) M).symm.op
        (Over.derivedQObjIso (R := R) (A := C) N))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forward resolution-model comparison is the derived-Hom unit followed by transport to
the standard derived-category presentation. -/
@[simp, stacks 0CS6 "forward explicit-base-ring RHom resolution comparison"]
theorem resolutionModelIso_hom [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] (M : CochainComplex C ℤ) {N : CochainComplex C ℤ}
    (I : _root_.CochainComplex.KInjectiveResolution N) :
    (resolutionModelIso (R := R) (C := C) M I).hom =
      unitApp (R := R) (C := C) M I.complex ≫
        (functor (R := R) (C := C)).map
          (Localization.isoOfHom (localization (R := R) (C := C))
            (qis (R := R) (C := C)) (replacement (R := R) M I)
            (replacement_mem (R := R) M I)).inv ≫
        (functor (R := R) (C := C)).map
          (Iso.prod
            (Over.derivedQObjIso (R := R) (A := C) M).symm.op
            (Over.derivedQObjIso (R := R) (A := C) N)).hom := by
  simp [resolutionModelIso, unitAppIsoOfKInjective, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse resolution-model comparison first returns to the enriched localization
presentation and then uses the inverse K-injective unit. -/
@[simp, stacks 0CS6 "inverse explicit-base-ring RHom resolution comparison"]
theorem resolutionModelIso_inv [HasDerivedCategory.{w} C]
    [Has (R := R) (C := C)] (M : CochainComplex C ℤ) {N : CochainComplex C ℤ}
    (I : _root_.CochainComplex.KInjectiveResolution N) :
    (resolutionModelIso (R := R) (C := C) M I).inv =
      (functor (R := R) (C := C)).map
          (Iso.prod
            (Over.derivedQObjIso (R := R) (A := C) M).symm.op
            (Over.derivedQObjIso (R := R) (A := C) N)).inv ≫
        (functor (R := R) (C := C)).map
          (Localization.isoOfHom (localization (R := R) (C := C))
            (qis (R := R) (C := C)) (replacement (R := R) M I)
            (replacement_mem (R := R) M I)).hom ≫
        (unitAppIsoOfKInjective (R := R) (C := C) M I.complex).inv := by
  simp [resolutionModelIso, unitAppIsoOfKInjective, Category.assoc]

end CategoryTheory.CochainComplex.Enriched.Over.RHom
