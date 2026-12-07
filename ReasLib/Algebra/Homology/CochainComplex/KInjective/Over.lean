module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.FunctorialResolution
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Replacement
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Construction

/-!
# K-injective localization over an explicit base ring

The K-injective resolution model is independent of the scalar presentation of a cochain complex,
but its homotopy category remembers the chosen `R`-linear enrichment.  This leaf exposes that
model and its localization once, for arbitrary commutative `R`.
-/

@[expose] public section

noncomputable section

universe r u v w g

open CategoryTheory
open CategoryTheory.Limits
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace CategoryTheory.CochainComplex.Enriched.Over.KInjective

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

/-- K-injective objects in the explicit `R`-linear cochain homotopy category. -/
@[stacks 0CS6 "K-injective objects over an explicit base ring"]
def property : ObjectProperty (DifferentialGradedCategory.K R (CochainComplex C ℤ)) :=
  fun K => K.obj.IsKInjective

/-- Membership in the explicit-base-ring K-injective subcategory is strict K-injectivity. -/
@[simp]
theorem property_iff (K : DifferentialGradedCategory.K R (CochainComplex C ℤ)) :
    property (R := R) K ↔ K.obj.IsKInjective := Iff.rfl

/-- A full-subcategory object carries its K-injectivity proof as an instance. -/
@[stacks 0CS6 "explicit-base-ring K-injective model instance"]
instance fullSubcategoryIsKInjective
    (I : (property (R := R) (C := C)).FullSubcategory) : I.obj.obj.IsKInjective := I.property

/-- Quasi-isomorphisms restricted to explicit-base-ring K-injective objects. -/
@[stacks 0CS6 "explicit-base-ring K-injective denominators"]
abbrev qis : MorphismProperty (property (R := R) (C := C)).FullSubcategory :=
  fullSubcategoryLocalizationSystem (property (R := R) (C := C))
    (CochainComplex.Enriched.Over.quasiIso (R := R) (A := C))

/-- The localization from explicit-base-ring K-injective objects to the derived category. -/
@[stacks 0CS6 "explicit-base-ring K-injective localization"]
noncomputable abbrev localization [HasDerivedCategory.{w} C] :
    (property (R := R) (C := C)).FullSubcategory ⥤ DerivedCategory.{w} C :=
  (property (R := R) (C := C)).ι ⋙
    CochainComplex.Enriched.Over.derivedQ (R := R) (A := C)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The K-injective localization presents the usual derived category in a Grothendieck category. -/
@[stacks 0CS6 "explicit-base-ring K-injective derived localization"]
noncomputable instance localizationIsLocalization [HasDerivedCategory.{w} C]
    [IsGrothendieckAbelian.{g} C] :
    (localization (R := R) (C := C)).IsLocalization (qis (R := R) (C := C)) := by
  let F := localization (R := R) (C := C)
  let E := CochainComplex.Enriched.Over.equivalence (R := R) (C := C)
  letI : (toMathlib (R := R) (C := C)).IsEquivalence := E.isEquivalence_functor
  letI : F.Full := by
    constructor
    intro X Y f
    obtain ⟨g, hg⟩ :=
      (CochainComplex.IsKInjective.Qh_map_bijective
        ((toMathlib (R := R) (C := C)).obj X.obj) Y.obj.obj).surjective f
    refine ⟨ObjectProperty.homMk ((toMathlib (R := R) (C := C)).preimage g), ?_⟩
    change DerivedCategory.Qh.map
      ((toMathlib (R := R) (C := C)).map ((toMathlib (R := R) (C := C)).preimage g)) = f
    simpa only [Functor.map_preimage] using hg
  letI : F.Faithful := by
    constructor
    intro X Y f g h
    apply ObjectProperty.hom_ext
    apply (toMathlib (R := R) (C := C)).map_injective
    exact (CochainComplex.IsKInjective.Qh_map_bijective
      ((toMathlib (R := R) (C := C)).obj X.obj) Y.obj.obj).injective h
  letI : F.EssSurj := by
    constructor
    intro K
    letI := Localization.essSurj (derivedQ (R := R) (A := C))
      (CochainComplex.Enriched.Over.quasiIso (R := R) (A := C))
    obtain ⟨X, ⟨eX⟩⟩ := Functor.EssSurj.mem_essImage
      (F := derivedQ (R := R) (A := C)) K
    let J := CochainComplex.KInjectiveResolution.Construction.functorial C
    let Y : (property (R := R) (C := C)).FullSubcategory :=
      ⟨⟨J.toFunctor.obj X.obj⟩, J.isKInjective X.obj⟩
    let s : X ⟶ Y.obj :=
      @DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
        (CochainComplex.differentialGradedCategory C R) _ _
        (CochainComplex.Enriched.Over.ofHom (R := R) (J.ι.app X.obj))
    have hs : CochainComplex.Enriched.Over.quasiIso (R := R) (A := C) s := by
      change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          (CochainComplex.HomComplex.Cocycle.homOf
            (CochainComplex.HomComplex.Cocycle.ofHom (J.ι.app X.obj))))
      simpa only [CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self] using
        (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr (J.quasiIso_app X.obj)
    exact ⟨Y, ⟨(Localization.isoOfHom (derivedQ (R := R) (A := C))
      (CochainComplex.Enriched.Over.quasiIso (R := R) (A := C)) s hs).symm ≪≫ eX⟩⟩
  letI : F.IsEquivalence := { }
  exact Functor.IsLocalization.of_isEquivalence F (qis (R := R) (C := C))
    (fun _ _ f hf ↦ by
      haveI : IsIso (F.map f) := Localization.inverts
        (derivedQ (R := R) (A := C))
        (CochainComplex.Enriched.Over.quasiIso (R := R) (A := C)) f.hom hf
      exact isIso_of_reflects_iso f F)

/-- The K-injective object produced by a functorial resolution. -/
@[stacks 090Y "explicit-base-ring functorial K-injective resolution object"]
noncomputable def resolutionObject
    (J : CochainComplex.KInjectiveResolution.Functorial C)
    (X : DifferentialGradedCategory.K R (CochainComplex C ℤ)) :
    (property (R := R) (C := C)).FullSubcategory :=
  ⟨⟨(J.resolution X.obj).complex⟩, (J.resolution X.obj).isKInjective⟩

/-- The homotopy-class arrow from a complex to its functorial K-injective resolution. -/
@[stacks 090Y "explicit-base-ring functorial K-injective resolution arrow"]
noncomputable def resolutionMap
    (J : CochainComplex.KInjectiveResolution.Functorial C)
    (X : DifferentialGradedCategory.K R (CochainComplex C ℤ)) :
    X ⟶ (property (R := R) (C := C)).ι.obj (resolutionObject (R := R) J X) :=
  @DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
    (CochainComplex.differentialGradedCategory C R) _ _
    (CochainComplex.Enriched.Over.ofHom (R := R) (J.resolution X.obj).ι)

/-- A functorial K-injective resolution supplies a right denominator resolution. -/
@[stacks 090Y "explicit-base-ring K-injective right resolution"]
noncomputable def rightResolutionOf
    (J : CochainComplex.KInjectiveResolution.Functorial C)
    (X : DifferentialGradedCategory.K R (CochainComplex C ℤ)) :
    (fullSubcategoryLocalizerMorphism (property (R := R) (C := C))
      (CochainComplex.Enriched.Over.quasiIso (R := R) (A := C))).RightResolution X :=
  { X₁ := resolutionObject (R := R) J X
    w := resolutionMap (R := R) J X
    hw := by
      change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          (CochainComplex.HomComplex.Cocycle.homOf
            (CochainComplex.HomComplex.Cocycle.ofHom (J.ι.app X.obj))))
      simpa only [CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self] using
        (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr (J.quasiIso_app X.obj) }

/-- Grothendieck abelian categories admit right denominator resolutions by K-injectives. -/
@[stacks 090Y "explicit-base-ring K-injective right-resolution cover"]
noncomputable instance hasRightResolutions_of_grothendieck
    [IsGrothendieckAbelian.{g} C] :
    (fullSubcategoryLocalizerMorphism (property (R := R) (C := C))
      (CochainComplex.Enriched.Over.quasiIso (R := R) (A := C))).HasRightResolutions :=
  fun X ↦ ⟨rightResolutionOf (R := R)
    (CochainComplex.KInjectiveResolution.Construction.functorial C) X⟩

/-- The explicit-base-ring K-injective inclusion is a localized equivalence. -/
@[stacks 0CS6 "explicit-base-ring K-injective localized equivalence"]
instance localizerIsLocalizedEquivalence [IsGrothendieckAbelian.{g} C] :
    (fullSubcategoryLocalizerMorphism (property (R := R) (C := C))
      (CochainComplex.Enriched.Over.quasiIso (R := R) (A := C))).IsLocalizedEquivalence := by
  letI := HasDerivedCategory.standard C
  let L : DifferentialGradedCategory.K R (CochainComplex C ℤ) ⥤
      DerivedCategory.{max u v} C :=
    CochainComplex.Enriched.Over.derivedQ (R := R) (A := C)
  let Φ := fullSubcategoryLocalizerMorphism (property (R := R) (C := C))
    (CochainComplex.Enriched.Over.quasiIso (R := R) (A := C))
  letI : (Φ.functor ⋙ L).IsLocalization (qis (R := R) (C := C)) :=
    localizationIsLocalization (R := R) (C := C)
  exact LocalizerMorphism.IsLocalizedEquivalence.of_isLocalization_of_isLocalization Φ L

set_option backward.isDefEq.respectTransparency false in
/-- Functorial resolution maps respect homotopy: the augmentation is a quasi-isomorphism and
the target is K-injective. Additivity of the resolution functor is not required. -/
theorem resolution_respects_homotopy
    (J : CochainComplex.KInjectiveResolution.Functorial C)
    (X Y : CochainComplex C ℤ) (f g : X ⟶ Y) (h : Nonempty (_root_.Homotopy f g)) :
    (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (J.toFunctor.map f) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (J.toFunctor.map g) := by
  letI := HasDerivedCategory.standard C
  letI := J.isKInjective Y
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have hfg : DerivedCategory.Q.map f = DerivedCategory.Q.map g := by
    apply (cancel_epi ((DerivedCategory.quotientCompQhIso C).hom.app X)).mp
    have hh := congrArg
      (fun z => DerivedCategory.Qh.map z ≫ (DerivedCategory.quotientCompQhIso C).hom.app Y)
      (HomotopyCategory.eq_of_homotopy f g h.some)
    simpa only [DerivedCategory.quotientCompQhIso_hom_naturality] using hh
  have hJ : DerivedCategory.Q.map (J.toFunctor.map f) =
      DerivedCategory.Q.map (J.toFunctor.map g) := by
    letI : QuasiIso (J.ι.app X) := J.quasiIso_app X
    apply (cancel_epi (DerivedCategory.Q.map (J.ι.app X))).mp
    rw [← Functor.map_comp, ← Functor.map_comp, ← J.ι.naturality f, ← J.ι.naturality g]
    simp only [Functor.map_comp, Functor.id_map, hfg]
  apply (CochainComplex.IsKInjective.Qh_map_bijective
    (q.obj (J.toFunctor.obj X)) (J.toFunctor.obj Y)).injective
  apply (cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app (J.toFunctor.obj Y))).mp
  simpa only [DerivedCategory.quotientCompQhIso_hom_naturality] using
    congrArg (fun z => (DerivedCategory.quotientCompQhIso C).hom.app (J.toFunctor.obj X) ≫ z) hJ


/-- Descend the given strict resolution functor, retaining its actual object and map data. -/
def resolutionEndofunctor (J : CochainComplex.KInjectiveResolution.Functorial C) :
    DifferentialGradedCategory.K R (CochainComplex C ℤ) ⥤
      DifferentialGradedCategory.K R (CochainComplex C ℤ) :=
  toMathlib (R := R) ⋙
    CategoryTheory.Quotient.lift (homotopic C (ComplexShape.up ℤ))
      (J.toFunctor ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (resolution_respects_homotopy J) ⋙ fromMathlib (R := R)

/-- The descended resolution has precisely the given resolving complex as its object. -/
@[simp] theorem resolutionEndofunctor_obj
    (J : CochainComplex.KInjectiveResolution.Functorial C)
    (X : DifferentialGradedCategory.K R (CochainComplex C ℤ)) :
    ((resolutionEndofunctor (R := R) J).obj X).obj = J.toFunctor.obj X.obj := rfl

/-- Naturality of the homotopy class of the actual augmentation. -/
theorem resolutionMap_naturality (J : CochainComplex.KInjectiveResolution.Functorial C)
    {X Y : DifferentialGradedCategory.K R (CochainComplex C ℤ)} (f : X ⟶ Y) :
    f ≫ resolutionMap (R := R) J Y =
      resolutionMap (R := R) J X ≫ (resolutionEndofunctor (R := R) J).map f := sorry

/-- The natural transformation consists of homotopy classes of the supplied augmentation. -/
def resolutionAugmentation (J : CochainComplex.KInjectiveResolution.Functorial C) :
    𝟭 _ ⟶ resolutionEndofunctor (R := R) J where
  app := resolutionMap (R := R) J
  naturality _ _ f := resolutionMap_naturality J f

/-- The actual augmentation is a denominator in the enriched presentation. -/
theorem resolutionMap_mem (J : CochainComplex.KInjectiveResolution.Functorial C)
    (X : DifferentialGradedCategory.K R (CochainComplex C ℤ)) :
    Over.quasiIso (R := R) (A := C) (resolutionMap (R := R) J X) :=
  (rightResolutionOf (R := R) J X).hw

/-- Resolution preserves enriched quasi-isomorphisms by the augmentation square and two-out-of-three. -/
theorem resolutionEndofunctor_mem (J : CochainComplex.KInjectiveResolution.Functorial C)
    {X Y : DifferentialGradedCategory.K R (CochainComplex C ℤ)} (f : X ⟶ Y)
    (hf : Over.quasiIso (R := R) (A := C) f) :
    Over.quasiIso (R := R) (A := C) ((resolutionEndofunctor (R := R) J).map f) := by
  let W := Over.quasiIso (R := R) (A := C)
  have hX : W (resolutionMap (R := R) J X) := resolutionMap_mem J X
  have h : W (resolutionMap (R := R) J X ≫ (resolutionEndofunctor (R := R) J).map f) := by
    rw [← resolutionMap_naturality J f]
    exact W.comp_mem _ _ hf (resolutionMap_mem J Y)
  intro n
  let H := toMathlib (R := R) (C := C) ⋙
    HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n
  change IsIso (H.map ((resolutionEndofunctor (R := R) J).map f))
  letI : IsIso (H.map (resolutionMap (R := R) J X)) := hX n
  have hh : IsIso (H.map
      (resolutionMap (R := R) J X ≫ (resolutionEndofunctor (R := R) J).map f)) := h n
  haveI : IsIso (H.map (resolutionMap (R := R) J X) ≫
      H.map ((resolutionEndofunctor (R := R) J).map f)) := by
    rwa [H.map_comp] at hh
  exact (MorphismProperty.isomorphisms C).of_precomp
    (W' := MorphismProperty.isomorphisms C)
    (H.map (resolutionMap (R := R) J X))
    (H.map ((resolutionEndofunctor (R := R) J).map f)) (by infer_instance) (by infer_instance)


end CategoryTheory.CochainComplex.Enriched.Over.KInjective
