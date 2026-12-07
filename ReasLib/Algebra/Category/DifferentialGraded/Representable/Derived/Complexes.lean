module

public import ReasLib.Algebra.Category.DifferentialGraded.Representable.Derived
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded.Homotopy.Derived
public import ReasLib.Algebra.Homology.CochainComplex.KInjective.Construction
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Right
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Denominator.Final

/-!
# Enriched representables resolved by actual K-injective complexes

This is the K-injective sufficient-condition branch of Stacks 09LK. It takes the actual
functorial replacement data as input; it does not assert the general 09LK criterion from
ordinary source-definedness. In a Grothendieck category the input is supplied by
`CochainComplex.KInjectiveResolution.Construction.functorial`, with its generator universe
visible. Both enriched and underlying constructions below use this same replacement.
-/

@[expose] public section

noncomputable section

universe r u v w g

open CategoryTheory
open scoped DifferentialGradedCategory
open scoped CategoryTheory.CochainComplex.Enriched.Over

namespace DifferentialGradedCategory.Representable.Complexes

variable {R : Type r} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

local notation "HC" => DifferentialGradedCategory.K R (CochainComplex C ℤ)
local notation "W" => CategoryTheory.CochainComplex.Enriched.Over.quasiIso (R := R) (A := C)

/-- The existing enriched representable, with the actual complex enrichment pinned. -/
abbrev source (M : CochainComplex C ℤ) :=
  @DifferentialGradedCategory.Representable.sourceFunctor R _ (CochainComplex C ℤ)
    (CochainComplex.differentialGradedCategory C R) M

set_option backward.isDefEq.respectTransparency false in
/-- The actual resolution maps respect homotopy, by K-injective full faithfulness and the
augmentation square. No additivity of the supplied resolution functor is assumed. -/
theorem respectsHomotopy (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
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
  apply (_root_.CochainComplex.IsKInjective.Qh_map_bijective
    (q.obj (J.toFunctor.obj X)) (J.toFunctor.obj Y)).injective
  apply (cancel_mono ((DerivedCategory.quotientCompQhIso C).hom.app (J.toFunctor.obj Y))).mp
  simpa only [DerivedCategory.quotientCompQhIso_hom_naturality] using
    congrArg (fun z => (DerivedCategory.quotientCompQhIso C).hom.app (J.toFunctor.obj X) ≫ z) hJ

/-- Descend the actual strict resolution, retaining its object and map data. -/
def resolving (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) : HC ⥤ HC :=
  CategoryTheory.CochainComplex.Enriched.Over.toMathlib (R := R) ⋙
    CategoryTheory.Quotient.lift (homotopic C (ComplexShape.up ℤ))
      (J.toFunctor ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (respectsHomotopy J) ⋙ CategoryTheory.CochainComplex.Enriched.Over.fromMathlib (R := R)

/-- The strict augmentation, viewed as a homotopy class. -/
def augmentationApp (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC) :
    X ⟶ (resolving (R := R) J).obj X :=
  @DifferentialGradedCategory.CompHom.toHomotopyClass R _ _
    (CochainComplex.differentialGradedCategory C R) _ _
    (CategoryTheory.CochainComplex.Enriched.Over.ofHom (R := R) (J.ι.app X.obj))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality descends the strict augmentation square. -/
theorem augmentation_naturality
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    {X Y : HC} (f : X ⟶ Y) :
    f ≫ augmentationApp (R := R) J Y =
      augmentationApp (R := R) J X ≫ (resolving (R := R) J).map f := by
  let E := CategoryTheory.CochainComplex.Enriched.Over.equivalence (R := R) (C := C)
  letI : (CategoryTheory.CochainComplex.Enriched.Over.toMathlib (R := R) (C := C)).IsEquivalence :=
    E.isEquivalence_functor
  let F := CategoryTheory.CochainComplex.Enriched.Over.toMathlib (R := R) (C := C)
  let G := CategoryTheory.CochainComplex.Enriched.Over.fromMathlib (R := R) (C := C)
  let q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have hcomp {U V : HomotopyCategory C (ComplexShape.up ℤ)} (t : U ⟶ V) :
      F.map (G.map t) = t := by
    have h := (CategoryTheory.CochainComplex.Enriched.Over.comparisonQuasiInverse
      (R := R) (C := C)).counitIso.hom.naturality t
    change F.map (G.map t) ≫ 𝟙 _ = 𝟙 _ ≫ t at h
    simpa using h
  have haug (Z : HC) : F.map (augmentationApp (R := R) J Z) = q.map (J.ι.app Z.obj) := by
    change q.map (_root_.CochainComplex.HomComplex.Cocycle.homOf
      (_root_.CochainComplex.HomComplex.Cocycle.ofHom (J.ι.app Z.obj))) = _
    rw [_root_.CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self]
  apply F.map_injective
  refine Quotient.inductionOn f ?_
  intro a
  simp only [Functor.map_comp, haug]
  change q.map (CategoryTheory.CochainComplex.Enriched.Over.toHom (R := R) a) ≫
      q.map (J.ι.app Y.obj) = q.map (J.ι.app X.obj) ≫
        F.map (G.map (q.map (J.toFunctor.map
          (CategoryTheory.CochainComplex.Enriched.Over.toHom (R := R) a))))
  rw [hcomp, ← q.map_comp, ← q.map_comp]
  exact congrArg q.map (J.ι.naturality _)

/-- Augmentation retains the specified strict quasi-isomorphism, without object selection. -/
def augmentation (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    𝟭 HC ⟶ resolving (R := R) J where
  app := augmentationApp (R := R) J
  naturality _ _ f := augmentation_naturality J f

/-- Object computation exposes the actual strict complex supplied by `J`. -/
@[simp] theorem resolving_obj
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC) :
    ((resolving (R := R) J).obj X).obj = J.toFunctor.obj X.obj := rfl

/-- The specified comparison of two resolving objects is the map of the supplied functor. -/
def comparison (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    {X Y : HC} (f : X ⟶ Y) :
    (resolving (R := R) J).obj X ⟶ (resolving (R := R) J).obj Y :=
  (resolving (R := R) J).map f

/-- The comparison is compatible with the actual augmentations. -/
@[reassoc] theorem comparison_augmentation
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    {X Y : HC} (f : X ⟶ Y) :
    (augmentation (R := R) J).app X ≫ comparison (R := R) J f =
      f ≫ (augmentation (R := R) J).app Y :=
  ((augmentation (R := R) J).naturality f).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The augmentation is a genuine quasi-isomorphism of complexes. -/
theorem augmentation_mem (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    (X : HC) : W ((augmentation (R := R) J).app X) := by
  change HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
      (_root_.CochainComplex.HomComplex.Cocycle.homOf
        (_root_.CochainComplex.HomComplex.Cocycle.ofHom (J.ι.app X.obj))))
  simpa only [_root_.CochainComplex.HomComplex.Cocycle.homOf_ofHom_eq_self] using
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).mpr (J.quasiIso_app X.obj)

/-- Comparisons along denominators are denominators between the actual resolving complexes. -/
theorem comparison_mem (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    {X Y : HC} (f : X ⟶ Y) (hf : W f) : W (comparison (R := R) J f) := by
  have hX : W ((augmentation (R := R) J).app X) := augmentation_mem J X
  have h : W ((augmentation (R := R) J).app X ≫ comparison (R := R) J f) := by
    rw [comparison_augmentation]
    letI := CategoryTheory.CochainComplex.Enriched.Over.quasiIsoHasLeftCalculus (R := R) (A := C)
    exact (W).comp_mem _ _ hf (augmentation_mem J Y)
  intro n
  let H := CategoryTheory.CochainComplex.Enriched.Over.toMathlib (R := R) (C := C) ⋙
    HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n
  change IsIso (H.map (comparison (R := R) J f))
  letI : IsIso (H.map ((augmentation (R := R) J).app X)) := hX n
  have hh : IsIso (H.map
      ((augmentation (R := R) J).app X ≫ comparison (R := R) J f)) := h n
  haveI : IsIso (H.map ((augmentation (R := R) J).app X) ≫ H.map (comparison (R := R) J f)) := by
    rwa [H.map_comp] at hh
  exact (MorphismProperty.isomorphisms C).of_precomp
    (W' := MorphismProperty.isomorphisms C)
    (H.map ((augmentation (R := R) J).app X)) (H.map (comparison (R := R) J f))
    (by infer_instance) (by infer_instance)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The two augmentations of a resolution agree in the actual homotopy category.
The target is K-injective, so equality can be checked after derived localization. -/
theorem resolving_map_augmentation
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC) :
    (resolving (R := R) J).map ((augmentation (R := R) J).app X) =
      (augmentation (R := R) J).app ((resolving (R := R) J).obj X) := by
  letI := HasDerivedCategory.standard C
  letI := J.isKInjective (J.toFunctor.obj X.obj)
  let F := CategoryTheory.CochainComplex.Enriched.Over.toMathlib (R := R) (C := C)
  let E := CategoryTheory.CochainComplex.Enriched.Over.equivalence (R := R) (C := C)
  letI : F.IsEquivalence := E.isEquivalence_functor
  apply F.map_injective
  apply (_root_.CochainComplex.IsKInjective.Qh_map_bijective
    (F.obj ((resolving (R := R) J).obj X))
    (J.toFunctor.obj (J.toFunctor.obj X.obj))).injective
  let L := CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C)
  change L.map ((resolving (R := R) J).map ((augmentation (R := R) J).app X)) =
    L.map ((augmentation (R := R) J).app ((resolving (R := R) J).obj X))
  haveI := Localization.inverts L W ((augmentation (R := R) J).app X) (augmentation_mem J X)
  apply (cancel_epi (L.map ((augmentation (R := R) J).app X))).mp
  simp only [← L.map_comp]
  exact congrArg L.map ((augmentation (R := R) J).naturality
    ((augmentation (R := R) J).app X)).symm

/-- Existing enriched Hom inverts quasi-isomorphisms between resolving objects. -/
theorem source_map_isIso (M : CochainComplex C ℤ) {X Y : HC}
    [X.obj.IsKInjective] [Y.obj.IsKInjective] (f : X ⟶ Y) (hf : W f) :
    IsIso ((source (R := R) M).map f) := by
  haveI := CategoryTheory.CochainComplex.Enriched.Over.isIso_of_quasiIso_of_kInjective f hf
  infer_instance

/-- Resolving first makes enriched Hom invert all source quasi-isomorphisms. -/
theorem resolving_inverts (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    (W).IsInvertedBy (resolving (R := R) J ⋙ source (R := R) M) := by
  intro X Y f hf
  letI : ((resolving (R := R) J).obj X).obj.IsKInjective := J.isKInjective X.obj
  letI : ((resolving (R := R) J).obj Y).obj.IsKInjective := J.isKInjective Y.obj
  exact source_map_isIso M ((resolving (R := R) J).map f)
    (comparison_mem J f hf)

/-- The augmentation at a resolving object has invertible enriched Hom image. -/
theorem augmentation_resolving_isIso (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC) :
    IsIso ((source (R := R) M).map
      ((augmentation (R := R) J).app ((resolving (R := R) J).obj X))) := by
  letI : ((resolving (R := R) J).obj X).obj.IsKInjective := J.isKInjective X.obj
  letI : ((resolving (R := R) J).obj ((resolving (R := R) J).obj X)).obj.IsKInjective :=
    J.isKInjective (J.toFunctor.obj X.obj)
  exact source_map_isIso M
    (X := (resolving (R := R) J).obj X)
    (Y := (resolving (R := R) J).obj ((resolving (R := R) J).obj X))
    ((augmentation (R := R) J).app ((resolving (R := R) J).obj X)) (augmentation_mem J _)

/-- Denominator stages whose targets are actual K-injective complexes. -/
def resolvingStages (X : HC) : ObjectProperty (MorphismProperty.Under W ⊤ X) :=
  fun U => U.right.obj.IsKInjective

/-- Resolve a given denominator by composing it with the supplied augmentation. -/
def resolveStage (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    {X : HC} (U : MorphismProperty.Under W ⊤ X) : (resolvingStages (R := R) X).FullSubcategory :=
  ⟨MorphismProperty.Under.mk ⊤ (U.hom ≫ (augmentation (R := R) J).app U.right)
    (by
      letI := CategoryTheory.CochainComplex.Enriched.Over.QuasiIso.isSaturatedMultiplicativeSystem
        (R := R) (A := C)
      exact (W).comp_mem _ _ U.prop (augmentation_mem J U.right)),
    J.isKInjective U.right.obj⟩

/-- The comparison to a resolving stage is the actual augmentation of its target. -/
def toResolveStage (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    {X : HC} (U : MorphismProperty.Under W ⊤ X) :
    U ⟶ (resolveStage (R := R) J U).obj :=
  MorphismProperty.Under.homMk ((augmentation (R := R) J).app U.right) rfl

/-- K-injective target stages are final in the actual quasi-isomorphism denominator index.
The supplied functorial resolution is a sufficient cover, not a premise on arbitrary diagrams. -/
theorem resolvingStages_final (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    (X : HC) : Functor.Final (resolvingStages (R := R) X).ι := by
  letI := CategoryTheory.CochainComplex.Enriched.Over.quasiIsoHasLeftCalculus (R := R) (A := C)
  letI : IsFiltered (MorphismProperty.Under W ⊤ X) :=
    { nonempty := ⟨MorphismProperty.Under.mk ⊤ (𝟙 X) ((W).id_mem X)⟩
      cocone_objs U V := by
        obtain ⟨φ, hφ⟩ :=
          (MorphismProperty.RightFraction.mk U.hom U.prop V.hom).exists_leftFraction
        exact ⟨MorphismProperty.Under.mk ⊤ (V.hom ≫ φ.s)
          ((W).comp_mem _ _ V.prop φ.hs),
          MorphismProperty.Under.homMk φ.f hφ.symm,
          MorphismProperty.Under.homMk φ.s rfl, trivial⟩
      cocone_maps {U V} f g := by
        obtain ⟨Z, t, ht, h⟩ := MorphismProperty.HasLeftCalculusOfFractions.ext
          f.right g.right U.hom U.prop
          ((MorphismProperty.Under.w f).trans (MorphismProperty.Under.w g).symm)
        exact ⟨MorphismProperty.Under.mk ⊤ (V.hom ≫ t)
          ((W).comp_mem _ _ V.prop ht), MorphismProperty.Under.homMk t rfl,
          MorphismProperty.Under.Hom.ext h⟩ }
  exact Functor.final_of_exists_of_isFiltered_of_fullyFaithful _
    (fun U => ⟨resolveStage (R := R) J U, ⟨toResolveStage (R := R) J U⟩⟩)

/-- The final resolving index maps to the localization comma index by the canonical fraction. -/
def resolvingIndex (X : HC) :=
  (resolvingStages (R := R) X).ι ⋙ MorphismProperty.Under.toCostructuredArrow W X

/-- Finality persists on passing to the comma index for pointwise right derivation. -/
theorem resolvingIndex_final (J : _root_.CochainComplex.KInjectiveResolution.Functorial C)
    (X : HC) : Functor.Final (resolvingIndex (R := R) X) := by
  letI := CategoryTheory.CochainComplex.Enriched.Over.quasiIsoHasLeftCalculus (R := R) (A := C)
  letI := resolvingStages_final (R := R) J X
  exact Functor.final_comp _ _

/-- Localize the resolved enriched Hom, using its proved inversion of quasi-isomorphisms. -/
def localizedResolution (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :=
  Localization.lift (resolving (R := R) J ⋙ source (R := R) M) (resolving_inverts M J) (W).Q

/-- The canonical-localization unit is the image of the actual augmentation. -/
def localizedUnit (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :=
  Functor.whiskerRight (augmentation (R := R) J) (source (R := R) M) ≫
    (Localization.fac (resolving (R := R) J ⋙ source (R := R) M) (resolving_inverts M J) (W).Q).inv

/-- Explicit pointwise cocone: its vertex is enriched Hom into the specified resolution. -/
def resolutionCocone (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC) :=
  ((Functor.LeftExtension.mk _ (localizedUnit (R := R) M J)).coconeAt ((W).Q.obj X)).extend
    ((Localization.fac (resolving (R := R) J ⋙ source (R := R) M)
      (resolving_inverts M J) (W).Q).hom.app X)

/-- Descent evaluates a competing cocone at the inverse localized augmentation. -/
def resolutionDesc (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC)
    (s : CategoryTheory.Limits.Cocone
      (CostructuredArrow.proj (W).Q ((W).Q.obj X) ⋙ source (R := R) M)) :
    (source (R := R) M).obj ((resolving (R := R) J).obj X) ⟶ s.pt :=
  s.ι.app (CostructuredArrow.mk
    (Localization.isoOfHom (W).Q W ((augmentation (R := R) J).app X) (augmentation_mem J X)).inv)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- At the inverse augmentation the resolution cocone has the identity leg. -/
@[simp] theorem resolutionCocone_ι_augmentation (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC) :
    (resolutionCocone (R := R) M J X).ι.app (CostructuredArrow.mk
      (Localization.isoOfHom (W).Q W ((augmentation (R := R) J).app X)
        (augmentation_mem J X)).inv) = 𝟙 _ := by
  let e := Localization.fac (resolving (R := R) J ⋙ source (R := R) M)
    (resolving_inverts M J) (W).Q
  let T := localizedResolution (R := R) M J
  let i := Localization.isoOfHom (W).Q W ((augmentation (R := R) J).app X)
    (augmentation_mem J X)
  change (((source (R := R) M).map ((augmentation (R := R) J).app
      ((resolving (R := R) J).obj X)) ≫ e.inv.app _) ≫ T.map i.inv) ≫ e.hom.app X = _
  simp only [Category.assoc]
  rw [← resolving_map_augmentation J X]
  change (resolving (R := R) J ⋙ source (R := R) M).map
      ((augmentation (R := R) J).app X) ≫ e.inv.app _ ≫ T.map i.inv ≫ e.hom.app X = _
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
/-- The specified descent factors the replacement cocone. -/
theorem resolutionDesc_fac (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC)
    (s : CategoryTheory.Limits.Cocone
      (CostructuredArrow.proj (W).Q ((W).Q.obj X) ⋙ source (R := R) M))
    (j : CostructuredArrow (W).Q ((W).Q.obj X)) :
    (resolutionCocone (R := R) M J X).ι.app j ≫ resolutionDesc (R := R) M J X s =
      s.ι.app j := by
  let L := (W).Q
  let F := source (R := R) M
  let i := Localization.isoOfHom L W ((augmentation (R := R) J).app X)
    (augmentation_mem J X)
  letI := CategoryTheory.CochainComplex.Enriched.Over.quasiIsoHasLeftCalculus (R := R) (A := C)
  obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W j.hom
  letI : ((resolving (R := R) J).obj X).obj.IsKInjective := J.isKInjective X.obj
  obtain ⟨t, ht⟩ :=
    (CategoryTheory.CochainComplex.Enriched.Over.quasiIso_precomp_bijective_to_kInjective
      φ.s φ.hs ((resolving (R := R) J).obj X)).surjective
      ((augmentation (R := R) J).app X)
  change φ.s ≫ t = (augmentation (R := R) J).app X at ht
  have htL : L.map t ≫ i.inv = (Localization.isoOfHom L W φ.s φ.hs).inv := by
    haveI := Localization.inverts L W φ.s φ.hs
    apply (cancel_epi (L.map φ.s)).mp
    rw [← L.map_comp_assoc, ht]
    change i.hom ≫ i.inv =
      (Localization.isoOfHom L W φ.s φ.hs).hom ≫ (Localization.isoOfHom L W φ.s φ.hs).inv
    rw [i.hom_inv_id, Iso.hom_inv_id]
    rfl
  let a : j ⟶ CostructuredArrow.mk i.inv := CostructuredArrow.homMk (φ.f ≫ t) (by
    change L.map (φ.f ≫ t) ≫ i.inv = j.hom
    rw [L.map_comp, Category.assoc, htL]
    exact hφ.symm)
  have hc := (resolutionCocone (R := R) M J X).ι.naturality a
  change F.map (φ.f ≫ t) ≫ (resolutionCocone (R := R) M J X).ι.app
    (CostructuredArrow.mk i.inv) = (resolutionCocone (R := R) M J X).ι.app j ≫ 𝟙 _ at hc
  have hc' : F.map (φ.f ≫ t) = (resolutionCocone (R := R) M J X).ι.app j := by
    dsimp only [i, L] at hc
    rw [resolutionCocone_ι_augmentation] at hc
    change F.map (φ.f ≫ t) ≫ 𝟙 _ = (resolutionCocone (R := R) M J X).ι.app j ≫ 𝟙 _ at hc
    simpa only [Category.comp_id] using hc
  rw [← hc']
  have h := s.ι.naturality a
  change F.map (φ.f ≫ t) ≫ resolutionDesc (R := R) M J X s = s.ι.app j ≫ 𝟙 _ at h
  simpa only [Category.comp_id] using h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified descent is uniquely determined by factorization of its legs. -/
theorem resolutionDesc_uniq (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC)
    (s : CategoryTheory.Limits.Cocone
      (CostructuredArrow.proj (W).Q ((W).Q.obj X) ⋙ source (R := R) M))
    (m : (source (R := R) M).obj ((resolving (R := R) J).obj X) ⟶ s.pt)
    (hm : ∀ j, (resolutionCocone (R := R) M J X).ι.app j ≫ m = s.ι.app j) :
    m = resolutionDesc (R := R) M J X s := by
  have h := hm (CostructuredArrow.mk
    (Localization.isoOfHom (W).Q W ((augmentation (R := R) J).app X)
      (augmentation_mem J X)).inv)
  simpa only [resolutionCocone_ι_augmentation, Category.id_comp, resolutionDesc] using h

/-- Only the laws of the explicit descent are proof obligations. -/
def resolutionIsColimit (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC) :
    CategoryTheory.Limits.IsColimit (resolutionCocone (R := R) M J X) where
  desc := resolutionDesc (R := R) M J X
  fac := resolutionDesc_fac M J X
  uniq := resolutionDesc_uniq M J X

/-- Pointwise existence comes from the displayed cocone, without DG-forget reflection. -/
theorem hasPointwise (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    (source (R := R) M).HasPointwiseRightDerivedFunctor W := fun X =>
  ⟨⟨⟨resolutionCocone M J X, resolutionIsColimit M J X⟩⟩⟩

/-- The specified K-injective cover also gives source-definedness, rather than only Kan
existence. This uses the good-subcategory criterion, never generic forgetful reflection. -/
theorem hasDerivedFunctor (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    Functor.RightDerived.EverywhereDefined (source (R := R) M) W := by
  letI := CategoryTheory.CochainComplex.Enriched.Over.QuasiIso.isSaturatedMultiplicativeSystem
    (R := R) (A := C)
  exact Functor.RightDerived.EverywhereDefined.of_subset (source (R := R) M) W
    (fun X => X.obj.IsKInjective)
    (fun X => ⟨(resolving (R := R) J).obj X, (augmentation (R := R) J).app X,
      J.isKInjective X.obj, augmentation_mem J X⟩)
    (fun f hX hY hf => by
      letI := hX
      letI := hY
      exact source_map_isIso M f hf)

variable [HasDerivedCategory.{w} C]

/-- Descend the specified resolved enriched Hom, rather than choosing a derived value. -/
def functor (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :=
  Localization.lift (resolving (R := R) J ⋙ source (R := R) M)
    (resolving_inverts M J) (CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C))

/-- Factorization retains the original resolved enriched Hom on homotopy complexes. -/
def factors (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :=
  Localization.fac (resolving (R := R) J ⋙ source (R := R) M)
    (resolving_inverts M J) (CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C))

/-- The unit is enriched Hom applied to the actual augmentation, followed by descent. -/
def unit (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    source (R := R) M ⟶
      CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C) ⋙
        functor (R := R) M J :=
  Functor.whiskerRight (augmentation (R := R) J) (source (R := R) M) ≫ (factors M J).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The displayed augmentation unit has the right-derived universal property.
This law does not choose any of the functor or unit data. -/
theorem isRightDerivedFunctor (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    (functor (R := R) M J).IsRightDerivedFunctor (unit (R := R) M J) W := by
  let L := CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C)
  let F := source (R := R) M
  let T := functor (R := R) M J
  let e := factors (R := R) M J
  let η := augmentation (R := R) J
  let ε : L ≅ resolving (R := R) J ⋙ L := NatIso.ofComponents
    (fun X => Localization.isoOfHom L W (η.app X) (augmentation_mem J X))
    (by
      intro X Y f
      change L.map f ≫ L.map (η.app Y) =
        L.map (η.app X) ≫ L.map ((resolving (R := R) J).map f)
      simpa only [← L.map_comp, Functor.id_map, Functor.id_obj] using
        congrArg L.map (η.naturality f))
  letI : Localization.Lifting L W (resolving (R := R) J ⋙ F) T := ⟨e⟩
  let d (E : Functor.LeftExtension L F) : T ⟶ E.right := by
    letI : Localization.Lifting L W (L ⋙ E.right) E.right := ⟨Iso.refl _⟩
    exact Localization.liftNatTrans L W (resolving (R := R) J ⋙ F) (L ⋙ E.right)
      T E.right
      (Functor.whiskerLeft (resolving (R := R) J) E.hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε.inv E.right)
  have hd (E : Functor.LeftExtension L F) :
      unit (R := R) M J ≫ Functor.whiskerLeft L (d E) = E.hom := by
    ext X
    dsimp [d, unit]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Localization.liftNatTrans_app, Category.assoc,
      Iso.refl_inv, NatTrans.id_app, Category.comp_id, Functor.associator_inv_app,
      Category.id_comp]
    change F.map (η.app X) ≫ e.inv.app X ≫ e.hom.app X ≫
      E.hom.app ((resolving (R := R) J).obj X) ≫ E.right.map (ε.inv.app X) = E.hom.app X
    rw [e.inv_hom_id_app_assoc, E.hom.naturality_assoc]
    change E.hom.app X ≫ E.right.map (ε.hom.app X) ≫ E.right.map (ε.inv.app X) = _
    rw [← E.right.map_comp, ε.hom_inv_id_app]
    rw [E.right.map_id]
    exact Category.comp_id (E.hom.app X)
  refine ⟨⟨⟨CategoryTheory.Limits.IsInitial.ofUniqueHom
    (fun E => StructuredArrow.homMk (d E) (hd E)) ?_⟩⟩⟩
  intro E m
  apply StructuredArrow.hom_ext
  apply Localization.natTrans_ext L W
  intro X
  change m.right.app (L.obj X) = (d E).app (L.obj X)
  haveI : IsIso ((unit (R := R) M J).app ((resolving (R := R) J).obj X)) := by
    haveI : IsIso (F.map (η.app ((resolving (R := R) J).obj X))) :=
      augmentation_resolving_isIso (R := R) M J X
    change IsIso (F.map (η.app ((resolving (R := R) J).obj X)) ≫ e.inv.app _)
    infer_instance
  have h : m.right.app (L.obj ((resolving (R := R) J).obj X)) =
      (d E).app (L.obj ((resolving (R := R) J).obj X)) := by
    apply (cancel_epi ((unit (R := R) M J).app ((resolving (R := R) J).obj X))).mp
    exact (NatTrans.congr_app (StructuredArrow.w m) _).trans
      (NatTrans.congr_app (hd E) _).symm
  apply (cancel_mono (E.right.map (ε.hom.app X))).mp
  rw [← m.right.naturality, ← (d E).naturality]
  change T.map (ε.hom.app X) ≫ m.right.app (L.obj ((resolving (R := R) J).obj X)) =
    T.map (ε.hom.app X) ≫ (d E).app (L.obj ((resolving (R := R) J).obj X))
  rw [h]

omit [HasDerivedCategory.{w} C] in
/-- Forgetting preserves the already proved inversion of resolved Hom maps. -/
theorem underlying_inverts (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    (W).IsInvertedBy ((resolving (R := R) J ⋙ source (R := R) M) ⋙
      DifferentialGradedModule.Derived.forget
        (@endomorphismDGA R _ (CochainComplex C ℤ)
          (CochainComplex.differentialGradedCategory C R) M)) := by
  intro X Y f hf
  haveI : IsIso ((resolving (R := R) J ⋙ source (R := R) M).map f) :=
    resolving_inverts (R := R) M J f hf
  exact Functor.map_isIso
    (DifferentialGradedModule.Derived.forget
      (@endomorphismDGA R _ (CochainComplex C ℤ)
        (CochainComplex.differentialGradedCategory C R) M))
    ((resolving (R := R) J ⋙ source (R := R) M).map f)

/-- Underlying resolved Hom uses the very same resolving functor. -/
def underlyingFunctor (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :=
  Localization.lift («W» := W)
    ((resolving (R := R) J ⋙ source (R := R) M) ⋙
      DifferentialGradedModule.Derived.forget
        (@endomorphismDGA R _ (CochainComplex C ℤ)
          (CochainComplex.differentialGradedCategory C R) M))
    (underlying_inverts M J)
    (CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C))

/-- Forget the action on the specified enriched augmentation unit. -/
def underlyingUnit (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :=
  let U := DifferentialGradedModule.Derived.forget
    (@endomorphismDGA R _ (CochainComplex C ℤ)
      (CochainComplex.differentialGradedCategory C R) M)
  Functor.whiskerRight (augmentation (R := R) J) (source (R := R) M ⋙ U) ≫
    (Functor.associator (resolving (R := R) J) (source (R := R) M) U).inv ≫
    (Localization.fac («W» := W)
      ((resolving (R := R) J ⋙ source (R := R) M) ⋙ U)
      (underlying_inverts M J)
      (CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C))).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The underlying construction is ordinary right derivation of the same source.
Its proof must use the shared resolving presentation, not preservation of arbitrary colimits. -/
theorem underlyingIsRightDerivedFunctor (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    (underlyingFunctor (R := R) M J).IsRightDerivedFunctor
      (underlyingUnit (R := R) M J) W := by
  let L := CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C)
  let U := DifferentialGradedModule.Derived.forget
    (@endomorphismDGA R _ (CochainComplex C ℤ)
      (CochainComplex.differentialGradedCategory C R) M)
  let F := source (R := R) M ⋙ U
  let T := underlyingFunctor (R := R) M J
  let e := Localization.fac ((resolving (R := R) J ⋙ source (R := R) M) ⋙ U)
    (underlying_inverts M J) L
  let η := augmentation (R := R) J
  let ε : L ≅ resolving (R := R) J ⋙ L := NatIso.ofComponents
    (fun X => Localization.isoOfHom L W (η.app X) (augmentation_mem J X))
    (by
      intro X Y f
      change L.map f ≫ L.map (η.app Y) =
        L.map (η.app X) ≫ L.map ((resolving (R := R) J).map f)
      simpa only [← L.map_comp, Functor.id_map, Functor.id_obj] using
        congrArg L.map (η.naturality f))
  letI : Localization.Lifting L W (resolving (R := R) J ⋙ F) T := ⟨e⟩
  let d (E : Functor.LeftExtension L F) : T ⟶ E.right := by
    letI : Localization.Lifting L W (L ⋙ E.right) E.right := ⟨Iso.refl _⟩
    exact Localization.liftNatTrans L W (resolving (R := R) J ⋙ F) (L ⋙ E.right)
      T E.right
      (Functor.whiskerLeft (resolving (R := R) J) E.hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε.inv E.right)
  have hd (E : Functor.LeftExtension L F) :
      underlyingUnit (R := R) M J ≫ Functor.whiskerLeft L (d E) = E.hom := by
    ext X
    dsimp [d, underlyingUnit]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Localization.liftNatTrans_app, Category.assoc,
      Iso.refl_inv, NatTrans.id_app, Category.comp_id, Functor.associator_inv_app,
      Category.id_comp]
    change F.map (η.app X) ≫ e.inv.app X ≫ e.hom.app X ≫
      E.hom.app ((resolving (R := R) J).obj X) ≫ E.right.map (ε.inv.app X) = E.hom.app X
    rw [e.inv_hom_id_app_assoc, E.hom.naturality_assoc]
    change E.hom.app X ≫ E.right.map (ε.hom.app X) ≫ E.right.map (ε.inv.app X) = _
    rw [← E.right.map_comp, ε.hom_inv_id_app]
    rw [E.right.map_id]
    exact Category.comp_id (E.hom.app X)
  refine ⟨⟨⟨CategoryTheory.Limits.IsInitial.ofUniqueHom
    (fun E => StructuredArrow.homMk (d E) (hd E)) ?_⟩⟩⟩
  intro E m
  apply StructuredArrow.hom_ext
  apply Localization.natTrans_ext L W
  intro X
  change m.right.app (L.obj X) = (d E).app (L.obj X)
  haveI : IsIso ((underlyingUnit (R := R) M J).app ((resolving (R := R) J).obj X)) := by
    haveI := augmentation_resolving_isIso (R := R) M J X
    haveI : IsIso (F.map (η.app ((resolving (R := R) J).obj X))) := by
      change IsIso (U.map ((source (R := R) M).map
        ((augmentation (R := R) J).app ((resolving (R := R) J).obj X))))
      infer_instance
    simpa only [underlyingUnit, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Category.id_comp] using
        (show IsIso (F.map (η.app ((resolving (R := R) J).obj X)) ≫ e.inv.app _) from
          inferInstance)
  have h : m.right.app (L.obj ((resolving (R := R) J).obj X)) =
      (d E).app (L.obj ((resolving (R := R) J).obj X)) := by
    apply (cancel_epi ((underlyingUnit (R := R) M J).app ((resolving (R := R) J).obj X))).mp
    exact (NatTrans.congr_app (StructuredArrow.w m) _).trans
      (NatTrans.congr_app (hd E) _).symm
  apply (cancel_mono (E.right.map (ε.hom.app X))).mp
  rw [← m.right.naturality, ← (d E).naturality]
  change T.map (ε.hom.app X) ≫ m.right.app (L.obj ((resolving (R := R) J).obj X)) =
    T.map (ε.hom.app X) ≫ (d E).app (L.obj ((resolving (R := R) J).obj X))
  rw [h]


/-- Forgetful comparison is the unique localization lift of the common resolved presentation. -/
def forgetIso (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) :
    functor (R := R) M J ⋙ DifferentialGradedModule.Derived.forget
        (@endomorphismDGA R _ (CochainComplex C ℤ)
          (CochainComplex.differentialGradedCategory C R) M) ≅
      underlyingFunctor (R := R) M J := by
  let L := CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C)
  let U := DifferentialGradedModule.Derived.forget
    (@endomorphismDGA R _ (CochainComplex C ℤ)
      (CochainComplex.differentialGradedCategory C R) M)
  let F := (resolving (R := R) J ⋙ source (R := R) M) ⋙ U
  let G := functor (R := R) M J ⋙ U
  letI : Localization.Lifting L W F (underlyingFunctor (R := R) M J) := by
    dsimp [L, F, underlyingFunctor]
    infer_instance
  exact Localization.liftNatIso L W (L ⋙ G) F G (underlyingFunctor (R := R) M J)
    ((Functor.associator L (functor (R := R) M J) U).symm ≪≫
      Functor.isoWhiskerRight (factors M J) U)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The forgetful comparison identifies the two augmentation units componentwise. -/
theorem forgetIso_unit_app (M : CochainComplex C ℤ)
    (J : _root_.CochainComplex.KInjectiveResolution.Functorial C) (X : HC) :
    (DifferentialGradedModule.Derived.forget
      (@endomorphismDGA R _ (CochainComplex C ℤ)
        (CochainComplex.differentialGradedCategory C R) M)).map ((unit (R := R) M J).app X) ≫
      (forgetIso (R := R) M J).hom.app
        ((CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C)).obj X) =
      (underlyingUnit (R := R) M J).app X := by
  let U := DifferentialGradedModule.Derived.forget
    (@endomorphismDGA R _ (CochainComplex C ℤ)
      (CochainComplex.differentialGradedCategory C R) M)
  simp only [unit, underlyingUnit, forgetIso, Localization.liftNatIso_hom,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Iso.symm_hom,
    Iso.trans_hom, Functor.isoWhiskerRight_hom, Localization.liftNatTrans_app,
    Functor.map_comp, Category.assoc, Category.id_comp, Category.comp_id,
    Iso.refl_hom, NatTrans.id_app]
  dsimp only [Localization.Lifting.iso, Localization.Lifting.compRight,
    Localization.Lifting.compLeft, Localization.liftingLift]
  simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.refl_hom,
    NatTrans.id_app, Functor.map_id, Category.id_comp, Category.comp_id]
  let b := (Localization.fac ((resolving (R := R) J ⋙ source (R := R) M) ⋙ U)
    (underlying_inverts M J)
    (CategoryTheory.CochainComplex.Enriched.Over.derivedQ (R := R) (A := C))).inv.app X
  change U.map ((source (R := R) M).map ((augmentation (R := R) J).app X)) ≫
    U.map ((factors M J).inv.app X) ≫ U.map ((factors M J).hom.app X) ≫ b =
      U.map ((source (R := R) M).map ((augmentation (R := R) J).app X)) ≫ b
  rw [← U.map_comp_assoc ((factors M J).inv.app X) ((factors M J).hom.app X),
    Iso.inv_hom_id_app, U.map_id, Category.id_comp] <;> rfl

/-- The actual Grothendieck producer, including its generator universe, supplies this branch. -/
def grothendieckFunctor [IsGrothendieckAbelian.{g} C] (M : CochainComplex C ℤ) :=
  functor (R := R) M (_root_.CochainComplex.KInjectiveResolution.Construction.functorial C)

end DifferentialGradedCategory.Representable.Complexes
