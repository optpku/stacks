module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Algebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.ExtensionMonoidal

/-!
# Actual direct-image sections from affine matching families

For any morphism of algebraic spaces, evaluate the actual right-Kan-extension
limit at each affine scheme mapping to the fibre-product étale object. The
inverse of this specified restriction map reconstructs a section by the sheaf
condition. This is not an arbitrary comparison between the two section types.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open RingedSite.ToposHom
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}} {T Z : Over S}

set_option backward.isDefEq.respectTransparency false in
/-- The specified extension/pullback comparison identifies the two actual composite
adjunction transposes, with the represented-scheme Kan comparison on the right. -/
theorem extensionPullbackIso_transpose (t : T ⟶ Z) (F : Z.left.Modules) (N : (ofOver T).Modules)
    (g : (Scheme.Modules.pullback t.left).obj F ⟶ (Modules.restrictToScheme T).obj N) :
    (extensionAdjunction Z).homEquiv _ _
      ((Modules.pullbackPushforwardAdjunction (ofOverMap t)).homEquiv _ _
        ((extensionPullbackIso t).inv.app F ≫
          ((extensionAdjunction T).homEquiv _ _).symm g)) ≫
      (pushforwardComparisonIso t).hom.app N =
        (Scheme.Modules.pullbackPushforwardAdjunction t.left).homEquiv _ _ g := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction t.left
  let B := extensionAdjunction T
  let C := extensionAdjunction Z
  let D := Modules.pullbackPushforwardAdjunction (ofOverMap t)
  suffices h : ((C.comp D).ofNatIsoRight (pushforwardComparisonIso t)).homEquiv _ _
      ((extensionPullbackIso t).inv.app F ≫ (B.homEquiv _ _).symm g) = A.homEquiv _ _ g by
    simp only [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv] at h
    dsimp only [Equiv.trans] at h
    exact h
  dsimp only [extensionPullbackIso]
  rw [Adjunction.leftAdjointUniq_inv_app,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    ← Adjunction.homEquiv_unit, Adjunction.comp_homEquiv]
  change A.homEquiv _ _ (B.homEquiv _ _ ((B.homEquiv _ _).symm g)) = _
  rw [Equiv.apply_symm_apply]
end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

variable {S : Scheme.{u}} {P Q : AlgebraicSpace S} (k : Q ⟶ P) (M : Q.Modules)

/-- An affine test over the genuine fibre-product object defining k_*M(U). -/
abbrev AffineGraph (U : smallEtaleSite P) (V : affineEtaleSite Q) :=
  (smallEtaleToSpaces Q).obj V.obj ⟶ (etaleBaseChange k).obj U

/-- Matching sections on all affine tests of that fibre product. -/
structure AffineMatching (U : smallEtaleSite P) where
  /-- The section assigned to each affine test over the fibre product. -/
  value : ∀ (V : affineEtaleSite Q), AffineGraph k U V → M.val.obj (op V.obj)
  /-- Sections agree under every morphism of affine tests over the fibre product. -/
  compatible : ∀ (V V' : affineEtaleSite Q) (f : V' ⟶ V)
    (j : AffineGraph k U V) (j' : AffineGraph k U V')
    (_ : (smallEtaleToSpaces Q).map f.hom ≫ j = j'),
    M.val.map (op f.hom) (value V j) = value V' j'

/-- A matching family is determined by its actual section values. -/
@[ext]
theorem AffineMatching.ext {U : smallEtaleSite P} {s t : AffineMatching k M U}
    (h : s.value = t.value) : s = t := by
  cases s
  cases t
  cases h
  rfl

/-- The actual diagram used by the existing direct-image implementation. -/
abbrev directImageDiagram (U : smallEtaleSite P) :=
  StructuredArrow.proj (op ((etaleBaseChange k).obj U)) (smallEtaleToSpaces Q).op ⋙
    ((ToInternal.underlying (structureSheaf Q)).obj M).obj

/-- The direct-image diagram has a limit on every étale test object. -/
instance directImageDiagram_hasLimit (U : smallEtaleSite P) :
    HasLimit (directImageDiagram k M U) :=
  EtaleTopos.allChartHasLimit Q ((ToInternal.underlying (structureSheaf Q)).obj M)
    ((etaleBaseChange k).obj U)

/-- Restrict an actual direct-image section by the canonical Kan-limit projection. -/
def directImageAtGraph (U : smallEtaleSite P) (V : affineEtaleSite Q)
    (j : AffineGraph k U V)
    (x : ((Modules.pushforward k).obj M).val.obj (op U)) : M.val.obj (op V.obj) :=
  let underlying :=
    (((ModulePushforward.forgetIso (ringedToposHom k)).hom.app M).hom.app (op U))
      (ToInternal.sectionEquiv (structureSheaf P)
        ((Modules.pushforward k).obj M) (op U) x)
  (ToInternal.sectionEquiv (structureSheaf Q) M (op V.obj)).symm
    (EtaleTopos.extensionEvaluation Q
      ((ToInternal.underlying (structureSheaf Q)).obj M) j underlying)

/-- The affine graph evaluation is the module owner's actual Kan projection. -/
theorem directImageAtGraph_eq_projection (U : smallEtaleSite P)
    (V : affineEtaleSite Q) (j : AffineGraph k U V)
    (x : ((Modules.pushforward k).obj M).val.obj (op U)) :
    directImageAtGraph k M U V j x =
      Modules.pushforwardSectionProjection k M U (StructuredArrow.mk (Y := op V.obj) j.op) x := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Mapping a section through the actual direct image maps each Kan component. -/
theorem directImageAtGraph_map {N : Q.Modules} (g : M ⟶ N)
    (U : smallEtaleSite P) (V : affineEtaleSite Q) (j : AffineGraph k U V)
    (x : ((Modules.pushforward k).obj M).val.obj (op U)) :
    directImageAtGraph k N U V j (((Modules.pushforward k).map g).val.app (op U) x) =
      g.val.app (op V.obj) (directImageAtGraph k M U V j x) := by
  exact Modules.pushforwardSectionProjection_map k g U
    (StructuredArrow.mk (Y := op V.obj) j.op) x

/-- The actual adjunction transpose at an affine graph, reduced to its unit component. -/
theorem directImageAtGraph_homEquiv (F : P.Modules)
    (g : (Modules.pullback k).obj F ⟶ M)
    (U : smallEtaleSite P) (V : affineEtaleSite Q) (j : AffineGraph k U V)
    (x : F.val.obj (op U)) :
    directImageAtGraph k M U V j
      (((Modules.pullbackPushforwardAdjunction k).homEquiv F M g).val.app (op U) x) =
      g.val.app (op V.obj)
        (directImageAtGraph k ((Modules.pullback k).obj F) U V j
          (((Modules.pullbackPushforwardAdjunction k).unit.app F).val.app (op U) x)) := by
  exact directImageAtGraph_map k _ g U V j _

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual module-adjunction unit at an affine graph is the canonical tensor
of the actual left-Kan/sheafification representative, with coefficient one. -/
theorem directImageAtGraph_unit_atlas (F : P.Modules) (b : SmallEtale.AtlasCharts.Site P)
    (V : affineEtaleSite Q) (j : AffineGraph k ((SmallEtale.AtlasCharts.inclusion P).obj b) V)
    (x : F.val.obj (op ((SmallEtale.AtlasCharts.inclusion P).obj b))) :
    let I := ((ringedToposHom k).toTopos.moduleInverseImage (structureSheaf P)).obj F
    directImageAtGraph k ((Modules.pullback k).obj F)
      ((SmallEtale.AtlasCharts.inclusion P).obj b) V j
      (((Modules.pullbackPushforwardAdjunction k).unit.app F).val.app
        (op ((SmallEtale.AtlasCharts.inclusion P).obj b)) x) =
      (((structureMapScalarIso k).hom.app I).val.app (op V.obj))
        (structureMapTensorGenerator k I (op V.obj) 1
          ((((ringedToposHom k).toTopos.moduleInverseImageForgetIso
            (structureSheaf P)).inv.app F).hom.app (op V.obj)
            (EtaleTopos.inverseImageRepresentative k
              ((ToInternal.underlying (structureSheaf P)).obj F)
              (CostructuredArrow.mk (Y := op b) j.op) x))) := by
  exact Modules.pushforwardSectionProjection_unit_atlas k F b V.obj j x

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual Hom transpose is evaluated on the explicit geometric/tensor generator.
This computes its unit component rather than leaving a unit graph projection in the result. -/
theorem directImageAtGraph_homEquiv_atlas (F : P.Modules)
    (g : (Modules.pullback k).obj F ⟶ M) (b : SmallEtale.AtlasCharts.Site P)
    (V : affineEtaleSite Q) (j : AffineGraph k ((SmallEtale.AtlasCharts.inclusion P).obj b) V)
    (x : F.val.obj (op ((SmallEtale.AtlasCharts.inclusion P).obj b))) :
    let I := ((ringedToposHom k).toTopos.moduleInverseImage (structureSheaf P)).obj F
    directImageAtGraph k M ((SmallEtale.AtlasCharts.inclusion P).obj b) V j
      (((Modules.pullbackPushforwardAdjunction k).homEquiv F M g).val.app
        (op ((SmallEtale.AtlasCharts.inclusion P).obj b)) x) =
      g.val.app (op V.obj)
        ((((structureMapScalarIso k).hom.app I).val.app (op V.obj))
          (structureMapTensorGenerator k I (op V.obj) 1
            ((((ringedToposHom k).toTopos.moduleInverseImageForgetIso
              (structureSheaf P)).inv.app F).hom.app (op V.obj)
              (EtaleTopos.inverseImageRepresentative k
                ((ToInternal.underlying (structureSheaf P)).obj F)
                (CostructuredArrow.mk (Y := op b) j.op) x)))) := by
  exact (directImageAtGraph_homEquiv k M F g
    ((SmallEtale.AtlasCharts.inclusion P).obj b) V j x).trans
      (congrArg (fun z ↦ g.val.app (op V.obj) z) (directImageAtGraph_unit_atlas k F b V j x))

set_option backward.isDefEq.respectTransparency false in
/-- Counit evaluation on the unit component recovers the original graph value. -/
theorem directImageAtGraph_counit_unit (U : smallEtaleSite P)
    (V : affineEtaleSite Q) (j : AffineGraph k U V)
    (x : ((Modules.pushforward k).obj M).val.obj (op U)) :
    (((Modules.pullbackPushforwardAdjunction k).counit.app M).val.app (op V.obj))
      (directImageAtGraph k
        ((Modules.pullback k).obj ((Modules.pushforward k).obj M)) U V j
        (((Modules.pullbackPushforwardAdjunction k).unit.app
          ((Modules.pushforward k).obj M)).val.app (op U) x)) =
      directImageAtGraph k M U V j x := by
  have hm := directImageAtGraph_map k _
    ((Modules.pullbackPushforwardAdjunction k).counit.app M) U V j
    (((Modules.pullbackPushforwardAdjunction k).unit.app
      ((Modules.pushforward k).obj M)).val.app (op U) x)
  have h := congrArg (fun g ↦ g.val.app (op U) x)
    ((Modules.pullbackPushforwardAdjunction k).right_triangle_components M)
  exact hm.symm.trans (congrArg (directImageAtGraph k M U V j) h)

/-- Graph value of the adjoint after the specified extension/pullback comparison and
extension counit. The geometric unit component is left visible for further chart calculations. -/
theorem directImageAtGraph_extensionPullback_counit
    {T Z : Over S} (t : T ⟶ Z) (F : Z.left.Modules) (N : (ofOver T).Modules)
    (g : (Scheme.Modules.pullback t.left).obj F ⟶
      (Modules.restrictToScheme T).obj N)
    (U : smallEtaleSite (ofOver Z)) (V : affineEtaleSite (ofOver T))
    (j : AffineGraph (ofOverMap t) U V)
    (x : ((Modules.RestrictToScheme.extension Z).obj F).val.obj (op U)) :
    directImageAtGraph (ofOverMap t) N U V j
      (((Modules.pullbackPushforwardAdjunction (ofOverMap t)).homEquiv _ _
        ((Modules.RestrictToScheme.extensionPullbackIso t).inv.app F ≫
          (Modules.RestrictToScheme.extension T).map g ≫
          (Modules.RestrictToScheme.extensionAdjunction T).counit.app N)).val.app (op U) x) =
      ((Modules.RestrictToScheme.extensionAdjunction T).counit.app N).val.app (op V.obj)
        (((Modules.RestrictToScheme.extension T).map g).val.app (op V.obj)
          (((Modules.RestrictToScheme.extensionPullbackIso t).inv.app F).val.app (op V.obj)
            (directImageAtGraph (ofOverMap t)
              ((Modules.pullback (ofOverMap t)).obj
                ((Modules.RestrictToScheme.extension Z).obj F)) U V j
              (((Modules.pullbackPushforwardAdjunction (ofOverMap t)).unit.app
                ((Modules.RestrictToScheme.extension Z).obj F)).val.app (op U) x)))) := by
  exact directImageAtGraph_homEquiv (ofOverMap t) N _ _ U V j x

section RepresentedGenerators

open Modules.RestrictToScheme
variable {T Z : Over S}

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- On an extension-unit generator the transported adjoint has the scheme adjoint's
value at the actual inverse-image-open Kan projection. No unit graph value remains. -/
theorem pushforwardSectionProjection_extensionPullback_generator (t : T ⟶ Z) (F : Z.left.Modules) (N : (ofOver T).Modules)
    (g : (Scheme.Modules.pullback t.left).obj F ⟶ (Modules.restrictToScheme T).obj N)
    (O : Z.left.Opens) (x : F.val.obj (op O)) :
    Modules.pushforwardSectionProjection (ofOverMap t) N (siteObject Z O)
      (preimageGraphArrow t O)
      ((((Modules.pullbackPushforwardAdjunction (ofOverMap t)).homEquiv _ _
        ((extensionPullbackIso t).inv.app F ≫
          ((extensionAdjunction T).homEquiv _ _).symm g)).val.app (op (siteObject Z O)))
        (sectionEquiv Z ((extension Z).obj F) O
          (((extensionAdjunction Z).unit.app F).val.app (op O) x))) =
      sectionEquiv T N (t.left ⁻¹ᵁ O)
        (g.val.app (op (t.left ⁻¹ᵁ O))
          (((Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app F).val.app (op O) x)) := by
  have hh := congrArg (fun q ↦ q.val.app (op O) x)
    (Modules.RestrictToScheme.extensionPullbackIso_transpose t F N g)
  exact congrArg (sectionEquiv T N (t.left ⁻¹ᵁ O)) hh

set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The transported adjoint's value on every affine refinement of an inverse-image
open is the specified scheme value restricted along that refinement. -/
theorem directImageAtGraph_extensionPullback_generator (t : T ⟶ Z) (F : Z.left.Modules) (N : (ofOver T).Modules)
    (g : (Scheme.Modules.pullback t.left).obj F ⟶ (Modules.restrictToScheme T).obj N)
    (O : Z.left.Opens) (x : F.val.obj (op O)) (V : affineEtaleSite (ofOver T))
    (a : V.obj ⟶ siteObject T (t.left ⁻¹ᵁ O)) :
    directImageAtGraph (ofOverMap t) N (siteObject Z O) V
      ((smallEtaleToSpaces (ofOver T)).map a ≫ preimageGraphOver t O)
      ((((Modules.pullbackPushforwardAdjunction (ofOverMap t)).homEquiv _ _
        ((extensionPullbackIso t).inv.app F ≫ (extension T).map g ≫
          (extensionAdjunction T).counit.app N)).val.app (op (siteObject Z O)))
        (sectionEquiv Z ((extension Z).obj F) O
          (((extensionAdjunction Z).unit.app F).val.app (op O) x))) =
      N.val.map a.op (sectionEquiv T N (t.left ⁻¹ᵁ O)
        (g.val.app (op (t.left ⁻¹ᵁ O))
          (((Scheme.Modules.pullbackPushforwardAdjunction t.left).unit.app F).val.app (op O) x))) := by
  let c : preimageGraphArrow t O ⟶
      StructuredArrow.mk (Y := op V.obj)
        (((smallEtaleToSpaces (ofOver T)).map a ≫ preimageGraphOver t O).op) :=
    StructuredArrow.homMk a.op (by rfl)
  have h := pushforwardSectionProjection_extensionPullback_generator t F N g O x
  exact (Modules.pushforwardSectionProjection_restrict (ofOverMap t) N
    (siteObject Z O) c _).symm.trans (congrArg (fun z ↦ N.val.map a.op z) h)

end RepresentedGenerators

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a direct-image section commutes with refinement of its graph. -/
theorem directImageAtGraph_restrict (U : smallEtaleSite P)
    (V V' : affineEtaleSite Q) (f : V' ⟶ V)
    (j : AffineGraph k U V) (j' : AffineGraph k U V')
    (h : (smallEtaleToSpaces Q).map f.hom ≫ j = j')
    (x : ((Modules.pushforward k).obj M).val.obj (op U)) :
    M.val.map (op f.hom) (directImageAtGraph k M U V j x) =
      directImageAtGraph k M U V' j' x := by
  subst j'
  exact (ConcreteCategory.congr_hom (EtaleTopos.extensionEvaluation_restrict Q
    ((ToInternal.underlying (structureSheaf Q)).obj M) j f.hom) _).symm

/-- The actual restriction function from direct-image sections to matching families. -/
def directImageMatching (U : smallEtaleSite P)
    (x : ((Modules.pushforward k).obj M).val.obj (op U)) : AffineMatching k M U where
  value V j := directImageAtGraph k M U V j x
  compatible V V' f j j' h := directImageAtGraph_restrict k M U V V' f j j' h x

set_option backward.isDefEq.respectTransparency false in
/-- All arrows with affine source, without choosing a cover or a factorization. -/
def affineTestPresieve (T : smallEtaleSite Q) : Presieve T :=
  fun V _ ↦ affineEtaleObjects Q V

set_option backward.isDefEq.respectTransparency false in
/-- These tests generate a cover, since they contain every affine-open cover. -/
theorem affineTestPresieve_cover (T : smallEtaleSite Q) :
    Sieve.generate (affineTestPresieve (Q := Q) T) ∈ smallEtaleTopology Q T := by
  letI := affineTypeCoverDense Q
  apply (smallEtaleTopology Q).superset_covering _
    ((affineEtaleInclusion Q).is_cover_of_isCoverDense (smallEtaleTopology Q) T)
  rintro V f ⟨⟨A, g, h, rfl⟩⟩
  exact ⟨A.obj, g, h, A.property, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The given affine values over a scheme test form its affine-cover family. -/
def AffineMatching.chartFamily (U : smallEtaleSite P) (s : AffineMatching k M U)
    (T : smallEtaleSite Q) (j : (smallEtaleToSpaces Q).obj T ⟶ (etaleBaseChange k).obj U) :
    Presieve.FamilyOfElements ((ToInternal.underlying (structureSheaf Q)).obj M).obj
      (affineTestPresieve T) :=
  fun V f hf ↦ s.value ⟨V, hf⟩ ((smallEtaleToSpaces Q).map f ≫ j)

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility also holds on nonaffine intersections: test equality on their
canonical family of all affine charts. -/
theorem AffineMatching.chartFamily_compatible (U : smallEtaleSite P)
    (s : AffineMatching k M U) (T : smallEtaleSite Q)
    (j : (smallEtaleToSpaces Q).obj T ⟶ (etaleBaseChange k).obj U) :
    (s.chartFamily k M U T j).Compatible := by
  letI := affineTypeCoverDense Q
  intro V V' Z g g' f f' hf hf' h
  apply Functor.IsCoverDense.ext (affineEtaleInclusion Q)
    ((ToInternal.underlying (structureSheaf Q)).obj M) Z
  intro A a
  change M.val.map a.op (M.val.map g.op _) = M.val.map a.op (M.val.map g'.op _)
  rw [← M.val.map_comp_apply, ← M.val.map_comp_apply, ← op_comp, ← op_comp]
  change M.val.map (op (a ≫ g)) (s.value ⟨V, hf⟩ _) =
    M.val.map (op (a ≫ g')) (s.value ⟨V', hf'⟩ _)
  calc
    _ = s.value A ((smallEtaleToSpaces Q).map (a ≫ g) ≫
        (smallEtaleToSpaces Q).map f ≫ j) :=
      s.compatible ⟨V, hf⟩ A ⟨a ≫ g⟩ _ _ rfl
    _ = s.value A ((smallEtaleToSpaces Q).map (a ≫ g') ≫
        (smallEtaleToSpaces Q).map f' ≫ j) := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun q : Z ⟶ T ↦ s.value A ((smallEtaleToSpaces Q).map (a ≫ q) ≫ j)) h
    _ = _ := (s.compatible ⟨V', hf'⟩ A ⟨a ≫ g'⟩ _ _ rfl).symm

set_option backward.isDefEq.respectTransparency false in
/-- Glue the supplied affine sections on each scheme chart by the sheaf condition. -/
def AffineMatching.chartSection (U : smallEtaleSite P) (s : AffineMatching k M U)
    (T : smallEtaleSite Q) (j : (smallEtaleToSpaces Q).obj T ⟶ (etaleBaseChange k).obj U) :
    M.val.obj (op T) :=
  ((Presieve.isSheafFor_iff_generate (affineTestPresieve T)).mpr
    (((ToInternal.underlying (structureSheaf Q)).obj M).property.isSheafFor _
      (affineTestPresieve_cover T))).amalgamate
    (s.chartFamily k M U T j) (s.chartFamily_compatible k M U T j)

set_option backward.isDefEq.respectTransparency false in
/-- The glued chart section restricts to the original value on every affine test. -/
theorem AffineMatching.chartSection_restrict (U : smallEtaleSite P)
    (s : AffineMatching k M U) (T : smallEtaleSite Q)
    (j : (smallEtaleToSpaces Q).obj T ⟶ (etaleBaseChange k).obj U)
    (V : affineEtaleSite Q) (f : V.obj ⟶ T) :
    M.val.map f.op (s.chartSection k M U T j) =
      s.value V ((smallEtaleToSpaces Q).map f ≫ j) := by
  exact Presieve.IsSheafFor.valid_glue _ (s.chartFamily_compatible k M U T j) f V.property

set_option backward.isDefEq.respectTransparency false in
/-- The glued sections form the full scheme-chart Kan cone. -/
theorem AffineMatching.chartSection_natural (U : smallEtaleSite P)
    (s : AffineMatching k M U) {T T' : smallEtaleSite Q} (f : T' ⟶ T)
    (j : (smallEtaleToSpaces Q).obj T ⟶ (etaleBaseChange k).obj U) :
    M.val.map f.op (s.chartSection k M U T j) =
      s.chartSection k M U T' ((smallEtaleToSpaces Q).map f ≫ j) := by
  letI := affineTypeCoverDense Q
  apply Functor.IsCoverDense.ext (affineEtaleInclusion Q)
    ((ToInternal.underlying (structureSheaf Q)).obj M) T'
  intro V a
  change M.val.map a.op (M.val.map f.op _) = M.val.map a.op _
  calc
    _ = M.val.map (a ≫ f).op (s.chartSection k M U T j) :=
      (M.val.map_comp_apply f.op a.op _).symm
    _ = s.value V ((smallEtaleToSpaces Q).map (a ≫ f) ≫ j) :=
      s.chartSection_restrict k M U T j V (a ≫ f)
    _ = s.value V ((smallEtaleToSpaces Q).map a ≫ (smallEtaleToSpaces Q).map f ≫ j) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = _ := (s.chartSection_restrict k M U T'
      ((smallEtaleToSpaces Q).map f ≫ j) V a).symm

set_option backward.isDefEq.respectTransparency false in
/-- A singleton cone with the actual glued section at every scheme test. -/
def AffineMatching.sectionCone (U : smallEtaleSite P) (s : AffineMatching k M U) :
    Cone (directImageDiagram k M U) where
  pt := PUnit
  π :=
    { app := fun a ↦ ↾fun _ ↦ s.chartSection k M U a.right.unop a.hom.unop
      naturality := by
        intro a b f
        ext z
        change s.chartSection k M U b.right.unop b.hom.unop =
          M.val.map f.right.unop.op (s.chartSection k M U a.right.unop a.hom.unop)
        rw [s.chartSection_natural k M U f.right.unop]
        congr 1
        exact (congrArg Quiver.Hom.unop f.w).symm }

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruct the section by affine sheaf gluing and the explicit Kan-limit lift. -/
def sectionOfMatching (U : smallEtaleSite P) (s : AffineMatching k M U) :
    ((Modules.pushforward k).obj M).val.obj (op U) :=
  (((ModulePushforward.forgetIso (ringedToposHom k)).inv.app M).hom.app (op U))
    ((EtaleTopos.allChartIsLimit Q ((ToInternal.underlying (structureSheaf Q)).obj M)
      ((etaleBaseChange k).obj U)).lift (s.sectionCone k M U) PUnit.unit)

set_option backward.isDefEq.respectTransparency false in
/-- The reconstructed section has exactly the supplied affine components. -/
theorem sectionOfMatching_atGraph (U : smallEtaleSite P) (s : AffineMatching k M U)
    (V : affineEtaleSite Q) (j : AffineGraph k U V) :
    directImageAtGraph k M U V j (sectionOfMatching k M U s) = s.value V j := by
  let e := (ModulePushforward.forgetIso (ringedToposHom k)).app M
  have he : ∀ z, e.hom.hom.app (op U) (e.inv.hom.app (op U) z) = z := by
    intro z
    exact congrFun (congrArg (fun f ↦ f.hom.app (op U)) e.inv_hom_id) z
  have h := ConcreteCategory.congr_hom ((EtaleTopos.allChartIsLimit Q
    ((ToInternal.underlying (structureSheaf Q)).obj M) ((etaleBaseChange k).obj U)).fac
      (s.sectionCone k M U) (StructuredArrow.mk (Y := op V.obj) j.op)) PUnit.unit
  change EtaleTopos.extensionEvaluation Q ((ToInternal.underlying (structureSheaf Q)).obj M) j
    ((EtaleTopos.allChartIsLimit Q ((ToInternal.underlying (structureSheaf Q)).obj M)
      ((etaleBaseChange k).obj U)).lift (s.sectionCone k M U) PUnit.unit) =
      s.chartSection k M U V.obj j at h
  have hv : s.chartSection k M U V.obj j = s.value V j := by
    simpa using s.chartSection_restrict k M U V.obj j V (𝟙 V.obj)
  exact (congrArg (EtaleTopos.extensionEvaluation Q
    ((ToInternal.underlying (structureSheaf Q)).obj M) j) (he _)).trans (h.trans hv)

/-- Reconstructed sections recover all affine values and respect their restrictions. -/
theorem AffineMatching.conditions_spec (U : smallEtaleSite P) (s : AffineMatching k M U) :
    (∀ (V : affineEtaleSite Q) (j : AffineGraph k U V),
      directImageAtGraph k M U V j (sectionOfMatching k M U s) = s.value V j) ∧
    ∀ (V V' : affineEtaleSite Q) (f : V' ⟶ V)
      (j : AffineGraph k U V) (j' : AffineGraph k U V')
      (h : (smallEtaleToSpaces Q).map f.hom ≫ j = j'),
      M.val.map (op f.hom) (s.value V j) = s.value V' j' := by
  exact ⟨fun V j ↦ sectionOfMatching_atGraph k M U s V j,
    fun V V' f j j' h ↦ s.compatible V V' f j j' h⟩

set_option backward.isDefEq.respectTransparency false in
/-- All affine graph evaluations determine an actual direct-image section. -/
theorem directImageMatching_injective (U : smallEtaleSite P) :
    Function.Injective (directImageMatching k M U) := by
  intro x y h
  let e := (ModulePushforward.forgetIso (ringedToposHom k)).app M
  apply (ConcreteCategory.bijective_of_isIso (e.hom.hom.app (op U))).1
  let c := EtaleTopos.allChartIsLimit Q
    ((ToInternal.underlying (structureSheaf Q)).obj M) ((etaleBaseChange k).obj U)
  have heq : (↾fun _ : PUnit ↦ e.hom.hom.app (op U) x) =
      (↾fun _ : PUnit ↦ e.hom.hom.app (op U) y) := by
    apply c.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro z
    apply Functor.IsCoverDense.ext (affineEtaleInclusion Q)
      ((ToInternal.underlying (structureSheaf Q)).obj M) a.right.unop
    intro V f
    have hn := EtaleTopos.extensionEvaluation_restrict Q
      ((ToInternal.underlying (structureSheaf Q)).obj M) a.hom.unop f
    have hv := congrArg (fun s : AffineMatching k M U ↦
      s.value V ((smallEtaleToSpaces Q).map f ≫ a.hom.unop)) h
    exact (ConcreteCategory.congr_hom hn _).symm.trans
      (hv.trans (ConcreteCategory.congr_hom hn _))
  exact ConcreteCategory.congr_hom heq PUnit.unit

/-- Every matching family is reconstructed by the specified sheaf-gluing map. -/
theorem directImageMatching_surjective (U : smallEtaleSite P) :
    Function.Surjective (directImageMatching k M U) := by
  intro s
  refine ⟨sectionOfMatching k M U s, ?_⟩
  apply AffineMatching.ext
  funext V j
  exact sectionOfMatching_atGraph k M U s V j

/-- Affine étale tests form a dense basis of the fibre-product object, so the
specified restriction is bijective. This uses sheaf descent, not quasi-compactness. -/
theorem directImageMatching_bijective (U : smallEtaleSite P) :
    Function.Bijective (directImageMatching k M U) :=
  ⟨directImageMatching_injective k M U, directImageMatching_surjective k M U⟩


section SerreFractions

open Proj.AssociatedModule Proj.AssociatedModule.GradedMap

variable {R R' A B : Type u} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R' B]
variable {𝒜 : ℕ → Submodule R A} {ℬ : ℕ → Submodule R' B}
variable [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
variable (ψ : 𝒜 →+*ᵍ ℬ) (hTop : projMapDomain ψ = ⊤)
set_option backward.isDefEq.respectTransparency false in
private theorem serreFraction_sectionMap (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f) :
    GradedMap.sectionMap.{u, u, u} ψ hTop n _
      (awaySection 𝒜 (regularShift 𝒜 n) f hd z) =
      restrict ℬ (regularShift ℬ n)
        (GradedMap.fullMap_preimage_basicOpen.{u, u, u} ψ hTop f hd).le
        (awaySection ℬ (regularShift ℬ n) ⟨ψ f, ψ.map_mem f.property⟩ hd
          (GradedMap.localizedTwistMap.{u, u, u} ψ _ _
            (GradedMap.fractionMap_mem_powers.{u, u, u} ψ (f : A)) n z)) := by
  apply Subtype.ext
  funext x
  exact GradedMap.sectionMap_awaySection.{u, u, u} ψ hTop n f hd z x
variable (s : Proj 𝒜 ⟶ S)
open Modules.RestrictToScheme
open AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The specified extension/pullback comparison and counit transport the actual
Serre fraction map to its actual affine Kan-graph values, in every integral degree.
The input is an extension generator of a standard homogeneous fraction; the output
is the extension generator of its numerator/denominator image, restricted to the graph.
A coefficient-ring base change is the tensor-product graded map supplied by its owner. -/
theorem directImageAtGraph_serreFraction (n : ℤ) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 (regularShift 𝒜 n) f) :
    let q₀ := GradedMap.fullMap.{u, u, u} ψ hTop
    let Z₀ := Over.mk s
    let T₀ := Over.mk (q₀ ≫ s)
    let t₀ : T₀ ⟶ Z₀ := Over.homMk q₀
    ∀ (V : affineEtaleSite (ofOver T₀))
      (a : V.obj ⟶ siteObject T₀ (q₀ ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))),
    directImageAtGraph (ofOverMap t₀) ((extension T₀).obj (twistingSheaf ℬ n))
      (siteObject Z₀ (Proj.basicOpen 𝒜 (f : A))) V
      ((smallEtaleToSpaces (ofOver T₀)).map a ≫
        preimageGraphOver t₀ (Proj.basicOpen 𝒜 (f : A)))
      ((((Modules.pullbackPushforwardAdjunction (ofOverMap t₀)).homEquiv _ _
        ((extensionPullbackIso t₀).inv.app (twistingSheaf 𝒜 n) ≫
          (extension T₀).map
            (GradedMap.hom.{u, u, u} ψ hTop n ≫
              (extensionAdjunction T₀).unit.app (twistingSheaf ℬ n)) ≫
          (extensionAdjunction T₀).counit.app ((extension T₀).obj (twistingSheaf ℬ n)))).val.app
        (op (siteObject Z₀ (Proj.basicOpen 𝒜 (f : A)))))
        (sectionEquiv Z₀ ((extension Z₀).obj (twistingSheaf 𝒜 n))
          (Proj.basicOpen 𝒜 (f : A))
          (((extensionAdjunction Z₀).unit.app (twistingSheaf 𝒜 n)).val.app
            (op (Proj.basicOpen 𝒜 (f : A)))
            (awaySection 𝒜 (regularShift 𝒜 n) f hd z)))) =
      ((extension T₀).obj (twistingSheaf ℬ n)).val.map a.op
        (sectionEquiv T₀ ((extension T₀).obj (twistingSheaf ℬ n))
          (q₀ ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))
          (((extensionAdjunction T₀).unit.app (twistingSheaf ℬ n)).val.app
            (op (q₀ ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A)))
            (restrict ℬ (regularShift ℬ n)
              (GradedMap.fullMap_preimage_basicOpen.{u, u, u} ψ hTop f hd).le
              (awaySection ℬ (regularShift ℬ n) ⟨ψ f, ψ.map_mem f.property⟩ hd
                (GradedMap.localizedTwistMap.{u, u, u} ψ _ _
                  (GradedMap.fractionMap_mem_powers.{u, u, u} ψ (f : A)) n z))))) := by
  let q₀ := GradedMap.fullMap.{u, u, u} ψ hTop
  let Z₀ := Over.mk s
  let T₀ := Over.mk (q₀ ≫ s)
  let t₀ : T₀ ⟶ Z₀ := Over.homMk q₀
  dsimp only
  intro V a
  have h := directImageAtGraph_extensionPullback_generator t₀ (twistingSheaf 𝒜 n)
    ((extension T₀).obj (twistingSheaf ℬ n))
    (GradedMap.hom.{u, u, u} ψ hTop n ≫
      (extensionAdjunction T₀).unit.app (twistingSheaf ℬ n))
    (Proj.basicOpen 𝒜 (f : A)) (awaySection 𝒜 (regularShift 𝒜 n) f hd z) V a
  apply h.trans
  apply congrArg (fun v ↦ ((extension T₀).obj (twistingSheaf ℬ n)).val.map a.op
    (sectionEquiv T₀ ((extension T₀).obj (twistingSheaf ℬ n))
      (q₀ ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))
      (((extensionAdjunction T₀).unit.app (twistingSheaf ℬ n)).val.app
        (op (q₀ ⁻¹ᵁ Proj.basicOpen 𝒜 (f : A))) v)))
  exact (GradedMap.hom_unit_app.{u, u, u} ψ hTop n _ _).trans
    (serreFraction_sectionMap ψ hTop n f hd z)

end SerreFractions

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
