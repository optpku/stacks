module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.AffineSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.SchemeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Difference
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Cancellation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift
variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'} [IsFirstOrderThickening t] {f : X ⟶ Y} [Flat f]

/-- The flatness certificate of a lift applies to each specified étale scheme
square. No presentation or inverse morphism is selected. -/
theorem flat_etale_chart (L : FlatLift t f) {U V : Over S}
    (a : yoneda.obj U ⟶ L.space.functorOfPoints)
    (b : yoneda.obj V ⟶ Y'.functorOfPoints) (h : U ⟶ V)
    (ha : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ L.f' = yoneda.map h ≫ b) : AlgebraicGeometry.Flat h.left :=
  L.flat.of_etale a b h ha hb w

/- Scheme charts of the ambient fibre product. The atlas is taken on the
ambient product itself, before taking any closed fibre. -/
namespace AmbientChart

set_option backward.isDefEq.respectTransparency false

variable (L : FlatLift t f) (V : smallEtaleSite Y')

abbrev product : AlgebraicSpace S := pullback L.f' V.hom

/-- The existing atlas supplies an actual scheme over `S`. -/
def scheme : Over S := AtlasInput.scheme (product L V)

/-- The actual atlas arrow into `X' ×[Y'] V'`. -/
def chart : ofOver (scheme L V) ⟶ product L V := AtlasInput.map (product L V)

theorem chart_etale :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (chart L V) :=
  AtlasInput.representableEtale (product L V)

theorem chart_cover : Presheaf.IsLocallySurjective
    (Scheme.etaleTopology.over S) (chart L V) :=
  AtlasInput.locallySurjective (product L V)

/-- Projection of the atlas to the ambient source. -/
def source : ofOver (scheme L V) ⟶ L.space :=
  chart L V ≫ pullback.fst L.f' V.hom

/-- Projection to the base chart is a genuine scheme arrow, by Yoneda. -/
def base : scheme L V ⟶ V.left :=
  yoneda.preimage (chart L V ≫ pullback.snd L.f' V.hom)

@[simp]
theorem base_map : ofOverMap (base L V) = chart L V ≫ pullback.snd L.f' V.hom :=
  yoneda.map_preimage _

theorem square : source L V ≫ L.f' = ofOverMap (base L V) ≫ V.hom := by
  rw [base_map]
  simpa only [source, Category.assoc] using
    congrArg (fun k ↦ chart L V ≫ k)
      (pullback.condition (f := L.f') (g := V.hom))

/-- The source projection is étale by base change of the base chart. -/
theorem source_etale :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (source L V) :=
  (inferInstance : Etale (pullback.fst L.f' V.hom)).of_etale
    (chart L V) (chart_etale L V)

/-- A small étale chart has the represented étale property. -/
theorem baseChart_etale :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf V.hom := by
  simpa only [Category.id_comp] using
    V.prop.of_etale (𝟙 _) (ofOver_id_presheaf_etale V.left)

/-- Flatness of the actual scheme arrow follows from `L.flat`. -/
theorem base_flat : AlgebraicGeometry.Flat (base L V).left :=
  flat_etale_chart L (source L V) V.hom (base L V)
    (source_etale L V) (baseChart_etale V) (square L V)

/-- The closed fibre of this specified ambient atlas arrow. -/
abbrev closed : AlgebraicSpace S := pullback (source L V) L.i

/-- The closed-fibre square is obtained by pasting with `L.isPullback`. -/
theorem closed_isPullback : IsPullback
    (pullback.snd (source L V) L.i ≫ f)
    (pullback.fst (source L V) L.i) t
    (ofOverMap (base L V) ≫ V.hom) := by
  rw [← square L V]
  exact (IsPullback.of_hasPullback (source L V) L.i).flip.paste_horiz L.isPullback

/-- Comparison to the specified base closed fibre; both components are fixed. -/
def closedComparison : closed L V ⟶ pullback V.hom t :=
  pullback.lift
    (pullback.fst (source L V) L.i ≫ ofOverMap (base L V))
    (pullback.snd (source L V) L.i ≫ f)
    (by simpa only [Category.assoc] using (closed_isPullback L V).w.symm)

@[simp]
theorem closedComparison_fst : closedComparison L V ≫ pullback.fst V.hom t =
    pullback.fst (source L V) L.i ≫ ofOverMap (base L V) :=
  pullback.lift_fst _ _ _

@[simp]
theorem closedComparison_snd : closedComparison L V ≫ pullback.snd V.hom t =
    pullback.snd (source L V) L.i ≫ f := pullback.lift_snd _ _ _

/-- The specified comparison is the base change of the ambient scheme arrow. -/
theorem closedComparison_isPullback : IsPullback (closedComparison L V)
    (pullback.fst (source L V) L.i) (pullback.fst V.hom t)
    (ofOverMap (base L V)) := by
  apply IsPullback.of_right (h₁₂ := pullback.snd V.hom t) (h₂₂ := V.hom)
  · simpa only [closedComparison_snd] using closed_isPullback L V
  · exact closedComparison_fst L V
  · exact (IsPullback.of_hasPullback V.hom t).flip

/-- Simultaneously refine a source scheme chart and its base by an actual
scheme fibre product. Here `a` may be any further étale source refinement. -/
abbrev refinementScheme {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) : Over S :=
  pullback (a ≫ base L V) b

/-- The refined source arrow retains the original atlas map. -/
def refinementSource {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    ofOver (refinementScheme L V a b) ⟶ L.space :=
  ofOverMap (pullback.fst (a ≫ base L V) b ≫ a) ≫ source L V

/-- Étale scheme refinements remain étale over the ambient source. -/
theorem refinementSource_etale {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left)
    [AlgebraicGeometry.Etale a.left] [AlgebraicGeometry.Etale b.left] :
    Etale (refinementSource L V a b) := by
  letI : AlgebraicGeometry.Etale (pullback.fst (a ≫ base L V) b).left :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale)
      ((IsPullback.of_hasPullback (a ≫ base L V) b).map (Over.forget S)).flip
      (inferInstanceAs (AlgebraicGeometry.Etale b.left))
  letI : AlgebraicGeometry.Etale (pullback.fst (a ≫ base L V) b ≫ a).left :=
    inferInstanceAs (AlgebraicGeometry.Etale
      ((pullback.fst (a ≫ base L V) b).left ≫ a.left))
  letI : Etale (source L V) := etale_of_representedProperty _ (source_etale L V)
  exact smallEtaleSite.etale_precomp _ (source L V)

/-- Both refinements determine a chart into the new ambient fibre product. -/
def refinementChart {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    ofOver (refinementScheme L V a b) ⟶ pullback L.f' (ofOverMap b ≫ V.hom) :=
  pullback.lift (refinementSource L V a b)
    (ofOverMap (pullback.snd (a ≫ base L V) b)) (by
      have h : (pullback.fst (a ≫ base L V) b ≫ a) ≫ base L V =
          pullback.snd (a ≫ base L V) b ≫ b := by
        simpa only [Category.assoc] using
          (pullback.condition (f := a ≫ base L V) (g := b))
      have hm := congrArg (fun k ↦ ofOverMap k ≫ V.hom) h
      simpa only [refinementSource, square, SmallEtaleGlueing.ofOverMap_comp,
        Category.assoc] using hm)

/-- Source projection after simultaneous refinement. -/
@[simp]
theorem refinementChart_source {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    refinementChart L V a b ≫ pullback.fst L.f' (ofOverMap b ≫ V.hom) =
      ofOverMap (pullback.fst (a ≫ base L V) b ≫ a) ≫ source L V :=
  pullback.lift_fst _ _ _

/-- Base projection after simultaneous refinement. -/
@[simp]
theorem refinementChart_base {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    refinementChart L V a b ≫ pullback.snd L.f' (ofOverMap b ≫ V.hom) =
      ofOverMap (pullback.snd (a ≫ base L V) b) := pullback.lift_snd _ _ _

/-- The simultaneously refined arrow is itself an étale scheme chart. -/
theorem refinementChart_etale {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left)
    [AlgebraicGeometry.Etale a.left] [AlgebraicGeometry.Etale b.left] :
    Etale (refinementChart L V a b) := by
  letI : Etale (refinementSource L V a b) := refinementSource_etale L V a b
  exact Etale.of_comp_eq (refinementSource L V a b)
    (pullback.fst L.f' (ofOverMap b ≫ V.hom))
    (refinementChart L V a b) (refinementChart_source L V a b)

/-- The ambient-product map induced by a base refinement. -/
def productRefinement {B : Over S} (b : B ⟶ V.left) :
    pullback L.f' (ofOverMap b ≫ V.hom) ⟶ product L V :=
  pullback.lift (pullback.fst L.f' (ofOverMap b ≫ V.hom))
    (pullback.snd L.f' (ofOverMap b ≫ V.hom) ≫ ofOverMap b)
    (by simpa only [Category.assoc] using
      (pullback.condition (f := L.f') (g := ofOverMap b ≫ V.hom)))

/-- Source and base refinement commute with the original ambient atlas arrow. -/
theorem refinementChart_comp {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    refinementChart L V a b ≫ productRefinement L V b =
      ofOverMap (pullback.fst (a ≫ base L V) b ≫ a) ≫ chart L V := by
  apply pullback.hom_ext
  · simp only [Category.assoc, productRefinement, pullback.lift_fst,
      refinementChart_source, source]
  · simp only [Category.assoc, productRefinement, pullback.lift_snd]
    rw [← Category.assoc, refinementChart_base, ← base_map]
    have h : pullback.snd (a ≫ base L V) b ≫ b =
        (pullback.fst (a ≫ base L V) b ≫ a) ≫ base L V := by
      simpa only [Category.assoc] using
        (pullback.condition (f := a ≫ base L V) (g := b)).symm
    simpa only [SmallEtaleGlueing.ofOverMap_comp] using congrArg ofOverMap h

/-- Pullback of Γ coefficients along the base edge of the specified ambient
atlas. Its source and target are explicit scheme section rings. -/
@[expose]
def gammaBase : Γ(V.left.left, ⊤) →+* Γ((scheme L V).left, ⊤) :=
  (base L V).left.appTop.hom

/-- The actual simultaneous refinement gives a commuting square of ring maps.
This is proved before evaluation on sections. -/
theorem gamma_refinement_square {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    ((pullback.fst (a ≫ base L V) b ≫ a).left.appTop.hom).comp (gammaBase L V) =
      ((pullback.snd (a ≫ base L V) b).left.appTop.hom).comp b.left.appTop.hom := by
  have h : (pullback.fst (a ≫ base L V) b ≫ a) ≫ base L V =
      pullback.snd (a ≫ base L V) b ≫ b := by
    simpa only [Category.assoc] using
      (pullback.condition (f := a ≫ base L V) (g := b))
  exact congrArg (fun k ↦ k.left.appTop.hom) h

/-- The Γ square evaluated on one specified coefficient. -/
theorem gamma_refinement_coefficient {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) (r : Γ(V.left.left, ⊤)) :
    (pullback.fst (a ≫ base L V) b ≫ a).left.appTop (gammaBase L V r) =
      (pullback.snd (a ≫ base L V) b).left.appTop (b.left.appTop r) :=
  RingHom.congr_fun (gamma_refinement_square L V a b) r

/-- The coefficient pullback multiplies in its explicit target ring. -/
theorem gammaBase_mul (r s : Γ(V.left.left, ⊤)) :
    gammaBase L V (r * s) = gammaBase L V r * gammaBase L V s :=
  (gammaBase L V).map_mul r s

/-- Multiplication and both refinements commute for the same two Γ coefficients. -/
theorem gamma_refinement_mul {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) (r s : Γ(V.left.left, ⊤)) :
    (pullback.fst (a ≫ base L V) b ≫ a).left.appTop
        (gammaBase L V r * gammaBase L V s) =
      (pullback.snd (a ≫ base L V) b).left.appTop
        (b.left.appTop r * b.left.appTop s) := by
  rw [← gammaBase_mul, gamma_refinement_coefficient]
  exact congrArg ((pullback.snd (a ≫ base L V) b).left.appTop)
    (b.left.appTop.hom.map_mul r s)

/-- The scheme base edge extracted from the actual simultaneous ambient chart. -/
@[expose]
def refinementBase {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) : refinementScheme L V a b ⟶ B :=
  yoneda.preimage (refinementChart L V a b ≫
    pullback.snd L.f' (ofOverMap b ≫ V.hom))

/-- The base edge of the actual refined chart is the specified scheme projection. -/
theorem refinementBase_eq {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    refinementBase L V a b = pullback.snd (a ≫ base L V) b := by
  apply yoneda.map_injective
  exact (yoneda.map_preimage _).trans (refinementChart_base L V a b)

/-- The Γ square with the base edge of the actual `refinementChart`, as an
equality of ring maps before evaluation on a coefficient. -/
theorem refinementChart_gamma {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    ((pullback.fst (a ≫ base L V) b ≫ a).left.appTop.hom).comp (gammaBase L V) =
      ((refinementBase L V a b).left.appTop.hom).comp b.left.appTop.hom := by
  rw [refinementBase_eq]
  exact gamma_refinement_square L V a b

/-- The specified closed fibre of the ambient scheme chart is a closed immersion. -/
theorem closed_isClosedImmersion : IsClosedImmersion (pullback.fst (source L V) L.i) := by
  letI := isFirstOrderThickening L
  exact MorphismProperty.pullback_fst (P := @IsClosedImmersion S)
    (source L V) L.i inferInstance

set_option maxRecDepth 4096 in
/-- On the specified ambient scheme chart, the comparison of actual ideals
has the inclusion of the same closed-fibre square. -/
theorem pulledIdeal_inclusion :
    letI := closed_isClosedImmersion L V
    Hom.Conormal.pulledIdealToIdeal (closed_isPullback L V).toCommSq ≫
        Hom.idealSheafι (pullback.fst (source L V) L.i) =
      IdealSubobject.pullbackMap (Hom.idealSheafSubobject t)
        (ofOverMap (base L V) ≫ V.hom) := by
  letI := closed_isClosedImmersion L V
  exact Hom.Conormal.pulledIdealToIdeal_comp_inclusion (closed_isPullback L V).toCommSq

set_option maxRecDepth 4096 in
/-- The ambient ideal formula on a specified scheme chart, evaluated on its
actual Γ section carrier. -/
theorem pulledIdeal_inclusion_app
    (U : (smallEtaleSite (ofOver (scheme L V)))ᵒᵖ)
    (s : ((Modules.pullback (ofOverMap (base L V) ≫ V.hom)).obj
      (Hom.idealSheaf t)).val.obj U) :
    letI := closed_isClosedImmersion L V
    (Hom.idealSheafι (pullback.fst (source L V) L.i)).val.app U
        ((Hom.Conormal.pulledIdealToIdeal (closed_isPullback L V).toCommSq).val.app U s) =
      (IdealSubobject.pullbackMap (Hom.idealSheafSubobject t)
        (ofOverMap (base L V) ≫ V.hom)).val.app U s := by
  letI := closed_isClosedImmersion L V
  exact congrArg (fun k ↦ k.val.app U s) (pulledIdeal_inclusion L V)

end AmbientChart

namespace AmbientChart

open Hom.Conormal
set_option backward.isDefEq.respectTransparency false

variable (L : FlatLift t f) (V : smallEtaleSite Y')

/-- The lift's closed immersion, used locally for its specified representing pullback. -/
theorem lift_isClosedImmersion : IsClosedImmersion L.i :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion S) L.isPullback inferInstance

attribute [local instance] lift_isClosedImmersion

/-- The scheme representing the specified ambient chart's closed fibre. -/
@[expose]
def closedScheme : Over S := SchemeFibre.scheme L.i (source L V)

/-- The actual closed immersion into the ambient scheme chart. -/
@[expose]
def closedImmersion : closedScheme L V ⟶ scheme L V :=
  SchemeFibre.ι L.i (source L V)

theorem closedImmersion_isClosedImmersion :
    AlgebraicGeometry.IsClosedImmersion (closedImmersion L V).left :=
  SchemeFibre.ι_isClosedImmersion L.i (source L V)

/-- Projection of the represented closed fibre to the original source. -/
@[expose]
def closedSource : ofOver (closedScheme L V) ⟶ X :=
  SchemeFibre.toClosed L.i (source L V)

/-- The fixed scheme presentation of `AmbientChart.closed`. -/
@[expose]
def closedRepresentation : ofOver (closedScheme L V) ≅ closed L V :=
  SchemeFibre.presentation L.i (source L V)

/-- The base closed fibre uses the existing relative representability of `t`. -/
@[expose]
def baseClosedScheme : Over S := SchemeFibre.scheme t V.hom

@[expose]
def baseClosedImmersion : baseClosedScheme (t := t) V ⟶ V.left :=
  SchemeFibre.ι t V.hom

theorem baseClosedImmersion_isClosedImmersion :
    AlgebraicGeometry.IsClosedImmersion (baseClosedImmersion (t := t) V).left :=
  SchemeFibre.ι_isClosedImmersion t V.hom

@[expose]
def baseClosedRepresentation :
    ofOver (baseClosedScheme (t := t) V) ≅ pullback V.hom t :=
  SchemeFibre.presentation t V.hom

/-- The scheme arrow is induced by `L.isPullback` and the actual ambient base edge. -/
@[expose]
def closedSchemeComparison : closedScheme L V ⟶ baseClosedScheme (t := t) V :=
  SchemeFibre.map L.i (source L V) t f L.f' L.isPullback.w V.hom
    (base L V) (square L V).symm

@[reassoc]
theorem closedScheme_square :
    closedSchemeComparison L V ≫ baseClosedImmersion (t := t) V =
      closedImmersion L V ≫ base L V :=
  SchemeFibre.map_ι _ _ _ _ _ _ _ _ _

@[reassoc]
theorem closedSchemeComparison_toY :
    ofOverMap (closedSchemeComparison L V) ≫ SchemeFibre.toClosed t V.hom =
      closedSource L V ≫ f :=
  SchemeFibre.map_toClosed _ _ _ _ _ _ _ _ _

/-- Both presentations send the fixed scheme arrow to the original
`AmbientChart.closedComparison`; there is no isomorphism parameter. -/
theorem closedSchemeComparison_representation :
    ofOverMap (closedSchemeComparison L V) ≫ (baseClosedRepresentation (t := t) V).hom =
      (closedRepresentation L V).hom ≫ closedComparison L V := by
  apply pullback.hom_ext
  · change (ofOverMap (closedSchemeComparison L V) ≫
        (SchemeFibre.presentation t V.hom).hom) ≫ pullback.fst V.hom t = _
    rw [Category.assoc, SchemeFibre.presentation_fst,
      ← SmallEtaleGlueing.ofOverMap_comp]
    change ofOverMap (closedSchemeComparison L V ≫ baseClosedImmersion (t := t) V) = _
    rw [closedScheme_square, SmallEtaleGlueing.ofOverMap_comp]
    rw [Category.assoc, closedComparison_fst, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ ofOverMap (base L V))
      (SchemeFibre.presentation_fst L.i (source L V)).symm
  · change (ofOverMap (closedSchemeComparison L V) ≫
        (SchemeFibre.presentation t V.hom).hom) ≫ pullback.snd V.hom t = _
    rw [Category.assoc, SchemeFibre.presentation_snd, closedSchemeComparison_toY]
    rw [Category.assoc, closedComparison_snd, ← Category.assoc]
    exact congrArg (fun k ↦ k ≫ f)
      (SchemeFibre.presentation_snd L.i (source L V)).symm

/-- The fixed comparison and the two scheme closed immersions form a cartesian square. -/
theorem closedScheme_isPullback : IsPullback (closedSchemeComparison L V)
    (closedImmersion L V) (baseClosedImmersion (t := t) V) (base L V) := by
  apply IsPullback.of_map yoneda (closedScheme_square L V)
  suffices h : IsPullback (ofOverMap (closedSchemeComparison L V))
      (ofOverMap (closedImmersion L V)) (ofOverMap (baseClosedImmersion (t := t) V))
      (ofOverMap (base L V)) by
    exact h.map (forgetToPresheaf (S := S))
  apply IsPullback.of_right (h₁₂ := SchemeFibre.toClosed t V.hom) (h₂₂ := V.hom)
  · rw [closedSchemeComparison_toY]
    change IsPullback (closedSource L V ≫ f) (ofOverMap (closedImmersion L V))
      t (ofOverMap (base L V) ≫ V.hom)
    rw [← square L V]
    exact (SchemeFibre.isPullback L.i (source L V)).paste_horiz L.isPullback
  · simpa only [SmallEtaleGlueing.ofOverMap_comp] using
      congrArg ofOverMap (closedScheme_square L V)
  · exact SchemeFibre.isPullback t V.hom

/-- The closed chart remains étale over the original source. -/
theorem closedSource_etale : Etale (closedSource L V) := by
  letI : Etale (source L V) := etale_of_representedProperty _ (source_etale L V)
  exact MorphismProperty.of_isPullback (P := @Etale S)
    (SchemeFibre.isPullback L.i (source L V)).flip inferInstance

/-- The ambient arrow of the already defined simultaneous refinement. -/
@[expose]
def refinementAmbient {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) : refinementScheme L V a b ⟶ scheme L V :=
  pullback.fst (a ≫ base L V) b ≫ a

/-- The base edge comes from the actual `refinementChart`. -/
theorem refinement_square {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    ofOverMap (refinementBase L V a b) ≫ (ofOverMap b ≫ V.hom) =
      refinementSource L V a b ≫ L.f' := by
  have h := congrArg (fun k ↦ refinementChart L V a b ≫ k)
    (pullback.condition (f := L.f') (g := ofOverMap b ≫ V.hom))
  simpa only [← Category.assoc, refinementChart_source, refinementChart_base,
    refinementBase_eq, refinementSource] using h.symm

@[expose]
def refinementClosedScheme {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) : Over S :=
  SchemeFibre.scheme L.i (refinementSource L V a b)

@[expose]
def refinementClosedImmersion {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    refinementClosedScheme L V a b ⟶ refinementScheme L V a b :=
  SchemeFibre.ι L.i (refinementSource L V a b)

/-- Source refinement acts on the same specified closed fibre. -/
@[expose]
def refinementClosedToClosed {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) : refinementClosedScheme L V a b ⟶ closedScheme L V :=
  SchemeFibre.map L.i (refinementSource L V a b) L.i (𝟙 X) (𝟙 L.space)
    (by simp) (source L V) (refinementAmbient L V a b) (by
      simp only [refinementSource, refinementAmbient, Category.comp_id])

/-- Base refinement acts on the specified representing scheme for `t`. -/
@[expose]
def refinementBaseClosedToBaseClosed {B : Over S} (b : B ⟶ V.left) :
    SchemeFibre.scheme t (ofOverMap b ≫ V.hom) ⟶ baseClosedScheme (t := t) V :=
  SchemeFibre.map t (ofOverMap b ≫ V.hom) t (𝟙 Y) (𝟙 Y') (by simp)
    V.hom b (by simp)

/-- The comparison for the closed fibre of the actual `refinementChart`. -/
@[expose]
def refinementClosedComparison {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    refinementClosedScheme L V a b ⟶ SchemeFibre.scheme t (ofOverMap b ≫ V.hom) :=
  SchemeFibre.map L.i (refinementSource L V a b) t f L.f' L.isPullback.w
    (ofOverMap b ≫ V.hom) (refinementBase L V a b) (refinement_square L V a b)

/-- Both source and base refinements preserve the fixed scheme comparison arrow. -/
theorem refinementClosedComparison_comp {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    refinementClosedComparison L V a b ≫ refinementBaseClosedToBaseClosed (t := t) V b =
      refinementClosedToClosed L V a b ≫ closedSchemeComparison L V := by
  apply SchemeFibre.hom_ext t V.hom
  · simp only [SmallEtaleGlueing.ofOverMap_comp, Category.assoc,
      refinementClosedComparison, refinementBaseClosedToBaseClosed,
      refinementClosedToClosed, closedSchemeComparison,
      SchemeFibre.map_toClosed, SchemeFibre.map_toClosed_assoc,
      Category.comp_id, Category.id_comp]
  · simp only [Category.assoc, refinementClosedComparison,
      refinementBaseClosedToBaseClosed, refinementClosedToClosed, closedSchemeComparison,
      SchemeFibre.map_ι, SchemeFibre.map_ι_assoc]
    rw [refinementBase_eq]
    change SchemeFibre.ι L.i (refinementSource L V a b) ≫
        pullback.snd (a ≫ base L V) b ≫ b =
      SchemeFibre.ι L.i (refinementSource L V a b) ≫
        (pullback.fst (a ≫ base L V) b ≫ a) ≫ base L V
    simp only [Category.assoc]
    exact congrArg (fun k ↦ SchemeFibre.ι L.i (refinementSource L V a b) ≫ k)
      (pullback.condition (f := a ≫ base L V) (g := b)).symm

/-- Compatibility retains the actual refined atlas arrow into the ambient product. -/
theorem refinementClosedToClosed_chart {W : Over S} (a : W ⟶ scheme L V)
    {B : Over S} (b : B ⟶ V.left) :
    ofOverMap (refinementClosedToClosed L V a b) ≫
        ofOverMap (closedImmersion L V) ≫ chart L V =
      ofOverMap (refinementClosedImmersion L V a b) ≫
        refinementChart L V a b ≫ productRefinement L V b := by
  rw [refinementChart_comp]
  change ofOverMap (refinementClosedToClosed L V a b) ≫
      ofOverMap (closedImmersion L V) ≫ chart L V =
    ofOverMap (refinementClosedImmersion L V a b) ≫
      ofOverMap (refinementAmbient L V a b) ≫ chart L V
  rw [← Category.assoc, ← SmallEtaleGlueing.ofOverMap_comp]
  change ofOverMap (SchemeFibre.map _ _ _ _ _ _ _ _ _ ≫ SchemeFibre.ι _ _) ≫ _ = _
  rw [SchemeFibre.map_ι, SmallEtaleGlueing.ofOverMap_comp, Category.assoc]
  rfl

end AmbientChart

/-- Sections on an affine chart of the closed fibre lift through the actual
reduction map. The chart and the requested sections remain explicit. -/
theorem closedFibre_sections_lift (L : FlatLift t f)
    (U : spacesEtaleSite X) [IsAffine U.left] {α : Type*}
    (s : α → (spacesStructureSheaf X).obj.obj (Opposite.op U)) :
    ∃ s' : α → (Thickening.closedStructureSheaf L.i).obj.obj (Opposite.op U),
      ∀ a, (Thickening.closedStructureSheaf_structureMap L.i).hom.app
        (Opposite.op U) (s' a) = s a := by
  letI := isFirstOrderThickening L
  exact Thickening.closedStructureSheaf_structureMap_app_lifts L.i U s

/-- Pull back the actual kernel-ideal quotient comparison of the cartesian square.
The map is fixed by kernel inclusion and cokernel descent, not by selecting an iso. -/
def cartesianConormalMap (L : FlatLift t f) :
    pulledConormal t f ⟶ closedFibreConormal L :=
  (liftConormalIso L).inv ≫
    (Modules.pullbackCompIso L.i L.f').inv.app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject t) (Hom.idealSheaf t)) ≫
    (Modules.pullback L.i).map (@Hom.Conormal.idealQuotientMap _ _ _ _ _ _ _ _ _
      (isFirstOrderThickening L).toIsClosedImmersion inferInstance L.isPullback.toCommSq)

/-- Flatness makes the fixed cartesian ideal-quotient comparison invertible. -/
theorem cartesianConormalMap_isIso (L : FlatLift t f) :
    IsIso (cartesianConormalMap L) := by
  letI : Flat L.f' := L.flat
  letI : IsClosedImmersion L.i := (isFirstOrderThickening L).toIsClosedImmersion
  letI := Hom.Conormal.idealQuotientMap_isIso_of_isPullback_of_flat L.isPullback
  unfold cartesianConormalMap
  refine IsIso.comp_isIso' (liftConormalIso L).isIso_inv ?_
  refine IsIso.comp_isIso' ?_ ?_
  · exact ((Modules.pullbackCompIso L.i L.f').app
      (Modules.quotientByIdeal (Hom.idealSheafSubobject t) (Hom.idealSheaf t))).isIso_inv
  · exact Functor.map_isIso (Modules.pullback L.i)
      (Hom.Conormal.idealQuotientMap L.isPullback.toCommSq)

/-- The unique inverse of the specified cartesian comparison. Its only inverse
certificate is the named flat base-change theorem. -/
def cartesianConormalInv (L : FlatLift t f) :
    closedFibreConormal L ⟶ pulledConormal t f :=
  @CategoryTheory.inv _ _ _ _ (cartesianConormalMap L) (cartesianConormalMap_isIso L)

/-- Flatness and the cartesian square recover every source section. -/
theorem cartesianConormalMap_inv (L : FlatLift t f) :
    cartesianConormalMap L ≫ cartesianConormalInv L = 𝟙 _ := by
  letI := cartesianConormalMap_isIso L
  exact IsIso.hom_inv_id (cartesianConormalMap L)

/-- Flatness and the cartesian square recover every target section. -/
theorem cartesianConormalInv_map (L : FlatLift t f) :
    cartesianConormalInv L ≫ cartesianConormalMap L = 𝟙 _ := by
  letI := cartesianConormalMap_isIso L
  exact IsIso.inv_hom_id (cartesianConormalMap L)

/-- The section formula for an inverse is a consequence of the two categorical
identities. Keeping this argument abstract avoids unfolding geometric pullbacks. -/
private theorem inverse_val_app {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {F G : SheafOfModules.{u} R} (φ : F ⟶ G) (ψ : G ⟶ F)
    (hφ : φ ≫ ψ = 𝟙 F) (hψ : ψ ≫ φ = 𝟙 G)
    (U : Cᵒᵖ) (y : G.val.obj U) :
    ψ.val.app U y =
      @dite _ (∃ x, φ.val.app U x = y)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  classical
  have hleft (x : F.val.obj U) : ψ.val.app U (φ.val.app U x) = x := by
    exact congrArg (fun k : F ⟶ F ↦ k.val.app U x) hφ
  have hright : φ.val.app U (ψ.val.app U y) = y := by
    exact congrArg (fun k : G ⟶ G ↦ k.val.app U y) hψ
  have h : ∃ x, φ.val.app U x = y := ⟨_, hright⟩
  rw [dif_pos h]
  exact (congrArg (ψ.val.app U) h.choose_spec).symm.trans (hleft h.choose)

/-- The unique inverse agrees with the former section-fibre formula. The
formula characterizes the inverse; it is not used to construct its data. -/
@[simp] theorem cartesianConormalInv_app (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ) (y : (closedFibreConormal L).val.obj U) :
    (cartesianConormalInv L).val.app U y =
      @dite _ (∃ x, (cartesianConormalMap L).val.app U x = y)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) :=
  inverse_val_app (cartesianConormalMap L) (cartesianConormalInv L)
    (cartesianConormalMap_inv L) (cartesianConormalInv_map L) U y

/-- Both legs of the conormal identification are fixed by the actual cartesian comparison. -/
def cartesianConormalIso (L : FlatLift t f) :
    pulledConormal t f ≅ closedFibreConormal L where
  hom := cartesianConormalMap L
  inv := cartesianConormalInv L
  hom_inv_id := cartesianConormalMap_inv L
  inv_hom_id := cartesianConormalInv_map L

/-- The displayed construction has the specified component formula. -/
private theorem cartesianConormalIso_invEq (L : FlatLift t f) :
    (cartesianConormalIso L).inv = cartesianConormalInv L := rfl

/-- The inverse conormal isomorphism is the unique inverse comparison. -/
@[simp] theorem cartesianConormalIso_inv (L : FlatLift t f) :
    (cartesianConormalIso L).inv = cartesianConormalInv L := cartesianConormalIso_invEq L

/-- The displayed construction has the specified component formula. -/
private theorem cartesianConormalIso_homEq (L : FlatLift t f) :
    (cartesianConormalIso L).hom = cartesianConormalMap L := rfl

/-- The forward conormal isomorphism is the cartesian comparison map. -/
@[simp] theorem cartesianConormalIso_hom (L : FlatLift t f) :
    (cartesianConormalIso L).hom = cartesianConormalMap L := cartesianConormalIso_homEq L

end AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Hom.Deformation
open SheafOfModules.RingedSite
noncomputable section
namespace AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.CanonicalKernel
variable {S : Scheme.{u}} {Y Y' X : AlgebraicSpace S}
variable {t : Y ⟶ Y'} [IsFirstOrderThickening t] {f : X ⟶ Y} [Flat f]

private theorem functor_module_leftInverse_app {C D : Type*}
    [Category C] [Category D] {J : GrothendieckTopology D}
    {R : Sheaf J RingCat.{u}} (F : C ⥤ SheafOfModules.{u} R)
    {A B : C} (p : A ⟶ B) (q : B ⟶ A) (h : p ≫ q = 𝟙 A)
    (U : Dᵒᵖ) (x : (F.obj A).val.obj U) :
    (F.map q).val.app U ((F.map p).val.app U x) = x := by
  have hm : F.map p ≫ F.map q = 𝟙 (F.obj A) :=
    (F.map_comp p q).symm.trans ((congrArg F.map h).trans (F.map_id A))
  exact congrArg (fun k ↦ k.val.app U x) hm

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
/-- The first-order quotient inverse recovers the actual transported scheme
kernel element, before applying any ambient inclusion. -/
theorem schemeKernel_firstOrderQuotientInv {Z B : Over S} (i : Z ⟶ B)
    [AlgebraicGeometry.IsImmersion i.left]
    [IsFirstOrderThickening (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i))]
    (V : (TopologicalSpace.Opens (Hom.Conormal.schemeCoborder i).left)ᵒᵖ)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    ((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).map
      (firstOrderQuotientInv (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.app V
        (Hom.Conormal.schemeClosedIdealToQuotient i V x) =
      Hom.Conormal.schemeKernelSectionToRestricted i V x := by
  let j := ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)
  let π := Modules.quotientByIdeal.π (Hom.idealSheafSubobject j) (Hom.idealSheaf j)
  have hπ : π ≫ firstOrderQuotientInv j = 𝟙 _ := by
    simp [π, firstOrderQuotientInv, Modules.quotientByIdeal.π]
  exact functor_module_leftInverse_app
    (Modules.restrictToScheme (Hom.Conormal.schemeCoborder i))
    π (firstOrderQuotientInv j) hπ V
    (Hom.Conormal.schemeKernelSectionToRestricted i V x)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
/-- After the quotient inverse, the inclusion still gives the original Γ
kernel coordinate through the fixed scheme coefficient comparison. -/
theorem schemeKernel_firstOrderQuotientInv_inclusion {Z B : Over S} (i : Z ⟶ B)
    [AlgebraicGeometry.IsImmersion i.left]
    [IsFirstOrderThickening (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i))]
    (V : (TopologicalSpace.Opens (Hom.Conormal.schemeCoborder i).left)ᵒᵖ)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    ((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.app V
        (((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).map
          (firstOrderQuotientInv (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.app V
            (Hom.Conormal.schemeClosedIdealToQuotient i V x)) =
      (Modules.RestrictToScheme.unitMap (Hom.Conormal.schemeCoborder i)).val.app V
        (x : (Hom.Conormal.schemeCoborder i).left.sheaf.obj.obj V) := by
  rw [schemeKernel_firstOrderQuotientInv]
  exact Hom.Conormal.schemeKernelSectionToRestricted_inclusion i V x

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
/-- The same quotient inverse computes a whole finite family on one scheme
open. No nonemptiness assumption on the family is needed. -/
theorem schemeKernel_firstOrderQuotientInv_sum {Z B : Over S} (i : Z ⟶ B)
    [AlgebraicGeometry.IsImmersion i.left]
    [IsFirstOrderThickening (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i))]
    (V : (TopologicalSpace.Opens (Hom.Conormal.schemeCoborder i).left)ᵒᵖ)
    {α : Type*} (s : Finset α)
    (r : α → (Hom.Conormal.schemeCoborder i).left.sheaf.obj.obj V)
    (x : α → conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    ((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).map
      (firstOrderQuotientInv (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.app V
        (∑ j ∈ s, r j • Hom.Conormal.schemeClosedIdealToQuotient i V (x j)) =
      ∑ j ∈ s, r j • Hom.Conormal.schemeKernelSectionToRestricted i V (x j) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, schemeKernel_firstOrderQuotientInv]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
/-- Recovery of Γ kernel coordinates by the first-order quotient inverse
commutes with restriction of the scheme open. -/
theorem schemeKernel_firstOrderQuotientInv_naturality {Z B : Over S} (i : Z ⟶ B)
    [AlgebraicGeometry.IsImmersion i.left]
    [IsFirstOrderThickening (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i))]
    {V W : (TopologicalSpace.Opens (Hom.Conormal.schemeCoborder i).left)ᵒᵖ}
    (a : V ⟶ W)
    (x : conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      i.left.liftCoborder.toShHom) V) :
    ((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).map
      (firstOrderQuotientInv (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.app W
        (Hom.Conormal.schemeClosedIdealToQuotient i W
          ⟨((Hom.Conormal.schemeCoborder i).left.sheaf.obj.map a).hom x,
            conormalIdeal_le_comap _ a x.2⟩) =
      (((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).obj
        (Hom.idealSheaf (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.map a)
          (((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).map
            (firstOrderQuotientInv (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.app V
              (Hom.Conormal.schemeClosedIdealToQuotient i V x)) := by
  rw [schemeKernel_firstOrderQuotientInv, schemeKernel_firstOrderQuotientInv]
  exact Hom.Conormal.schemeKernelSectionToRestricted_naturality i a x

/-- Finite additivity for a categorical group map, without unfolding its data. -/
private theorem group_hom_sum {A B : AddCommGrpCat.{u}} (φ : A ⟶ B)
    {α : Type*} (s : Finset α) (x : α → A) :
    (∑ j ∈ s, φ (x j)) = φ (∑ j ∈ s, x j) :=
  (map_sum φ.hom x s).symm

private theorem module_component_zero {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} R) (U : Cᵒᵖ) (B : AddCommGrpCat.{u})
    (ι : ((SheafOfModules.toSheaf R).obj M).obj.obj U ⟶ B) :
    ι (0 : M.val.obj U) = 0 := map_zero ι.hom

private theorem module_component_add {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} R) (U : Cᵒᵖ) (B : AddCommGrpCat.{u})
    (ι : ((SheafOfModules.toSheaf R).obj M).obj.obj U ⟶ B)
    (x y : M.val.obj U) : ι ((x + y : M.val.obj U)) = ι x + ι y := map_add ι.hom x y

private theorem module_comp_hom_apply {R : Type*} [Ring R]
    {M N P : ModuleCat.{u} R} (a : M ⟶ N) (b : N ⟶ P) (m : M) :
    b (a m) = (b.hom.comp a.hom) m := rfl

private theorem linear_combination_image {R M N B : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup B] (φ : M →ₗ[R] N) (ι : N →+ B)
    {α : Type*} (s : Finset α) (a : α → R) (m : α → M) (p : M) (v : α → B)
    (hp : p = ∑ j ∈ s, a j • m j)
    (hv : ∀ j ∈ s, v j = ι (a j • φ (m j))) :
    ι (φ p) = ∑ j ∈ s, v j := by
  rw [hp, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [φ.map_smul]
  exact (hv j hj).symm

private theorem module_restrict_combination {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} R) (N : SheafOfModules.{u} R')
    (η : ∀ U, N.val.obj U → M.val.obj U)
    (hη : ∀ {U V} (g : U ⟶ V) (n : N.val.obj U),
      η V (N.val.map g n) = M.val.map g (η U n))
    {U V W : Cᵒᵖ} (g : U ⟶ V) (h : V ⟶ W) {α : Type*}
    (s : Finset α) (a : α → R.obj.obj V) (n : α → N.val.obj V)
    (p : M.val.obj U) (hp : M.val.map g p = ∑ j ∈ s, a j • η V (n j)) :
    M.val.map (g ≫ h) p =
      ∑ j ∈ s, R.obj.map h (a j) • η W (N.val.map h (n j)) := by
  rw [PresheafOfModules.map_comp_apply, hp, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [PresheafOfModules.map_smul, ← hη]
  rfl

private theorem module_image_restrict {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} R) {F H : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    (κ : F ⟶ H) (ι : ((SheafOfModules.toSheaf R).obj M).obj ⟶ H)
    {U V : Cᵒᵖ} (g : U ⟶ V) (z : F.obj U) (p : M.val.obj U)
    (hp : ι.app U p = κ.app U z) :
    κ.app V (F.map g z) = ι.app V (M.val.map g p) := by
  calc
    _ = H.map g (κ.app U z) := CategoryTheory.NatTrans.naturality_apply κ g z
    _ = H.map g (ι.app U p) := congrArg (H.map g) hp.symm
    _ = _ := (CategoryTheory.NatTrans.naturality_apply ι g p).symm


/-- Finite combinations preserve a specified right annihilator. -/
private theorem ring_sum_mul_mul_eq_zero {R : Type*} [Ring R] {α : Type*}
    (s : Finset α) (a b : α → R) (c : R) (h : ∀ j ∈ s, b j * c = 0) :
    (∑ j ∈ s, a j * b j) * c = 0 := by
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j hj
  rw [mul_assoc, h j hj, mul_zero]

/-- The additive reduction map of the closed structure sheaf. -/
abbrev projection (L : FlatLift t f) :=
  (forgetSpacesRing X).map (closedStructureSheaf_structureMap L.i)

/-- The restriction of the additive reduction kernel to the small étale site. -/
abbrev restrictedKernel (L : FlatLift t f) :=
  (EtaleAdditive.restriction X).obj (kernel (projection L))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The actual kernel sections, identified with the ordinary additive kernel
of the displayed reduction component. Evaluation preserves kernels; no
geometric comparison inverse or section-surjectivity hypothesis is used. -/
def kernelSectionsIso (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ) :
    (restrictedKernel L).obj.obj U ≅ AddCommGrpCat.of
      (((projection L).hom.app ((smallEtaleToSpaces X).op.obj U)).hom.ker) :=
  PreservesKernel.iso
      (sheafToPresheaf (spacesEtaleTopology X) AddCommGrpCat.{u} ⋙
        (CategoryTheory.evaluation (spacesEtaleSite X)ᵒᵖ AddCommGrpCat.{u}).obj
          ((smallEtaleToSpaces X).op.obj U)) (projection L) ≪≫
    AddCommGrpCat.kernelIsoKer
      ((projection L).hom.app ((smallEtaleToSpaces X).op.obj U))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- This kernel-section comparison retains the actual ambient section. -/
@[simp] theorem kernelSectionsIso_hom_coe (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ) (z : (restrictedKernel L).obj.obj U) :
    ((kernelSectionsIso L U).hom z).val =
      (((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app U) z := by
  let F := sheafToPresheaf (spacesEtaleTopology X) AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation (spacesEtaleSite X)ᵒᵖ AddCommGrpCat.{u}).obj
      ((smallEtaleToSpaces X).op.obj U)
  change kernel.ι (F.map (projection L))
    ((PreservesKernel.iso F (projection L)).hom z) = F.map (kernel.ι (projection L)) z
  rw [PreservesKernel.iso_hom]
  exact congrArg (fun k ↦ k z) (kernelComparison_comp_ι (projection L) F)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Put a literal ambient section with zero reduction into the categorical
kernel, using only evaluation's kernel comparison and the ordinary group kernel. -/
def reductionKernelSection (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (z : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (hz : (closedStructureSheaf_structureMap L.i).hom.app
      ((smallEtaleToSpaces X).op.obj U) z = 0) :
    (restrictedKernel L).obj.obj U :=
  (kernelSectionsIso L U).inv ⟨z, hz⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The actual kernel inclusion recovers the specified zero-reduction section. -/
@[simp] theorem reductionKernelSection_inclusion (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ)
    (z : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (hz : (closedStructureSheaf_structureMap L.i).hom.app
      ((smallEtaleToSpaces X).op.obj U) z = 0) :
    (((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app U)
      (reductionKernelSection L U z hz) = z := by
  exact (kernelSectionsIso_hom_coe L U _).symm.trans
    (congrArg Subtype.val (ConcreteCategory.congr_hom
      (kernelSectionsIso L U).inv_hom_id ⟨z, hz⟩))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Restricting a literal kernel section and then including it is ordinary
restriction of its specified ambient value. -/
theorem reductionKernelSection_restrict_inclusion (L : FlatLift t f)
    {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V)
    (z : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (hz : (closedStructureSheaf_structureMap L.i).hom.app
      ((smallEtaleToSpaces X).op.obj U) z = 0) :
    (((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app V)
      ((restrictedKernel L).obj.map g (reductionKernelSection L U z hz)) =
        (((EtaleAdditive.restriction X).obj
          ((forgetSpacesRing X).obj (closedStructureSheaf L.i))).obj.map g) z := by
  simpa only [reductionKernelSection_inclusion] using
    (CategoryTheory.NatTrans.naturality_apply
      ((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom g
      (reductionKernelSection L U z hz))

/-- The actual first-order ideal inclusion, after the cartesian conormal comparison. -/
def inclusion (L : FlatLift t f) :
    (SheafOfModules.toSheaf (structureSheaf X)).obj (pulledConormal t f) ⟶
      (EtaleAdditive.restriction X).obj ((forgetSpacesRing X).obj (closedStructureSheaf L.i)) :=
  (SheafOfModules.toSheaf (structureSheaf X)).map
      (cartesianConormalMap L ≫ (@pullbackQuotientToConormal _ _ _ L.i
        (isFirstOrderThickening L).toIsClosedImmersion)) ≫ (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L))

set_option maxRecDepth 4096 in
/-- Evaluation of the fixed inclusion uses exactly the cartesian conormal map
and the coborder quotient comparison. -/
private theorem inclusion_app_eq (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (m : (pulledConormal t f).val.obj U) :
    (inclusion L).hom.app U m =
      (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app U
        ((@pullbackQuotientToConormal _ _ _ L.i
          (isFirstOrderThickening L).toIsClosedImmersion).val.app U
            ((cartesianConormalMap L).val.app U m)) := rfl

set_option maxRecDepth 4096 in
/-- Evaluation of the fixed inclusion uses exactly the cartesian conormal map
and the coborder quotient comparison. -/
theorem inclusion_app (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (m : (pulledConormal t f).val.obj U) :
    (inclusion L).hom.app U m =
      (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app U
        ((@pullbackQuotientToConormal _ _ _ L.i
          (isFirstOrderThickening L).toIsClosedImmersion).val.app U
            ((cartesianConormalMap L).val.app U m)) := inclusion_app_eq L U m

set_option maxRecDepth 4096 in
/-- The flat cartesian inclusion uses the same fixed inverse-image transport
of the ambient first-order ideal inclusion as the closed-fibre conormal. -/
theorem inclusion_app_transport (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (m : (pulledConormal t f).val.obj U) :
    letI := isFirstOrderThickening L
    (inclusion L).hom.app U m =
      (restrictInverseImageIso L.i).inv.hom.app U
        (((EtaleAdditive.inverseImage L.i).map
          ((SheafOfModules.toSheaf (structureSheaf L.space)).map
            (firstOrderIdealIncl L.i) ≫ (unitToForgetAddIso L.space).hom)).hom.app U
              ((conormalToInverseImageQuotient L.i).hom.app U
                ((pullbackQuotientToConormal L.i).val.app U
                  ((cartesianConormalMap L).val.app U m)))) := by
  letI := isFirstOrderThickening L
  rw [inclusion_app, conormalInclusion_app_transport]

set_option maxRecDepth 4096 in
/-- The fixed cartesian inclusion computes ambient multiplication by the
reduced scalar acting on its actual conormal image. -/
theorem inclusion_app_mul (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : (pulledConormal t f).val.obj U) :
    letI := isFirstOrderThickening L
    @Mul.mul ((closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
      inferInstance r ((inclusion L).hom.app U m) =
      (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app U
        (@SMul.smul ((structureSheaf X).obj.obj U) ((Hom.conormalSheaf L.i).val.obj U)
          inferInstance
          (((closedStructureSheaf_structureMap L.i).hom.app ((smallEtaleToSpaces X).op.obj U) ≫
            ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
              (structureSheaf X)).hom.app U) r)
          ((@pullbackQuotientToConormal _ _ _ L.i
            (isFirstOrderThickening L).toIsClosedImmersion).val.app U
              ((cartesianConormalMap L).val.app U m))) := by
  letI := isFirstOrderThickening L
  simp only [inclusion_app, conormalInclusion_app_mul]

set_option maxRecDepth 4096 in
/-- Products of sections in the fixed cartesian ideal vanish. -/
theorem inclusion_app_mul_eq_zero (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (m n : (pulledConormal t f).val.obj U) :
    @Mul.mul ((closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U)) inferInstance
      ((inclusion L).hom.app U m) ((inclusion L).hom.app U n) =
      (0 : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U)) := by
  letI := isFirstOrderThickening L
  simp only [inclusion_app, conormalInclusion_app_mul_eq_zero]

/-- The actual reduction to the structure ring on the small étale chart. -/
abbrev reduction (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ) :=
  (closedStructureSheaf_structureMap L.i).hom.app ((smallEtaleToSpaces X).op.obj U) ≫
    ((EtaleRingedTopos.ringExtensionRestrictionIso X).hom.app
      (structureSheaf X)).hom.app U

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Simultaneous coefficient lifting is used only after the source chart is
affine. The conclusion concerns the actual reduction, including the fixed
spaces/small-site comparison. -/
theorem reduction_lifts (L : FlatLift t f) (U : smallEtaleSite X)
    [AlgebraicGeometry.IsAffine U.left.left] {α : Type*}
    (a : α → (structureSheaf X).obj.obj (Opposite.op U)) :
    ∃ r : α → (closedStructureSheaf L.i).obj.obj
        ((smallEtaleToSpaces X).op.obj (Opposite.op U)),
      ∀ j, reduction L (Opposite.op U) (r j) = a j := by
  let e := (EtaleRingedTopos.ringExtensionRestrictionIso X).app (structureSheaf X)
  letI : IsAffine ((smallEtaleToSpaces X).obj U).left :=
    instIsAffine_ofOver U.left
  obtain ⟨r, hr⟩ := closedFibre_sections_lift L ((smallEtaleToSpaces X).obj U)
    (fun j ↦ e.inv.hom.app (Opposite.op U) (a j))
  refine ⟨r, fun j ↦ ?_⟩
  change e.hom.hom.app (Opposite.op U)
    ((closedStructureSheaf_structureMap L.i).hom.app
      ((smallEtaleToSpaces X).op.obj (Opposite.op U)) (r j)) = a j
  exact (congrArg (fun x ↦ e.hom.hom.app (Opposite.op U) x) (hr j)).trans
    (congrArg (fun k ↦ k.hom.app (Opposite.op U) (a j)) e.inv_hom_id)


/-- Actual ambient multiplication, viewed in its fixed additive sheaf. Pinning
the additive carrier keeps finite sums in this sheaf's original group structure. -/
def ambientProduct (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : (pulledConormal t f).val.obj U) :
    ((EtaleAdditive.restriction X).obj
      ((forgetSpacesRing X).obj (closedStructureSheaf L.i))).obj.obj U :=
  @Mul.mul ((closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    inferInstance r ((inclusion L).hom.app U m)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Ambient multiplication is the inclusion of the reduced scalar action on
the pulled conormal. Both intervening conormal maps are module morphisms. -/
theorem ambientProduct_eq_inclusion_smul (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : (pulledConormal t f).val.obj U) :
    ambientProduct L U r m =
      (inclusion L).hom.app U (reduction L U r • m) := by
  letI := isFirstOrderThickening L
  rw [ambientProduct, inclusion_app_mul, inclusion_app]
  congr 1
  exact (((@pullbackQuotientToConormal _ _ _ L.i
      (isFirstOrderThickening L).toIsClosedImmersion).val.app U).hom.map_smul
        (reduction L U r) _).symm.trans
    (congrArg ((@pullbackQuotientToConormal _ _ _ L.i
      (isFirstOrderThickening L).toIsClosedImmersion).val.app U)
        (((cartesianConormalMap L).val.app U).hom.map_smul (reduction L U r) m).symm)


/-- The existing reduced scalar formula in the actual closed-fibre conormal,
viewed in its fixed additive sheaf. -/
def conormalAction (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (r : (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : (pulledConormal t f).val.obj U) :
    letI := isFirstOrderThickening L
    (differenceCoefficient L.i).obj.obj U :=
  letI := isFirstOrderThickening L
  @SMul.smul ((structureSheaf X).obj.obj U) ((Hom.conormalSheaf L.i).val.obj U)
    inferInstance (reduction L U r)
    ((@pullbackQuotientToConormal _ _ _ L.i
      (isFirstOrderThickening L).toIsClosedImmersion).val.app U
        ((cartesianConormalMap L).val.app U m))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The existing multiplication formula computes finite sums directly in the
actual conormal of the closed fibre. This does not use the additional
pulled-conormal scalar-compatibility obligation. -/
theorem inclusion_app_sum_mul_conormal (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ) {α : Type*} (s : Finset α)
    (r : α → (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : α → (pulledConormal t f).val.obj U) :
    (∑ j ∈ s, ambientProduct L U (r j) (m j)) =
      (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app U
        (∑ j ∈ s, conormalAction L U (r j) (m j)) := by
  letI := isFirstOrderThickening L
  calc
    _ = ∑ j ∈ s, (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app U
      (conormalAction L U (r j) (m j)) :=
      Finset.sum_congr rfl (fun j _ ↦ inclusion_app_mul L U (r j) (m j))
    _ = _ := group_hom_sum
      ((@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app U) s _

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- A finite expression in the pulled conormal becomes an actual ambient
ideal expression whenever its coefficients have the displayed reductions.
The calculation uses the actual inclusion and native additive section maps. -/
theorem inclusion_app_eq_sum_of_reduction (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    {α : Type*} (s : Finset α)
    (r : α → (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (a : α → (structureSheaf X).obj.obj U)
    (m : α → (pulledConormal t f).val.obj U)
    (p : (pulledConormal t f).val.obj U)
    (hr : ∀ j ∈ s, reduction L U (r j) = a j)
    (hp : p = ∑ j ∈ s, a j • m j) :
    (inclusion L).hom.app U p = ∑ j ∈ s, ambientProduct L U (r j) (m j) := by
  letI := isFirstOrderThickening L
  let φ := ((@pullbackQuotientToConormal _ _ _ L.i
    (isFirstOrderThickening L).toIsClosedImmersion).val.app U).hom.comp
      ((cartesianConormalMap L).val.app U).hom
  let B := ((EtaleAdditive.restriction X).obj
    ((forgetSpacesRing X).obj (closedStructureSheaf L.i))).obj.obj U
  let κ := (conormalInclusion L.i).hom.app U
  let ι : (Hom.conormalSheaf L.i).val.obj U →+ B :=
    { toFun := fun x ↦ κ x
      map_zero' := module_component_zero (Hom.conormalSheaf L.i) U B κ
      map_add' := module_component_add (Hom.conormalSheaf L.i) U B κ }
  have hinc (q : (pulledConormal t f).val.obj U) :
      (inclusion L).hom.app U q = ι (φ q) := by
    exact (inclusion_app L U q).trans
      (congrArg (fun x ↦ κ x)
        (module_comp_hom_apply ((cartesianConormalMap L).val.app U)
          ((@pullbackQuotientToConormal _ _ _ L.i
            (isFirstOrderThickening L).toIsClosedImmersion).val.app U) q))
  apply (hinc p).trans
  apply linear_combination_image φ ι s a m p (fun j ↦ ambientProduct L U (r j) (m j)) hp
  intro j hj
  calc
    ambientProduct L U (r j) (m j) =
        (inclusion L).hom.app U (reduction L U (r j) • m j) :=
      ambientProduct_eq_inclusion_smul L U (r j) (m j)
    _ = ι (φ (reduction L U (r j) • m j)) := hinc _
    _ = ι (reduction L U (r j) • φ (m j)) :=
      congrArg ι (φ.map_smul _ _)
    _ = ι (a j • φ (m j)) :=
      congrArg (fun b ↦ ι (b • φ (m j))) (hr j hj)


set_option maxRecDepth 4096 in
/-- A finite ambient linear combination of actual ideal sections annihilates
another ideal section, by the existing square-zero multiplication interface. -/
theorem inclusion_app_sum_mul_mul_eq_zero (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ) {α : Type*} (s : Finset α)
    (r : α → (closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
    (m : α → (pulledConormal t f).val.obj U) (n : (pulledConormal t f).val.obj U) :
    @Mul.mul ((closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
      inferInstance
      (∑ j ∈ s, @Mul.mul
        ((closedStructureSheaf L.i).obj.obj ((smallEtaleToSpaces X).op.obj U))
        inferInstance (r j) ((inclusion L).hom.app U (m j)))
      ((inclusion L).hom.app U n) = 0 := by
  exact ring_sum_mul_mul_eq_zero s r (fun j ↦ (inclusion L).hom.app U (m j))
    ((inclusion L).hom.app U n) (fun j _ ↦ inclusion_app_mul_eq_zero L U (m j) n)

/-- The inverse image of the base ideal quotient, before extending scalars.
Its sections are not sections on an arbitrarily chosen base chart. -/
abbrev baseConormalInverseImage :=
  ((ringedToposHom (f ≫ t)).toTopos.moduleInverseImage (structureSheaf Y')).obj
    (Modules.quotientByIdeal (Hom.idealSheafSubobject t) (Hom.idealSheaf t))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The canonical generator `m ↦ 1 ⊗ m` of the pulled base conormal.
This uses the fixed scalar-extension unit, with no inverse or selected preimage. -/
def baseGenerator (U : (smallEtaleSite X)ᵒᵖ)
    (m : (baseConormalInverseImage (t := t) (f := f)).val.obj U) :
    (pulledConormal t f).val.obj U :=
  ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
    (ringedToposHom (f ≫ t)).structureMap).unit.app
      (baseConormalInverseImage (t := t) (f := f))).val.app U m

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [Flat f] in
/-- The fixed scalar-extension generators commute with chart restriction. -/
theorem baseGenerator_restrict {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V)
    (m : (baseConormalInverseImage (t := t) (f := f)).val.obj U) :
    baseGenerator V ((baseConormalInverseImage (t := t) (f := f)).val.map g m) =
      (pulledConormal t f).val.map g (baseGenerator U m) :=
  PresheafOfModules.naturality_apply
    ((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
      (ringedToposHom (f ≫ t)).structureMap).unit.app
        (baseConormalInverseImage (t := t) (f := f))).val g m

/-- The actual base-ideal section in `(f ≫ t)⁻¹ 𝒪_{Y'}` associated to an
inverse-image quotient section. The quotient is sent to the ideal using the
explicit first-order cokernel descent, then to the ambient structure sheaf. -/
def baseIdealImage (U : (smallEtaleSite X)ᵒᵖ)
    (m : (baseConormalInverseImage (t := t) (f := f)).val.obj U) :
    (inverseImageBaseSheaf (f ≫ t)).obj.obj ((smallEtaleToSpaces X).op.obj U) :=
  (moduleInverseImageToRestrictedRing (f ≫ t)
    (Modules.quotientByIdeal (Hom.idealSheafSubobject t) (Hom.idealSheaf t))
    (firstOrderQuotientInv t ≫ Hom.idealSheafι t)).hom.app U m


set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The cartesian coefficient rule for a scalar-extension base generator.
The first component records the fixed quotient/conormal transport and the second
records its ambient closed-algebra value. -/
theorem cartesianBaseGenerator_coefficient_rule (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ)
    (m : (baseConormalInverseImage (t := t) (f := f)).val.obj U) :
    letI := isFirstOrderThickening L
    ∃ x : (((ringedToposHom L.i).toTopos.moduleInverseImage
        (structureSheaf L.space)).obj
      (Modules.quotientByIdeal (Hom.idealSheafSubobject L.i) (Hom.idealSheaf L.i))).val.obj U,
      (pullbackQuotientToConormal L.i).val.app U
          ((cartesianConormalMap L).val.app U (baseGenerator U m)) =
        (pullbackQuotientToConormal L.i).val.app U
          (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
            (ringedToposHom L.i).structureMap).unit.app
              (((ringedToposHom L.i).toTopos.moduleInverseImage
                (structureSheaf L.space)).obj
                (Modules.quotientByIdeal (Hom.idealSheafSubobject L.i)
                  (Hom.idealSheaf L.i)))).val.app U x) ∧
      (closedAlgebraMap L.i (f ≫ t) L.f' L.isPullback.w.symm).hom.app
          ((smallEtaleToSpaces X).op.obj U) (baseIdealImage U m) =
        (restrictInverseImageIso L.i).inv.hom.app U
          (((EtaleAdditive.inverseImage L.i).map
            ((SheafOfModules.toSheaf (structureSheaf L.space)).map
              (firstOrderIdealIncl L.i) ≫ (unitToForgetAddIso L.space).hom)).hom.app U
            ((conormalToInverseImageQuotient L.i).hom.app U
              ((pullbackQuotientToConormal L.i).val.app U
                (((SheafOfModules.ChangeOfRings.extendRestrictAdjunction
                  (ringedToposHom L.i).structureMap).unit.app
                    (((ringedToposHom L.i).toTopos.moduleInverseImage
                      (structureSheaf L.space)).obj
                      (Modules.quotientByIdeal (Hom.idealSheafSubobject L.i)
                        (Hom.idealSheaf L.i)))).val.app U x)))) := by
  letI := isFirstOrderThickening L
  sorry

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The generator used by `section_locally_sum` has the actual base-algebra
image as its ambient value. This is a property of the fixed cartesian map,
not a compatibility hypothesis on the caller or a chosen isomorphism. -/
theorem baseGenerator_closedAlgebraMap (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ)
    (m : (baseConormalInverseImage (t := t) (f := f)).val.obj U) :
    (inclusion L).hom.app U (baseGenerator U m) =
      (closedAlgebraMap L.i (f ≫ t) L.f' L.isPullback.w.symm).hom.app
        ((smallEtaleToSpaces X).op.obj U) (baseIdealImage U m) := by
  letI := isFirstOrderThickening L
  obtain ⟨x, hx, hvalue⟩ := cartesianBaseGenerator_coefficient_rule L U m
  rw [inclusion_app_transport, hx, hvalue]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- Restriction of the fixed inverse-image ideal section is ordinary restriction
in the same ambient base structure sheaf. -/
theorem baseIdealImage_restrict {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V)
    (m : (baseConormalInverseImage (t := t) (f := f)).val.obj U) :
    baseIdealImage (t := t) (f := f) V ((baseConormalInverseImage (t := t) (f := f)).val.map g m) =
      (inverseImageBaseSheaf (f ≫ t)).obj.map ((smallEtaleToSpaces X).op.map g)
        (baseIdealImage (t := t) (f := f) U m) := by
  have hn := (moduleInverseImageToRestrictedRing (f ≫ t)
    (Modules.quotientByIdeal (Hom.idealSheafSubobject t) (Hom.idealSheaf t))
    (firstOrderQuotientInv t ≫ Hom.idealSheafι t)).hom.naturality g
  exact congrArg (fun k ↦ k m) hn

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Before passing to the closed fibre, quotient generators under the fixed
cartesian comparison are literally the pulled-back ideal sections. This uses
the quotient-generator computation and the explicit first-order quotient inverse. -/
theorem cartesianIdealQuotient_generator (L : FlatLift t f)
    (U : (smallEtaleSite L.space)ᵒᵖ)
    (s : ((Modules.pullback L.f').obj (Hom.idealSheaf t)).val.obj U) :
    letI := isFirstOrderThickening L
    (firstOrderQuotientInv L.i).val.app U
      ((Hom.Conormal.idealQuotientMap L.isPullback.toCommSq).val.app U
        (((Modules.pullback L.f').map
          (Modules.quotientByIdeal.π (Hom.idealSheafSubobject t)
            (Hom.idealSheaf t))).val.app U s)) =
      (Hom.Conormal.pulledIdealToIdeal L.isPullback.toCommSq).val.app U s := by
  letI := isFirstOrderThickening L
  rw [Hom.Conormal.idealQuotientMap_generator]
  have hπ : Modules.quotientByIdeal.π (Hom.idealSheafSubobject L.i)
      (Hom.idealSheaf L.i) ≫ firstOrderQuotientInv L.i = 𝟙 _ := by
    simp [firstOrderQuotientInv, Modules.quotientByIdeal.π]
  exact congrArg (fun k ↦ k.val.app U
    ((Hom.Conormal.pulledIdealToIdeal L.isPullback.toCommSq).val.app U s)) hπ

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The ambient cartesian quotient comparison, followed by the first-order
ideal inclusion, is the actual pulled base-ideal inclusion. -/
theorem cartesianIdealQuotient_inclusion (L : FlatLift t f) :
    letI := isFirstOrderThickening L
    Hom.Conormal.idealQuotientMap L.isPullback.toCommSq ≫ firstOrderIdealIncl L.i =
      (Modules.pullback L.f').map (firstOrderQuotientInv t) ≫
        IdealSubobject.pullbackMap (Hom.idealSheafSubobject t) L.f' := by
  letI := isFirstOrderThickening L
  let π := Modules.quotientByIdeal.π (Hom.idealSheafSubobject t) (Hom.idealSheaf t)
  let P := Modules.pullback L.f'
  have hπt : P.map (firstOrderQuotientInv t) ≫ P.map π = 𝟙 _ := by
    rw [← Functor.map_comp]
    simp [π, Modules.quotientByIdeal.π]
  have hπi : Modules.quotientByIdeal.π (Hom.idealSheafSubobject L.i)
      (Hom.idealSheaf L.i) ≫ firstOrderIdealIncl L.i = Hom.idealSheafι L.i := by
    simp [firstOrderIdealIncl, Modules.quotientByIdeal.π, ← Category.assoc]
  calc
    _ = ((P.map (firstOrderQuotientInv t) ≫ P.map π) ≫
        Hom.Conormal.idealQuotientMap L.isPullback.toCommSq) ≫ firstOrderIdealIncl L.i := by
      rw [hπt, Category.id_comp]
    _ = P.map (firstOrderQuotientInv t) ≫
        ((Hom.Conormal.pulledIdealToIdeal L.isPullback.toCommSq ≫
          Modules.quotientByIdeal.π (Hom.idealSheafSubobject L.i) (Hom.idealSheaf L.i)) ≫
            firstOrderIdealIncl L.i) := by
      rw [Category.assoc, Category.assoc, ← Category.assoc (P.map π),
        Hom.Conormal.π_comp_idealQuotientMap]
    _ = _ := by
      rw [Category.assoc (Hom.Conormal.pulledIdealToIdeal _) _ _, hπi,
        Hom.Conormal.pulledIdealToIdeal_comp_inclusion]


abbrev baseIdealQuotient := Modules.quotientByIdeal (Hom.idealSheafSubobject t) (Hom.idealSheaf t)
abbrev baseIdealQuotientType :=
  (Sheaf.InternalModule.ToInternal.underlying (structureSheaf Y')).obj (baseIdealQuotient (t := t))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- A section on a specified base atlas chart, transported by the actual Kan
and sheafification units and the fixed module inverse-image forget comparison. -/
def baseChartSection (U : smallEtaleSite X)
    (a : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj (baseIdealQuotientType (t := t))).obj.obj
      a.left) :
    (baseConormalInverseImage (t := t) (f := f)).val.obj (Opposite.op U) :=
  (((ringedToposHom (f ≫ t)).toTopos.moduleInverseImageForgetIso
    (structureSheaf Y')).inv.app (baseIdealQuotient (t := t))).hom.app (Opposite.op U)
      (EtaleTopos.inverseImageRepresentative (f ≫ t) (baseIdealQuotientType (t := t)) a q)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
theorem baseChartSection_forget (U : smallEtaleSite X)
    (a : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj (baseIdealQuotientType (t := t))).obj.obj
      a.left) :
    (((ringedToposHom (f ≫ t)).toTopos.moduleInverseImageForgetIso
      (structureSheaf Y')).hom.app (baseIdealQuotient (t := t))).hom.app (Opposite.op U)
        (baseChartSection U a q) =
      EtaleTopos.inverseImageRepresentative (f ≫ t) (baseIdealQuotientType (t := t)) a q := by
  let e := ((ringedToposHom (f ≫ t)).toTopos.moduleInverseImageForgetIso
    (structureSheaf Y')).app (baseIdealQuotient (t := t))
  exact congrArg (fun k ↦ k.hom.app (Opposite.op U)
    (EtaleTopos.inverseImageRepresentative (f ≫ t) (baseIdealQuotientType (t := t)) a q))
      e.inv_hom_id

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
/-- A finite inverse-image family has one common base-chart representative
on a specified covering sieve, including the empty family. -/
theorem baseConormal_locally_chartSections (U : smallEtaleSite X) {n : ℕ}
    (m : Fin n → (baseConormalInverseImage (t := t) (f := f)).val.obj
      (Opposite.op U)) :
    ∃ T : Sieve U, T ∈ smallEtaleTopology X U ∧
      ∀ {V : smallEtaleSite X} (g : V ⟶ U), T g →
        ∃ (a : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
          (Opposite.op ((smallEtaleToSpaces X).obj V)))
          (q : Fin n → ((EtaleTopos.smallEquivalence Y').functor.obj
            (baseIdealQuotientType (t := t))).obj.obj a.left),
          ∀ j, (baseConormalInverseImage (t := t) (f := f)).val.map g.op (m j) =
            baseChartSection V a (q j) := by
  let e := ((ringedToposHom (f ≫ t)).toTopos.moduleInverseImageForgetIso
    (structureSheaf Y')).app (baseIdealQuotient (t := t))
  let F := baseIdealQuotientType (t := t)
  let ms : Fin n → ((EtaleTopos.inverseImage (f ≫ t)).obj F).obj.obj
      (Opposite.op U) := fun j ↦ e.hom.hom.app (Opposite.op U) (m j)
  let T := (EtaleTopos.commonKanRepresentativeSieve (f ≫ t)
    (fun _ : Fin n ↦ ((EtaleTopos.smallEquivalence Y').functor.obj F).obj)
    ((smallEtaleToSpaces X).obj U) ms).functorPullback (smallEtaleToSpaces X)
  refine ⟨T, EtaleTopos.inverseImage_commonRepresentatives_locally (f ≫ t)
    (fun _ : Fin n ↦ F) U ms, ?_⟩
  intro V g hg
  obtain ⟨a, q, hq⟩ := hg
  refine ⟨a, q, ?_⟩
  intro j
  have hn := CategoryTheory.NatTrans.naturality_apply e.hom.hom g.op (m j)
  change e.hom.hom.app (Opposite.op V)
    ((baseConormalInverseImage (t := t) (f := f)).val.map g.op (m j)) =
      ((EtaleTopos.inverseImage (f ≫ t)).obj F).obj.map g.op (ms j) at hn
  have hx : EtaleTopos.inverseImageRepresentative (f ≫ t) F a (q j) =
      ((EtaleTopos.inverseImage (f ≫ t)).obj F).obj.map g.op (ms j) := hq j
  have hi := congrArg (fun k ↦ k.hom.app (Opposite.op V)
    ((baseConormalInverseImage (t := t) (f := f)).val.map g.op (m j))) e.hom_inv_id
  exact hi.symm.trans (congrArg (e.inv.hom.app (Opposite.op V)) (hn.trans hx.symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
theorem baseChart_isAffine (B : SmallEtale.AtlasCharts.Site Y') :
    AlgebraicGeometry.IsAffine ((SmallEtale.AtlasCharts.inclusion Y').obj B).left.left := by
  let W := (equivSmallModel (AtlasInput.scheme Y').left.AffineEtale).inverse.obj B
  change AlgebraicGeometry.IsAffine (Scheme.Spec.obj W.left)
  infer_instance


set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [Flat f] in
/-- The fixed scalar-extension generators locally come from sections on one
common base atlas chart. Its scheme is affine by `baseChart_isAffine`. -/
theorem baseGenerator_locally_chartSections (U : smallEtaleSite X) {n : ℕ}
    (m : Fin n → (baseConormalInverseImage (t := t) (f := f)).val.obj
      (Opposite.op U)) :
    ∃ T : Sieve U, T ∈ smallEtaleTopology X U ∧
      ∀ {V : smallEtaleSite X} (g : V ⟶ U), T g →
        ∃ (a : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
          (Opposite.op ((smallEtaleToSpaces X).obj V)))
          (q : Fin n → ((EtaleTopos.smallEquivalence Y').functor.obj
            (baseIdealQuotientType (t := t))).obj.obj a.left),
          AlgebraicGeometry.IsAffine
            ((SmallEtale.AtlasCharts.inclusion Y').obj a.left.unop).left.left ∧
          ∀ j, (pulledConormal t f).val.map g.op (baseGenerator (Opposite.op U) (m j)) =
            baseGenerator (Opposite.op V) (baseChartSection V a (q j)) := by
  obtain ⟨T, hT, h⟩ := baseConormal_locally_chartSections U m
  refine ⟨T, hT, ?_⟩
  intro V g hg
  obtain ⟨a, q, hq⟩ := h g hg
  refine ⟨a, q, baseChart_isAffine a.left.unop, fun j ↦ ?_⟩
  exact (baseGenerator_restrict g.op (m j)).symm.trans
    (congrArg (baseGenerator (Opposite.op V)) (hq j))

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
theorem baseChartSection_restrict {U V : smallEtaleSite X} (g : V ⟶ U)
    (a : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj (baseIdealQuotientType (t := t))).obj.obj
      a.left) :
    (baseConormalInverseImage (t := t) (f := f)).val.map g.op (baseChartSection U a q) =
      baseChartSection V (CostructuredArrow.mk
        (Y := a.left) (a.hom ≫ ((smallEtaleToSpaces X).map g).op)) q := by
  let b := CostructuredArrow.mk
    (Y := a.left) (a.hom ≫ ((smallEtaleToSpaces X).map g).op)
  let F := baseIdealQuotientType (t := t)
  let e := ((ringedToposHom (f ≫ t)).toTopos.moduleInverseImageForgetIso
    (structureSheaf Y')).app (baseIdealQuotient (t := t))
  have hr := EtaleTopos.inverseImageRepresentative_refine (f ≫ t) F g a b
    (𝟙 a.left) (by
      exact (congrArg (fun k ↦ k ≫ b.hom)
        ((EtaleTopos.baseChange (f ≫ t)).op.map_id a.left)).trans
          (Category.id_comp b.hom))
  have hrq := ConcreteCategory.congr_hom hr q
  have hid : ((EtaleTopos.smallEquivalence Y').functor.obj F).obj.map
      (𝟙 a.left) q = q :=
    congrArg (fun k ↦ k q)
      (((EtaleTopos.smallEquivalence Y').functor.obj F).obj.map_id a.left)
  have hrq' := (congrArg (EtaleTopos.inverseImageRepresentative (f ≫ t) F b) hid).symm.trans hrq
  have hn := CategoryTheory.NatTrans.naturality_apply e.hom.hom g.op
    (baseChartSection U a q)
  change e.hom.hom.app (Opposite.op V)
    ((baseConormalInverseImage (t := t) (f := f)).val.map g.op (baseChartSection U a q)) =
      ((EtaleTopos.inverseImage (f ≫ t)).obj F).obj.map g.op
        (e.hom.hom.app (Opposite.op U) (baseChartSection U a q)) at hn
  have hf := hn.trans
    (congrArg (((EtaleTopos.inverseImage (f ≫ t)).obj F).obj.map g.op)
      (baseChartSection_forget U a q))
  have hforward := hf.trans hrq'.symm
  have hi := congrArg (fun k ↦ k.hom.app (Opposite.op V)
    ((baseConormalInverseImage (t := t) (f := f)).val.map g.op (baseChartSection U a q)))
      e.hom_inv_id
  exact hi.symm.trans
    (congrArg (e.inv.hom.app (Opposite.op V)) hforward)

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
theorem baseChartCoefficient_eq (B : SmallEtale.AtlasCharts.Site Y') :
    ((EtaleTopos.smallEquivalence Y').functor.obj (baseIdealQuotientType (t := t))).obj.obj
        (Opposite.op B) =
      ((baseIdealQuotient (t := t)).val.obj
        (Opposite.op ((SmallEtale.AtlasCharts.inclusion Y').obj B)) : Type u) := rfl


set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- The Γ coordinate of a base quotient coefficient is the inclusion of the
ideal section recovered by the explicit first-order quotient inverse. -/
@[expose]
def baseChartIdealCoordinate (B : smallEtaleSite Y') :
    (baseIdealQuotient (t := t)).val.obj (Opposite.op B) →ₗ[Γ(B.left.left, ⊤)]
      Γ(B.left.left, ⊤) :=
  ((firstOrderQuotientInv t ≫ Hom.idealSheafι t).val.app (Opposite.op B)).hom

set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- This coordinate retains the recovered ideal section, before its inclusion. -/
theorem baseChartIdealCoordinate_eq (B : smallEtaleSite Y')
    (q : (baseIdealQuotient (t := t)).val.obj (Opposite.op B)) :
    baseChartIdealCoordinate B q =
      (Hom.idealSheafι t).val.app (Opposite.op B)
        ((firstOrderQuotientInv t).val.app (Opposite.op B) q) := rfl

set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- The recovered coefficient as an actual Γ kernel coordinate of the fixed
base ideal map; its value is identified with `baseChartIdealCoordinate` below. -/
@[expose]
def baseChartKernelCoordinate (B : smallEtaleSite Y')
    (q : (baseIdealQuotient (t := t)).val.obj (Opposite.op B)) :
    LinearMap.ker ((SheafOfModules.evaluation (structureSheaf Y')
      (Opposite.op B)).map (Hom.idealSheafMap t)).hom :=
  (Hom.Conormal.idealSectionsIso t (Opposite.op B)).hom
    ((firstOrderQuotientInv t).val.app (Opposite.op B) q)

set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- The ordinary Γ kernel coordinate, recovered ideal section, and ambient
coordinate are literally the same coefficient under their fixed inclusions. -/
theorem baseChartKernelCoordinate_coe (B : smallEtaleSite Y')
    (q : (baseIdealQuotient (t := t)).val.obj (Opposite.op B)) :
    (baseChartKernelCoordinate B q).val = baseChartIdealCoordinate B q :=
  Hom.Conormal.idealSectionsIso_hom_coe t (Opposite.op B)
    ((firstOrderQuotientInv t).val.app (Opposite.op B) q)

set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- The recovered original ideal section vanishes under the actual scheme
closed-fibre structure map. -/
theorem baseChartIdealCoordinate_baseClosed_zero (B : smallEtaleSite Y')
    (q : (baseIdealQuotient (t := t)).val.obj (Opposite.op B)) :
    (AmbientChart.baseClosedImmersion (t := t) B).left.appTop
      (baseChartIdealCoordinate B q) = 0 :=
  Hom.Conormal.SchemeFibre.idealSection_appTop_zero t B
    ((firstOrderQuotientInv t).val.app (Opposite.op B) q)

set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- Membership in the scheme kernel is obtained from its structure map. -/
theorem baseChartIdealCoordinate_mem_schemeKernel (B : smallEtaleSite Y')
    (q : (baseIdealQuotient (t := t)).val.obj (Opposite.op B)) :
    baseChartIdealCoordinate B q ∈ conormalIdeal
      (RingedSpace.Hom.commRingSheafPushforwardMap
        (AmbientChart.baseClosedImmersion (t := t) B).left.toShHom) (Opposite.op ⊤) :=
  baseChartIdealCoordinate_baseClosed_zero B q

set_option backward.isDefEq.respectTransparency false in
/-- The fixed closed-fibre square transports the same coefficient to the
actual ambient scheme kernel. -/
theorem baseChartIdealCoordinate_ambient_zero (L : FlatLift t f)
    (B : smallEtaleSite Y')
    (q : (baseIdealQuotient (t := t)).val.obj (Opposite.op B)) :
    (AmbientChart.closedImmersion L B).left.appTop
      (AmbientChart.gammaBase L B (baseChartIdealCoordinate B q)) = 0 := by
  have h := congrArg (fun k ↦ k.left.appTop (baseChartIdealCoordinate B q))
    (AmbientChart.closedScheme_square L B)
  change (AmbientChart.closedSchemeComparison L B).left.appTop
      ((AmbientChart.baseClosedImmersion (t := t) B).left.appTop
        (baseChartIdealCoordinate B q)) = _ at h
  rw [baseChartIdealCoordinate_baseClosed_zero, map_zero] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- Base refinement acts on this same Γ coordinate by the actual scheme map. -/
theorem baseChartIdealCoordinate_refine {B C : smallEtaleSite Y'} (b : C ⟶ B)
    (q : (baseIdealQuotient (t := t)).val.obj (Opposite.op B)) :
    baseChartIdealCoordinate C
        ((baseIdealQuotient (t := t)).val.map b.op q) =
      b.left.left.appTop (baseChartIdealCoordinate B q) :=
  PresheafOfModules.naturality_apply
    (firstOrderQuotientInv t ≫ Hom.idealSheafι t).val b.op q

set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- Scalar multiplication is first proved for the linear Γ coordinate map. -/
theorem baseChartIdealCoordinate_smul (B : smallEtaleSite Y')
    (r : Γ(B.left.left, ⊤))
    (q : (baseIdealQuotient (t := t)).val.obj (Opposite.op B)) :
    baseChartIdealCoordinate B (r • q) = r * baseChartIdealCoordinate B q :=
  (baseChartIdealCoordinate B).map_smul r q

/-- The actual base chart determined by the very index returned by
`baseGenerator_locally_chartSections`. -/
abbrev representativeBaseChart (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U))) : smallEtaleSite Y' :=
  (SmallEtale.AtlasCharts.inclusion Y').obj idx.left.unop

/-! The common chart is formed from the actual arrow of the representative
index, rather than a separately chosen map to the base. -/
namespace RepresentativeChart

open Hom.Conormal
set_option backward.isDefEq.respectTransparency false

attribute [local instance] AmbientChart.lift_isClosedImmersion

variable (L : FlatLift t f) (U : smallEtaleSite X)
  (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
    (Opposite.op ((smallEtaleToSpaces X).obj U)))

/-- The scheme base edge of the very CostructuredArrow morphism in `idx`. -/
@[expose]
def toBase : U.left ⟶ (representativeBaseChart U idx).left :=
  yoneda.preimage (idx.hom.unop.left ≫ etaleBaseChangeSnd (f ≫ t) (representativeBaseChart U idx))

omit [IsFirstOrderThickening t] [Flat f] in
@[simp]
theorem toBase_map : ofOverMap (toBase U idx) =
    idx.hom.unop.left ≫ etaleBaseChangeSnd (f ≫ t) (representativeBaseChart U idx) :=
  yoneda.map_preimage _

omit [IsFirstOrderThickening t] [Flat f] in
/-- The representative arrow retains its equation over `X` and hence over `Y'`. -/
theorem square : U.hom ≫ (f ≫ t) = ofOverMap (toBase U idx) ≫ (representativeBaseChart U idx).hom := by
  have hw : idx.hom.unop.left ≫ etaleBaseChangeHom (f ≫ t) (representativeBaseChart U idx) = U.hom := by
    have h := idx.hom.unop.w
    change idx.hom.unop.left ≫ etaleBaseChangeHom (f ≫ t) (representativeBaseChart U idx) =
      U.hom ≫ 𝟙 X at h
    exact h.trans (Category.comp_id (obj := AlgebraicSpace S) U.hom)
  rw [toBase_map, ← hw, Category.assoc, (etaleBaseChange_isPullback (f ≫ t) (representativeBaseChart U idx)).w,
    ← Category.assoc]

/-- The representative maps to the specified base closed-fibre scheme. -/
@[expose]
def toBaseClosed : U.left ⟶ AmbientChart.baseClosedScheme (t := t) (representativeBaseChart U idx) :=
  SchemeFibre.lift t (representativeBaseChart U idx).hom (U.hom ≫ f) (toBase U idx)
    (by simpa only [Category.assoc] using square U idx)

omit [Flat f] in
@[reassoc]
theorem toBaseClosed_ι :
    toBaseClosed U idx ≫ AmbientChart.baseClosedImmersion (t := t) (representativeBaseChart U idx) = toBase U idx :=
  SchemeFibre.lift_ι _ _ _ _ _

/-- The arrow into the ambient product uses the fixed lift immersion and `idx`. -/
@[expose]
def toProduct : ofOver U.left ⟶ AmbientChart.product L (representativeBaseChart U idx) :=
  pullback.lift (U.hom ≫ L.i) (ofOverMap (toBase U idx)) (by
    rw [Category.assoc, ← L.isPullback.w]
    exact square U idx)

/-- Pull back the actual ambient atlas along this representative arrow. -/
@[expose]
def commonScheme : Over S :=
  (AmbientChart.chart_etale L (representativeBaseChart U idx)).rep.pullback (toProduct L U idx)

@[expose]
def toSource : commonScheme L U idx ⟶ U.left :=
  (AmbientChart.chart_etale L (representativeBaseChart U idx)).rep.snd (toProduct L U idx)

@[expose]
def toAmbient : commonScheme L U idx ⟶ AmbientChart.scheme L (representativeBaseChart U idx) :=
  yoneda.preimage ((AmbientChart.chart_etale L (representativeBaseChart U idx)).rep.fst (toProduct L U idx))

/-- The common chart is the represented pullback of the original ambient atlas. -/
theorem atlas_square :
    ofOverMap (toAmbient L U idx) ≫ AmbientChart.chart L (representativeBaseChart U idx) =
      ofOverMap (toSource L U idx) ≫ toProduct L U idx := by
  change yoneda.map (yoneda.preimage _) ≫ _ = _
  rw [yoneda.map_preimage]
  exact (AmbientChart.chart_etale L (representativeBaseChart U idx)).rep.w (toProduct L U idx)

theorem atlas_isPullback : IsPullback (ofOverMap (toAmbient L U idx))
    (ofOverMap (toSource L U idx)) (AmbientChart.chart L (representativeBaseChart U idx)) (toProduct L U idx) := by
  apply IsPullback.of_map (forgetToPresheaf (S := S)) (atlas_square L U idx)
  change IsPullback (yoneda.map (yoneda.preimage _)) _ _ _
  rw [yoneda.map_preimage]
  exact (AmbientChart.chart_etale L (representativeBaseChart U idx)).rep.isPullback (toProduct L U idx)

theorem toSource_etale : AlgebraicGeometry.Etale (toSource L U idx).left :=
  (AmbientChart.chart_etale L (representativeBaseChart U idx)).property_snd (toProduct L U idx)

/-- Local surjectivity is pulled back from `AmbientChart.chart_cover` along
the actual representative map. No existence of a common refinement is assumed. -/
theorem cover : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S)
    (ofOverMap (toSource L U idx)) := by
  let J := Scheme.etaleTopology.over S
  let sq := (AmbientChart.chart_etale L (representativeBaseChart U idx)).rep.isPullback (toProduct L U idx)
  have hc := AmbientChart.chart_cover L (representativeBaseChart U idx)
  constructor
  intro A s
  refine J.superset_covering ?_ (hc.imageSieve_mem ((toProduct L U idx).app _ s))
  intro B b hb
  obtain ⟨x, hx⟩ := hb
  obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback
    (sq.map ((evaluation _ _).obj (Opposite.op B))) x ((yoneda.obj U.left).map b.op s)
    (by
      change (AmbientChart.chart L (representativeBaseChart U idx)).app _ x =
        (toProduct L U idx).app _ ((yoneda.obj U.left).map b.op s)
      rw [hx]
      exact ((toProduct L U idx).naturality_apply b.op s).symm)
  exact ⟨z, hz⟩

theorem source_square :
    (ofOverMap (toSource L U idx) ≫ U.hom) ≫ L.i =
      ofOverMap (toAmbient L U idx) ≫ AmbientChart.source L (representativeBaseChart U idx) := by
  have h := congrArg (fun k ↦ k ≫ pullback.fst L.f' (representativeBaseChart U idx).hom) (atlas_square L U idx)
  simpa only [Category.assoc, AmbientChart.source, toProduct, pullback.lift_fst]
    using h.symm

theorem base_square :
    toAmbient L U idx ≫ AmbientChart.base L (representativeBaseChart U idx) = toSource L U idx ≫ toBase U idx := by
  apply yoneda.map_injective
  change ofOverMap (toAmbient L U idx ≫ AmbientChart.base L (representativeBaseChart U idx)) =
    ofOverMap (toSource L U idx ≫ toBase U idx)
  rw [SmallEtaleGlueing.ofOverMap_comp, SmallEtaleGlueing.ofOverMap_comp,
    AmbientChart.base_map, ← Category.assoc, atlas_square, Category.assoc,
    toProduct, pullback.lift_snd]

/-- The common cover lands in the specified ambient closed-fibre scheme. -/
@[expose]
def toClosed : commonScheme L U idx ⟶ AmbientChart.closedScheme L (representativeBaseChart U idx) :=
  SchemeFibre.lift L.i (AmbientChart.source L (representativeBaseChart U idx))
    (ofOverMap (toSource L U idx) ≫ U.hom) (toAmbient L U idx) (source_square L U idx)

@[reassoc]
theorem toClosed_ι : toClosed L U idx ≫ AmbientChart.closedImmersion L (representativeBaseChart U idx) =
    toAmbient L U idx := SchemeFibre.lift_ι _ _ _ _ _

@[reassoc]
theorem toClosed_source :
    ofOverMap (toClosed L U idx) ≫ AmbientChart.closedSource L (representativeBaseChart U idx) =
      ofOverMap (toSource L U idx) ≫ U.hom :=
  SchemeFibre.lift_toClosed _ _ _ _ _

/-- It is a common étale chart, on both the current source and the closed atlas. -/
theorem toClosed_etale : AlgebraicGeometry.Etale (toClosed L U idx).left := by
  letI : AlgebraicGeometry.Etale (toSource L U idx).left := toSource_etale L U idx
  letI : Etale (ofOverMap (toSource L U idx)) := inferInstance
  letI : Etale U.hom := U.prop
  letI : Etale (ofOverMap (toSource L U idx) ≫ U.hom) := inferInstance
  letI : Etale (AmbientChart.closedSource L (representativeBaseChart U idx)) := AmbientChart.closedSource_etale L (representativeBaseChart U idx)
  have he : Etale (ofOverMap (toClosed L U idx)) :=
    Etale.of_comp_eq (ofOverMap (toSource L U idx) ≫ U.hom)
      (AmbientChart.closedSource L (representativeBaseChart U idx)) (ofOverMap (toClosed L U idx)) (toClosed_source L U idx)
  exact (etale_ofOverMap_iff _).mp he

/-- The common scheme as an actual object of the source's small étale site. -/
@[expose]
def commonChart : smallEtaleSite X := by
  letI : AlgebraicGeometry.Etale (toSource L U idx).left := toSource_etale L U idx
  letI : Etale (ofOverMap (toSource L U idx)) := inferInstance
  letI : Etale U.hom := U.prop
  exact smallEtaleSite.mk (U := commonScheme L U idx)
    (ofOverMap (toSource L U idx) ≫ U.hom) inferInstance

/-- The actual site morphism along which source sections can be restricted. -/
@[expose]
def toSourceChart : commonChart L U idx ⟶ U :=
  MorphismProperty.CostructuredArrow.homMk (toSource L U idx) trivial rfl

/-- The common chart's arrow to the specified base closed fibre. -/
@[expose]
def toClosedBase : commonScheme L U idx ⟶ AmbientChart.baseClosedScheme (t := t) (representativeBaseChart U idx) :=
  toClosed L U idx ≫ AmbientChart.closedSchemeComparison L (representativeBaseChart U idx)

@[reassoc]
theorem toClosedBase_ι :
    toClosedBase L U idx ≫ AmbientChart.baseClosedImmersion (t := t) (representativeBaseChart U idx) =
      toAmbient L U idx ≫ AmbientChart.base L (representativeBaseChart U idx) := by
  rw [toClosedBase, Category.assoc, AmbientChart.closedScheme_square,
    ← Category.assoc, toClosed_ι]

/-- The two routes from the common cover use the same original `idx`. -/
theorem toClosedBase_eq : toClosedBase L U idx = toSource L U idx ≫ toBaseClosed U idx := by
  apply SchemeFibre.hom_ext t (representativeBaseChart U idx).hom
  · simp only [toClosedBase, SmallEtaleGlueing.ofOverMap_comp, Category.assoc,
      AmbientChart.closedSchemeComparison_toY, toClosed_source_assoc, toBaseClosed,
      SchemeFibre.lift_toClosed]
  · change toClosedBase L U idx ≫
        AmbientChart.baseClosedImmersion (t := t) (representativeBaseChart U idx) =
      (toSource L U idx ≫ toBaseClosed U idx) ≫
        AmbientChart.baseClosedImmersion (t := t) (representativeBaseChart U idx)
    rw [toClosedBase_ι, Category.assoc, toBaseClosed_ι, base_square]

attribute [local instance] AmbientChart.closedImmersion_isClosedImmersion

/-- The specified ambient coborder, viewed as an étale chart of the lift.
Only this local chart maps to the coborder; no reverse map from `L.space` is used. -/
@[expose]
def coborderChart : smallEtaleSite L.space := by
  let i := AmbientChart.closedImmersion L (representativeBaseChart U idx)
  letI : AlgebraicGeometry.IsOpenImmersion (schemeCoborderι i).left :=
    inferInstanceAs (AlgebraicGeometry.IsOpenImmersion i.left.coborderRange.ι)
  letI : Etale (ofOverMap (schemeCoborderι i)) := inferInstance
  letI : Etale (AmbientChart.source L (representativeBaseChart U idx)) :=
    etale_of_representedProperty _ (AmbientChart.source_etale L (representativeBaseChart U idx))
  exact smallEtaleSite.mk (ofOverMap (schemeCoborderι i) ≫
    AmbientChart.source L (representativeBaseChart U idx)) inferInstance

/-- The fixed common cover maps into that coborder through its actual closed fibre. -/
@[expose]
def toCoborder : commonScheme L U idx ⟶
    schemeCoborder (AmbientChart.closedImmersion L (representativeBaseChart U idx)) :=
  toClosed L U idx ≫
    schemeLiftCoborderOver (AmbientChart.closedImmersion L (representativeBaseChart U idx))

@[reassoc]
theorem toCoborder_ι :
    toCoborder L U idx ≫
      schemeCoborderι (AmbientChart.closedImmersion L (representativeBaseChart U idx)) =
    toAmbient L U idx := by
  have h : schemeLiftCoborderOver
      (AmbientChart.closedImmersion L (representativeBaseChart U idx)) ≫
      schemeCoborderι (AmbientChart.closedImmersion L (representativeBaseChart U idx)) =
      AmbientChart.closedImmersion L (representativeBaseChart U idx) := by
    apply Over.OverMorphism.ext
    exact Scheme.Hom.liftCoborder_ι _
  rw [toCoborder, Category.assoc, h, toClosed_ι]

/-- This is an arrow into the actual geometric pullback used by `sectionUnit`. -/
@[expose]
def toCoborderPullback :
    (smallEtaleToSpaces X).obj (commonChart L U idx) ⟶
      (spacesEtalePullback L.i).obj
        ((smallEtaleToSpaces L.space).obj (coborderChart L U idx)) :=
  MorphismProperty.Over.homMk
    (pullback.lift (ofOverMap (toCoborder L U idx))
      (commonChart L U idx).hom (by
        change ofOverMap (toCoborder L U idx) ≫
          (ofOverMap (schemeCoborderι _) ≫ AmbientChart.source L (representativeBaseChart U idx)) =
            (ofOverMap (toSource L U idx) ≫ U.hom) ≫ L.i
        rw [← Category.assoc, ← SmallEtaleGlueing.ofOverMap_comp, toCoborder_ι]
        exact (source_square L U idx).symm))
    (pullback.lift_snd _ _ _)

/-- Transport a coborder scalar to the unreduced `closedStructureSheaf L.i`
on the fixed common chart, using the geometric inverse-image unit. -/
@[expose]
def coborderScalarCommonImage
    (r : (schemeCoborder
      (AmbientChart.closedImmersion L (representativeBaseChart U idx))).left.sheaf.obj.obj
        (Opposite.op ⊤)) :
    (closedStructureSheaf L.i).obj.obj
      ((smallEtaleToSpaces X).op.obj (Opposite.op (commonChart L U idx))) :=
  sectionUnit L.i
    ((smallEtaleToSpaces L.space).obj (coborderChart L U idx))
    ((smallEtaleToSpaces X).obj (commonChart L U idx))
    (toCoborderPullback L U idx)
    (((EtaleRingedTopos.ringExtensionRestrictionIso L.space).inv.app
      (structureSheaf L.space)).hom.app (Opposite.op (coborderChart L U idx)) r)

/-- The base square on the same common chart, as an equality of ring maps. -/
theorem gamma_base_square :
    ((toAmbient L U idx).left.appTop.hom).comp
      (AmbientChart.base L (representativeBaseChart U idx)).left.appTop.hom =
    ((toSource L U idx).left.appTop.hom).comp (toBase U idx).left.appTop.hom := by
  exact congrArg (fun k ↦ k.left.appTop.hom) (base_square L U idx)

/-- The closed-base square retains the original representative arrow. -/
theorem gamma_closed_square :
    ((toClosed L U idx).left.appTop.hom).comp
      (AmbientChart.closedSchemeComparison L (representativeBaseChart U idx)).left.appTop.hom =
    ((toSource L U idx).left.appTop.hom).comp (toBaseClosed U idx).left.appTop.hom := by
  exact congrArg (fun k ↦ k.left.appTop.hom) (toClosedBase_eq L U idx)

/-- The actual closed immersion and the ambient projection give the same ring map.
This formula alone does not identify the unreduced inverse-image ring. -/
theorem gamma_closed_inclusion :
    ((toClosed L U idx).left.appTop.hom).comp
      (AmbientChart.closedImmersion L (representativeBaseChart U idx)).left.appTop.hom =
    (toAmbient L U idx).left.appTop.hom := by
  exact congrArg (fun k ↦ k.left.appTop.hom) (toClosed_ι L U idx)

end RepresentativeChart

set_option backward.isDefEq.respectTransparency false in
omit [Flat f] in
/-- A representative's ideal Γ coordinate on its specified affine base chart.
No new base chart or coefficient is selected. -/
@[expose]
def representativeIdealCoordinate (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :
    Γ((representativeBaseChart U idx).left.left, ⊤) :=
  baseChartIdealCoordinate (representativeBaseChart U idx) q

set_option backward.isDefEq.respectTransparency false in
/-- The original recovered coefficient in the actual fixed scheme kernel. -/
@[expose]
def representativeSchemeKernelSection (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :
    conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap
      (AmbientChart.closedImmersion L (representativeBaseChart U idx)).left.toShHom)
      (Opposite.op ⊤) :=
  ⟨AmbientChart.gammaBase L (representativeBaseChart U idx)
      (representativeIdealCoordinate U idx q),
    baseChartIdealCoordinate_ambient_zero L (representativeBaseChart U idx) q⟩

attribute [local instance] AmbientChart.lift_isClosedImmersion
  AmbientChart.closedImmersion_isClosedImmersion

set_option backward.isDefEq.respectTransparency false in
/-- The fixed representative enters the actual restricted ideal on the
specified coborder. Both the original index and its coefficient are retained. -/
@[expose]
def representativeSchemeKernelRestrictedSection (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :=
  Hom.Conormal.schemeKernelSectionToRestricted
    (AmbientChart.closedImmersion L (representativeBaseChart U idx)) (Opposite.op ⊤)
    (AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.schemeKernelTopToCoborder
      (AmbientChart.closedImmersion L (representativeBaseChart U idx))
      (representativeSchemeKernelSection L U idx q))

set_option backward.isDefEq.respectTransparency false in
/-- Actual inclusion of that fixed restricted section, retaining the ambient
coefficient on the coborder rather than reducing it to the closed fibre. -/
theorem representativeSchemeKernelRestrictedSection_inclusion (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :
    let i := AmbientChart.closedImmersion L (representativeBaseChart U idx)
    (((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).map
      (Hom.idealSheafι (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.app
        (Opposite.op ⊤)).hom (representativeSchemeKernelRestrictedSection L U idx q) =
      ((Modules.RestrictToScheme.unitMap (Hom.Conormal.schemeCoborder i)).val.app
        (Opposite.op ⊤)).hom
        ((Hom.Conormal.schemeCoborderι i).left.appTop
          (representativeSchemeKernelSection L U idx q).val) :=
  AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.schemeKernelTopToCoborder_inclusion _ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual restricted ideal inclusion, read in scheme coefficients and
transported into the unreduced closed ring on this very representative's cover. -/
@[expose]
def representativeSchemeKernelCommonImage (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :
    (closedStructureSheaf L.i).obj.obj
      ((smallEtaleToSpaces X).op.obj (Opposite.op (RepresentativeChart.commonChart L U idx))) :=
  let i := AmbientChart.closedImmersion L (representativeBaseChart U idx)
  RepresentativeChart.coborderScalarCommonImage L U idx
    ((Hom.Conormal.restrictToSchemeUnitHom i).val.app (Opposite.op ⊤)
      ((((Modules.restrictToScheme (Hom.Conormal.schemeCoborder i)).map
        (Hom.idealSheafι (ofOverMap (Hom.Conormal.schemeLiftCoborderOver i)))).val.app
          (Opposite.op ⊤)).hom
            (representativeSchemeKernelRestrictedSection L U idx q)))

set_option backward.isDefEq.respectTransparency false in
/-- The unreduced common image reads back the actual inclusion before transport. -/
theorem representativeSchemeKernelCommonImage_eq (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :
    representativeSchemeKernelCommonImage L U idx q =
      RepresentativeChart.coborderScalarCommonImage L U idx
        ((Hom.Conormal.schemeCoborderι
          (AmbientChart.closedImmersion L (representativeBaseChart U idx))).left.appTop
            (representativeSchemeKernelSection L U idx q).val) := by
  exact congrArg (RepresentativeChart.coborderScalarCommonImage L U idx)
    (AlgebraicGeometry.AlgebraicSpace.Hom.Conormal.schemeKernelTopToCoborder_inclusion_readback
      (AmbientChart.closedImmersion L (representativeBaseChart U idx))
      (representativeSchemeKernelSection L U idx q))

set_option backward.isDefEq.respectTransparency false in
/-- The fixed scheme-kernel inclusion and the original base-ideal image have
one common value in the unreduced inverse-image ring, before reduction to `𝒪_X`. -/
theorem representativeSchemeKernelSection_inclusion_eq_closedAlgebraMap
    (L : FlatLift t f) (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :
    representativeSchemeKernelCommonImage L U idx q =
      (closedStructureSheaf L.i).obj.map
        ((smallEtaleToSpaces X).map (RepresentativeChart.toSourceChart L U idx)).op
        ((closedAlgebraMap L.i (f ≫ t) L.f' L.isPullback.w.symm).hom.app
          ((smallEtaleToSpaces X).op.obj (Opposite.op U))
          (baseIdealImage (Opposite.op U) (baseChartSection U idx q))) := by
  sorry

/-! A source-facing name for the same fixed-index comparison.  Keeping this
    as an explicit alias makes the common-chart target visible to consumers
    without changing the original declaration's signature. -/
theorem representativeSchemeKernelSection_commonChart_inclusion
    (L : FlatLift t f) (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :
    representativeSchemeKernelCommonImage L U idx q =
      (closedStructureSheaf L.i).obj.map
        ((smallEtaleToSpaces X).map (RepresentativeChart.toSourceChart L U idx)).op
        ((closedAlgebraMap L.i (f ≫ t) L.f' L.isPullback.w.symm).hom.app
          ((smallEtaleToSpaces X).op.obj (Opposite.op U))
          (baseIdealImage (Opposite.op U) (baseChartSection U idx q))) :=
  representativeSchemeKernelSection_inclusion_eq_closedAlgebraMap L U idx q

@[simp] theorem representativeSchemeKernelSection_coe (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left) :
    (representativeSchemeKernelSection L U idx q).val =
      AmbientChart.gammaBase L (representativeBaseChart U idx)
        (representativeIdealCoordinate U idx q) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The same representative coefficient on the actual ambient scheme satisfies
both source and base Γ refinement formulas for the fixed `refinementChart`. -/
theorem representativeIdealCoordinate_refinement (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left)
    {W : Over S} (a : W ⟶ AmbientChart.scheme L (representativeBaseChart U idx))
    {B : Over S} (b : B ⟶ (representativeBaseChart U idx).left) :
    (pullback.fst (a ≫ AmbientChart.base L (representativeBaseChart U idx)) b ≫ a).left.appTop
        (AmbientChart.gammaBase L (representativeBaseChart U idx)
          (representativeIdealCoordinate U idx q)) =
      (AmbientChart.refinementBase L (representativeBaseChart U idx) a b).left.appTop
        (b.left.appTop (representativeIdealCoordinate U idx q)) :=
  RingHom.congr_fun
    (AmbientChart.refinementChart_gamma L (representativeBaseChart U idx) a b)
    (representativeIdealCoordinate U idx q)

set_option backward.isDefEq.respectTransparency false in
/-- On a base-site refinement, the right-hand coefficient is the Γ coordinate
of the restriction of the original quotient section. The left-hand side uses
the source projection of the same actual simultaneous refinement. -/
theorem representativeIdealCoordinate_base_refine (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left)
    {W : Over S} (a : W ⟶ AmbientChart.scheme L (representativeBaseChart U idx))
    {C : smallEtaleSite Y'} (b : C ⟶ representativeBaseChart U idx) :
    (pullback.fst (a ≫ AmbientChart.base L (representativeBaseChart U idx)) b.left ≫ a).left.appTop
        (AmbientChart.gammaBase L (representativeBaseChart U idx)
          (representativeIdealCoordinate U idx q)) =
      (AmbientChart.refinementBase L (representativeBaseChart U idx) a b.left).left.appTop
        (baseChartIdealCoordinate C ((baseIdealQuotient (t := t)).val.map b.op q)) := by
  rw [baseChartIdealCoordinate_refine]
  exact representativeIdealCoordinate_refinement L U idx q a b.left

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the actual scheme kernel section on the same simultaneous
refinement agrees with restriction of its original base coefficient. -/
theorem representativeSchemeKernelSection_refinement (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left)
    {W : Over S} (a : W ⟶ AmbientChart.scheme L (representativeBaseChart U idx))
    {B : Over S} (b : B ⟶ (representativeBaseChart U idx).left) :
    (pullback.fst (a ≫ AmbientChart.base L (representativeBaseChart U idx)) b ≫ a).left.appTop
        (representativeSchemeKernelSection L U idx q).val =
      (AmbientChart.refinementBase L (representativeBaseChart U idx) a b).left.appTop
        (b.left.appTop (representativeIdealCoordinate U idx q)) :=
  RingHom.congr_fun
    (AmbientChart.refinementChart_gamma L (representativeBaseChart U idx) a b)
    (representativeIdealCoordinate U idx q)

set_option backward.isDefEq.respectTransparency false in
/-- On a base-site refinement, the right-hand coefficient is the Γ coordinate
of the restriction of the original quotient section. The left-hand side uses
the source projection of the same actual simultaneous refinement. -/
theorem representativeSchemeKernelSection_base_refine (L : FlatLift t f)
    (U : smallEtaleSite X)
    (idx : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj idx.left)
    {W : Over S} (a : W ⟶ AmbientChart.scheme L (representativeBaseChart U idx))
    {C : smallEtaleSite Y'} (b : C ⟶ representativeBaseChart U idx) :
    (pullback.fst (a ≫ AmbientChart.base L (representativeBaseChart U idx)) b.left ≫ a).left.appTop
        (representativeSchemeKernelSection L U idx q).val =
      (AmbientChart.refinementBase L (representativeBaseChart U idx) a b.left).left.appTop
        (baseChartIdealCoordinate C ((baseIdealQuotient (t := t)).val.map b.op q)) := by
  rw [baseChartIdealCoordinate_refine]
  exact representativeSchemeKernelSection_refinement L U idx q a b.left

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
theorem baseChartSection_eq_of_representative_eq (U : smallEtaleSite X)
    (a b : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (qa : ((EtaleTopos.smallEquivalence Y').functor.obj (baseIdealQuotientType (t := t))).obj.obj a.left)
    (qb : ((EtaleTopos.smallEquivalence Y').functor.obj (baseIdealQuotientType (t := t))).obj.obj b.left)
    (heq : EtaleTopos.inverseImageRepresentative (f ≫ t) (baseIdealQuotientType (t := t)) a qa =
      EtaleTopos.inverseImageRepresentative (f ≫ t) (baseIdealQuotientType (t := t)) b qb) :
    baseChartSection U a qa = baseChartSection U b qb := by
  exact congrArg
    ((((ringedToposHom (f ≫ t)).toTopos.moduleInverseImageForgetIso
      (structureSheaf Y')).inv.app (baseIdealQuotient (t := t))).hom.app (Opposite.op U)) heq

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [IsFirstOrderThickening t] [Flat f] in
theorem baseChartSection_refine {U V : smallEtaleSite X} (g : V ⟶ U)
    (a : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (b : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj V)))
    (p : a.left ⟶ b.left)
    (hp : (EtaleTopos.baseChange (f ≫ t)).op.map p ≫ b.hom =
      a.hom ≫ ((smallEtaleToSpaces X).map g).op)
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj (baseIdealQuotientType (t := t))).obj.obj a.left) :
    (baseConormalInverseImage (t := t) (f := f)).val.map g.op (baseChartSection U a q) =
      baseChartSection V b
        (((EtaleTopos.smallEquivalence Y').functor.obj (baseIdealQuotientType (t := t))).obj.map p q) := by
  let F := baseIdealQuotientType (t := t)
  let e := ((ringedToposHom (f ≫ t)).toTopos.moduleInverseImageForgetIso
    (structureSheaf Y')).app (baseIdealQuotient (t := t))
  have hr := EtaleTopos.inverseImageRepresentative_refine (f ≫ t) F g a b p hp
  have hrq := ConcreteCategory.congr_hom hr q
  have hn := CategoryTheory.NatTrans.naturality_apply e.hom.hom g.op
    (baseChartSection U a q)
  change e.hom.hom.app (Opposite.op V)
    ((baseConormalInverseImage (t := t) (f := f)).val.map g.op (baseChartSection U a q)) =
      ((EtaleTopos.inverseImage (f ≫ t)).obj F).obj.map g.op
        (e.hom.hom.app (Opposite.op U) (baseChartSection U a q)) at hn
  have hf := hn.trans
    (congrArg (((EtaleTopos.inverseImage (f ≫ t)).obj F).obj.map g.op)
      (baseChartSection_forget U a q))
  have hi := congrArg (fun k ↦ k.hom.app (Opposite.op V)
    ((baseConormalInverseImage (t := t) (f := f)).val.map g.op (baseChartSection U a q)))
      e.hom_inv_id
  exact hi.symm.trans
    (congrArg (e.inv.hom.app (Opposite.op V)) (hf.trans hrq.symm))



set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [Flat f] in
/-- The actual ideal image of a chart representative is compatible with
simultaneous source and base refinement of that representative. -/
theorem baseChartIdealImage_refine {U V : smallEtaleSite X} (g : V ⟶ U)
    (a : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (b : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj V)))
    (p : a.left ⟶ b.left)
    (hp : (EtaleTopos.baseChange (f ≫ t)).op.map p ≫ b.hom =
      a.hom ≫ ((smallEtaleToSpaces X).map g).op)
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj a.left) :
    baseIdealImage (Opposite.op V)
        (baseChartSection V b
          (((EtaleTopos.smallEquivalence Y').functor.obj
            (baseIdealQuotientType (t := t))).obj.map p q)) =
      (inverseImageBaseSheaf (f ≫ t)).obj.map
        ((smallEtaleToSpaces X).op.map g.op)
        (baseIdealImage (Opposite.op U) (baseChartSection U a q)) := by
  rw [← baseChartSection_refine g a b p hp q]
  have hn := (moduleInverseImageToRestrictedRing (f ≫ t)
    (Modules.quotientByIdeal (Hom.idealSheafSubobject t) (Hom.idealSheaf t))
    (firstOrderQuotientInv t ≫ Hom.idealSheafι t)).hom.naturality g.op
  exact congrArg (fun k ↦ k (baseChartSection U a q)) hn

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The closed-algebra value of the same representative commutes with source
and base refinement; no new representatives are selected. -/
theorem baseChart_closedAlgebraMap_refine (L : FlatLift t f)
    {U V : smallEtaleSite X} (g : V ⟶ U)
    (a : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj U)))
    (b : CostructuredArrow (EtaleTopos.baseChange (f ≫ t)).op
      (Opposite.op ((smallEtaleToSpaces X).obj V)))
    (p : a.left ⟶ b.left)
    (hp : (EtaleTopos.baseChange (f ≫ t)).op.map p ≫ b.hom =
      a.hom ≫ ((smallEtaleToSpaces X).map g).op)
    (q : ((EtaleTopos.smallEquivalence Y').functor.obj
      (baseIdealQuotientType (t := t))).obj.obj a.left) :
    (closedAlgebraMap L.i (f ≫ t) L.f' L.isPullback.w.symm).hom.app
        ((smallEtaleToSpaces X).op.obj (Opposite.op V))
        (baseIdealImage (Opposite.op V)
          (baseChartSection V b
            (((EtaleTopos.smallEquivalence Y').functor.obj
              (baseIdealQuotientType (t := t))).obj.map p q))) =
      (closedStructureSheaf L.i).obj.map ((smallEtaleToSpaces X).op.map g.op)
        ((closedAlgebraMap L.i (f ≫ t) L.f' L.isPullback.w.symm).hom.app
          ((smallEtaleToSpaces X).op.obj (Opposite.op U))
          (baseIdealImage (Opposite.op U) (baseChartSection U a q))) := by
  rw [baseChartIdealImage_refine g a b p hp q]
  exact CategoryTheory.NatTrans.naturality_apply
    (closedAlgebraMap L.i (f ≫ t) L.f' L.isPullback.w.symm).hom
    ((smallEtaleToSpaces X).op.map g.op) _



set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
omit [Flat f] in
/-- Local scalar-extension expressions use the actual extension/restriction
unit defining `baseGenerator`. No geometric kernel comparison is inverted. -/
theorem pulledConormal_locally_sum (U : smallEtaleSite X)
    (q : (pulledConormal t f).val.obj (Opposite.op U)) :
    ∃ T : Sieve U, T ∈ smallEtaleTopology X U ∧
      ∀ ⦃V : smallEtaleSite X⦄ (g : V ⟶ U), T g →
        ∃ (n : ℕ) (a : Fin n → (structureSheaf X).obj.obj (Opposite.op V))
          (m : Fin n → (baseConormalInverseImage (t := t) (f := f)).val.obj
            (Opposite.op V)),
          (pulledConormal t f).val.map g.op q =
            ∑ j, a j • baseGenerator (Opposite.op V) (m j) := by
  classical
  obtain ⟨T, hT, h⟩ :=
    SheafOfModules.TensorScalarExtension.extendScalars_locally_sum_unit
      (ringedToposHom (f ≫ t)).structureMap
      (inverseStructureRing_mul_comm (f ≫ t)) (structureRing_mul_comm (X := X))
      (baseConormalInverseImage (t := t) (f := f)) (Opposite.op U) q
  refine ⟨T, hT, ?_⟩
  intro V g hg
  obtain ⟨l, hl⟩ := h g hg
  let enum : Fin l.card ≃ l := l.equivFin.symm
  refine ⟨l.card, (fun j ↦ (enum j).val.1), (fun j ↦ (enum j).val.2), hl.trans ?_⟩
  exact (Finset.sum_attach l (fun p ↦ p.1 • baseGenerator (Opposite.op V) p.2)).symm.trans
    (enum.sum_comp (fun p : l ↦
      p.val.1 • baseGenerator (Opposite.op V) p.val.2)).symm


set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- The geometric first-order ideal inclusion lands in the kernel of the structure map. -/
theorem inclusion_comp_projection (L : FlatLift t f) :
    inclusion L ≫ (EtaleAdditive.restriction X).map (projection L) = 0 := by
  letI := isFirstOrderThickening L
  apply (cancel_mono (restrictStructureAddIso X).hom).1
  rw [zero_comp, Category.assoc]
  change inclusion L ≫ smallClosedReduction L.i = 0
  simp only [inclusion, Category.assoc, conormalInclusion_comp_smallClosedReduction,
    comp_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Every actual categorical kernel section has a conormal preimage. The
ambient value is recovered by `kernelSectionsIso`, rather than by any inverse
of the cartesian kernel comparison. -/
theorem kernelSection_conormal_preimage (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ) (z : (restrictedKernel L).obj.obj U) :
    letI := isFirstOrderThickening L
    ∃ m : (Hom.conormalSheaf L.i).val.obj U,
      (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app U m =
        ((kernelSectionsIso L U).hom z).val := by
  letI := isFirstOrderThickening L
  exact (conormalInclusion_app_range_eq_kernel L.i U _).mpr
    ((kernelSectionsIso L U).hom z).property

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- A preimage of an actual kernel section restricts to a preimage of its
restriction. Neither the covering nor a section of reduction is selected. -/
theorem kernelSection_conormal_preimage_restrict (L : FlatLift t f)
    {U V : (smallEtaleSite X)ᵒᵖ} (g : U ⟶ V)
    (z : (restrictedKernel L).obj.obj U) :
    letI := isFirstOrderThickening L
    ∀ (m : (Hom.conormalSheaf L.i).val.obj U)
    (h : (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app U m =
      ((kernelSectionsIso L U).hom z).val),
    (@conormalInclusion _ _ _ L.i (isFirstOrderThickening L)).hom.app V
      (((SheafOfModules.toSheaf (structureSheaf X)).obj (Hom.conormalSheaf L.i)).obj.map g m) =
        ((kernelSectionsIso L V).hom ((restrictedKernel L).obj.map g z)).val := by
  letI := isFirstOrderThickening L
  intro m h
  rw [kernelSectionsIso_hom_coe] at h ⊢
  exact (conormalInclusion_preimage_restrict L.i g m _ h).trans
    (CategoryTheory.NatTrans.naturality_apply
      ((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom g z).symm

/-- Restriction of sheaves to the small étale site preserves this kernel. -/
theorem preservesProjectionKernel (L : FlatLift t f) :
    PreservesLimit (parallelPair (projection L) 0) (EtaleAdditive.restriction X) := by
  have h : PreservesLimit (parallelPair (projection L) 0)
      (EtaleAdditive.restriction X ⋙ sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat.{u}) := by
    change PreservesLimit _
      (sheafToPresheaf (spacesEtaleTopology X) AddCommGrpCat.{u} ⋙
        (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (smallEtaleToSpaces X).op)
    infer_instance
  exact @preservesLimit_of_reflects_of_preserves _ _ _ _ _ _ _ _ _
    (EtaleAdditive.restriction X)
    (sheafToPresheaf (smallEtaleTopology X) AddCommGrpCat.{u}) h inferInstance

/-- The kernel comparison is the universal lift of the concrete ideal inclusion. -/
def comparison (L : FlatLift t f) :
    (SheafOfModules.toSheaf (structureSheaf X)).obj (pulledConormal t f) ⟶
      restrictedKernel L :=
  kernel.lift ((EtaleAdditive.restriction X).map (projection L)) (inclusion L)
      (inclusion_comp_projection L) ≫
    (@PreservesKernel.iso _ _ _ _ _ _ (EtaleAdditive.restriction X) ⟨fun _ _ ↦ rfl⟩ _ _
      (projection L) _ _ (preservesProjectionKernel L)).inv

/-- The chosen kernel comparison recovers the fixed geometric ideal inclusion. -/
theorem comparison_fac (L : FlatLift t f) :
    comparison L ≫ (EtaleAdditive.restriction X).map (kernel.ι (projection L)) = inclusion L := by
  simp only [comparison, Category.assoc, @PreservesKernel.iso_inv_ι _ _ _ _ _ _ (EtaleAdditive.restriction X) ⟨fun _ _ ↦ rfl⟩ _ _
    (projection L) _ _ (preservesProjectionKernel L), kernel.lift_ι]

set_option maxRecDepth 4096 in
/-- The fixed kernel comparison is injective on sections. This uses only the
cartesian conormal isomorphism and the geometric first-order ideal inclusion,
not the invertibility certificate for the kernel comparison itself. -/
theorem comparison_app_injective (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ) :
    Function.Injective ((comparison L).hom.app U) := by
  letI := isFirstOrderThickening L
  let e := cartesianConormalIso L ≪≫ pullbackQuotientToConormalIso L.i
  intro x y h
  have hι := congrArg
    (fun z ↦ ((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app U z) h
  have hfac (z : (pulledConormal t f).val.obj U) :
      ((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app U
        ((comparison L).hom.app U z) = (inclusion L).hom.app U z :=
    congrArg (fun k ↦ k.hom.app U z) (comparison_fac L)
  have hinc : (inclusion L).hom.app U x = (inclusion L).hom.app U y :=
    (hfac x).symm.trans (hι.trans (hfac y))
  have he : e.hom.val.app U x = e.hom.val.app U y :=
    conormalInclusion_app_injective L.i U hinc
  have hinv (z : (pulledConormal t f).val.obj U) :
      e.inv.val.app U (e.hom.val.app U z) = z :=
    congrArg (fun k ↦ k.val.app U z) e.hom_inv_id
  exact (hinv x).symm.trans ((congrArg (e.inv.val.app U) he).trans (hinv y))

private theorem module_app_surjective {C : Type*} [Category C]
    {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {F G : SheafOfModules.{u} R} (φ : F ⟶ G) (ψ : G ⟶ F)
    (h : ψ ≫ φ = 𝟙 G) (U : Cᵒᵖ) : Function.Surjective (φ.val.app U) := by
  intro y
  refine ⟨ψ.val.app U y, ?_⟩
  exact congrArg (fun k : G ⟶ G ↦ k.val.app U y) h

/-- Every closed-fibre conormal section comes from the specified flat
cartesian comparison. This statement uses its fixed inverse, not an arbitrary iso. -/
theorem cartesianConormalMap_app_surjective (L : FlatLift t f)
    (U : (smallEtaleSite X)ᵒᵖ) :
    Function.Surjective ((cartesianConormalMap L).val.app U) :=
  module_app_surjective (cartesianConormalMap L) (cartesianConormalInv L)
    (cartesianConormalInv_map L) U

/-- The image of the actual conormal inclusion is the image of the inclusion
from the pulled-back base conormal, section by section. -/
theorem inclusion_app_range (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ) :
    Set.range ((inclusion L).hom.app U) =
      Set.range ((@conormalInclusion _ _ _ L.i
        (isFirstOrderThickening L)).hom.app U) := by
  letI := isFirstOrderThickening L
  ext z
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨_, (inclusion_app L U m).symm⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨q, hq⟩ := (pullbackQuotientToConormal_section_bijective L.i U).2 n
    obtain ⟨m, hm⟩ := cartesianConormalMap_app_surjective L U q
    refine ⟨m, ?_⟩
    rw [inclusion_app, hm, hq]

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- On an affine covering family, every section of the actual reduction kernel
is a finite sum of the actual cartesian images of base inverse-image generators.
The covering is generated by the displayed presieve; the equation explicitly
restricts the kernel section along its arrow. This is a local statement, not
surjectivity of a reduction map on arbitrary objects. -/
theorem kernel_locally_sum (L : FlatLift t f) (U : smallEtaleSite X)
    (z : (restrictedKernel L).obj.obj (Opposite.op U)) :
    ∃ R : Presieve U, Sieve.generate R ∈ (smallEtaleTopology X) U ∧
      ∀ {V : smallEtaleSite X} (g : V ⟶ U), R g →
        AlgebraicGeometry.IsAffine V.left.left ∧
        ∃ (n : ℕ)
          (r : Fin n → (closedStructureSheaf L.i).obj.obj
            ((smallEtaleToSpaces X).op.obj (Opposite.op V)))
          (m : Fin n → (baseConormalInverseImage (t := t) (f := f)).val.obj
            (Opposite.op V)),
          (((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app
            (Opposite.op V)) ((restrictedKernel L).obj.map g.op z) =
              ∑ j, ambientProduct L (Opposite.op V) (r j)
                (baseGenerator (Opposite.op V) (m j)) := by
  classical
  letI := isFirstOrderThickening L
  obtain ⟨q, hq⟩ := kernelSection_conormal_preimage L (Opposite.op U) z
  have hq' := hq.trans (kernelSectionsIso_hom_coe L (Opposite.op U) z)
  have hqr :
      (((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app
        (Opposite.op U)) z ∈ Set.range ((inclusion L).hom.app (Opposite.op U)) := by
    rw [inclusion_app_range]
    exact ⟨q, hq'⟩
  obtain ⟨p, hp⟩ := hqr
  obtain ⟨T, hT, ht⟩ := pulledConormal_locally_sum U p
  let P : Presieve U := fun V g ↦
    AlgebraicGeometry.IsAffine V.left.left ∧
      ∃ (n : ℕ)
        (r : Fin n → (closedStructureSheaf L.i).obj.obj
          ((smallEtaleToSpaces X).op.obj (Opposite.op V)))
        (m : Fin n → (baseConormalInverseImage (t := t) (f := f)).val.obj
          (Opposite.op V)),
        (((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app
          (Opposite.op V)) ((restrictedKernel L).obj.map g.op z) =
            ∑ j, ambientProduct L (Opposite.op V) (r j)
              (baseGenerator (Opposite.op V) (m j))
  refine ⟨P, ?_, fun _ hg ↦ hg⟩
  apply (smallEtaleTopology X).transitive hT (Sieve.generate P)
  intro V g hg
  obtain ⟨n, a, m, hm⟩ := ht g hg
  obtain ⟨T', hT', hrep⟩ := baseGenerator_locally_chartSections V m
  apply (smallEtaleTopology X).transitive hT' ((Sieve.generate P).pullback g)
  intro W h hh
  obtain ⟨idx, coeff, _hbase, hgen⟩ := hrep h hh
  let aW : Fin n → (structureSheaf X).obj.obj (Opposite.op W) :=
    fun j ↦ (structureSheaf X).obj.map h.op (a j)
  let mW : Fin n → (baseConormalInverseImage (t := t) (f := f)).val.obj
      (Opposite.op W) := fun j ↦ baseChartSection W idx (coeff j)
  have hmW : (pulledConormal t f).val.map (h ≫ g).op p =
      ∑ j, aW j • baseGenerator (Opposite.op W) (mW j) := by
    have hs := module_restrict_combination (pulledConormal t f)
      (baseConormalInverseImage (t := t) (f := f))
      (fun U m ↦ baseGenerator U m) (fun {_ _} i m ↦ baseGenerator_restrict i m)
      g.op h.op Finset.univ a m p hm
    have hs' : (pulledConormal t f).val.map (h ≫ g).op p =
        ∑ j, aW j • baseGenerator (Opposite.op W)
          ((baseConormalInverseImage (t := t) (f := f)).val.map h.op (m j)) := by
      simpa only [op_comp] using hs
    apply hs'.trans
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun v ↦ aW j • v)
      ((baseGenerator_restrict h.op (m j)).trans (hgen j))
  apply (smallEtaleTopology X).superset_covering ?_
    ((affineEtaleInclusion X).is_cover_of_isCoverDense (smallEtaleTopology X) W)
  rintro Z k ⟨⟨A, b₀, c₀, hk⟩⟩
  let b : Z ⟶ A.obj := b₀
  let c : A.obj ⟶ W := c₀
  have hfac : b ≫ c = k := hk
  have hA : P (c ≫ h ≫ g) := by
    letI : AlgebraicGeometry.IsAffine A.obj.left.left := A.property
    let aA : Fin n → (structureSheaf X).obj.obj (Opposite.op A.obj) :=
      fun j ↦ (structureSheaf X).obj.map c.op (aW j)
    let idxA := CostructuredArrow.mk (Y := idx.left)
      (idx.hom ≫ ((smallEtaleToSpaces X).map c).op)
    let mA : Fin n → (baseConormalInverseImage (t := t) (f := f)).val.obj
        (Opposite.op A.obj) := fun j ↦ baseChartSection A.obj idxA (coeff j)
    obtain ⟨r, hr⟩ := reduction_lifts L A.obj aA
    refine ⟨A.property, n, r, mA, ?_⟩
    have hmA : (pulledConormal t f).val.map (c ≫ h ≫ g).op p =
        ∑ j, aA j • baseGenerator (Opposite.op A.obj) (mA j) := by
      have hs := module_restrict_combination (pulledConormal t f)
        (baseConormalInverseImage (t := t) (f := f))
        (fun U m ↦ baseGenerator U m) (fun {_ _} i m ↦ baseGenerator_restrict i m)
        (h ≫ g).op c.op Finset.univ aW mW p hmW
      have hs' : (pulledConormal t f).val.map (c ≫ h ≫ g).op p =
          ∑ j, aA j • baseGenerator (Opposite.op A.obj)
            ((baseConormalInverseImage (t := t) (f := f)).val.map c.op (mW j)) := by
        simpa only [op_comp] using hs
      apply hs'.trans
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun v ↦ aA j • baseGenerator (Opposite.op A.obj) v)
        (baseChartSection_restrict c idx (coeff j))
    have hpA :
        (((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app
          (Opposite.op A.obj)) ((restrictedKernel L).obj.map (c ≫ h ≫ g).op z) =
            (inclusion L).hom.app (Opposite.op A.obj)
              ((pulledConormal t f).val.map (c ≫ h ≫ g).op p) :=
      module_image_restrict (pulledConormal t f)
        ((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom
        (inclusion L).hom (c ≫ h ≫ g).op z p hp
    exact hpA.trans (inclusion_app_eq_sum_of_reduction L (Opposite.op A.obj)
      Finset.univ r aA (fun j ↦ baseGenerator (Opposite.op A.obj) (mA j))
      ((pulledConormal t f).val.map (c ≫ h ≫ g).op p) (fun j _ ↦ hr j) hmA)
  change (Sieve.generate P) ((k ≫ h) ≫ g)
  rw [← hfac]
  simpa only [Category.assoc] using
    (Sieve.generate P).downward_closed (Sieve.le_generate P _ _ hA) b

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Local finite sums for a literal section with zero reduction. The equation
uses ordinary restriction of that section, not an abstract replacement for it. -/
theorem section_locally_sum (L : FlatLift t f) (U : smallEtaleSite X)
    (z : (closedStructureSheaf L.i).obj.obj
      ((smallEtaleToSpaces X).op.obj (Opposite.op U)))
    (hz : (closedStructureSheaf_structureMap L.i).hom.app
      ((smallEtaleToSpaces X).op.obj (Opposite.op U)) z = 0) :
    ∃ R : Presieve U, Sieve.generate R ∈ (smallEtaleTopology X) U ∧
      ∀ {V : smallEtaleSite X} (g : V ⟶ U), R g →
        AlgebraicGeometry.IsAffine V.left.left ∧
        ∃ (n : ℕ)
          (r : Fin n → (closedStructureSheaf L.i).obj.obj
            ((smallEtaleToSpaces X).op.obj (Opposite.op V)))
          (m : Fin n → (baseConormalInverseImage (t := t) (f := f)).val.obj
            (Opposite.op V)),
          (((EtaleAdditive.restriction X).obj
            ((forgetSpacesRing X).obj (closedStructureSheaf L.i))).obj.map g.op) z =
            ∑ j, ambientProduct L (Opposite.op V) (r j)
              (baseGenerator (Opposite.op V) (m j)) := by
  obtain ⟨R, hR, h⟩ := kernel_locally_sum L U
    (reductionKernelSection L (Opposite.op U) z hz)
  refine ⟨R, hR, ?_⟩
  intro V g hg
  obtain ⟨ha, n, r, m, hm⟩ := h g hg
  exact ⟨ha, n, r, m,
    (reductionKernelSection_restrict_inclusion L g.op z hz).symm.trans hm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 4096 in
/-- Finite local ideal expressions give local preimages under the fixed kernel
comparison. No inverse of that comparison is used. -/
theorem comparison_locallySurjective (L : FlatLift t f) :
    Sheaf.IsLocallySurjective (comparison L) := by
  letI := isFirstOrderThickening L
  constructor
  intro U z
  obtain ⟨R, hR, h⟩ := kernel_locally_sum L U z
  apply (smallEtaleTopology X).superset_covering
    ((Sieve.generate_le_iff R _).mpr ?_) hR
  intro V g hg
  obtain ⟨_, n, r, m, hm⟩ := h g hg
  have hrange :
      (((EtaleAdditive.restriction X).map (kernel.ι (projection L))).hom.app
        (Opposite.op V)) ((restrictedKernel L).obj.map g.op z) ∈
      Set.range ((inclusion L).hom.app (Opposite.op V)) := by
    rw [inclusion_app_range]
    refine ⟨∑ j, conormalAction L (Opposite.op V) (r j)
      (baseGenerator (Opposite.op V) (m j)), ?_⟩
    exact (inclusion_app_sum_mul_conormal L (Opposite.op V) Finset.univ r
      (fun j ↦ baseGenerator (Opposite.op V) (m j))).symm.trans hm.symm
  obtain ⟨x, hx⟩ := hrange
  refine ⟨x, ?_⟩
  have hfac := congrArg (fun k ↦ k.hom.app (Opposite.op V) x) (comparison_fac L)
  have hval :
      ((kernelSectionsIso L (Opposite.op V)).hom
        ((comparison L).hom.app (Opposite.op V) x)).val =
      ((kernelSectionsIso L (Opposite.op V)).hom
        ((restrictedKernel L).obj.map g.op z)).val := by
    exact (kernelSectionsIso_hom_coe L _ _).trans
      ((hfac.trans hx).trans (kernelSectionsIso_hom_coe L _ _).symm)
  have he := congrArg ((kernelSectionsIso L (Opposite.op V)).inv) (Subtype.ext hval)
  simpa using he

/-- Flatness identifies the specified geometric kernel comparison: the geometric
inclusion gives injectivity, and local ideal expressions give epimorphy. -/
theorem comparison_isIso (L : FlatLift t f) : IsIso (comparison L) := by
  letI : Mono (comparison L) :=
    Sheaf.mono_of_injective (comparison L) (comparison_app_injective L)
  letI := comparison_locallySurjective L
  exact isIso_of_mono_of_epi (comparison L)

/-- The unique inverse of the specified geometric kernel comparison. -/
def inverse (L : FlatLift t f) : restrictedKernel L ⟶
    (SheafOfModules.toSheaf (structureSheaf X)).obj (pulledConormal t f) :=
  @CategoryTheory.inv _ _ _ _ (comparison L) (comparison_isIso L)

/-- The reverse comparison recovers the canonical kernel inclusion's source. -/
theorem comparison_inverse (L : FlatLift t f) : comparison L ≫ inverse L = 𝟙 _ := by
  letI := comparison_isIso L
  exact IsIso.hom_inv_id (comparison L)

/-- The forward comparison recovers every canonical kernel section. -/
theorem inverse_comparison (L : FlatLift t f) : inverse L ≫ comparison L = 𝟙 _ := by
  letI := comparison_isIso L
  exact IsIso.inv_hom_id (comparison L)

/-- The unique inverse agrees with the section-fibre characterization. -/
@[simp] theorem inverse_app (L : FlatLift t f) (U : (smallEtaleSite X)ᵒᵖ)
    (y : (restrictedKernel L).obj.obj U) :
    (inverse L).hom.app U y =
      @dite _ (∃ x, (comparison L).hom.app U x = y)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  classical
  have hleft (x :
      ((SheafOfModules.toSheaf (structureSheaf X)).obj (pulledConormal t f)).obj.obj U) :
      (inverse L).hom.app U ((comparison L).hom.app U x) = x := by
    exact congrArg (fun k ↦ k.hom.app U x) (comparison_inverse L)
  have hright : (comparison L).hom.app U ((inverse L).hom.app U y) = y := by
    exact congrArg (fun k ↦ k.hom.app U y) (inverse_comparison L)
  have h : ∃ x, (comparison L).hom.app U x = y := ⟨_, hright⟩
  rw [dif_pos h]
  exact (congrArg ((inverse L).hom.app U) h.choose_spec).symm.trans (hleft h.choose)

/-- Canonical identification, with both maps fixed by the actual kernel inclusion. -/
def iso (L : FlatLift t f) : restrictedKernel L ≅
    (SheafOfModules.toSheaf (structureSheaf X)).obj (pulledConormal t f) where
  hom := inverse L
  inv := comparison L
  hom_inv_id := inverse_comparison L
  inv_hom_id := comparison_inverse L

/-- The displayed construction has the specified component formula. -/
private theorem iso_homEq (L : FlatLift t f) : (iso L).hom = inverse L := rfl

/-- The forward kernel isomorphism is the specified inverse comparison. -/
@[simp] theorem iso_hom (L : FlatLift t f) : (iso L).hom = inverse L := iso_homEq L

/-- The inverse of the kernel identification is the specified comparison. -/
private theorem iso_invEq (L : FlatLift t f) : (iso L).inv = comparison L := rfl

/-- The inverse of the kernel identification is the specified comparison. -/
@[simp] theorem iso_inv (L : FlatLift t f) : (iso L).inv = comparison L := iso_invEq L
end AlgebraicGeometry.AlgebraicSpace.Thickening.FlatLift.CanonicalKernel
