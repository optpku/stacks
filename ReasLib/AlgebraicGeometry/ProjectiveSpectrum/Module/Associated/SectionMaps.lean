module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bundled section maps for associated graded modules

This module packages the canonical degree-zero and standard-open section maps as morphisms in
`ModuleCat`.  The underlying linear maps remain owned by `AssociatedModule`; this leaf supplies
the categorical interface needed by comparison squares.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u v w

namespace AlgebraicGeometry.Proj.AssociatedModule

variable {R : Type u} {A M : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M] [Module A M]
variable {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable (ℳ : ℤ → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ]

/-- The degree-zero map to global associated sections, bundled as a morphism after restriction
of scalars along `degreeZeroRingHom`. -/
@[stacks 01MK "bundled degree-zero associated-section map"]
noncomputable def degreeZeroToGlobalSectionsHom :
    ModuleCat.of (𝒜 0) (ℳ 0) ⟶
      (ModuleCat.restrictScalars (degreeZeroRingHom 𝒜)).obj
        (sectionModule 𝒜 ℳ ⊤) :=
  ModuleCat.ofHom
    (X := ModuleCat.of (𝒜 0) (ℳ 0))
    (Y := (ModuleCat.restrictScalars (degreeZeroRingHom 𝒜)).obj
      (sectionModule 𝒜 ℳ ⊤))
    (degreeZeroToGlobalSections 𝒜 ℳ)

/-- The bundled degree-zero section morphism evaluates to the canonical global section. -/
@[simp]
theorem degreeZeroToGlobalSectionsHom_apply (m : ℳ 0) :
    degreeZeroToGlobalSectionsHom 𝒜 ℳ m = degreeZeroSection 𝒜 ℳ m := rfl

/-- The standard-open fraction map, bundled as a morphism after scalar transport through
`Proj.basicOpenIsoAway`. -/
@[stacks 01MK "bundled standard-open associated-section map"]
noncomputable def awaySectionHom {d : ℕ} (f : 𝒜 d) (hd : 0 < d) :
    ModuleCat.of (HomogeneousLocalization.Away 𝒜 (f : A)) (away 𝒜 ℳ f) ⟶
      (ModuleCat.restrictScalars
        (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom.hom).obj
          (sectionModule 𝒜 ℳ (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))) :=
  ModuleCat.ofHom
    (X := ModuleCat.of (HomogeneousLocalization.Away 𝒜 (f : A)) (away 𝒜 ℳ f))
    (Y := (ModuleCat.restrictScalars
      (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom.hom).obj
        (sectionModule 𝒜 ℳ (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))))
    (awaySectionLinearMap 𝒜 ℳ f hd)

/-- The bundled standard-open section morphism evaluates to the canonical fraction section. -/
@[simp]
theorem awaySectionHom_apply {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (z : away 𝒜 ℳ f) :
    awaySectionHom 𝒜 ℳ f hd z = awaySection 𝒜 ℳ f hd z := rfl

namespace FractionGluing

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Linear maps on the canonical localized modules, with scalars transported only along
the specified forward standard-open ring comparison. -/
abbrev Family (G : (AlgebraicGeometry.Proj 𝒜).Modules) :=
  ∀ {d : ℕ} (f : 𝒜 d) (hd : 0 < d),
    away 𝒜 ℳ f →ₗ[HomogeneousLocalization.Away 𝒜 (f : A)]
      (ModuleCat.restrictScalars
        (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom.hom).obj
        (G.val.obj (op (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))))

/-- Equality of source fraction sections on any common open must give equality of the
specified target values there. This is a condition on local data, not an existence claim. -/
def Compatible (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G) : Prop :=
  ∀ {d e : ℕ} (f : 𝒜 d) (hd : 0 < d) (g : 𝒜 e) (he : 0 < e)
    (z : away 𝒜 ℳ f) (w : away 𝒜 ℳ g) (V : (AlgebraicGeometry.Proj 𝒜).Opens)
    (hVf : V ≤ AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))
    (hVg : V ≤ AlgebraicGeometry.Proj.basicOpen 𝒜 (g : A)),
    restrict 𝒜 ℳ hVf (awaySection 𝒜 ℳ f hd z) =
        restrict 𝒜 ℳ hVg (awaySection 𝒜 ℳ g he w) →
      G.val.map (homOfLE hVf).op (E f hd z) =
        G.val.map (homOfLE hVg).op (E g he w)

/-- All fraction presentations of a section are used in the covering family. None is
selected from its local representability proof. -/
structure LocalPresentation (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (s : (sheaf 𝒜 ℳ).val.obj (op U)) where
  degree : ℕ
  denominator : 𝒜 degree
  positive : 0 < degree
  le : AlgebraicGeometry.Proj.basicOpen 𝒜 (denominator : A) ≤ U
  fraction : away 𝒜 ℳ denominator
  represents : restrict 𝒜 ℳ le s = awaySection 𝒜 ℳ denominator positive fraction

abbrev chartOpen {U : (AlgebraicGeometry.Proj 𝒜).Opens}
    {s : (sheaf 𝒜 ℳ).val.obj (op U)} (p : LocalPresentation 𝒜 ℳ U s) :=
  AlgebraicGeometry.Proj.basicOpen 𝒜 (p.denominator : A)

/-- Local representability proves that the family indexed by every presentation covers. -/
theorem presentation_cover (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (s : (sheaf 𝒜 ℳ).val.obj (op U)) :
    Sieve.ofArrows _ (fun p : LocalPresentation 𝒜 ℳ U s ↦ homOfLE p.le) ∈
      Opens.grothendieckTopology (AlgebraicGeometry.Proj 𝒜) U := by
  intro x hx
  obtain ⟨d, f, hd, hU, z, hxf, hz⟩ := s.2 ⟨x, hx⟩
  have hrep : restrict 𝒜 ℳ hU s = awaySection 𝒜 ℳ f hd z := by
    apply Subtype.ext
    funext y
    exact hz y
  let p : LocalPresentation 𝒜 ℳ U s := ⟨d, f, hd, hU, z, hrep⟩
  exact ⟨chartOpen 𝒜 ℳ p, homOfLE p.le, Sieve.ofArrows_mk _ _ p, hxf⟩

/-- The target module sheaf supplies its actual type-valued sheaf certificate. -/
theorem typePresheaf_isSheaf (G : (AlgebraicGeometry.Proj 𝒜).Modules) :
    Presheaf.IsSheaf (Opens.grothendieckTopology (AlgebraicGeometry.Proj 𝒜))
      (G.presheaf ⋙ forget AddCommGrpCat) :=
  (Presheaf.isSheaf_iff_isSheaf_forget _ G.presheaf (forget AddCommGrpCat)).mp G.isSheaf

def localFamily (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G)
    (U : (AlgebraicGeometry.Proj 𝒜).Opens) (s : (sheaf 𝒜 ℳ).val.obj (op U))
    (p : LocalPresentation 𝒜 ℳ U s) :
    PUnit.{v + 1} ⟶ (G.presheaf ⋙ forget AddCommGrpCat).obj (op (chartOpen 𝒜 ℳ p)) :=
  TypeCat.ofHom (fun _ ↦ E p.denominator p.positive p.fraction)

theorem localFamily_compatible (G : (AlgebraicGeometry.Proj 𝒜).Modules)
    (E : Family 𝒜 ℳ G) (hE : Compatible 𝒜 ℳ G E)
    (U : (AlgebraicGeometry.Proj 𝒜).Opens) (s : (sheaf 𝒜 ℳ).val.obj (op U))
    ⦃V : (AlgebraicGeometry.Proj 𝒜).Opens⦄ ⦃p q : LocalPresentation 𝒜 ℳ U s⦄
    (a : V ⟶ chartOpen 𝒜 ℳ p) (b : V ⟶ chartOpen 𝒜 ℳ q)
    (_ : a ≫ homOfLE p.le = b ≫ homOfLE q.le) :
    localFamily 𝒜 ℳ G E U s p ≫ (G.presheaf ⋙ forget AddCommGrpCat).map a.op =
      localFamily 𝒜 ℳ G E U s q ≫ (G.presheaf ⋙ forget AddCommGrpCat).map b.op := by
  ext t
  apply hE p.denominator p.positive q.denominator q.positive p.fraction q.fraction V a.le b.le
  rw [← p.represents, ← q.represents]
  rfl

/-- The target sheaf's limit certificate is proved before any particular family or
compatibility proof is supplied. In particular its choice does not depend on `hE`. -/
theorem pairwiseLimit_nonempty {X : TopCat.{v}} (F : TopCat.Presheaf (Type v) X)
    (hF : F.IsSheaf) {I : Type v} (U : I → Opens X) :
    Nonempty (CategoryTheory.Limits.IsLimit (F.mapCone (Pairwise.cocone U).op)) :=
  hF.isSheafPairwiseIntersections U

/-- Use the target sheaf's already proved limit operator on a specified compatible cone.
The only choice is of the limit operator, with the family-independent certificate above. -/
def glueViaLimit {X : TopCat.{v}} (F : TopCat.Presheaf (Type v) X)
    (hF : F.IsSheaf) {I : Type v} (U : I → Opens X)
    (sf : ∀ i, F.obj (op (U i))) (hsf : TopCat.Presheaf.IsCompatible F U sf) :
    F.obj (op (iSup U)) :=
  (CategoryTheory.Limits.Types.isLimitEquivSections
    (pairwiseLimit_nonempty F hF U).some).symm hsf.sectionPairwise

/-- The family-independent limit lift has the prescribed restriction. -/
theorem glueViaLimit_map {X : TopCat.{v}} (F : TopCat.Presheaf (Type v) X)
    (hF : F.IsSheaf) {I : Type v} (U : I → Opens X)
    (sf : ∀ i, F.obj (op (U i))) (hsf : TopCat.Presheaf.IsCompatible F U sf) (i : I) :
    F.map (Opens.leSupr U i).op (glueViaLimit F hF U sf hsf) = sf i := by
  exact CategoryTheory.Limits.Types.isLimitEquivSections_symm_apply
    (pairwiseLimit_nonempty F hF U).some hsf.sectionPairwise (op (Pairwise.single i))

/-- The union of all actual presentation charts is precisely the section's domain. -/
theorem presentation_union (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (s : (sheaf 𝒜 ℳ).val.obj (op U)) :
    (⨆ p : LocalPresentation 𝒜 ℳ U s, chartOpen 𝒜 ℳ p) = U := by
  apply le_antisymm (iSup_le fun p ↦ p.le)
  intro x hx
  obtain ⟨d, f, hd, hU, z, hxf, hz⟩ := s.2 ⟨x, hx⟩
  have hrep : restrict 𝒜 ℳ hU s = awaySection 𝒜 ℳ f hd z := by
    apply Subtype.ext
    funext y
    exact hz y
  exact Opens.mem_iSup.mpr ⟨⟨d, f, hd, hU, z, hrep⟩, hxf⟩

/-- Equality on pairwise intersections supplies only the cone's naturality equations. -/
theorem pairwiseFamily_compatible (G : (AlgebraicGeometry.Proj 𝒜).Modules)
    (E : Family 𝒜 ℳ G) (hE : Compatible 𝒜 ℳ G E)
    (U : (AlgebraicGeometry.Proj 𝒜).Opens) (s : (sheaf 𝒜 ℳ).val.obj (op U)) :
    TopCat.Presheaf.IsCompatible (G.presheaf ⋙ forget AddCommGrpCat)
      (fun p : LocalPresentation 𝒜 ℳ U s ↦ chartOpen 𝒜 ℳ p)
      (fun p ↦ E p.denominator p.positive p.fraction) := by
  intro p q
  exact ConcreteCategory.congr_hom
    (localFamily_compatible 𝒜 ℳ G E hE U s
      (Opens.infLELeft _ _) (Opens.infLERight _ _) (Subsingleton.elim _ _)) PUnit.unit

/-- Glue the explicitly evaluated cone with the target's family-independent limit operator.
No existence or invertibility certificate depending on the fraction compatibility is selected. -/
def app (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G)
    (hE : Compatible 𝒜 ℳ G E) (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (s : (sheaf 𝒜 ℳ).val.obj (op U)) : G.val.obj (op U) :=
  G.val.map (homOfLE (presentation_union 𝒜 ℳ U s).symm.le).op
    (glueViaLimit (G.presheaf ⋙ forget AddCommGrpCat) (typePresheaf_isSheaf 𝒜 G)
      (fun p : LocalPresentation 𝒜 ℳ U s ↦ chartOpen 𝒜 ℳ p)
      (fun p ↦ E p.denominator p.positive p.fraction)
      (pairwiseFamily_compatible 𝒜 ℳ G E hE U s))

/-- The glued value evaluates to every prescribed local fraction value. -/
theorem app_restrict (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G)
    (hE : Compatible 𝒜 ℳ G E) (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (s : (sheaf 𝒜 ℳ).val.obj (op U)) {d : ℕ} (f : 𝒜 d) (hd : 0 < d)
    (hU : AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A) ≤ U) (z : away 𝒜 ℳ f)
    (hz : restrict 𝒜 ℳ hU s = awaySection 𝒜 ℳ f hd z) :
    G.val.map (homOfLE hU).op (app 𝒜 ℳ G E hE U s) = E f hd z := by
  let p : LocalPresentation 𝒜 ℳ U s := ⟨d, f, hd, hU, z, hz⟩
  dsimp only [app]
  rw [← PresheafOfModules.map_comp_apply]
  exact glueViaLimit_map (G.presheaf ⋙ forget AddCommGrpCat) (typePresheaf_isSheaf 𝒜 G)
    (fun p : LocalPresentation 𝒜 ℳ U s ↦ chartOpen 𝒜 ℳ p)
    (fun p ↦ E p.denominator p.positive p.fraction)
    (pairwiseFamily_compatible 𝒜 ℳ G E hE U s) p

/-- Gluing the linear fraction values commutes with addition. -/
theorem app_add (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G)
    (hE : Compatible 𝒜 ℳ G E) (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (s t : (sheaf 𝒜 ℳ).val.obj (op U)) :
    app 𝒜 ℳ G E hE U (s + t) = app 𝒜 ℳ G E hE U s + app 𝒜 ℳ G E hE U t := by
  apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
  intro x hx
  obtain ⟨d, f, hd, hUf, z, hxf, hzs⟩ := s.2 ⟨x, hx⟩
  obtain ⟨e, g, he, hUg, w, hxg, hwt⟩ := t.2 ⟨x, hx⟩
  have hs : restrict 𝒜 ℳ hUf s = awaySection 𝒜 ℳ f hd z := by
    apply Subtype.ext
    funext y
    exact hzs y
  have ht : restrict 𝒜 ℳ hUg t = awaySection 𝒜 ℳ g he w := by
    apply Subtype.ext
    funext y
    exact hwt y
  let b : 𝒜 (d + e) := ⟨(f : A) * g, SetLike.mul_mem_graded f.2 g.2⟩
  have hb : 0 < d + e := by omega
  have hB : AlgebraicGeometry.Proj.basicOpen 𝒜 (b : A) =
      AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A) ⊓
        AlgebraicGeometry.Proj.basicOpen 𝒜 (g : A) := by
    simpa only [b] using AlgebraicGeometry.Proj.basicOpen_mul 𝒜 (f : A) (g : A)
  have hbf : AlgebraicGeometry.Proj.basicOpen 𝒜 (b : A) ≤
      AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A) := by rw [hB]; exact inf_le_left
  have hbg : AlgebraicGeometry.Proj.basicOpen 𝒜 (b : A) ≤
      AlgebraicGeometry.Proj.basicOpen 𝒜 (g : A) := by rw [hB]; exact inf_le_right
  let hBU := hbf.trans hUf
  have hxb : x ∈ AlgebraicGeometry.Proj.basicOpen 𝒜 (b : A) := by
    rw [hB]
    exact ⟨hxf, hxg⟩
  let zB : away 𝒜 ℳ b := homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜
    (nonnegativeGrading ℳ) f.2 hd b.2 hb hbf z
  let wB : away 𝒜 ℳ b := homogeneousLocalizationAwayToAwayDegreeZeroModuleMap 𝒜
    (nonnegativeGrading ℳ) g.2 he b.2 hb hbg w
  have hsB : restrict 𝒜 ℳ hBU s = awaySection 𝒜 ℳ b hb zB := by
    change restrict 𝒜 ℳ hbf (restrict 𝒜 ℳ hUf s) = _
    rw [hs]
    exact awaySectionLinearMap_restriction 𝒜 ℳ f hd b hb hbf z
  have htB : restrict 𝒜 ℳ hBU t = awaySection 𝒜 ℳ b hb wB := by
    change restrict 𝒜 ℳ hbg (restrict 𝒜 ℳ hUg t) = _
    rw [ht]
    exact awaySectionLinearMap_restriction 𝒜 ℳ g he b hb hbg w
  have hstB : restrict 𝒜 ℳ hBU (s + t) = awaySection 𝒜 ℳ b hb (zB + wB) := by
    rw [restrict_add, hsB, htB, awaySection_add]
  refine ⟨AlgebraicGeometry.Proj.basicOpen 𝒜 (b : A), hBU, hxb, ?_⟩
  change G.val.map (homOfLE hBU).op (app 𝒜 ℳ G E hE U (s + t)) =
    G.val.map (homOfLE hBU).op (app 𝒜 ℳ G E hE U s + app 𝒜 ℳ G E hE U t)
  calc
    _ = E b hb (zB + wB) := app_restrict 𝒜 ℳ G E hE U (s + t) b hb hBU _ hstB
    _ = E b hb zB + E b hb wB := (E b hb).map_add _ _
    _ = G.val.map (homOfLE hBU).op (app 𝒜 ℳ G E hE U s) +
        G.val.map (homOfLE hBU).op (app 𝒜 ℳ G E hE U t) := by
      rw [app_restrict 𝒜 ℳ G E hE U s b hb hBU _ hsB,
        app_restrict 𝒜 ℳ G E hE U t b hb hBU _ htB]
    _ = _ := ((G.val.map (homOfLE hBU).op).hom.map_add _ _).symm

/-- Gluing the linear fraction values commutes with structure-sheaf scalars. -/
theorem app_smul (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G)
    (hE : Compatible 𝒜 ℳ G E) (U : (AlgebraicGeometry.Proj 𝒜).Opens)
    (r : (AlgebraicGeometry.Proj 𝒜).presheaf.obj (op U))
    (s : (sheaf 𝒜 ℳ).val.obj (op U)) :
    app 𝒜 ℳ G E hE U (r • s) = r • app 𝒜 ℳ G E hE U s := by
  apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
  intro x hx
  obtain ⟨d, f, hd, hV, z, hxf, hz⟩ := s.2 ⟨x, hx⟩
  have hs : restrict 𝒜 ℳ hV s = awaySection 𝒜 ℳ f hd z := by
    apply Subtype.ext
    funext y
    exact hz y
  let e := AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd
  let rV := (AlgebraicGeometry.Proj 𝒜).presheaf.map (homOfLE hV).op r
  let q := e.inv rV
  have hq : e.hom q = rV := ConcreteCategory.congr_hom e.inv_hom_id rV
  have hrs : restrict 𝒜 ℳ hV (r • s) = awaySection 𝒜 ℳ f hd (q • z) := by
    rw [restrict_smul, hs, awaySection_smul]
    change rV • awaySection 𝒜 ℳ f hd z = e.hom q • awaySection 𝒜 ℳ f hd z
    rw [hq]
  refine ⟨AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A), hV, hxf, ?_⟩
  change G.val.map (homOfLE hV).op (app 𝒜 ℳ G E hE U (r • s)) =
    G.val.map (homOfLE hV).op (r • app 𝒜 ℳ G E hE U s)
  calc
    _ = E f hd (q • z) := app_restrict 𝒜 ℳ G E hE U (r • s) f hd hV _ hrs
    _ = q • E f hd z := (E f hd).map_smul q z
    _ = rV • G.val.map (homOfLE hV).op (app 𝒜 ℳ G E hE U s) := by
      rw [app_restrict 𝒜 ℳ G E hE U s f hd hV _ hs]
      change e.hom q • E f hd z = rV • E f hd z
      rw [hq]
    _ = _ := ((G.val.map (homOfLE hV).op).hom.map_smul r _).symm

/-- The glued value commutes with open restriction. -/
theorem app_naturality (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G)
    (hE : Compatible 𝒜 ℳ G E) {U V : (AlgebraicGeometry.Proj 𝒜).Opens}
    (hVU : V ≤ U) (s : (sheaf 𝒜 ℳ).val.obj (op U)) :
    G.val.map (homOfLE hVU).op (app 𝒜 ℳ G E hE U s) =
      app 𝒜 ℳ G E hE V (restrict 𝒜 ℳ hVU s) := by
  apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
  intro x hx
  obtain ⟨d, f, hd, hV, z, hxf, hz⟩ := (restrict 𝒜 ℳ hVU s).2 ⟨x, hx⟩
  have hrep : restrict 𝒜 ℳ hV (restrict 𝒜 ℳ hVU s) = awaySection 𝒜 ℳ f hd z := by
    apply Subtype.ext
    funext y
    exact hz y
  have hrepU : restrict 𝒜 ℳ (hV.trans hVU) s = awaySection 𝒜 ℳ f hd z := hrep
  refine ⟨AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A), hV, hxf, ?_⟩
  change (G.val.map (homOfLE hV).op)
      ((G.val.map (homOfLE hVU).op) (app 𝒜 ℳ G E hE U s)) =
    (G.val.map (homOfLE hV).op) (app 𝒜 ℳ G E hE V (restrict 𝒜 ℳ hVU s))
  rw [← PresheafOfModules.map_comp_apply]
  exact (app_restrict 𝒜 ℳ G E hE U s f hd (hV.trans hVU) z hrepU).trans
    (app_restrict 𝒜 ℳ G E hE V (restrict 𝒜 ℳ hVU s) f hd hV z hrep).symm

/-- The associated-module sheaf morphism determined by compatible linear fraction values. -/
def hom (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G)
    (hE : Compatible 𝒜 ℳ G E) : sheaf 𝒜 ℳ ⟶ G where
  val :=
    { app := fun U ↦ ModuleCat.ofHom
        { toFun := app 𝒜 ℳ G E hE U.unop
          map_add' := app_add 𝒜 ℳ G E hE U.unop
          map_smul' := app_smul 𝒜 ℳ G E hE U.unop }
      naturality := by
        intro U V i
        ext s
        exact (app_naturality 𝒜 ℳ G E hE i.unop.le s).symm }

/-- Computation of the actual sheaf morphism on every standard-open fraction section. -/
theorem hom_awaySection (G : (AlgebraicGeometry.Proj 𝒜).Modules) (E : Family 𝒜 ℳ G)
    (hE : Compatible 𝒜 ℳ G E) {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (z : away 𝒜 ℳ f) :
    (hom 𝒜 ℳ G E hE).val.app (op (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)))
        (awaySection 𝒜 ℳ f hd z) = E f hd z := by
  let U := AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)
  let s := awaySection 𝒜 ℳ f hd z
  have hs : restrict 𝒜 ℳ (show U ≤ U from le_rfl) s = s := by
    apply Subtype.ext
    funext y
    rfl
  have h := app_restrict 𝒜 ℳ G E hE U s f hd le_rfl z hs
  have hi : G.val.map (homOfLE (show U ≤ U from le_rfl)).op (app 𝒜 ℳ G E hE U s) =
      app 𝒜 ℳ G E hE U s :=
    ConcreteCategory.congr_hom (G.presheaf.map_id (op U)) _
  exact hi.symm.trans h

/-- A map from the associated sheaf is determined by its values on fraction sections.
This is the separatedness half of fraction gluing. -/
theorem hom_ext (G : (AlgebraicGeometry.Proj 𝒜).Modules)
    (H K : sheaf 𝒜 ℳ ⟶ G)
    (h : ∀ {d : ℕ} (f : 𝒜 d) (hd : 0 < d) (z : away 𝒜 ℳ f),
      H.val.app (op (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)))
          (awaySection 𝒜 ℳ f hd z) =
        K.val.app (op (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A)))
          (awaySection 𝒜 ℳ f hd z)) : H = K := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext s
  apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
  intro x hx
  obtain ⟨d, f, hd, hV, z, hxf, hz⟩ := s.2 ⟨x, hx⟩
  have hs : restrict 𝒜 ℳ hV s = awaySection 𝒜 ℳ f hd z := by
    apply Subtype.ext
    funext y
    exact hz y
  refine ⟨AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A), hV, hxf, ?_⟩
  change G.val.map (homOfLE hV).op (H.val.app U s) =
    G.val.map (homOfLE hV).op (K.val.app U s)
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  change H.val.app _ (restrict 𝒜 ℳ hV s) = K.val.app _ (restrict 𝒜 ℳ hV s)
  rw [hs]
  exact h f hd z

/-- Evaluate an actual sheaf map on all standard-open fractions. -/
def familyOfHom (G : (AlgebraicGeometry.Proj 𝒜).Modules)
    (H : sheaf 𝒜 ℳ ⟶ G) : Family 𝒜 ℳ G :=
  fun f hd ↦ (awaySectionHom 𝒜 ℳ f hd ≫
    (ModuleCat.restrictScalars
      (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 (f : A) f.2 hd).hom.hom).map
        (H.val.app (op (AlgebraicGeometry.Proj.basicOpen 𝒜 (f : A))))).hom

theorem familyOfHom_compatible (G : (AlgebraicGeometry.Proj 𝒜).Modules)
    (H : sheaf 𝒜 ℳ ⟶ G) : Compatible 𝒜 ℳ G (familyOfHom 𝒜 ℳ G H) := by
  intro d e f hd g he z w V hVf hVg h
  change G.val.map (homOfLE hVf).op
      (H.val.app _ (awaySection 𝒜 ℳ f hd z)) =
    G.val.map (homOfLE hVg).op (H.val.app _ (awaySection 𝒜 ℳ g he w))
  rw [← PresheafOfModules.naturality_apply, ← PresheafOfModules.naturality_apply]
  exact congrArg (H.val.app (op V)) h

/-- Gluing the fraction evaluations recovers the original map. Together with
`hom_awaySection`, this gives both inverse laws without choosing a sheaf morphism. -/
theorem hom_familyOfHom (G : (AlgebraicGeometry.Proj 𝒜).Modules)
    (H : sheaf 𝒜 ℳ ⟶ G) :
    hom 𝒜 ℳ G (familyOfHom 𝒜 ℳ G H) (familyOfHom_compatible 𝒜 ℳ G H) = H := by
  apply hom_ext 𝒜 ℳ G
  intro d f hd z
  exact hom_awaySection 𝒜 ℳ G (familyOfHom 𝒜 ℳ G H)
    (familyOfHom_compatible 𝒜 ℳ G H) f hd z

/-- Adjunction turns the actual sheaf morphism into the specified pullback morphism. -/
def pullbackHom {Y : AlgebraicGeometry.Scheme.{v}} (f : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (F : Y.Modules) (E : Family 𝒜 ℳ ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj F))
    (hE : Compatible 𝒜 ℳ ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj F) E) :
    (AlgebraicGeometry.Scheme.Modules.pullback f).obj (sheaf 𝒜 ℳ) ⟶ F :=
  ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (sheaf 𝒜 ℳ) F).symm
      (hom 𝒜 ℳ ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj F) E hE)

/-- The adjunct of the constructed pullback map is exactly the fraction-glued sheaf map. -/
@[simp]
theorem adjunct_pullbackHom {Y : AlgebraicGeometry.Scheme.{v}} (f : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (F : Y.Modules) (E : Family 𝒜 ℳ ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj F))
    (hE : Compatible 𝒜 ℳ ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj F) E) :
    (AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
        (pullbackHom 𝒜 ℳ f F E hE) =
      hom 𝒜 ℳ ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj F) E hE :=
  Equiv.apply_symm_apply _ _

end FractionGluing

end AlgebraicGeometry.Proj.AssociatedModule
