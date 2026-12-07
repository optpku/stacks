module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation.AffineCharts
public import Mathlib.AlgebraicGeometry.Gluing

/-!
# Finite overlap descent for finite-presentation objects

The opens here are opens of the actual base changes of the specified stage
charts. Their comparisons are equalities of inverse-image opens along the
specified limit cone, not arbitrary isomorphisms of schemes.

This is the open-subscheme part of the gluing argument in Stacks, Tag 01ZM.
It is independent of the general object-descent statement in the facade.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Limit.FinitePresentation

/-!
The next structure is deliberately data-only at its morphism fields.  The
equations are separate `Prop` fields, so a caller can provide the canonical
transition maps first and discharge the gluing laws independently.  This is
the boundary needed by the finite-presentation descent argument: no glued
scheme is manufactured by choosing a witness of an existence proposition.
-/

structure ExplicitSchemeGlueData (J : Type u) where
  U : J → Scheme.{u}
  V : J × J → Scheme.{u}
  f : ∀ i j, V (i, j) ⟶ U i
  t : ∀ i j, V (i, j) ⟶ V (j, i)
  t' : ∀ i j k, pullback (f i j) (f i k) ⟶ pullback (f j k) (f j i)
  f_open : ∀ i j, IsOpenImmersion (f i j)
  f_id : ∀ i, IsIso (f i i)
  t_id : ∀ i, t i i = 𝟙 _
  t_fac : ∀ i j k, t' i j k ≫ pullback.snd _ _ =
    pullback.fst _ _ ≫ t i j
  cocycle : ∀ i j k, t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _

namespace ExplicitSchemeGlueData

noncomputable def toSchemeGlueData {J : Type u} (G : ExplicitSchemeGlueData J) :
    Scheme.GlueData.{u} where
  toGlueData :=
    { J := J
      U := G.U
      V := G.V
      f := G.f
      f_mono := fun i j ↦ by
        letI := G.f_open i j
        infer_instance
      f_hasPullback := fun i j k ↦ by
        letI := G.f_open i j
        letI := G.f_open i k
        infer_instance
      f_id := G.f_id
      t := G.t
      t_id := G.t_id
      t' := G.t'
      t_fac := G.t_fac
      cocycle := G.cocycle }
  f_open := G.f_open

abbrev glued {J : Type u} (G : ExplicitSchemeGlueData J) : Scheme.{u} :=
  G.toSchemeGlueData.glued

abbrev ι {J : Type u} (G : ExplicitSchemeGlueData J) (i : J) :
    G.U i ⟶ G.glued := G.toSchemeGlueData.ι i

def over {J : Type u} (G : ExplicitSchemeGlueData J)
    {S : Scheme.{u}} (q : G.glued ⟶ S) : Over S :=
  Over.mk q

@[simp]
theorem glued_ι {J : Type u} (G : ExplicitSchemeGlueData J) (i : J) :
    G.ι i = G.toSchemeGlueData.ι i := rfl

end ExplicitSchemeGlueData

/- The canonical pullback lift used to turn a target map into an over-map. -/
def stagePullbackMap {S T : Scheme.{u}} {A B : Over S} (f : T ⟶ S)
    (g : pullback A.hom f ⟶ B.left)
    (hg : g ≫ B.hom = pullback.snd A.hom f ≫ f) :
    (Over.pullback f).obj A ⟶ (Over.pullback f).obj B :=
  Over.homMk
    (pullback.lift g (pullback.snd A.hom f) hg)
    (by exact pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
theorem stagePullbackMap_fst {S T : Scheme.{u}} {A B : Over S} (f : T ⟶ S)
    (g : pullback A.hom f ⟶ B.left)
    (hg : g ≫ B.hom = pullback.snd A.hom f ≫ f) :
    (stagePullbackMap f g hg).left ≫ pullback.fst B.hom f = g :=
  pullback.lift_fst _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Turn the finite family of target maps supplied by
`exists_hom_to_stageTarget_finite` into actual morphisms in the over
categories at one common stage. The construction is the canonical
pullback lift; no witness of a new existence proposition is used as data. -/
theorem exists_stage_pullback_maps_finite
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    [∀ j : I, CompactSpace (D.obj j)] [∀ j : I, QuasiSeparatedSpace (D.obj j)]
    {ι : Type v} [Finite ι] (i : I) (A B : ι → Over (D.obj i))
    [∀ a, QuasiCompact (A a).hom] [∀ a, QuasiSeparated (A a).hom]
    [∀ a, LocallyOfFinitePresentation (B a).hom]
    (φ : ∀ a, (Over.pullback (c.π.app i)).obj (A a) ⟶
      (Over.pullback (c.π.app i)).obj (B a)) :
    ∃ (j : Over i), Nonempty (∀ a,
      (Over.pullback (D.map j.hom)).obj (A a) ⟶
        (Over.pullback (D.map j.hom)).obj (B a)) := by
  obtain ⟨j, g, hall⟩ := exists_hom_to_stageTarget_finite D c hc i A B φ
  exact ⟨j, ⟨fun a ↦
    stagePullbackMap (D.map j.hom)
      ((pullbackSymmetry (A a).hom (D.map j.hom)).hom ≫ g a) (by
        calc
          ((pullbackSymmetry (A a).hom (D.map j.hom)).hom ≫ g a) ≫ (B a).hom =
              (pullbackSymmetry (A a).hom (D.map j.hom)).hom ≫
                (pullback.snd (D.map j.hom) (A a).hom ≫ (A a).hom) := by
                  rw [Category.assoc, (hall a).1]
                  rfl
          _ = pullback.fst (A a).hom (D.map j.hom) ≫ (A a).hom := by
                rw [← Category.assoc, pullbackSymmetry_hom_comp_snd]
          _ = pullback.snd (A a).hom (D.map j.hom) ≫ D.map j.hom :=
                pullback.condition)⟩⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite morphism descent retaining the equation to the specified limit
map. This equation is needed to descend the inverse and cocycle relations. -/
theorem exists_stage_pullback_maps_finite_with_projection
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    [∀ j : I, CompactSpace (D.obj j)] [∀ j : I, QuasiSeparatedSpace (D.obj j)]
    {ι : Type v} [Finite ι] (i : I) (A B : ι → Over (D.obj i))
    [∀ a, QuasiCompact (A a).hom] [∀ a, QuasiSeparated (A a).hom]
    [∀ a, LocallyOfFinitePresentation (B a).hom]
    (φ : ∀ a, (Over.pullback (c.π.app i)).obj (A a) ⟶
      (Over.pullback (c.π.app i)).obj (B a)) :
    ∃ (j : Over i) (t : ∀ a,
      (Over.pullback (D.map j.hom)).obj (A a) ⟶
        (Over.pullback (D.map j.hom)).obj (B a)), ∀ a,
      ((baseChangeCone D i (A a) c).π.app j).left ≫
          (pullbackSymmetry (D.map j.hom) (A a).hom).hom ≫
          (t a).left ≫ pullback.fst (B a).hom (D.map j.hom) =
        (pullbackSymmetry (c.π.app i) (A a).hom).hom ≫
          (φ a).left ≫ pullback.fst (B a).hom (c.π.app i) := by
  obtain ⟨j, g, hall⟩ := exists_hom_to_stageTarget_finite D c hc i A B φ
  have hg (a) :
      ((pullbackSymmetry (A a).hom (D.map j.hom)).hom ≫ g a) ≫ (B a).hom =
        pullback.snd (A a).hom (D.map j.hom) ≫ D.map j.hom := by
    rw [Category.assoc, (hall a).1]
    change (pullbackSymmetry (A a).hom (D.map j.hom)).hom ≫
      (pullback.snd (D.map j.hom) (A a).hom ≫ (A a).hom) = _
    rw [← Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.condition]
  refine ⟨j, fun a ↦ stagePullbackMap (D.map j.hom)
    ((pullbackSymmetry (A a).hom (D.map j.hom)).hom ≫ g a) (hg a), fun a ↦ ?_⟩
  simpa only [Category.assoc, stagePullbackMap_fst, pullbackSymmetry_hom_swap_assoc] using
    (hall a).2

/- The pullback lift that supplies the `t′` field once the canonical first
projection into the third overlap has been constructed. -/
def stageTripleMap {J : Type u} {U : J → Scheme.{u}}
    {V : J × J → Scheme.{u}}
    (f : ∀ i j, V (i, j) ⟶ U i)
    (t : ∀ i j, V (i, j) ⟶ V (j, i))
    (i j k : J)
    (q : pullback (f i j) (f i k) ⟶ V (j, k))
    (hq : q ≫ f j k = pullback.fst (f i j) (f i k) ≫ t i j ≫ f j i) :
    pullback (f i j) (f i k) ⟶ pullback (f j k) (f j i) :=
  pullback.lift q (pullback.fst (f i j) (f i k) ≫ t i j) (by
    rw [hq]
    simp)

@[reassoc (attr := simp)]
theorem stageTripleMap_fst {J : Type u} {U : J → Scheme.{u}}
    {V : J × J → Scheme.{u}}
    (f : ∀ i j, V (i, j) ⟶ U i)
    (t : ∀ i j, V (i, j) ⟶ V (j, i))
    (i j k : J)
    (q : pullback (f i j) (f i k) ⟶ V (j, k))
    (hq : q ≫ f j k = pullback.fst (f i j) (f i k) ≫ t i j ≫ f j i) :
    stageTripleMap f t i j k q hq ≫ pullback.fst (f j k) (f j i) = q :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem stageTripleMap_snd {J : Type u} {U : J → Scheme.{u}}
    {V : J × J → Scheme.{u}}
    (f : ∀ i j, V (i, j) ⟶ U i)
    (t : ∀ i j, V (i, j) ⟶ V (j, i))
    (i j k : J)
    (q : pullback (f i j) (f i k) ⟶ V (j, k))
    (hq : q ≫ f j k = pullback.fst (f i j) (f i k) ≫ t i j ≫ f j i) :
    stageTripleMap f t i j k q hq ≫ pullback.snd (f j k) (f j i) =
      pullback.fst (f i j) (f i k) ≫ t i j :=
  pullback.lift_snd _ _ _

section ChartTransitions

variable {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
variable [IsOpenImmersion a] [IsOpenImmersion b]

/-- The overlap in the first of two specified open charts. -/
abbrev chartOverlap : A.Opens := a ⁻¹ᵁ b.opensRange

/-- Both presentations of an overlap have the intersection as their range in `X`. -/
theorem chartOverlap_range :
    Set.range ((chartOverlap a b).ι ≫ a) = Set.range a ∩ Set.range b := by
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Scheme.Opens.range_ι, Opens.map_coe, Scheme.Hom.coe_opensRange,
    Set.image_preimage_eq_inter_range, Set.inter_comm]

/-- The canonical change of charts on an overlap. Both directions are the
open-immersion lift of the same map into `X`, rather than inverses selected
from a later invertibility assertion. -/
def chartOverlapIso : (chartOverlap a b).toScheme ≅ (chartOverlap b a).toScheme :=
  IsOpenImmersion.isoOfRangeEq ((chartOverlap a b).ι ≫ a)
    ((chartOverlap b a).ι ≫ b) (by
      rw [chartOverlap_range, chartOverlap_range, Set.inter_comm])

@[reassoc (attr := simp)]
theorem chartOverlapIso_hom_fac :
    (chartOverlapIso a b).hom ≫ (chartOverlap b a).ι ≫ b =
      (chartOverlap a b).ι ≫ a :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

@[reassoc (attr := simp)]
theorem chartOverlapIso_inv_fac :
    (chartOverlapIso a b).inv ≫ (chartOverlap a b).ι ≫ a =
      (chartOverlap b a).ι ≫ b :=
  IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _

theorem chartOverlapIso_hom_unique (t : (chartOverlap a b).toScheme ⟶
    (chartOverlap b a).toScheme)
    (ht : t ≫ (chartOverlap b a).ι ≫ b = (chartOverlap a b).ι ≫ a) :
    t = (chartOverlapIso a b).hom := by
  apply (cancel_mono ((chartOverlap b a).ι ≫ b)).mp
  simpa only [Category.assoc, chartOverlapIso_hom_fac] using ht

@[simp]
theorem chartOverlapIso_hom_reverse :
    (chartOverlapIso a b).hom ≫ (chartOverlapIso b a).hom = 𝟙 _ := by
  apply (cancel_mono ((chartOverlap a b).ι ≫ a)).mp
  simp

@[simp]
theorem chartOverlapIso_hom_self : (chartOverlapIso a a).hom = 𝟙 _ := by
  apply (cancel_mono ((chartOverlap a a).ι ≫ a)).mp
  simp

/-- The triple-overlap landing equality, anchored to the maps into `X`. -/
theorem chartOverlapIso_preimage {C : Scheme.{u}} (d : C ⟶ X)
    [IsOpenImmersion d] :
    (chartOverlapIso a b).hom ⁻¹ᵁ
        ((chartOverlap b a).ι ⁻¹ᵁ chartOverlap b d) =
      (chartOverlap a b).ι ⁻¹ᵁ chartOverlap a d := by
  change (chartOverlapIso a b).hom ⁻¹ᵁ
      ((chartOverlap b a).ι ⁻¹ᵁ (b ⁻¹ᵁ d.opensRange)) =
    (chartOverlap a b).ι ⁻¹ᵁ (a ⁻¹ᵁ d.opensRange)
  simp only [← Scheme.Hom.comp_preimage, chartOverlapIso_hom_fac]

/-- The two overlap inclusions form the actual pullback of the chart maps. -/
theorem chartOverlap_isPullback :
    IsPullback (chartOverlap a b).ι
      ((chartOverlapIso a b).hom ≫ (chartOverlap b a).ι) a b :=
  (IsOpenImmersion.isPullback
    ((chartOverlapIso a b).hom ≫ (chartOverlap b a).ι) (chartOverlap a b).ι b a
    (chartOverlapIso_hom_fac a b).symm
    (by simp only [Scheme.Opens.opensRange_ι])).flip

end ChartTransitions

section TripleTransitions

variable {X A B C : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X) (d : C ⟶ X)
variable [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion d]

/-- The first projection of the canonical rotation of a triple overlap.
Its landing condition follows from the two projections into the first chart. -/
def chartTripleOverlapMap :
    pullback (chartOverlap a b).ι (chartOverlap a d).ι ⟶
      (chartOverlap b d).toScheme := by
  let p := pullback.fst (chartOverlap a b).ι (chartOverlap a d).ι
  let q := pullback.snd (chartOverlap a b).ι (chartOverlap a d).ι
  let g := p ≫ (chartOverlapIso a b).hom ≫ (chartOverlap b a).ι
  refine IsOpenImmersion.lift (chartOverlap b d).ι g ?_
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  change b (g z) ∈ d.opensRange
  have hg : g ≫ b = q ≫ (chartOverlap a d).ι ≫ a := by
    dsimp [g, p, q]
    rw [Category.assoc, Category.assoc, chartOverlapIso_hom_fac,
      ← Category.assoc, pullback.condition, Category.assoc]
  rw [← Scheme.Hom.comp_apply, hg]
  change a (q z).val ∈ d.opensRange
  exact (q z).property

@[reassoc (attr := simp)]
theorem chartTripleOverlapMap_ι :
    chartTripleOverlapMap a b d ≫ (chartOverlap b d).ι =
      pullback.fst (chartOverlap a b).ι (chartOverlap a d).ι ≫
        (chartOverlapIso a b).hom ≫ (chartOverlap b a).ι :=
  IsOpenImmersion.lift_fac _ _ _

/-- The canonical rotation of an actual triple chart overlap. -/
def chartTripleTransition :
    pullback (chartOverlap a b).ι (chartOverlap a d).ι ⟶
      pullback (chartOverlap b d).ι (chartOverlap b a).ι :=
  pullback.lift (chartTripleOverlapMap a b d)
    (pullback.fst (chartOverlap a b).ι (chartOverlap a d).ι ≫
      (chartOverlapIso a b).hom) (by simp)

@[reassoc (attr := simp)]
theorem chartTripleTransition_fst :
    chartTripleTransition a b d ≫ pullback.fst _ _ = chartTripleOverlapMap a b d :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem chartTripleTransition_snd :
    chartTripleTransition a b d ≫ pullback.snd _ _ =
      pullback.fst (chartOverlap a b).ι (chartOverlap a d).ι ≫
        (chartOverlapIso a b).hom :=
  pullback.lift_snd _ _ _

@[reassoc (attr := simp)]
theorem chartTripleTransition_to_X :
    chartTripleTransition a b d ≫ pullback.fst _ _ ≫ (chartOverlap b d).ι ≫ b =
      pullback.fst (chartOverlap a b).ι (chartOverlap a d).ι ≫
        (chartOverlap a b).ι ≫ a := by
  simp

/-- The triple-overlap cocycle is an equality of the specified lifts.
Cancellation is possible because every overlap map into `X` is a monomorphism. -/
theorem chartTripleTransition_cocycle :
    chartTripleTransition a b d ≫ chartTripleTransition b d a ≫
      chartTripleTransition d a b = 𝟙 _ := by
  apply (cancel_mono (pullback.fst (chartOverlap a b).ι (chartOverlap a d).ι ≫
    (chartOverlap a b).ι ≫ a)).mp
  simp

end TripleTransitions

/-- The actual gluing datum of specified open charts, written using the
inverse-image opens that occur in finite-presentation descent. No covering
assumption is needed to construct the gluing datum. -/
def chartGlueData {J : Type u} {X : Scheme.{u}} {A : J → Scheme.{u}}
    (a : ∀ i, A i ⟶ X) [∀ i, IsOpenImmersion (a i)] : Scheme.GlueData.{u} where
  J := J
  U := A
  V := fun p ↦ (chartOverlap (a p.1) (a p.2)).toScheme
  f i j := (chartOverlap (a i) (a j)).ι
  f_id i := by
    change IsIso (a i ⁻¹ᵁ (a i).opensRange).ι
    rw [Scheme.Hom.preimage_opensRange]
    exact (A i).topIso.isIso_hom
  t i j := (chartOverlapIso (a i) (a j)).hom
  t_id i := chartOverlapIso_hom_self (a i)
  t' i j k := chartTripleTransition (a i) (a j) (a k)
  t_fac i j k := chartTripleTransition_snd (a i) (a j) (a k)
  cocycle i j k := chartTripleTransition_cocycle (a i) (a j) (a k)
  f_open i j := inferInstance

section ChartGluingComparison

variable {J : Type u} {X : Scheme.{u}} {A : J → Scheme.{u}}
variable (a : ∀ i, A i ⟶ X) [∀ i, IsOpenImmersion (a i)]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical map from the gluing of the specified chart overlaps. -/
def chartGlueToOriginal : (chartGlueData a).glued ⟶ X := by
  fapply Multicoequalizer.desc
  · exact a
  rintro ⟨i, j⟩
  change (chartOverlap (a i) (a j)).ι ≫ a i =
    ((chartOverlapIso (a i) (a j)).hom ≫ (chartOverlap (a j) (a i)).ι) ≫ a j
  simpa only [Category.assoc] using (chartOverlapIso_hom_fac (a i) (a j)).symm

@[reassoc (attr := simp)]
theorem chartGlueToOriginal_ι (i : J) :
    (chartGlueData a).ι i ≫ chartGlueToOriginal a = a i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The open cover with the given charts and the given covering proof. -/
def chartOpenCover (hcover : ∀ x : X, ∃ i y, a i y = x) : X.OpenCover where
  I₀ := J
  X := A
  f := a
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨hcover, inferInstance⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison is glued from the actual chart inclusions. -/
def chartOriginalToGlue (hcover : ∀ x : X, ∃ i y, a i y = x) :
    X ⟶ (chartGlueData a).glued :=
  (chartOpenCover a hcover).glueMorphisms (fun i ↦ (chartGlueData a).ι i) (by
    intro i j
    let h := chartOverlap_isPullback (a i) (a j)
    change pullback.fst (a i) (a j) ≫ (chartGlueData a).ι i =
      pullback.snd (a i) (a j) ≫ (chartGlueData a).ι j
    rw [← h.isoPullback_inv_fst, ← h.isoPullback_inv_snd]
    have hc := (chartGlueData a).glue_condition i j
    change (chartOverlapIso (a i) (a j)).hom ≫ (chartOverlap (a j) (a i)).ι ≫
      (chartGlueData a).ι j = (chartOverlap (a i) (a j)).ι ≫ (chartGlueData a).ι i at hc
    simpa only [Category.assoc] using congrArg (fun m ↦ h.isoPullback.inv ≫ m) hc.symm)

@[reassoc (attr := simp)]
theorem chartOriginalToGlue_ι (hcover : ∀ x : X, ∃ i y, a i y = x) (i : J) :
    a i ≫ chartOriginalToGlue a hcover = (chartGlueData a).ι i :=
  (chartOpenCover a hcover).ι_glueMorphisms _ _ i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Gluing the actual overlaps of an open chart cover recovers the original
scheme. The inverse is the morphism glued above, with both inverse laws
proved by the corresponding chart cover. -/
def chartGlueIso (hcover : ∀ x : X, ∃ i y, a i y = x) :
    (chartGlueData a).glued ≅ X where
  hom := chartGlueToOriginal a
  inv := chartOriginalToGlue a hcover
  hom_inv_id := by
    apply (chartGlueData a).openCover.hom_ext
    intro i
    change (chartGlueData a).ι i ≫ _ = (chartGlueData a).ι i ≫ 𝟙 _
    rw [← Category.assoc, chartGlueToOriginal_ι, Category.comp_id]
    exact chartOriginalToGlue_ι a hcover i
  inv_hom_id := by
    apply (chartOpenCover a hcover).hom_ext
    intro i
    change a i ≫ _ = a i ≫ 𝟙 _
    rw [← Category.assoc, chartOriginalToGlue_ι a hcover i,
      chartGlueToOriginal_ι, Category.comp_id]

/-- The same specified comparison over any given base. Its structure map
is the canonical glued map followed by the original structure map. -/
def chartGlueIsoOver {S : Scheme.{u}} (x : X ⟶ S)
    (hcover : ∀ x : X, ∃ i y, a i y = x) :
    Over.mk (chartGlueToOriginal a ≫ x) ≅ Over.mk x :=
  Over.isoMk (chartGlueIso a hcover) rfl

end ChartGluingComparison

/-- A specified isomorphism onto an open chart gives exactly that open as
the range of the chart map into the original scheme. -/
theorem chartMap_opensRange {X A : Scheme.{u}} (U : X.Opens)
    (r : A ⟶ U.toScheme) [IsIso r] : (r ≫ U.ι).opensRange = U := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_of_isIso,
    Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]

/-- The chart maps supplied by affine model descent cover the original
scheme, including the case where it and the index type are empty. -/
theorem chartMaps_cover {J : Type u} {X : Scheme.{u}} {A : J → Scheme.{u}}
    (U : J → X.Opens) (r : ∀ i, A i ⟶ (U i).toScheme) [∀ i, IsIso (r i)]
    (hU : IsOpenCover U) : ∀ x : X, ∃ i y, (r i ≫ (U i).ι) y = x := by
  intro x
  obtain ⟨i, hi⟩ := hU.exists_mem x
  obtain ⟨y, hy⟩ := (r i).homeomorph.surjective ⟨x, hi⟩
  change (r i) y = ⟨x, hi⟩ at hy
  refine ⟨i, y, ?_⟩
  rw [Scheme.Hom.comp_apply, hy]
  rfl

/-- The range of an overlap inclusion is the intersection of the two
chart ranges in the glued scheme. -/
theorem glueOverlap_range (G : Scheme.GlueData.{u}) (i j : G.J) :
    Set.range (G.f i j ≫ G.ι i) = Set.range (G.ι i) ∩ Set.range (G.ι j) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨⟨G.f i j z, (Scheme.Hom.comp_apply _ _ _).symm⟩,
      ⟨(G.t i j ≫ G.f j i) z, ?_⟩⟩
    rw [← Scheme.Hom.comp_apply, Category.assoc, G.glue_condition]
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    obtain ⟨w, hw, _⟩ := (G.ι_eq_iff i j y z).mp (hy.trans hz.symm)
    exact ⟨w, by rw [Scheme.Hom.comp_apply, hw, hy]⟩

/-- Affine charts with quasi-compact pairwise overlaps glue to a
quasi-separated scheme. This uses the actual overlap schemes of the
mathlib gluing datum, rather than an auxiliary separation certificate. -/
theorem glue_quasiSeparatedSpace (G : Scheme.GlueData.{u})
    [∀ i, IsAffine (G.U i)] [∀ p, CompactSpace (G.V p)] :
    QuasiSeparatedSpace G.glued := by
  let U (i : G.J) := (G.ι i).opensRange
  have hU : IsOpenCover U := by
    apply IsOpenCover.mk
    apply top_le_iff.mp
    intro x _
    obtain ⟨i, y, rfl⟩ := G.ι_jointly_surjective x
    exact Opens.mem_iSup.mpr ⟨i, ⟨y, rfl⟩⟩
  apply Scheme.quasiSeparatedSpace_of_isOpenCover U hU
    (fun i ↦ isAffineOpen_opensRange (G.ι i))
  intro i j
  change IsCompact (Set.range (G.ι i) ∩ Set.range (G.ι j))
  rw [← glueOverlap_range]
  exact isCompact_range (G.f i j ≫ G.ι i).continuous

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite affine gluing with quasi-compact overlaps preserves finite
presentation over a quasi-separated base. The local finite-presentation
condition is checked on the given chart inclusions. -/
theorem glue_finitePresentation (G : Scheme.GlueData.{u}) {S : Scheme.{u}}
    [Finite G.J] [∀ i, IsAffine (G.U i)] [∀ p, CompactSpace (G.V p)]
    [QuasiSeparatedSpace S] (q : G.glued ⟶ S)
    (hq : ∀ i, LocallyOfFinitePresentation (G.ι i ≫ q)) :
    Scheme.Hom.FinitePresentation q := by
  letI : Finite G.openCover.I₀ := inferInstanceAs (Finite G.J)
  letI (i : G.openCover.I₀) : CompactSpace (G.openCover.X i) :=
    inferInstanceAs (CompactSpace (G.U i))
  letI : CompactSpace G.glued := G.openCover.compactSpace
  letI : QuasiSeparatedSpace G.glued := glue_quasiSeparatedSpace G
  haveI : LocallyOfFinitePresentation q :=
    (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
      G.openCover).mpr hq
  infer_instance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Glue the specified compatible chart structure maps to the base. -/
def gluedStructureMap (G : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (s : ∀ i, G.U i ⟶ S)
    (hs : ∀ i j, G.f i j ≫ s i = G.t i j ≫ G.f j i ≫ s j) : G.glued ⟶ S := by
  fapply Multicoequalizer.desc
  · exact s
  rintro ⟨i, j⟩
  change G.f i j ≫ s i = (G.t i j ≫ G.f j i) ≫ s j
  simpa only [Category.assoc] using hs i j

@[reassoc (attr := simp)]
theorem gluedStructureMap_ι (G : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (s : ∀ i, G.U i ⟶ S)
    (hs : ∀ i j, G.f i j ≫ s i = G.t i j ≫ G.f j i ≫ s j) (i : G.J) :
    G.ι i ≫ gluedStructureMap G s hs = s i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The actual glued object over the specified base. -/
def gluedModel (G : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (s : ∀ i, G.U i ⟶ S)
    (hs : ∀ i j, G.f i j ≫ s i = G.t i j ≫ G.f j i ≫ s j) : Over S :=
  Over.mk (gluedStructureMap G s hs)

/-- The constructed glued model is finitely presented when its finite
affine charts are locally finitely presented and the overlaps are compact. -/
theorem gluedModel_finitePresentation (G : Scheme.GlueData.{u}) {S : Scheme.{u}}
    [Finite G.J] [∀ i, IsAffine (G.U i)] [∀ p, CompactSpace (G.V p)]
    [QuasiSeparatedSpace S] (s : ∀ i, G.U i ⟶ S)
    (hs : ∀ i j, G.f i j ≫ s i = G.t i j ≫ G.f j i ≫ s j)
    (hfp : ∀ i, LocallyOfFinitePresentation (s i)) :
    Scheme.Hom.FinitePresentation (gluedModel G s hs).hom := by
  apply glue_finitePresentation
  intro i
  change LocallyOfFinitePresentation (G.ι i ≫ gluedStructureMap G s hs)
  rw [gluedStructureMap_ι]
  exact hfp i

section GluedBaseChange

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable (G : Scheme.GlueData.{u}) {S T : Scheme.{u}}
variable (s : ∀ i, G.U i ⟶ S)
variable (hs : ∀ i j, G.f i j ≫ s i = G.t i j ≫ G.f j i ≫ s j)
variable (f : T ⟶ S)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Identify each chart of the pulled-back cover with the pullback of the
specified stage chart. Only pullback pasting and the chart equation are used. -/
def gluedBaseChangeChartIso (i : G.J) :
    pullback (pullback.fst (gluedModel G s hs).hom f) (G.ι i) ≅ pullback (s i) f :=
  pullbackSymmetry _ _ ≪≫
    pullbackRightPullbackFstIso (gluedModel G s hs).hom f (G.ι i) ≪≫
    pullback.congrHom (gluedStructureMap_ι G s hs i) rfl

/-- The chart inclusion into the base change of the glued model. -/
def gluedBaseChangeChart (i : G.J) :
    pullback (s i) f ⟶ pullback (gluedModel G s hs).hom f :=
  (gluedBaseChangeChartIso G s hs f i).inv ≫ pullback.fst _ _

instance gluedBaseChangeChart_isOpenImmersion (i : G.J) :
    IsOpenImmersion (gluedBaseChangeChart G s hs f i) := by
  dsimp [gluedBaseChangeChart, gluedModel]
  infer_instance

@[reassoc (attr := simp)]
theorem gluedBaseChangeChart_snd (i : G.J) :
    gluedBaseChangeChart G s hs f i ≫ pullback.snd (gluedModel G s hs).hom f =
      pullback.snd (s i) f := by
  simp [gluedBaseChangeChart, gluedBaseChangeChartIso, gluedModel, Category.assoc]

@[reassoc (attr := simp)]
theorem gluedBaseChangeChart_fst (i : G.J) :
    gluedBaseChangeChart G s hs f i ≫ pullback.fst (gluedModel G s hs).hom f =
      pullback.fst (s i) f ≫ G.ι i := by
  simp [gluedBaseChangeChart, gluedBaseChangeChartIso, gluedModel, Category.assoc]

/-- The chart map is exactly base change of the specified gluing inclusion. -/
theorem gluedBaseChangeChart_eq_map (i : G.J) :
    gluedBaseChangeChart G s hs f i =
      ((Over.pullback f).map (Over.homMk (G.ι i)
        (gluedStructureMap_ι G s hs i) : Over.mk (s i) ⟶ gluedModel G s hs)).left := by
  apply pullback.hom_ext
  · rw [gluedBaseChangeChart_fst]
    exact (pullback_map_fst f (Over.homMk (G.ι i)
      (gluedStructureMap_ι G s hs i) : Over.mk (s i) ⟶ gluedModel G s hs)).symm
  · rw [gluedBaseChangeChart_snd]
    exact (Over.w ((Over.pullback f).map (Over.homMk (G.ι i)
      (gluedStructureMap_ι G s hs i) : Over.mk (s i) ⟶ gluedModel G s hs))).symm

/-- The actual pullback cover, expressed using the specified stage charts. -/
def gluedBaseChangeCover : (pullback (gluedModel G s hs).hom f).OpenCover :=
  chartOpenCover (gluedBaseChangeChart G s hs f) (by
    intro x
    obtain ⟨i, y, hy⟩ := Scheme.Cover.exists_eq (G.openCover.pullback₁
      (pullback.fst (gluedModel G s hs).hom f)) x
    refine ⟨i, (gluedBaseChangeChartIso G s hs f i).hom y, ?_⟩
    change ((gluedBaseChangeChartIso G s hs f i).hom ≫
      (gluedBaseChangeChartIso G s hs f i).inv ≫ pullback.fst _ _) y = x
    simpa [Scheme.GlueData.openCover] using hy)

variable (X : Over T) (a : ∀ i, pullback (s i) f ⟶ X.left)
variable [∀ i, IsOpenImmersion (a i)]
variable (hcover : ∀ x : X.left, ∃ i y, a i y = x)
variable (ha : ∀ i, a i ≫ X.hom = pullback.snd (s i) f)
variable (hforward : ∀ i j,
  pullback.fst (gluedBaseChangeChart G s hs f i) (gluedBaseChangeChart G s hs f j) ≫ a i =
    pullback.snd _ _ ≫ a j)
variable (hbackward : ∀ i j,
  pullback.fst (a i) (a j) ≫ gluedBaseChangeChart G s hs f i =
    pullback.snd _ _ ≫ gluedBaseChangeChart G s hs f j)

/-- Glue the specified limit chart maps on the pulled-back stage cover. -/
def gluedModelBaseChangeHom : pullback (gluedModel G s hs).hom f ⟶ X.left :=
  (gluedBaseChangeCover G s hs f).glueMorphisms a hforward

/-- Glue the actual chart inclusions in the reverse direction. -/
def gluedModelBaseChangeInv : X.left ⟶ pullback (gluedModel G s hs).hom f :=
  (chartOpenCover a hcover).glueMorphisms (gluedBaseChangeChart G s hs f) hbackward

@[reassoc (attr := simp)]
theorem gluedModelBaseChangeHom_chart (i : G.J) :
    gluedBaseChangeChart G s hs f i ≫ gluedModelBaseChangeHom G s hs f X a hforward =
      a i :=
  (gluedBaseChangeCover G s hs f).ι_glueMorphisms a hforward i

@[reassoc (attr := simp)]
theorem gluedModelBaseChangeInv_chart (i : G.J) :
    a i ≫ gluedModelBaseChangeInv G s hs f X a hcover hbackward =
      gluedBaseChangeChart G s hs f i :=
  (chartOpenCover a hcover).ι_glueMorphisms _ hbackward i

include ha in
/-- The base triangle is checked on the pulled-back chart cover. -/
theorem gluedModelBaseChangeHom_over :
    gluedModelBaseChangeHom G s hs f X a hforward ≫ X.hom =
      pullback.snd (gluedModel G s hs).hom f := by
  apply (gluedBaseChangeCover G s hs f).hom_ext
  intro i
  change gluedBaseChangeChart G s hs f i ≫ _ = gluedBaseChangeChart G s hs f i ≫ _
  rw [← Category.assoc, gluedModelBaseChangeHom_chart, ha, gluedBaseChangeChart_snd]

/-- Explicit comparison over the new base. Both maps are glued from the
specified charts; both inverse laws are verified by cover `hom_ext`. -/
def gluedModelBaseChangeIso : (Over.pullback f).obj (gluedModel G s hs) ≅ X :=
  Over.isoMk
    { hom := gluedModelBaseChangeHom G s hs f X a hforward
      inv := gluedModelBaseChangeInv G s hs f X a hcover hbackward
      hom_inv_id := by
        apply (gluedBaseChangeCover G s hs f).hom_ext
        intro i
        change gluedBaseChangeChart G s hs f i ≫ _ =
          gluedBaseChangeChart G s hs f i ≫ 𝟙 _
        rw [← Category.assoc, gluedModelBaseChangeHom_chart,
          gluedModelBaseChangeInv_chart, Category.comp_id]
      inv_hom_id := by
        apply (chartOpenCover a hcover).hom_ext
        intro i
        change a i ≫ _ = a i ≫ 𝟙 _
        rw [← Category.assoc, gluedModelBaseChangeInv_chart,
          gluedModelBaseChangeHom_chart, Category.comp_id] }
    (gluedModelBaseChangeHom_over G s hs f X a ha hforward)

end GluedBaseChange

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified base change of an overlap model is the inverse-image
open of the specified limit chart, as an object over the limit base. -/
def overlapModelLimitIso
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (M : Over (D.obj i)) (j : Over i)
    (W : ((baseChangeDiagram D i M).obj j).left.Opens) :
    (Over.pullback (c.π.app j.left)).obj
        (Over.mk (W.ι ≫ pullback.fst (D.map j.hom) M.hom)) ≅
      Over.mk ((((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ W).ι ≫
        pullback.fst (c.π.app i) M.hom) :=
  pullbackOverSquareIso (baseChangeCone_π_isPullback D i M c j) (Over.mk W.ι) ≪≫
    (Over.map (pullback.fst (c.π.app i) M.hom)).mapIso
      (pullbackOpenIso ((baseChangeCone D i M c).π.app j).left W)

/-- The overlap comparison with its named limit open. The only transport
is along the specified equality of inverse-image opens. -/
def overlapModelLimitIsoOfEq
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (M : Over (D.obj i)) (j : Over i)
    (W : ((baseChangeDiagram D i M).obj j).left.Opens)
    (V : ((baseChangeCone D i M c).pt).left.Opens)
    (hV : ((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ W = V) :
    (Over.pullback (c.π.app j.left)).obj
        (Over.mk (W.ι ≫ pullback.fst (D.map j.hom) M.hom)) ≅
      Over.mk (V.ι ≫ pullback.fst (c.π.app i) M.hom) :=
  overlapModelLimitIso D c i M j W ≪≫ eqToIso
    (congrArg (fun V ↦ Over.mk (V.ι ≫ pullback.fst (c.π.app i) M.hom)) hV)

/-- The actual overlap transition is a morphism over the base whenever
the chart maps respect their specified structure maps. -/
def chartOverlapOverMap {S X A B : Scheme.{u}} (x : X ⟶ S)
    (a : A ⟶ X) (b : B ⟶ X) [IsOpenImmersion a] [IsOpenImmersion b]
    (s : A ⟶ S) (t : B ⟶ S) (ha : a ≫ x = s) (hb : b ≫ x = t) :
    Over.mk ((chartOverlap a b).ι ≫ s) ⟶
      Over.mk ((chartOverlap b a).ι ≫ t) :=
  Over.homMk (chartOverlapIso a b).hom (by
    change (chartOverlapIso a b).hom ≫ ((chartOverlap b a).ι ≫ t) =
      (chartOverlap a b).ι ≫ s
    rw [← ha, ← hb]
    simpa only [Category.assoc] using
      congrArg (fun f ↦ f ≫ x) (chartOverlapIso_hom_fac a b))

/-- The specified stage model of an overlap, over the later base. -/
abbrev overlapStageModel
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    (i : I) (M : Over (D.obj i)) (j : Over i)
    (W : ((baseChangeDiagram D i M).obj j).left.Opens) : Over (D.obj j.left) :=
  Over.mk (W.ι ≫ pullback.fst (D.map j.hom) M.hom)

/-- The canonical transition between the specified base changes of two
stage overlap models. The comparisons are the pullback/open comparisons
above, and the central map is the unique change of charts over `X`. -/
def overlapTransitionAtLimit
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y)) (x y : J) :
    (Over.pullback (c.π.app j.left)).obj (overlapStageModel D i (M x) j (W x y)) ⟶
      (Over.pullback (c.π.app j.left)).obj (overlapStageModel D i (M y) j (W y x)) :=
  (overlapModelLimitIsoOfEq D c i (M x) j (W x y) _ (hW x y)).hom ≫
    chartOverlapOverMap X.hom (a x) (a y) _ _ (ha x) (ha y) ≫
      (overlapModelLimitIsoOfEq D c i (M y) j (W y x) _ (hW y x)).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem overlapTransitionAtLimit_reverse
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y)) (x y : J) :
    overlapTransitionAtLimit D c i M X a ha j W hW x y ≫
      overlapTransitionAtLimit D c i M X a ha j W hW y x = 𝟙 _ := by
  have ht : chartOverlapOverMap X.hom (a x) (a y) _ _ (ha x) (ha y) ≫
      chartOverlapOverMap X.hom (a y) (a x) _ _ (ha y) (ha x) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change (chartOverlapIso (a x) (a y)).hom ≫ (chartOverlapIso (a y) (a x)).hom = 𝟙 _
    exact chartOverlapIso_hom_reverse (a x) (a y)
  simp only [overlapTransitionAtLimit, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc _ _
    (overlapModelLimitIsoOfEq D c i (M x) j (W x y) _ (hW x y)).inv,
    ht, Category.id_comp, Iso.hom_inv_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual transitions of the specified overlap models descend to one
common stage. Their projections agree with the canonical changes of charts
transported through the specified pullback/open comparisons. -/
theorem exists_chart_overlap_transition_maps_stage
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    [∀ j : I, CompactSpace (D.obj j)] [∀ j : I, QuasiSeparatedSpace (D.obj j)]
    {J : Type v} [Finite J] (i : I) (M : J → Over (D.obj i)) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y))
    (hfp : ∀ x y, Scheme.Hom.FinitePresentation
      (overlapStageModel D i (M x) j (W x y)).hom) :
    ∃ (k : Over j.left) (t : ∀ x y,
      (Over.pullback (D.map k.hom)).obj (overlapStageModel D i (M x) j (W x y)) ⟶
        (Over.pullback (D.map k.hom)).obj (overlapStageModel D i (M y) j (W y x))),
      ∀ x y,
        ((baseChangeCone D j.left (overlapStageModel D i (M x) j (W x y)) c).π.app k).left ≫
            (pullbackSymmetry (D.map k.hom)
              (overlapStageModel D i (M x) j (W x y)).hom).hom ≫
            (t x y).left ≫ pullback.fst
              (overlapStageModel D i (M y) j (W y x)).hom (D.map k.hom) =
          (pullbackSymmetry (c.π.app j.left)
            (overlapStageModel D i (M x) j (W x y)).hom).hom ≫
            (overlapTransitionAtLimit D c i M X a ha j W hW x y).left ≫
            pullback.fst (overlapStageModel D i (M y) j (W y x)).hom
              (c.π.app j.left) := by
  let N (p : J × J) := overlapStageModel D i (M p.1) j (W p.1 p.2)
  letI (p : J × J) : Scheme.Hom.FinitePresentation (N p).hom := hfp p.1 p.2
  obtain ⟨k, t, ht⟩ := exists_stage_pullback_maps_finite_with_projection D c hc j.left
    N (fun p ↦ N p.swap)
    (fun p ↦ overlapTransitionAtLimit D c i M X a ha j W hW p.1 p.2)
  exact ⟨k, fun x y ↦ t (x, y), fun x y ↦ ht (x, y)⟩

section Opens

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
variable (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
variable [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]

include hc

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finitely many quasi-compact opens of limit charts descend to opens of
the base changes of the specified charts at one common stage. No finiteness
or separation assumption on the chart structure morphisms is needed.
In particular the index type can index ordered pairs or triples of charts. -/
theorem exists_chart_opens_stage_finite
    {ι : Type v} [Finite ι] (i : I) (M : ι → Over (D.obj i))
    (U : ∀ a, ((baseChangeCone D i (M a) c).pt).left.Opens)
    (hU : ∀ a, IsCompact (U a : Set ((baseChangeCone D i (M a) c).pt).left)) :
    ∃ (j : Over i) (W : ∀ a, ((baseChangeDiagram D i (M a)).obj j).left.Opens),
      ∀ a, IsCompact (W a : Set ((baseChangeDiagram D i (M a)).obj j).left) ∧
        ((baseChangeCone D i (M a) c).π.app j).left ⁻¹ᵁ W a = U a := by
  classical
  let E (a : ι) := baseChangeDiagram D i (M a) ⋙ Over.forget (M a).left
  let e (a : ι) := (Over.forget (M a).left).mapCone (baseChangeCone D i (M a) c)
  have he (a : ι) : IsLimit (e a) :=
    isLimitOfPreserves (Over.forget (M a).left) (baseChangeConeIsLimit D i (M a) c hc)
  haveI (a : ι) {j k : Over i} (f : j ⟶ k) : IsAffineHom ((E a).map f) :=
    baseChangeDiagram_isAffineHom D i (M a) f
  choose j V hV hVU using fun a ↦ exists_preimage_eq (E a) (e a) (he a) (U a) (hU a)
  letI := Fintype.ofFinite ι
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image j)
  let f : ∀ a, k ⟶ j a := fun a ↦ (hk (by simp)).some
  refine ⟨k, fun a ↦ (E a).map (f a) ⁻¹ᵁ V a, fun a ↦ ⟨?_, ?_⟩⟩
  · exact ((E a).map (f a)).isCompact_preimage (hV a)
  · change (e a).π.app k ⁻¹ᵁ (E a).map (f a) ⁻¹ᵁ V a = U a
    rw [← Scheme.Hom.comp_preimage, (e a).w (f a), hVU]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The ordered pair overlaps of finitely many limit charts descend
simultaneously. Each overlap remains a specified quasi-compact open of its
first chart, including the diagonal and empty overlaps. -/
theorem exists_overlaps_stage_finite
    {ι : Type v} [Finite ι] (i : I) (M : ι → Over (D.obj i))
    (U : ∀ a b : ι, ((baseChangeCone D i (M a) c).pt).left.Opens)
    (hU : ∀ a b, IsCompact (U a b : Set ((baseChangeCone D i (M a) c).pt).left)) :
    ∃ (j : Over i)
      (W : ∀ a b : ι, ((baseChangeDiagram D i (M a)).obj j).left.Opens),
      ∀ a b, IsCompact (W a b : Set ((baseChangeDiagram D i (M a)).obj j).left) ∧
        ((baseChangeCone D i (M a) c).π.app j).left ⁻¹ᵁ W a b = U a b := by
  obtain ⟨j, W, hW⟩ := exists_chart_opens_stage_finite D c hc i
    (fun p : ι × ι ↦ M p.1) (fun p ↦ U p.1 p.2) (fun p ↦ hU p.1 p.2)
  exact ⟨j, fun a b ↦ W (a, b), fun a b ↦ hW (a, b)⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For finitely presented charts over quasi-separated bases, the descended
overlaps are actual finitely presented open subschemes over the new stage.
Their base changes along the chart cone projections are the specified limit
overlaps, as objects over the limit charts. -/
theorem exists_overlap_models_stage_finite
    [∀ j, QuasiSeparatedSpace (D.obj j)]
    {ι : Type v} [Finite ι] (i : I) (M : ι → Over (D.obj i))
    (hM : ∀ a, Scheme.Hom.FinitePresentation (M a).hom)
    (U : ∀ a b : ι, ((baseChangeCone D i (M a) c).pt).left.Opens)
    (hU : ∀ a b, IsCompact (U a b : Set ((baseChangeCone D i (M a) c).pt).left)) :
    ∃ (j : Over i)
      (W : ∀ a b : ι, ((baseChangeDiagram D i (M a)).obj j).left.Opens),
      ∀ a b, IsCompact (W a b : Set ((baseChangeDiagram D i (M a)).obj j).left) ∧
        ((baseChangeCone D i (M a) c).π.app j).left ⁻¹ᵁ W a b = U a b ∧
        Scheme.Hom.FinitePresentation
          ((W a b).ι ≫ pullback.fst (D.map j.hom) (M a).hom) ∧
        Nonempty ((Over.pullback ((baseChangeCone D i (M a) c).π.app j).left).obj
          (Over.mk (W a b).ι) ≅ Over.mk (U a b).ι) := by
  obtain ⟨j, W, hW⟩ := exists_overlaps_stage_finite D c hc i M U hU
  refine ⟨j, W, fun a b ↦ ⟨(hW a b).1, (hW a b).2, ?_, ?_⟩⟩
  · letI := hM a
    letI : QuasiSeparatedSpace ((baseChangeDiagram D i (M a)).obj j).left :=
      baseChangeDiagram_quasiSeparatedSpace D i (M a) j
    letI : CompactSpace (W a b) := isCompact_iff_compactSpace.mp (hW a b).1
    infer_instance
  · exact ⟨pullbackOpenIso ((baseChangeCone D i (M a) c).π.app j).left (W a b) ≪≫
      eqToIso (congrArg (fun A ↦ Over.mk A.ι) (hW a b).2)⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Equalities between finitely many pairs of quasi-compact chart opens
which hold on the limit hold at one common later stage. This also applies
to the open-subscheme equalities used to identify triple overlaps. -/
theorem exists_chart_open_eq_stage_finite
    {ι : Type v} [Finite ι] (i : I) (M : ι → Over (D.obj i)) (j : Over i)
    (U V : ∀ a, ((baseChangeDiagram D i (M a)).obj j).left.Opens)
    (hU : ∀ a, IsCompact (U a : Set ((baseChangeDiagram D i (M a)).obj j).left))
    (hV : ∀ a, IsCompact (V a : Set ((baseChangeDiagram D i (M a)).obj j).left))
    (hUV : ∀ a, ((baseChangeCone D i (M a) c).π.app j).left ⁻¹ᵁ U a =
      ((baseChangeCone D i (M a) c).π.app j).left ⁻¹ᵁ V a) :
    ∃ (k : Over i) (f : k ⟶ j), ∀ a,
      ((baseChangeDiagram D i (M a)).map f).left ⁻¹ᵁ U a =
        ((baseChangeDiagram D i (M a)).map f).left ⁻¹ᵁ V a := by
  classical
  let E (a : ι) := baseChangeDiagram D i (M a) ⋙ Over.forget (M a).left
  let e (a : ι) := (Over.forget (M a).left).mapCone (baseChangeCone D i (M a) c)
  have he (a : ι) : IsLimit (e a) :=
    isLimitOfPreserves (Over.forget (M a).left) (baseChangeConeIsLimit D i (M a) c hc)
  haveI (a : ι) {j k : Over i} (f : j ⟶ k) : IsAffineHom ((E a).map f) :=
    baseChangeDiagram_isAffineHom D i (M a) f
  choose k f hf using fun a ↦
    exists_map_preimage_eq_map_preimage (E a) (e a) (he a) (hU a) (hV a) (hUV a)
  obtain ⟨l, g, t, ht⟩ := IsCofiltered.wideCospan f
  refine ⟨l, g, fun a ↦ ?_⟩
  have h := congrArg (fun W ↦ (E a).map (t a) ⁻¹ᵁ W) (hf a)
  change (E a).map g ⁻¹ᵁ U a = (E a).map g ⁻¹ᵁ V a
  simpa only [← Scheme.Hom.comp_preimage, ← Functor.map_comp, ht a] using h

end Opens

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A finitely presented object has a finite affine chart family and actual
quasi-compact overlap models at a common stage. The limit chart maps are
specified isomorphisms onto the original affine opens and commute with the
structure morphism to the limit base. This constructs the overlaps before
descending the transition maps or imposing the gluing cocycle. -/
theorem exists_finite_chart_overlap_models
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (X : Over c.pt) (hX : Scheme.Hom.FinitePresentation X.hom) :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.left.Opens)
      (i : I) (M : ι → Over (D.obj i))
      (r : ∀ a, ((baseChangeCone D i (M a) c).pt).left ⟶ (U a).toScheme)
      (j : Over i)
      (W : ∀ a b : ι, ((baseChangeDiagram D i (M a)).obj j).left.Opens),
      IsOpenCover U ∧
        (∀ a, IsAffineOpen (U a) ∧ IsAffine (M a).left ∧
          Scheme.Hom.FinitePresentation (M a).hom ∧ IsIso (r a) ∧
          r a ≫ (U a).ι ≫ X.hom = pullback.fst (c.π.app i) (M a).hom) ∧
        ∀ a b,
          IsCompact (W a b : Set ((baseChangeDiagram D i (M a)).obj j).left) ∧
          ((baseChangeCone D i (M a) c).π.app j).left ⁻¹ᵁ W a b =
            (r a ≫ (U a).ι) ⁻¹ᵁ U b ∧
          Scheme.Hom.FinitePresentation
            ((W a b).ι ≫ pullback.fst (D.map j.hom) (M a).hom) := by
  classical
  obtain ⟨ι, hι, U, V, i, B, N, hcov, hN⟩ := exists_finite_affine_chart_models D c hc X hX
  letI := hι
  let M (a : ι) := (Over.map (B a).ι).obj (N a)
  have hU (a : ι) : IsAffineOpen (U a) := (hN a).1
  have hMa (a : ι) : IsAffine (M a).left := (hN a).2.2.2.2.2.1
  have hM (a : ι) : Scheme.Hom.FinitePresentation (M a).hom := (hN a).2.2.2.2.2.2.2.1
  let e (a : ι) : (Over.pullback (c.π.app i)).obj (M a) ≅
      Over.mk ((U a).ι ≫ X.hom) := ((hN a).2.2.2.2.2.2.2.2).some
  haveI (a : ι) : IsIso (e a).hom.left :=
    Functor.map_isIso (Over.forget c.pt) (e a).hom
  let r (a : ι) : ((baseChangeCone D i (M a) c).pt).left ⟶ (U a).toScheme :=
    (pullbackSymmetry (c.π.app i) (M a).hom).hom ≫ (e a).hom.left
  haveI (a : ι) : IsIso (r a) := by dsimp [r]; infer_instance
  haveI : IsAffineHom (c.π.app i) := isAffineHom_π_app D c hc i
  letI : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app i)
  letI := hX
  letI : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have hcompact (a b : ι) : IsCompact
      ((r a ≫ (U a).ι) ⁻¹ᵁ U b : Set ((baseChangeCone D i (M a) c).pt).left) := by
    letI : IsAffine (U a).toScheme := hU a
    letI : IsAffine ((baseChangeCone D i (M a) c).pt).left := IsAffine.of_isIso (r a)
    exact (r a ≫ (U a).ι).isCompact_preimage (hU b).isCompact
  obtain ⟨j, W, hW⟩ := exists_overlap_models_stage_finite D c hc i M hM
    (fun a b ↦ (r a ≫ (U a).ι) ⁻¹ᵁ U b) hcompact
  refine ⟨ι, hι, U, i, M, r, j, W, hcov, fun a ↦
    ⟨hU a, hMa a, hM a, inferInstance, ?_⟩,
    fun a b ↦ ⟨(hW a b).1, (hW a b).2.1, (hW a b).2.2.1⟩⟩
  have hw : (e a).hom.left ≫ ((U a).ι ≫ X.hom) =
      pullback.snd (M a).hom (c.π.app i) := Over.w (e a).hom
  calc
    r a ≫ (U a).ι ≫ X.hom =
        (pullbackSymmetry (c.π.app i) (M a).hom).hom ≫
          pullback.snd (M a).hom (c.π.app i) := by
      simpa only [r, Category.assoc] using
        congrArg (fun k ↦ (pullbackSymmetry (c.π.app i) (M a).hom).hom ≫ k) hw
    _ = _ := by simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- For an actual finitely presented object, its finite chart overlap
transitions descend to a common stage with the specified limit equations.
The transitions are obtained from the canonical lifts over the original
scheme, rather than supplied as arbitrary comparison isomorphisms. -/
theorem exists_finite_chart_transition_models
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (X : Over c.pt) (hX : Scheme.Hom.FinitePresentation X.hom) :
    ∃ (J : Type u) (_ : Fintype J) (i : I) (M : J → Over (D.obj i))
      (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
      (haopen : ∀ x, IsOpenImmersion (a x)),
      letI := haopen
      ∃
      (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
      (j : Over i)
      (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
      (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
        chartOverlap (a x) (a y)),
      (∀ z : X.left, ∃ x y, a x y = z) ∧
      (∀ x, IsAffine (M x).left ∧ Scheme.Hom.FinitePresentation (M x).hom) ∧
      (∀ x y, IsCompact (W x y : Set ((baseChangeDiagram D i (M x)).obj j).left) ∧
        Scheme.Hom.FinitePresentation (overlapStageModel D i (M x) j (W x y)).hom) ∧
      ∃ (k : Over j.left)
        (g : ∀ x y, ((baseChangeDiagram D j.left
          (overlapStageModel D i (M x) j (W x y))).obj k).left ⟶
            (overlapStageModel D i (M y) j (W y x)).left), ∀ x y,
        g x y ≫ (overlapStageModel D i (M y) j (W y x)).hom =
            ((baseChangeDiagram D j.left
              (overlapStageModel D i (M x) j (W x y))).obj k).hom ≫
                (overlapStageModel D i (M x) j (W x y)).hom ∧
          ((baseChangeCone D j.left
            (overlapStageModel D i (M x) j (W x y)) c).π.app k).left ≫ g x y =
            (pullbackSymmetry (c.π.app j.left)
              (overlapStageModel D i (M x) j (W x y)).hom).hom ≫
              (overlapTransitionAtLimit D c i M X a ha j W hW x y).left ≫
              pullback.fst (overlapStageModel D i (M y) j (W y x)).hom
                (c.π.app j.left) := by
  classical
  obtain ⟨J, hJ, U, i, M, r, j, W, hcov, hM, hW⟩ :=
    exists_finite_chart_overlap_models D c hc X hX
  letI := hJ
  haveI (x : J) : IsIso (r x) := (hM x).2.2.2.1
  let a (x : J) := r x ≫ (U x).ι
  haveI (x : J) : IsOpenImmersion (a x) := by dsimp [a]; infer_instance
  have ha (x : J) : a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom := by
    simpa only [a, Category.assoc] using (hM x).2.2.2.2
  have hWa (x y : J) : ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y) := by
    simpa only [chartOverlap, a, chartMap_opensRange] using (hW x y).2.1
  let N (p : J × J) := overlapStageModel D i (M p.1) j (W p.1 p.2)
  haveI (p : J × J) : Scheme.Hom.FinitePresentation (N p).hom := (hW p.1 p.2).2.2
  obtain ⟨k, g, hg⟩ := exists_hom_to_stageTarget_finite D c hc j.left N
    (fun p ↦ N p.swap) (fun p ↦ overlapTransitionAtLimit D c i M X a ha j W hWa p.1 p.2)
  exact ⟨J, hJ, i, M, a, inferInstance, ha, j, W, hWa,
    chartMaps_cover U r hcov, fun x ↦ ⟨(hM x).2.1, (hM x).2.2.1⟩,
    fun x y ↦ ⟨(hW x y).1, (hW x y).2.2⟩,
    k, fun x y ↦ g (x, y), fun x y ↦ hg (x, y)⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Both inverse equations for a finite family of specified transition
maps hold at one common stage if they hold on the limit. The inverse maps
are the given reverse transition maps; no inverse or isomorphism is chosen. -/
theorem exists_inverse_equations_stage_finite
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {ι : Type v} [Finite ι] (i : I) (X Y : ι → Over (D.obj i))
    (hX : ∀ a, Scheme.Hom.FinitePresentation (X a).hom)
    (hY : ∀ a, Scheme.Hom.FinitePresentation (Y a).hom)
    (φ : ∀ a, X a ⟶ Y a) (ψ : ∀ a, Y a ⟶ X a)
    (hleft : ∀ a, (Over.pullback (c.π.app i)).map (φ a ≫ ψ a) =
      (Over.pullback (c.π.app i)).map (𝟙 (X a)))
    (hright : ∀ a, (Over.pullback (c.π.app i)).map (ψ a ≫ φ a) =
      (Over.pullback (c.π.app i)).map (𝟙 (Y a))) :
    ∃ (j : I) (f : j ⟶ i), ∀ a,
      (Over.pullback (D.map f)).map (φ a) ≫ (Over.pullback (D.map f)).map (ψ a) = 𝟙 _ ∧
        (Over.pullback (D.map f)).map (ψ a) ≫ (Over.pullback (D.map f)).map (φ a) = 𝟙 _ := by
  let Z : ι × Bool → Over (D.obj i) := fun p ↦ Bool.rec (Y p.1) (X p.1) p.2
  let t : ∀ p, Z p ⟶ Z p
    | (a, false) => ψ a ≫ φ a
    | (a, true) => φ a ≫ ψ a
  have hZ (p : ι × Bool) : Scheme.Hom.FinitePresentation (Z p).hom := by
    rcases p with ⟨a, b⟩
    cases b
    · exact hY a
    · exact hX a
  obtain ⟨j, f, hf⟩ := exists_eq_stage_finite_of_isCofiltered D c hc i Z Z hZ hZ
    t (fun p ↦ 𝟙 (Z p)) (fun p ↦ by
      rcases p with ⟨a, b⟩
      cases b
      · exact hright a
      · exact hleft a)
  exact ⟨j, f, fun a ↦ ⟨by simpa [t, Z] using hf (a, true),
    by simpa [t, Z] using hf (a, false)⟩⟩


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Descend a finite family of specified changes of charts together with
its reverse and diagonal equations. The inverse of each resulting isomorphism
is the descended reverse map, not an inverse chosen from an `IsIso` assertion.
The comparison is the composite of the two specified cone comparisons. -/
theorem exists_inverse_pair_models_stage_finite
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {J : Type v} [Finite J] (i : I) (N : J → J → Over (D.obj i))
    (hN : ∀ x y, Scheme.Hom.FinitePresentation (N x y).hom)
    (φ : ∀ x y, (Over.pullback (c.π.app i)).obj (N x y) ⟶
      (Over.pullback (c.π.app i)).obj (N y x))
    (hreverse : ∀ x y, φ x y ≫ φ y x = 𝟙 _)
    (hself : ∀ x, φ x x = 𝟙 _) :
    ∃ (j : Over i) (k : Over j.left)
      (e : ∀ x y,
        (Over.pullback (D.map k.hom)).obj ((Over.pullback (D.map j.hom)).obj (N x y)) ≅
          (Over.pullback (D.map k.hom)).obj ((Over.pullback (D.map j.hom)).obj (N y x))),
      (∀ x, (e x x).hom = 𝟙 _) ∧
      (∀ x y, (e x y).inv = (e y x).hom) ∧ ∀ x y,
        (limitPullbackComparison D c i j).hom.app (N x y) ≫
            (limitPullbackComparison D c j.left k).hom.app
              ((Over.pullback (D.map j.hom)).obj (N x y)) ≫
            (Over.pullback (c.π.app k.left)).map (e x y).hom =
          φ x y ≫ (limitPullbackComparison D c i j).hom.app (N y x) ≫
            (limitPullbackComparison D c j.left k).hom.app
              ((Over.pullback (D.map j.hom)).obj (N y x)) := by
  letI (p : J × J) : Scheme.Hom.FinitePresentation (N p.1 p.2).hom := hN p.1 p.2
  obtain ⟨j, t, ht⟩ := exists_hom_stage_finite_with_comparison D c hc i
    (fun p : J × J ↦ N p.1 p.2) (fun p ↦ N p.2 p.1) (fun p ↦ φ p.1 p.2)
  let P := Over.pullback (D.map j.hom)
  let Q : Over (D.obj j.left) ⥤ Over c.pt := Over.pullback (c.π.app j.left)
  let α := limitPullbackComparison D c i j
  have hrev (x y : J) : Q.map (t (x, y) ≫ t (y, x)) = Q.map (𝟙 _) := by
    rw [Q.map_id]
    apply (cancel_epi (α.hom.app (N x y))).mp
    change α.hom.app (N x y) ≫
      (Over.pullback (c.π.app j.left)).map (t (x, y) ≫ t (y, x)) =
        α.hom.app (N x y) ≫ 𝟙 _
    rw [Functor.map_comp]
    rw [← Category.assoc, ht (x, y), Category.assoc, ht (y, x),
      ← Category.assoc, hreverse, Category.id_comp, Category.comp_id]
  have hid (x : J) : Q.map (t (x, x)) = Q.map (𝟙 _) := by
    rw [Q.map_id]
    apply (cancel_epi (α.hom.app (N x x))).mp
    change α.hom.app (N x x) ≫ Q.map (t (x, x)) = α.hom.app (N x x) ≫ 𝟙 _
    calc
      _ = α.hom.app (N x x) := by
        simpa only [Q, α, hself, Category.id_comp] using ht (x, x)
      _ = _ := (Category.comp_id _).symm
  let Z : (J × J) ⊕ J → Over (D.obj j.left) :=
    Sum.elim (fun p ↦ P.obj (N p.1 p.2)) (fun x ↦ P.obj (N x x))
  let r : ∀ z, Z z ⟶ Z z
    | .inl (x, y) => t (x, y) ≫ t (y, x)
    | .inr x => t (x, x)
  have hZ (z) : Scheme.Hom.FinitePresentation (Z z).hom := by
    cases z with
    | inl p =>
        change Scheme.Hom.FinitePresentation (pullback.snd (N p.1 p.2).hom _)
        infer_instance
    | inr x =>
        change Scheme.Hom.FinitePresentation (pullback.snd (N x x).hom _)
        infer_instance
  obtain ⟨l, f, hf⟩ := exists_eq_stage_finite_of_isCofiltered D c hc j.left Z Z hZ hZ
    r (fun z ↦ 𝟙 _) (fun z ↦ by
      cases z with
      | inl p => exact hrev p.1 p.2
      | inr x => exact hid x)
  let k : Over j.left := Over.mk f
  let R := Over.pullback (D.map f)
  have hrf (x y : J) : R.map (t (x, y)) ≫ R.map (t (y, x)) = 𝟙 _ := by
    simpa [r, Z, P, R] using hf (.inl (x, y))
  let e (x y : J) : R.obj (P.obj (N x y)) ≅ R.obj (P.obj (N y x)) :=
    { hom := R.map (t (x, y))
      inv := R.map (t (y, x))
      hom_inv_id := hrf x y
      inv_hom_id := hrf y x }
  refine ⟨j, k, e, (fun x ↦ ?_), (fun x y ↦ rfl), fun x y ↦ ?_⟩
  · simpa [e, r, Z, P, R, k] using hf (.inr x)
  · have hn := (limitPullbackComparison D c j.left k).hom.naturality (t (x, y))
    change Q.map (t (x, y)) ≫
        (limitPullbackComparison D c j.left k).hom.app (P.obj (N y x)) =
      (limitPullbackComparison D c j.left k).hom.app (P.obj (N x y)) ≫
        (Over.pullback (c.π.app l)).map (R.map (t (x, y))) at hn
    have ht' : α.hom.app (N x y) ≫ Q.map (t (x, y)) =
      φ x y ≫ α.hom.app (N y x) := ht (x, y)
    change α.hom.app (N x y) ≫
        (limitPullbackComparison D c j.left k).hom.app (P.obj (N x y)) ≫
          (Over.pullback (c.π.app l)).map (R.map (t (x, y))) =
      φ x y ≫ α.hom.app (N y x) ≫
        (limitPullbackComparison D c j.left k).hom.app (P.obj (N y x))
    rw [← hn, ← Category.assoc, ht', Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem overlapTransitionAtLimit_self
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y)) (x : J) :
    overlapTransitionAtLimit D c i M X a ha j W hW x x = 𝟙 _ := by
  have ht : chartOverlapOverMap X.hom (a x) (a x) _ _ (ha x) (ha x) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact chartOverlapIso_hom_self (a x)
  simp only [overlapTransitionAtLimit, ht, Category.id_comp, Iso.hom_inv_id]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Actual overlap models acquire specified inverse transition maps at a
common stage, with the canonical limit comparison and diagonal laws. -/
theorem exists_chart_overlap_inverse_models_stage
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {J : Type v} [Finite J] (i : I) (M : J → Over (D.obj i)) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y))
    (hfp : ∀ x y, Scheme.Hom.FinitePresentation
      (overlapStageModel D i (M x) j (W x y)).hom) :
    ∃ (k : Over j.left) (l : Over k.left)
      (e : ∀ x y,
        (Over.pullback (D.map l.hom)).obj ((Over.pullback (D.map k.hom)).obj
          (overlapStageModel D i (M x) j (W x y))) ≅
        (Over.pullback (D.map l.hom)).obj ((Over.pullback (D.map k.hom)).obj
          (overlapStageModel D i (M y) j (W y x)))),
      (∀ x, (e x x).hom = 𝟙 _) ∧
      (∀ x y, (e x y).inv = (e y x).hom) ∧ ∀ x y,
        (limitPullbackComparison D c j.left k).hom.app
            (overlapStageModel D i (M x) j (W x y)) ≫
          (limitPullbackComparison D c k.left l).hom.app
            ((Over.pullback (D.map k.hom)).obj
              (overlapStageModel D i (M x) j (W x y))) ≫
          (Over.pullback (c.π.app l.left)).map (e x y).hom =
        overlapTransitionAtLimit D c i M X a ha j W hW x y ≫
          (limitPullbackComparison D c j.left k).hom.app
            (overlapStageModel D i (M y) j (W y x)) ≫
          (limitPullbackComparison D c k.left l).hom.app
            ((Over.pullback (D.map k.hom)).obj
              (overlapStageModel D i (M y) j (W y x))) := by
  exact exists_inverse_pair_models_stage_finite D c hc j.left
    (fun x y ↦ overlapStageModel D i (M x) j (W x y)) hfp
    (overlapTransitionAtLimit D c i M X a ha j W hW)
    (overlapTransitionAtLimit_reverse D c i M X a ha j W hW)
    (overlapTransitionAtLimit_self D c i M X a ha j W hW)


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The diagonal overlap of each chart can be made the whole chart at a
common stage. The equality is enforced using the specified limit projection,
so empty charts and empty finite families require no exceptions. -/
theorem exists_chart_diagonal_stage
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    [∀ j, CompactSpace (D.obj j)]
    {J : Type v} [Finite J] (i : I) (M : J → Over (D.obj i))
    [∀ x, QuasiCompact (M x).hom]
    (X : Scheme.{u})
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X)
    [∀ x, IsOpenImmersion (a x)]
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y))
    (hcompact : ∀ x, IsCompact (W x x :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) :
    ∃ (k : Over i) (f : k ⟶ j), ∀ x,
      ((baseChangeDiagram D i (M x)).map f).left ⁻¹ᵁ W x x = ⊤ := by
  letI (x : J) : CompactSpace ((baseChangeDiagram D i (M x)).obj j).left :=
    baseChangeDiagram_compactSpace D i (M x) j
  obtain ⟨k, f, hf⟩ := exists_chart_open_eq_stage_finite D c hc i M j
    (fun x ↦ W x x) (fun _ ↦ ⊤) hcompact
    (fun _ ↦ isCompact_univ) (fun x ↦ by
      rw [hW]
      change (a x ⁻¹ᵁ (a x).opensRange) = _
      simp only [Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top])
  exact ⟨k, f, fun x ↦ by simpa only [Scheme.Hom.preimage_top] using hf x⟩


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite affine chart models and their actual compact overlap opens,
with every diagonal overlap equal to the whole stage chart. -/
theorem exists_finite_chart_overlap_models_with_diagonal
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (X : Over c.pt) (hX : Scheme.Hom.FinitePresentation X.hom) :
    ∃ (J : Type u) (_ : Fintype J) (U : J → X.left.Opens)
      (i : I) (M : J → Over (D.obj i))
      (r : ∀ a, ((baseChangeCone D i (M a) c).pt).left ⟶ (U a).toScheme)
      (j : Over i)
      (W : ∀ a b : J, ((baseChangeDiagram D i (M a)).obj j).left.Opens),
      IsOpenCover U ∧
        (∀ a, IsAffineOpen (U a) ∧ IsAffine (M a).left ∧
          Scheme.Hom.FinitePresentation (M a).hom ∧ IsIso (r a) ∧
          r a ≫ (U a).ι ≫ X.hom = pullback.fst (c.π.app i) (M a).hom) ∧
        (∀ a b,
          IsCompact (W a b : Set ((baseChangeDiagram D i (M a)).obj j).left) ∧
          ((baseChangeCone D i (M a) c).π.app j).left ⁻¹ᵁ W a b =
            (r a ≫ (U a).ι) ⁻¹ᵁ U b ∧
          Scheme.Hom.FinitePresentation
            ((W a b).ι ≫ pullback.fst (D.map j.hom) (M a).hom)) ∧
        ∀ a, W a a = ⊤ := by
  classical
  obtain ⟨J, hJ, U, i, M, r, j, W, hcov, hM, hW⟩ :=
    exists_finite_chart_overlap_models D c hc X hX
  letI := hJ
  haveI (a : J) : Scheme.Hom.FinitePresentation (M a).hom := (hM a).2.2.1
  haveI (a : J) : IsIso (r a) := (hM a).2.2.2.1
  let a (x : J) := r x ≫ (U x).ι
  haveI (x : J) : IsOpenImmersion (a x) := by dsimp [a]; infer_instance
  have hWa (x y : J) : ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y) := by
    simpa only [chartOverlap, a, chartMap_opensRange] using (hW x y).2.1
  obtain ⟨k, f, hf⟩ := exists_chart_diagonal_stage D c hc i M X.left a j W hWa
    (fun x ↦ (hW x x).1)
  let W' (x y : J) := ((baseChangeDiagram D i (M x)).map f).left ⁻¹ᵁ W x y
  have hW' (x y : J) :
      ((baseChangeCone D i (M x) c).π.app k).left ⁻¹ᵁ W' x y =
        (r x ≫ (U x).ι) ⁻¹ᵁ U y := by
    change ((baseChangeCone D i (M x) c).π.app k).left ⁻¹ᵁ
      (((baseChangeDiagram D i (M x)).map f).left ⁻¹ᵁ W x y) = _
    rw [← Scheme.Hom.comp_preimage]
    have hw := congrArg (fun z ↦ z.left) ((baseChangeCone D i (M x) c).w f)
    change ((baseChangeCone D i (M x) c).π.app k).left ≫
      ((baseChangeDiagram D i (M x)).map f).left =
        ((baseChangeCone D i (M x) c).π.app j).left at hw
    rw [hw, (hW x y).2.1]
  refine ⟨J, hJ, U, i, M, r, k, W', hcov, hM, fun x y ↦ ⟨?_, hW' x y, ?_⟩, hf⟩
  · letI := baseChangeDiagram_isAffineHom D i (M x) f
    exact ((baseChangeDiagram D i (M x)).map f).left.isCompact_preimage (hW x y).1
  · letI : QuasiSeparatedSpace ((baseChangeDiagram D i (M x)).obj k).left :=
      baseChangeDiagram_quasiSeparatedSpace D i (M x) k
    have hcomp : IsCompact (W' x y : Set ((baseChangeDiagram D i (M x)).obj k).left) := by
      letI := baseChangeDiagram_isAffineHom D i (M x) f
      exact ((baseChangeDiagram D i (M x)).map f).left.isCompact_preimage (hW x y).1
    letI : CompactSpace (W' x y) := isCompact_iff_compactSpace.mp hcomp
    infer_instance


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual finite chart models of a finitely presented scheme acquire
inverse transition isomorphisms at a common stage. The starting diagonal
opens are the whole charts, and the limit maps are the canonical overlap
changes of charts over the given scheme. -/
theorem exists_finite_chart_inverse_models
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (X : Over c.pt) (hX : Scheme.Hom.FinitePresentation X.hom) :
    ∃ (J : Type u) (_ : Fintype J) (i : I) (M : J → Over (D.obj i))
      (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
      (haopen : ∀ x, IsOpenImmersion (a x)),
      letI := haopen
      ∃ (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
      (j : Over i)
      (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
      (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
        chartOverlap (a x) (a y)),
      (∀ z : X.left, ∃ x y, a x y = z) ∧
      (∀ x, IsAffine (M x).left ∧ Scheme.Hom.FinitePresentation (M x).hom) ∧
      (∀ x y, IsCompact (W x y : Set ((baseChangeDiagram D i (M x)).obj j).left) ∧
        Scheme.Hom.FinitePresentation (overlapStageModel D i (M x) j (W x y)).hom) ∧
      (∀ x, W x x = ⊤) ∧
      ∃ (k : Over j.left) (l : Over k.left)
        (e : ∀ x y,
          (Over.pullback (D.map l.hom)).obj ((Over.pullback (D.map k.hom)).obj
            (overlapStageModel D i (M x) j (W x y))) ≅
          (Over.pullback (D.map l.hom)).obj ((Over.pullback (D.map k.hom)).obj
            (overlapStageModel D i (M y) j (W y x)))),
        (∀ x, (e x x).hom = 𝟙 _) ∧
      (∀ x y, (e x y).inv = (e y x).hom) ∧ ∀ x y,
          (limitPullbackComparison D c j.left k).hom.app
              (overlapStageModel D i (M x) j (W x y)) ≫
            (limitPullbackComparison D c k.left l).hom.app
              ((Over.pullback (D.map k.hom)).obj
                (overlapStageModel D i (M x) j (W x y))) ≫
            (Over.pullback (c.π.app l.left)).map (e x y).hom =
          overlapTransitionAtLimit D c i M X a ha j W hW x y ≫
            (limitPullbackComparison D c j.left k).hom.app
              (overlapStageModel D i (M y) j (W y x)) ≫
            (limitPullbackComparison D c k.left l).hom.app
              ((Over.pullback (D.map k.hom)).obj
                (overlapStageModel D i (M y) j (W y x))) := by
  classical
  obtain ⟨J, hJ, U, i, M, r, j, W, hcov, hM, hW, hdiag⟩ :=
    exists_finite_chart_overlap_models_with_diagonal D c hc X hX
  letI := hJ
  haveI (x : J) : IsIso (r x) := (hM x).2.2.2.1
  let a (x : J) := r x ≫ (U x).ι
  haveI (x : J) : IsOpenImmersion (a x) := by dsimp [a]; infer_instance
  have ha (x : J) : a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom := by
    simpa only [a, Category.assoc] using (hM x).2.2.2.2
  have hWa (x y : J) : ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y) := by
    simpa only [chartOverlap, a, chartMap_opensRange] using (hW x y).2.1
  refine ⟨J, hJ, i, M, a, inferInstance, ha, j, W, hWa,
    chartMaps_cover U r hcov, fun x ↦ ⟨(hM x).2.1, (hM x).2.2.1⟩,
    fun x y ↦ ⟨(hW x y).1, (hW x y).2.2⟩, hdiag, ?_⟩
  exact exists_chart_overlap_inverse_models_stage D c hc i M X a ha j W hWa
    (fun x y ↦ (hW x y).2.2)


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Projection formula for the specified overlap comparison. This is the
compatibility needed to compare restrictions on pair and triple overlaps. -/
@[reassoc (attr := simp)]
theorem overlapModelLimitIso_hom_ι_π
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (M : Over (D.obj i)) (j : Over i)
    (W : ((baseChangeDiagram D i M).obj j).left.Opens) :
    (overlapModelLimitIso D c i M j W).hom.left ≫
        (((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ W).ι ≫
        ((baseChangeCone D i M c).π.app j).left =
      pullback.fst (W.ι ≫ pullback.fst (D.map j.hom) M.hom)
        (c.π.app j.left) ≫ W.ι := by
  let e := pullbackOpenIso ((baseChangeCone D i M c).π.app j).left W
  have hw := Over.w e.hom
  change e.hom.left ≫ (((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ W).ι =
    pullback.snd W.ι ((baseChangeCone D i M c).π.app j).left at hw
  change (pullbackOverSquareIso (baseChangeCone_π_isPullback D i M c j)
      (Over.mk W.ι)).hom.left ≫ e.hom.left ≫
      (((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ W).ι ≫
      ((baseChangeCone D i M c).π.app j).left = _
  rw [reassoc_of% hw, ← pullback.condition]
  have hp := pullbackOverSquareIso_hom_fst
    (baseChangeCone_π_isPullback D i M c j) (Over.mk W.ι)
  change (pullbackOverSquareIso (baseChangeCone_π_isPullback D i M c j)
      (Over.mk W.ι)).hom.left ≫
      pullback.fst W.ι ((baseChangeCone D i M c).π.app j).left =
    pullback.fst (W.ι ≫ pullback.fst (D.map j.hom) M.hom) (c.π.app j.left) at hp
  simpa only [Category.assoc] using congrArg (fun q ↦ q ≫ W.ι) hp


section TripleOpenModels

variable {X A B C : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X) (d : C ⟶ X)
variable [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion d]

/-- The triple intersection as an open of its first chart. -/
abbrev chartTripleOpen : A.Opens := chartOverlap a b ⊓ chartOverlap a d

theorem chartTripleOpen_range :
    Set.range ((chartTripleOpen a b d).ι ≫ a) =
      Set.range a ∩ Set.range b ∩ Set.range d := by
  simp only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Scheme.Opens.range_ι, chartTripleOpen, chartOverlap, Opens.coe_inf,
    Opens.map_coe, Scheme.Hom.coe_opensRange, ← Set.preimage_inter,
    Set.image_preimage_eq_inter_range]
  ext x
  simp only [Set.mem_inter_iff]
  tauto

/-- The rotation of a triple intersection, given by the two unique open
immersion lifts over the original scheme. -/
def chartTripleOpenRotation :
    (chartTripleOpen a b d).toScheme ≅ (chartTripleOpen b d a).toScheme :=
  IsOpenImmersion.isoOfRangeEq ((chartTripleOpen a b d).ι ≫ a)
    ((chartTripleOpen b d a).ι ≫ b) (by
      rw [chartTripleOpen_range, chartTripleOpen_range]
      ext x
      simp only [Set.mem_inter_iff]
      tauto)

@[reassoc (attr := simp)]
theorem chartTripleOpenRotation_hom_fac :
    (chartTripleOpenRotation a b d).hom ≫ (chartTripleOpen b d a).ι ≫ b =
      (chartTripleOpen a b d).ι ≫ a :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The three explicit rotations satisfy the cocycle over the original
scheme, including repeated chart indices. -/
theorem chartTripleOpenRotation_cocycle :
    (chartTripleOpenRotation a b d).hom ≫ (chartTripleOpenRotation b d a).hom ≫
      (chartTripleOpenRotation d a b).hom = 𝟙 _ := by
  apply (cancel_mono ((chartTripleOpen a b d).ι ≫ a)).mp
  simp

/-- The rotated triple restriction agrees with the specified pair change
of charts. This is the `t_fac` relation before comparison with pullbacks. -/
theorem chartTripleOpenRotation_pair :
    (chartTripleOpenRotation a b d).hom ≫ B.homOfLE
        (show chartTripleOpen b d a ≤ chartOverlap b a from inf_le_right) =
      A.homOfLE (show chartTripleOpen a b d ≤ chartOverlap a b from inf_le_left) ≫
        (chartOverlapIso a b).hom := by
  apply (cancel_mono ((chartOverlap b a).ι ≫ b)).mp
  simp only [Category.assoc, Scheme.homOfLE_ι_assoc, chartOverlapIso_hom_fac,
    chartTripleOpenRotation_hom_fac]

end TripleOpenModels

/-- The canonical triple rotation is over the given base because it is a
lift of the identity over the original scheme. -/
def chartTripleOpenOverMap {S X A B C : Scheme.{u}} (x : X ⟶ S)
    (a : A ⟶ X) (b : B ⟶ X) (d : C ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion d]
    (s : A ⟶ S) (t : B ⟶ S) (ha : a ≫ x = s) (hb : b ≫ x = t) :
    Over.mk ((chartTripleOpen a b d).ι ≫ s) ⟶
      Over.mk ((chartTripleOpen b d a).ι ≫ t) :=
  Over.homMk (chartTripleOpenRotation a b d).hom (by
    change (chartTripleOpenRotation a b d).hom ≫ ((chartTripleOpen b d a).ι ≫ t) =
      (chartTripleOpen a b d).ι ≫ s
    rw [← ha, ← hb]
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ x)
      (chartTripleOpenRotation_hom_fac a b d))

/-- The specified pairwise overlap models also specify all triple models:
no further existence assertion or choice is needed. -/
abbrev tripleOverlapStageModel
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens) (x y z : J) :=
  overlapStageModel D i (M x) j (W x y ⊓ W x z)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Triple overlap models are finitely presented: the intersection of two
compact opens is compact in the quasi-separated stage chart. -/
theorem tripleOverlapStageModel_finitePresentation
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    [∀ j, QuasiSeparatedSpace (D.obj j)]
    {J : Type v} (i : I) (M : J → Over (D.obj i))
    (hM : ∀ x, Scheme.Hom.FinitePresentation (M x).hom) (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, IsCompact (W x y : Set ((baseChangeDiagram D i (M x)).obj j).left))
    (x y z : J) :
    Scheme.Hom.FinitePresentation (tripleOverlapStageModel D i M j W x y z).hom := by
  letI := hM x
  letI : QuasiSeparatedSpace ((baseChangeDiagram D i (M x)).obj j).left :=
    baseChangeDiagram_quasiSeparatedSpace D i (M x) j
  have hcompact : IsCompact ((W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left) ∩ W x z) :=
    QuasiSeparatedSpace.inter_isCompact _ _ (W x y).isOpen (hW x y)
      (W x z).isOpen (hW x z)
  letI : CompactSpace ((W x y ⊓ W x z :
      ((baseChangeDiagram D i (M x)).obj j).left.Opens).toScheme) :=
    isCompact_iff_compactSpace.mp hcompact
  change Scheme.Hom.FinitePresentation
    ((W x y ⊓ W x z).ι ≫ pullback.fst (D.map j.hom) (M x).hom)
  infer_instance

/-- The inverse-image equation for a triple model is forced by its two
specified pairwise inverse-image equations. -/
theorem tripleOverlapStageModel_preimage
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (X : Scheme.{u})
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X)
    [∀ x, IsOpenImmersion (a x)]
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y)) (x y z : J) :
    ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ (W x y ⊓ W x z) =
      chartTripleOpen (a x) (a y) (a z) := by
  rw [Scheme.Hom.preimage_inf, hW, hW]
  rfl

/-- The canonical triple rotation, transported only through the specified
pullback/open comparisons of the actual triple models. -/
def tripleTransitionAtLimit
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y)) (x y z : J) :
    (Over.pullback (c.π.app j.left)).obj (tripleOverlapStageModel D i M j W x y z) ⟶
      (Over.pullback (c.π.app j.left)).obj (tripleOverlapStageModel D i M j W y z x) :=
  (overlapModelLimitIsoOfEq D c i (M x) j (W x y ⊓ W x z) _
      (tripleOverlapStageModel_preimage D c i M X.left a j W hW x y z)).hom ≫
    chartTripleOpenOverMap X.hom (a x) (a y) (a z) _ _ (ha x) (ha y) ≫
      (overlapModelLimitIsoOfEq D c i (M y) j (W y z ⊓ W y x) _
        (tripleOverlapStageModel_preimage D c i M X.left a j W hW y z x)).inv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The specified limit rotations on the actual stage triple models
satisfy the cocycle by cancellation of their canonical comparisons. -/
theorem tripleTransitionAtLimit_cocycle
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y)) (x y z : J) :
    tripleTransitionAtLimit D c i M X a ha j W hW x y z ≫
      tripleTransitionAtLimit D c i M X a ha j W hW y z x ≫
      tripleTransitionAtLimit D c i M X a ha j W hW z x y = 𝟙 _ := by
  have ht : chartTripleOpenOverMap X.hom (a x) (a y) (a z) _ _ (ha x) (ha y) ≫
      chartTripleOpenOverMap X.hom (a y) (a z) (a x) _ _ (ha y) (ha z) ≫
      chartTripleOpenOverMap X.hom (a z) (a x) (a y) _ _ (ha z) (ha x) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact chartTripleOpenRotation_cocycle (a x) (a y) (a z)
  let e := overlapModelLimitIsoOfEq D c i (M x) j (W x y ⊓ W x z) _
    (tripleOverlapStageModel_preimage D c i M X.left a j W hW x y z)
  have hconj := congrArg (fun t ↦ e.hom ≫ t ≫ e.inv) ht
  simpa only [tripleTransitionAtLimit, Category.assoc, Iso.inv_hom_id_assoc,
    Category.id_comp, Iso.hom_inv_id] using hconj


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Descend finitely many specified cyclic triple maps and enforce their
cocycle at a common stage. All three maps in the relation are descended
maps; no inverse is selected from the cocycle. -/
theorem exists_cyclic_triple_models_stage_finite
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {J : Type v} [Finite J] (i : I) (N : J → J → J → Over (D.obj i))
    (hN : ∀ x y z, Scheme.Hom.FinitePresentation (N x y z).hom)
    (φ : ∀ x y z, (Over.pullback (c.π.app i)).obj (N x y z) ⟶
      (Over.pullback (c.π.app i)).obj (N y z x))
    (hcyc : ∀ x y z, φ x y z ≫ φ y z x ≫ φ z x y = 𝟙 _) :
    ∃ (j : Over i) (k : Over j.left)
      (t : ∀ x y z,
        (Over.pullback (D.map k.hom)).obj ((Over.pullback (D.map j.hom)).obj (N x y z)) ⟶
          (Over.pullback (D.map k.hom)).obj ((Over.pullback (D.map j.hom)).obj (N y z x))),
      (∀ x y z, t x y z ≫ t y z x ≫ t z x y = 𝟙 _) ∧ ∀ x y z,
        (limitPullbackComparison D c i j).hom.app (N x y z) ≫
            (limitPullbackComparison D c j.left k).hom.app
              ((Over.pullback (D.map j.hom)).obj (N x y z)) ≫
            (Over.pullback (c.π.app k.left)).map (t x y z) =
          φ x y z ≫ (limitPullbackComparison D c i j).hom.app (N y z x) ≫
            (limitPullbackComparison D c j.left k).hom.app
              ((Over.pullback (D.map j.hom)).obj (N y z x)) := by
  letI (p : J × J × J) : Scheme.Hom.FinitePresentation (N p.1 p.2.1 p.2.2).hom :=
    hN p.1 p.2.1 p.2.2
  obtain ⟨j, t, ht⟩ := exists_hom_stage_finite_with_comparison D c hc i
    (fun p : J × J × J ↦ N p.1 p.2.1 p.2.2)
    (fun p ↦ N p.2.1 p.2.2 p.1) (fun p ↦ φ p.1 p.2.1 p.2.2)
  let P := Over.pullback (D.map j.hom)
  let Q : Over (D.obj j.left) ⥤ Over c.pt := Over.pullback (c.π.app j.left)
  let α := limitPullbackComparison D c i j
  have ht' (x y z : J) : α.hom.app (N x y z) ≫ Q.map (t (x, y, z)) =
      φ x y z ≫ α.hom.app (N y z x) := ht (x, y, z)
  have hrel (x y z : J) :
      Q.map (t (x, y, z) ≫ t (y, z, x) ≫ t (z, x, y)) = Q.map (𝟙 _) := by
    rw [Q.map_id]
    apply (cancel_epi (α.hom.app (N x y z))).mp
    simp only [Q.map_comp, Category.assoc]
    rw [reassoc_of% ht' x y z, reassoc_of% ht' y z x, ht' z x y]
    calc
      _ = (φ x y z ≫ φ y z x ≫ φ z x y) ≫ α.hom.app (N x y z) := by
        simp only [Category.assoc]
      _ = α.hom.app (N x y z) := by rw [hcyc, Category.id_comp]
      _ = _ := (Category.comp_id _).symm
  let Z (p : J × J × J) := P.obj (N p.1 p.2.1 p.2.2)
  have hZ (p) : Scheme.Hom.FinitePresentation (Z p).hom := by
    change Scheme.Hom.FinitePresentation (pullback.snd (N p.1 p.2.1 p.2.2).hom _)
    infer_instance
  obtain ⟨l, f, hf⟩ := exists_eq_stage_finite_of_isCofiltered D c hc j.left Z Z hZ hZ
    (fun p ↦ t (p.1, p.2.1, p.2.2) ≫ t (p.2.1, p.2.2, p.1) ≫
      t (p.2.2, p.1, p.2.1)) (fun _ ↦ 𝟙 _) (fun p ↦ hrel p.1 p.2.1 p.2.2)
  let k : Over j.left := Over.mk f
  let R := Over.pullback (D.map f)
  refine ⟨j, k, (fun x y z ↦ R.map (t (x, y, z))), fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simpa [Z, P, R, k] using hf (x, y, z)
  · have hn := (limitPullbackComparison D c j.left k).hom.naturality (t (x, y, z))
    change Q.map (t (x, y, z)) ≫
        (limitPullbackComparison D c j.left k).hom.app (P.obj (N y z x)) =
      (limitPullbackComparison D c j.left k).hom.app (P.obj (N x y z)) ≫
        (Over.pullback (c.π.app l)).map (R.map (t (x, y, z))) at hn
    change α.hom.app (N x y z) ≫
        (limitPullbackComparison D c j.left k).hom.app (P.obj (N x y z)) ≫
          (Over.pullback (c.π.app l)).map (R.map (t (x, y, z))) =
      φ x y z ≫ α.hom.app (N y z x) ≫
        (limitPullbackComparison D c j.left k).hom.app (P.obj (N y z x))
    rw [← hn, ← Category.assoc, ht', Category.assoc]


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The rotations of the actual triple overlap models descend together
with their cocycle. Their limit comparison is the specified canonical
rotation over the original scheme, not an arbitrary triple isomorphism. -/
theorem exists_chart_triple_rotation_models_stage
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {J : Type v} [Finite J] (i : I) (M : J → Over (D.obj i))
    (hM : ∀ x, Scheme.Hom.FinitePresentation (M x).hom) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y))
    (hcompact : ∀ x y, IsCompact (W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) :
    ∃ (k : Over j.left) (l : Over k.left)
      (t : ∀ x y z,
        (Over.pullback (D.map l.hom)).obj ((Over.pullback (D.map k.hom)).obj
          (tripleOverlapStageModel D i M j W x y z)) ⟶
        (Over.pullback (D.map l.hom)).obj ((Over.pullback (D.map k.hom)).obj
          (tripleOverlapStageModel D i M j W y z x))),
      (∀ x y z, t x y z ≫ t y z x ≫ t z x y = 𝟙 _) ∧ ∀ x y z,
        (limitPullbackComparison D c j.left k).hom.app
            (tripleOverlapStageModel D i M j W x y z) ≫
          (limitPullbackComparison D c k.left l).hom.app
            ((Over.pullback (D.map k.hom)).obj
              (tripleOverlapStageModel D i M j W x y z)) ≫
          (Over.pullback (c.π.app l.left)).map (t x y z) =
        tripleTransitionAtLimit D c i M X a ha j W hW x y z ≫
          (limitPullbackComparison D c j.left k).hom.app
            (tripleOverlapStageModel D i M j W y z x) ≫
          (limitPullbackComparison D c k.left l).hom.app
            ((Over.pullback (D.map k.hom)).obj
              (tripleOverlapStageModel D i M j W y z x)) := by
  exact exists_cyclic_triple_models_stage_finite D c hc j.left
    (tripleOverlapStageModel D i M j W)
    (tripleOverlapStageModel_finitePresentation D i M hM j W hcompact)
    (tripleTransitionAtLimit D c i M X a ha j W hW)
    (tripleTransitionAtLimit_cocycle D c i M X a ha j W hW)


/-- The specified stage chart over the later stage base. -/
abbrev chartStageModel
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    (i : I) (M : Over (D.obj i)) (j : Over i) : Over (D.obj j.left) :=
  Over.mk (pullback.fst (D.map j.hom) M.hom)

/-- The overlap inclusion as a map over the stage base. -/
def overlapModelInclusion
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    (i : I) (M : Over (D.obj i)) (j : Over i)
    (W : ((baseChangeDiagram D i M).obj j).left.Opens) :
    overlapStageModel D i M j W ⟶ chartStageModel D i M j := Over.homMk W.ι

/-- The canonical chart comparison from its cartesian cone square. -/
def chartModelLimitIso
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (M : Over (D.obj i)) (j : Over i) :
    (Over.pullback (c.π.app j.left)).obj (chartStageModel D i M j) ≅
      Over.mk (pullback.fst (c.π.app i) M.hom) :=
  Over.isoMk (baseChangeCone_π_isPullback D i M c j).isoPullback.symm
    (baseChangeCone_π_isPullback D i M c j).isoPullback_inv_snd

@[reassoc (attr := simp)]
theorem chartModelLimitIso_inv_fst
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (M : Over (D.obj i)) (j : Over i) :
    (chartModelLimitIso D c i M j).inv.left ≫
        pullback.fst (pullback.fst (D.map j.hom) M.hom) (c.π.app j.left) =
      ((baseChangeCone D i M c).π.app j).left :=
  (baseChangeCone_π_isPullback D i M c j).isoPullback_hom_fst

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Projection formula after transport to a specified limit open. -/
@[reassoc (attr := simp)]
theorem overlapModelLimitIsoOfEq_hom_ι_π
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (M : Over (D.obj i)) (j : Over i)
    (W : ((baseChangeDiagram D i M).obj j).left.Opens)
    (V : ((baseChangeCone D i M c).pt).left.Opens)
    (hV : ((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ W = V) :
    (overlapModelLimitIsoOfEq D c i M j W V hV).hom.left ≫ V.ι ≫
        ((baseChangeCone D i M c).π.app j).left =
      pullback.fst (W.ι ≫ pullback.fst (D.map j.hom) M.hom)
        (c.π.app j.left) ≫ W.ι := by
  subst V
  simpa only [overlapModelLimitIsoOfEq, eqToIso_refl, Iso.trans_refl] using
    overlapModelLimitIso_hom_ι_π D c i M j W

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The overlap and chart comparisons commute with the actual overlap
inclusions. This fixes the comparisons on both pairs and triples. -/
theorem overlapModelLimitIsoOfEq_inclusion
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (M : Over (D.obj i)) (j : Over i)
    (W : ((baseChangeDiagram D i M).obj j).left.Opens)
    (V : ((baseChangeCone D i M c).pt).left.Opens)
    (hV : ((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ W = V) :
    (overlapModelLimitIsoOfEq D c i M j W V hV).hom ≫
        (Over.homMk V.ι : Over.mk (V.ι ≫ pullback.fst (c.π.app i) M.hom) ⟶
          Over.mk (pullback.fst (c.π.app i) M.hom)) =
      (Over.pullback (c.π.app j.left)).map (overlapModelInclusion D i M j W) ≫
        (chartModelLimitIso D c i M j).hom := by
  apply (cancel_mono (chartModelLimitIso D c i M j).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullbackHom_ext (c.π.app j.left)
    (overlapStageModel D i M j W) (chartStageModel D i M j)
  change (overlapModelLimitIsoOfEq D c i M j W V hV).hom.left ≫ V.ι ≫
      (chartModelLimitIso D c i M j).inv.left ≫
        pullback.fst (pullback.fst (D.map j.hom) M.hom) (c.π.app j.left) =
    ((Over.pullback (c.π.app j.left)).map (overlapModelInclusion D i M j W)).left ≫
      pullback.fst (pullback.fst (D.map j.hom) M.hom) (c.π.app j.left)
  rw [chartModelLimitIso_inv_fst, overlapModelLimitIsoOfEq_hom_ι_π]
  exact (pullback_map_fst (c.π.app j.left) (overlapModelInclusion D i M j W)).symm

/-- The specified restriction map between stage open models. -/
def openModelRestriction
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    (i : I) (M : Over (D.obj i)) (j : Over i)
    {W V : ((baseChangeDiagram D i M).obj j).left.Opens} (h : W ≤ V) :
    overlapStageModel D i M j W ⟶ overlapStageModel D i M j V :=
  Over.homMk (((baseChangeDiagram D i M).obj j).left.homOfLE h) (by
    change (((baseChangeDiagram D i M).obj j).left.homOfLE h) ≫
      (V.ι ≫ pullback.fst (D.map j.hom) M.hom) =
        W.ι ≫ pullback.fst (D.map j.hom) M.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the specified open-model comparison under restrictions. -/
theorem overlapModelLimitIsoOfEq_restriction
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    (i : I) (M : Over (D.obj i)) (j : Over i)
    {W V : ((baseChangeDiagram D i M).obj j).left.Opens} (h : W ≤ V)
    (W' V' : ((baseChangeCone D i M c).pt).left.Opens)
    (hW : ((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ W = W')
    (hV : ((baseChangeCone D i M c).π.app j).left ⁻¹ᵁ V = V')
    (h' : W' ≤ V') :
    (Over.pullback (c.π.app j.left)).map (openModelRestriction D i M j h) ≫
        (overlapModelLimitIsoOfEq D c i M j V V' hV).hom =
      (overlapModelLimitIsoOfEq D c i M j W W' hW).hom ≫
        (Over.homMk (((baseChangeCone D i M c).pt).left.homOfLE h') :
          Over.mk (W'.ι ≫ pullback.fst (c.π.app i) M.hom) ⟶
          Over.mk (V'.ι ≫ pullback.fst (c.π.app i) M.hom)) := by
  let incV : Over.mk (V'.ι ≫ pullback.fst (c.π.app i) M.hom) ⟶
      Over.mk (pullback.fst (c.π.app i) M.hom) := Over.homMk V'.ι
  apply (cancel_mono incV).mp
  have hs : openModelRestriction D i M j h ≫ overlapModelInclusion D i M j V =
      overlapModelInclusion D i M j W := by
    apply Over.OverMorphism.ext
    exact Scheme.homOfLE_ι _ h
  have hl : (Over.homMk (((baseChangeCone D i M c).pt).left.homOfLE h') :
      Over.mk (W'.ι ≫ pullback.fst (c.π.app i) M.hom) ⟶
      Over.mk (V'.ι ≫ pullback.fst (c.π.app i) M.hom)) ≫ incV =
        Over.homMk W'.ι := by
    apply Over.OverMorphism.ext
    exact Scheme.homOfLE_ι _ h'
  simp only [Category.assoc, hl]
  rw [overlapModelLimitIsoOfEq_inclusion, ← Category.assoc, ← Functor.map_comp, hs]
  exact (overlapModelLimitIsoOfEq_inclusion D c i M j W W' hW).symm


/-- The two canonical restrictions of a stage triple open. -/
def tripleModelFirstRestriction
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens) (x y z : J) :
    tripleOverlapStageModel D i M j W x y z ⟶ overlapStageModel D i (M x) j (W x y) :=
  openModelRestriction D i (M x) j (show W x y ⊓ W x z ≤ W x y from inf_le_left)

def tripleModelSecondRestriction
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens) (x y z : J) :
    tripleOverlapStageModel D i M j W x y z ⟶ overlapStageModel D i (M x) j (W x z) :=
  openModelRestriction D i (M x) j (show W x y ⊓ W x z ≤ W x z from inf_le_right)

set_option maxHeartbeats 1000000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical triple and pair transitions obey the restriction
relation after their specified limit comparisons. This is the equation
which must be enforced together with the cocycle at the final stage. -/
theorem tripleTransitionAtLimit_pair
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (X : Over c.pt)
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y)) (x y z : J) :
    tripleTransitionAtLimit D c i M X a ha j W hW x y z ≫
        (Over.pullback (c.π.app j.left)).map (tripleModelSecondRestriction D i M j W y z x) =
      (Over.pullback (c.π.app j.left)).map (tripleModelFirstRestriction D i M j W x y z) ≫
        overlapTransitionAtLimit D c i M X a ha j W hW x y := by
  let F : Over (D.obj j.left) ⥤ Over c.pt := Over.pullback (c.π.app j.left)
  let E (x y : J) := overlapModelLimitIsoOfEq D c i (M x) j (W x y) _ (hW x y)
  let T (x y z : J) := overlapModelLimitIsoOfEq D c i (M x) j (W x y ⊓ W x z) _
    (tripleOverlapStageModel_preimage D c i M X.left a j W hW x y z)
  let r₁ : Over.mk ((chartTripleOpen (a x) (a y) (a z)).ι ≫
      pullback.fst (c.π.app i) (M x).hom) ⟶
      Over.mk ((chartOverlap (a x) (a y)).ι ≫ pullback.fst (c.π.app i) (M x).hom) :=
    Over.homMk (((baseChangeCone D i (M x) c).pt).left.homOfLE
      (show chartTripleOpen (a x) (a y) (a z) ≤ chartOverlap (a x) (a y) from inf_le_left))
  let r₂ : Over.mk ((chartTripleOpen (a y) (a z) (a x)).ι ≫
      pullback.fst (c.π.app i) (M y).hom) ⟶
      Over.mk ((chartOverlap (a y) (a x)).ι ≫ pullback.fst (c.π.app i) (M y).hom) :=
    Over.homMk (((baseChangeCone D i (M y) c).pt).left.homOfLE
      (show chartTripleOpen (a y) (a z) (a x) ≤ chartOverlap (a y) (a x) from inf_le_right))
  let m₂ := chartOverlapOverMap X.hom (a x) (a y) _ _ (ha x) (ha y)
  let m₃ := chartTripleOpenOverMap X.hom (a x) (a y) (a z) _ _ (ha x) (ha y)
  have h₁ := overlapModelLimitIsoOfEq_restriction D c i (M x) j
    (show W x y ⊓ W x z ≤ W x y from inf_le_left)
    (chartTripleOpen (a x) (a y) (a z)) (chartOverlap (a x) (a y))
    (tripleOverlapStageModel_preimage D c i M X.left a j W hW x y z) (hW x y)
    (show chartTripleOpen (a x) (a y) (a z) ≤ chartOverlap (a x) (a y) from inf_le_left)
  change F.map (tripleModelFirstRestriction D i M j W x y z) ≫ (E x y).hom =
    (T x y z).hom ≫ r₁ at h₁
  have h₂ := overlapModelLimitIsoOfEq_restriction D c i (M y) j
    (show W y z ⊓ W y x ≤ W y x from inf_le_right)
    (chartTripleOpen (a y) (a z) (a x)) (chartOverlap (a y) (a x))
    (tripleOverlapStageModel_preimage D c i M X.left a j W hW y z x) (hW y x)
    (show chartTripleOpen (a y) (a z) (a x) ≤ chartOverlap (a y) (a x) from inf_le_right)
  change F.map (tripleModelSecondRestriction D i M j W y z x) ≫ (E y x).hom =
    (T y z x).hom ≫ r₂ at h₂
  have hcan : m₃ ≫ r₂ = r₁ ≫ m₂ := by
    apply Over.OverMorphism.ext
    exact chartTripleOpenRotation_pair (a x) (a y) (a z)
  apply (cancel_mono (E y x).hom).mp
  change (T x y z).hom ≫ m₃ ≫ (T y z x).inv ≫
      F.map (tripleModelSecondRestriction D i M j W y z x) ≫ (E y x).hom =
    F.map (tripleModelFirstRestriction D i M j W x y z) ≫ (E x y).hom ≫
      m₂ ≫ (E y x).inv ≫ (E y x).hom
  rw [h₂]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hcan, ← Category.assoc, ← h₁, Category.assoc]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Both restrictions of an actual triple open have the same inclusion in its chart. -/
theorem tripleModelRestrictions_inclusion
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    {J : Type v} (i : I) (M : J → Over (D.obj i)) (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens) (x y z : J) :
    tripleModelFirstRestriction D i M j W x y z ≫
        overlapModelInclusion D i (M x) j (W x y) =
      tripleModelSecondRestriction D i M j W x y z ≫
        overlapModelInclusion D i (M x) j (W x z) := by
  apply Over.OverMorphism.ext
  change ((baseChangeDiagram D i (M x)).obj j).left.homOfLE
      (show W x y ⊓ W x z ≤ W x y from inf_le_left) ≫ (W x y).ι =
    ((baseChangeDiagram D i (M x)).obj j).left.homOfLE
      (show W x y ⊓ W x z ≤ W x z from inf_le_right) ≫ (W x z).ι
  rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The pair transitions, triple rotations and their restriction equations all descend
together. Every map in the conclusion lives at the same final stage, on the same base
changes of the specified overlap objects. The second restriction equation follows from
the first, the two inverse equations and the triple cocycle. -/
theorem exists_chart_gluing_relations_stage
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    {J : Type v} [Finite J] (i : I) (M : J → Over (D.obj i))
    (hM : ∀ x, Scheme.Hom.FinitePresentation (M x).hom) (X : Over c.pt)
    (a : ∀ x, (baseChangeCone D i (M x) c).pt.left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y))
    (hcompact : ∀ x y, IsCompact (W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) :
    let B := fun x y ↦ overlapStageModel D i (M x) j (W x y)
    let C := tripleOverlapStageModel D i M j W
    let r₁ := tripleModelFirstRestriction D i M j W
    let r₂ := tripleModelSecondRestriction D i M j W
    let inc := fun x y ↦ overlapModelInclusion D i (M x) j (W x y)
    ∃ (k : Over j.left) (l : Over k.left),
      let P := Over.pullback (D.map k.hom)
      let T := Over.pullback (D.map l.hom)
      ∃ (p : ∀ x y, T.obj (P.obj (B x y)) ⟶ T.obj (P.obj (B y x)))
        (q : ∀ x y z, T.obj (P.obj (C x y z)) ⟶ T.obj (P.obj (C y z x))),
        (∀ x, p x x = 𝟙 _) ∧
        (∀ x y, p x y ≫ p y x = 𝟙 _) ∧
        (∀ x y, p y x ≫ p x y = 𝟙 _) ∧
        (∀ x y z, q x y z ≫ q y z x ≫ q z x y = 𝟙 _) ∧
        (∀ x y z, q x y z ≫ T.map (P.map (r₂ y z x)) =
          T.map (P.map (r₁ x y z)) ≫ p x y) ∧
        (∀ x y z, q x y z ≫ T.map (P.map (r₁ y z x)) ≫ T.map (P.map (inc y z)) =
          T.map (P.map (r₁ x y z)) ≫ p x y ≫ T.map (P.map (inc y x))) ∧
        (∀ x y z, q x y z ≫ q y z x ≫ T.map (P.map (r₁ z x y)) =
          T.map (P.map (r₂ x y z)) ≫ p x z) ∧
        (∀ x y, (Over.pullback (c.π.app l.left)).map (p x y) ≫
            (limitPullbackComparisonIso D c l.hom (P.obj (B y x))).hom ≫
            (limitPullbackComparisonIso D c k.hom (B y x)).hom =
          (limitPullbackComparisonIso D c l.hom (P.obj (B x y))).hom ≫
            (limitPullbackComparisonIso D c k.hom (B x y)).hom ≫
            overlapTransitionAtLimit D c i M X a ha j W hW x y) ∧
        ∀ x y z, (Over.pullback (c.π.app l.left)).map (q x y z) ≫
            (limitPullbackComparisonIso D c l.hom (P.obj (C y z x))).hom ≫
            (limitPullbackComparisonIso D c k.hom (C y z x)).hom =
          (limitPullbackComparisonIso D c l.hom (P.obj (C x y z))).hom ≫
            (limitPullbackComparisonIso D c k.hom (C x y z)).hom ≫
            tripleTransitionAtLimit D c i M X a ha j W hW x y z := by
  classical
  let B := fun x y ↦ overlapStageModel D i (M x) j (W x y)
  let C := tripleOverlapStageModel D i M j W
  let r₁ := tripleModelFirstRestriction D i M j W
  let r₂ := tripleModelSecondRestriction D i M j W
  let inc := fun x y ↦ overlapModelInclusion D i (M x) j (W x y)
  have hB (x y : J) : Scheme.Hom.FinitePresentation (B x y).hom := by
    letI := hM x
    letI : QuasiSeparatedSpace ((baseChangeDiagram D i (M x)).obj j).left :=
      baseChangeDiagram_quasiSeparatedSpace D i (M x) j
    letI : CompactSpace (W x y) := isCompact_iff_compactSpace.mp (hcompact x y)
    dsimp [B, overlapStageModel]
    infer_instance
  have hC := tripleOverlapStageModel_finitePresentation D i M hM j W hcompact
  let H := (J × J) ⊕ (J × J × J)
  let Z : H → Over (D.obj j.left)
    | .inl (x, y) => B x y
    | .inr (x, y, z) => C x y z
  let rot : H → H
    | .inl (x, y) => .inl (y, x)
    | .inr (x, y, z) => .inr (y, z, x)
  have hZ : ∀ h, Scheme.Hom.FinitePresentation (Z h).hom
    | .inl (x, y) => hB x y
    | .inr (x, y, z) => hC x y z
  let R : Over (D.obj j.left) ⥤ Over c.pt := Over.pullback (c.π.app j.left)
  let φ : ∀ h, R.obj (Z h) ⟶ R.obj (Z (rot h))
    | .inl (x, y) => overlapTransitionAtLimit D c i M X a ha j W hW x y
    | .inr (x, y, z) => tripleTransitionAtLimit D c i M X a ha j W hW x y z
  obtain ⟨k₀, f, ψ, hψ⟩ := exists_hom_stage_finite_of_isCofiltered D c hc j.left
    Z (fun h ↦ Z (rot h)) hZ (fun h ↦ hZ (rot h)) φ
  let k : Over j.left := Over.mk f
  let P := Over.pullback (D.map f)
  let Q : Over (D.obj k₀) ⥤ Over c.pt := Over.pullback (c.π.app k₀)
  let α (Y : Over (D.obj j.left)) := (limitPullbackComparisonIso D c f Y).hom
  let p (x y : J) := ψ (.inl (x, y))
  let q (x y z : J) := ψ (.inr (x, y, z))
  have hp (x y : J) : Q.map (p x y) ≫ α (B y x) =
      α (B x y) ≫ overlapTransitionAtLimit D c i M X a ha j W hW x y :=
    hψ (.inl (x, y))
  have hq (x y z : J) : Q.map (q x y z) ≫ α (C y z x) =
      α (C x y z) ≫ tripleTransitionAtLimit D c i M X a ha j W hW x y z :=
    hψ (.inr (x, y, z))
  have hn₁ (x y z : J) : Q.map (P.map (r₁ x y z)) ≫ α (B x y) =
      α (C x y z) ≫ R.map (r₁ x y z) :=
    limitPullbackComparisonIso_naturality D c f (r₁ x y z)
  have hn₂ (x y z : J) : Q.map (P.map (r₂ x y z)) ≫ α (B x z) =
      α (C x y z) ≫ R.map (r₂ x y z) :=
    limitPullbackComparisonIso_naturality D c f (r₂ x y z)
  have hd (x : J) : Q.map (p x x) = Q.map (𝟙 (P.obj (B x x))) := by
    rw [Q.map_id]
    apply (cancel_mono (α (B x x))).mp
    rw [hp, overlapTransitionAtLimit_self, Category.comp_id, Category.id_comp]
  have hi (x y : J) : Q.map (p x y ≫ p y x) = Q.map (𝟙 (P.obj (B x y))) := by
    rw [Q.map_comp, Q.map_id]
    apply (cancel_mono (α (B x y))).mp
    simp only [Category.assoc, Category.id_comp]
    rw [hp y x, reassoc_of% hp x y, overlapTransitionAtLimit_reverse, Category.comp_id]
    exact (Category.id_comp (α (B x y))).symm
  have hcy (x y z : J) : Q.map (q x y z ≫ q y z x ≫ q z x y) =
      Q.map (𝟙 (P.obj (C x y z))) := by
    simp only [Q.map_comp, Q.map_id]
    apply (cancel_mono (α (C x y z))).mp
    simp only [Category.assoc, Category.id_comp]
    rw [hq z x y, reassoc_of% hq y z x, reassoc_of% hq x y z,
      tripleTransitionAtLimit_cocycle, Category.comp_id]
    exact (Category.id_comp (α (C x y z))).symm
  have hfac (x y z : J) : Q.map (q x y z ≫ P.map (r₂ y z x)) =
      Q.map (P.map (r₁ x y z) ≫ p x y) := by
    simp only [Q.map_comp]
    apply (cancel_mono (α (B y x))).mp
    simp only [Category.assoc]
    rw [hn₂ y z x, reassoc_of% hq x y z, hp x y, reassoc_of% hn₁ x y z,
      tripleTransitionAtLimit_pair]
  let Eqn := J ⊕ ((J × J) ⊕ ((J × J × J) ⊕ (J × J × J)))
  let S : Eqn → Over (D.obj k₀)
    | .inl x => P.obj (B x x)
    | .inr (.inl (x, y)) => P.obj (B x y)
    | .inr (.inr (.inl (x, y, z))) => P.obj (C x y z)
    | .inr (.inr (.inr (x, y, z))) => P.obj (C x y z)
  let V : Eqn → Over (D.obj k₀)
    | .inl x => P.obj (B x x)
    | .inr (.inl (x, y)) => P.obj (B x y)
    | .inr (.inr (.inl (x, y, z))) => P.obj (C x y z)
    | .inr (.inr (.inr (x, y, _))) => P.obj (B y x)
  let lhs : ∀ e, S e ⟶ V e
    | .inl x => p x x
    | .inr (.inl (x, y)) => p x y ≫ p y x
    | .inr (.inr (.inl (x, y, z))) => q x y z ≫ q y z x ≫ q z x y
    | .inr (.inr (.inr (x, y, z))) => q x y z ≫ P.map (r₂ y z x)
  let rhs : ∀ e, S e ⟶ V e
    | .inl _ => 𝟙 _
    | .inr (.inl _) => 𝟙 _
    | .inr (.inr (.inl _)) => 𝟙 _
    | .inr (.inr (.inr (x, y, z))) => P.map (r₁ x y z) ≫ p x y
  have hPB (x y : J) : Scheme.Hom.FinitePresentation (P.obj (B x y)).hom := by
    letI := hB x y
    dsimp [P]
    infer_instance
  have hPC (x y z : J) : Scheme.Hom.FinitePresentation (P.obj (C x y z)).hom := by
    letI := hC x y z
    dsimp [P]
    infer_instance
  have hS : ∀ e, Scheme.Hom.FinitePresentation (S e).hom
    | .inl x => hPB x x
    | .inr (.inl (x, y)) => hPB x y
    | .inr (.inr (.inl (x, y, z))) => hPC x y z
    | .inr (.inr (.inr (x, y, z))) => hPC x y z
  have hV : ∀ e, Scheme.Hom.FinitePresentation (V e).hom
    | .inl x => hPB x x
    | .inr (.inl (x, y)) => hPB x y
    | .inr (.inr (.inl (x, y, z))) => hPC x y z
    | .inr (.inr (.inr (x, y, _))) => hPB y x
  have he : ∀ e, Q.map (lhs e) = Q.map (rhs e)
    | .inl x => hd x
    | .inr (.inl (x, y)) => hi x y
    | .inr (.inr (.inl (x, y, z))) => hcy x y z
    | .inr (.inr (.inr (x, y, z))) => hfac x y z
  obtain ⟨l₀, g, hg⟩ := exists_eq_stage_finite_of_isCofiltered D c hc k₀ S V hS hV lhs rhs he
  let l : Over k.left := Over.mk g
  let T := Over.pullback (D.map g)
  let p' (x y : J) := T.map (p x y)
  let q' (x y z : J) := T.map (q x y z)
  have hd' (x : J) : p' x x = 𝟙 _ := by
    have h := hg (.inl x)
    change T.map (p x x) = T.map (𝟙 (P.obj (B x x))) at h
    simpa only [T.map_id] using h
  have hi' (x y : J) : p' x y ≫ p' y x = 𝟙 _ := by
    have h := hg (.inr (.inl (x, y)))
    change T.map (p x y ≫ p y x) = T.map (𝟙 (P.obj (B x y))) at h
    simpa only [T.map_comp, T.map_id] using h
  have hcy' (x y z : J) : q' x y z ≫ q' y z x ≫ q' z x y = 𝟙 _ := by
    have h := hg (.inr (.inr (.inl (x, y, z))))
    change T.map (q x y z ≫ q y z x ≫ q z x y) = T.map (𝟙 (P.obj (C x y z))) at h
    simpa only [T.map_comp, T.map_id] using h
  have hf' (x y z : J) : q' x y z ≫ T.map (P.map (r₂ y z x)) =
      T.map (P.map (r₁ x y z)) ≫ p' x y := by
    have h := hg (.inr (.inr (.inr (x, y, z))))
    change T.map (q x y z ≫ P.map (r₂ y z x)) = T.map (P.map (r₁ x y z) ≫ p x y) at h
    simpa only [T.map_comp] using h
  refine ⟨k, l, p', q', hd', hi', fun x y ↦ hi' y x, hcy', hf', ?_, ?_, ?_, ?_⟩
  · intro x y z
    change q' x y z ≫ T.map (P.map (r₁ y z x)) ≫ T.map (P.map (inc y z)) =
      T.map (P.map (r₁ x y z)) ≫ p' x y ≫ T.map (P.map (inc y x))
    have hs : T.map (P.map (r₁ y z x)) ≫ T.map (P.map (inc y z)) =
        T.map (P.map (r₂ y z x)) ≫ T.map (P.map (inc y x)) := by
      simpa only [P.map_comp, T.map_comp] using
        congrArg (fun v ↦ T.map (P.map v))
          (tripleModelRestrictions_inclusion D i M j W y z x)
    rw [hs, ← Category.assoc, hf', Category.assoc]
  · intro x y z
    change q' x y z ≫ q' y z x ≫ T.map (P.map (r₁ z x y)) =
      T.map (P.map (r₂ x y z)) ≫ p' x z
    haveI : IsIso (p' z x) := ⟨⟨p' x z, hi' z x, hi' x z⟩⟩
    apply (cancel_mono (p' z x)).mp
    simp only [Category.assoc]
    rw [← hf' z x y, hi' x z, Category.comp_id]
    simpa only [Category.assoc, Category.id_comp] using
      congrArg (fun v ↦ v ≫ T.map (P.map (r₂ x y z))) (hcy' x y z)
  · intro x y
    have hn := limitPullbackComparisonIso_naturality D c g (p x y)
    change (Over.pullback (c.π.app l₀)).map (T.map (p x y)) ≫
        (limitPullbackComparisonIso D c g (P.obj (B y x))).hom =
      (limitPullbackComparisonIso D c g (P.obj (B x y))).hom ≫ Q.map (p x y) at hn
    change (Over.pullback (c.π.app l₀)).map (T.map (p x y)) ≫
        (limitPullbackComparisonIso D c g (P.obj (B y x))).hom ≫ α (B y x) =
      (limitPullbackComparisonIso D c g (P.obj (B x y))).hom ≫ α (B x y) ≫ _
    rw [reassoc_of% hn, hp]
  · intro x y z
    have hn := limitPullbackComparisonIso_naturality D c g (q x y z)
    change (Over.pullback (c.π.app l₀)).map (T.map (q x y z)) ≫
        (limitPullbackComparisonIso D c g (P.obj (C y z x))).hom =
      (limitPullbackComparisonIso D c g (P.obj (C x y z))).hom ≫ Q.map (q x y z) at hn
    change (Over.pullback (c.π.app l₀)).map (T.map (q x y z)) ≫
        (limitPullbackComparisonIso D c g (P.obj (C y z x))).hom ≫ α (C y z x) =
      (limitPullbackComparisonIso D c g (P.obj (C x y z))).hom ≫ α (C x y z) ≫ _
    rw [reassoc_of% hn, hq]


section StageGluing

set_option maxHeartbeats 400000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
variable {J : Type u} (i : I) (M : J → Over (D.obj i)) (j : Over i)
variable (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The actual intersection open, with its two restriction maps, is the
pullback of the two overlap inclusions, also in the category over the base. -/
theorem tripleModelRestrictions_isPullback (x y z : J) :
    IsPullback (tripleModelFirstRestriction D i M j W x y z)
      (tripleModelSecondRestriction D i M j W x y z)
      (overlapModelInclusion D i (M x) j (W x y))
      (overlapModelInclusion D i (M x) j (W x z)) := by
  apply IsPullback.of_map (Over.forget (D.obj j.left))
    (tripleModelRestrictions_inclusion D i M j W x y z)
  exact AlgebraicGeometry.isPullback_opens_inf (W x y) (W x z)

variable (k : Over j.left) (l : Over k.left)

local notation "𝒫" => Over.pullback (D.map k.hom)
local notation "𝒯" => Over.pullback (D.map l.hom)
local notation "ℱ" => 𝒫 ⋙ 𝒯 ⋙ Over.forget (D.obj l.left)
local notation "A" => fun x ↦ chartStageModel D i (M x) j
local notation "B" => fun x y ↦ overlapStageModel D i (M x) j (W x y)
local notation "C" => tripleOverlapStageModel D i M j W
local notation "inc" => fun x y ↦ overlapModelInclusion D i (M x) j (W x y)
local notation "r₁" => tripleModelFirstRestriction D i M j W
local notation "r₂" => tripleModelSecondRestriction D i M j W

/-- Base change preserves the actual triple intersection square. -/
theorem stageTripleRestrictions_isPullback (x y z : J) :
    IsPullback ((ℱ).map (r₁ x y z)) ((ℱ).map (r₂ x y z))
      ((ℱ).map (inc x y)) ((ℱ).map (inc x z)) :=
  (tripleModelRestrictions_isPullback D i M j W x y z).map ℱ

/-- The canonical comparison to the pullback used by `Scheme.GlueData`.
Both directions come from proved pullback universal properties. -/
def stageTriplePullbackIso (x y z : J) :
    (ℱ).obj (C x y z) ≅ pullback ((ℱ).map (inc x y)) ((ℱ).map (inc x z)) :=
  (stageTripleRestrictions_isPullback D i M j W k l x y z).isoPullback

/-- Transport the specified stage rotation through the canonical
intersection/pullback comparisons; no comparison is chosen as input. -/
def stageTripleRotation
    (q : ∀ x y z : J, (𝒯).obj ((𝒫).obj (C x y z)) ⟶ (𝒯).obj ((𝒫).obj (C y z x)))
    (x y z : J) :
    pullback ((ℱ).map (inc x y)) ((ℱ).map (inc x z)) ⟶
      pullback ((ℱ).map (inc y z)) ((ℱ).map (inc y x)) :=
  (stageTriplePullbackIso D i M j W k l x y z).inv ≫ (q x y z).left ≫
    (stageTriplePullbackIso D i M j W k l y z x).hom

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Construct the canonical mathlib gluing datum from the actual stage
charts, their open inclusions, and the simultaneously descended pair and
triple maps. The diagonal hypothesis is an equality of actual chart opens. -/
def stageGlueData
    (hdiag : ∀ x : J, W x x = ⊤)
    (p : ∀ x y : J, (𝒯).obj ((𝒫).obj (B x y)) ⟶ (𝒯).obj ((𝒫).obj (B y x)))
    (q : ∀ x y z : J, (𝒯).obj ((𝒫).obj (C x y z)) ⟶ (𝒯).obj ((𝒫).obj (C y z x)))
    (hp : ∀ x : J, p x x = 𝟙 _)
    (hq : ∀ x y z : J, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
    (hfac : ∀ x y z : J, q x y z ≫ (𝒯).map ((𝒫).map (r₂ y z x)) =
      (𝒯).map ((𝒫).map (r₁ x y z)) ≫ p x y) : Scheme.GlueData.{u} where
  J := J
  U x := (ℱ).obj (A x)
  V xy := (ℱ).obj (B xy.1 xy.2)
  f x y := (ℱ).map (inc x y)
  f_open x y := MorphismProperty.overPullbackMap (P := @IsOpenImmersion)
    (D.map l.hom) ((𝒫).map (inc x y))
    (MorphismProperty.overPullbackMap (P := @IsOpenImmersion)
      (D.map k.hom) (inc x y) (show IsOpenImmersion (W x y).ι from inferInstance))
  f_mono x y := by
    haveI : IsOpenImmersion ((ℱ).map (inc x y)) :=
      MorphismProperty.overPullbackMap (P := @IsOpenImmersion)
        (D.map l.hom) ((𝒫).map (inc x y))
        (MorphismProperty.overPullbackMap (P := @IsOpenImmersion)
          (D.map k.hom) (inc x y) (show IsOpenImmersion (W x y).ι from inferInstance))
    infer_instance
  f_hasPullback x y z := by
    haveI : IsOpenImmersion ((ℱ).map (inc x y)) :=
      MorphismProperty.overPullbackMap (P := @IsOpenImmersion)
        (D.map l.hom) ((𝒫).map (inc x y))
        (MorphismProperty.overPullbackMap (P := @IsOpenImmersion)
          (D.map k.hom) (inc x y) (show IsOpenImmersion (W x y).ι from inferInstance))
    infer_instance
  f_id x := by
    haveI : IsIso (inc x x) := by
      haveI : IsIso ((Over.forget (D.obj j.left)).map (inc x x)) := by
        change IsIso (W x x).ι
        rw [hdiag]
        exact (((baseChangeDiagram D i (M x)).obj j).left.topIso).isIso_hom
      exact isIso_of_reflects_iso (inc x x) (Over.forget (D.obj j.left))
    exact (ℱ).map_isIso (inc x x)
  t x y := (p x y).left
  t_id x := by simpa using congrArg (fun f ↦ f.left) (hp x)
  t' := stageTripleRotation D i M j W k l q
  t_fac x y z := by
    have h := congrArg (fun f ↦ f.left) (hfac x y z)
    change (q x y z).left ≫ (ℱ).map (r₂ y z x) =
      (ℱ).map (r₁ x y z) ≫ (p x y).left at h
    change ((stageTriplePullbackIso D i M j W k l x y z).inv ≫
      (q x y z).left ≫ (stageTriplePullbackIso D i M j W k l y z x).hom) ≫
      pullback.snd _ _ = pullback.fst _ _ ≫ (p x y).left
    simp only [stageTriplePullbackIso, Category.assoc, IsPullback.isoPullback_hom_snd]
    rw [h, ← Category.assoc, IsPullback.isoPullback_inv_fst]
  cocycle x y z := by
    have h := congrArg (fun f ↦ f.left) (hq x y z)
    change (q x y z).left ≫ (q y z x).left ≫ (q z x y).left = 𝟙 _ at h
    change ((stageTriplePullbackIso D i M j W k l x y z).inv ≫
      (q x y z).left ≫ (stageTriplePullbackIso D i M j W k l y z x).hom) ≫
      ((stageTriplePullbackIso D i M j W k l y z x).inv ≫
      (q y z x).left ≫ (stageTriplePullbackIso D i M j W k l z x y).hom) ≫
      ((stageTriplePullbackIso D i M j W k l z x y).inv ≫
      (q z x y).left ≫ (stageTriplePullbackIso D i M j W k l x y z).hom) = 𝟙 _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc ((q y z x).left), ← Category.assoc ((q x y z).left), h]
    simp


/-- The stage chart structure maps agree on the actual overlap maps,
because the pair transitions were descended as morphisms over the base. -/
theorem stageGlueData_structure_compatible
    (hdiag : ∀ x : J, W x x = ⊤)
    (p : ∀ x y : J, (𝒯).obj ((𝒫).obj (B x y)) ⟶ (𝒯).obj ((𝒫).obj (B y x)))
    (q : ∀ x y z : J, (𝒯).obj ((𝒫).obj (C x y z)) ⟶ (𝒯).obj ((𝒫).obj (C y z x)))
    (hp : ∀ x : J, p x x = 𝟙 _)
    (hq : ∀ x y z : J, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
    (hfac : ∀ x y z : J, q x y z ≫ (𝒯).map ((𝒫).map (r₂ y z x)) =
      (𝒯).map ((𝒫).map (r₁ x y z)) ≫ p x y)
    (x y : J) :
    (stageGlueData D i M j W k l hdiag p q hp hq hfac).f x y ≫
        ((𝒯).obj ((𝒫).obj (A x))).hom =
      (stageGlueData D i M j W k l hdiag p q hp hq hfac).t x y ≫
        (stageGlueData D i M j W k l hdiag p q hp hq hfac).f y x ≫
          ((𝒯).obj ((𝒫).obj (A y))).hom := by
  change ((𝒯).map ((𝒫).map (inc x y))).left ≫ ((𝒯).obj ((𝒫).obj (A x))).hom =
    (p x y).left ≫ ((𝒯).map ((𝒫).map (inc y x))).left ≫ ((𝒯).obj ((𝒫).obj (A y))).hom
  rw [Over.w, Over.w, Over.w]

/-- The actual glued object over the final common stage. -/
def stageGluedModel
    (hdiag : ∀ x : J, W x x = ⊤)
    (p : ∀ x y : J, (𝒯).obj ((𝒫).obj (B x y)) ⟶ (𝒯).obj ((𝒫).obj (B y x)))
    (q : ∀ x y z : J, (𝒯).obj ((𝒫).obj (C x y z)) ⟶ (𝒯).obj ((𝒫).obj (C y z x)))
    (hp : ∀ x : J, p x x = 𝟙 _)
    (hq : ∀ x y z : J, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
    (hfac : ∀ x y z : J, q x y z ≫ (𝒯).map ((𝒫).map (r₂ y z x)) =
      (𝒯).map ((𝒫).map (r₁ x y z)) ≫ p x y) : Over (D.obj l.left) :=
  gluedModel (stageGlueData D i M j W k l hdiag p q hp hq hfac)
    (fun x ↦ ((𝒯).obj ((𝒫).obj (A x))).hom)
    (stageGlueData_structure_compatible D i M j W k l hdiag p q hp hq hfac)


@[reassoc (attr := simp)]
theorem stageGluedModel_ι
    (hdiag : ∀ x : J, W x x = ⊤)
    (p : ∀ x y : J, (𝒯).obj ((𝒫).obj (B x y)) ⟶ (𝒯).obj ((𝒫).obj (B y x)))
    (q : ∀ x y z : J, (𝒯).obj ((𝒫).obj (C x y z)) ⟶ (𝒯).obj ((𝒫).obj (C y z x)))
    (hp : ∀ x : J, p x x = 𝟙 _)
    (hq : ∀ x y z : J, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
    (hfac : ∀ x y z : J, q x y z ≫ (𝒯).map ((𝒫).map (r₂ y z x)) =
      (𝒯).map ((𝒫).map (r₁ x y z)) ≫ p x y)
    (x : J) :
    (stageGlueData D i M j W k l hdiag p q hp hq hfac).ι x ≫
        (stageGluedModel D i M j W k l hdiag p q hp hq hfac).hom =
      ((𝒯).obj ((𝒫).obj (A x))).hom :=
  gluedStructureMap_ι (stageGlueData D i M j W k l hdiag p q hp hq hfac)
    (fun x ↦ ((𝒯).obj ((𝒫).obj (A x))).hom)
    (stageGlueData_structure_compatible D i M j W k l hdiag p q hp hq hfac) x

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Finite presentation of the actual stage gluing. Affineness of the
charts is preserved by the affine transition maps, and the compact
stage overlaps are finitely presented open subschemes. -/
theorem stageGluedModel_finitePresentation
    (hdiag : ∀ x : J, W x x = ⊤)
    (p : ∀ x y : J, (𝒯).obj ((𝒫).obj (B x y)) ⟶ (𝒯).obj ((𝒫).obj (B y x)))
    (q : ∀ x y z : J, (𝒯).obj ((𝒫).obj (C x y z)) ⟶ (𝒯).obj ((𝒫).obj (C y z x)))
    (hp : ∀ x : J, p x x = 𝟙 _)
    (hq : ∀ x y z : J, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
    (hfac : ∀ x y z : J, q x y z ≫ (𝒯).map ((𝒫).map (r₂ y z x)) =
      (𝒯).map ((𝒫).map (r₁ x y z)) ≫ p x y)
    [Finite J] [∀ s, CompactSpace (D.obj s)] [∀ s, QuasiSeparatedSpace (D.obj s)]
    [∀ {s t : I} (f : s ⟶ t), IsAffineHom (D.map f)]
    (hM : ∀ x : J, Scheme.Hom.FinitePresentation (M x).hom)
    (haff : ∀ x : J, IsAffine (M x).left)
    (hcompact : ∀ x y : J, IsCompact (W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) :
    Scheme.Hom.FinitePresentation
      (stageGluedModel D i M j W k l hdiag p q hp hq hfac).hom := by
  let G := stageGlueData D i M j W k l hdiag p q hp hq hfac
  letI : Finite G.J := inferInstanceAs (Finite J)
  haveI (x : J) : IsAffine (G.U x) := by
    letI := haff x
    change IsAffine (pullback ((𝒫).obj (A x)).hom (D.map l.hom))
    haveI : IsAffine (A x).left := by
      change IsAffine (pullback (D.map j.hom) (M x).hom)
      infer_instance
    haveI : IsAffine ((𝒫).obj (A x)).left := by
      change IsAffine (pullback (A x).hom (D.map k.hom))
      infer_instance
    infer_instance
  have hB (x y : J) : Scheme.Hom.FinitePresentation (B x y).hom := by
    letI := hM x
    letI : QuasiSeparatedSpace ((baseChangeDiagram D i (M x)).obj j).left :=
      baseChangeDiagram_quasiSeparatedSpace D i (M x) j
    letI : CompactSpace (W x y) := isCompact_iff_compactSpace.mp (hcompact x y)
    change Scheme.Hom.FinitePresentation ((W x y).ι ≫
      pullback.fst (D.map j.hom) (M x).hom)
    infer_instance
  haveI (xy : J × J) : CompactSpace (G.V xy) := by
    letI := hB xy.1 xy.2
    haveI : QuasiCompact ((𝒫).obj (B xy.1 xy.2)).hom := by
      change QuasiCompact (pullback.snd (B xy.1 xy.2).hom (D.map k.hom))
      infer_instance
    haveI : QuasiCompact ((𝒯).obj ((𝒫).obj (B xy.1 xy.2))).hom := by
      change QuasiCompact (pullback.snd ((𝒫).obj (B xy.1 xy.2)).hom (D.map l.hom))
      infer_instance
    exact QuasiCompact.compactSpace_of_compactSpace ((𝒯).obj ((𝒫).obj (B xy.1 xy.2))).hom
  apply gluedModel_finitePresentation G
  intro x
  letI := hM x
  haveI : LocallyOfFinitePresentation (A x).hom := by
    change LocallyOfFinitePresentation (pullback.fst (D.map j.hom) (M x).hom)
    infer_instance
  haveI : LocallyOfFinitePresentation ((𝒫).obj (A x)).hom := by
    change LocallyOfFinitePresentation (pullback.snd (A x).hom (D.map k.hom))
    infer_instance
  change LocallyOfFinitePresentation
    (pullback.snd ((𝒫).obj (A x)).hom (D.map l.hom))
  infer_instance

end StageGluing

/-- Replace only the diagonal overlaps by the whole specified chart.
For actual chart overlaps this preserves their inverse images at the limit. -/
def normalizedStageOverlaps
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    {J : Type u} (i : I) (M : J → Over (D.obj i)) (j : Over i)
    (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (x y : J) : ((baseChangeDiagram D i (M x)).obj j).left.Opens := by
  classical
  exact if x = y then ⊤ else W x y

@[simp]
theorem normalizedStageOverlaps_self
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    {J : Type u} (i : I) (M : J → Over (D.obj i)) (j : Over i)
    (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens) (x : J) :
    normalizedStageOverlaps D i M j W x x = ⊤ := by
  classical
  simp [normalizedStageOverlaps]

/-- Diagonal normalization preserves compactness, since the stage charts
are quasi-compact over the quasi-compact stage base. -/
theorem normalizedStageOverlaps_isCompact
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    [∀ s, CompactSpace (D.obj s)]
    {J : Type u} (i : I) (M : J → Over (D.obj i)) (j : Over i)
    (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hM : ∀ x, Scheme.Hom.FinitePresentation (M x).hom)
    (hcompact : ∀ x y, IsCompact (W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) (x y : J) :
    IsCompact (normalizedStageOverlaps D i M j W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left) := by
  classical
  by_cases h : x = y
  · letI := hM x
    letI := baseChangeDiagram_compactSpace D i (M x) j
    rw [normalizedStageOverlaps, if_pos h]
    change IsCompact (Set.univ : Set ((baseChangeDiagram D i (M x)).obj j).left)
    exact isCompact_univ
  · simpa [normalizedStageOverlaps, h] using hcompact x y

/-- Diagonal normalization keeps the specified limit overlap equations;
the inverse image of a chart's own range is its whole source. -/
theorem normalizedStageOverlaps_preimage
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
    {J : Type u} (i : I) (M : J → Over (D.obj i)) (X : Scheme.{u})
    (a : ∀ x, ((baseChangeCone D i (M x) c).pt).left ⟶ X)
    [∀ x, IsOpenImmersion (a x)] (j : Over i)
    (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y)) (x y : J) :
    ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ
        normalizedStageOverlaps D i M j W x y = chartOverlap (a x) (a y) := by
  classical
  by_cases h : x = y
  · subst y
    rw [normalizedStageOverlaps_self]
    change _ = (a x ⁻¹ᵁ (a x).opensRange)
    rw [Scheme.Hom.preimage_opensRange]
    rfl
  · simpa [normalizedStageOverlaps, h] using hW x y

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Instantiate the actual gluing construction at the common stage supplied
by simultaneous descent of the pair and triple relations. The output retains
the specified limit comparisons for both families of transition maps. -/
theorem exists_stageGluedModel
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ s, CompactSpace (D.obj s)] [∀ s, QuasiSeparatedSpace (D.obj s)]
    [∀ {s t : I} (f : s ⟶ t), IsAffineHom (D.map f)]
    {J : Type u} [Finite J] (i : I) (M : J → Over (D.obj i))
    (hM : ∀ x, Scheme.Hom.FinitePresentation (M x).hom)
    (haff : ∀ x, IsAffine (M x).left) (X : Over c.pt)
    (a : ∀ x, (baseChangeCone D i (M x) c).pt.left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y))
    (hcompact : ∀ x y, IsCompact (W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) :
    let W' := normalizedStageOverlaps D i M j W
    let hdiag := normalizedStageOverlaps_self D i M j W
    let hW' := normalizedStageOverlaps_preimage D c i M X.left a j W hW
    let B := fun x y ↦ overlapStageModel D i (M x) j (W' x y)
    let C := tripleOverlapStageModel D i M j W'
    let r₁ := tripleModelFirstRestriction D i M j W'
    let r₂ := tripleModelSecondRestriction D i M j W'
    ∃ (k : Over j.left) (l : Over k.left),
      let P := Over.pullback (D.map k.hom)
      let T := Over.pullback (D.map l.hom)
      ∃ (p : ∀ x y, T.obj (P.obj (B x y)) ⟶ T.obj (P.obj (B y x)))
        (q : ∀ x y z, T.obj (P.obj (C x y z)) ⟶ T.obj (P.obj (C y z x)))
        (hp : ∀ x, p x x = 𝟙 _)
        (hq : ∀ x y z, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
        (hfac : ∀ x y z, q x y z ≫ T.map (P.map (r₂ y z x)) =
          T.map (P.map (r₁ x y z)) ≫ p x y),
        Scheme.Hom.FinitePresentation
          (stageGluedModel D i M j W' k l hdiag p q hp hq hfac).hom ∧
        (∀ x y, (Over.pullback (c.π.app l.left)).map (p x y) ≫
            (limitPullbackComparisonIso D c l.hom (P.obj (B y x))).hom ≫
            (limitPullbackComparisonIso D c k.hom (B y x)).hom =
          (limitPullbackComparisonIso D c l.hom (P.obj (B x y))).hom ≫
            (limitPullbackComparisonIso D c k.hom (B x y)).hom ≫
            overlapTransitionAtLimit D c i M X a ha j W' hW' x y) ∧
        ∀ x y z, (Over.pullback (c.π.app l.left)).map (q x y z) ≫
            (limitPullbackComparisonIso D c l.hom (P.obj (C y z x))).hom ≫
            (limitPullbackComparisonIso D c k.hom (C y z x)).hom =
          (limitPullbackComparisonIso D c l.hom (P.obj (C x y z))).hom ≫
            (limitPullbackComparisonIso D c k.hom (C x y z)).hom ≫
            tripleTransitionAtLimit D c i M X a ha j W' hW' x y z := by
  let W' := normalizedStageOverlaps D i M j W
  have hdiag := normalizedStageOverlaps_self D i M j W
  have hW' := normalizedStageOverlaps_preimage D c i M X.left a j W hW
  have hcompact' := normalizedStageOverlaps_isCompact D i M j W hM hcompact
  obtain ⟨k, l, p, q, hp, _, _, hq, hfac, _, _, hplim, hqlim⟩ :=
    exists_chart_gluing_relations_stage D c hc i M hM X a ha j W' hW' hcompact'
  exact ⟨k, l, p, q, hp, hq, hfac,
    stageGluedModel_finitePresentation D i M j W' k l hdiag p q hp hq hfac
      hM haff hcompact', hplim, hqlim⟩

section StageBaseChangeComparison

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u}) (c : Cone D)
variable {J : Type u} (i : I) (M : J → Over (D.obj i)) (j : Over i)
variable (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
variable (k : Over j.left) (l : Over k.left)

local notation "𝒫" => Over.pullback (D.map k.hom)
local notation "𝒯" => Over.pullback (D.map l.hom)
local notation "A" => fun x ↦ chartStageModel D i (M x) j
local notation "B" => fun x y ↦ overlapStageModel D i (M x) j (W x y)
local notation "C" => tripleOverlapStageModel D i M j W
local notation "r₁" => tripleModelFirstRestriction D i M j W
local notation "r₂" => tripleModelSecondRestriction D i M j W

/-- The final chart comparison is the composite of the specified cone
comparisons, with no choice of an isomorphism. -/
def stageGluedChartLimitIso (x : J) :
    (Over.pullback (c.π.app l.left)).obj ((𝒯).obj ((𝒫).obj (A x))) ≅
      Over.mk (pullback.fst (c.π.app i) (M x).hom) :=
  limitPullbackComparisonIso D c l.hom ((𝒫).obj (A x)) ≪≫
    limitPullbackComparisonIso D c k.hom (A x) ≪≫ chartModelLimitIso D c i (M x) j

variable (X : Over c.pt)
variable (a : ∀ x, (baseChangeCone D i (M x) c).pt.left ⟶ X.left)
variable [∀ x, IsOpenImmersion (a x)]
variable (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
variable (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
  chartOverlap (a x) (a y))
/-- The corresponding overlap comparison uses the same two cone
comparisons, followed by the specified equality of inverse-image opens. -/
def stageGluedOverlapLimitIso (x y : J) :
    (Over.pullback (c.π.app l.left)).obj ((𝒯).obj ((𝒫).obj (B x y))) ≅
      Over.mk ((chartOverlap (a x) (a y)).ι ≫ pullback.fst (c.π.app i) (M x).hom) :=
  limitPullbackComparisonIso D c l.hom ((𝒫).obj (B x y)) ≪≫
    limitPullbackComparisonIso D c k.hom (B x y) ≪≫
      overlapModelLimitIsoOfEq D c i (M x) j (W x y) _ (hW x y)

set_option maxHeartbeats 800000 in
/-- The final overlap comparison respects its inclusion in its chart. -/
theorem stageGluedOverlapLimitIso_inclusion (x y : J) :
    (stageGluedOverlapLimitIso D c i M j W k l X a hW x y).hom ≫
        (Over.homMk (chartOverlap (a x) (a y)).ι :
          Over.mk ((chartOverlap (a x) (a y)).ι ≫ pullback.fst (c.π.app i) (M x).hom) ⟶
            Over.mk (pullback.fst (c.π.app i) (M x).hom)) =
      (Over.pullback (c.π.app l.left)).map
          ((𝒯).map ((𝒫).map (overlapModelInclusion D i (M x) j (W x y)))) ≫
        (stageGluedChartLimitIso D c i M j k l x).hom := by
  dsimp only [stageGluedOverlapLimitIso, stageGluedChartLimitIso, Iso.trans_hom]
  simp only [Category.assoc]
  rw [overlapModelLimitIsoOfEq_inclusion]
  erw [← limitPullbackComparisonIso_naturality_assoc D c k.hom
    (overlapModelInclusion D i (M x) j (W x y))]
  erw [← limitPullbackComparisonIso_naturality_assoc D c l.hom
    ((𝒫).map (overlapModelInclusion D i (M x) j (W x y)))]

end StageBaseChangeComparison

set_option maxHeartbeats 800000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Object descent obtained by the finite-chart common-stage gluing,
retaining the specified comparison over the limit base. -/
theorem exists_stage_via_gluing
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ j, CompactSpace (D.obj j)] [∀ j, QuasiSeparatedSpace (D.obj j)]
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (X : Over c.pt) (hX : Scheme.Hom.FinitePresentation X.hom) :
    ∃ (i : I) (Xi : Over (D.obj i)), Scheme.Hom.FinitePresentation Xi.hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj Xi ≅ X) := by
  obtain ⟨J, hJ, U, i, M, r, j, W, hcover, hM, hW⟩ :=
    exists_finite_chart_overlap_models D c hc X hX
  letI := hJ
  haveI (x : J) : IsIso (r x) := (hM x).2.2.2.1
  let a (x : J) := r x ≫ (U x).ι
  haveI (x : J) : IsOpenImmersion (a x) := by dsimp [a]; infer_instance
  have ha (x : J) : a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom := by
    simpa only [a, Category.assoc] using (hM x).2.2.2.2
  have hWa (x y : J) : ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y) := by
    rw [(hW x y).2.1]
    change a x ⁻¹ᵁ U y = a x ⁻¹ᵁ (a y).opensRange
    rw [chartMap_opensRange (U y) (r y)]
  obtain ⟨k, l, p, q, hp, hq, hfac, hfp, hplim, _⟩ := exists_stageGluedModel
    D c hc i M (fun x ↦ (hM x).2.2.1) (fun x ↦ (hM x).2.1)
    X a ha j W hWa (fun x y ↦ (hW x y).1)
  let Wn := normalizedStageOverlaps D i M j W
  have hdiag := normalizedStageOverlaps_self D i M j W
  have hWn := normalizedStageOverlaps_preimage D c i M X.left a j W hWa
  let P := Over.pullback (D.map k.hom)
  let T := Over.pullback (D.map l.hom)
  let F := Over.pullback (c.π.app l.left)
  let A (x : J) := chartStageModel D i (M x) j
  let G := stageGlueData D i M j Wn k l hdiag p q hp hq hfac
  let ss (x : J) := (T.obj (P.obj (A x))).hom
  let hs := stageGlueData_structure_compatible D i M j Wn k l hdiag p q hp hq hfac
  let N := stageGluedModel D i M j Wn k l hdiag p q hp hq hfac
  let b := gluedBaseChangeChart G ss hs (c.π.app l.left)
  let e (x : J) := stageGluedChartLimitIso D c i M j k l x
  let eB (x y : J) := stageGluedOverlapLimitIso D c i M j Wn k l X a hWn x y
  let aa (x : J) := (e x).hom.left ≫ a x
  let inc (x y : J) := T.map (P.map (overlapModelInclusion D i (M x) j (Wn x y)))
  let u (x y : J) := (F.map (inc x y)).left
  let v (x y : J) := (F.map (p x y ≫ inc y x)).left
  have hXpb (x y : J) : IsPullback (u x y) (v x y) (aa x) (aa y) := by
    have hu := congrArg (fun t ↦ t.left)
      (stageGluedOverlapLimitIso_inclusion D c i M j Wn k l X a hWn x y)
    have ht : F.map (p x y) ≫ (eB y x).hom = (eB x y).hom ≫
        chartOverlapOverMap X.hom (a x) (a y) _ _ (ha x) (ha y) := by
      simpa [eB, stageGluedOverlapLimitIso, overlapTransitionAtLimit, Category.assoc] using
        congrArg (fun t ↦ t ≫
          (overlapModelLimitIsoOfEq D c i (M y) j (Wn y x) _ (hWn y x)).hom) (hplim x y)
    have hv : F.map (p x y ≫ inc y x) ≫ (e y).hom =
      (eB x y).hom ≫ chartOverlapOverMap X.hom (a x) (a y) _ _ (ha x) (ha y) ≫
        (Over.homMk (chartOverlap (a y) (a x)).ι :
          Over.mk ((chartOverlap (a y) (a x)).ι ≫ pullback.fst (c.π.app i) (M y).hom) ⟶
            Over.mk (pullback.fst (c.π.app i) (M y).hom)) := by
      rw [F.map_comp, Category.assoc]
      rw [show F.map (inc y x) ≫ (e y).hom = _ from
        (stageGluedOverlapLimitIso_inclusion D c i M j Wn k l X a hWn y x).symm]
      rw [← Category.assoc, ht, Category.assoc]
    apply (chartOverlap_isPullback (a x) (a y)).of_iso'
      ((Over.forget c.pt).mapIso (eB x y)) ((Over.forget c.pt).mapIso (e x))
      ((Over.forget c.pt).mapIso (e y)) (Iso.refl X.left)
    · exact hu
    · simpa [v, chartOverlapOverMap] using congrArg (fun t ↦ t.left) hv.symm
    · simp [aa]
    · simp [aa]
  have hBpb (x y : J) : IsPullback (u x y) (v x y) (b x) (b y) := by
    let g (x : J) : T.obj (P.obj (A x)) ⟶ N :=
      Over.homMk (G.ι x) (stageGluedModel_ι D i M j Wn k l hdiag p q hp hq hfac x)
    have h : IsPullback (inc x y) (p x y ≫ inc y x) (g x) (g y) := by
      apply IsPullback.of_map (Over.forget (D.obj l.left))
        (by apply Over.OverMorphism.ext; exact (G.glue_condition x y).symm)
      exact IsPullback.of_isLimit (G.vPullbackConeIsLimit x y)
    have hm := h.map (F ⋙ Over.forget c.pt)
    change IsPullback (u x y) (v x y) (F.map (g x)).left (F.map (g y)).left at hm
    have hx := gluedBaseChangeChart_eq_map G ss hs (c.π.app l.left) x
    have hy := gluedBaseChangeChart_eq_map G ss hs (c.π.app l.left) y
    change b x = (F.map (g x)).left at hx
    change b y = (F.map (g y)).left at hy
    rw [← hx, ← hy] at hm
    exact hm
  have hforward (x y : J) : pullback.fst (b x) (b y) ≫ aa x =
      pullback.snd _ _ ≫ aa y := by
    apply (cancel_epi (hBpb x y).isoPullback.hom).mp
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact (hXpb x y).w
  have hbackward (x y : J) : pullback.fst (aa x) (aa y) ≫ b x =
      pullback.snd _ _ ≫ b y := by
    apply (cancel_epi (hXpb x y).isoPullback.hom).mp
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact (hBpb x y).w
  haveI (x : J) : IsIso (e x).hom.left :=
    Functor.map_isIso (Over.forget c.pt) (e x).hom
  haveI (x : J) : IsOpenImmersion (aa x) := by dsimp [aa]; infer_instance
  have hcover' : ∀ x : X.left, ∃ t y, aa t y = x := by
    intro x
    obtain ⟨t, y, hy⟩ := chartMaps_cover U r hcover x
    obtain ⟨z, hz⟩ := (e t).hom.left.homeomorph.surjective y
    change (e t).hom.left z = y at hz
    refine ⟨t, z, ?_⟩
    change a t ((e t).hom.left z) = x
    rw [hz]
    exact hy
  have ha' (x : J) : aa x ≫ X.hom = pullback.snd (ss x) (c.π.app l.left) := by
    rw [show aa x = (e x).hom.left ≫ a x from rfl, Category.assoc, ha]
    exact Over.w (e x).hom
  exact ⟨l.left, N, hfp,
    ⟨gluedModelBaseChangeIso G ss hs (c.π.app l.left) X aa hcover' ha' hforward hbackward⟩⟩


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A compact open in an affine stage chart is a qcqs object with a locally
finitely presented structure map, even when the base is not quasi-separated. -/
theorem overlapStageModel_properties_of_affine_source
    {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    (i : I) (M : Over (D.obj i)) (haff : IsAffine M.left)
    (hM : LocallyOfFinitePresentation M.hom) (j : Over i)
    (W : ((baseChangeDiagram D i M).obj j).left.Opens)
    (hW : IsCompact (W : Set ((baseChangeDiagram D i M).obj j).left)) :
    CompactSpace (overlapStageModel D i M j W).left ∧
      QuasiSeparatedSpace (overlapStageModel D i M j W).left ∧
      LocallyOfFinitePresentation (overlapStageModel D i M j W).hom := by
  letI := haff
  letI := hM
  haveI : IsAffine ((baseChangeDiagram D i M).obj j).left := by
    change IsAffine (pullback (D.map j.hom) M.hom)
    infer_instance
  letI : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  change CompactSpace W.toScheme ∧ QuasiSeparatedSpace W.toScheme ∧
    LocallyOfFinitePresentation (W.ι ≫ pullback.fst (D.map j.hom) M.hom)
  exact ⟨inferInstance, quasiSeparatedSpace_of_quasiSeparated W.ι, inferInstance⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Descend all pair and triple transitions and their gluing equations using
only affine sources and locally finite presentation. The equations are
transported through the specified cone comparisons at two common stages. -/
theorem exists_chart_gluing_relations_stage_of_affine_sources
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
    {J : Type v} [Finite J] (i : I) (M : J → Over (D.obj i))
    (hM : ∀ x, LocallyOfFinitePresentation (M x).hom)
    (haff : ∀ x, IsAffine (M x).left) (X : Over c.pt)
    (a : ∀ x, (baseChangeCone D i (M x) c).pt.left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y))
    (hcompact : ∀ x y, IsCompact (W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) :
    let B := fun x y ↦ overlapStageModel D i (M x) j (W x y)
    let C := tripleOverlapStageModel D i M j W
    let r₁ := tripleModelFirstRestriction D i M j W
    let r₂ := tripleModelSecondRestriction D i M j W
    let inc := fun x y ↦ overlapModelInclusion D i (M x) j (W x y)
    ∃ (k : Over j.left) (l : Over k.left),
      let P := Over.pullback (D.map k.hom)
      let T := Over.pullback (D.map l.hom)
      ∃ (p : ∀ x y, T.obj (P.obj (B x y)) ⟶ T.obj (P.obj (B y x)))
        (q : ∀ x y z, T.obj (P.obj (C x y z)) ⟶ T.obj (P.obj (C y z x))),
        (∀ x, p x x = 𝟙 _) ∧
        (∀ x y, p x y ≫ p y x = 𝟙 _) ∧
        (∀ x y, p y x ≫ p x y = 𝟙 _) ∧
        (∀ x y z, q x y z ≫ q y z x ≫ q z x y = 𝟙 _) ∧
        (∀ x y z, q x y z ≫ T.map (P.map (r₂ y z x)) =
          T.map (P.map (r₁ x y z)) ≫ p x y) ∧
        (∀ x y z, q x y z ≫ T.map (P.map (r₁ y z x)) ≫ T.map (P.map (inc y z)) =
          T.map (P.map (r₁ x y z)) ≫ p x y ≫ T.map (P.map (inc y x))) ∧
        (∀ x y z, q x y z ≫ q y z x ≫ T.map (P.map (r₁ z x y)) =
          T.map (P.map (r₂ x y z)) ≫ p x z) ∧
        (∀ x y, (Over.pullback (c.π.app l.left)).map (p x y) ≫
            (limitPullbackComparisonIso D c l.hom (P.obj (B y x))).hom ≫
            (limitPullbackComparisonIso D c k.hom (B y x)).hom =
          (limitPullbackComparisonIso D c l.hom (P.obj (B x y))).hom ≫
            (limitPullbackComparisonIso D c k.hom (B x y)).hom ≫
            overlapTransitionAtLimit D c i M X a ha j W hW x y) ∧
        ∀ x y z, (Over.pullback (c.π.app l.left)).map (q x y z) ≫
            (limitPullbackComparisonIso D c l.hom (P.obj (C y z x))).hom ≫
            (limitPullbackComparisonIso D c k.hom (C y z x)).hom =
          (limitPullbackComparisonIso D c l.hom (P.obj (C x y z))).hom ≫
            (limitPullbackComparisonIso D c k.hom (C x y z)).hom ≫
            tripleTransitionAtLimit D c i M X a ha j W hW x y z := by
  classical
  let B := fun x y ↦ overlapStageModel D i (M x) j (W x y)
  let C := tripleOverlapStageModel D i M j W
  let r₁ := tripleModelFirstRestriction D i M j W
  let r₂ := tripleModelSecondRestriction D i M j W
  let inc := fun x y ↦ overlapModelInclusion D i (M x) j (W x y)
  have hB (x y : J) := overlapStageModel_properties_of_affine_source D i (M x)
    (haff x) (hM x) j (W x y) (hcompact x y)
  have hC (x y z : J) := overlapStageModel_properties_of_affine_source D i (M x)
    (haff x) (hM x) j (W x y ⊓ W x z) (by
      letI : IsAffine (M x).left := haff x
      haveI : IsAffine ((baseChangeDiagram D i (M x)).obj j).left := by
        change IsAffine (pullback (D.map j.hom) (M x).hom)
        infer_instance
      exact QuasiSeparatedSpace.inter_isCompact _ _ (W x y).isOpen (hcompact x y)
        (W x z).isOpen (hcompact x z))
  let H := (J × J) ⊕ (J × J × J)
  let Z : H → Over (D.obj j.left)
    | .inl (x, y) => B x y
    | .inr (x, y, z) => C x y z
  let rot : H → H
    | .inl (x, y) => .inl (y, x)
    | .inr (x, y, z) => .inr (y, z, x)
  have hZ : ∀ h, CompactSpace (Z h).left ∧ QuasiSeparatedSpace (Z h).left ∧
      LocallyOfFinitePresentation (Z h).hom
    | .inl (x, y) => hB x y
    | .inr (x, y, z) => hC x y z
  letI (h : H) : CompactSpace (Z h).left := (hZ h).1
  letI (h : H) : QuasiSeparatedSpace (Z h).left := (hZ h).2.1
  letI (h : H) : LocallyOfFinitePresentation (Z h).hom := (hZ h).2.2
  letI (h : H) : LocallyOfFinitePresentation (Z (rot h)).hom := (hZ (rot h)).2.2
  let R : Over (D.obj j.left) ⥤ Over c.pt := Over.pullback (c.π.app j.left)
  let φ : ∀ h, R.obj (Z h) ⟶ R.obj (Z (rot h))
    | .inl (x, y) => overlapTransitionAtLimit D c i M X a ha j W hW x y
    | .inr (x, y, z) => tripleTransitionAtLimit D c i M X a ha j W hW x y z
  obtain ⟨k₀, f, ψ, hψ⟩ := exists_hom_stage_finite_of_qcqs_source D c hc j.left
    Z (fun h ↦ Z (rot h)) φ
  let k : Over j.left := Over.mk f
  let P := Over.pullback (D.map f)
  let Q : Over (D.obj k₀) ⥤ Over c.pt := Over.pullback (c.π.app k₀)
  let α (Y : Over (D.obj j.left)) := (limitPullbackComparisonIso D c f Y).hom
  let p (x y : J) := ψ (.inl (x, y))
  let q (x y z : J) := ψ (.inr (x, y, z))
  have hp (x y : J) : Q.map (p x y) ≫ α (B y x) =
      α (B x y) ≫ overlapTransitionAtLimit D c i M X a ha j W hW x y :=
    hψ (.inl (x, y))
  have hq (x y z : J) : Q.map (q x y z) ≫ α (C y z x) =
      α (C x y z) ≫ tripleTransitionAtLimit D c i M X a ha j W hW x y z :=
    hψ (.inr (x, y, z))
  have hn₁ (x y z : J) : Q.map (P.map (r₁ x y z)) ≫ α (B x y) =
      α (C x y z) ≫ R.map (r₁ x y z) :=
    limitPullbackComparisonIso_naturality D c f (r₁ x y z)
  have hn₂ (x y z : J) : Q.map (P.map (r₂ x y z)) ≫ α (B x z) =
      α (C x y z) ≫ R.map (r₂ x y z) :=
    limitPullbackComparisonIso_naturality D c f (r₂ x y z)
  have hd (x : J) : Q.map (p x x) = Q.map (𝟙 (P.obj (B x x))) := by
    rw [Q.map_id]
    apply (cancel_mono (α (B x x))).mp
    rw [hp, overlapTransitionAtLimit_self, Category.comp_id, Category.id_comp]
  have hi (x y : J) : Q.map (p x y ≫ p y x) = Q.map (𝟙 (P.obj (B x y))) := by
    rw [Q.map_comp, Q.map_id]
    apply (cancel_mono (α (B x y))).mp
    simp only [Category.assoc, Category.id_comp]
    rw [hp y x, reassoc_of% hp x y, overlapTransitionAtLimit_reverse, Category.comp_id]
    exact (Category.id_comp (α (B x y))).symm
  have hcy (x y z : J) : Q.map (q x y z ≫ q y z x ≫ q z x y) =
      Q.map (𝟙 (P.obj (C x y z))) := by
    simp only [Q.map_comp, Q.map_id]
    apply (cancel_mono (α (C x y z))).mp
    simp only [Category.assoc, Category.id_comp]
    rw [hq z x y, reassoc_of% hq y z x, reassoc_of% hq x y z,
      tripleTransitionAtLimit_cocycle, Category.comp_id]
    exact (Category.id_comp (α (C x y z))).symm
  have hfac (x y z : J) : Q.map (q x y z ≫ P.map (r₂ y z x)) =
      Q.map (P.map (r₁ x y z) ≫ p x y) := by
    simp only [Q.map_comp]
    apply (cancel_mono (α (B y x))).mp
    simp only [Category.assoc]
    rw [hn₂ y z x, reassoc_of% hq x y z, hp x y, reassoc_of% hn₁ x y z,
      tripleTransitionAtLimit_pair]
  let Eqn := J ⊕ ((J × J) ⊕ ((J × J × J) ⊕ (J × J × J)))
  let S : Eqn → Over (D.obj k₀)
    | .inl x => P.obj (B x x)
    | .inr (.inl (x, y)) => P.obj (B x y)
    | .inr (.inr (.inl (x, y, z))) => P.obj (C x y z)
    | .inr (.inr (.inr (x, y, z))) => P.obj (C x y z)
  let V : Eqn → Over (D.obj k₀)
    | .inl x => P.obj (B x x)
    | .inr (.inl (x, y)) => P.obj (B x y)
    | .inr (.inr (.inl (x, y, z))) => P.obj (C x y z)
    | .inr (.inr (.inr (x, y, _))) => P.obj (B y x)
  let lhs : ∀ e, S e ⟶ V e
    | .inl x => p x x
    | .inr (.inl (x, y)) => p x y ≫ p y x
    | .inr (.inr (.inl (x, y, z))) => q x y z ≫ q y z x ≫ q z x y
    | .inr (.inr (.inr (x, y, z))) => q x y z ≫ P.map (r₂ y z x)
  let rhs : ∀ e, S e ⟶ V e
    | .inl _ => 𝟙 _
    | .inr (.inl _) => 𝟙 _
    | .inr (.inr (.inl _)) => 𝟙 _
    | .inr (.inr (.inr (x, y, z))) => P.map (r₁ x y z) ≫ p x y
  have hPZ (h : H) : CompactSpace (P.obj (Z h)).left ∧
      QuasiSeparatedSpace (P.obj (Z h)).left ∧ LocallyOfFinitePresentation (P.obj (Z h)).hom := by
    letI : CompactSpace (Z h).left := (hZ h).1
    letI : QuasiSeparatedSpace (Z h).left := (hZ h).2.1
    letI : LocallyOfFinitePresentation (Z h).hom := (hZ h).2.2
    haveI : IsAffineHom (pullback.fst (Z h).hom (D.map f)) :=
      MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom (D.map f)))
    change CompactSpace (pullback (C := Scheme.{u}) (Z h).hom (D.map f)) ∧
      QuasiSeparatedSpace (pullback (C := Scheme.{u}) (Z h).hom (D.map f)) ∧
      LocallyOfFinitePresentation (pullback.snd (Z h).hom (D.map f))
    refine ⟨inferInstance, ?_, inferInstance⟩
    exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst (Z h).hom (D.map f))
  have hS : ∀ e, CompactSpace (S e).left ∧ QuasiSeparatedSpace (S e).left
    | .inl x => ⟨(hPZ (.inl (x, x))).1, (hPZ (.inl (x, x))).2.1⟩
    | .inr (.inl (x, y)) => ⟨(hPZ (.inl (x, y))).1, (hPZ (.inl (x, y))).2.1⟩
    | .inr (.inr (.inl (x, y, z))) =>
        ⟨(hPZ (.inr (x, y, z))).1, (hPZ (.inr (x, y, z))).2.1⟩
    | .inr (.inr (.inr (x, y, z))) =>
        ⟨(hPZ (.inr (x, y, z))).1, (hPZ (.inr (x, y, z))).2.1⟩
  have hV : ∀ e, LocallyOfFinitePresentation (V e).hom
    | .inl x => (hPZ (.inl (x, x))).2.2
    | .inr (.inl (x, y)) => (hPZ (.inl (x, y))).2.2
    | .inr (.inr (.inl (x, y, z))) => (hPZ (.inr (x, y, z))).2.2
    | .inr (.inr (.inr (x, y, _))) => (hPZ (.inl (y, x))).2.2
  letI (e : Eqn) : CompactSpace (S e).left := (hS e).1
  letI (e : Eqn) : QuasiSeparatedSpace (S e).left := (hS e).2
  letI (e : Eqn) : LocallyOfFiniteType (V e).hom := by letI := hV e; infer_instance
  have he : ∀ e, Q.map (lhs e) = Q.map (rhs e)
    | .inl x => hd x
    | .inr (.inl (x, y)) => hi x y
    | .inr (.inr (.inl (x, y, z))) => hcy x y z
    | .inr (.inr (.inr (x, y, z))) => hfac x y z
  obtain ⟨l₀, g, hg⟩ := exists_eq_stage_finite_of_qcqs_source D c hc k₀ S V lhs rhs he
  let l : Over k.left := Over.mk g
  let T := Over.pullback (D.map g)
  let p' (x y : J) := T.map (p x y)
  let q' (x y z : J) := T.map (q x y z)
  have hd' (x : J) : p' x x = 𝟙 _ := by
    have h := hg (.inl x)
    change T.map (p x x) = T.map (𝟙 (P.obj (B x x))) at h
    simpa only [T.map_id] using h
  have hi' (x y : J) : p' x y ≫ p' y x = 𝟙 _ := by
    have h := hg (.inr (.inl (x, y)))
    change T.map (p x y ≫ p y x) = T.map (𝟙 (P.obj (B x y))) at h
    simpa only [T.map_comp, T.map_id] using h
  have hcy' (x y z : J) : q' x y z ≫ q' y z x ≫ q' z x y = 𝟙 _ := by
    have h := hg (.inr (.inr (.inl (x, y, z))))
    change T.map (q x y z ≫ q y z x ≫ q z x y) = T.map (𝟙 (P.obj (C x y z))) at h
    simpa only [T.map_comp, T.map_id] using h
  have hf' (x y z : J) : q' x y z ≫ T.map (P.map (r₂ y z x)) =
      T.map (P.map (r₁ x y z)) ≫ p' x y := by
    have h := hg (.inr (.inr (.inr (x, y, z))))
    change T.map (q x y z ≫ P.map (r₂ y z x)) = T.map (P.map (r₁ x y z) ≫ p x y) at h
    simpa only [T.map_comp] using h
  refine ⟨k, l, p', q', hd', hi', fun x y ↦ hi' y x, hcy', hf', ?_, ?_, ?_, ?_⟩
  · intro x y z
    change q' x y z ≫ T.map (P.map (r₁ y z x)) ≫ T.map (P.map (inc y z)) =
      T.map (P.map (r₁ x y z)) ≫ p' x y ≫ T.map (P.map (inc y x))
    have hs : T.map (P.map (r₁ y z x)) ≫ T.map (P.map (inc y z)) =
        T.map (P.map (r₂ y z x)) ≫ T.map (P.map (inc y x)) := by
      simpa only [P.map_comp, T.map_comp] using
        congrArg (fun v ↦ T.map (P.map v))
          (tripleModelRestrictions_inclusion D i M j W y z x)
    rw [hs, ← Category.assoc, hf', Category.assoc]
  · intro x y z
    change q' x y z ≫ q' y z x ≫ T.map (P.map (r₁ z x y)) =
      T.map (P.map (r₂ x y z)) ≫ p' x z
    haveI : IsIso (p' z x) := ⟨⟨p' x z, hi' z x, hi' x z⟩⟩
    apply (cancel_mono (p' z x)).mp
    simp only [Category.assoc]
    rw [← hf' z x y, hi' x z, Category.comp_id]
    simpa only [Category.assoc, Category.id_comp] using
      congrArg (fun v ↦ v ≫ T.map (P.map (r₂ x y z))) (hcy' x y z)
  · intro x y
    have hn := limitPullbackComparisonIso_naturality D c g (p x y)
    change (Over.pullback (c.π.app l₀)).map (T.map (p x y)) ≫
        (limitPullbackComparisonIso D c g (P.obj (B y x))).hom =
      (limitPullbackComparisonIso D c g (P.obj (B x y))).hom ≫ Q.map (p x y) at hn
    change (Over.pullback (c.π.app l₀)).map (T.map (p x y)) ≫
        (limitPullbackComparisonIso D c g (P.obj (B y x))).hom ≫ α (B y x) =
      (limitPullbackComparisonIso D c g (P.obj (B x y))).hom ≫ α (B x y) ≫ _
    rw [reassoc_of% hn, hp]
  · intro x y z
    have hn := limitPullbackComparisonIso_naturality D c g (q x y z)
    change (Over.pullback (c.π.app l₀)).map (T.map (q x y z)) ≫
        (limitPullbackComparisonIso D c g (P.obj (C y z x))).hom =
      (limitPullbackComparisonIso D c g (P.obj (C x y z))).hom ≫ Q.map (q x y z) at hn
    change (Over.pullback (c.π.app l₀)).map (T.map (q x y z)) ≫
        (limitPullbackComparisonIso D c g (P.obj (C y z x))).hom ≫ α (C y z x) =
      (limitPullbackComparisonIso D c g (P.obj (C x y z))).hom ≫ α (C x y z) ≫ _
    rw [reassoc_of% hn, hq]


section GeneralStageGluing

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})
variable {J : Type u} (i : I) (M : J → Over (D.obj i)) (j : Over i)
variable (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
variable (k : Over j.left) (l : Over k.left)

local notation "𝒫" => Over.pullback (D.map k.hom)
local notation "𝒯" => Over.pullback (D.map l.hom)
local notation "A" => fun x ↦ chartStageModel D i (M x) j
local notation "B" => fun x y ↦ overlapStageModel D i (M x) j (W x y)
local notation "C" => tripleOverlapStageModel D i M j W
local notation "r₁" => tripleModelFirstRestriction D i M j W
local notation "r₂" => tripleModelSecondRestriction D i M j W

/-- The same canonical stage gluing has a qcqs source and a locally finitely
presented structure map over an arbitrary base. -/
theorem stageGluedModel_properties_of_affine_sources
    (hdiag : ∀ x : J, W x x = ⊤)
    (p : ∀ x y : J, (𝒯).obj ((𝒫).obj (B x y)) ⟶ (𝒯).obj ((𝒫).obj (B y x)))
    (q : ∀ x y z : J, (𝒯).obj ((𝒫).obj (C x y z)) ⟶ (𝒯).obj ((𝒫).obj (C y z x)))
    (hp : ∀ x : J, p x x = 𝟙 _)
    (hq : ∀ x y z : J, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
    (hfac : ∀ x y z : J, q x y z ≫ (𝒯).map ((𝒫).map (r₂ y z x)) =
      (𝒯).map ((𝒫).map (r₁ x y z)) ≫ p x y)
    [Finite J]
    [∀ {s t : I} (f : s ⟶ t), IsAffineHom (D.map f)]
    (hM : ∀ x : J, LocallyOfFinitePresentation (M x).hom)
    (haff : ∀ x : J, IsAffine (M x).left)
    (hcompact : ∀ x y : J, IsCompact (W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) :
    CompactSpace (stageGluedModel D i M j W k l hdiag p q hp hq hfac).left ∧
      QuasiSeparatedSpace (stageGluedModel D i M j W k l hdiag p q hp hq hfac).left ∧
      LocallyOfFinitePresentation (stageGluedModel D i M j W k l hdiag p q hp hq hfac).hom := by
  let G := stageGlueData D i M j W k l hdiag p q hp hq hfac
  letI : Finite G.J := inferInstanceAs (Finite J)
  haveI (x : J) : IsAffine (G.U x) := by
    letI := haff x
    change IsAffine (pullback ((𝒫).obj (A x)).hom (D.map l.hom))
    haveI : IsAffine (A x).left := by
      change IsAffine (pullback (D.map j.hom) (M x).hom)
      infer_instance
    haveI : IsAffine ((𝒫).obj (A x)).left := by
      change IsAffine (pullback (A x).hom (D.map k.hom))
      infer_instance
    infer_instance
  haveI (xy : J × J) : CompactSpace (G.V xy) := by
    have hB := overlapStageModel_properties_of_affine_source D i (M xy.1)
      (haff xy.1) (hM xy.1) j (W xy.1 xy.2) (hcompact xy.1 xy.2)
    letI : CompactSpace (B xy.1 xy.2).left := hB.1
    haveI : CompactSpace ((𝒫).obj (B xy.1 xy.2)).left := by
      change CompactSpace ↥(pullback (B xy.1 xy.2).hom (D.map k.hom) : Scheme.{u})
      infer_instance
    change CompactSpace ↥(pullback ((𝒫).obj (B xy.1 xy.2)).hom (D.map l.hom) : Scheme.{u})
    infer_instance
  letI : Finite G.openCover.I₀ := inferInstanceAs (Finite J)
  letI (x : G.openCover.I₀) : CompactSpace (G.openCover.X x) :=
    inferInstanceAs (CompactSpace (G.U x))
  haveI : CompactSpace G.glued := G.openCover.compactSpace
  haveI : QuasiSeparatedSpace G.glued := glue_quasiSeparatedSpace G
  refine ⟨inferInstanceAs (CompactSpace G.glued),
    inferInstanceAs (QuasiSeparatedSpace G.glued), ?_⟩
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFinitePresentation)
    G.openCover).mpr
  intro x
  change LocallyOfFinitePresentation (G.ι x ≫
    gluedStructureMap G (fun x ↦ ((𝒯).obj ((𝒫).obj (A x))).hom)
      (stageGlueData_structure_compatible D i M j W k l hdiag p q hp hq hfac))
  rw [gluedStructureMap_ι]
  letI := hM x
  haveI : LocallyOfFinitePresentation (A x).hom := by
    change LocallyOfFinitePresentation (pullback.fst (D.map j.hom) (M x).hom)
    infer_instance
  haveI : LocallyOfFinitePresentation ((𝒫).obj (A x)).hom := by
    change LocallyOfFinitePresentation (pullback.snd (A x).hom (D.map k.hom))
    infer_instance
  change LocallyOfFinitePresentation
    (pullback.snd ((𝒫).obj (A x)).hom (D.map l.hom))
  infer_instance

/-- A property local on the source and stable under base change passes from
the specified stage charts to their canonical gluing. -/
theorem stageGluedModel_morphismProperty
    (hdiag : ∀ x : J, W x x = ⊤)
    (p : ∀ x y : J, (𝒯).obj ((𝒫).obj (B x y)) ⟶ (𝒯).obj ((𝒫).obj (B y x)))
    (q : ∀ x y z : J, (𝒯).obj ((𝒫).obj (C x y z)) ⟶ (𝒯).obj ((𝒫).obj (C y z x)))
    (hp : ∀ x : J, p x x = 𝟙 _)
    (hq : ∀ x y z : J, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
    (hfac : ∀ x y z : J, q x y z ≫ (𝒯).map ((𝒫).map (r₂ y z x)) =
      (𝒯).map ((𝒫).map (r₁ x y z)) ≫ p x y)
    (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    [IsZariskiLocalAtSource Q] (hM : ∀ x : J, Q (M x).hom) :
    Q (stageGluedModel D i M j W k l hdiag p q hp hq hfac).hom := by
  let G := stageGlueData D i M j W k l hdiag p q hp hq hfac
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := Q) G.openCover).mpr
  intro x
  change Q (G.ι x ≫
    gluedStructureMap G (fun x ↦ ((𝒯).obj ((𝒫).obj (A x))).hom)
      (stageGlueData_structure_compatible D i M j W k l hdiag p q hp hq hfac))
  rw [gluedStructureMap_ι]
  exact MorphismProperty.pullback_snd _ _
    (MorphismProperty.pullback_snd _ _ (MorphismProperty.pullback_fst _ _ (hM x)))

end GeneralStageGluing

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Common-stage gluing for affine locally finitely presented chart models over an arbitrary base. -/
theorem exists_stageGluedModel_of_affine_sources
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {s t : I} (f : s ⟶ t), IsAffineHom (D.map f)]
    {J : Type u} [Finite J] (i : I) (M : J → Over (D.obj i))
    (hM : ∀ x, LocallyOfFinitePresentation (M x).hom)
    (haff : ∀ x, IsAffine (M x).left) (X : Over c.pt)
    (a : ∀ x, (baseChangeCone D i (M x) c).pt.left ⟶ X.left)
    [∀ x, IsOpenImmersion (a x)]
    (ha : ∀ x, a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom)
    (j : Over i)
    (W : ∀ x y : J, ((baseChangeDiagram D i (M x)).obj j).left.Opens)
    (hW : ∀ x y, ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y))
    (hcompact : ∀ x y, IsCompact (W x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left)) :
    let W' := normalizedStageOverlaps D i M j W
    let hdiag := normalizedStageOverlaps_self D i M j W
    let hW' := normalizedStageOverlaps_preimage D c i M X.left a j W hW
    let B := fun x y ↦ overlapStageModel D i (M x) j (W' x y)
    let C := tripleOverlapStageModel D i M j W'
    let r₁ := tripleModelFirstRestriction D i M j W'
    let r₂ := tripleModelSecondRestriction D i M j W'
    ∃ (k : Over j.left) (l : Over k.left),
      let P := Over.pullback (D.map k.hom)
      let T := Over.pullback (D.map l.hom)
      ∃ (p : ∀ x y, T.obj (P.obj (B x y)) ⟶ T.obj (P.obj (B y x)))
        (q : ∀ x y z, T.obj (P.obj (C x y z)) ⟶ T.obj (P.obj (C y z x)))
        (hp : ∀ x, p x x = 𝟙 _)
        (hq : ∀ x y z, q x y z ≫ q y z x ≫ q z x y = 𝟙 _)
        (hfac : ∀ x y z, q x y z ≫ T.map (P.map (r₂ y z x)) =
          T.map (P.map (r₁ x y z)) ≫ p x y),
        (CompactSpace (stageGluedModel D i M j W' k l hdiag p q hp hq hfac).left ∧
          QuasiSeparatedSpace (stageGluedModel D i M j W' k l hdiag p q hp hq hfac).left ∧
          LocallyOfFinitePresentation (stageGluedModel D i M j W' k l hdiag p q hp hq hfac).hom) ∧
        (∀ x y, (Over.pullback (c.π.app l.left)).map (p x y) ≫
            (limitPullbackComparisonIso D c l.hom (P.obj (B y x))).hom ≫
            (limitPullbackComparisonIso D c k.hom (B y x)).hom =
          (limitPullbackComparisonIso D c l.hom (P.obj (B x y))).hom ≫
            (limitPullbackComparisonIso D c k.hom (B x y)).hom ≫
            overlapTransitionAtLimit D c i M X a ha j W' hW' x y) ∧
        ∀ x y z, (Over.pullback (c.π.app l.left)).map (q x y z) ≫
            (limitPullbackComparisonIso D c l.hom (P.obj (C y z x))).hom ≫
            (limitPullbackComparisonIso D c k.hom (C y z x)).hom =
          (limitPullbackComparisonIso D c l.hom (P.obj (C x y z))).hom ≫
            (limitPullbackComparisonIso D c k.hom (C x y z)).hom ≫
            tripleTransitionAtLimit D c i M X a ha j W' hW' x y z := by
  let W' := normalizedStageOverlaps D i M j W
  have hdiag := normalizedStageOverlaps_self D i M j W
  have hW' := normalizedStageOverlaps_preimage D c i M X.left a j W hW
  have hcompact' (x y : J) : IsCompact (W' x y :
      Set ((baseChangeDiagram D i (M x)).obj j).left) := by
    classical
    letI : IsAffine (M x).left := haff x
    haveI : IsAffine ((baseChangeDiagram D i (M x)).obj j).left := by
      change IsAffine (pullback (D.map j.hom) (M x).hom)
      infer_instance
    dsimp [W', normalizedStageOverlaps]
    split_ifs
    · exact isCompact_univ
    · exact hcompact x y
  obtain ⟨k, l, p, q, hp, _, _, hq, hfac, _, _, hplim, hqlim⟩ :=
    exists_chart_gluing_relations_stage_of_affine_sources D c hc i M hM haff X a ha j W' hW' hcompact'
  exact ⟨k, l, p, q, hp, hq, hfac,
    stageGluedModel_properties_of_affine_sources D i M j W' k l hdiag p q hp hq hfac
      hM haff hcompact', hplim, hqlim⟩


set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Objects with qcqs source and locally finitely presented structure map
 descend over arbitrary bases. The model comes from the canonical finite
 affine chart gluing, with its specified comparison over the limit. -/
theorem exists_stage_from_affine_charts
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    {J : Type u} [Finite J] (i : I) (M : J → Over (D.obj i))
    (X : Over c.pt) [QuasiSeparatedSpace X.left]
    (U : J → X.left.Opens) (hcover : IsOpenCover U)
    (hN : ∀ x, IsAffineOpen (U x) ∧ IsAffine (M x).left ∧
      LocallyOfFinitePresentation (M x).hom ∧
      Nonempty ((Over.pullback (c.π.app i)).obj (M x) ≅
        Over.mk ((U x).ι ≫ X.hom)))
    (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    [IsZariskiLocalAtSource Q] (hQ : ∀ x, Q (M x).hom) :
    ∃ (j₀ : Over i) (Xi : Over (D.obj j₀.left)),
      (CompactSpace Xi.left ∧ QuasiSeparatedSpace Xi.left ∧
        LocallyOfFinitePresentation Xi.hom) ∧ Q Xi.hom ∧
      Nonempty ((Over.pullback (c.π.app j₀.left)).obj Xi ≅ X) := by
  classical
  let e (x : J) : (Over.pullback (c.π.app i)).obj (M x) ≅
      Over.mk ((U x).ι ≫ X.hom) := ((hN x).2.2.2).some
  haveI (x : J) : IsIso (e x).hom.left :=
    Functor.map_isIso (Over.forget c.pt) (e x).hom
  let r (x : J) : ((baseChangeCone D i (M x) c).pt).left ⟶ (U x).toScheme :=
    (pullbackSymmetry (c.π.app i) (M x).hom).hom ≫ (e x).hom.left
  haveI (x : J) : IsIso (r x) := by dsimp [r]; infer_instance
  have hM (x : J) : IsAffineOpen (U x) ∧ IsAffine (M x).left ∧
      LocallyOfFinitePresentation (M x).hom ∧ IsIso (r x) ∧
      r x ≫ (U x).ι ≫ X.hom = pullback.fst (c.π.app i) (M x).hom := by
    refine ⟨(hN x).1, (hN x).2.1, (hN x).2.2.1, inferInstance, ?_⟩
    have hw := Over.w (e x).hom
    change (e x).hom.left ≫ ((U x).ι ≫ X.hom) =
      pullback.snd (M x).hom (c.π.app i) at hw
    simpa only [r, Category.assoc, pullbackSymmetry_hom_comp_snd] using
      congrArg (fun k ↦ (pullbackSymmetry (c.π.app i) (M x).hom).hom ≫ k) hw
  have hcompact (x y : J) : IsCompact
      ((r x ≫ (U x).ι) ⁻¹ᵁ U y : Set ((baseChangeCone D i (M x) c).pt).left) := by
    letI : IsAffine (U x).toScheme := (hM x).1
    haveI : IsAffine ((baseChangeCone D i (M x) c).pt).left := IsAffine.of_isIso (r x)
    exact (r x ≫ (U x).ι).isCompact_preimage (hM y).1.isCompact
  obtain ⟨j, W, hW⟩ := exists_overlaps_stage_finite D c hc i M
    (fun x y ↦ (r x ≫ (U x).ι) ⁻¹ᵁ U y) hcompact
  haveI (x : J) : IsIso (r x) := (hM x).2.2.2.1
  let a (x : J) := r x ≫ (U x).ι
  haveI (x : J) : IsOpenImmersion (a x) := by dsimp [a]; infer_instance
  have ha (x : J) : a x ≫ X.hom = pullback.fst (c.π.app i) (M x).hom := by
    simpa only [a, Category.assoc] using (hM x).2.2.2.2
  have hWa (x y : J) : ((baseChangeCone D i (M x) c).π.app j).left ⁻¹ᵁ W x y =
      chartOverlap (a x) (a y) := by
    rw [(hW x y).2]
    change a x ⁻¹ᵁ U y = a x ⁻¹ᵁ (a y).opensRange
    rw [chartMap_opensRange (U y) (r y)]
  obtain ⟨k, l, p, q, hp, hq, hfac, hfp, hplim, _⟩ := exists_stageGluedModel_of_affine_sources
    D c hc i M (fun x ↦ (hM x).2.2.1) (fun x ↦ (hM x).2.1)
    X a ha j W hWa (fun x y ↦ (hW x y).1)
  let Wn := normalizedStageOverlaps D i M j W
  have hdiag := normalizedStageOverlaps_self D i M j W
  have hWn := normalizedStageOverlaps_preimage D c i M X.left a j W hWa
  let P := Over.pullback (D.map k.hom)
  let T := Over.pullback (D.map l.hom)
  let F := Over.pullback (c.π.app l.left)
  let A (x : J) := chartStageModel D i (M x) j
  let G := stageGlueData D i M j Wn k l hdiag p q hp hq hfac
  let ss (x : J) := (T.obj (P.obj (A x))).hom
  let hs := stageGlueData_structure_compatible D i M j Wn k l hdiag p q hp hq hfac
  let N := stageGluedModel D i M j Wn k l hdiag p q hp hq hfac
  let b := gluedBaseChangeChart G ss hs (c.π.app l.left)
  let e (x : J) := stageGluedChartLimitIso D c i M j k l x
  let eB (x y : J) := stageGluedOverlapLimitIso D c i M j Wn k l X a hWn x y
  let aa (x : J) := (e x).hom.left ≫ a x
  let inc (x y : J) := T.map (P.map (overlapModelInclusion D i (M x) j (Wn x y)))
  let u (x y : J) := (F.map (inc x y)).left
  let v (x y : J) := (F.map (p x y ≫ inc y x)).left
  have hXpb (x y : J) : IsPullback (u x y) (v x y) (aa x) (aa y) := by
    have hu := congrArg (fun t ↦ t.left)
      (stageGluedOverlapLimitIso_inclusion D c i M j Wn k l X a hWn x y)
    have ht : F.map (p x y) ≫ (eB y x).hom = (eB x y).hom ≫
        chartOverlapOverMap X.hom (a x) (a y) _ _ (ha x) (ha y) := by
      simpa [eB, stageGluedOverlapLimitIso, overlapTransitionAtLimit, Category.assoc] using
        congrArg (fun t ↦ t ≫
          (overlapModelLimitIsoOfEq D c i (M y) j (Wn y x) _ (hWn y x)).hom) (hplim x y)
    have hv : F.map (p x y ≫ inc y x) ≫ (e y).hom =
      (eB x y).hom ≫ chartOverlapOverMap X.hom (a x) (a y) _ _ (ha x) (ha y) ≫
        (Over.homMk (chartOverlap (a y) (a x)).ι :
          Over.mk ((chartOverlap (a y) (a x)).ι ≫ pullback.fst (c.π.app i) (M y).hom) ⟶
            Over.mk (pullback.fst (c.π.app i) (M y).hom)) := by
      rw [F.map_comp, Category.assoc]
      rw [show F.map (inc y x) ≫ (e y).hom = _ from
        (stageGluedOverlapLimitIso_inclusion D c i M j Wn k l X a hWn y x).symm]
      rw [← Category.assoc, ht, Category.assoc]
    apply (chartOverlap_isPullback (a x) (a y)).of_iso'
      ((Over.forget c.pt).mapIso (eB x y)) ((Over.forget c.pt).mapIso (e x))
      ((Over.forget c.pt).mapIso (e y)) (Iso.refl X.left)
    · exact hu
    · simpa [v, chartOverlapOverMap] using congrArg (fun t ↦ t.left) hv.symm
    · simp [aa]
    · simp [aa]
  have hBpb (x y : J) : IsPullback (u x y) (v x y) (b x) (b y) := by
    let g (x : J) : T.obj (P.obj (A x)) ⟶ N :=
      Over.homMk (G.ι x) (stageGluedModel_ι D i M j Wn k l hdiag p q hp hq hfac x)
    have h : IsPullback (inc x y) (p x y ≫ inc y x) (g x) (g y) := by
      apply IsPullback.of_map (Over.forget (D.obj l.left))
        (by apply Over.OverMorphism.ext; exact (G.glue_condition x y).symm)
      exact IsPullback.of_isLimit (G.vPullbackConeIsLimit x y)
    have hm := h.map (F ⋙ Over.forget c.pt)
    change IsPullback (u x y) (v x y) (F.map (g x)).left (F.map (g y)).left at hm
    have hx := gluedBaseChangeChart_eq_map G ss hs (c.π.app l.left) x
    have hy := gluedBaseChangeChart_eq_map G ss hs (c.π.app l.left) y
    change b x = (F.map (g x)).left at hx
    change b y = (F.map (g y)).left at hy
    rw [← hx, ← hy] at hm
    exact hm
  have hforward (x y : J) : pullback.fst (b x) (b y) ≫ aa x =
      pullback.snd _ _ ≫ aa y := by
    apply (cancel_epi (hBpb x y).isoPullback.hom).mp
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact (hXpb x y).w
  have hbackward (x y : J) : pullback.fst (aa x) (aa y) ≫ b x =
      pullback.snd _ _ ≫ b y := by
    apply (cancel_epi (hXpb x y).isoPullback.hom).mp
    rw [IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
    exact (hBpb x y).w
  haveI (x : J) : IsIso (e x).hom.left :=
    Functor.map_isIso (Over.forget c.pt) (e x).hom
  haveI (x : J) : IsOpenImmersion (aa x) := by dsimp [aa]; infer_instance
  have hcover' : ∀ x : X.left, ∃ t y, aa t y = x := by
    intro x
    obtain ⟨t, y, hy⟩ := chartMaps_cover U r hcover x
    obtain ⟨z, hz⟩ := (e t).hom.left.homeomorph.surjective y
    change (e t).hom.left z = y at hz
    refine ⟨t, z, ?_⟩
    change a t ((e t).hom.left z) = x
    rw [hz]
    exact hy
  have ha' (x : J) : aa x ≫ X.hom = pullback.snd (ss x) (c.π.app l.left) := by
    rw [show aa x = (e x).hom.left ≫ a x from rfl, Category.assoc, ha]
    exact Over.w (e x).hom
  have hQN : Q N.hom := stageGluedModel_morphismProperty D i M j Wn k l
    hdiag p q hp hq hfac Q hQ
  exact ⟨Over.mk (l.hom ≫ k.hom ≫ j.hom), N, hfp, hQN,
    ⟨gluedModelBaseChangeIso G ss hs (c.π.app l.left) X aa hcover' ha' hforward hbackward⟩⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Objects with qcqs source and locally finitely presented structure map
 descend over arbitrary bases, with a specified comparison over the limit. -/
theorem exists_stage_via_gluing_of_qcqs_source
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c)
    [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)]
    (i₀ : I) (X : Over c.pt) [CompactSpace X.left] [QuasiSeparatedSpace X.left]
    (hX : LocallyOfFinitePresentation X.hom) :
    ∃ (j₀ : Over i₀) (Xi : Over (D.obj j₀.left)),
      (CompactSpace Xi.left ∧ QuasiSeparatedSpace Xi.left ∧
        LocallyOfFinitePresentation Xi.hom) ∧
      Nonempty ((Over.pullback (c.π.app j₀.left)).obj Xi ≅ X) := by
  obtain ⟨J, hJ, U, ii, M, hcover, hN⟩ :=
    exists_finite_affine_chart_models_of_qc_source D c hc i₀ X hX
  letI := hJ
  obtain ⟨j, N, hN', _, e⟩ := exists_stage_from_affine_charts D c hc ii.left M X
    U hcover hN (@LocallyOfFinitePresentation) (fun x ↦ (hN x).2.2.1)
  exact ⟨Over.mk (j.hom ≫ ii.hom), N, hN', e⟩

end AlgebraicGeometry.Scheme.Limit.FinitePresentation
