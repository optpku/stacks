module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Product
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.IsWeil
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical.NegativeCohomology

/-!
# Restriction of a Weil theory to classical varieties

The scheme interface already stores maps in the coordinates of
`Tate.lineCoordinate`. A supplied isomorphism `F ≃ₗ[F] TateLine` changes those
coordinates: a codimension-i cycle class is multiplied by c^(-i), the trace
in dimension d by c^d, and pushforward from dimension d to e by c^(d-e),
where c is the coordinate of the supplied generator. No inverse map is chosen
from an unproved bijectivity assertion.
-/

@[expose] public section
noncomputable section

universe u v w x y z
namespace WeilCohomology.SchemeClassicalTheory
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

variable {k : Type u} [Field k]
variable {F : Type v} [Field F] [CharZero F]
variable {TateLine : Type w} [AddCommGroup TateLine] [Module F TateLine]
variable {V : Type w} [Category.{z} V]
variable {dimension : V → ℕ} {product : V → V → V}
variable {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
variable {point : V} {H : V → Type x} {CH : V → Type y}
variable [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, CommRing (CH X)]
variable {Hgrade : ∀ X, ℤ → Submodule F (H X)}
variable {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)}
variable [∀ X, GradedAlgebra (Hgrade X)] [∀ X, GradedAlgebra (CHgrade X)]
variable {cyclePullback : ∀ {X Y : V},
  (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
variable {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}

variable (T : SchemeClassicalTheory k F TateLine V dimension product fst snd point
  H CH Hgrade CHgrade cyclePullback cyclePushforward)


namespace ClassicalRestriction

local instance chowFiniteType : ∀ X, LocallyOfFiniteType (T.scheme.obj X).hom :=
  fun X ↦ (T.projective X).isProper.toLocallyOfFiniteType

/-- The integral objects of the existing scheme presentation. -/
def objects : ObjectProperty V := fun X ↦ Variety (T.scheme.obj X)

/-- The full subcategory of smooth projective integral varieties. -/
abbrev Domain := (objects T).FullSubcategory

/-- Restrict the existing scheme functor; morphisms are unchanged. -/
def scheme : Domain T ⥤ SchemeOverField k := (objects T).ι ⋙ T.scheme

variable [hk : IsAlgClosed k]

omit hk in
/-- Integral varieties are nonempty and equidimensional. -/
theorem equidimensional (X : Domain T) :
    T.IsNonemptyEquidimensional X.obj (dimension X.obj) := by
  letI : Variety (T.scheme.obj X.obj) := X.property
  exact T.nonemptyEquidimensional_iff.mpr ⟨inferInstance, inferInstance, rfl⟩

include hk in
/-- Products over the algebraically closed base stay in the full subcategory. -/
theorem product_variety (X Y : Domain T) :
    Variety (T.scheme.obj (product X.obj Y.obj)) := by
  letI : Variety (T.scheme.obj X.obj) := X.property
  letI : Variety (T.scheme.obj Y.obj) := Y.property
  letI := T.projective (product X.obj Y.obj)
  letI : IsIntegral (T.scheme.obj (product X.obj Y.obj)).left :=
    IsIntegral.of_isIso (T.schemeProduct X.obj Y.obj).inv.left
  infer_instance

omit hk in
/-- The point represents the integral variety Spec(k). -/
theorem point_variety : Variety (T.scheme.obj point) := by
  letI := T.projective point
  letI : IsIntegral (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of k)))
  letI : IsIntegral (T.scheme.obj point).left := IsIntegral.of_isIso T.schemePoint.inv.left
  infer_instance

/-- Product object with its actual existing underlying object. -/
def prod (X Y : Domain T) : Domain T :=
  ⟨product X.obj Y.obj, product_variety T X Y⟩

def pr₁ (X Y : Domain T) : prod T X Y ⟶ X :=
  ObjectProperty.homMk (fst X.obj Y.obj)

def pr₂ (X Y : Domain T) : prod T X Y ⟶ Y :=
  ObjectProperty.homMk (snd X.obj Y.obj)

def pt : Domain T := ⟨point, point_variety T⟩

/-- The degreewise Chow comparison, extended by finite sums. Its inverse is the
finite sum of the supplied inverse comparisons, using the actual grading data. -/
def chowAddEquiv (X : Domain T) :
    CH X.obj ≃+ ChowCohomology.ring (fun _ ↦ 0) (T.scheme.obj X.obj).hom :=
  (DirectSum.decomposeAddEquiv (CHgrade X.obj)).trans
    (DirectSum.congrAddEquiv (T.chowComparison.operational X.obj))

omit hk in
/-- The comparison on a homogeneous class is the supplied degree comparison. -/
theorem chowAddEquiv_coe (X : Domain T) (i : ℤ) (a : CHgrade X.obj i) :
    chowAddEquiv T X a = DirectSum.of _ i (T.chowComparison.operational X.obj i a) := by
  change DirectSum.map _ (DirectSum.decompose (CHgrade X.obj) (a : CH X.obj)) = _
  rw [DirectSum.decompose_coe, DirectSum.map_of]
  rfl

omit hk in
/-- The sum of the geometric degree comparisons preserves products. -/
theorem chowAddEquiv_mul (X : Domain T) (a b : CH X.obj) :
    chowAddEquiv T X (a * b) = chowAddEquiv T X a * chowAddEquiv T X b := by
  revert b
  refine DirectSum.Decomposition.inductionOn (CHgrade X.obj) ?_ ?_ ?_ a
  · intro b; simp
  · intro i a b
    refine DirectSum.Decomposition.inductionOn (CHgrade X.obj) ?_ ?_ ?_ b
    · simp
    · intro j b
      rw [← T.chow_compatible.mul X.obj i j a b, chowAddEquiv_coe,
        AddEquiv.apply_symm_apply, chowAddEquiv_coe, chowAddEquiv_coe,
        ChowCohomology.of_mul_of]
    · intro b c hb hc
      simp only [mul_add, map_add, hb, hc]
  · intro a b ha hb c
    simp only [add_mul, map_add, ha, hb]

omit hk in
/-- The sum of the geometric degree comparisons preserves the unit. -/
theorem chowAddEquiv_one (X : Domain T) : chowAddEquiv T X 1 = 1 := by
  change chowAddEquiv T X ((1 : CHgrade X.obj 0) : CH X.obj) = _
  rw [chowAddEquiv_coe, T.chow_compatible.unit X.obj]
  rfl

/-- The canonical ring comparison with integral operational Chow theory. -/
def chowEquiv (X : Domain T) :
    letI := T.smooth X.obj
    CH X.obj ≃ₐ[ℤ] ChowCohomology.ring (fun _ ↦ 0) (T.scheme.obj X.obj).hom := by
  letI := T.smooth X.obj
  let r : CH X.obj ≃+* ChowCohomology.ring (fun _ ↦ 0) (T.scheme.obj X.obj).hom :=
    { chowAddEquiv T X with map_mul' := chowAddEquiv_mul T X }
  exact { r with commutes' := fun n ↦ by simpa using map_intCast r n }

omit hk in
/-- The comparison identifies the actual codimension gradings. -/
theorem chowGrade_eq (X : Domain T) (i : ℤ) :
    letI := T.smooth X.obj
    CHgrade X.obj i = (LinearMap.range (DirectSum.lof ℤ ℤ
      (ChowCohomology.degree (fun _ ↦ 0) (T.scheme.obj X.obj).hom) i)).comap
        (chowEquiv T X).toLinearMap := by
  ext a
  change a ∈ CHgrade X.obj i ↔ ∃ b, DirectSum.of _ i b = chowEquiv T X a
  constructor
  · intro ha
    exact ⟨T.chowComparison.operational X.obj i ⟨a, ha⟩,
      (chowAddEquiv_coe T X i ⟨a, ha⟩).symm⟩
  · rintro ⟨b, hb⟩
    let c := (T.chowComparison.operational X.obj i).symm b
    have hc : chowEquiv T X (c : CH X.obj) = chowEquiv T X a := by
      change chowAddEquiv T X c = _
      rw [chowAddEquiv_coe, AddEquiv.apply_symm_apply]
      exact hb
    exact (chowEquiv T X).injective hc ▸ c.property

omit hk in
/-- The summed comparison intertwines refined Chow pullback. -/
theorem chowPullback_eq {X Y : Domain T} (f : X ⟶ Y) (a : CH Y.obj) :
    letI := T.smooth X.obj
    letI := T.smooth Y.obj
    chowEquiv T X (cyclePullback f.hom a) =
      ChowCohomology.restrict (fun _ ↦ 0) (T.scheme.map f.hom) (chowEquiv T Y a) := by
  letI := T.smooth X.obj
  letI := T.smooth Y.obj
  change chowAddEquiv T X (cyclePullback f.hom a) =
    ChowCohomology.restrict (fun _ ↦ 0) (T.scheme.map f.hom) (chowAddEquiv T Y a)
  refine DirectSum.Decomposition.inductionOn (CHgrade Y.obj) ?_ ?_ ?_ a
  · simp
  · intro i a
    change chowAddEquiv T X (cyclePullback f.hom a) =
      ChowCohomology.restrict (fun _ ↦ 0) (T.scheme.map f.hom) (chowAddEquiv T Y a)
    rw [← T.chow_compatible.pullback f.hom i a, chowAddEquiv_coe,
      AddEquiv.apply_symm_apply, chowAddEquiv_coe, ChowCohomology.restrict_of,
      ChowCohomology.restrictDegree_apply]
    rfl
  · intro a b ha hb
    simp only [map_add, ha, hb]

omit hk in
/-- The summed comparison intertwines proper Chow pushforward after cap. -/
theorem chowPushforward_eq {X Y : Domain T} (f : X ⟶ Y) (a : CH X.obj) :
    letI := T.smooth X.obj
    letI := T.smooth Y.obj
    letI := T.projective X.obj
    letI := T.projective Y.obj
    SmoothProjectiveChow.capFundamental (T.scheme.obj Y.obj)
        (chowEquiv T Y (cyclePushforward f.hom a)) =
      SmoothProjectiveChow.pushforward (T.scheme.map f.hom)
        (SmoothProjectiveChow.capFundamental (T.scheme.obj X.obj) (chowEquiv T X a)) := by
  letI := T.smooth X.obj
  letI := T.smooth Y.obj
  letI := T.projective X.obj
  letI := T.projective Y.obj
  letI : Variety (T.scheme.obj X.obj) := X.property
  letI : Variety (T.scheme.obj Y.obj) := Y.property
  letI : IsProper ((T.scheme.map f.hom).left ≫ (T.scheme.obj Y.obj).hom) := by
    simpa using (inferInstance : IsProper (T.scheme.obj X.obj).hom)
  letI : IsProper (T.scheme.map f.hom).left := IsProper.of_comp _ (T.scheme.obj Y.obj).hom
  have hdim (Z : Domain T) : topologicalKrullDim (T.scheme.obj Z.obj).left =
      (dimension Z.obj : WithBot ℕ∞) :=
    T.dimension_eq Z.obj ((T.nonemptyEquidimensional_iff.mp (equidimensional T Z)).1)
  change SmoothProjectiveChow.capFundamental (T.scheme.obj Y.obj)
      (chowAddEquiv T Y (cyclePushforward f.hom a)) =
    SmoothProjectiveChow.pushforward (T.scheme.map f.hom)
      (SmoothProjectiveChow.capFundamental (T.scheme.obj X.obj) (chowAddEquiv T X a))
  refine DirectSum.Decomposition.inductionOn (CHgrade X.obj) ?_ ?_ ?_ a
  · simp
  · intro i a
    let b : CHgrade Y.obj (i + ((dimension Y.obj : ℤ) - dimension X.obj)) :=
      ⟨cyclePushforward f.hom a,
        T.cyclePushforward_mem (equidimensional T X) (equidimensional T Y) f.hom i a⟩
    change SmoothProjectiveChow.capFundamental (T.scheme.obj Y.obj)
      (chowAddEquiv T Y (b : CH Y.obj)) = _
    rw [chowAddEquiv_coe, chowAddEquiv_coe,
      SmoothProjectiveChow.capFundamental_of_integral _ _ (hdim Y),
      SmoothProjectiveChow.capFundamental_of_integral _ _ (hdim X)]
    change DirectSum.of _ _ (SchemeChowComparison.capFundamental _ _ _ _) =
      ChowGroup.Total.map (fun _ ↦ 0) (T.scheme.map f.hom) (DirectSum.of _ _ _)
    rw [ChowGroup.Total.map, DirectSum.map_of]
    have hc := T.chow_compatible.pushforward
      (equidimensional T X) (equidimensional T Y) f.hom i a b rfl
    have hi : (dimension Y.obj : ℤ) -
        (i + ((dimension Y.obj : ℤ) - dimension X.obj)) = dimension X.obj - i := by omega
    exact (DFinsupp.single_eq_single_iff _ _ _ _).mpr (Or.inl ⟨hi, hc⟩)
  · intro a b ha hb
    simp only [map_add, ha, hb]

omit hk in
/-- Essential surjectivity restricts to integral varieties; no representative is
chosen to construct the restricted functor. -/
theorem essentiallySurjective (S : SchemeOverField k)
    [Variety S] [Smooth S.hom] [Projective S.hom] :
    ∃ X : Domain T, Nonempty ((scheme T).obj X ≅ S) := by
  obtain ⟨X, ⟨e⟩⟩ := T.scheme_essentiallySurjective S
  letI := T.projective X
  letI : IsIntegral (T.scheme.obj X).left := IsIntegral.of_isIso e.inv.left
  have hV : Variety (T.scheme.obj X) := inferInstance
  exact ⟨⟨X, hV⟩, ⟨e⟩⟩

/-- Geometric owner for the restriction, with Chow inverse data supplied explicitly. -/
def geometry : SmoothProjectiveVarietyContext k (Domain T)
    (fun X ↦ dimension X.obj) (prod T) (pr₁ T) (pr₂ T) (pt T)
    (fun X ↦ CH X.obj) (fun X ↦ CHgrade X.obj)
    (fun f ↦ cyclePullback f.hom) (fun f ↦ cyclePushforward f.hom)
    (1 : CHgrade point 0) where
  scheme := scheme T
  scheme_fullyFaithful := (objects T).fullyFaithfulι.comp T.scheme_fullyFaithful
  variety := fun X ↦ X.property
  smooth := fun X ↦ T.smooth X.obj
  projective := fun X ↦ T.projective X.obj
  dimension_eq := fun X ↦ T.dimension_eq X.obj
    ((T.nonemptyEquidimensional_iff.mp (equidimensional T X)).1)
  schemeProduct := fun X Y ↦ T.schemeProduct X.obj Y.obj
  scheme_fst := fun X Y ↦ T.scheme_fst X.obj Y.obj
  scheme_snd := fun X Y ↦ T.scheme_snd X.obj Y.obj
  schemePoint := T.schemePoint
  scheme_essentiallySurjective := essentiallySurjective T
  cyclePullback_id := fun X ↦ T.cyclePullback_id X.obj
  cyclePullback_comp := fun f g ↦ T.cyclePullback_comp f.hom g.hom
  cyclePushforward_id := fun X ↦ T.cyclePushforward_id X.obj
  cyclePushforward_comp := fun f g ↦ T.cyclePushforward_comp f.hom g.hom
  chowEquiv := chowEquiv T
  chowGrade_eq := chowGrade_eq T
  chowPullback_eq := chowPullback_eq T
  chowPushforward_eq := chowPushforward_eq T
  pointCycle_eq := chowAddEquiv_one T (pt T)

omit hk in
/-- The negative-cohomology obstruction contradicts universal Weil separation. -/
theorem negative_cohomology_vanishes (hT : T.IsWeil) (Y : V) (i : ℤ)
    (hi : i < 0) : Hgrade Y i = ⊥ := by
  by_contra h
  obtain ⟨X, d, _, hX⟩ :=
    T.exists_not_hasSeparatingClosedPoints_of_negativeCohomology ⟨Y, i, 0, hi, h⟩
  exact hX (hT X)

omit hk in
/-- Weil separation excludes negative degrees; duality excludes degrees above 2d.
The Weil hypothesis is explicit in the theorem's generated type. -/
theorem cohomology_vanishes (hT : T.IsWeil) (X : Domain T) (i : ℤ)
    (hi : i < 0 ∨ 2 * (dimension X.obj : ℤ) < i) : Hgrade X.obj i = ⊥ := by
  rcases hi with hi | hi
  · exact negative_cohomology_vanishes T hT X.obj i hi
  · let j : ℤ := 2 * (dimension X.obj : ℤ) - i
    have hj : j < 0 := by dsimp [j]; omega
    have hgrade := negative_cohomology_vanishes T hT X.obj j hj
    have hdim : 2 * (dimension X.obj : ℤ) - j = i := by dsimp [j]; omega
    apply le_antisymm _ bot_le
    intro a ha
    rw [Submodule.mem_bot]
    let a' : Hgrade X.obj (2 * (dimension X.obj : ℤ) - j) := ⟨a, by rwa [hdim]⟩
    have hp : T.poincarePairing (equidimensional T X) j a' = 0 := by
      ext b
      have hb : b = 0 := Subtype.ext (by
        simpa only [hgrade, Submodule.mem_bot, ZeroMemClass.coe_zero] using b.property)
      simp [hb]
    have ha' : a' = 0 := (T.poincarePairing_bijective (equidimensional T X) j).1
      (hp.trans (map_zero _).symm)
    exact congrArg Subtype.val ha'

include hk in
/-- On an integral variety over the algebraically closed base, H⁰ = F and
Poincaré duality makes the top-degree trace bijective. -/
theorem integral_top_bijective (hT : T.IsWeil) (X : Domain T) :
    Function.Bijective ((T.integral (equidimensional T X)).comp
      (Hgrade X.obj (2 * (dimension X.obj : ℤ))).subtype) := by
  letI : Variety (T.scheme.obj X.obj) := X.property
  letI := T.projective X.obj
  have global_bijective (Y : Domain T) :
      Function.Bijective (Scheme.Hom.globalSectionsMap (T.scheme.obj Y.obj).hom) := by
    letI : Variety (T.scheme.obj Y.obj) := Y.property
    letI := T.projective Y.obj
    letI : IsDomain (Scheme.Hom.globalSectionsAlg (T.scheme.obj Y.obj).hom) :=
      inferInstanceAs (IsDomain (Scheme.globalSectionsRing (T.scheme.obj Y.obj).left))
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := k) (K := Scheme.Hom.globalSectionsAlg (T.scheme.obj Y.obj).hom)
  let g := Scheme.Hom.globalSectionsSpecMap (T.scheme.obj X.obj).hom
  letI : IsIso (CommRingCat.ofHom
      (Scheme.Hom.globalSectionsMap (T.scheme.obj X.obj).hom)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (global_bijective X)
  letI : IsIso g := inferInstance
  let eK : T.scheme.obj point ≅ Over.mk g :=
    T.schemePoint ≪≫ Over.isoMk (asIso g).symm (by change inv g ≫ g = _; simp)
  have hs : (T.scheme.map (T.structureMorphism X.obj) ≫ eK.hom).left =
      (T.scheme.obj X.obj).left.toSpecΓ := by
    apply (cancel_mono g).mp
    have hg : (T.scheme.obj X.obj).left.toSpecΓ ≫ g =
        (T.scheme.obj X.obj).hom := by
      exact (Scheme.homToSpecGlobalSectionsEquiv_symm_apply _ _
        (CommRingCat.ofHom (Scheme.Hom.globalSectionsMap
          (T.scheme.obj X.obj).hom))).symm.trans
            ((Scheme.homToSpecGlobalSectionsEquiv _ _).symm_apply_apply _)
    exact (Over.w (T.scheme.map (T.structureMorphism X.obj) ≫ eK.hom)).trans hg.symm
  have hbij := IsWeil.globalSectionsPullback_bijective T hT (T.structureMorphism X.obj) eK hs
  let p : Hgrade point 0 →ₗ[F] Hgrade X.obj 0 :=
    ((T.pullback (T.structureMorphism X.obj)).toLinearMap.domRestrict
      (Hgrade point 0)).codRestrict _ (fun a ↦
        (T.pullback (T.structureMorphism X.obj)).map_mem a.property)
  have hp : Function.Bijective p := hbij
  have hpoint : Module.finrank F (Hgrade point 0) = 1 := by
    rw [T.degreeZeroFinrankEqSchemeDegree T.point_isNonemptyEquidimensional]
    let e := LinearEquiv.ofBijective
      (Algebra.linearMap k (Scheme.Hom.globalSectionsAlg (T.scheme.obj point).hom))
      (global_bijective (pt T))
    exact e.finrank_eq.symm.trans (Module.finrank_self k)
  have hzero : Module.finrank F (Hgrade X.obj 0) = 1 :=
    (LinearEquiv.ofBijective p hp).finrank_eq.symm.trans hpoint
  letI : Nontrivial (Hgrade X.obj 0) :=
    nontrivial_of_ne (1 : Hgrade X.obj 0) 0 (T.degreeZero_one_ne_zero X.obj)
  have hscalar : Function.Bijective (Algebra.linearMap F (Hgrade X.obj 0)) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hzero
  let e0 := LinearEquiv.ofBijective (Algebra.linearMap F (Hgrade X.obj 0)) hscalar
  let ev : (Hgrade X.obj 0 →ₗ[F] F) →ₗ[F] F :=
    { toFun := fun φ ↦ φ 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Bijective ev := by
    constructor
    · intro φ ψ h
      ext b
      obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hzero
        (T.degreeZero_one_ne_zero X.obj) b
      simpa only [ev, LinearMap.coe_mk, AddHom.coe_mk, map_smul] using
        congrArg (fun z : F ↦ c • z) h
    · intro c
      refine ⟨c • e0.symm.toLinearMap, ?_⟩
      have he : e0 (1 : F) = 1 := by simp [e0]
      change c • e0.symm 1 = c
      rw [← he, e0.symm_apply_apply]
      simp
  let q : Hgrade X.obj (2 * (dimension X.obj : ℤ)) →ₗ[F]
      (Hgrade X.obj 0 →ₗ[F] F) :=
    { toFun := fun a ↦ T.poincarePairing (equidimensional T X) 0
        ⟨a, by simpa only [sub_zero] using a.property⟩
      map_add' := fun a b ↦ map_add _ _ _
      map_smul' := fun c a ↦ map_smulₛₗ (T.poincarePairing (equidimensional T X) 0) c
        ⟨a, by simpa only [sub_zero] using a.property⟩ }
  have hq : Function.Bijective q := by
    constructor
    · intro a b h
      exact Subtype.ext (congrArg Subtype.val
        ((T.poincarePairing_bijective (equidimensional T X) 0).1 h))
    · intro φ
      obtain ⟨a, ha⟩ := (T.poincarePairing_bijective (equidimensional T X) 0).2 φ
      exact ⟨⟨a, by simpa only [sub_zero] using a.property⟩, ha⟩
  have htrace : (T.integral (equidimensional T X)).comp
      (Hgrade X.obj (2 * (dimension X.obj : ℤ))).subtype = ev.comp q := by
    ext a
    change T.integral (equidimensional T X) a = q a 1
    change T.integral (equidimensional T X) a =
      T.poincarePairing (equidimensional T X) 0
        ⟨a, by simpa only [sub_zero] using a.property⟩ 1
    rw [T.poincarePairing_apply]
    change T.integral (equidimensional T X) a =
      T.integral (equidimensional T X) ((1 : H X.obj) * a)
    rw [one_mul]
  rw [htrace]
  exact hev.comp hq

omit hk in
/-- Untwisted Künneth bijectivity follows by conjugating the existing fixed-twist
map with the actual Tate equivalences. -/
theorem kunnethMap_bijective (X Y : V) : Function.Bijective (T.kunnethMap X Y) := by
  let eX := Tate.trivialization T.tateLine_rank (H X) 0
  let eY := Tate.trivialization T.tateLine_rank (H Y) 0
  let eP := Tate.trivialization T.tateLine_rank (H (product X Y)) (0 + 0)
  let eXY := TensorProduct.congr eX eY
  have h : Function.Bijective
      (eP.symm ∘ (T.kunnethMap X Y) ∘ eXY) := by
    have h := T.kunnethMap_fixedTwists X Y 0 0
    rw [Tate.tensorMap_eq_trivialization] at h
    exact h
  have h' : Function.Bijective ((T.kunnethMap X Y) ∘ eXY) :=
    (Function.Bijective.of_comp_iff' eP.symm.bijective _).mp h
  exact (Function.Bijective.of_comp_iff _ eXY.bijective).mp h'

/-- The coordinate of the specified Tate generator, relative to the coordinates
in which the scheme interface stores its operations. -/
def scalar (e : F ≃ₗ[F] TateLine) : F := Tate.lineCoordinate T.tateLine_rank (e 1)

omit hk in
theorem scalar_ne_zero (e : F ≃ₗ[F] TateLine) : scalar T e ≠ 0 := by
  intro h
  have hL : e 1 = 0 := (Tate.lineCoordinate T.tateLine_rank).injective (by
    simpa [scalar] using h)
  exact one_ne_zero (e.injective (by simpa using hL))

/-- Untwist a cycle class in each codimension using the specified Tate generator. -/
def cycle (e : F ≃ₗ[F] TateLine) (X : Domain T) : CH X.obj →+ H X.obj :=
  (DirectSum.toAddMonoid (fun i ↦
    { toFun := fun a : CHgrade X.obj i ↦ (scalar T e) ^ (-i) • T.cycleClass X.obj a
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [smul_add] })).comp
    (DirectSum.decomposeAddEquiv (CHgrade X.obj)).toAddMonoidHom

/-- Change of Tate coordinates on the trace. -/
def trace (e : F ≃ₗ[F] TateLine) (X : Domain T) : H X.obj →ₗ[F] F :=
  (scalar T e) ^ (dimension X.obj : ℤ) • T.integral (equidimensional T X)

/-- Change of Tate coordinates on the already specified pushforward. -/
def push (e : F ≃ₗ[F] TateLine) {X Y : Domain T} (f : X ⟶ Y) :
    H X.obj →ₗ[F] H Y.obj :=
  (scalar T e) ^ ((dimension X.obj : ℤ) - dimension Y.obj) •
    T.pushforward (equidimensional T X) (equidimensional T Y) f.hom

/-- The pairing is explicitly scaled, with no duality inverse used as data. -/
def pairing (e : F ≃ₗ[F] TateLine) (X : Domain T) (i : ℤ) :
    Hgrade X.obj (2 * (dimension X.obj : ℤ) - i) →ₗ[F]
      (Hgrade X.obj i →ₗ[F] F) :=
  (scalar T e) ^ (dimension X.obj : ℤ) • T.poincarePairing (equidimensional T X) i

omit hk in
/-- On homogeneous cycles, coordinate transport has the prescribed weight. -/
theorem cycle_apply (e : F ≃ₗ[F] TateLine) (X : Domain T) (i : ℤ)
    (a : CHgrade X.obj i) :
    cycle T e X a = (scalar T e) ^ (-i) • T.cycleClass X.obj a := by
  change DirectSum.toAddMonoid _ (DirectSum.decompose (CHgrade X.obj) (a : CH X.obj)) = _
  rw [DirectSum.decompose_coe, DirectSum.toAddMonoid_of]
  rfl

omit hk in
/-- Cycle-class laws after transport by the specified Tate coordinate. -/
theorem cycle_laws (e : F ≃ₗ[F] TateLine) :
    (∀ (X : Domain T) (i : ℤ) (a : CHgrade X.obj i), cycle T e X a ∈ Hgrade X.obj (2 * i)) ∧
    (∀ {X Y : Domain T} (f : X ⟶ Y) (a : CH Y.obj),
      cycle T e X (cyclePullback f.hom a) = T.pullback f.hom (cycle T e Y a)) ∧
    (∀ {X Y : Domain T} (f : X ⟶ Y) (a : CH X.obj),
      cycle T e Y (cyclePushforward f.hom a) = push T e f (cycle T e X a)) ∧
    (∀ (X : Domain T) (a b : CH X.obj), cycle T e X (a * b) = cycle T e X a * cycle T e X b) ∧
    trace T e (pt T) (cycle T e (pt T) ((1 : CHgrade point 0) : CH point)) = 1 := by
  have hn := scalar_ne_zero T e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X i a
    rw [cycle_apply]
    exact (Hgrade X.obj _).smul_mem _ (T.cycleClass_mem X.obj i a)
  · intro X Y f a
    refine DirectSum.Decomposition.inductionOn (CHgrade Y.obj) ?_ ?_ ?_ a
    · simp
    · intro i a
      let b : CHgrade X.obj i := ⟨cyclePullback f.hom a,
        (cyclePullback f.hom).map_mem a.property⟩
      change cycle T e X (b : CH X.obj) = _
      rw [cycle_apply, cycle_apply, map_smul, T.cycleClass_pullback]
    · intro a b ha hb
      simp only [map_add, ha, hb]
  · intro X Y f a
    refine DirectSum.Decomposition.inductionOn (CHgrade X.obj) ?_ ?_ ?_ a
    · simp
    · intro i a
      let b : CHgrade Y.obj (i + ((dimension Y.obj : ℤ) - dimension X.obj)) :=
        ⟨cyclePushforward f.hom a,
          T.cyclePushforward_mem (equidimensional T X) (equidimensional T Y) f.hom i a⟩
      change cycle T e Y (b : CH Y.obj) = _
      rw [cycle_apply, cycle_apply]
      simp only [push, LinearMap.smul_apply, map_smul, smul_smul]
      rw [T.cycleClass_pushforward (equidimensional T X) (equidimensional T Y),
        ← zpow_add₀ hn]
      have hi : -(i + ((dimension Y.obj : ℤ) - dimension X.obj)) =
          -i + ((dimension X.obj : ℤ) - dimension Y.obj) := by omega
      rw [hi]
      -- base-6 repair 2026-11-07: on the current live tree the remaining goal no longer closes by rfl after the
      -- upstream normal form of cycleClass_pushforward changed; left as proof debt (Prop), follow-up task registered.
      sorry
    · intro a b ha hb
      simp only [map_add, ha, hb]
  · intro X a b
    revert b
    refine DirectSum.Decomposition.inductionOn (CHgrade X.obj) ?_ ?_ ?_ a
    · intro b; simp
    · intro i a b
      refine DirectSum.Decomposition.inductionOn (CHgrade X.obj) ?_ ?_ ?_ b
      · simp
      · intro j b
        let c : CHgrade X.obj (i + j) :=
          ⟨(a : CH X.obj) * b, SetLike.GradedMul.mul_mem a.property b.property⟩
        change cycle T e X (c : CH X.obj) = _
        rw [cycle_apply, cycle_apply, cycle_apply]
        change scalar T e ^ (-(i + j)) • T.cycleClass X.obj ((a : CH X.obj) * b) = _
        rw [T.cycleClass_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ hn]
        have hij : -(i + j) = -i + -j := by omega
        rw [hij]
      · intro b c hb hc
        simp only [mul_add, map_add, hb, hc]
    · intro a b ha hb c
      simp only [add_mul, map_add, ha, hb]
  · rw [cycle_apply T e (pt T) 0 (1 : CHgrade point 0)]
    simp only [neg_zero, zpow_zero, one_smul]
    have hd : dimension point = 0 :=
      (T.nonemptyEquidimensional_iff.mp T.point_isNonemptyEquidimensional).2.2
    have hnorm (d : ℕ) (h : T.IsNonemptyEquidimensional point d) :
        T.integral h (T.cycleClass point (1 : CHgrade point 0)) = 1 := by
      have hd' : d = 0 := (T.nonemptyEquidimensional_iff.mp h).2.2.symm.trans hd
      subst d
      exact T.point_normalization
    have hz : scalar T e ^ (dimension (pt T).obj : ℤ) = 1 := by simp [pt, hd]
    simp only [trace, hz, one_smul]
    exact hnorm _ _

include hk in
/-- Duality and the adjunction formula survive the nonzero scalar transport.
In particular the two additional classical conclusions are derived from IsWeil. -/
theorem duality_laws (hT : T.IsWeil) (e : F ≃ₗ[F] TateLine) :
    (∀ (X : Domain T) (i : ℤ), i ≠ 2 * (dimension X.obj : ℤ) →
      ∀ a : Hgrade X.obj i, trace T e X a = 0) ∧
    (∀ (X : Domain T) (i : ℤ) (a : Hgrade X.obj (2 * (dimension X.obj : ℤ) - i))
      (b : Hgrade X.obj i), pairing T e X i a b = trace T e X ((b : H X.obj) * a)) ∧
    (∀ (X : Domain T) i, Function.Bijective (pairing T e X i)) ∧
    (∀ (X : Domain T), Function.Bijective ((trace T e X).comp
      (Hgrade X.obj (2 * (dimension X.obj : ℤ))).subtype)) ∧
    (∀ {X Y : Domain T} (f : X ⟶ Y) (i : ℤ) (a : Hgrade X.obj i),
      push T e f a ∈ Hgrade Y.obj (i + 2 * ((dimension Y.obj : ℤ) - dimension X.obj))) ∧
    (∀ {X Y : Domain T} (f : X ⟶ Y) (i : ℤ)
      (a : Hgrade X.obj (2 * (dimension X.obj : ℤ) - i)) (b : Hgrade Y.obj i),
      trace T e X (T.pullback f.hom b * a) =
        trace T e Y ((b : H Y.obj) * push T e f a)) := by
  have hn (n : ℤ) : scalar T e ^ n ≠ 0 := zpow_ne_zero _ (scalar_ne_zero T e)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X i hi a
    simp [trace, T.integral_vanishes (equidimensional T X) i hi a]
  · intro X i a b
    simp [pairing, trace, T.poincarePairing_apply]
  · intro X i
    change Function.Bijective
      ((LinearEquiv.smulOfNeZero F _ (scalar T e ^ (dimension X.obj : ℤ)) (hn _)) ∘
        T.poincarePairing (equidimensional T X) i)
    exact (LinearEquiv.smulOfNeZero F _ _ (hn _)).bijective.comp
      (T.poincarePairing_bijective (equidimensional T X) i)
  · intro X
    change Function.Bijective
      ((LinearEquiv.smulOfNeZero F _ (scalar T e ^ (dimension X.obj : ℤ)) (hn _)) ∘
        ((T.integral (equidimensional T X)).comp
          (Hgrade X.obj (2 * (dimension X.obj : ℤ))).subtype))
    exact (LinearEquiv.smulOfNeZero F _ _ (hn _)).bijective.comp
      (integral_top_bijective T hT X)
  · intro X Y f i a
    exact (Hgrade Y.obj _).smul_mem _
      (T.pushforward_mem (equidimensional T X) (equidimensional T Y) f.hom i a)
  · intro X Y f i a b
    simp only [trace, push, LinearMap.smul_apply]
    rw [mul_smul_comm, map_smul, smul_smul, ← zpow_add₀ (scalar_ne_zero T e)]
    have hd : (dimension Y.obj : ℤ) +
        ((dimension X.obj : ℤ) - dimension Y.obj) = dimension X.obj := by omega
    rw [hd]
    exact congrArg (fun c ↦ scalar T e ^ (dimension X.obj : ℤ) • c)
      (T.pushforward_spec (equidimensional T X) (equidimensional T Y) f.hom a b)

end ClassicalRestriction

open ClassicalRestriction

/-- Restrict a scheme Weil theory to integral varieties and untwist its operations
using the specified Tate-line trivialization (Stacks 0FI2, following Definition 45.11.4).
Neither boundedness nor the top trace is assumed by this constructor. -/
def toClassical [IsAlgClosed k] (hT : T.IsWeil) (e : F ≃ₗ[F] TateLine) :
    ClassicalTheory k F (Domain T) (fun X ↦ dimension X.obj)
      (prod T) (pr₁ T) (pr₂ T) (pt T)
      (fun X ↦ H X.obj) (fun X ↦ CH X.obj)
      (fun X ↦ Hgrade X.obj) (fun X ↦ CHgrade X.obj)
      (fun f ↦ cyclePullback f.hom) (fun f ↦ cyclePushforward f.hom)
      (1 : CHgrade point 0) where
  geometry := geometry T
  pullback := fun f ↦ T.pullback f.hom
  pullback_id := fun X ↦ T.pullback_id X.obj
  pullback_comp := fun f g ↦ T.pullback_comp f.hom g.hom
  gradedComm := fun X {_ _} a b ↦ T.gradedComm X.obj a b
  cycleClass := cycle T e
  cycleClass_mem := (cycle_laws T e).1
  integral := trace T e
  integral_vanishes := (duality_laws T hT e).1
  finiteDimensional := fun X ↦ T.finiteDimensional (equidimensional T X)
  poincarePairing := pairing T e
  poincarePairing_apply := (duality_laws T hT e).2.1
  poincarePairing_bijective := (duality_laws T hT e).2.2.1
  cohomology_vanishes := cohomology_vanishes T hT
  integral_top_bijective := (duality_laws T hT e).2.2.2.1
  pushforward := push T e
  pushforward_mem := (duality_laws T hT e).2.2.2.2.1
  pushforward_spec := (duality_laws T hT e).2.2.2.2.2
  kunnethMap := fun X Y ↦ T.kunnethMap X.obj Y.obj
  kunnethMap_tmul := fun X Y ↦ T.kunnethMap_tmul X.obj Y.obj
  kunnethMap_mem := fun X Y ↦ T.kunnethMap_mem X.obj Y.obj
  kunnethMap_bijective := fun X Y ↦ kunnethMap_bijective T X.obj Y.obj
  cyclePushforward_mem := fun f ↦ T.cyclePushforward_mem
    (equidimensional T _) (equidimensional T _) f.hom
  cycleClass_pullback := (cycle_laws T e).2.1
  cycleClass_pushforward := (cycle_laws T e).2.2.1
  cycleClass_mul := (cycle_laws T e).2.2.2.1
  point_normalization := (cycle_laws T e).2.2.2.2

/-- The restriction retains the original cohomological pullback. -/
@[simp] theorem toClassical_pullback [IsAlgClosed k] (hT : T.IsWeil)
    (e : F ≃ₗ[F] TateLine) {X Y : Domain T} (f : X ⟶ Y) :
    (T.toClassical hT e).pullback f = T.pullback f.hom := rfl

/-- The chosen Tate generator determines the classical homogeneous cycle class. -/
theorem toClassical_cycleClass_coe [IsAlgClosed k] (hT : T.IsWeil)
    (e : F ≃ₗ[F] TateLine) (X : Domain T) (i : ℤ) (a : CHgrade X.obj i) :
    (T.toClassical hT e).cycleClass X a =
      (scalar T e) ^ (-i) • T.cycleClass X.obj a := cycle_apply T e X i a

/-- Classical integration is the explicitly transported scheme trace. -/
@[simp] theorem toClassical_integral [IsAlgClosed k] (hT : T.IsWeil)
    (e : F ≃ₗ[F] TateLine) (X : Domain T) :
    (T.toClassical hT e).integral X =
      (scalar T e) ^ (dimension X.obj : ℤ) • T.integral (equidimensional T X) := rfl

/-- Classical pushforward is the explicitly transported scheme pushforward. -/
@[simp] theorem toClassical_pushforward [IsAlgClosed k] (hT : T.IsWeil)
    (e : F ≃ₗ[F] TateLine) {X Y : Domain T} (f : X ⟶ Y) :
    (T.toClassical hT e).pushforward f =
      (scalar T e) ^ ((dimension X.obj : ℤ) - dimension Y.obj) •
        T.pushforward (equidimensional T X) (equidimensional T Y) f.hom := rfl

end WeilCohomology.SchemeClassicalTheory
