module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Local Recovery for Principal-Open Module Gluing

@stack 00EQ

This leaf records finite local recovery for a module assembled from
compatible principal-open sections.  The recovery map needs a finite indexing
type because localization commutes with the finite product of local pieces.
The pairwise-overlap formula belongs to `Gluing.Basic`, where it has no
finiteness hypothesis.
-/

@[expose] public section

open CategoryTheory
open scoped ModuleCat.Algebra

universe u v w

namespace LocalizedModule.Away.Gluing

variable {R : Type u} [CommRing R]
variable {ι : Type w} {f : ι → R}

/-- The linear equivalence induced by a localized projection when its
bijectivity has been supplied explicitly.  This constructor is independent
of any particular local-recovery proof. -/
@[stacks 00EQ "principal-open gluing local recovery equivalence"]
noncomputable def localizedProjectionEquiv (glue : Gluing f) (i : ι)
    (h : Function.Bijective (glue.localizedProjection i)) :
    LocalizedModule.Away (f i) glue.gluedModule ≃ₗ[Localization.Away (f i)]
      glue.localModule i :=
  LinearEquiv.ofBijective (glue.localizedProjection i) h

/-- The forward linear map of `localizedProjectionEquiv` is the localized
projection from which it is constructed. -/
@[simp, stacks 00EQ "principal-open gluing local recovery equivalence map"]
theorem localizedProjectionEquiv_toLinearMap (glue : Gluing f) (i : ι)
    (h : Function.Bijective (glue.localizedProjection i)) :
    (localizedProjectionEquiv glue i h).toLinearMap = glue.localizedProjection i := rfl

/-- Applying `localizedProjectionEquiv` agrees with the localized
projection map. -/
@[simp, stacks 00EQ "principal-open gluing local recovery equivalence application"]
theorem localizedProjectionEquiv_apply (glue : Gluing f) (i : ι)
    (h : Function.Bijective (glue.localizedProjection i))
    (x : LocalizedModule.Away (f i) glue.gluedModule) :
    localizedProjectionEquiv glue i h x = glue.localizedProjection i x := rfl

/-- Tag `00EQ` (1): for a finite family of principal-open modules with
compatible overlap identifications, localizing the compatible-family module
away from `f i` recovers its `i`-th local piece. -/
@[stacks 00EQ "principal-open gluing local recovery"]
theorem localizedProjection_bijective [Finite ι] (glue : Gluing f) (i : ι) :
    Function.Bijective (glue.localizedProjection i) := sorry

end LocalizedModule.Away.Gluing

namespace LocalizedModule.Away

open AlgebraicGeometry TopologicalSpace Opposite

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

set_option backward.isDefEq.respectTransparency false in
/-- Comparison with the ordinary module sheaf commutes with restriction whenever
the two localization maps commute. -/
theorem localizationComparison_restriction
    (r t : R) {N L : Type u} [AddCommGroup N] [AddCommGroup L]
    [Module R N] [Module R L]
    (f : M →ₗ[R] N) (g : M →ₗ[R] L)
    [IsLocalizedModule.Away r f] [IsLocalizedModule.Away t g]
    (V : (Spec R).Opens) (hV : V ≤ PrimeSpectrum.basicOpen r) (hrt : r ∣ t)
    [IsLocalizedModule.Away t (tilde.toOpen M V).hom]
    (k : N →ₗ[R] L) (hk : k.comp f = g) :
    (IsLocalizedModule.linearEquiv (.powers t) g (tilde.toOpen M V).hom).toLinearMap.comp k =
      ((modulesSpecToSheaf.obj (tilde M)).obj.map (homOfLE hV).op).hom.comp
        (IsLocalizedModule.linearEquiv (.powers r) f
          (tilde.toOpen M (PrimeSpectrum.basicOpen r)).hom).toLinearMap := by
  apply IsLocalizedModule.ext (.powers r) f
  · let Q := (modulesSpecToSheaf.obj (tilde M)).obj.obj (op V)
    have hu : IsUnit (algebraMap R (Module.End R Q) t) :=
      IsLocalizedModule.map_units (S := .powers t) (tilde.toOpen M V).hom
        ⟨t, 1, by simp⟩
    obtain ⟨q, hq⟩ := hrt
    have hc : Commute (algebraMap R (Module.End R Q) r)
        (algebraMap R (Module.End R Q) q) :=
      (Commute.all r q).map (algebraMap R (Module.End R Q))
    have hr : IsUnit (algebraMap R (Module.End R Q) r) :=
      (hc.isUnit_mul_iff.mp (by simpa only [hq, map_mul] using hu)).1
    rintro ⟨_, n, rfl⟩
    simpa only [map_pow] using hr.pow n
  · ext x
    change IsLocalizedModule.linearEquiv (.powers t) g (tilde.toOpen M V).hom (k (f x)) = _
    rw [show k (f x) = g x from LinearMap.congr_fun hk x]
    simp only [IsLocalizedModule.linearEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    exact (congrArg (fun q ↦ q x)
      (tilde.toOpen_res M (PrimeSpectrum.basicOpen r) V (homOfLE hV))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Modules localized on a principal-open cover glue uniquely, independently of the
models used for the localizations and for pairwise overlaps. All comparisons are
specified by commuting triangles with the original module. -/
theorem existsUnique_of_isLocalized
    {ι : Type u} (a : ι → R) (ha : Ideal.span (Set.range a) = ⊤)
    (N : ι → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule.Away (a i) (f i)]
    (L : ι → ι → Type u) [∀ i j, AddCommGroup (L i j)] [∀ i j, Module R (L i j)]
    (g : ∀ i j, M →ₗ[R] L i j)
    [∀ i j, IsLocalizedModule.Away (a i * a j) (g i j)]
    (left : ∀ i j, N i →ₗ[R] L i j) (right : ∀ i j, N j →ₗ[R] L i j)
    (hleft : ∀ i j, (left i j).comp (f i) = g i j)
    (hright : ∀ i j, (right i j).comp (f j) = g i j)
    (s : ∀ i, N i) (hs : ∀ i j, left i j (s i) = right i j (s j)) :
    ∃! x : M, ∀ i, f i x = s i := by
  let F := modulesSpecToSheaf.obj (tilde M)
  let U : ι → (Spec R).Opens := fun i ↦ PrimeSpectrum.basicOpen (a i)
  let e (i : ι) := IsLocalizedModule.linearEquiv (.powers (a i)) (f i)
    (tilde.toOpen M (U i)).hom
  have compatible : TopCat.Presheaf.IsCompatible F.obj U (fun i ↦ e i (s i)) := by
    intro i j
    let V := U i ⊓ U j
    letI : IsLocalizedModule.Away (a i * a j) (tilde.toOpen M V).hom := by
      let P : (Spec R).Opens → Prop := fun V ↦
        IsLocalizedModule.Away (a i * a j) (tilde.toOpen M V).hom
      have h : P (PrimeSpectrum.basicOpen (a i * a j)) := inferInstance
      exact Eq.mp (congrArg P (PrimeSpectrum.basicOpen_mul (a i) (a j))) h
    let eij := IsLocalizedModule.linearEquiv (.powers (a i * a j)) (g i j)
      (tilde.toOpen M V).hom
    have hl := localizationComparison_restriction M (a i) (a i * a j)
      (f i) (g i j) V inf_le_left ⟨a j, rfl⟩ (left i j) (hleft i j)
    have hr := localizationComparison_restriction M (a j) (a i * a j)
      (f j) (g i j) V inf_le_right ⟨a i, mul_comm _ _⟩ (right i j) (hright i j)
    exact (LinearMap.congr_fun hl (s i)).symm.trans
      ((congrArg eij (hs i j)).trans (LinearMap.congr_fun hr (s j)))
  have hcover : (⊤ : (Spec R).Opens) ≤ iSup U := by
    rw [show iSup U = ⊤ from PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr ha]
  obtain ⟨z, hz, huniq⟩ := F.existsUnique_gluing' U ⊤ (fun i ↦ homOfLE le_top)
    hcover (fun i ↦ e i (s i)) compatible
  let E := (asIso (tilde.toOpen M ⊤)).toLinearEquiv
  refine ⟨E.symm z, ?_, ?_⟩
  · intro i
    apply (e i).injective
    rw [IsLocalizedModule.linearEquiv_apply]
    have hres := congrArg (fun q ↦ q (E.symm z))
      (tilde.toOpen_res M ⊤ (U i) (homOfLE le_top))
    change F.obj.map (homOfLE (show U i ≤ ⊤ from le_top)).op
      (E (E.symm z)) = _ at hres
    rw [E.apply_symm_apply] at hres
    exact hres.symm.trans (hz i)
  · intro x hx
    apply E.injective
    rw [E.apply_symm_apply]
    apply huniq
    intro i
    have hres := congrArg (fun q ↦ q x)
      (tilde.toOpen_res M ⊤ (U i) (homOfLE le_top))
    exact hres.trans ((IsLocalizedModule.linearEquiv_apply (.powers (a i))
      (f i) (tilde.toOpen M (U i)).hom x).symm.trans (congrArg (e i) (hx i)))

end LocalizedModule.Away

namespace LocalizedModule.Away

open AlgebraicGeometry TopologicalSpace Opposite

/-- The intersection of two affine charts is covered by opens which are principal
in both charts. The indexing type contains all such pairs of functions, so no
choice of neighbourhoods is part of the refinement. The intersection need not
itself be affine. -/
theorem common_principal_refinement_intersection {X : Scheme.{u}}
    (U V : X.affineOpens) :
    U.1 ⊓ V.1 =
      ⨆ p : {p : Γ(X, U.1) × Γ(X, V.1) |
        X.basicOpen p.1 = X.basicOpen p.2}, X.basicOpen p.1.1 := by
  apply le_antisymm
  · intro x hx
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x hx
    exact Opens.mem_iSup.mpr ⟨⟨(f, g), hfg⟩, hxf⟩
  · refine iSup_le fun p ↦ le_inf (X.basicOpen_le p.1.1) ?_
    rw [p.2]
    exact X.basicOpen_le p.1.2

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison with the module sheaf respects every inclusion of principal
opens, including inclusions which are not given by divisibility of denominators. -/
theorem localizationComparison_restriction_of_le
    (r t : R) {N L : Type u} [AddCommGroup N] [AddCommGroup L]
    [Module R N] [Module R L]
    (f : M →ₗ[R] N) (g : M →ₗ[R] L)
    [IsLocalizedModule.Away r f] [IsLocalizedModule.Away t g]
    (hrt : PrimeSpectrum.basicOpen t ≤ PrimeSpectrum.basicOpen r)
    (k : N →ₗ[R] L) (hk : k.comp f = g) :
    (IsLocalizedModule.linearEquiv (.powers t) g
      (tilde.toOpen M (PrimeSpectrum.basicOpen t)).hom).toLinearMap.comp k =
      ((modulesSpecToSheaf.obj (tilde M)).obj.map (homOfLE hrt).op).hom.comp
        (IsLocalizedModule.linearEquiv (.powers r) f
          (tilde.toOpen M (PrimeSpectrum.basicOpen r)).hom).toLinearMap := by
  apply IsLocalizedModule.ext (.powers r) f
  · let Q := (modulesSpecToSheaf.obj (tilde M)).obj.obj
      (op (PrimeSpectrum.basicOpen t))
    have hu : IsUnit (algebraMap R (Module.End R Q) t) :=
      IsLocalizedModule.map_units (S := .powers t)
        (tilde.toOpen M (PrimeSpectrum.basicOpen t)).hom ⟨t, 1, by simp⟩
    have hp : ∃ n : ℕ, r ∣ t ^ n := by
      simpa only [PrimeSpectrum.basicOpen_le_basicOpen_iff,
        Ideal.mem_radical_iff, Ideal.mem_span_singleton] using hrt
    obtain ⟨n, q, hq⟩ := hp
    have hc : Commute (algebraMap R (Module.End R Q) r)
        (algebraMap R (Module.End R Q) q) :=
      (Commute.all r q).map (algebraMap R (Module.End R Q))
    have hr : IsUnit (algebraMap R (Module.End R Q) r) :=
      (hc.isUnit_mul_iff.mp (by
        simpa only [← hq, ← map_mul, map_pow] using hu.pow n)).1
    rintro ⟨_, n, rfl⟩
    simpa only [map_pow] using hr.pow n
  · ext x
    change IsLocalizedModule.linearEquiv (.powers t) g
      (tilde.toOpen M (PrimeSpectrum.basicOpen t)).hom (k (f x)) = _
    rw [show k (f x) = g x from LinearMap.congr_fun hk x]
    simp only [IsLocalizedModule.linearEquiv_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    exact (congrArg (fun q ↦ q x)
      (tilde.toOpen_res M (PrimeSpectrum.basicOpen r)
        (PrimeSpectrum.basicOpen t) (homOfLE hrt))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Recover a unique representative from principal-localized values whose
compatibility is checked on any common principal refinement of each pairwise
intersection. Neither the cover nor the overlap refinements need be finite.
The localization models and transition maps are anchored by commuting triangles
with `M`; no chosen isomorphisms enter the statement. -/
theorem existsUnique_of_isLocalized_common_refinement
    {ι : Type u} (a : ι → R) (ha : Ideal.span (Set.range a) = ⊤)
    (N : ι → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule.Away (a i) (f i)]
    {κ : ι → ι → Type u} (b : ∀ i j, κ i j → R)
    (hb_left : ∀ i j k, PrimeSpectrum.basicOpen (b i j k) ≤
      PrimeSpectrum.basicOpen (a i))
    (hb_right : ∀ i j k, PrimeSpectrum.basicOpen (b i j k) ≤
      PrimeSpectrum.basicOpen (a j))
    (hb_cover : ∀ i j, PrimeSpectrum.basicOpen (a i) ⊓
      PrimeSpectrum.basicOpen (a j) ≤ ⨆ k, PrimeSpectrum.basicOpen (b i j k))
    (L : ∀ i j, κ i j → Type u)
    [∀ i j k, AddCommGroup (L i j k)] [∀ i j k, Module R (L i j k)]
    (g : ∀ i j k, M →ₗ[R] L i j k)
    [∀ i j k, IsLocalizedModule.Away (b i j k) (g i j k)]
    (left : ∀ i j k, N i →ₗ[R] L i j k)
    (right : ∀ i j k, N j →ₗ[R] L i j k)
    (hleft : ∀ i j k, (left i j k).comp (f i) = g i j k)
    (hright : ∀ i j k, (right i j k).comp (f j) = g i j k)
    (s : ∀ i, N i)
    (hs : ∀ i j k, left i j k (s i) = right i j k (s j)) :
    ∃! x : M, ∀ i, f i x = s i := by
  let F := modulesSpecToSheaf.obj (tilde M)
  let U : ι → (Spec R).Opens := fun i ↦ PrimeSpectrum.basicOpen (a i)
  let e (i : ι) := IsLocalizedModule.linearEquiv (.powers (a i)) (f i)
    (tilde.toOpen M (U i)).hom
  have compatible : TopCat.Presheaf.IsCompatible F.obj U (fun i ↦ e i (s i)) := by
    intro i j
    apply F.eq_of_locally_eq' (fun k ↦ PrimeSpectrum.basicOpen (b i j k))
      (U i ⊓ U j) (fun k ↦ homOfLE (le_inf (hb_left i j k) (hb_right i j k)))
      (hb_cover i j)
    intro k
    let eijk := IsLocalizedModule.linearEquiv (.powers (b i j k)) (g i j k)
      (tilde.toOpen M (PrimeSpectrum.basicOpen (b i j k))).hom
    have hl := localizationComparison_restriction_of_le M (a i) (b i j k)
      (f i) (g i j k) (hb_left i j k) (left i j k) (hleft i j k)
    have hr := localizationComparison_restriction_of_le M (a j) (b i j k)
      (f j) (g i j k) (hb_right i j k) (right i j k) (hright i j k)
    have h := (LinearMap.congr_fun hl (s i)).symm.trans
      ((congrArg eijk (hs i j k)).trans (LinearMap.congr_fun hr (s j)))
    have hcomp_left : (Opens.infLELeft (U i) (U j)).op ≫
        (homOfLE (le_inf (hb_left i j k) (hb_right i j k))).op =
        (homOfLE (hb_left i j k)).op := Subsingleton.elim _ _
    have hcomp_right : (Opens.infLERight (U i) (U j)).op ≫
        (homOfLE (le_inf (hb_left i j k) (hb_right i j k))).op =
        (homOfLE (hb_right i j k)).op := Subsingleton.elim _ _
    simp only [← ConcreteCategory.comp_apply, ← F.obj.map_comp, hcomp_left, hcomp_right]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using h
  have hcover : (⊤ : (Spec R).Opens) ≤ iSup U := by
    rw [show iSup U = ⊤ from PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr ha]
  obtain ⟨z, hz, huniq⟩ := F.existsUnique_gluing' U ⊤ (fun i ↦ homOfLE le_top)
    hcover (fun i ↦ e i (s i)) compatible
  let E := (asIso (tilde.toOpen M ⊤)).toLinearEquiv
  refine ⟨E.symm z, ?_, ?_⟩
  · intro i
    apply (e i).injective
    rw [IsLocalizedModule.linearEquiv_apply]
    have hres := congrArg (fun q ↦ q (E.symm z))
      (tilde.toOpen_res M ⊤ (U i) (homOfLE le_top))
    change F.obj.map (homOfLE (show U i ≤ ⊤ from le_top)).op
      (E (E.symm z)) = _ at hres
    rw [E.apply_symm_apply] at hres
    exact hres.symm.trans (hz i)
  · intro x hx
    apply E.injective
    rw [E.apply_symm_apply]
    apply huniq
    intro i
    have hres := congrArg (fun q ↦ q x)
      (tilde.toOpen_res M ⊤ (U i) (homOfLE le_top))
    exact hres.trans ((IsLocalizedModule.linearEquiv_apply (.powers (a i))
      (f i) (tilde.toOpen M (U i)).hom x).symm.trans (congrArg (e i) (hx i)))

set_option backward.isDefEq.respectTransparency false in
/-- Recovery is independent of the overlap refinement and of the localized
representatives used to construct it: any two results with the same values on
the original principal cover coincide. No comparison of refinement indices or
choice of a third refinement is required. -/
theorem recovery_eq_of_isLocalized_cover
    {ι : Type u} (a : ι → R) (ha : Ideal.span (Set.range a) = ⊤)
    (N : ι → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule.Away (a i) (f i)]
    (x y : M) (h : ∀ i, f i x = f i y) : x = y := by
  let F := modulesSpecToSheaf.obj (tilde M)
  let U : ι → (Spec R).Opens := fun i ↦ PrimeSpectrum.basicOpen (a i)
  let E := (asIso (tilde.toOpen M ⊤)).toLinearEquiv
  apply E.injective
  apply F.eq_of_locally_eq' U ⊤ (fun i ↦ homOfLE le_top)
    (by rw [show iSup U = ⊤ from PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr ha])
  intro i
  have hx := congrArg (fun q ↦ q x) (tilde.toOpen_res M ⊤ (U i) (homOfLE le_top))
  have hy := congrArg (fun q ↦ q y) (tilde.toOpen_res M ⊤ (U i) (homOfLE le_top))
  exact hx.trans ((IsLocalizedModule.linearEquiv_apply (.powers (a i))
    (f i) (tilde.toOpen M (U i)).hom x).symm.trans
      ((congrArg (IsLocalizedModule.linearEquiv (.powers (a i)) (f i)
        (tilde.toOpen M (U i)).hom) (h i)).trans
          ((IsLocalizedModule.linearEquiv_apply (.powers (a i))
            (f i) (tilde.toOpen M (U i)).hom y).trans hy.symm)))

end LocalizedModule.Away
