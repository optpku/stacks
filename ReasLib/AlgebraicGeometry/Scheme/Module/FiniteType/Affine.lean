module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.LocalGeneration
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.Finiteness

/-!
# Finite-type modules on affine opens

This module relates finite type of a quasicoherent module sheaf to finite generation of its
sections on affine open subschemes.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Restriction of a finite-type module sheaf along an open immersion is of finite type. -/
instance restrict_obj_isFiniteType_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) [M.IsFiniteType] :
    ((restrictFunctor f).obj M).IsFiniteType := by
  let g := RingedSpace.opensRingedSiteHom f.toLRSHom.toShHom
  -- Local instance justification (proof-local temporary data): finality supplies the finite-type pullback instance used only to compare restriction with pullback.
  letI : g.base.Final := CategoryTheory.final_of_representablyFlat g.base
  have h : ((pullback f).obj M).IsFiniteType := by
    change ((SheafOfModules.pullback g.structureSheafMap).obj M).IsFiniteType
    infer_instance
  -- Local instance justification (proof-local temporary data): transport the proved pullback property across the canonical restriction-pullback isomorphism.
  letI : ((pullback f).obj M).IsFiniteType := h
  exact SheafOfModules.isFiniteType_of_iso
    ((restrictFunctorIsoPullback f).app M).symm

/-- The sections of a finite-type quasicoherent module sheaf on an affine open form a finite
module over the ring of functions on that open. -/
instance affineOpen_sections_finite_of_isFiniteType {X : Scheme.{u}} (M : X.Modules)
    [M.IsFiniteType] [M.IsQuasicoherent] (U : X.affineOpens) :
    Module.Finite Γ(X, U) Γ(M, U.1) := by
  let N := (restrictFunctor U.2.fromSpec).obj M
  -- Local instance justification (proof-local temporary data): quasicoherence of the restricted module is needed only for the affine tilde comparison below.
  letI : N.IsQuasicoherent := inferInstance
  have hN : N.IsFiniteType := inferInstance
  -- Local instance justification (proof-local temporary data): install the restriction fact to invoke the affine tilde finite-type equivalence.
  letI : N.IsFiniteType := hN
  have hfinite :
      Module.Finite Γ(X, U) ((moduleSpecΓFunctor (R := Γ(X, U))).obj N) := by
    let hIso : IsIso (fromTildeΓ (R := Γ(X, U)) N) := inferInstance
    let e : tilde ((moduleSpecΓFunctor (R := Γ(X, U))).obj N) ≅ N :=
      @asIso _ _ _ _ (fromTildeΓ (R := Γ(X, U)) N) hIso
    have hTilde :
        (tilde ((moduleSpecΓFunctor (R := Γ(X, U))).obj N)).IsFiniteType :=
      SheafOfModules.isFiniteType_of_iso e.symm
    exact (tilde_isFiniteType_iff_module_finite _).mp hTilde
  exact (Module.Finite.equiv_iff (affineOpenSectionsIso M U).toLinearEquiv).mp hfinite

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.Affine.FiniteSubmoduleExtension

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Localization commutes with inverse images of embedded submodules. -/
theorem localized₀_comap {N M' N' : Type*}
    [AddCommMonoid N] [Module R N] [AddCommMonoid M'] [Module R M']
    [AddCommMonoid N'] [Module R N'] (S : Submonoid R)
    (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    [IsLocalizedModule S f] [IsLocalizedModule S g]
    (a : M →ₗ[R] N) (P : Submodule R N) :
    (P.comap a).localized₀ S f =
      (P.localized₀ S g).comap (IsLocalizedModule.map S f g a) := by
  ext x
  constructor
  · rintro ⟨m, hm, s, rfl⟩
    exact ⟨a m, hm, s, (IsLocalizedModule.map_mk' S f g a m s).symm⟩
  · intro hx
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S f x
    obtain ⟨n, hn, t, ht⟩ := hx
    dsimp only [Function.uncurry] at ht ⊢
    rw [IsLocalizedModule.map_mk'] at ht
    obtain ⟨k, hk⟩ := (IsLocalizedModule.mk'_eq_mk'_iff _ _ _ _ _).mp ht
    refine ⟨(k * t) • m, ?_, k * t * s, ?_⟩
    · change a (((k : R) * (t : R)) • m) ∈ P
      rw [a.map_smul, mul_smul]
      change (k : R) • (t : R) • a m = (k : R) • (s : R) • n at hk
      rw [hk]
      exact P.smul_mem (k : R) (P.smul_mem (s : R) hn)
    · simp only [IsLocalizedModule.mk'_cancel_left]

/-- The image of a localized submodule under a normalized comparison map. -/
theorem map_localized₀ {M' M'' : Type*}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid M''] [Module R M'']
    (S : Submonoid R) (f : M →ₗ[R] M') (g : M →ₗ[R] M'')
    [IsLocalizedModule S f] [IsLocalizedModule S g] (P : Submodule R M) :
    (P.localized₀ S f).map (IsLocalizedModule.map S f g LinearMap.id) =
      P.localized₀ S g := by
  ext x
  constructor
  · rintro ⟨_, ⟨m, hm, s, rfl⟩, rfl⟩
    exact ⟨m, hm, s, (IsLocalizedModule.map_mk' S f g LinearMap.id m s).symm⟩
  · rintro ⟨m, hm, s, rfl⟩
    exact ⟨IsLocalizedModule.mk' f m s, ⟨m, hm, s, rfl⟩,
      IsLocalizedModule.map_mk' S f g LinearMap.id m s⟩

/-- Membership of a numerator in a localized submodule is detected by a power of the
element inverted. This includes zero divisors and the empty principal open. -/
theorem numerator_mem_localized_iff (r : R) (P : Submodule R M) (m : M) :
    LocalizedModule.mkLinearMap (.powers r) M m ∈ P.localized (.powers r) ↔
      ∃ n : ℕ, r ^ n • m ∈ P := by
  constructor
  · rintro ⟨x, hx, s, hs⟩
    have heq := (IsLocalizedModule.mk'_eq_iff).mp hs
    have heq' : LocalizedModule.mkLinearMap (.powers r) M x =
        LocalizedModule.mkLinearMap (.powers r) M ((s : R) • m) := by
      simpa only [LinearMap.map_smul, Submonoid.smul_def] using heq
    obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := .powers r) heq'
    rcases s with ⟨_, n, rfl⟩
    rcases t with ⟨_, k, rfl⟩
    refine ⟨k + n, ?_⟩
    simpa only [pow_add, mul_smul, Submonoid.smul_def] using
      ht ▸ P.smul_mem (r ^ k) hx
  · rintro ⟨n, hn⟩
    refine ⟨r ^ n • m, hn, ⟨r ^ n, n, rfl⟩, ?_⟩
    simpa only [Submonoid.smul_def] using
      IsLocalizedModule.mk'_cancel (LocalizedModule.mkLinearMap (.powers r) M)
        m (⟨r ^ n, n, rfl⟩ : Submonoid.powers r)

/-- The actual inverse image of a submodule on `D(r)` in the ambient module. -/
def contraction (r : R)
    (L : Submodule (Localization.Away r) (LocalizedModule.Away r M)) : Submodule R M :=
  (L.restrictScalars R).comap (LocalizedModule.mkLinearMap (.powers r) M)

@[simp] theorem mem_contraction (r : R)
    (L : Submodule (Localization.Away r) (LocalizedModule.Away r M)) (m : M) :
    m ∈ contraction r L ↔ LocalizedModule.mkLinearMap (.powers r) M m ∈ L := Iff.rfl

/-- Contraction followed by localization recovers the specified local submodule. -/
theorem contraction_localized (r : R)
    (L : Submodule (Localization.Away r) (LocalizedModule.Away r M)) :
    (contraction r L).localized (.powers r) = L :=
  (Submodule.localized'gi (Localization.Away r) (.powers r)
    (LocalizedModule.mkLinearMap (.powers r) M)).l_u_eq L

/-- The contraction is saturated for powers of the inverted element. -/
theorem pow_smul_mem_contraction_iff (r : R)
    (L : Submodule (Localization.Away r) (LocalizedModule.Away r M)) (n : ℕ) (m : M) :
    r ^ n • m ∈ contraction r L ↔ m ∈ contraction r L := by
  change LocalizedModule.mkLinearMap (.powers r) M (r ^ n • m) ∈ L ↔ _
  rw [LinearMap.map_smul, ← algebraMap_smul (Localization.Away r)]
  exact L.smul_mem_iff_of_isUnit
    (IsLocalization.map_units (Localization.Away r)
      (⟨r ^ n, n, rfl⟩ : Submonoid.powers r))

/-- A finite collection of elementwise denominator bounds has a common bound. -/
theorem exists_common_power {ι : Type*} (s : Finset ι) (r : R)
    (Q : ι → Submodule R M) (m : M)
    (h : ∀ i ∈ s, ∃ n : ℕ, r ^ n • m ∈ Q i) :
    ∃ n : ℕ, ∀ i ∈ s, r ^ n • m ∈ Q i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨k, hk⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨n + k, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa only [pow_add, mul_smul, smul_comm (r ^ n) (r ^ k)] using
        (Q j).smul_mem (r ^ k) hn
    · simpa only [pow_add, mul_smul] using (Q j).smul_mem (r ^ n) (hk j hj)

/-- A finite localized submodule has finitely many source numerators. The source
submodule is a span of a finite subset of `P`, not an arbitrarily chosen model. -/
theorem exists_fg_le_same_localization (S : Submonoid R) (P : Submodule R M)
    (hP : (P.localized S).FG) :
    ∃ Q : Submodule R M, Q ≤ P ∧ Q.FG ∧ Q.localized S = P.localized S := by
  have hspan : (Submodule.span (Localization S)
      (LocalizedModule.mkLinearMap S M '' (P : Set M))).FG := by
    simpa only [Submodule.localized, Submodule.localized'_eq_span] using hP
  obtain ⟨s, hs, heq⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.mp hspan
  have hex : ∃ t ⊆ LocalizedModule.mkLinearMap S M '' (P : Set M), t.Finite ∧
      Submodule.span (Localization S) t = P.localized S :=
    ⟨s, hs, s.finite_toSet, by
      rw [← heq, Submodule.localized, Submodule.localized'_eq_span]⟩
  obtain ⟨t, htP, ht, hteq⟩ := Set.exists_subset_image_finite_and.mp hex
  refine ⟨Submodule.span R t, Submodule.span_le.mpr htP,
    Submodule.fg_span ht, ?_⟩
  exact (Submodule.localized'_span (Localization S) S
    (LocalizedModule.mkLinearMap S M) t).trans hteq

/-- Finitely many finite localizations can be realized by the same finite source
submodule, still contained in the original source submodule. -/
theorem exists_fg_le_same_localizations {ι : Type*} (s : Finset ι)
    (r : ι → R) (N : Submodule R M)
    (hN : ∀ i ∈ s, (N.localized (.powers (r i))).FG) :
    ∃ P : Submodule R M, P ≤ N ∧ P.FG ∧
      ∀ i ∈ s, P.localized (.powers (r i)) = N.localized (.powers (r i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, bot_le, Submodule.fg_bot, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨P, hPN, hP, hPs⟩ := ih (fun j hj => hN j (Finset.mem_insert_of_mem hj))
    obtain ⟨Q, hQN, hQ, hQi⟩ :=
      exists_fg_le_same_localization (.powers (r i)) N (hN i (Finset.mem_insert_self _ _))
    refine ⟨P ⊔ Q, sup_le hPN hQN, hP.sup hQ, ?_⟩
    intro j hj
    let g := (Submodule.localized'gi (Localization.Away (r j)) (.powers (r j))
      (LocalizedModule.mkLinearMap (.powers (r j)) M)).gc.monotone_l
    apply le_antisymm (g (sup_le hPN hQN))
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hQi.ge.trans (g le_sup_right)
    · exact (hPs j hj).ge.trans (g le_sup_left)

variable {ι : Type*} (r : ι → R)
  (L : ∀ i, Submodule (Localization.Away (r i)) (LocalizedModule.Away (r i) M))

/-- Compatibility on `D(rᵢ rⱼ)`, expressed in one common ambient localization.
The contractions are canonical inverse images of the given local submodules. -/
def Compatible : Prop :=
  ∀ i j, (contraction (r i) (L i)).localized (.powers (r i * r j)) =
    (contraction (r j) (L j)).localized (.powers (r i * r j))

/-- Overlap compatibility clears the denominator of a source numerator on every
other member of the cover. Saturation removes the extra power of `rⱼ`. -/
theorem exists_power_mem_contraction (h : Compatible r L) (i j : ι) (m : M)
    (hm : m ∈ contraction (r i) (L i)) :
    ∃ n : ℕ, r i ^ n • m ∈ contraction (r j) (L j) := by
  have hm' := (numerator_mem_localized_iff (r i * r j)
    (contraction (r i) (L i)) m).mpr ⟨0, by simpa using hm⟩
  rw [h i j] at hm'
  obtain ⟨n, hn⟩ := (numerator_mem_localized_iff _ _ _).mp hm'
  refine ⟨n, (pow_smul_mem_contraction_iff (r j) (L j) n _).mp ?_⟩
  simpa only [mul_pow, mul_smul, smul_comm (r i ^ n) (r j ^ n)] using hn

/-- The intersection of all contractions already restricts to each prescribed
local submodule. Finiteness of the cover is used to clear all overlap denominators. -/
theorem iInf_contraction_localized [Finite ι] (h : Compatible r L) (i : ι) :
    (⨅ j, contraction (r j) (L j)).localized (.powers (r i)) = L i := by
  classical
  letI := Fintype.ofFinite ι
  let gi := Submodule.localized'gi (Localization.Away (r i)) (.powers (r i))
    (LocalizedModule.mkLinearMap (.powers (r i)) M)
  apply le_antisymm
  · exact (gi.gc _ _).mpr (iInf_le _ i)
  · rw [← contraction_localized (r i) (L i)]
    apply (gi.gc _ _).mpr
    intro m hm
    obtain ⟨n, hn⟩ := exists_common_power Finset.univ (r i)
      (fun j => contraction (r j) (L j)) m
      (fun j _ => exists_power_mem_contraction r L h i j m hm)
    exact (numerator_mem_localized_iff _ _ _).mpr
      ⟨n, (Submodule.mem_iInf _).mpr (fun j => hn j (Finset.mem_univ j))⟩

/-- The algebraic affine extension theorem for a finite principal-open cover.
No condition that the principal opens cover all of `Spec R` is imposed: their
union may be any quasi-compact open, including the empty open. -/
theorem exists_fg_submodule_of_compatible [Finite ι] (h : Compatible r L) (hfg : ∀ i, (L i).FG) :
    ∃ P : Submodule R M, P.FG ∧
      (∀ i, P ≤ contraction (r i) (L i)) ∧
      ∀ i, P.localized (.powers (r i)) = L i := by
  classical
  letI := Fintype.ofFinite ι
  let N := ⨅ i, contraction (r i) (L i)
  have hN i : N.localized (.powers (r i)) = L i := iInf_contraction_localized r L h i
  obtain ⟨P, hPN, hP, hloc⟩ := exists_fg_le_same_localizations Finset.univ r N
    (fun i _ => (hN i).symm ▸ hfg i)
  exact ⟨P, hP, fun i => hPN.trans (iInf_le _ i),
    fun i => (hloc i (Finset.mem_univ i)).trans (hN i)⟩

end AlgebraicGeometry.Scheme.Modules.Affine.FiniteSubmoduleExtension

namespace AlgebraicGeometry.Scheme.Modules

open Opposite

variable {X : Scheme.{u}} {E F : X.Modules}

/-- The actual image of a sheaf morphism on sections, inside the specified ambient
section module. This construction requires neither a choice of extension nor an
identification of the domain with an abstract module. -/
def sectionImage (φ : E ⟶ F) (V : X.Opens) : Submodule Γ(X, V) Γ(F, V) :=
  (φ.val.app (op V)).hom.range

@[simp] theorem mem_sectionImage (φ : E ⟶ F) (V : X.Opens) (x : Γ(F, V)) :
    x ∈ sectionImage φ V ↔ ∃ y : Γ(E, V), φ.app V y = x := Iff.rfl

/-- Finite generation of the source on an affine open gives finite generation
of its specified image. No finite type assumption on the ambient sheaf is needed. -/
theorem sectionImage_fg (φ : E ⟶ F) [E.IsFiniteType] [E.IsQuasicoherent]
    (V : X.affineOpens) : (sectionImage φ V.1).FG := by
  letI := affineOpen_sections_finite_of_isFiniteType E V
  let f : Γ(E, V.1) →ₗ[Γ(X, V)] Γ(F, V.1) := (φ.val.app (op V.1)).hom
  exact Submodule.fg_range f

/-- Restriction carries the section image into the section image. The witness
is the restriction of the original source section. -/
theorem restrict_mem_sectionImage (φ : E ⟶ F) {V W : X.Opens} (h : W ≤ V)
    {x : Γ(F, V)} (hx : x ∈ sectionImage φ V) :
    F.presheaf.map (homOfLE h).op x ∈ sectionImage φ W := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨E.presheaf.map (homOfLE h).op y, ?_⟩
  exact congrArg (fun f => f.hom y) (φ.mapPresheaf.naturality (homOfLE h).op)

/-- Taking the image after passing to the canonical affine chart agrees with
the image on sections. This exposes the ambient comparison, not just an
abstract isomorphism between the two image modules. -/
theorem affineOpenSectionsIso_mem_sectionImage (φ : E ⟶ F) (V : X.affineOpens)
    (x : (moduleSpecΓFunctor (R := Γ(X, V))).obj
      ((restrictFunctor V.2.fromSpec).obj F)) :
    (affineOpenSectionsIso F V).hom x ∈ sectionImage φ V.1 ↔
      x ∈ ((moduleSpecΓFunctor (R := Γ(X, V))).map
        ((restrictFunctor V.2.fromSpec).map φ)).hom.range := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(affineOpenSectionsIso E V).inv y, ?_⟩
    apply (affineOpenSectionsIso F V).toLinearEquiv.injective
    have hn := congrArg (fun f => f.hom ((affineOpenSectionsIso E V).inv y))
      (affineOpenSectionsIso_naturality φ V)
    change (affineOpenSectionsIso F V).hom
        (((moduleSpecΓFunctor (R := Γ(X, V))).map
          ((restrictFunctor V.2.fromSpec).map φ)).hom
            ((affineOpenSectionsIso E V).inv y)) =
      (φ.val.app (op V.1)).hom
        ((affineOpenSectionsIso E V).hom ((affineOpenSectionsIso E V).inv y)) at hn
    rw [Iso.inv_hom_id_apply] at hn
    exact hn.trans hy
  · rintro ⟨y, rfl⟩
    refine ⟨(affineOpenSectionsIso E V).hom y, ?_⟩
    exact (congrArg (fun f => f.hom y)
      (affineOpenSectionsIso_naturality φ V)).symm

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules.Affine.FiniteSubmoduleExtension
variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The equality of local submodules gives its specified, inclusion-compatible
linear equivalence, with no choice of an isomorphism. -/
def localInclusionEquiv (r : R) (P : Submodule R M)
    (L : Submodule (Localization.Away r) (LocalizedModule.Away r M))
    (h : P.localized (.powers r) = L) :
    P.localized (.powers r) ≃ₗ[Localization.Away r] L :=
  LinearEquiv.ofEq _ _ h

@[simp] theorem localInclusionEquiv_subtype (r : R) (P : Submodule R M)
    (L : Submodule (Localization.Away r) (LocalizedModule.Away r M))
    (h : P.localized (.powers r) = L) :
    L.subtype.comp (localInclusionEquiv r P L h).toLinearMap =
      (P.localized (.powers r)).subtype := by
  subst L
  rfl

/-- Agreement on `D(r)` implies agreement on each smaller principal open `D(rs)`.
This compares submodules inside the same ambient module, preserving inclusions. -/
theorem localized_mul_eq_of_localized_eq (r s : R) (P Q : Submodule R M)
    (h : P.localized (.powers r) = Q.localized (.powers r)) :
    P.localized (.powers (r * s)) = Q.localized (.powers (r * s)) := by
  suffices hle : ∀ P Q : Submodule R M,
      P.localized (.powers r) ≤ Q.localized (.powers r) →
      P.localized (.powers (r * s)) ≤ Q.localized (.powers (r * s)) from
    le_antisymm (hle P Q h.le) (hle Q P h.ge)
  intro P Q hPQ
  apply ((Submodule.localized'gi (Localization.Away (r * s)) (.powers (r * s))
    (LocalizedModule.mkLinearMap (.powers (r * s)) M)).gc _ _).mpr
  intro m hm
  have hm' := hPQ ((numerator_mem_localized_iff r P m).mpr ⟨0, by simpa using hm⟩)
  obtain ⟨n, hn⟩ := (numerator_mem_localized_iff r Q m).mp hm'
  apply (numerator_mem_localized_iff (r * s) Q m).mpr
  refine ⟨n, ?_⟩
  simpa only [mul_pow, mul_smul, smul_comm (r ^ n) (s ^ n)] using
    (Q.smul_mem (s ^ n) hn)

variable {ι : Type*} [Finite ι] (r : ι → R)
  (L : ∀ i, Submodule (Localization.Away (r i)) (LocalizedModule.Away (r i) M))

/-- The finite extension agrees with the input on every overlap as an actual
submodule of `M_(rᵢrⱼ)`, and its local equivalences commute with inclusion. -/
theorem exists_fg_submodule_with_overlap (h : Compatible r L) (hfg : ∀ i, (L i).FG) :
    ∃ P : Submodule R M, P.FG ∧
      (∀ i, P ≤ contraction (r i) (L i)) ∧
      (∀ i, ∃ e : P.localized (.powers (r i)) ≃ₗ[Localization.Away (r i)] L i,
        (L i).subtype.comp e.toLinearMap = (P.localized (.powers (r i))).subtype) ∧
      ∀ i j, P.localized (.powers (r i * r j)) =
        (contraction (r i) (L i)).localized (.powers (r i * r j)) := by
  obtain ⟨P, hP, hle, hloc⟩ := exists_fg_submodule_of_compatible r L h hfg
  refine ⟨P, hP, hle, ?_, ?_⟩
  · exact fun i => ⟨localInclusionEquiv (r i) P (L i) (hloc i),
      localInclusionEquiv_subtype (r i) P (L i) (hloc i)⟩
  · intro i j
    exact localized_mul_eq_of_localized_eq (r i) (r j) P _
      ((hloc i).trans (contraction_localized (r i) (L i)).symm)
/-- Localizing a single ambient submodule produces compatible principal-open data.
No cover or nonemptiness hypothesis is needed. -/
theorem compatible_localizations (N : Submodule R M) {κ : Type*} (a : κ → R) :
    Compatible a (fun i => N.localized (.powers (a i))) := by
  intro i j
  have hi := localized_mul_eq_of_localized_eq (a i) (a j)
    (contraction (a i) (N.localized (.powers (a i)))) N
    (contraction_localized (a i) (N.localized (.powers (a i))))
  have hj := localized_mul_eq_of_localized_eq (a j) (a i)
    (contraction (a j) (N.localized (.powers (a j)))) N
    (contraction_localized (a j) (N.localized (.powers (a j))))
  rw [mul_comm (a j) (a i)] at hj
  exact hi.trans hj.symm

end AlgebraicGeometry.Scheme.Modules.Affine.FiniteSubmoduleExtension

