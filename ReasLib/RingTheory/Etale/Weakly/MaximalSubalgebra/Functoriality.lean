module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Pi
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import ReasLib.RingTheory.Etale.Weakly.Field.Consequences
public import ReasLib.RingTheory.Etale.Weakly.MaximalSubalgebra
import Mathlib.Algebra.Algebra.Subalgebra.Directed
import Mathlib.Algebra.Category.Ring.FinitePresentation
import ReasLib.RingTheory.AbsolutelyFlat
import ReasLib.RingTheory.Etale.Weakly.Operations
import ReasLib.RingTheory.RingHom.QuotientLift.LocallyNilpotent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of the maximal weakly etale subalgebra

Over a field, the maximal weakly etale subalgebra is functorial, preserves filtered colimits,
ignores nilpotents, and commutes with finite products.

@stack 0CKT
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w x

namespace Subalgebra.maximalWeaklyEtale

variable {K : Type u} [Field K]
variable {A' : Type v} [CommRing A'] [Algebra K A']
variable {A : Type w} [CommRing A] [Algebra K A]

-- These auxiliary arguments allow the base field and its algebras to have independent universes.
private theorem weaklyEtale_of_surjective
    {B : Type v} [CommRing B] [Algebra K B]
    {C : Type w} [CommRing C] [Algebra K C]
    (hB : Algebra.WeaklyEtale K B) (f : B →ₐ[K] C) (hf : Function.Surjective f) :
    Algebra.WeaklyEtale K C := by
  letI : Algebra.WeaklyEtale K B := hB
  letI : Algebra B C := f.toRingHom.toAlgebra
  letI : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq (fun k ↦ (f.commutes k).symm)
  letI : Module.Flat B C :=
    Module.Flat.of_flat_base_and_flat_tensorSquareMultiplication
      (Algebra.WeaklyEtale.tensorSquare_flat hB) (Module.Flat.of_free : Module.Flat K C)
  letI : Algebra.WeaklyEtale B C :=
    { flat_lmul' := RingHom.Flat.of_bijective
        (LinearMap.mul'_bijective_of_surjective B C hf) }
  exact Algebra.WeaklyEtale.trans K B C

private theorem exists_sq_mul_of_etale
    {B : Type v} [CommRing B] [Algebra K B] (hB : Algebra.Etale K B) (b : B) :
    ∃ c : B, b = b ^ 2 * c := by
  classical
  obtain ⟨I, _, L, _, _, e, _⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K B).mp hB
  refine ⟨e.symm (fun i ↦ (e b i)⁻¹), e.injective ?_⟩
  ext i
  by_cases hi : e b i = 0 <;> simp [hi, pow_two, mul_assoc]

private theorem isReduced_of_weaklyEtale
    {B : Type v} [CommRing B] [Algebra K B] (hB : Algebra.WeaklyEtale K B) :
    IsReduced B := by
  refine ⟨fun b hb ↦ ?_⟩
  let S := Algebra.adjoin K ({b} : Set B)
  have hS : S.FG := ⟨{b}, by simp [S]⟩
  let b' : S := ⟨b, Algebra.subset_adjoin (by simp)⟩
  have hb' : IsNilpotent b' := (IsNilpotent.map_iff (f := S.val) Subtype.val_injective).mp hb
  obtain ⟨I, _, L, _, _, e, _⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K S).mp
    (Algebra.WeaklyEtale.etale_of_fg_subalgebra hB S hS)
  have hbzero : b' = 0 := e.injective (by simpa using (hb'.map e.toRingHom).eq_zero)
  exact congrArg (fun x : S ↦ (x : B)) hbzero

private theorem weaklyEtale_subalgebra
    {B : Type v} [CommRing B] [Algebra K B]
    (hB : Algebra.WeaklyEtale K B) (S : Subalgebra K B) : Algebra.WeaklyEtale K S := by
  letI : IsAbsolutelyFlatRing S := by
    refine ⟨fun a ↦ ?_⟩
    let T := Algebra.adjoin K ({(a : B)} : Set B)
    have hT : T.FG := ⟨{(a : B)}, by simp [T]⟩
    have hTS : T ≤ S := Algebra.adjoin_le (by simpa using a.property)
    obtain ⟨c, hc⟩ := exists_sq_mul_of_etale
      (Algebra.WeaklyEtale.etale_of_fg_subalgebra hB T hT)
      (⟨a, Algebra.subset_adjoin (by simp)⟩ : T)
    refine ⟨⟨c, hTS c.property⟩, Subtype.ext ?_⟩
    exact congrArg (fun x : T ↦ (x : B)) hc
  letI : Algebra.IsIntegral K B := by
    refine ⟨fun b ↦ ?_⟩
    let T := Algebra.adjoin K ({b} : Set B)
    have hT : T.FG := ⟨{b}, by simp [T]⟩
    letI : Algebra.Etale K T := Algebra.WeaklyEtale.etale_of_fg_subalgebra hB T hT
    letI : Module.Finite K T := Algebra.FormallyUnramified.finite_of_free K T
    exact (_root_.IsIntegral.of_finite K
      (⟨b, Algebra.subset_adjoin (by simp)⟩ : T)).map T.val
  letI : Algebra.IsIntegral S B :=
    ⟨fun b ↦ (Algebra.IsIntegral.isIntegral (R := K) b).tower_top⟩
  letI : Module.FaithfullyFlat S B := by
    apply Module.FaithfullyFlat.of_comap_surjective
    intro p
    letI : p.asIdeal.IsPrime := p.isPrime
    obtain ⟨q, _, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal
      (⊥ : Ideal B) (by simp [← RingHom.ker_eq_comap_bot])
    exact ⟨⟨q, hq⟩, PrimeSpectrum.ext hqp⟩
  exact Algebra.WeaklyEtale.of_faithfullyFlat
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance) hB

/-- The image of the maximal weakly etale subalgebra under an algebra map lies in the maximal
weakly etale subalgebra of the target. -/
@[stacks 0CKT "(1), image containment"]
theorem map_le (f : A' →ₐ[K] A) :
    (Subalgebra.maximalWeaklyEtale K A').map f ≤ Subalgebra.maximalWeaklyEtale K A := by
  rw [← Subalgebra.range_comp_val]
  apply le K A
  exact weaklyEtale_of_surjective (weaklyEtale K A') _
    (AlgHom.rangeRestrict_surjective (f.comp (Subalgebra.maximalWeaklyEtale K A').val))

/-- An element of the source maximal weakly etale subalgebra maps into the target one. -/
@[stacks 0CKT "(1), elementwise image containment"]
theorem map_mem (f : A' →ₐ[K] A) (a : Subalgebra.maximalWeaklyEtale K A') :
    f a ∈ Subalgebra.maximalWeaklyEtale K A := by
  exact map_le f (Subalgebra.mem_map.mpr ⟨a, a.property, rfl⟩)

/-- Lemma 15.106.3 (1), Stacks `0CKT`: the algebra map induced on maximal weakly etale
subalgebras. -/
@[stacks 0CKT "(1), induced algebra map"]
def map (f : A' →ₐ[K] A) :
    Subalgebra.maximalWeaklyEtale K A' →ₐ[K] Subalgebra.maximalWeaklyEtale K A :=
  (f.comp (Subalgebra.maximalWeaklyEtale K A').val).codRestrict
    (Subalgebra.maximalWeaklyEtale K A) (map_mem f)

/-- The induced map agrees with the ambient algebra map on elements. -/
@[stacks 0CKT "(1), induced map on elements"]
theorem map_apply (f : A' →ₐ[K] A) (a : Subalgebra.maximalWeaklyEtale K A') :
    (map f a : A) = f a := rfl

section Functor

variable {X Y Z : CommAlgCat.{v} K}

/-- The induced map respects identity morphisms. -/
theorem map_id (X : CommAlgCat.{v} K) :
    CommAlgCat.ofHom (map (AlgHom.id K X)) =
      𝟙 (CommAlgCat.of K (Subalgebra.maximalWeaklyEtale K X)) := by
  apply CommAlgCat.hom_ext
  ext a
  rfl

/-- The induced map respects composition. -/
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    CommAlgCat.ofHom (map (f ≫ g).hom) =
      CommAlgCat.ofHom (map f.hom) ≫ CommAlgCat.ofHom (map g.hom) := by
  apply CommAlgCat.hom_ext
  ext a
  rfl

/-- The maximal weakly etale subalgebra construction as an endofunctor on commutative
`K`-algebras. -/
@[stacks 0CKT "(1), maximal weakly etale subalgebra functor"]
def functor (K : Type u) [Field K] : CommAlgCat.{v} K ⥤ CommAlgCat.{v} K where
  obj X := CommAlgCat.of K (Subalgebra.maximalWeaklyEtale K X)
  map f := CommAlgCat.ofHom (map f.hom)
  map_id X := map_id X
  map_comp f g := map_comp f g

end Functor

/-- Lemma 15.106.3 (2), Stacks `0CKT`: for an injective algebra map, the source maximal weakly
etale subalgebra is the comap of the target one. -/
@[stacks 0CKT "(2), intersection with a subalgebra"]
theorem comap_of_injective (f : A' →ₐ[K] A) (hf : Function.Injective f) :
    Subalgebra.maximalWeaklyEtale K A' =
      (Subalgebra.maximalWeaklyEtale K A).comap f := by
  apply le_antisymm
  · intro a ha
    exact map_mem f ⟨a, ha⟩
  · apply le K A'
    let S := (Subalgebra.maximalWeaklyEtale K A).comap f
    let g : S →ₐ[K] Subalgebra.maximalWeaklyEtale K A :=
      (f.comp S.val).codRestrict _ (fun a ↦ a.property)
    have hg : Function.Injective g := by
      intro a b hab
      exact Subtype.ext (hf (congrArg Subtype.val hab))
    let e := AlgEquiv.ofInjective g hg
    exact weaklyEtale_of_surjective
      (weaklyEtale_subalgebra (weaklyEtale K A) g.range) e.symm.toAlgHom e.symm.surjective

-- Work with actual cocones, so the base field need not lie in the algebra universe.
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private noncomputable def forgetRingIsColimit
    {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{v} K) (c : Cocone F) (hc : IsColimit c) :
    IsColimit ((forget₂ (CommAlgCat.{v} K) CommRingCat).mapCocone c) := by
  classical
  let j₀ : J := IsFiltered.nonempty.some
  let U := forget₂ (CommAlgCat.{v} K) CommRingCat
  let lift (s : Cocone (F ⋙ U)) : Cocone F := by
    let a : K →+* s.pt := (s.ι.app j₀).hom.comp (algebraMap K (F.obj j₀))
    have ha (j : J) : (s.ι.app j).hom.comp (algebraMap K (F.obj j)) = a := by
      have hw {i j : J} (f : i ⟶ j) :
          (s.ι.app i).hom.comp (algebraMap K (F.obj i)) =
            (s.ι.app j).hom.comp (algebraMap K (F.obj j)) := by
        ext k
        have h := congrArg (fun f ↦ f (algebraMap K (F.obj i) k)) (s.w f)
        change (s.ι.app j) ((F.map f).hom (algebraMap K (F.obj i) k)) = _ at h
        rw [(F.map f).hom.commutes] at h
        exact h.symm
      exact (hw (IsFiltered.leftToMax j j₀)).trans
        (hw (IsFiltered.rightToMax j j₀)).symm
    letI : Algebra K s.pt := a.toAlgebra
    exact
      { pt := CommAlgCat.of K s.pt
        ι :=
          { app := fun j ↦ CommAlgCat.ofHom
              { __ := (s.ι.app j).hom
                commutes' := fun k ↦ congrArg (fun f : K →+* s.pt ↦ f k) (ha j) }
            naturality := fun i j f ↦ by
              ext x
              exact congrArg (fun f ↦ f x) (s.w f) } }
  refine
    { desc := fun s ↦ by
        letI : Algebra K s.pt :=
          ((s.ι.app j₀).hom.comp (algebraMap K (F.obj j₀))).toAlgebra
        exact CommRingCat.ofHom (hc.desc (lift s)).hom.toRingHom
      fac := ?_
      uniq := ?_ }
  · intro s j
    ext x
    exact congrArg (fun f ↦ f x) (hc.fac (lift s) j)
  · intro s m hm
    letI : Algebra K s.pt :=
      ((s.ι.app j₀).hom.comp (algebraMap K (F.obj j₀))).toAlgebra
    let mR : c.pt →+* s.pt := m.hom
    let m' : c.pt ⟶ (lift s).pt := CommAlgCat.ofHom
      { __ := mR
        commutes' := fun k ↦ by
          change mR (algebraMap K c.pt k) =
            (s.ι.app j₀) (algebraMap K (F.obj j₀) k)
          have h := congrArg (fun f ↦ f (algebraMap K (F.obj j₀) k)) (hm j₀)
          change mR ((c.ι.app j₀).hom (algebraMap K (F.obj j₀) k)) =
            (s.ι.app j₀) (algebraMap K (F.obj j₀) k) at h
          rw [(c.ι.app j₀).hom.commutes] at h
          exact h }
    have h := hc.uniq (lift s) m' (fun j ↦ by
      ext x
      exact congrArg (fun f ↦ f x) (hm j))
    ext x
    exact congrArg (fun f ↦ f x) h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private noncomputable def isColimitOfUnderlying
    {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{v} K) (c : Cocone F)
    (hc : IsColimit ((forget (CommAlgCat.{v} K)).mapCocone c)) : IsColimit c := by
  classical
  let U := forget₂ (CommAlgCat.{v} K) CommRingCat
  letI : ReflectsColimit (F ⋙ U) (forget CommRingCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  let hR : IsColimit (U.mapCocone c) := isColimitOfReflects (forget CommRingCat) hc
  let j₀ : J := IsFiltered.nonempty.some
  let desc (s : Cocone F) : c.pt →ₐ[K] s.pt := by
    let d : c.pt →+* s.pt := (hR.desc (U.mapCocone s)).hom
    refine { __ := d, commutes' := ?_ }
    intro k
    have h := congrArg (fun f ↦ f (algebraMap K (F.obj j₀) k))
      (hR.fac (U.mapCocone s) j₀)
    change d ((c.ι.app j₀).hom (algebraMap K (F.obj j₀) k)) =
      (s.ι.app j₀).hom (algebraMap K (F.obj j₀) k) at h
    rw [(c.ι.app j₀).hom.commutes] at h
    exact h.trans ((s.ι.app j₀).hom.commutes k)
  apply IsColimit.ofFaithful U hR (fun s ↦ CommAlgCat.ofHom (desc s))
  intro s
  rfl

-- Finite presentation descends maps even when K and the diagram have different universes.
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_stage_of_finitePresentation
    {J : Type v} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{v} K) (c : Cocone F)
    (hc : IsColimit ((forget (CommAlgCat.{v} K)).mapCocone c))
    (S : Type v) [CommRing S] [Algebra K S] [Algebra.FinitePresentation K S]
    (g : S →ₐ[K] c.pt) :
    ∃ (j : J) (f : S →ₐ[K] F.obj j), (c.ι.app j).hom.comp f = g := by
  let L : CommAlgCat.{v} K ⥤ CommAlgCat.{max u v} K := CommAlgCat.uliftFunctor K
  let U := forget₂ (CommAlgCat.{max u v} K) CommRingCat
  let D := (F ⋙ L) ⋙ U
  let d := U.mapCocone (L.mapCocone c)
  have hd : IsColimit ((forget CommRingCat).mapCocone d) := by
    apply Types.FilteredColimit.isColimitOf
    · intro x
      obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc x.down
      exact ⟨j, ULift.up y, congrArg ULift.up hy.symm⟩
    · intro i j x y h
      obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).mp
        (congrArg ULift.down h)
      exact ⟨k, f, g, congrArg ULift.up hfg⟩
  letI : PreservesFilteredColimitsOfSize.{v, v} (forget CommRingCat.{max u v}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max u v, max u v, v, v} _
  letI : HasColimit D := ⟨_, CommRingCat.FilteredColimits.colimitCoconeIsColimit D⟩
  letI : ReflectsColimit D (forget CommRingCat) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  let hdR : IsColimit d := isColimitOfReflects (forget CommRingCat) hd
  let R := CommRingCat.of (ULift.{v} K)
  let T := CommRingCat.of (ULift.{u} S)
  let a : (Functor.const J).obj R ⟶ D :=
    { app := fun j ↦ CommRingCat.ofHom (algebraMap K (F.obj j)).ulift
      naturality := fun i j f ↦ by
        ext k
        exact congrArg ULift.up ((F.map f).hom.commutes k.down).symm }
  let f : R ⟶ T := CommRingCat.ofHom (algebraMap K S).ulift
  have hf : f.hom.FinitePresentation :=
    (RingHom.FinitePresentation.of_bijective ULift.ringEquiv.symm.bijective).comp
      ((RingHom.finitePresentation_algebraMap.mpr inferInstance).comp
        (RingHom.FinitePresentation.of_bijective ULift.ringEquiv.bijective))
  obtain ⟨j, φ, hφ, hg⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    R D a f d hdR hf (CommRingCat.ofHom g.toRingHom.ulift) (fun j ↦ by
      ext k
      change ULift.up (g (algebraMap K S k.down)) =
        ULift.up ((c.ι.app j).hom (algebraMap K (F.obj j) k.down))
      rw [g.commutes, (c.ι.app j).hom.commutes]
      rfl)
  let φ' : S →ₐ[K] F.obj j :=
    { __ := ULift.ringEquiv.toRingHom.comp
        (φ.hom.comp ULift.ringEquiv.symm.toRingHom)
      commutes' := fun k ↦ by
        have h := congrArg ULift.down
          (congrArg (fun f : R ⟶ D.obj j ↦ f (ULift.up k)) hφ)
        exact h }
  refine ⟨j, φ', ?_⟩
  ext s
  exact (congrArg ULift.down
    (congrArg (fun f : T ⟶ d.pt ↦ f (ULift.up s)) hg)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Lemma 15.106.3 (3), Stacks `0CKT`: the maximal weakly etale subalgebra functor preserves
filtered colimits. -/
@[stacks 0CKT "(3), filtered colimits"]
theorem preservesFilteredColimits (K : Type u) [Field K] :
    PreservesFilteredColimits (functor K) := by
  constructor
  intro J _ _
  constructor
  intro F
  constructor
  intro c hc
  let U := forget (CommAlgCat K)
  have hcU : IsColimit (U.mapCocone c) :=
    isColimitOfPreserves (forget CommRingCat) (forgetRingIsColimit F c hc)
  apply Nonempty.intro
  apply isColimitOfUnderlying (F ⋙ functor K) ((functor K).mapCocone c)
  apply Types.FilteredColimit.isColimitOf
  · intro a
    change Subalgebra.maximalWeaklyEtale K c.pt at a
    let B := Subalgebra.maximalWeaklyEtale K c.pt
    let S := Algebra.adjoin K ({a} : Set B)
    have hS : S.FG := ⟨{a}, by simp [S]⟩
    letI : Algebra.Etale K S :=
      Algebra.WeaklyEtale.etale_of_fg_subalgebra (weaklyEtale K c.pt) S hS
    obtain ⟨j, f, hf⟩ := exists_stage_of_finitePresentation F c hcU S (B.val.comp S.val)
    let s : S := ⟨a, Algebra.subset_adjoin (by simp)⟩
    have hmem : f s ∈ Subalgebra.maximalWeaklyEtale K (F.obj j) :=
      le K _ f.range (weaklyEtale_of_surjective
        (inferInstance : Algebra.WeaklyEtale K S) f.rangeRestrict f.rangeRestrict_surjective)
        (f.mem_range_self s)
    refine ⟨j, ⟨f s, hmem⟩, Subtype.ext ?_⟩
    exact (AlgHom.congr_fun hf s).symm
  · intro i j a b hab
    obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hcU).mp
      (congrArg Subtype.val hab)
    exact ⟨k, f, g, Subtype.ext hfg⟩

/-- Directed-union specialization of preservation of filtered colimits. -/
@[stacks 0CKT "(3), directed unions"]
theorem eq_sSup_of_directed
    {ι : Type x} (S : ι → Subalgebra K A)
    (hS : Directed (· ≤ ·) S) (hA : sSup (Set.range S) = ⊤) :
    Subalgebra.maximalWeaklyEtale K A =
      sSup (Set.range fun i ↦
        (Subalgebra.maximalWeaklyEtale K (S i)).map (S i).val) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    letI := hι
    have hempty (T : ι → Subalgebra K A) : sSup (Set.range T) = ⊥ := by
      apply le_antisymm
      · apply sSup_le
        rintro _ ⟨i, _⟩
        exact isEmptyElim i
      · exact bot_le
    have hbot : (⊥ : Subalgebra K A) = ⊤ := (hempty S).symm.trans hA
    have hmax : Subalgebra.maximalWeaklyEtale K A = ⊥ := by
      apply le_antisymm
      · rw [hbot]
        exact le_top
      · exact bot_le
    rw [hempty]
    exact hmax
  | inr hι =>
    letI := hι
    apply le_antisymm
    · intro a ha
      have ha' : a ∈ iSup S := by
        rw [← sSup_range, hA]
        trivial
      obtain ⟨i, hi⟩ : ∃ i, a ∈ S i := by
        simpa only [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hS,
          Set.mem_iUnion] using ha'
      have hiMax : (⟨a, hi⟩ : S i) ∈ Subalgebra.maximalWeaklyEtale K (S i) := by
        rw [comap_of_injective (S i).val Subtype.val_injective]
        exact ha
      have hle : (Subalgebra.maximalWeaklyEtale K (S i)).map (S i).val ≤
          sSup (Set.range fun j ↦
            (Subalgebra.maximalWeaklyEtale K (S j)).map (S j).val) :=
        le_sSup (Set.mem_range_self i)
      exact hle (Subalgebra.mem_map.mpr ⟨⟨a, hi⟩, hiMax, rfl⟩)
    · apply sSup_le
      rintro _ ⟨i, rfl⟩
      exact map_le (S i).val

/-- The canonical map to the maximal weakly etale subalgebra of the reduction. -/
@[stacks 0CKT "(4), reduction map"]
def reductionMap (K : Type u) [Field K] (A : Type w) [CommRing A] [Algebra K A] :
    Subalgebra.maximalWeaklyEtale K A →ₐ[K]
      Subalgebra.maximalWeaklyEtale K (A ⧸ nilradical A) :=
  map (Ideal.Quotient.mkₐ K (nilradical A))

/-- Lemma 15.106.3 (4), Stacks `0CKT`: the reduction map is bijective. -/
@[stacks 0CKT "(4), invariance under reduction"]
theorem reductionMap_bijective : Function.Bijective (reductionMap K A) := by
  letI : IsReduced (Subalgebra.maximalWeaklyEtale K A) :=
    isReduced_of_weaklyEtale (weaklyEtale K A)
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    apply IsNilpotent.eq_zero
    apply (IsNilpotent.map_iff
      (f := (Subalgebra.maximalWeaklyEtale K A).val) Subtype.val_injective).mp
    apply mem_nilradical.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (reductionMap K A a : A ⧸ nilradical A) -
      (reductionMap K A b : A ⧸ nilradical A) = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val hab)
  · intro a
    let B := Subalgebra.maximalWeaklyEtale K (A ⧸ nilradical A)
    let S := Algebra.adjoin K ({a} : Set B)
    have hS : S.FG := ⟨{a}, by simp [S]⟩
    letI : Algebra.Etale K S :=
      Algebra.WeaklyEtale.etale_of_fg_subalgebra (weaklyEtale K (A ⧸ nilradical A)) S hS
    obtain ⟨g, hg⟩ := Algebra.Smooth.exists_lift_of_quotient_by_isLocallyNilpotent
      (nilradical A) le_rfl (B.val.comp S.val)
    have hgmem : g.range ≤ Subalgebra.maximalWeaklyEtale K A :=
      le K A g.range (weaklyEtale_of_surjective
        (inferInstance : Algebra.WeaklyEtale K S) g.rangeRestrict g.rangeRestrict_surjective)
    let s : S := ⟨a, Algebra.subset_adjoin (by simp)⟩
    refine ⟨⟨g s, hgmem (g.mem_range_self s)⟩, Subtype.ext ?_⟩
    exact AlgHom.congr_fun hg s

/-- Lemma 15.106.3 (5), Stacks `0CKT`: maximal weakly etale subalgebras commute with finite
products. -/
@[stacks 0CKT "(5), finite products"]
theorem pi {ι : Type x} [Finite ι] (R : ι → Type v)
    [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] :
    Subalgebra.maximalWeaklyEtale K ((i : ι) → R i) =
      Subalgebra.pi Set.univ (fun i ↦ Subalgebra.maximalWeaklyEtale K (R i)) := by
  classical
  apply le_antisymm
  · intro a ha
    intro i _
    exact map_mem (Pi.evalAlgHom K R i) ⟨a, ha⟩
  · intro a ha
    let B i := Subalgebra.maximalWeaklyEtale K (R i)
    let b (i : ι) : B i := ⟨a i, ha i (Set.mem_univ i)⟩
    let S i := Algebra.adjoin K ({b i} : Set (B i))
    have hS (i : ι) : (S i).FG := ⟨{b i}, by simp [S]⟩
    letI (i : ι) : Algebra.Etale K (S i) :=
      Algebra.WeaklyEtale.etale_of_fg_subalgebra (weaklyEtale K (R i)) (S i) (hS i)
    let g : (∀ i, S i) →ₐ[K] ∀ i, R i :=
      AlgHom.pi (fun i ↦ ((B i).val.comp (S i).val).comp (Pi.evalAlgHom K (fun i ↦ S i) i))
    have hg : g.range ≤ Subalgebra.maximalWeaklyEtale K (∀ i, R i) :=
      le K _ g.range (weaklyEtale_of_surjective
        (inferInstance : Algebra.WeaklyEtale K (∀ i, S i)) g.rangeRestrict g.rangeRestrict_surjective)
    exact hg ((AlgHom.mem_range g).mpr ⟨fun i ↦ ⟨b i, Algebra.subset_adjoin (by simp)⟩, rfl⟩)

/-- Lemma 15.106.3 (6), Stacks `0CKT`: if the ambient algebra has only trivial idempotents, its
maximal weakly etale subalgebra is a field. -/
@[stacks 0CKT "(6), field criterion"]
theorem isField_of_idempotents [Nontrivial A]
    (hA : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) :
    IsField (Subalgebra.maximalWeaklyEtale K A) := by
  classical
  let B := Subalgebra.maximalWeaklyEtale K A
  have hid : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e he
    rcases hA e (congrArg Subtype.val he) with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr (Subtype.ext he)
  refine ⟨exists_pair_ne B, mul_comm, fun {b} hb ↦ ?_⟩
  let S := Algebra.adjoin K ({b} : Set B)
  have hS : S.FG := ⟨{b}, by simp [S]⟩
  let a : S := ⟨b, Algebra.subset_adjoin (by simp)⟩
  obtain ⟨c, hac⟩ := exists_sq_mul_of_etale
    (Algebra.WeaklyEtale.etale_of_fg_subalgebra (weaklyEtale K A) S hS) a
  have hbc : b = b ^ 2 * (c : B) := congrArg (fun x : S ↦ (x : B)) hac
  have he : IsIdempotentElem (b * (c : B)) := by
    change (b * (c : B)) * (b * (c : B)) = b * (c : B)
    calc
      (b * (c : B)) * (b * (c : B)) = (b ^ 2 * (c : B)) * (c : B) := by ring
      _ = b * (c : B) := by rw [← hbc]
  rcases hid _ he with he | he
  · exfalso
    apply hb
    calc
      b = b ^ 2 * (c : B) := hbc
      _ = b * (b * (c : B)) := by ring
      _ = 0 := by rw [he, mul_zero]
  · exact ⟨c, he⟩

/-- Lemma 15.106.3 (7), Stacks `0CKT`: under the same idempotent hypothesis, the maximal weakly
etale subalgebra is separable over the base field. -/
@[stacks 0CKT "(7), separability"]
theorem isSeparable_of_idempotents [Nontrivial A]
    (hA : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Algebra.IsSeparable K (Subalgebra.maximalWeaklyEtale K A) := by
  let B := Subalgebra.maximalWeaklyEtale K A
  letI := (isField_of_idempotents (K := K) hA).toField
  refine ⟨fun b ↦ ?_⟩
  let S := Algebra.adjoin K ({b} : Set B)
  have hS : S.FG := ⟨{b}, by simp [S]⟩
  letI : Algebra.Etale K S :=
    Algebra.WeaklyEtale.etale_of_fg_subalgebra (weaklyEtale K A) S hS
  letI : Module.Finite K S := Algebra.FormallyUnramified.finite_of_free K S
  letI := fieldOfFiniteDimensional K S
  letI : Algebra.IsSeparable K S := Algebra.FormallyUnramified.isSeparable K S
  exact (Algebra.IsSeparable.isSeparable K
    (⟨b, Algebra.subset_adjoin (by simp)⟩ : S)).map S.val Subtype.val_injective

/-- The separability conclusion implies algebraicity of the maximal weakly etale subalgebra. -/
@[stacks 0CKT "(7), algebraicity"]
theorem isAlgebraic_of_idempotents [Nontrivial A]
    (hA : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Algebra.IsAlgebraic K (Subalgebra.maximalWeaklyEtale K A) := by
  letI := isSeparable_of_idempotents (K := K) hA
  infer_instance

end Subalgebra.maximalWeaklyEtale
