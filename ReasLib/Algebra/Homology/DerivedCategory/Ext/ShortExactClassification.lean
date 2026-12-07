module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory

/-!
# Classification of short exact sequences by Ext¹

The Ext-group existence statement retains its enough-injectives API; a separate
derived-morphism statement needs only the derived category. Equality of extension classes
is characterized by an isomorphism inducing the identity on both ends without
that additional assumption. These are the degree-one statements of Stacks,
Derived Categories, Lemmas `yoneda-extension` and `ext-1`.

We keep `HasExt` explicit (including its universe) and introduce no global
instance. All choices of representatives are eliminated inside propositions.
-/

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe w v u

namespace CategoryTheory

open Category Limits Abelian Preadditive

namespace ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

section DerivedMorphisms

-- The derived-morphism API does not require a small Ext universe.
omit [HasExt.{w} C]

open DerivedCategory Pretriangulated

private theorem single_negative_hom_eq_zero [HasDerivedCategory C]
    {X Y : C} {n : ℤ}
    (f : (singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦n⟧)
    (hn : n < 0) : f = 0 := by
  have hY := TStructure.t.isGE_shift ((singleFunctor C 0).obj Y) 0 n (-n) (by lia)
  exact TStructure.t.zero_of_isLE_of_isGE f 0 (-n) (by lia) inferInstance hY

/-- A distinguished triangle between single objects gives a short exact sequence
in the original abelian category. -/
theorem shortExact_of_single_distinguished [HasDerivedCategory C]
    {A E B : C} (i : A ⟶ E) (p : E ⟶ B) (z : i ≫ p = 0)
    (δ : (singleFunctor C 0).obj B ⟶ ((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((singleFunctor C 0).map i) ((singleFunctor C 0).map p) δ ∈
      distTriang (DerivedCategory C)) : (ShortComplex.mk i p z).ShortExact := by
  have hk := Triangulated.AbelianSubcategory.isLimitKernelForkOfDistTriang
    (ι := singleFunctor C 0) (fun {_ _ _} f hn ↦ single_negative_hom_eq_zero f hn) i p δ hT
  have hc := Triangulated.AbelianSubcategory.isColimitCokernelCoforkOfDistTriang
    (ι := singleFunctor C 0) (fun {_ _ _} f hn ↦ single_negative_hom_eq_zero f hn) i p δ hT
  exact { exact := ShortComplex.exact_of_f_is_kernel _ hk
          mono_f := mono_of_isLimit_fork hk
          epi_g := epi_of_isColimit_cofork hc }

/-- The connecting morphism of a short exact sequence is determined by its
structure maps and the distinguished-triangle condition. -/
theorem singleδ_eq_of_distinguished [HasDerivedCategory C]
    {S : ShortComplex C} (hS : S.ShortExact)
    (δ : (singleFunctor C 0).obj S.X₃ ⟶ ((singleFunctor C 0).obj S.X₁)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((singleFunctor C 0).map S.f) ((singleFunctor C 0).map S.g) δ ∈
      distTriang (DerivedCategory C)) : hS.singleδ = δ := by
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism _ _
    hS.singleTriangle_distinguished hT (𝟙 _) (𝟙 _) (by simp)
  dsimp only [singleTriangle, Triangle.mk] at hc₁ hc₂
  obtain ⟨b, hb⟩ := (singleFunctor C 0).map_surjective c
  have hb' : S.g ≫ b = S.g := (singleFunctor C 0).map_injective (by
    simpa only [← hb, ← Functor.map_comp, id_comp] using hc₁)
  have := hS.epi_g
  have : b = 𝟙 S.X₃ := (cancel_epi S.g).1 (by simpa using hb')
  have hc : c = 𝟙 ((singleFunctor C 0).obj S.X₃) := by
    rw [← hb, this, Functor.map_id]
  simpa [hc] using hc₂

/-- Every degree-one derived morphism between specified single objects is the
connecting morphism of a short exact sequence. No enough-injectives or smallness
hypothesis is needed.

Complete the morphism to a triangle (the cone construction), use the canonical
t-structure to put its middle object in degree zero, and use the fully faithful
single functor. The canonical t-structure and its degree-zero representation
are constructed using roofs and good truncations. -/
theorem exists_representative_of_derived_hom [HasDerivedCategory C]
    {A B : C}
    (ξ : (singleFunctor C 0).obj B ⟶ ((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧) :
    ∃ (E : C) (i : A ⟶ E) (p : E ⟶ B) (z : i ≫ p = 0)
      (h : (ShortComplex.mk i p z).ShortExact), h.singleδ = ξ := by
  obtain ⟨M, f, g, hT⟩ := distinguished_cocone_triangle₂ ξ
  have : M.IsLE 0 := TStructure.t.isLE₂ _ hT 0
    (by change ((singleFunctor C 0).obj A).IsLE 0; infer_instance)
    (by change ((singleFunctor C 0).obj B).IsLE 0; infer_instance)
  have : M.IsGE 0 := TStructure.t.isGE₂ _ hT 0
    (by change ((singleFunctor C 0).obj A).IsGE 0; infer_instance)
    (by change ((singleFunctor C 0).obj B).IsGE 0; infer_instance)
  obtain ⟨E, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE M 0
  obtain ⟨i, hi⟩ := (singleFunctor C 0).map_surjective (f ≫ e.hom)
  obtain ⟨p, hp⟩ := (singleFunctor C 0).map_surjective (e.inv ≫ g)
  have hT' : Triangle.mk ((singleFunctor C 0).map i) ((singleFunctor C 0).map p) ξ ∈
      distTriang (DerivedCategory C) := by
    apply isomorphic_distinguished _ hT
    exact Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _)
      (by simp [hi]) (by simp [hp]) (by simp)
  have z : i ≫ p = 0 := (singleFunctor C 0).map_injective (by
    have hz := comp_distTriang_mor_zero₁₂ _ hT'
    change (singleFunctor C 0).map i ≫ (singleFunctor C 0).map p = 0 at hz
    simpa only [Functor.map_comp, Functor.map_zero] using hz)
  let h := shortExact_of_single_distinguished i p z ξ hT'
  exact ⟨E, i, p, z, h, singleδ_eq_of_distinguished h ξ hT'⟩

end DerivedMorphisms

/-- Every Ext¹ class is realized by a short exact sequence with the specified ends. -/
theorem exists_representative [EnoughInjectives C] {A B : C} (ξ : Ext.{w} B A 1) :
    ∃ (E : C) (i : A ⟶ E) (p : E ⟶ B) (z : i ≫ p = 0)
      (h : (ShortComplex.mk i p z).ShortExact), h.extClass = ξ := by
  let S := ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A))
    (cokernel.condition (Injective.ι A))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ B hS ξ
    (Ext.eq_zero_of_injective _) (rfl : 0 + 1 = 1)
  obtain ⟨f, rfl⟩ := Ext.mk₀_bijective B S.X₃ |>.surjective x
  let i : A ⟶ pullback S.g f := pullback.lift S.f 0 (by simp)
  let T := ShortComplex.mk i (pullback.snd S.g f) (by simp [i])
  have hi : Mono i := mono_of_mono_fac
    (show i ≫ pullback.fst S.g f = S.f by simp [i])
  have hT : T.ShortExact := by
    refine { exact := ?_ }
    rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro X a ha
    obtain ⟨b, hb⟩ := hS.exact.lift' (a ≫ pullback.fst S.g f) (by
      rw [assoc, pullback.condition, ← assoc, ha, zero_comp])
    refine ⟨X, 𝟙 X, inferInstance, b, ?_⟩
    apply pullback.hom_ext
    · simpa [T, i] using hb.symm
    · simpa [T, i] using ha
  let φ : T ⟶ S :=
    { τ₁ := 𝟙 A
      τ₂ := pullback.fst S.g f
      τ₃ := f
      comm₁₂ := by simp [T, i]
      comm₂₃ := pullback.condition }
  refine ⟨T.X₂, T.f, T.g, T.zero, hT, ?_⟩
  have hn := extClass_naturality hT hS φ
  exact (Ext.comp_mk₀_id hT.extClass).symm.trans (hn.trans hx)

/-- Any map factoring through the middle object of an extension kills its class.
This is the algebraic step used after lifting a refined family of generators. -/
theorem comp_extClass_eq_zero_of_lift {S : ShortComplex C} (hS : S.ShortExact)
    {X : C} (f : X ⟶ S.X₃) (l : X ⟶ S.X₂) (hl : l ≫ S.g = f) :
    (Ext.mk₀ f).comp hS.extClass (zero_add 1) = 0 := by
  rw [← hl, ← Ext.mk₀_comp_mk₀_assoc, hS.comp_extClass]
  exact Ext.comp_zero _ _ _ _ _

/-- A representative can be chosen together with the fact that its quotient map
kills the class. This is a statement about an epimorphism, not projectivity of the source. -/
theorem exists_representative_killed_by_epi [EnoughInjectives C]
    {A B : C} (ξ : Ext.{w} B A 1) :
    ∃ (E : C) (i : A ⟶ E) (p : E ⟶ B) (z : i ≫ p = 0)
      (h : (ShortComplex.mk i p z).ShortExact),
      h.extClass = ξ ∧ (Ext.mk₀ p).comp ξ (zero_add 1) = 0 := by
  obtain ⟨E, i, p, z, h, rfl⟩ := exists_representative ξ
  exact ⟨E, i, p, z, h, rfl, h.comp_extClass⟩

/-- The representing extension has precisely the prescribed connecting morphism
between single objects in the derived category. No representative is selected as data. -/
theorem exists_representative_singleδ [EnoughInjectives C] [HasDerivedCategory C]
    {A B : C} (ξ : Ext.{w} B A 1) :
    ∃ (E : C) (i : A ⟶ E) (p : E ⟶ B) (z : i ≫ p = 0)
      (h : (ShortComplex.mk i p z).ShortExact), h.singleδ = ξ.hom := by
  obtain ⟨E, i, p, z, h, rfl⟩ := exists_representative ξ
  exact ⟨E, i, p, z, h, h.extClass_hom.symm⟩

/-- Equal extension classes admit an isomorphism of middle objects commuting
with both structure maps, hence inducing the identity on the two fixed ends. -/
theorem extClass_eq_iff_exists_iso {A B E F : C}
    {i : A ⟶ E} {p : E ⟶ B} {j : A ⟶ F} {q : F ⟶ B}
    {z : i ≫ p = 0} {z' : j ≫ q = 0}
    (hS : (ShortComplex.mk i p z).ShortExact)
    (hT : (ShortComplex.mk j q z').ShortExact) :
    hS.extClass = hT.extClass ↔
      ∃ e : E ≅ F, i ≫ e.hom = j ∧ e.hom ≫ q = p := by
  let S := ShortComplex.mk i p z
  let T := ShortComplex.mk j q z'
  have := hS.mono_f
  have := hT.mono_f
  have := hS.epi_g
  have := hT.epi_g
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ E hT (Ext.mk₀ p) (rfl : 0 + 1 = 1)
      (by rw [← h]; exact hS.comp_extClass)
    obtain ⟨a, rfl⟩ := Ext.mk₀_bijective E F |>.surjective x
    have ha : a ≫ q = p := (Ext.mk₀_bijective E B).injective (by simpa using hx)
    obtain ⟨b, hb⟩ := hT.exact.lift' (i ≫ a) (by simp [assoc, ha, z])
    let φ : S ⟶ T :=
      { τ₁ := b
        τ₂ := a
        τ₃ := 𝟙 B
        comm₁₂ := hb
        comm₂₃ := by simpa [S, T] using ha }
    have hbext : hS.extClass.comp (Ext.mk₀ b) (add_zero 1) = hS.extClass := by
      simpa [φ, ← h] using extClass_naturality hS hT φ
    have hd : hS.extClass.comp (Ext.mk₀ (b - 𝟙 A)) (add_zero 1) = 0 := by
      simp [sub_eq_add_neg, Ext.mk₀_add, hbext]
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS A
      (Ext.mk₀ (b - 𝟙 A)) (rfl : 1 + 0 = 1) hd
    obtain ⟨c, rfl⟩ := Ext.mk₀_bijective E A |>.surjective y
    have hc : i ≫ c = b - 𝟙 A :=
      (Ext.mk₀_bijective A A).injective (by simpa using hy)
    let a' := a - c ≫ j
    have h₁ : i ≫ a' = j := by
      simp only [a', comp_sub, ← assoc, ← hb, hc, sub_comp, id_comp]
      abel
    have h₂ : a' ≫ q = p := by simp [a', sub_comp, assoc, z', ha]
    let ψ : S ⟶ T :=
      { τ₁ := 𝟙 A
        τ₂ := a'
        τ₃ := 𝟙 B
        comm₁₂ := by simpa [S, T] using h₁.symm
        comm₂₃ := by simpa [S, T] using h₂ }
    haveI : IsIso a' := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ ψ hS hT
    exact ⟨asIso a', h₁, h₂⟩
  · rintro ⟨e, h₁, h₂⟩
    let φ : S ⟶ T :=
      { τ₁ := 𝟙 A
        τ₂ := e.hom
        τ₃ := 𝟙 B
        comm₁₂ := by simpa [S, T] using h₁.symm
        comm₂₃ := by simpa [S, T] using h₂ }
    simpa [φ] using extClass_naturality hS hT φ

/-- The classification criterion expressed directly as an isomorphism of short
complexes whose two end components are identities. -/
theorem extClass_eq_iff_exists_iso_fixed_ends {A B E F : C}
    {i : A ⟶ E} {p : E ⟶ B} {j : A ⟶ F} {q : F ⟶ B}
    {z : i ≫ p = 0} {z' : j ≫ q = 0}
    (hS : (ShortComplex.mk i p z).ShortExact)
    (hT : (ShortComplex.mk j q z').ShortExact) :
    hS.extClass = hT.extClass ↔
      ∃ e : ShortComplex.mk i p z ≅ ShortComplex.mk j q z',
        e.hom.τ₁ = 𝟙 A ∧ e.hom.τ₃ = 𝟙 B := by
  constructor
  · intro h
    obtain ⟨e, h₁, h₂⟩ := (extClass_eq_iff_exists_iso hS hT).mp h
    exact ⟨ShortComplex.isoMk (Iso.refl A) e (Iso.refl B)
      (by simpa using h₁.symm) (by simpa using h₂), rfl, rfl⟩
  · rintro ⟨e, h₁, h₂⟩
    simpa [h₁, h₂] using extClass_naturality hS hT e.hom

end ShortComplex.ShortExact

end CategoryTheory
