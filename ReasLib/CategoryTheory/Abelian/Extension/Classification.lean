module

public import ReasLib.CategoryTheory.Abelian.Extension.Ext
public import ReasLib.CategoryTheory.Abelian.Extension.Yoneda.Ext

@[expose] public section

/-!
# Classification of Fixed-Endpoint Extensions

@stack 010L
@stack 0AUL

This module transports the canonical additive structure on `Ext B A 1` to source-facing fixed-
endpoint extension classes.  It also packages pullback and pushout as additive maps between the
resulting extension groups.
-/

namespace CategoryTheory

universe w v u

open CategoryTheory.Abelian
open CategoryTheory.Abelian.Ext

namespace ExtensionClass

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A A' A'' B B' B'' : C}

/-- Subtraction of source-facing extension classes, induced by Baer sum and negation. -/
@[stacks 010L "subtraction of extension classes", instance]
noncomputable instance : Sub (ExtensionClass A B) where
  sub xi eta := xi + -eta

/-- Natural-number scalar multiplication of extension classes by repeated Baer sum. -/
@[stacks 010L "natural-number scalar multiplication of extension classes", instance]
noncomputable instance : SMul ℕ (ExtensionClass A B) where
  smul n xi := nsmulRec n xi

/-- Integer scalar multiplication of extension classes by repeated Baer sum and negation. -/
@[stacks 010L "integer scalar multiplication of extension classes", instance]
noncomputable instance : SMul ℤ (ExtensionClass A B) where
  smul := zsmulRec nsmulRec

end

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A A' B B' : C}

/-- The canonical `Ext¹` bridge preserves subtraction of extension classes. -/
@[simp] theorem toExt_sub (xi eta : ExtensionClass A B) :
    toExt (xi - eta) = toExt xi - toExt eta := by
  change toExt (xi + -eta) = toExt xi - toExt eta
  rw [toExt_add, toExt_neg, sub_eq_add_neg]

/-- The canonical `Ext¹` bridge preserves natural-number scalar multiplication. -/
@[simp] theorem toExt_nsmul (xi : ExtensionClass A B) (n : ℕ) :
    toExt (n • xi) = n • toExt xi := by
  change toExt (nsmulRec n xi) = n • toExt xi
  induction n with
  | zero => simp [nsmulRec]
  | succ n ih =>
    rw [nsmulRec, toExt_add, ih, succ_nsmul, add_comm]

/-- The canonical `Ext¹` bridge preserves integer scalar multiplication. -/
@[simp] theorem toExt_zsmul (xi : ExtensionClass A B) (n : ℤ) :
    toExt (n • xi) = n • toExt xi := by
  change toExt (zsmulRec nsmulRec n xi) = n • toExt xi
  have h_nsmul : ∀ m : ℕ, toExt (nsmulRec m xi) = m • toExt xi := by
    intro m
    induction m with
    | zero => simp [nsmulRec]
    | succ m ih =>
      rw [nsmulRec, toExt_add, ih, succ_nsmul, add_comm]
  cases n with
  | ofNat n =>
    rw [zsmulRec, Int.ofNat_eq_natCast, natCast_zsmul]
    exact h_nsmul n
  | negSucc n =>
    rw [zsmulRec, negSucc_zsmul]
    rw [toExt_neg, h_nsmul]

set_option backward.isDefEq.respectTransparency false in
/-- Every fixed-endpoint extension is the degree-one row of a Yoneda extension. -/
private theorem exists_yoneda_one (S : Extension A B) :
    ∃ E : YonedaExtension A B 1, E.toExtension = S := by
  let E : YonedaExtension A B 1 := ⟨S.toShortComplex.toComposableArrows, {
    left_eq := rfl
    right_eq := rfl
    mono_first := by
      change Mono (𝟙 A ≫ S.f)
      simpa only [Category.id_comp] using S.shortExact.mono_f
    exact := S.shortExact.exact.exact_toComposableArrows
    epi_last := by
      change Epi (S.g ≫ 𝟙 B)
      simpa only [Category.comp_id] using S.shortExact.epi_g }⟩
  refine ⟨E, ?_⟩
  dsimp [E, YonedaExtension.toExtension, YonedaExtension.firstMap,
    YonedaExtension.lastMap]
  simp only [Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An endpoint-fixed degree-one ladder identifies the fixed-endpoint extension classes. -/
private theorem mk_toExtension_eq_of_ladder {E F : YonedaExtension A B 1}
    (φ : E ⟶ F) (hφ : YonedaExtension.idOnEndpoints E F φ) :
    (⟦E.toExtension⟧ : ExtensionClass A B) = ⟦F.toExtension⟧ := by
  apply mk_eq_mk_of_hom (S := E.toExtension) (T := F.toExtension)
  refine { hom := ComposableArrows.app' φ.hom 1, comm_f := ?_, comm_g := ?_ }
  · change E.firstMap ≫ _ = F.firstMap
    dsimp only [YonedaExtension.firstMap]
    rw [Category.assoc, (ComposableArrows.naturality' φ.hom 0 1), hφ.1,
      ← Category.assoc, eqToHom_trans]
  · have hφ₂ : ComposableArrows.app' φ.hom 2 =
        eqToHom (E.rightEq.trans F.rightEq.symm) := hφ.2
    change _ ≫ F.lastMap = E.lastMap
    dsimp only [YonedaExtension.lastMap]
    rw [← Category.assoc, ← (ComposableArrows.naturality' φ.hom 1 2), hφ₂,
      Category.assoc, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison from source-facing extension classes to `Ext¹` is bijective. -/
@[stacks 010L, stacks 0AUL "extension classes classify Ext-one"]
theorem toExt_bijective :
    Function.Bijective (toExt : ExtensionClass A B → Ext B A 1) := by
  constructor
  · intro xi eta h
    induction xi using Quotient.inductionOn with
    | h S =>
      induction eta using Quotient.inductionOn with
      | h T =>
        obtain ⟨E, hE⟩ := exists_yoneda_one S
        obtain ⟨F, hF⟩ := exists_yoneda_one T
        have hEF : YonedaExtension.toExt E = YonedaExtension.toExt F := by
          simpa only [YonedaExtension.toExt_one, hE, hF] using h
        obtain ⟨G, φ, ψ, hφ, hψ⟩ := YonedaExtension.equivalent_of_toExt_eq hEF
        rw [← hE, ← hF]
        exact (mk_toExtension_eq_of_ladder φ hφ).symm.trans
          (mk_toExtension_eq_of_ladder ψ hψ)
  · intro x
    obtain ⟨E, hE⟩ := YonedaExtension.toExt_surjective (A := A) (B := B) 1 x
    exact ⟨⟦E.toExtension⟧, (YonedaExtension.toExt_one E).symm.trans hE⟩

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A A' B B' : C}

/-- Lemma 12.6.3: Baer sum gives source-facing extension classes a commutative group law. -/
@[stacks 010L]
noncomputable instance : AddCommGroup (ExtensionClass A B) :=
  -- Local instance justification (defeq pin): `HasExt.standard C` fixes the
  -- universe-polymorphic standard `Ext` structure used to establish the group-law fields.
  -- The zero, negation, and Baer-sum data were fixed before this instance.
  letI : HasExt.{max u v} C := HasExt.standard C
  Function.Injective.addCommGroup toExt toExt_bijective.injective toExt_zero toExt_add toExt_neg
    toExt_sub toExt_nsmul toExt_zsmul

section

variable [HasExt.{w} C]

/-- The canonical additive map from source-facing extension classes to `Ext¹(B, A)`.

The inverse is not selected from `toExt_bijective`: while that theorem is deferred, selecting an
inverse would make its proof debt part of concrete data. -/
@[stacks 010L, stacks 0AUL "additive extension-class comparison with Ext-one"]
noncomputable def toExtAddHom : ExtensionClass A B →+ Ext B A 1 where
  toFun := toExt
  map_zero' := toExt_zero
  map_add' := toExt_add

/-- The forward additive comparison computes as the canonical `Ext¹` bridge. -/
@[simp] theorem toExtAddHom_apply (xi : ExtensionClass A B) :
    toExtAddHom xi = toExt xi := rfl

end

/-- Pullback sends the zero extension class to zero. -/
@[simp] theorem pullback_zero (u : B' ⟶ B) :
    pullback u (0 : ExtensionClass A B) = 0 := by
  letI : HasExt.{max u v} C := HasExt.standard C
  have h : Function.Injective
      (toExt : ExtensionClass A B' → Ext.{max u v} B' A 1) :=
    (toExt_bijective (C := C) (A := A) (B := B')).injective
  apply h
  simp [toExt_pullback]

/-- Pullback preserves addition of extension classes. -/
@[simp] theorem pullback_add (u : B' ⟶ B) (xi eta : ExtensionClass A B) :
    pullback u (xi + eta) = pullback u xi + pullback u eta := by
  letI : HasExt.{max u v} C := HasExt.standard C
  have h : Function.Injective
      (toExt : ExtensionClass A B' → Ext.{max u v} B' A 1) :=
    (toExt_bijective (C := C) (A := A) (B := B')).injective
  apply h
  simp [toExt_pullback]

/-- Pullback preserves subtraction of extension classes. -/
@[simp] theorem pullback_sub (u : B' ⟶ B) (xi eta : ExtensionClass A B) :
    pullback u (xi - eta) = pullback u xi - pullback u eta := by
  letI : HasExt.{max u v} C := HasExt.standard C
  have h : Function.Injective
      (toExt : ExtensionClass A B' → Ext.{max u v} B' A 1) :=
    (toExt_bijective (C := C) (A := A) (B := B')).injective
  apply h
  rw [toExt_sub, toExt_pullback, toExt_pullback, toExt_pullback]
  rw [toExt_sub]
  exact map_sub ((Ext.mk₀ u).precomp A (zero_add 1)) (toExt xi) (toExt eta)

/-- Pushout sends the zero extension class to zero. -/
@[simp] theorem pushout_zero (a : A ⟶ A') :
    pushout a (0 : ExtensionClass A B) = 0 := by
  letI : HasExt.{max u v} C := HasExt.standard C
  have h : Function.Injective
      (toExt : ExtensionClass A' B → Ext.{max u v} B A' 1) :=
    (toExt_bijective (C := C) (A := A') (B := B)).injective
  apply h
  simp [toExt_pushout]

/-- Pushout preserves addition of extension classes. -/
@[simp] theorem pushout_add (a : A ⟶ A') (xi eta : ExtensionClass A B) :
    pushout a (xi + eta) = pushout a xi + pushout a eta := by
  letI : HasExt.{max u v} C := HasExt.standard C
  have h : Function.Injective
      (toExt : ExtensionClass A' B → Ext.{max u v} B A' 1) :=
    (toExt_bijective (C := C) (A := A') (B := B)).injective
  apply h
  simp [toExt_pushout]

/-- Pushout preserves subtraction of extension classes. -/
@[simp] theorem pushout_sub (a : A ⟶ A') (xi eta : ExtensionClass A B) :
    pushout a (xi - eta) = pushout a xi - pushout a eta := by
  letI : HasExt.{max u v} C := HasExt.standard C
  have h : Function.Injective
      (toExt : ExtensionClass A' B → Ext.{max u v} B A' 1) :=
    (toExt_bijective (C := C) (A := A') (B := B)).injective
  apply h
  rw [toExt_sub, toExt_pushout, toExt_pushout, toExt_pushout]
  rw [toExt_sub]
  exact map_sub ((Ext.mk₀ a).postcomp B (add_zero 1)) (toExt xi) (toExt eta)

/-- Pullback of extension classes, packaged as an additive homomorphism in the right endpoint. -/
@[stacks 010L "additive pullback of extension classes"]
noncomputable def pullbackAddHom (u : B' ⟶ B) : ExtensionClass A B →+ ExtensionClass A B' where
  toFun := pullback u
  map_zero' := pullback_zero u
  map_add' := pullback_add u

/-- Pushout of extension classes, packaged as an additive homomorphism in the left endpoint. -/
@[stacks 010L "additive pushout of extension classes"]
noncomputable def pushoutAddHom (a : A ⟶ A') : ExtensionClass A B →+ ExtensionClass A' B where
  toFun := pushout a
  map_zero' := pushout_zero a
  map_add' := pushout_add a

/-- The additive pullback homomorphism computes as the quotient-level pullback. -/
@[simp] theorem pullbackAddHom_apply (u : B' ⟶ B) (xi : ExtensionClass A B) :
    pullbackAddHom u xi = pullback u xi := rfl

/-- The additive pushout homomorphism computes as the quotient-level pushout. -/
@[simp] theorem pushoutAddHom_apply (a : A ⟶ A') (xi : ExtensionClass A B) :
    pushoutAddHom a xi = pushout a xi := rfl

/-- Additive pullback along the identity right-endpoint map is the identity homomorphism. -/
@[simp, stacks 010L "additive extension-class pullback identity"]
theorem pullbackAddHom_id :
    pullbackAddHom (𝟙 B) = AddMonoidHom.id (ExtensionClass A B) := by
  ext xi
  simp

/-- Additive pullback along an identity is the identity morphism in `AddCommGrpCat`. -/
@[simp, stacks 010L "categorified additive extension-class pullback identity"]
theorem pullbackAddHom_map_id :
    AddCommGrpCat.ofHom (pullbackAddHom (A := A) (𝟙 B)) =
      𝟙 (AddCommGrpCat.of (ExtensionClass A B)) := by
  ext xi
  simp [pullbackAddHom_apply]

/-- Additive pullback is compatible with composition of right-endpoint maps. -/
@[stacks 010L "additive extension-class pullback composition"]
theorem pullbackAddHom_comp (u : B' ⟶ B) (u' : B'' ⟶ B') :
    (pullbackAddHom (A := A) u').comp (pullbackAddHom (A := A) u) =
      pullbackAddHom (A := A) (u' ≫ u) := by
  ext xi
  simp [pullbackAddHom_apply, pullback_comp]

/-- Additive pushout along the identity left-endpoint map is the identity homomorphism. -/
@[simp, stacks 010L "additive extension-class pushout identity"]
theorem pushoutAddHom_id :
    pushoutAddHom (𝟙 A) = AddMonoidHom.id (ExtensionClass A B) := by
  ext xi
  simp

/-- Additive pushout along an identity is the identity morphism in `AddCommGrpCat`. -/
@[simp, stacks 010L "categorified additive extension-class pushout identity"]
theorem pushoutAddHom_map_id :
    AddCommGrpCat.ofHom (pushoutAddHom (B := B) (𝟙 A)) =
      𝟙 (AddCommGrpCat.of (ExtensionClass A B)) := by
  ext xi
  simp [pushoutAddHom_apply]

/-- Additive pushout is compatible with composition of left-endpoint maps. -/
@[stacks 010L "additive extension-class pushout composition"]
theorem pushoutAddHom_comp (a : A ⟶ A') (a' : A' ⟶ A'') :
    (pushoutAddHom (B := B) a').comp (pushoutAddHom (B := B) a) =
      pushoutAddHom (B := B) (a ≫ a') := by
  ext xi
  simp [pushoutAddHom_apply, pushout_comp]

/-- Additive pullback and pushout on independent endpoints commute. -/
@[stacks 010L "commuting additive extension-class base changes"]
theorem pullback_pushout_addHom (u : B' ⟶ B) (a : A ⟶ A') :
    (pullbackAddHom u).comp (pushoutAddHom a) =
      (pushoutAddHom a).comp (pullbackAddHom u) := by
  ext xi
  simp [pullbackAddHom_apply, pushoutAddHom_apply, pullback_pushout]

/-- Additive pushout composition expressed as a morphism equality in `AddCommGrpCat`. -/
@[stacks 010L "categorified additive extension-class pushout composition"]
theorem pushoutAddHom_map_comp (a : A ⟶ A') (a' : A' ⟶ A'') :
    AddCommGrpCat.ofHom (pushoutAddHom (B := B) (a ≫ a')) =
      AddCommGrpCat.ofHom (pushoutAddHom (B := B) a) ≫
        AddCommGrpCat.ofHom (pushoutAddHom (B := B) a') := by
  ext xi
  simp [pushoutAddHom_apply, pushout_comp]

/-- Additive pullback composition expressed as a morphism equality in `AddCommGrpCat`. -/
@[stacks 010L "categorified additive extension-class pullback composition"]
theorem pullbackAddHom_map_comp (u : B' ⟶ B) (u' : B'' ⟶ B') :
    AddCommGrpCat.ofHom (pullbackAddHom (A := A) (u' ≫ u)) =
      AddCommGrpCat.ofHom (pullbackAddHom (A := A) u) ≫
        AddCommGrpCat.ofHom (pullbackAddHom (A := A) u') := by
  ext xi
  simp [pullbackAddHom_apply, pullback_comp]

/-- The two endpoint actions satisfy the naturality square in `AddCommGrpCat`. -/
@[stacks 010L "extension-class base-change naturality"]
theorem baseChange_naturality (u : B' ⟶ B) (a : A ⟶ A') :
    AddCommGrpCat.ofHom (pushoutAddHom (B := B) a) ≫
        AddCommGrpCat.ofHom (pullbackAddHom (A := A') u) =
      AddCommGrpCat.ofHom (pullbackAddHom (A := A) u) ≫
        AddCommGrpCat.ofHom (pushoutAddHom (B := B') a) := by
  ext xi
  simp [pullbackAddHom_apply, pushoutAddHom_apply, pullback_pushout]

/-- The covariant extension-class functor in the left endpoint with right endpoint `B` fixed. -/
@[stacks 010L "fixed-right-endpoint extension-class functor"]
noncomputable def functorObj (B : C) : C ⥤ AddCommGrpCat.{max u v} where
  obj A := AddCommGrpCat.of (ExtensionClass A B)
  map a := AddCommGrpCat.ofHom (pushoutAddHom (B := B) a)
  map_id A := pushoutAddHom_map_id (A := A) (B := B)
  map_comp a a' := pushoutAddHom_map_comp (B := B) a a'

/-- The base-change square written using the fixed-right-endpoint extension-class functors. -/
@[stacks 010L "extension-class pullback naturality"]
theorem pullbackNatTrans_naturality (u : B' ⟶ B) (a : A ⟶ A') :
    (functorObj B).map a ≫ AddCommGrpCat.ofHom (pullbackAddHom (A := A') u) =
      AddCommGrpCat.ofHom (pullbackAddHom (A := A) u) ≫ (functorObj B').map a := by
  simpa [functorObj] using
    (baseChange_naturality (A := A) (A' := A') (B := B) (B' := B') u a)

/-- Pullback in the right endpoint, packaged as a natural transformation of extension-class
functors. -/
@[stacks 010L "extension-class pullback natural transformation"]
noncomputable def pullbackNatTrans (u : B' ⟶ B) : functorObj B ⟶ functorObj B' where
  app A := AddCommGrpCat.ofHom (pullbackAddHom (A := A) u)
  naturality := fun {X Y} f ↦
    pullbackNatTrans_naturality (A := X) (A' := Y) u f

/-- Pullback along an identity is the identity natural transformation of fixed-right-endpoint
extension-class functors. -/
@[simp, stacks 010L "extension-class pullback natural transformation identity"]
theorem pullbackNatTrans_id (B : C) :
    pullbackNatTrans (𝟙 B) = 𝟙 (functorObj B) := by
  apply NatTrans.ext
  funext A
  change AddCommGrpCat.ofHom (pullbackAddHom (A := A) (𝟙 B)) =
    𝟙 (AddCommGrpCat.of (ExtensionClass A B))
  exact pullbackAddHom_map_id (A := A) (B := B)

/-- Pullback natural transformations compose with the right-endpoint maps. -/
@[stacks 010L "extension-class pullback natural transformation composition"]
theorem pullbackNatTrans_comp (u : B' ⟶ B) (u' : B'' ⟶ B') :
    pullbackNatTrans (u' ≫ u) = pullbackNatTrans u ≫ pullbackNatTrans u' := by
  apply NatTrans.ext
  funext A
  change AddCommGrpCat.ofHom (pullbackAddHom (A := A) (u' ≫ u)) =
    AddCommGrpCat.ofHom (pullbackAddHom (A := A) u) ≫
      AddCommGrpCat.ofHom (pullbackAddHom (A := A) u')
  exact pullbackAddHom_map_comp (A := A) (B := B) (B' := B') (B'' := B'') u u'

/-- The source-facing extension-class bifunctor, contravariant in the right endpoint and
covariant in the left endpoint. -/
@[stacks 010L "extension-class bifunctor"]
noncomputable def functor : Cᵒᵖ ⥤ C ⥤ AddCommGrpCat.{max u v} where
  obj B := functorObj B.unop
  map f := pullbackNatTrans f.unop
  map_id B := pullbackNatTrans_id B.unop
  map_comp f f' := pullbackNatTrans_comp f.unop f'.unop

section

variable [HasExt.{max u v} C]

namespace toExt

/-- The forward `Ext¹` bridge is natural in the left endpoint. -/
@[stacks 010L "Ext-one bridge pushout naturality"]
theorem addHom_pushout (a : A ⟶ A') :
    AddCommGrpCat.ofHom (pushoutAddHom (B := B) a) ≫
        AddCommGrpCat.ofHom (toExtAddHom (A := A') (B := B)) =
      AddCommGrpCat.ofHom (toExtAddHom (A := A) (B := B)) ≫
        AddCommGrpCat.ofHom ((Ext.mk₀ a).postcomp B (add_zero 1)) := by
  ext xi
  simp [pushoutAddHom_apply, toExtAddHom_apply, toExt_pushout]

/-- The forward `Ext¹` bridge for a fixed right endpoint, packaged as a natural transformation. -/
@[stacks 010L "fixed-right-endpoint Ext-one bridge"]
noncomputable def natTransObj (B : C) : functorObj B ⟶ Abelian.extFunctorObj B 1 where
  app A := AddCommGrpCat.ofHom (toExtAddHom (A := A) (B := B))
  naturality := fun {X Y} f ↦
    addHom_pushout (A := X) (A' := Y) (B := B) f

/-- The fixed-right-endpoint forward `Ext¹` bridges are natural under pullback. -/
@[stacks 010L "Ext-one bridge pullback naturality"]
theorem natTransObj_naturality {B B' : Cᵒᵖ} (f : B ⟶ B') :
    pullbackNatTrans f.unop ≫ natTransObj B'.unop =
      natTransObj B.unop ≫ (Abelian.extFunctor (C := C) 1).map f := by
  apply NatTrans.ext
  funext A
  ext xi
  change toExt (pullback f.unop xi) =
    (Ext.mk₀ f.unop).comp (toExt xi) (zero_add 1)
  exact toExt_pullback f.unop xi

/-- The canonical forward natural transformation from extension classes to Mathlib's
degree-one `Ext` bifunctor. -/
@[stacks 010L "extension-class to Ext-one natural transformation"]
noncomputable def natTrans : functor ⟶ Abelian.extFunctor (C := C) 1 where
  app B := natTransObj B.unop
  naturality := fun {X Y} f ↦ natTransObj_naturality (B := X) (B' := Y) f

end toExt

end

end

end ExtensionClass

end CategoryTheory
