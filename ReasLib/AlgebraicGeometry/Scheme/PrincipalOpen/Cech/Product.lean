module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Product
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison

/-!
# Product-indexed principal-open Cech complexes

This module provides the functorial product-indexed Cech complex for a finite family of
principal opens, its totalization and canonical augmentation, and the union of the opens.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory ComplexShape HomologicalComplex₂
  LocalizedModule.Away TopologicalSpace
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PrincipalOpenCech

variable {A : Type u} [CommRing A] {r : ℕ}

/-- A module map induces the coordinatewise map between the tuple-indexed products of
principal localizations in Cech degree `p`. -/
noncomputable def termMap (f : Fin r → A) {M N : ModuleCat.{u, u} A}
    (g : M ⟶ N) (p : ℕ) :
    Cech.Product.term f M p ⟶ Cech.Product.term f N p :=
  ModuleCat.ofHom (LinearMap.piMap fun i ↦
    LocalizedModule.Away.map (Cech.Product.denominator f i) g.hom)

set_option backward.isDefEq.respectTransparency false in
private theorem restriction_mk (M : ModuleCat.{u, u} A) (a b : A)
    (h : IsUnit (algebraMap A (Localization.Away b) a)) (m : M) :
    LocalizedModule.Away.mapOfIsUnit a b h
      (LocalizedModule.mkLinearMap (Submonoid.powers a) (M : Type u) m) =
      LocalizedModule.mkLinearMap (Submonoid.powers b) (M : Type u) m := by
  simp only [LocalizedModule.Away.mapOfIsUnit, LinearMap.comp_apply,
    LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
    LocalizedModule.mkLinearMap_apply, LocalizedModule.equivTensorProduct_apply_mk,
    Localization.mk_one, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply,
    LocalizedModule.equivTensorProduct_symm_apply_tmul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem restriction_naturality {M N : ModuleCat.{u, u} A}
    (g : M ⟶ N) (a b : A) (h : IsUnit (algebraMap A (Localization.Away b) a)) :
    (LocalizedModule.Away.map b g.hom).comp
      (LocalizedModule.Away.mapOfIsUnit (M := M) a b h) =
    (LocalizedModule.Away.mapOfIsUnit (M := N) a b h).comp
      (LocalizedModule.Away.map a g.hom) := by
  have hu : IsUnit (algebraMap A (Module.End A (LocalizedModule.Away b N)) a) := by
    rw [← (Algebra.lsmul A (A := Localization.Away b) A
      (LocalizedModule.Away b N)).commutes]
    exact h.map _
  refine IsLocalizedModule.ext (Submonoid.powers a)
    (LocalizedModule.mkLinearMap (Submonoid.powers a) (M : Type u)) ?_ ?_
  · rintro ⟨s, k, rfl⟩
    simpa only [map_pow] using hu.pow k
  · apply LinearMap.ext
    intro m
    simp only [LinearMap.comp_apply]
    rw [restriction_mk]
    simpa only [LocalizedModule.Away.map, LinearMap.restrictScalars_apply,
      LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk] using
      (restriction_mk N a b h (g.hom m)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The coordinatewise localized map commutes with every differential of the tuple-indexed
principal-open Cech complex. -/
theorem termMap_comm (f : Fin r → A) {M N : ModuleCat.{u, u} A}
    (g : M ⟶ N) {p q : ℕ} :
    termMap f g p ≫ (Cech.Product.complex f N).d p q =
      (Cech.Product.complex f M).d p q ≫ termMap f g q := by
  by_cases hpq : p + 1 = q
  · subst q
    rw [show (Cech.Product.complex f N).d p (p + 1) =
        Cech.Product.differential f N p from
          CochainComplex.of_d (Cech.Product.term f N) (Cech.Product.differential f N) p,
      show (Cech.Product.complex f M).d p (p + 1) =
        Cech.Product.differential f M p from
          CochainComplex.of_d (Cech.Product.term f M) (Cech.Product.differential f M) p]
    simp only [Cech.Product.differential, Preadditive.comp_sum, Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro k _
    have hc : termMap f g p ≫ Cech.Product.coface f N p k =
        Cech.Product.coface f M p k ≫ termMap f g (p + 1) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext i
      exact LinearMap.congr_fun
        (restriction_naturality g
          (Cech.Product.denominator f (fun j ↦ i (k.succAbove j)))
          (Cech.Product.denominator f i) _).symm
        (x (fun j ↦ i (k.succAbove j)))
    split_ifs <;> simp only [Preadditive.comp_neg, Preadditive.neg_comp, hc]
  · rw [(Cech.Product.complex f N).shape p q hpq,
      (Cech.Product.complex f M).shape p q hpq]
    simp only [Limits.comp_zero, Limits.zero_comp]

/-- The map of tuple-indexed principal-open Cech complexes induced by a module map. -/
noncomputable def complexMap (f : Fin r → A) {M N : ModuleCat.{u, u} A}
    (g : M ⟶ N) : Cech.Product.complex f M ⟶ Cech.Product.complex f N where
  f p := termMap f g p
  comm' := fun _ _ _ ↦ termMap_comm f g

/-- The tuple-indexed Cech-complex map induced by an identity is the identity. -/
theorem complexMap_id (f : Fin r → A) (M : ModuleCat.{u, u} A) :
    complexMap f (𝟙 M) = 𝟙 (Cech.Product.complex f M) := by
  apply HomologicalComplex.Hom.ext
  funext p
  change termMap f (𝟙 M) p = 𝟙 (Cech.Product.term f M p)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  change LocalizedModule.Away.map (Cech.Product.denominator f i)
    (LinearMap.id : (M : Type u) →ₗ[A] M) (x i) = x i
  simp only [LocalizedModule.Away.map, LocalizedModule.map_id,
    LinearMap.restrictScalars_id, LinearMap.id_apply]

/-- Tuple-indexed Cech-complex maps respect composition. -/
theorem complexMap_comp (f : Fin r → A) {M N P : ModuleCat.{u, u} A}
    (g : M ⟶ N) (h : N ⟶ P) :
    complexMap f (g ≫ h) = complexMap f g ≫ complexMap f h := by
  apply HomologicalComplex.Hom.ext
  funext p
  change termMap f (g ≫ h) p = termMap f g p ≫ termMap f h p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  change LocalizedModule.Away.map (Cech.Product.denominator f i) (h.hom.comp g.hom) (x i) =
    LocalizedModule.Away.map (Cech.Product.denominator f i) h.hom
      (LocalizedModule.Away.map (Cech.Product.denominator f i) g.hom (x i))
  refine LocalizedModule.induction_on (fun m s ↦ ?_) (x i)
  simp only [LocalizedModule.Away.map, LinearMap.restrictScalars_apply,
    LocalizedModule.map_mk, LinearMap.comp_apply]

/-- The tuple-indexed principal-open Cech complex, functorial in its coefficient module. -/
noncomputable def complexFunctor (f : Fin r → A) :
    ModuleCat.{u, u} A ⥤ CochainComplex (ModuleCat.{u, u} A) ℕ where
  obj M := Cech.Product.complex f M
  map g := complexMap f g
  map_id := complexMap_id f
  map_comp := complexMap_comp f

/-- Evaluating the tuple-indexed Cech functor gives the explicit product-localization complex. -/
theorem complexFunctor_obj (f : Fin r → A) (M : ModuleCat.{u, u} A) :
    (complexFunctor f).obj M = Cech.Product.complex f M := rfl

/-- Degree `p` of the tuple-indexed Cech functor is the product of the localizations indexed by
ordered `(p + 1)`-tuples. -/
theorem complexFunctor_obj_X (f : Fin r → A) (M : ModuleCat.{u, u} A) (p : ℕ) :
    ((complexFunctor f).obj M).X p = Cech.Product.term f M p := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every degree of the Cech complex for the single principal open `D(f)` is isomorphic to
the localization `M[1/f]`; in particular, higher degrees are not module pushouts. -/
theorem singletonComplexTerm_isomorphic (f : Fin 1 → A)
    (M : ModuleCat.{u, u} A) (p : ℕ) :
    IsIsomorphic (((complexFunctor f).obj M).X p)
      (ModuleCat.of A (LocalizedModule.Away (f 0) M)) := by
  change IsIsomorphic (Cech.Product.term f M p) _
  have hden (i : Fin (p + 1) → Fin 1) :
      Cech.Product.denominator f i = (f 0) ^ (p + 1) := by
    simp [Cech.Product.denominator, show i = (fun _ ↦ 0) from Subsingleton.elim _ _]
  let l := LocalizedModule.mkLinearMap (Submonoid.powers (f 0)) (M : Type u)
  haveI : IsLocalizedModule.Away ((f 0) ^ (p + 1)) l := by
    apply IsLocalizedModule.Away.mk
    · rw [map_pow]
      exact (IsLocalizedModule.Away.isUnit_algebraMap l (f 0)).pow (p + 1)
    · intro y
      obtain ⟨k, x, hx⟩ := IsLocalizedModule.Away.surj l (f 0) y
      refine ⟨k, (f 0) ^ (p * k) • x, ?_⟩
      rw [← pow_mul, Nat.add_mul, one_mul, pow_add, mul_smul, hx, l.map_smul]
    · intro x y h
      obtain ⟨k, hk⟩ := IsLocalizedModule.Away.exists_of_eq (f 0) h
      refine ⟨k, ?_⟩
      simp only [← pow_mul, Nat.add_mul, one_mul]
      simpa only [pow_add, mul_smul] using
        congrArg (fun z : M ↦ (f 0) ^ (p * k) • z) hk
  let e0 (a b : A) (h : a = b) :
      LocalizedModule.Away a M ≃ₗ[A] LocalizedModule.Away b M := by
    subst b
    exact LinearEquiv.refl A _
  let e : (∀ i : Fin (p + 1) → Fin 1,
      LocalizedModule.Away (Cech.Product.denominator f i) M) ≃ₗ[A]
        LocalizedModule.Away ((f 0) ^ (p + 1)) M :=
    { toFun := fun x ↦ e0 _ _ (hden (fun _ ↦ 0)) (x (fun _ ↦ 0))
      invFun := fun x i ↦ (e0 _ _ (hden i)).symm x
      left_inv := fun x ↦ by
        funext i
        obtain rfl : i = (fun _ ↦ 0) := Subsingleton.elim _ _
        exact (e0 _ _ (hden (fun _ ↦ 0))).symm_apply_apply _
      right_inv := fun _ ↦ (e0 _ _ (hden (fun _ ↦ 0))).apply_symm_apply _
      map_add' := fun _ _ ↦ (e0 _ _ (hden (fun _ ↦ 0))).map_add _ _
      map_smul' := fun _ _ ↦ (e0 _ _ (hden (fun _ ↦ 0))).map_smul _ _ }
  exact ⟨(e.trans (IsLocalizedModule.iso
    (Submonoid.powers ((f 0) ^ (p + 1))) l)).toModuleIso⟩


/-- The canonical module-to-Cech augmentation is natural in the coefficient module. -/
theorem augmentationMap_naturality (f : Fin r → A) {M N : ModuleCat.{u, u} A}
    (g : M ⟶ N) :
    g ≫ Cech.Product.augmentationMap f N =
      Cech.Product.augmentationMap f M ≫ termMap f g 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext i
  dsimp [Cech.Product.augmentationMap, termMap, LinearMap.piMap]
  change LocalizedModule.mkLinearMap
      (Submonoid.powers (Cech.Product.denominator f i)) (N : Type u) (g.hom x) =
    LocalizedModule.Away.map (Cech.Product.denominator f i) g.hom
      (LocalizedModule.mkLinearMap
        (Submonoid.powers (Cech.Product.denominator f i)) (M : Type u) x)
  simp only [LocalizedModule.Away.map, LinearMap.restrictScalars_apply,
    LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk]

/-- The tuple-indexed principal-open Cech complex, extended from `ℕ`-degrees to `ℤ`-degrees. -/
abbrev row (f : Fin r → A) :
    ModuleCat.{u, u} A ⥤ CochainComplex (ModuleCat.{u, u} A) ℤ :=
  complexFunctor f ⋙ embeddingUpNat.extendFunctor (ModuleCat.{u, u} A)

/-- The principal-open alternating Cech-row functor preserves zero morphisms. -/
instance row_preservesZeroMorphisms (f : Fin r → A) :
    (row f).PreservesZeroMorphisms := by
  haveI : (complexFunctor f).PreservesZeroMorphisms := ⟨fun M N ↦ by
    apply HomologicalComplex.Hom.ext
    funext p
    change termMap f (0 : M ⟶ N) p = 0
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change LocalizedModule.Away.map (Cech.Product.denominator f i)
      (0 : (M : Type u) →ₗ[A] N) (x i) = 0
    simp only [LocalizedModule.Away.map, map_zero, LinearMap.restrictScalars_zero,
      LinearMap.zero_apply]⟩
  exact inferInstance

/-- The total tuple-indexed principal-open Cech functor on unbounded complexes of `A`-modules. -/
abbrev total (f : Fin r → A) :
    CochainComplex (ModuleCat.{u, u} A) ℤ ⥤
      CochainComplex (ModuleCat.{u, u} A) ℤ :=
  (row f).mapHomologicalComplex (up ℤ) ⋙
    totalFunctor (ModuleCat.{u, u} A) (up ℤ) (up ℤ) (up ℤ)

/-- The degree-zero Cech row of the tuple-indexed bicomplex of `K`. -/
abbrev zeroRow (f : Fin r → A) (K : CochainComplex (ModuleCat.{u, u} A) ℤ) :
    CochainComplex (ModuleCat.{u, u} A) ℤ :=
  ((HomologicalComplex.eval (ModuleCat.{u, u} A) (up ℤ) 0).mapHomologicalComplex (up ℤ)).obj
    (((row f).mapHomologicalComplex (up ℤ)).obj K)

/-- The natural embedding of nonnegative cochain degrees sends degree zero to degree zero. -/
theorem embeddingUpNat_zero : embeddingUpNat.f 0 = 0 := rfl

/-- The degreewise component of the augmentation into the zero Cech row. -/
noncomputable def augmentationZeroRowComponent (f : Fin r → A)
    (K : CochainComplex (ModuleCat.{u, u} A) ℤ) (n : ℤ) :
    K.X n ⟶ (zeroRow f K).X n :=
  Cech.Product.augmentationMap f (K.X n) ≫
    ((Cech.Product.complex f (K.X n)).extendXIso
      embeddingUpNat embeddingUpNat_zero).inv

set_option backward.isDefEq.respectTransparency false in
private theorem augmentationMap_extend_naturality (f : Fin r → A)
    {M N : ModuleCat.{u, u} A} (g : M ⟶ N) :
    (Cech.Product.augmentationMap f M ≫
      ((Cech.Product.complex f M).extendXIso embeddingUpNat embeddingUpNat_zero).inv) ≫
        (HomologicalComplex.extendMap (complexMap f g) embeddingUpNat).f 0 =
      g ≫ Cech.Product.augmentationMap f N ≫
        ((Cech.Product.complex f N).extendXIso embeddingUpNat embeddingUpNat_zero).inv := by
  rw [HomologicalComplex.extendMap_f _ _ embeddingUpNat_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change Cech.Product.augmentationMap f M ≫ termMap f g 0 ≫
      ((Cech.Product.complex f N).extendXIso embeddingUpNat embeddingUpNat_zero).inv = _
  rw [← Category.assoc, ← augmentationMap_naturality f g, Category.assoc]

/-- The degreewise tuple-indexed Cech augmentations commute with the differential of `K`. -/
theorem augmentationZeroRowComponent_comm (f : Fin r → A)
    (K : CochainComplex (ModuleCat.{u, u} A) ℤ) {n n' : ℤ}
    (hnn' : (up ℤ).Rel n n') :
    augmentationZeroRowComponent f K n ≫ (zeroRow f K).d n n' =
      K.d n n' ≫ augmentationZeroRowComponent f K n' := by
  clear hnn'
  exact augmentationMap_extend_naturality f (K.d n n')

/-- The termwise principal-localization maps assemble to the degree-zero row of the
tuple-indexed principal-open Cech bicomplex. -/
noncomputable def augmentationZeroRow (f : Fin r → A)
    (K : CochainComplex (ModuleCat.{u, u} A) ℤ) : K ⟶ zeroRow f K where
  f n := augmentationZeroRowComponent f K n
  comm' := fun _ _ h ↦ augmentationZeroRowComponent_comm f K h

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero augmentation lands in vertical cycles of the tuple-indexed Cech
bicomplex. -/
theorem augmentationZeroRow_cycles (f : Fin r → A)
    (K : CochainComplex (ModuleCat.{u, u} A) ℤ) :
    ∀ n : ℤ, (augmentationZeroRow f K).f n ≫
      ((((row f).mapHomologicalComplex (up ℤ)).obj K).X n).d 0 1 = 0 := by
  intro n
  change (Cech.Product.augmentationMap f (K.X n) ≫
      ((Cech.Product.complex f (K.X n)).extendXIso embeddingUpNat rfl).inv) ≫
      ((Cech.Product.complex f (K.X n)).extend embeddingUpNat).d
        (embeddingUpNat.f 0) (embeddingUpNat.f 1) = 0
  rw [HomologicalComplex.extend_d_eq (K := Cech.Product.complex f (K.X n))
    (e := embeddingUpNat) (i := 0) (j := 1) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  change Cech.Product.augmentationMap f (K.X n) ≫
    (Cech.Product.complex f (K.X n)).d 0 1 ≫ _ = 0
  have hd : (Cech.Product.complex f (K.X n)).d 0 1 =
      Cech.Product.differential f (K.X n) 0 :=
    CochainComplex.of_d (Cech.Product.term f (K.X n))
      (Cech.Product.differential f (K.X n)) 0
  rw [hd, ← Category.assoc, Cech.Product.augmentationMap_comp_differential,
    Limits.zero_comp]

/-- The canonical augmentation from a complex to its total tuple-indexed principal-open
Cech complex. -/
noncomputable def augmentation (f : Fin r → A)
    (K : CochainComplex (ModuleCat.{u, u} A) ℤ) : K ⟶ (total f).obj K :=
  ZeroRow.ToTotal.map (augmentationZeroRow f K) (augmentationZeroRow_cycles f K)

set_option backward.isDefEq.respectTransparency false in
/-- The total tuple-indexed principal-open Cech augmentation is natural in the coefficient
complex. -/
theorem augmentation_naturality (f : Fin r → A)
    {K L : CochainComplex (ModuleCat.{u, u} A) ℤ} (g : K ⟶ L) :
    g ≫ augmentation f L = augmentation f K ≫ (total f).map g := by
  apply HomologicalComplex.Hom.ext
  funext n
  change g.f n ≫ (augmentationZeroRowComponent f L n ≫ _) =
    (augmentationZeroRowComponent f K n ≫ _) ≫
      (HomologicalComplex₂.total.map (((row f).mapHomologicalComplex (up ℤ)).map g)
        (up ℤ)).f n
  simp only [Category.assoc, HomologicalComplex₂.ιTotal_map]
  change g.f n ≫ (augmentationZeroRowComponent f L n ≫
      HomologicalComplex₂.ιTotal (((row f).mapHomologicalComplex (up ℤ)).obj L)
        (up ℤ) n 0 n (Int.add_zero n)) =
    augmentationZeroRowComponent f K n ≫
      (HomologicalComplex.extendMap (complexMap f (g.f n)) embeddingUpNat).f 0 ≫
        HomologicalComplex₂.ιTotal (((row f).mapHomologicalComplex (up ℤ)).obj L)
          (up ℤ) n 0 n (Int.add_zero n)
  exact congrArg (fun k ↦ k ≫
    HomologicalComplex₂.ιTotal (((row f).mapHomologicalComplex (up ℤ)).obj L)
      (up ℤ) n 0 n (Int.add_zero n))
    (augmentationMap_extend_naturality f (g.f n)).symm

/-- The canonical augmentation to the total tuple-indexed principal-open Cech complex. -/
noncomputable def augmentationNatTrans (f : Fin r → A) :
    Functor.id (CochainComplex (ModuleCat.{u, u} A) ℤ) ⟶ total f where
  app K := augmentation f K
  naturality := fun _ _ g ↦ augmentation_naturality f g

/-- A component of the tuple-indexed Cech augmentation is `augmentation f K`. -/
theorem augmentationNatTrans_app (f : Fin r → A)
    (K : CochainComplex (ModuleCat.{u, u} A) ℤ) :
    (augmentationNatTrans f).app K = augmentation f K := rfl

/-- The image in `Γ(Spec(A), O)` of a function cutting out a principal open. -/
abbrev globalSection (f : Fin r → A) (i : Fin r) :
    RingedSpace.globalSectionsRing (Spec (CommRingCat.of A)).toRingedSpace :=
  (ΓSpecIso (CommRingCat.of A)).inv.hom (f i)

/-- The total tuple-indexed principal-open Cech complex, viewed in `D(A)`, functorially
in a complex of modules on `Spec(A)`. -/
abbrev source (f : Fin r → A) :
    CochainComplex (Spec (CommRingCat.of A)).toRingedSpace.Modules ℤ ⥤
      DerivedCategory (ModuleCat.{u, u} A) :=
  (RingedSpace.moduleGlobalSectionsFunctor
      (Spec (CommRingCat.of A)).toRingedSpace).mapHomologicalComplex (up ℤ) ⋙
    total (globalSection f) ⋙ DerivedCategory.Q ⋙
    ModuleCat.derivedRestrictionOfScalars (ΓSpecIso (CommRingCat.of A)).inv.hom

/-- The union of the principal opens `D(f i)` in `Spec(A)`. -/
abbrev openSubset (f : Fin r → A) : (Spec (CommRingCat.of A)).Opens :=
  ⨆ i, PrimeSpectrum.basicOpen (f i)

end AlgebraicGeometry.Scheme.PrincipalOpenCech
