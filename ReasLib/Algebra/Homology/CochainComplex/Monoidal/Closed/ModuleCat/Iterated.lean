module

public import Mathlib.Algebra.Homology.Monoidal
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed.ModuleCat.Source
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Coordinates of the iterated Hom-complex comparison

The canonical map
`Hom^•(L, M) ⊗ K ⟶ Hom^•(Hom^•(K, L), M)` is owned by
`CategoryTheory.CochainComplex.InternalHom.Module.iterated`.  This leaf records the reusable
coordinate API needed for degreewise calculations.  It distinguishes the raw coordinate, whose
inner source is one homogeneous map module, from the full component obtained by precomposing with
the projection out of `Hom^•(K, L)`.

@stack 0A60
@stack 0A61
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.HomComplex

namespace CategoryTheory.CochainComplex.InternalHom.Module.Iterated

variable {R : Type u} [CommRing R]

/-- The raw `(t, r, p)` coordinate of the tensor-to-iterated-Hom comparison.  Its target retains
the computed degree `(r + p) + t`; total-degree reindexing belongs to the full component API. -/
@[stacks 0A60 "raw coordinate of the tensor-to-iterated Hom comparison"]
noncomputable def coordinate (K L M : CochainComplex (ModuleCat R) ℤ) (t r p : ℤ) :
    (moduleComplex R L M).X t ⊗ K.X r ⟶
      (ihom (degreeFamily R K L p r)).obj (M.X ((r + p) + t)) :=
  (r * p).negOnePow •
    ((proj R L M t (r + p) ⊗ₘ 𝟙 (K.X r)) ≫
      MonoidalClosed.Source.Iterated.map
        (K.X r) (L.X (r + p)) (M.X ((r + p) + t)))

/-- The full `(t, r, p)` component is the canonical complex map restricted to the `(t, r)` tensor
summand and then projected to outer Hom-complex coordinate `p`. -/
@[stacks 0A60 "component of the iterated Hom comparison"]
noncomputable def component (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n) :
    (moduleComplex R L M).X t ⊗ K.X r ⟶
      degreeFamily R (moduleComplex R K L) M n p :=
  HomologicalComplex.ιTensorObj (moduleComplex R L M) K t r n h ≫
    (InternalHom.Module.iterated K L M).f n ≫
      proj R (moduleComplex R K L) M n p

/-- Total-degree bookkeeping identifies the computed target of a raw coordinate with the target of
the corresponding full component. -/
theorem targetIndex {t r n p : ℤ} (h : t + r = n) :
    (r + p) + t = p + n := by omega

section ComponentCalculation

open MonoidalClosed

set_option backward.isDefEq.respectTransparency false

-- First uncurry the closed-monoidal map. The two adjacent braidings cancel by symmetry;
-- the remaining composite consists of the two evaluation maps.
private theorem ambient_iterated_uncurry
    {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
    (K L M : C) :
    MonoidalClosed.uncurry (Source.Iterated.map K L M) =
      (α_ ((ihom K).obj L) ((ihom L).obj M) K).inv ≫
        (β_ ((ihom K).obj L ⊗ (ihom L).obj M) K).hom ≫
          (α_ K ((ihom K).obj L) ((ihom L).obj M)).inv ≫
            (ihom.ev K).app L ▷ (ihom L).obj M ≫ (ihom.ev L).app M := by
  rw [Source.Iterated.map_uncurry]
  simp only [Source.comp, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry,
    id_whiskerRight, Category.id_comp]
  rw [BraidedCategory.braiding_naturality_left_assoc]
  rw [uncurry_id_eq_ev, ← uncurry_eq, comp_eq, uncurry_curry, compTranspose_eq]

private theorem curry_apply {X Y Z : CochainComplex (ModuleCat R) ℤ} (f : X ⊗ Z ⟶ Y) (n i : ℤ)
    (z : Z.X n) (x : X.X i) :
    ((Pi.π (family X Y n) i).hom
      (((MonoidalClosed.curry f).f n).hom z)).hom x =
    (i * n).negOnePow • (f.f (i + n)).hom
      ((HomologicalComplex.ιTensorObj X Z i n (i + n) rfl).hom
        (TensorProduct.tmul R x z)) := by
  have hc : MonoidalClosed.curry f = InternalHom.curry f := by
    change (InternalHom.adjunction X).homEquiv Z Y f = _
    rw [adjunction, Adjunction.mkOfHomEquiv_homEquiv]
    rfl
  rw [hc]
  change (((InternalHom.curry f).f n ≫ Pi.π (family X Y n) i).hom z).hom x = _
  rw [curry_f_π]
  rfl

private theorem ev_apply (X Y : CochainComplex (ModuleCat R) ℤ) (i n m : ℤ) (h : i + n = m)
    (x : X.X i) (f : ((ihom X).obj Y).X n) :
    (((ihom.ev X).app Y).f m).hom
      ((HomologicalComplex.ιTensorObj X ((ihom X).obj Y) i n m h).hom
        (TensorProduct.tmul R x f)) =
    (i * n).negOnePow • (eqToHom (congrArg Y.X h)).hom
      (((Pi.π (family X Y n) i).hom f).hom x) := by
  change ((HomologicalComplex.ιTensorObj X (obj X Y) i n m h ≫
    (InternalHom.uncurry (𝟙 (obj X Y))).f m).hom
      (TensorProduct.tmul R x f)) = _
  rw [ιTensorObj_uncurry_f]
  rfl

private theorem associator_inv_apply (X Y Z : CochainComplex (ModuleCat R) ℤ)
    (i j k m : ℤ) (h : (i + j) + k = m) (x : X.X i) (y : Y.X j) (z : Z.X k) :
    ((α_ X Y Z).inv.f m).hom
      ((HomologicalComplex.ιTensorObj X (Y ⊗ Z) i (j + k) m
        (by omega)).hom (TensorProduct.tmul R x
          ((HomologicalComplex.ιTensorObj Y Z j k (j + k) rfl).hom
            (TensorProduct.tmul R y z)))) =
    (HomologicalComplex.ιTensorObj (X ⊗ Y) Z (i + j) k m h).hom
      (TensorProduct.tmul R
        ((HomologicalComplex.ιTensorObj X Y i j (i + j) rfl).hom
          (TensorProduct.tmul R x y)) z) := by
  exact congrArg (fun f ↦ f.hom (TensorProduct.tmul R x (TensorProduct.tmul R y z)))
    (GradedObject.Monoidal.ιTensorObj₃_associator_inv X.X Y.X Z.X i j k m h)

private theorem map_units_smul {U V : ModuleCat R} (f : U →ₗ[R] V) (a : ℤˣ) (x : U) :
    f (a • x) = a • f x := by
  exact map_zsmul f (a : ℤ) x

private theorem braiding_apply (X Y : CochainComplex (ModuleCat R) ℤ)
    (i j n : ℤ) (h : i + j = n) (x : X.X i) (y : Y.X j) :
    ((β_ X Y).hom.f n).hom
      ((HomologicalComplex.ιTensorObj X Y i j n h).hom (TensorProduct.tmul R x y)) =
    (i * j).negOnePow •
      (HomologicalComplex.ιTensorObj Y X j i n (by omega)).hom (TensorProduct.tmul R y x) := by
  have hb := congrArg (fun f ↦ f.hom (TensorProduct.tmul R x y))
    (HomologicalComplex.Koszul.ι_braiding_hom (ComplexShape.up ℤ) X Y i j n h)
  change _ = (HomologicalComplex.ιTensorObj Y X j i n (by omega)).hom
    ((i * j).negOnePow • TensorProduct.tmul R y x) at hb
  rw [map_units_smul] at hb
  exact hb

private theorem tensorHom_apply {X Y X' Y' : CochainComplex (ModuleCat R) ℤ}
    (f : X ⟶ X') (g : Y ⟶ Y') (i j n : ℤ) (h : i + j = n)
    (x : X.X i) (y : Y.X j) :
    ((f ⊗ₘ g).f n).hom
      ((HomologicalComplex.ιTensorObj X Y i j n h).hom (TensorProduct.tmul R x y)) =
    (HomologicalComplex.ιTensorObj X' Y' i j n h).hom
      (TensorProduct.tmul R ((f.f i).hom x) ((g.f j).hom y)) := by
  exact congrArg (fun f ↦ f.hom (TensorProduct.tmul R x y))
    (GradedObject.Monoidal.ι_tensorHom f.f g.f i j n h)

private theorem pre_apply {X X' Y : CochainComplex (ModuleCat R) ℤ} (f : X' ⟶ X)
    (n i : ℤ) (z : ((ihom X).obj Y).X n) (x : X'.X i) :
    ((Pi.π (family X' Y n) i).hom
      ((((MonoidalClosed.pre f).app Y).f n).hom z)).hom x =
    ((Pi.π (family X Y n) i).hom z).hom ((f.f i).hom x) := by
  have hp : (MonoidalClosed.pre f).app Y =
      MonoidalClosed.curry (f ▷ (ihom X).obj Y ≫ (ihom.ev X).app Y) := by
    rw [← MonoidalClosed.uncurry_pre, MonoidalClosed.curry_uncurry]
  rw [hp, curry_apply]
  change (i * n).negOnePow • (((ihom.ev X).app Y).f (i + n)).hom
    (((f ⊗ₘ 𝟙 ((ihom X).obj Y)).f (i + n)).hom
      ((HomologicalComplex.ιTensorObj X' ((ihom X).obj Y) i n (i + n) rfl).hom
        (TensorProduct.tmul R x z))) = _
  rw [tensorHom_apply]
  simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
  rw [ev_apply]
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply,
    smul_smul, Int.units_mul_self, one_smul]

private theorem map_apply (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n)
    (g : ((ihom L).obj M).X t) (k : K.X r) (φ : ((ihom K).obj L).X p) :
    ((Pi.π (family ((ihom K).obj L) M n) p).hom
      (((MonoidalClosed.Source.Iterated.map K L M).f n).hom
        ((HomologicalComplex.ιTensorObj ((ihom L).obj M) K t r n h).hom
          (TensorProduct.tmul R g k)))).hom φ =
    (r * p).negOnePow • (eqToHom (congrArg M.X (targetIndex h))).hom
      (((Pi.π (family L M t) (r + p)).hom g).hom
        (((Pi.π (family K L p) r).hom φ).hom k)) := by
  subst n
  conv_lhs => rw [← MonoidalClosed.curry_uncurry (MonoidalClosed.Source.Iterated.map K L M)]
  rw [curry_apply, ambient_iterated_uncurry]
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [associator_inv_apply, braiding_apply] <;> try omega
  simp only [map_units_smul]
  rw [associator_inv_apply] <;> try omega
  change (p * (t + r)).negOnePow • ((p + t) * r).negOnePow •
    (((ihom.ev L).app M).f (p + (t + r))).hom
      (((((ihom.ev K).app L) ⊗ₘ 𝟙 ((ihom L).obj M)).f (p + (t + r))).hom
        ((HomologicalComplex.ιTensorObj (K ⊗ (ihom K).obj L) ((ihom L).obj M)
          (r + p) t (p + (t + r)) (by omega)).hom
            (TensorProduct.tmul R
              ((HomologicalComplex.ιTensorObj K ((ihom K).obj L) r p (r + p) rfl).hom
                (TensorProduct.tmul R k φ)) g))) = _
  erw [tensorHom_apply ((ihom.ev K).app L) (𝟙 ((ihom L).obj M))
    (r + p) t (p + (t + r)) (by omega)]
  simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
  rw [ev_apply K L r p (r + p) rfl]
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]
  rw [← TensorProduct.smul_tmul', map_units_smul, map_units_smul]
  erw [ev_apply L M (r + p) t (p + (t + r)) (by omega)]
  -- Currying, the block braiding, and the two evaluations contribute four signs.
  -- Their exponent is r * p modulo twice an integer.
  have hs : (p * (t + r)).negOnePow * ((p + t) * r).negOnePow *
      (r * p).negOnePow * ((r + p) * t).negOnePow = (r * p).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add]
    rw [show p * (t + r) + (p + t) * r + r * p + (r + p) * t =
      r * p + 2 * (p * t + p * r + r * t) by ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  simp only [smul_smul, ← mul_assoc]
  rw [hs]

/-- The full component is the raw coordinate followed by target-degree transport and
precomposition with the inner Hom-complex projection. -/
theorem component_factor (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n) :
    component K L M t r n p h =
      coordinate K L M t r p ≫
        (ihom (degreeFamily R K L p r)).map
          (eqToHom (congrArg M.X (targetIndex h))) ≫
        (MonoidalClosed.pre (proj R K L p r)).app (M.X (p + n)) := by
  have hπ (A B : CochainComplex (ModuleCat R) ℤ) (n p : ℤ) :
      (moduleComplexIso A B).hom.f n ≫ proj R A B n p = Pi.π (family A B n) p := by
    change (degreeIso R A B n).hom ≫
      ((degreeIso R A B n).inv ≫ Pi.π (family A B n) p) = _
    exact Iso.hom_inv_id_assoc _ _
  simp only [component, InternalHom.Module.iterated, HomologicalComplex.comp_f,
    Category.assoc, hπ]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro g k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change ((Pi.π (family (moduleComplex R K L) M n) p).hom
    ((((MonoidalClosed.pre (moduleComplexIso K L).inv).app M).f n).hom
      (((MonoidalClosed.Source.Iterated.map K L M).f n).hom
        ((((moduleComplexIso L M).inv ▷ K).f n).hom
          ((HomologicalComplex.ιTensorObj (moduleComplex R L M) K t r n h).hom
            (TensorProduct.tmul R g k)))))).hom φ = _
  rw [pre_apply]
  change ((Pi.π (family ((ihom K).obj L) M n) p).hom
    (((MonoidalClosed.Source.Iterated.map K L M).f n).hom
      ((((moduleComplexIso L M).inv ⊗ₘ 𝟙 K).f n).hom
        ((HomologicalComplex.ιTensorObj (moduleComplex R L M) K t r n h).hom
          (TensorProduct.tmul R g k))))).hom
            (((moduleComplexIso K L).inv.f p).hom φ) = _
  rw [tensorHom_apply (moduleComplexIso L M).inv (𝟙 K) t r n h]
  simp only [HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
  rw [map_apply]
  change _ = (eqToHom (congrArg M.X (targetIndex h))).hom
    ((r * p).negOnePow • ((proj R L M t (r + p)).hom g).hom
      (((proj R K L p r).hom φ).hom k))
  rw [map_units_smul]
  rfl

end ComponentCalculation

/-- Restricting the canonical iterated comparison to a tensor summand and an outer projection is
the corresponding full component. -/
@[simp]
theorem ι_iterated_f_proj (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n) :
    HomologicalComplex.ιTensorObj (moduleComplex R L M) K t r n h ≫
        (InternalHom.Module.iterated K L M).f n ≫
        proj R (moduleComplex R K L) M n p =
      component K L M t r n p h := rfl

/-- On a pure tensor, a raw coordinate is signed nested evaluation at one homogeneous map. -/
@[simp]
theorem coordinate_tmul_apply (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r p : ℤ) (g : (moduleComplex R L M).X t) (k : K.X r)
    (φ : degreeFamily R K L p r) :
    ModuleCat.Hom.hom
        ((coordinate K L M t r p).hom (TensorProduct.tmul R g k)) φ =
      (r * p).negOnePow •
        ModuleCat.Hom.hom ((proj R L M t (r + p)).hom g)
          (ModuleCat.Hom.hom φ k) := by
  rfl

/-- On a pure tensor and a full inner cochain, a component evaluates through the selected inner
and outer homogeneous projections. -/
@[stacks 0A60 "pure-tensor formula for the iterated Hom comparison"]
theorem component_tmul_apply (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n)
    (g : (moduleComplex R L M).X t) (k : K.X r)
    (φ : (moduleComplex R K L).X p) :
    ModuleCat.Hom.hom
        ((component K L M t r n p h).hom (TensorProduct.tmul R g k)) φ =
      (r * p).negOnePow •
        ModuleCat.Hom.hom (eqToHom (congrArg M.X (targetIndex h)))
          (ModuleCat.Hom.hom ((proj R L M t (r + p)).hom g)
            (ModuleCat.Hom.hom ((proj R K L p r).hom φ) k)) := by
  rw [component_factor]
  change (eqToHom (congrArg M.X (targetIndex h))).hom
    (((coordinate K L M t r p).hom (TensorProduct.tmul R g k)).hom
      ((proj R K L p r).hom φ)) = _
  rw [coordinate_tmul_apply]
  exact map_zsmul _ _ _

/-- On a single inner coordinate at the tensor degree, the abstract iterated-Hom comparison is
the signed nested evaluation used in the direct construction. -/
@[stacks 0A61 "diagonal coordinate of the abstract iterated Hom comparison"]
theorem component_tmul_single_apply
    (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n)
    (g : (moduleComplex R L M).X t) (k : K.X r)
    (φ : K.X r ⟶ L.X (r + p)) :
    ModuleCat.Hom.hom
        ((component K L M t r n p h).hom (TensorProduct.tmul R g k))
        (Cochain.single φ p) =
      (r * p).negOnePow •
        ModuleCat.Hom.hom (eqToHom (congrArg M.X (targetIndex h)))
          (ModuleCat.Hom.hom ((proj R L M t (r + p)).hom g)
            (ModuleCat.Hom.hom φ k)) := by
  rw [component_tmul_apply]
  rw [_root_.CochainComplex.HomComplex.proj_apply R K L p r (Cochain.single φ p),
    Cochain.single_v]

/-- A single inner coordinate whose source degree differs from the tensor degree contributes
nothing to the abstract iterated-Hom comparison. -/
theorem component_tmul_single_apply_of_ne
    (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r r' n p : ℤ) (h : t + r = n) (hrr' : r ≠ r')
    (g : (moduleComplex R L M).X t) (k : K.X r)
    (φ : K.X r' ⟶ L.X (r' + p)) :
    ModuleCat.Hom.hom
        ((component K L M t r n p h).hom (TensorProduct.tmul R g k))
        (Cochain.single φ p) = 0 := by
  rw [component_tmul_apply]
  rw [_root_.CochainComplex.HomComplex.proj_apply R K L p r (Cochain.single φ p)]
  simp only [Cochain.single_v_eq_zero _ _ _ _ _ hrr',
    ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, smul_zero]

/-- A tensor summand with zero right-hand term contributes no component to the iterated-Hom
comparison. -/
theorem component_eq_zero_of_right_isZero
    (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n) (hr : IsZero (K.X r)) :
    component K L M t r n p h = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro g k
  have hk : k = 0 := (ModuleCat.subsingleton_of_isZero hr).elim _ _
  rw [hk, TensorProduct.tmul_zero]
  change (component K L M t r n p h).hom 0 = 0
  exact map_zero _

/-- A component vanishes when its selected term of the middle complex is zero. -/
theorem component_eq_zero_of_middle_isZero
    (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n) (hp : IsZero (L.X (r + p))) :
    component K L M t r n p h = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro g k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  rw [component_tmul_apply]
  have hz : ((proj R K L p r).hom φ).hom k = 0 :=
    (ModuleCat.subsingleton_of_isZero hp).elim _ _
  simp only [hz, map_zero, smul_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- A component vanishes when its selected term of the target complex is zero. -/
theorem component_eq_zero_of_target_isZero
    (K L M : CochainComplex (ModuleCat R) ℤ)
    (t r n p : ℤ) (h : t + r = n) (hp : IsZero (M.X (p + n))) :
    component K L M t r n p h = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro g k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  exact (ModuleCat.subsingleton_of_isZero hp).elim _ _

/-- On the diagonal `q + r = p`, the braiding sign in the iterated-Hom coordinate is the sign in
the direct three-index formula. -/
@[stacks 0A61 "diagonal sign in the iterated Hom comparison"]
theorem coordinate_sign {q r p : ℤ} (h : q + r = p) :
    (r * p).negOnePow = (r + q * r).negOnePow := by
  subst p
  rw [mul_add, Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_mul_self]
  simp [mul_comm]

/-- The fixed-`r` component block packages every outer Hom-complex projection of the degree-`n`
comparison map. -/
@[stacks 0A60 "fixed-degree component block of the iterated Hom comparison"]
noncomputable def componentBlock
    (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) :
    (moduleComplex R L M).X (n - r) ⊗ K.X r ⟶
      ∏ᶜ (degreeFamily R (moduleComplex R K L) M n) :=
  HomologicalComplex.ιTensorObj (moduleComplex R L M) K
        (n - r) r n (sub_add_cancel n r) ≫
    (InternalHom.Module.iterated K L M).f n ≫
      (degreeIso R (moduleComplex R K L) M n).inv

/-- Projection from a fixed-`r` component block recovers the corresponding full component. -/
@[reassoc (attr := simp)]
theorem componentBlock_π
    (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ) :
    componentBlock K L M n r ≫
        Pi.π (degreeFamily R (moduleComplex R K L) M n) p =
      component K L M (n - r) r n p (sub_add_cancel n r) := by
  simp [componentBlock, component, proj, Category.assoc]

/-- Reassembling a component block through the Hom-complex degree decomposition is the restriction
of the iterated comparison to the corresponding tensor summand. -/
theorem componentBlock_degreeIso_hom
    (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) :
    componentBlock K L M n r ≫
        (degreeIso R (moduleComplex R K L) M n).hom =
      HomologicalComplex.ιTensorObj (moduleComplex R L M) K
          (n - r) r n (sub_add_cancel n r) ≫
        (InternalHom.Module.iterated K L M).f n := by
  simp [componentBlock, Category.assoc]

/-- The target family of the fixed-`r` raw coordinate block in total degree `n`. -/
@[stacks 0A60 "target family of an iterated Hom coordinate block"]
abbrev blockFamily (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ) :
    ModuleCat R :=
  (ihom (degreeFamily R K L p r)).obj (M.X ((r + p) + (n - r)))

/-- The fixed-`r` block packages all raw `p`-coordinates before precomposition with the inner
Hom-complex projections. -/
@[stacks 0A60 "raw coordinate block of the iterated Hom comparison"]
noncomputable def block (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) :
    (moduleComplex R L M).X (n - r) ⊗ K.X r ⟶
      ∏ᶜ (blockFamily K L M n r) :=
  Pi.lift fun p ↦ coordinate K L M (n - r) r p

/-- Projection from a fixed-`r` block recovers its raw `p`-coordinate. -/
@[reassoc (attr := simp)]
theorem block_π (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ) :
    block K L M n r ≫ Pi.π (blockFamily K L M n r) p =
      coordinate K L M (n - r) r p := by
  exact Pi.lift_π _ _

section ExplicitBlockInverse

set_option backward.isDefEq.respectTransparency false

/-- Reindex homogeneous maps by `j = r + p`.  This is the explicit input-family
identification for the raw block, with no support assumption on the family. -/
def blockInputEquiv (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) :
    (moduleComplex R L M).X (n - r) ≃ₗ[R]
      (∀ p : ℤ, L.X (r + p) ⟶ M.X ((r + p) + (n - r))) :=
  (familyLinearEquiv R L M (n - r)).symm ≪≫ₗ
    (LinearEquiv.piCongrLeft R
      (fun j : ℤ ↦ L.X j ⟶ M.X (j + (n - r))) (Equiv.addLeft r)).symm

/-- The reindexed input family reads the usual homogeneous component. -/
@[simp]
theorem blockInputEquiv_apply (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ)
    (g : (moduleComplex R L M).X (n - r)) :
    blockInputEquiv K L M n r g p = g.v (r + p) ((r + p) + (n - r)) rfl := by
  rfl

/-- Reading an assembled raw input family recovers its specified component. -/
@[simp]
theorem blockInputEquiv_symm_apply (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ)
    (g : ∀ p : ℤ, L.X (r + p) ⟶ M.X ((r + p) + (n - r))) :
    ((blockInputEquiv K L M n r).symm g).v
      (r + p) ((r + p) + (n - r)) rfl = g p := by
  exact congrFun ((blockInputEquiv K L M n r).apply_symm_apply g) p

/-- Insert a linear functional as a rank-one homogeneous map. -/
def insertFunctional (U V : ModuleCat R) (ℓ : U →ₗ[R] R) :
    V ⟶ (ihom U).obj V :=
  ModuleCat.ofHom
    { toFun := fun v ↦ ModuleCat.ofHom (ℓ.smulRight v)
      map_add' := by
        intro x y
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact smul_add (ℓ z) x y
      map_smul' := by
        intro a x
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro z
        exact smul_comm (ℓ z) a x }

@[simp]
theorem insertFunctional_apply (U V : ModuleCat R) (ℓ : U →ₗ[R] R) (v : V) (u : U) :
    ((insertFunctional U V ℓ).hom v).hom u = ℓ u • v := rfl

/-- Extract one finite-free coefficient of a complete raw block. -/
def blockCoefficient (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ)
    (ℓ : K.X r →ₗ[R] R) :
    ∏ᶜ (blockFamily K L M n r) ⟶ (moduleComplex R L M).X (n - r) :=
  ModuleCat.ofHom ((blockInputEquiv K L M n r).symm.toLinearMap.comp
    (LinearMap.pi fun p ↦ (r * p).negOnePow •
      (((MonoidalClosed.pre (insertFunctional (K.X r) (L.X (r + p)) ℓ)).app
        (M.X ((r + p) + (n - r)))).hom.comp
          (Pi.π (blockFamily K L M n r) p).hom)))

/-- Coefficient extraction is signed precomposition by the rank-one insertion. -/
@[simp]
theorem blockCoefficient_apply (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ)
    (ℓ : K.X r →ₗ[R] R) (β : (∏ᶜ (blockFamily K L M n r) : ModuleCat R)) :
    ((blockCoefficient K L M n r ℓ).hom β).v
      (r + p) ((r + p) + (n - r)) rfl =
      (r * p).negOnePow •
        (insertFunctional (K.X r) (L.X (r + p)) ℓ ≫
          (Pi.π (blockFamily K L M n r) p).hom β) := by
  exact blockInputEquiv_symm_apply K L M n r p _

/-- A specified finite free retraction supplies an explicit inverse candidate for the whole
raw block.  It uses a finite sum of coefficient cochains, with no chosen inverse or `IsIso`. -/
def blockInverseOfSplit (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) {N : ℕ}
    (f : (Fin N → R) →ₗ[R] K.X r) (g : K.X r →ₗ[R] (Fin N → R)) :
    ∏ᶜ (blockFamily K L M n r) ⟶ (moduleComplex R L M).X (n - r) ⊗ K.X r :=
  ∑ j : Fin N, blockCoefficient K L M n r ((LinearMap.proj j).comp g) ≫
    ModuleCat.ofHom ((TensorProduct.mk R ((moduleComplex R L M).X (n - r))
      (K.X r)).flip (f (Pi.single j 1)))

/-- The elementary expansion associated to a finite free retraction. -/
theorem split_sum {U : ModuleCat R} {N : ℕ}
    (f : (Fin N → R) →ₗ[R] U) (g : U →ₗ[R] (Fin N → R))
    (h : f.comp g = LinearMap.id) (x : U) :
    ∑ j : Fin N, g x j • f (Pi.single j 1) = x := by
  classical
  have hx : ∑ j : Fin N, g x j • Pi.single j (1 : R) = g x := by
    ext i
    simp [Pi.single_apply, Finset.sum_apply]
  calc
    _ = f (∑ j : Fin N, g x j • Pi.single j 1) := by simp
    _ = f (g x) := congrArg f hx
    _ = x := DFunLike.congr_fun h x

/-- Evaluating a raw block and then projecting reads the corresponding raw coordinate. -/
@[simp]
theorem block_apply_π (K L M : CochainComplex (ModuleCat R) ℤ) (n r p : ℤ)
    (x : ((moduleComplex R L M).X (n - r) ⊗ K.X r : ModuleCat R)) :
    (Pi.π (blockFamily K L M n r) p).hom ((block K L M n r).hom x) =
      (coordinate K L M (n - r) r p).hom x := by
  exact congrArg (fun f ↦ f.hom x) (block_π K L M n r p)

/-- Extracting a coefficient after the raw block returns scalar multiplication by the
functional evaluated on the tensor term. -/
theorem blockCoefficient_block_tmul (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ)
    (ℓ : K.X r →ₗ[R] R) (g : (moduleComplex R L M).X (n - r)) (k : K.X r) :
    (blockCoefficient K L M n r ℓ).hom
      ((block K L M n r).hom (TensorProduct.tmul R g k)) = ℓ k • g := by
  apply (blockInputEquiv K L M n r).injective
  funext p
  simp only [blockInputEquiv_apply, blockCoefficient_apply, block_apply_π]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro l
  change (r * p).negOnePow •
    (((coordinate K L M (n - r) r p).hom (TensorProduct.tmul R g k)).hom
      ((insertFunctional (K.X r) (L.X (r + p)) ℓ).hom l)) = _
  rw [coordinate_tmul_apply, insertFunctional_apply,
    _root_.CochainComplex.HomComplex.proj_apply R L M (n - r) (r + p) g]
  change (r * p).negOnePow • ((r * p).negOnePow •
    (g.v (r + p) ((r + p) + (n - r)) rfl).hom (ℓ k • l)) =
      ℓ k • (g.v (r + p) ((r + p) + (n - r)) rfl).hom l
  rw [map_smul]
  simp only [smul_smul, Int.units_mul_self, one_smul]

/-- The finite retraction inverse is a left inverse on the entire tensor block. -/
theorem block_comp_inverseOfSplit
    (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) {N : ℕ}
    (f : (Fin N → R) →ₗ[R] K.X r) (g : K.X r →ₗ[R] (Fin N → R))
    (h : f.comp g = LinearMap.id) :
    block K L M n r ≫ blockInverseOfSplit K L M n r f g = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro z k
  change (blockInverseOfSplit K L M n r f g).hom
    ((block K L M n r).hom (TensorProduct.tmul R z k)) = TensorProduct.tmul R z k
  simp only [blockInverseOfSplit, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  change (∑ j : Fin N, TensorProduct.tmul R
    ((blockCoefficient K L M n r ((LinearMap.proj j).comp g)).hom
      ((block K L M n r).hom (TensorProduct.tmul R z k))) (f (Pi.single j 1))) = _
  simp_rw [blockCoefficient_block_tmul]
  change (∑ j : Fin N, TensorProduct.tmul R (g k j • z) (f (Pi.single j 1))) = _
  simp_rw [TensorProduct.smul_tmul]
  rw [← TensorProduct.tmul_sum, split_sum f g h k]


/-- Evaluation on the module of homogeneous maps, as a linear map. -/
def homApply (U V : ModuleCat R) (u : U) : ((ihom U).obj V) →ₗ[R] V where
  toFun := fun φ ↦ φ.hom u
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl

/-- Rank-one insertions associated to a finite retraction reassemble every homogeneous map. -/
theorem sum_insertFunctional_of_split {U V : ModuleCat R} {N : ℕ}
    (f : (Fin N → R) →ₗ[R] U) (g : U →ₗ[R] (Fin N → R))
    (h : f.comp g = LinearMap.id) (φ : U ⟶ V) :
    ∑ j : Fin N, (insertFunctional U V ((LinearMap.proj j).comp g)).hom
      (φ.hom (f (Pi.single j 1))) = φ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro u
  change homApply U V u (∑ j : Fin N,
    (insertFunctional U V ((LinearMap.proj j).comp g)).hom
      (φ.hom (f (Pi.single j 1)))) = φ.hom u
  rw [map_sum]
  change (∑ j : Fin N, g u j • φ.hom (f (Pi.single j 1))) = φ.hom u
  calc
    _ = φ.hom (∑ j : Fin N, g u j • f (Pi.single j 1)) := by
      simp only [map_sum, map_smul]
    _ = φ.hom u := congrArg φ.hom (split_sum f g h u)

/-- The finite retraction inverse is a right inverse on the complete product of coordinates. -/
theorem inverseOfSplit_comp_block
    (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) {N : ℕ}
    (f : (Fin N → R) →ₗ[R] K.X r) (g : K.X r →ₗ[R] (Fin N → R))
    (h : f.comp g = LinearMap.id) :
    blockInverseOfSplit K L M n r f g ≫ block K L M n r = 𝟙 _ := by
  apply Pi.hom_ext
  intro p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro β
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change ((Pi.π (blockFamily K L M n r) p).hom
    ((block K L M n r).hom ((blockInverseOfSplit K L M n r f g).hom β))).hom φ =
      ((Pi.π (blockFamily K L M n r) p).hom β).hom φ
  rw [block_apply_π]
  simp only [blockInverseOfSplit, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  change ((coordinate K L M (n - r) r p).hom
    (∑ j : Fin N, TensorProduct.tmul R
      ((blockCoefficient K L M n r ((LinearMap.proj j).comp g)).hom β)
        (f (Pi.single j 1)))).hom φ = _
  change homApply (degreeFamily R K L p r) (M.X ((r + p) + (n - r))) φ
    ((coordinate K L M (n - r) r p).hom
      (∑ j : Fin N, TensorProduct.tmul R
        ((blockCoefficient K L M n r ((LinearMap.proj j).comp g)).hom β)
          (f (Pi.single j 1)))) = _
  rw [map_sum, map_sum]
  change (∑ j : Fin N, (((coordinate K L M (n - r) r p).hom
    (TensorProduct.tmul R
      ((blockCoefficient K L M n r ((LinearMap.proj j).comp g)).hom β)
        (f (Pi.single j 1)))).hom φ)) = _
  have hs (j : Fin N) :
      (r * p).negOnePow •
        (((proj R L M (n - r) (r + p)).hom
          ((blockCoefficient K L M n r ((LinearMap.proj j).comp g)).hom β)).hom
            (φ.hom (f (Pi.single j 1)))) =
      ((Pi.π (blockFamily K L M n r) p).hom β).hom
        ((insertFunctional (K.X r) (L.X (r + p)) ((LinearMap.proj j).comp g)).hom
          (φ.hom (f (Pi.single j 1)))) := by
    rw [_root_.CochainComplex.HomComplex.proj_apply, blockCoefficient_apply]
    let v : M.X ((r + p) + (n - r)) :=
      ((Pi.π (blockFamily K L M n r) p).hom β).hom
        ((insertFunctional (K.X r) (L.X (r + p)) ((LinearMap.proj j).comp g)).hom
          (φ.hom (f (Pi.single j 1))))
    change (r * p).negOnePow • ((r * p).negOnePow • v) = v
    simp only [smul_smul, Int.units_mul_self, one_smul]
  calc
    _ = ∑ j : Fin N, (r * p).negOnePow •
        (((proj R L M (n - r) (r + p)).hom
          ((blockCoefficient K L M n r ((LinearMap.proj j).comp g)).hom β)).hom
            (φ.hom (f (Pi.single j 1)))) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact coordinate_tmul_apply K L M (n - r) r p _ _ φ
    _ = ∑ j : Fin N, ((Pi.π (blockFamily K L M n r) p).hom β).hom
        ((insertFunctional (K.X r) (L.X (r + p)) ((LinearMap.proj j).comp g)).hom
          (φ.hom (f (Pi.single j 1)))) := Finset.sum_congr rfl fun j _ ↦ hs j
    _ = ((Pi.π (blockFamily K L M n r) p).hom β).hom
        (∑ j : Fin N,
          (insertFunctional (K.X r) (L.X (r + p)) ((LinearMap.proj j).comp g)).hom
            (φ.hom (f (Pi.single j 1)))) := (map_sum _ _ _).symm
    _ = _ := congrArg ((Pi.π (blockFamily K L M n r) p).hom β).hom
      (sum_insertFunctional_of_split f g h φ)

/-- The explicit whole-block inverse does not depend on the finite free retraction. -/
theorem blockInverseOfSplit_eq
    (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ) {N N' : ℕ}
    (f : (Fin N → R) →ₗ[R] K.X r) (g : K.X r →ₗ[R] (Fin N → R))
    (f' : (Fin N' → R) →ₗ[R] K.X r) (g' : K.X r →ₗ[R] (Fin N' → R))
    (h : f.comp g = LinearMap.id) (h' : f'.comp g' = LinearMap.id) :
    blockInverseOfSplit K L M n r f g = blockInverseOfSplit K L M n r f' g' := by
  calc
    _ = blockInverseOfSplit K L M n r f g ≫
        (block K L M n r ≫ blockInverseOfSplit K L M n r f' g') := by
      rw [block_comp_inverseOfSplit K L M n r f' g' h', Category.comp_id]
    _ = _ := by
      rw [← Category.assoc, inverseOfSplit_comp_block K L M n r f g h, Category.id_comp]

end ExplicitBlockInverse

/-- A finite projective tensor term makes its fixed-degree coordinate block an isomorphism. -/
@[stacks 0A60 "finite-projective block of the iterated Hom comparison"]
instance block_isIso (K L M : CochainComplex (ModuleCat R) ℤ) (n r : ℤ)
    [Module.Finite R (K.X r)] [Module.Projective R (K.X r)] :
    IsIso (block K L M n r) := by
  obtain ⟨N, f, g, hf, hg, hfg⟩ :=
    Module.Finite.exists_comp_eq_id_of_projective R (K.X r)
  exact ⟨blockInverseOfSplit K L M n r f g,
    block_comp_inverseOfSplit K L M n r f g hfg,
    inverseOfSplit_comp_block K L M n r f g hfg⟩

end CategoryTheory.CochainComplex.InternalHom.Module.Iterated
