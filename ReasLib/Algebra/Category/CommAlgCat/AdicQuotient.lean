module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Over
public import ReasLib.RingTheory.AdicAlgebraSystem

/-!
# Adic quotient systems of algebras

The quotient rings `B ⧸ I ^ n B` form a positive inverse system over the
adic quotient system of the base ring, functorially in the algebra `B`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.PNatInverseSystem

noncomputable section

universe u

namespace CommAlgCat

variable {A : Type u} [CommRing A]

/-- The quotient of an `A`-algebra by the extension of the positive power `I ^ n`. -/
abbrev adicQuotientStage (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] (n : ℕ+) :
    CommRingCat.{u} :=
  CommRingCat.of (B ⧸ (I ^ (n : ℕ)).map (algebraMap A B))

/-- The quotient-factor map of an identity index is the identity of the quotient algebra. -/
theorem adicQuotientSystem_map_id (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B]
    (i : OrderDual ℕ+) :
    CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.map_mono (AdicAlgebraSystem.pow_le_of_orderDual_hom I (𝟙 i)))) =
      𝟙 (adicQuotientStage I B (OrderDual.ofDual i)) := by
  apply CommRingCat.hom_ext
  exact Ideal.Quotient.factor_eq

/-- Quotient-factor maps of extended ideal powers compose along order-dual indices. -/
theorem adicQuotientSystem_map_comp (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B]
    {i j k : OrderDual ℕ+} (f : i ⟶ j) (g : j ⟶ k) :
    CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.map_mono (f := algebraMap A B)
        (AdicAlgebraSystem.pow_le_of_orderDual_hom I (f ≫ g)))) =
      CommRingCat.ofHom (Ideal.Quotient.factor
        (Ideal.map_mono (f := algebraMap A B)
          (AdicAlgebraSystem.pow_le_of_orderDual_hom I f))) ≫
        CommRingCat.ofHom (Ideal.Quotient.factor
          (Ideal.map_mono (f := algebraMap A B)
            (AdicAlgebraSystem.pow_le_of_orderDual_hom I g))) := by
  apply CommRingCat.hom_ext
  exact (Ideal.Quotient.factor_comp
    (Ideal.map_mono (f := algebraMap A B) (AdicAlgebraSystem.pow_le_of_orderDual_hom I f))
    (Ideal.map_mono (f := algebraMap A B) (AdicAlgebraSystem.pow_le_of_orderDual_hom I g))).symm

/-- The positive inverse system of quotients of `B` by the extended powers of `I`. -/
def adicQuotientSystem (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] :
    PNatInverseSystem CommRingCat.{u} where
  obj i := adicQuotientStage I B (OrderDual.ofDual i)
  map f := CommRingCat.ofHom (Ideal.Quotient.factor
    (Ideal.map_mono (AdicAlgebraSystem.pow_le_of_orderDual_hom I f)))
  map_id := adicQuotientSystem_map_id I B
  map_comp := adicQuotientSystem_map_comp I B

/-- The stage at `n` of the adic quotient system is the quotient by the extension of `I ^ n`. -/
theorem adicQuotientSystem_stage (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] (n : ℕ+) :
    (adicQuotientSystem I B).stage n = adicQuotientStage I B n := rfl

/-- An `A`-algebra homomorphism induces a ring homomorphism on quotients by extended powers. -/
def adicQuotientMap {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (I : Ideal A) (f : B →ₐ[A] C) (n : ℕ+) :
    B ⧸ (I ^ (n : ℕ)).map (algebraMap A B) →+* C ⧸ (I ^ (n : ℕ)).map (algebraMap A C) :=
  Ideal.quotientMap ((I ^ (n : ℕ)).map (algebraMap A C)) f.toRingHom
    (Ideal.map_le_iff_le_comap.mp (le_of_eq
      ((Ideal.map_map (algebraMap A B) f.toRingHom).trans
        (congrArg (fun hom ↦ (I ^ (n : ℕ)).map hom) f.comp_algebraMap))))

/-- The map on adic quotients sends the class of an element to the class of its image. -/
theorem adicQuotientMap_mk {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (I : Ideal A) (f : B →ₐ[A] C) (n : ℕ+) (element : B) :
    adicQuotientMap I f n (Ideal.Quotient.mk _ element) =
      Ideal.Quotient.mk _ (f element) := rfl

/-- Maps induced by an algebra homomorphism commute with quotient-system transitions. -/
theorem adicQuotientSystemMap_naturality {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (I : Ideal A) (f : B →ₐ[A] C)
    {i j : OrderDual ℕ+} (transition : i ⟶ j) :
    (adicQuotientSystem I B).map transition ≫
        CommRingCat.ofHom (adicQuotientMap I f (OrderDual.ofDual j)) =
      CommRingCat.ofHom (adicQuotientMap I f (OrderDual.ofDual i)) ≫
        (adicQuotientSystem I C).map transition := by
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext x
  rfl

/-- The natural transformation on adic quotient systems induced by an algebra homomorphism. -/
def adicQuotientSystemMap {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (I : Ideal A) (f : B →ₐ[A] C) :
    adicQuotientSystem I B ⟶ adicQuotientSystem I C where
  app i := CommRingCat.ofHom (adicQuotientMap I f (OrderDual.ofDual i))
  naturality := fun {_ _} transition ↦ adicQuotientSystemMap_naturality I f transition

/-- Components of the induced natural transformation are the induced quotient maps. -/
theorem adicQuotientSystemMap_app {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (I : Ideal A) (f : B →ₐ[A] C) (n : ℕ+) :
    (adicQuotientSystemMap I f).app (OrderDual.toDual n) =
      CommRingCat.ofHom (adicQuotientMap I f n) := rfl

/-- Quotient structure maps induced by `algebraMap` commute with the transition maps. -/
theorem adicQuotientStructure_naturality (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B]
    {i j : OrderDual ℕ+} (transition : i ⟶ j) :
    (AdicAlgebraSystem.quotientSystem I).map transition ≫
        CommRingCat.ofHom (Ideal.quotientMap
          ((I ^ ((OrderDual.ofDual j : ℕ+) : ℕ)).map (algebraMap A B))
          (algebraMap A B) Ideal.le_comap_map) =
      CommRingCat.ofHom (Ideal.quotientMap
        ((I ^ ((OrderDual.ofDual i : ℕ+) : ℕ)).map (algebraMap A B))
        (algebraMap A B) Ideal.le_comap_map) ≫
          (adicQuotientSystem I B).map transition := by
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext x
  rfl

/-- The natural transformation from the base quotient tower induced by the algebra structure. -/
def adicQuotientStructure (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] :
    AdicAlgebraSystem.quotientSystem I ⟶ adicQuotientSystem I B where
  app i := CommRingCat.ofHom (Ideal.quotientMap
    ((I ^ ((OrderDual.ofDual i : ℕ+) : ℕ)).map (algebraMap A B))
    (algebraMap A B) Ideal.le_comap_map)
  naturality := fun {_ _} transition ↦ adicQuotientStructure_naturality I B transition

/-- The quotient system of an algebra as an object under the adic quotient tower of its base. -/
def adicQuotientUnder (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] :
    Under (AdicAlgebraSystem.quotientSystem I) :=
  Under.mk (adicQuotientStructure I B)

/-- Stages of the quotient under-object are quotients by the extended powers of the ideal. -/
theorem adicQuotientUnder_stage (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B] (n : ℕ+) :
    (adicQuotientUnder I B).right.stage n = adicQuotientStage I B n := rfl

/-- The induced natural transformation on quotient systems commutes with the base structure. -/
theorem adicQuotientUnderMap_w {B C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (I : Ideal A) (f : B →ₐ[A] C) :
    adicQuotientStructure I B ≫ adicQuotientSystemMap I f =
      adicQuotientStructure I C := by
  apply NatTrans.ext
  funext i
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext x
  exact congrArg (Ideal.Quotient.mk _) (f.commutes x)

/-- An algebra homomorphism induces a morphism of quotient systems over the base tower. -/
def adicQuotientUnderMap {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (I : Ideal A) (f : B →ₐ[A] C) :
    adicQuotientUnder I B ⟶ adicQuotientUnder I C :=
  Under.homMk (adicQuotientSystemMap I f) (adicQuotientUnderMap_w I f)

/-- Finite type of the special fiber implies finite type of every positive adic quotient. -/
instance finiteType_quotientStage (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B]
    [Algebra.FiniteType (A ⧸ I) (B ⧸ I.map (algebraMap A B))] (n : ℕ+) :
    Algebra.FiniteType (A ⧸ I ^ (n : ℕ)) (B ⧸ (I ^ (n : ℕ)).map (algebraMap A B)) := by
  classical
  let S := B ⧸ (I ^ (n : ℕ)).map (algebraMap A B)
  letI : Algebra.FiniteType A (B ⧸ I.map (algebraMap A B)) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType A (A ⧸ I))
      (inferInstance : Algebra.FiniteType (A ⧸ I) (B ⧸ I.map (algebraMap A B)))
  have hle : (I ^ (n : ℕ)).map (algebraMap A B) ≤ I.map (algebraMap A B) :=
    Ideal.map_mono (Ideal.pow_le_self n.ne_zero)
  let q : S →ₐ[A] B ⧸ I.map (algebraMap A B) := Ideal.Quotient.factorₐ A hle
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective hle
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType A (B ⧸ I.map (algebraMap A B))).out
  obtain ⟨t, -, ht⟩ := (Finset.subset_set_image_iff
    (s := Set.univ) (t := s) (f := q)).mp (by
      intro b _
      obtain ⟨x, hx⟩ := hq b
      exact ⟨x, Set.mem_univ _, hx⟩)
  let N := Algebra.adjoin A (t : Set S)
  have hmap : N.map q = ⊤ := by
    dsimp [N]
    rw [AlgHom.map_adjoin, ← Finset.coe_image, ht]
    exact hs
  have hker : RingHom.ker q.toRingHom = I.map (algebraMap A S) := by
    change RingHom.ker q.toRingHom =
      I.map ((Ideal.Quotient.mk _).comp (algebraMap A B))
    rw [← Ideal.map_map]
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (I.map (algebraMap A B)) b = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_quotient_iff_mem_sup, sup_eq_left.mpr hle]
  have hbase : (⊤ : Submodule A S) ≤ N.toSubmodule ⊔ I • (⊤ : Submodule A S) := by
    intro x _
    have hx : q x ∈ N.map q := by rw [hmap]; trivial
    obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.mp hx
    refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, by abel⟩
    rw [Ideal.smul_top_eq_map]
    change x - y ∈ I.map (algebraMap A S)
    rw [← hker, RingHom.mem_ker]
    change q (x - y) = 0
    rw [map_sub, hyx, sub_self]
  have hpow : ∀ k : ℕ, (⊤ : Submodule A S) ≤ N.toSubmodule ⊔ I ^ k • (⊤ : Submodule A S) := by
    intro k
    induction k with
    | zero => rw [Submodule.pow_zero, one_smul, sup_top_eq]
    | succ k ih =>
      calc
        (⊤ : Submodule A S) ≤ N.toSubmodule ⊔ I ^ k • (⊤ : Submodule A S) := ih
        _ ≤ N.toSubmodule ⊔ I ^ k • (N.toSubmodule ⊔ I • (⊤ : Submodule A S)) :=
          sup_le_sup_left (Submodule.smul_mono le_rfl hbase) N.toSubmodule
        _ = N.toSubmodule ⊔ I ^ (k + 1) • (⊤ : Submodule A S) := by
          rw [Submodule.smul_sup, ← Submodule.mul_smul, ← Submodule.pow_succ,
            ← sup_assoc, sup_eq_left.mpr (Submodule.smul_le_right : I ^ k • N.toSubmodule ≤ N.toSubmodule)]
  have hzero : I ^ (n : ℕ) • (⊤ : Submodule A S) = ⊥ := by
    rw [Ideal.smul_top_eq_map]
    change ((I ^ (n : ℕ)).map
      ((Ideal.Quotient.mk _).comp (algebraMap A B))).restrictScalars A = ⊥
    rw [← Ideal.map_map, Ideal.map_quotient_self]
    rfl
  have hN : N = ⊤ := by
    apply Subalgebra.toSubmodule.injective
    apply top_unique
    have hn := hpow (n : ℕ)
    rw [hzero, sup_bot_eq] at hn
    exact hn
  letI : Algebra.FiniteType A S := ⟨t, hN⟩
  exact Algebra.FiniteType.of_restrictScalars_finiteType A (A ⧸ I ^ (n : ℕ)) S

/-- The stage structure maps of an algebra with finite-type special fiber are of finite type. -/
theorem finiteType_stageAlgebraMap (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B]
    [Algebra.FiniteType (A ⧸ I) (B ⧸ I.map (algebraMap A B))] (n : ℕ+) :
    (AdicAlgebraSystem.stageAlgebraMap I (adicQuotientUnder I B) n).FiniteType := by
  have h := (RingHom.finiteType_algebraMap (A := A ⧸ I ^ (n : ℕ))
    (B := B ⧸ (I ^ (n : ℕ)).map (algebraMap A B))).mpr (finiteType_quotientStage I B n)
  exact h

/-- An algebra with finite-type special fiber has a finite-type adic quotient system. -/
instance instIsObjectAdicQuotientUnder (I : Ideal A) (B : Type u) [CommRing B] [Algebra A B]
    [Algebra.FiniteType (A ⧸ I) (B ⧸ I.map (algebraMap A B))] :
    AdicAlgebraSystem.IsObject I (adicQuotientUnder I B) := by
  refine ⟨finiteType_stageAlgebraMap I B, ?_⟩
  intro n
  have hJ : (I ^ (n : ℕ)).map
      (algebraMap A ((adicQuotientUnder I B).right.stage (n + 1))) =
      ((I ^ (n : ℕ)).map (algebraMap A B)).map
        (Ideal.Quotient.mk ((I ^ ((n + 1 : ℕ+) : ℕ)).map (algebraMap A B))) := by
    rw [Ideal.map_map]
    congr 1
  let e := (Ideal.quotEquivOfEq hJ).trans
    (DoubleQuot.quotQuotEquivQuotOfLE
      (Ideal.map_mono (f := algebraMap A B)
        (Ideal.pow_le_pow_right (Nat.le_succ (n : ℕ)))))
  have h : AdicAlgebraSystem.stepQuotientHom I (adicQuotientUnder I B) n =
      e.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply Ideal.Quotient.ringHom_ext
    ext b
    rfl
  rw [h]
  exact e.bijective

end CommAlgCat
