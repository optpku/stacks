module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.Data.W.Cardinal
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.LinearCombination

/-!
# The category of Henselian pairs

Commutative-ring pairs `(A, I)` form a category via their quotient arrows. Henselian pairs
form a full subcategory, and a left adjoint to its inclusion supplies Henselization objects,
their underlying rings and ideals, and natural unit maps.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

/-- A commutative ring equipped with a distinguished ideal. -/
@[stacks 0A02 "category of ring pairs"]
def RingPairCat : Type (u + 1) :=
  Σ R : CommRingCat.{u}, Ideal R

namespace RingPairCat

/-- The underlying commutative ring of a ring pair. -/
abbrev ring (X : RingPairCat.{u}) : CommRingCat.{u} := X.1

/-- The distinguished ideal of a ring pair. -/
def ideal (X : RingPairCat.{u}) : Ideal X.ring := X.2

/-- Pair a commutative ring with a distinguished ideal. -/
abbrev mk (ring : CommRingCat.{u}) (ideal : Ideal ring) : RingPairCat.{u} :=
  ⟨ring, ideal⟩

/-- The quotient arrow `A ⟶ A ⧸ I` attached to a ring pair `(A, I)`. -/
@[stacks 0A02 "quotient arrow of a ring pair"]
def quotientArrow (X : RingPairCat.{u}) : Arrow CommRingCat.{u} :=
  Arrow.mk
    (show X.ring ⟶ CommRingCat.of (X.ring ⧸ X.ideal) from
      CommRingCat.ofHom (Ideal.Quotient.mk X.ideal))

/-- Morphisms of ring pairs are the morphisms induced from their quotient arrows. -/
@[stacks 0A02 "category structure on ring pairs", instance]
instance : Category RingPairCat.{u} :=
  inferInstanceAs (Category (InducedCategory (Arrow CommRingCat.{u}) quotientArrow))

/-- The underlying ring homomorphism of a morphism of ring pairs. -/
@[stacks 0A02 "underlying ring homomorphism of a pair morphism"]
abbrev ringHom {X Y : RingPairCat.{u}} (f : X ⟶ Y) : X.ring →+* Y.ring :=
  f.hom.left.hom

/-- The object property defining Henselian pairs. -/
@[stacks 0A02 "Henselian-pair object property"]
def henselianPairProperty : ObjectProperty RingPairCat.{u} :=
  fun X ↦ HenselianRing X.ring X.ideal

/-- The full subcategory of Henselian ring pairs. -/
@[stacks 0A02 "category of Henselian pairs"]
abbrev HenselianPairCat := henselianPairProperty.FullSubcategory

/-- The inclusion of Henselian pairs into all ring pairs. -/
@[stacks 0A02 "inclusion of Henselian pairs"]
abbrev henselianPairInclusion : HenselianPairCat.{u} ⥤ RingPairCat.{u} :=
  henselianPairProperty.ι

/-- The chosen Henselization of a ring pair supplied by the left adjoint. -/
@[stacks 0A02 "chosen Henselization of a pair"]
abbrev henselization (X : RingPairCat.{u}) [henselianPairInclusion.IsRightAdjoint] :
    HenselianPairCat.{u} :=
  henselianPairInclusion.leftAdjoint.obj X

/-- The underlying ring pair of the chosen Henselization. -/
@[stacks 0A02 "underlying pair of the chosen Henselization"]
abbrev henselizationPair (X : RingPairCat.{u}) [henselianPairInclusion.IsRightAdjoint] :
    RingPairCat.{u} :=
  henselianPairInclusion.obj (henselization X)

/-- The underlying commutative ring of the chosen Henselization. -/
@[stacks 0A02 "Henselization ring"]
abbrev henselizationRing (X : RingPairCat.{u}) [henselianPairInclusion.IsRightAdjoint] :
    CommRingCat.{u} :=
  (henselizationPair X).ring

/-- The distinguished ideal of the chosen Henselization. -/
@[stacks 0A02 "Henselization ideal"]
abbrev henselizationIdeal (X : RingPairCat.{u}) [henselianPairInclusion.IsRightAdjoint] :
    Ideal (henselizationRing X) :=
  (henselizationPair X).ideal

/-- The canonical ring map from a pair to its chosen Henselization. -/
@[stacks 0A02 "unit map to pair Henselization"]
abbrev toHenselization (X : RingPairCat.{u}) [henselianPairInclusion.IsRightAdjoint] :
    X.ring →+* henselizationRing X :=
  ((Adjunction.ofIsRightAdjoint henselianPairInclusion).unit.app X).hom.left.hom

/-- The map between chosen Henselization objects induced by a morphism of pairs. -/
@[stacks 0A02 "functorial map on chosen Henselization objects"]
abbrev henselizationMap {X Y : RingPairCat.{u}} (f : X ⟶ Y)
    [henselianPairInclusion.IsRightAdjoint] :
    henselization X ⟶ henselization Y :=
  henselianPairInclusion.leftAdjoint.map f

/-- The underlying ring map between chosen Henselizations induced by a morphism of pairs. -/
@[stacks 0A02 "functorial map on Henselization rings"]
abbrev henselizationRingMap {X Y : RingPairCat.{u}} (f : X ⟶ Y)
    [henselianPairInclusion.IsRightAdjoint] :
    henselizationRing X →+* henselizationRing Y :=
  ringHom <| henselianPairInclusion.map (henselizationMap f)

/-- Naturality of the unit map to pair Henselization on underlying rings. -/
theorem toHenselization_naturality {X Y : RingPairCat.{u}} (f : X ⟶ Y)
    [henselianPairInclusion.IsRightAdjoint] :
    (toHenselization Y).comp (ringHom f) =
      (henselizationRingMap f).comp (toHenselization X) := sorry

/-- The chosen Henselization ring carries its canonical algebra structure over the source ring. -/
@[stacks 0A02 "algebra structure on the chosen Henselization ring", instance]
instance henselizationRing_algebra (X : RingPairCat.{u})
    [henselianPairInclusion.IsRightAdjoint] :
    Algebra X.ring (henselizationRing X) :=
  (toHenselization X).toAlgebra

/-- The ring pair attached to an ideal of a commutative ring. -/
@[stacks 0A02 "ring pair attached to an ideal"]
abbrev pairOfIdeal {A : Type u} [CommRing A] (I : Ideal A) : RingPairCat.{u} :=
  RingPairCat.mk (CommRingCat.of A) I

/-- A chosen Henselization of `(A, I)` carries its canonical `A`-algebra structure. -/
@[stacks 0A02 "algebra structure on the Henselization of an ideal pair", instance]
instance pairOfIdeal_henselizationRing_algebra {A : Type u} [CommRing A] (I : Ideal A)
    [henselianPairInclusion.IsRightAdjoint] :
    Algebra A (henselizationRing (pairOfIdeal I)) :=
  (toHenselization (pairOfIdeal I)).toAlgebra

section PairMap

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (I : Ideal A) (J : Ideal B)

/-- The quotient square attached to an algebra map carrying `I` into `J` commutes. -/
theorem pairOfIdeal_hom_square (hIJ : I ≤ Ideal.comap (algebraMap A B) J) :
    CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) =
      CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        CommRingCat.ofHom (Ideal.quotientMap J (algebraMap A B) hIJ) := sorry

/-- The quotient square attached to a ring homomorphism carrying `I` into `J` commutes. -/
theorem pairOfIdeal_hom_square_of_ringHom {A B : Type u} [CommRing A] [CommRing B]
    (I : Ideal A) (J : Ideal B) (f : A →+* B) (hIJ : I ≤ Ideal.comap f J) :
    CommRingCat.ofHom f ≫ CommRingCat.ofHom (Ideal.Quotient.mk J) =
      CommRingCat.ofHom (Ideal.Quotient.mk I) ≫
        CommRingCat.ofHom (Ideal.quotientMap J f hIJ) := sorry

/-- The morphism of ring pairs induced by an algebra map carrying `I` into `J`. -/
@[stacks 0A02 "morphism between ideal pairs"]
abbrev pairOfIdealMap (hIJ : I ≤ Ideal.comap (algebraMap A B) J) :
    pairOfIdeal I ⟶ pairOfIdeal J :=
  InducedCategory.homMk <|
    Arrow.homMk'
      (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (Ideal.quotientMap J (algebraMap A B) hIJ))
      (by
        ext x
        rfl)

end PairMap

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of ring pairs is determined by its underlying ring homomorphism. -/
theorem hom_ext {X Y : RingPairCat.{u}} {f g : X ⟶ Y}
    (hfg : ringHom f = ringHom g) :
    f = g := by
  apply InducedCategory.hom_ext
  apply Arrow.hom_ext _ _ (CommRingCat.hom_ext hfg)
  ext q
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hf := congrArg (fun k : X.ring ⟶ CommRingCat.of (Y.ring ⧸ Y.ideal) => k x) f.hom.w
  have hg := congrArg (fun k : X.ring ⟶ CommRingCat.of (Y.ring ⧸ Y.ideal) => k x) g.hom.w
  change Ideal.Quotient.mk Y.ideal (ringHom f x) =
    f.hom.right.hom (Ideal.Quotient.mk X.ideal x) at hf
  change Ideal.Quotient.mk Y.ideal (ringHom g x) =
    g.hom.right.hom (Ideal.Quotient.mk X.ideal x) at hg
  rw [← hf, ← hg, hfg]

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of ring pairs carries the distinguished source ideal into the target ideal. -/
theorem ringHom_ideal_le_comap {X Y : RingPairCat.{u}} (f : X ⟶ Y) :
    X.ideal ≤ Ideal.comap (ringHom f) Y.ideal := by
  intro x hx
  change ringHom f x ∈ Y.ideal
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  have hf := congrArg (fun k : X.ring ⟶ CommRingCat.of (Y.ring ⧸ Y.ideal) => k x) f.hom.w
  change Ideal.Quotient.mk Y.ideal (ringHom f x) =
    f.hom.right.hom (Ideal.Quotient.mk X.ideal x) at hf
  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hx, map_zero] at hf
  exact hf

/-- Forget the distinguished ideal. -/
def forgetRing : RingPairCat.{u} ⥤ CommRingCat.{u} where
  obj := ring
  map f := f.hom.left

/-- A ring homomorphism preserving the distinguished ideals defines a pair morphism. -/
def homOfRingHom {X Y : RingPairCat.{u}} (f : X.ring →+* Y.ring)
    (hf : X.ideal ≤ Ideal.comap f Y.ideal) : X ⟶ Y :=
  InducedCategory.homMk <|
    Arrow.homMk' (CommRingCat.ofHom f)
      (CommRingCat.ofHom (Ideal.quotientMap Y.ideal f hf)) (by ext; rfl)

open Limits

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
/-- A simple root has at most one lift in its residue class modulo a Jacobson ideal. -/
theorem simpleRoot_unique {R : Type*} [CommRing R] (I : Ideal R)
    (hI : I ≤ Ideal.jacobson ⊥) (f : R[X]) (a₀ a b : R)
    (hu : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)))
    (ha : f.eval a = 0) (hb : f.eval b = 0)
    (haI : a - a₀ ∈ I) (hbI : b - a₀ ∈ I) : a = b := by
  letI := isLocalHom_of_le_jacobson_bot I hI
  have hder : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a)) := by
    convert hu using 1
    exact SModEq.def.mp ((SModEq.sub_mem.mpr haI).eval _)
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add f a (b - a)
  have hd : b - a ∈ I := by simpa using I.sub_mem hbI haI
  have hv : IsUnit (c * (b - a) + f.derivative.eval a) := by
    apply IsUnit.of_map (Ideal.Quotient.mk I)
    simpa [map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr (I.mul_mem_left c hd)] using hder
  have hz : (c * (b - a) + f.derivative.eval a) * (b - a) = 0 := by
    rw [show a + (b - a) = b by ring, ha, hb] at hc
    linear_combination hc
  exact (sub_eq_zero.mp (hv.mul_left_cancel (by simpa using hz))).symm

set_option backward.isDefEq.respectTransparency false in
/-- Henselianity of a ring pair is invariant under isomorphisms of ring pairs. -/
theorem henselianPairProperty_of_iso {X Y : RingPairCat.{u}} (e : X ≅ Y)
    (hX : henselianPairProperty X) : henselianPairProperty Y := by
  let f := ringHom e.hom
  let g := ringHom e.inv
  have fg (y : Y.ring) : f (g y) = y :=
    congrArg (fun k : Y ⟶ Y => ringHom k y) e.inv_hom_id
  have gf (x : X.ring) : g (f x) = x :=
    congrArg (fun k : X ⟶ X => ringHom k x) e.hom_inv_id
  have hf := ringHom_ideal_le_comap e.hom
  have hg := ringHom_ideal_le_comap e.inv
  change HenselianRing Y.ring Y.ideal
  constructor
  · intro y hy
    rw [Ideal.mem_jacobson_bot]
    intro z
    have hu := Ideal.mem_jacobson_bot.mp (hX.jac (hg hy)) (g z)
    have hh : IsUnit (f (g y * g z + 1)) := hu.map f
    simpa only [map_add, map_mul, map_one, fg] using hh
  · intro p hp y hy hu
    have hzero : (p.map g).eval (g y) ∈ X.ideal := by
      rw [Polynomial.eval_map_apply]
      exact hg hy
    have hunit : IsUnit (Ideal.Quotient.mk X.ideal
        ((p.map g).derivative.eval (g y))) := by
      let q := Ideal.quotientMap X.ideal g hg
      simpa [q, Polynomial.derivative_map, Polynomial.eval_map_apply] using hu.map q
    obtain ⟨a, ha, haI⟩ := hX.is_henselian (p.map g) (hp.map _) (g y) hzero hunit
    refine ⟨f a, ?_, ?_⟩
    · have hh := congrArg f ha
      have hmap : (p.map g).map f = p := by
        have hfg : f.comp g = RingHom.id _ := RingHom.ext fg
        rw [Polynomial.map_map, hfg, Polynomial.map_id]
      simpa only [Polynomial.IsRoot, ← Polynomial.eval_map_apply, hmap, map_zero] using hh
    · have hh : f (a - g y) ∈ Y.ideal := hf haI
      simpa only [map_sub, fg] using hh

instance henselianPairProperty_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms henselianPairProperty where
  of_iso e hX := henselianPairProperty_of_iso e hX

section Limits

variable {J : Type u} [Category.{u} J] (F : J ⥤ RingPairCat.{u})

/-- The limit ideal consists of the compatible tuples lying in every component ideal. -/
def limitIdeal : Ideal (limit (F ⋙ forgetRing) : CommRingCat.{u}).carrier :=
  ⨅ j, Ideal.comap (limit.π (F ⋙ forgetRing) j).hom (F.obj j).ideal

/-- The limit cone of pairs: take the ring limit and the intersection of inverse-image ideals. -/
def pairLimitCone : Cone F where
  pt := mk (limit (F ⋙ forgetRing)) (limitIdeal F)
  π :=
    { app := fun j => homOfRingHom (limit.π (F ⋙ forgetRing) j).hom (iInf_le _ j)
      naturality := by
        intro i j f
        apply hom_ext
        exact congrArg CommRingCat.Hom.hom (limit.w (F ⋙ forgetRing) f).symm }

set_option backward.isDefEq.respectTransparency false in
/-- The universal map into the ring limit preserves the componentwise limit ideal. -/
theorem limit_lift_ideal (s : Cone F) :
    s.pt.ideal ≤ Ideal.comap
      (limit.lift (F ⋙ forgetRing) (forgetRing.mapCone s)).hom (limitIdeal F) := by
  intro x hx
  change (limit.lift (F ⋙ forgetRing) (forgetRing.mapCone s)).hom x ∈ limitIdeal F
  simp only [limitIdeal, Submodule.mem_iInf]
  intro j
  change (limit.π (F ⋙ forgetRing) j).hom
    ((limit.lift (F ⋙ forgetRing) (forgetRing.mapCone s)).hom x) ∈ (F.obj j).ideal
  have h := congrArg (fun k : s.pt.ring ⟶ (F.obj j).ring => k x)
    (limit.lift_π (forgetRing.mapCone s) j)
  change (limit.π (F ⋙ forgetRing) j).hom
    ((limit.lift (F ⋙ forgetRing) (forgetRing.mapCone s)).hom x) =
      ringHom (s.π.app j) x at h
  rw [h]
  exact ringHom_ideal_le_comap (s.π.app j) hx

/-- The explicit pair cone satisfies the limit universal property. -/
def pairLimitConeIsLimit : IsLimit (pairLimitCone F) where
  lift s := homOfRingHom
    (limit.lift (F ⋙ forgetRing) (forgetRing.mapCone s)).hom (limit_lift_ideal F s)
  fac s j := by
    apply hom_ext
    exact congrArg CommRingCat.Hom.hom (limit.lift_π (forgetRing.mapCone s) j)
  uniq s m hm := by
    apply hom_ext
    apply congrArg CommRingCat.Hom.hom
    apply limit.hom_ext
    intro j
    exact (congrArg (fun f => f.hom.left) (hm j)).trans
      (limit.lift_π (forgetRing.mapCone s) j).symm

instance : HasLimitsOfShape J RingPairCat.{u} where
  has_limit F := ⟨⟨pairLimitCone F, pairLimitConeIsLimit F⟩⟩

/-- Compatible elements lift uniquely to the underlying ring limit. -/
theorem ringLimit_tuple (x : ∀ j, (F.obj j).ring)
    (hx : ∀ {i j} (f : i ⟶ j), ringHom (F.map f) (x i) = x j) :
    ∃! a : (limit (F ⋙ forgetRing) : CommRingCat),
      ∀ j, (limit.π (F ⋙ forgetRing) j).hom a = x j := by
  exact (Types.isLimit_iff _).mp
    ⟨isLimitOfPreserves (forget CommRingCat) (limit.isLimit (F ⋙ forgetRing))⟩
    x (fun f => hx f)

/-- Ring-limit projections jointly distinguish elements, including for an empty diagram. -/
theorem ringLimit_ext (a b : (limit (F ⋙ forgetRing) : CommRingCat))
    (h : ∀ j, (limit.π (F ⋙ forgetRing) j).hom a =
      (limit.π (F ⋙ forgetRing) j).hom b) : a = b := by
  have ht (i j) (f : i ⟶ j) :
      ringHom (F.map f) ((limit.π (F ⋙ forgetRing) i).hom b) =
        (limit.π (F ⋙ forgetRing) j).hom b :=
    congrArg (fun k : limit (F ⋙ forgetRing) ⟶ (F.obj j).ring => k b)
      (limit.w (F ⋙ forgetRing) f)
  obtain ⟨c, hc, hu⟩ := ringLimit_tuple F _ (fun f => ht _ _ f)
  exact (hu a h).trans (hu b (fun _ => rfl)).symm

set_option backward.isDefEq.respectTransparency false in
open Polynomial in
/-- Henselianity of the explicitly constructed cone point. -/
theorem henselianPairProperty_pairLimitCone (hF : ∀ j, henselianPairProperty (F.obj j)) :
    henselianPairProperty (pairLimitCone F).pt := by
  let R := (limit (F ⋙ forgetRing) : CommRingCat)
  let π (j) : R →+* (F.obj j).ring := (limit.π (F ⋙ forgetRing) j).hom
  have nat (i j) (f : i ⟶ j) (x : R) : ringHom (F.map f) (π i x) = π j x :=
    congrArg (fun k : limit (F ⋙ forgetRing) ⟶ (F.obj j).ring => k x)
      (limit.w (F ⋙ forgetRing) f)
  have mem (x : R) : x ∈ limitIdeal F ↔ ∀ j, π j x ∈ (F.obj j).ideal := by
    simp [limitIdeal, π, Ideal.mem_comap]
  change HenselianRing R (limitIdeal F)
  constructor
  · intro x hx
    rw [Ideal.mem_jacobson_bot]
    intro y
    have hu (j) : IsUnit (π j (x * y + 1)) := by
      simpa using (Ideal.mem_jacobson_bot.mp ((hF j).jac ((mem x).mp hx j))) (π j y)
    choose v hv using fun j => (isUnit_iff_exists_inv.mp (hu j))
    have compat {i j} (f : i ⟶ j) : ringHom (F.map f) (v i) = v j := by
      have hvi : π j (x * y + 1) * ringHom (F.map f) (v i) = 1 := by
        rw [← nat i j f, ← map_mul, hv i, map_one]
      exact (hu j).mul_left_cancel (hvi.trans (hv j).symm)
    obtain ⟨v', hv', -⟩ := ringLimit_tuple F v (fun f => compat f)
    change ∀ j, π j v' = v j at hv'
    apply isUnit_iff_exists_inv.mpr
    refine ⟨v', ringLimit_ext F _ _ (fun j => ?_)⟩
    change π j ((x * y + 1) * v') = π j 1
    simpa only [map_mul, map_one, hv' j] using hv j
  · intro f hf a₀ hzero hunit
    change IsUnit (Ideal.Quotient.mk (limitIdeal F) (f.derivative.eval a₀)) at hunit
    have component_unit (j) : IsUnit (Ideal.Quotient.mk (F.obj j).ideal
        ((f.map (π j)).derivative.eval (π j a₀))) := by
      rw [derivative_map, eval_map_apply]
      let q := Ideal.quotientMap (F.obj j).ideal (π j) (I := limitIdeal F) (iInf_le _ j)
      have hh := hunit.map q
      change IsUnit (Ideal.Quotient.mk (F.obj j).ideal (π j (f.derivative.eval a₀))) at hh
      exact hh
    have roots (j) : ∃ a : (F.obj j).ring,
        (f.map (π j)).IsRoot a ∧ a - π j a₀ ∈ (F.obj j).ideal := by
      apply (hF j).is_henselian (f.map (π j)) (hf.map _) (π j a₀)
      · simpa only [eval_map_apply] using (mem _).mp hzero j
      · exact component_unit j
    choose a ha haI using roots
    have compat {i j} (g : i ⟶ j) : ringHom (F.map g) (a i) = a j := by
      let φ := ringHom (F.map g)
      have hmap : (f.map (π i)).map φ = f.map (π j) := by
        rw [map_map]
        congr 1
        ext x
        exact nat i j g x
      apply simpleRoot_unique (F.obj j).ideal (hF j).jac (f.map (π j))
        (π j a₀) (φ (a i)) (a j)
      · exact component_unit j
      · have hh := congrArg φ (ha i)
        simpa only [IsRoot, ← eval_map_apply, hmap, map_zero] using hh
      · exact ha j
      · rw [← nat i j g a₀, ← map_sub]
        exact ringHom_ideal_le_comap (F.map g) (haI i)
      · exact haI j
    obtain ⟨a', ha', -⟩ := ringLimit_tuple F a (fun g => compat g)
    change ∀ j, π j a' = a j at ha'
    refine ⟨a', ?_, (mem _).mpr (fun j => ?_)⟩
    · change f.eval a' = 0
      apply ringLimit_ext F _ 0
      intro j
      change π j (f.eval a') = π j 0
      simpa only [IsRoot, map_zero, ← eval_map_apply, ha' j] using ha j
    · simpa only [map_sub, ha' j] using haI j

end Limits

/-! ### Henselianity of the explicit pair limit -/

/-- The explicit limit pair of a diagram of Henselian pairs is Henselian.

Inverses assemble uniquely in the Jacobson condition; uniqueness of simple-root lifts makes the
component roots compatible, so they lift to the ring limit. -/
theorem henselianPairProperty_strictLimit {J : Type u} [Category.{u} J]
    (F : J ⥤ RingPairCat.{u})
    (hF : ∀ j, henselianPairProperty (F.obj j)) :
    henselianPairProperty (limit F) := by
  exact henselianPairProperty_of_iso
    ((pairLimitConeIsLimit F).conePointUniqueUpToIso (limit.isLimit F))
    (henselianPairProperty_pairLimitCone F hF)

/-- Henselian pairs are closed under limits of every small shape. -/
theorem henselianPairProperty_limitsOfShape_le {J : Type u} [Category.{u} J] :
    henselianPairProperty.{u}.limitsOfShape J ≤ henselianPairProperty.{u} := by
  intro X ⟨h⟩
  exact henselianPairProperty_of_iso
    ((pairLimitConeIsLimit h.diag).conePointUniqueUpToIso h.isLimit)
    (henselianPairProperty_pairLimitCone h.diag h.prop_diag_obj)

instance henselianPairProperty_closedUnderLimits {J : Type u} [Category.{u} J] :
    ObjectProperty.IsClosedUnderLimitsOfShape henselianPairProperty.{u} J :=
  ⟨henselianPairProperty_limitsOfShape_le⟩

instance : HasLimits RingPairCat.{u} where
  has_limits_of_shape _ _ := inferInstance

/-- The inclusion creates small limits using the proved closure property. -/
instance henselianPairInclusion_createsLimits : CreatesLimits henselianPairInclusion.{u} where
  CreatesLimitsOfShape := fun {_ _} => inferInstance

/-- The inclusion preserves small limits. -/
instance henselianPairInclusion_preservesLimits : PreservesLimits henselianPairInclusion.{u} :=
  preservesLimits_of_createsLimits_and_hasLimits henselianPairInclusion

/-! ### Small Henselian subpairs

Finite expression trees implement iteration of ring operations, unit inverses, and simple-root
lifts. Their labels depend only on the source ring, not on the receiving Henselian pair. -/

/-- The finite arities of the ring, inverse, root-lifting, and source-generator operations. -/
def henselianClosureOperands (A : Type u) : (Fin 6 ⊕ ℕ) ⊕ A → Type
  | .inl (.inl 0) => Bool -- addition
  | .inl (.inl 1) => Bool -- multiplication
  | .inl (.inl 2) => Unit -- negation
  | .inl (.inl 3) => Unit -- unit inverse (zero on nonunits)
  | .inl (.inl 4) => Empty -- zero
  | .inl (.inl 5) => Empty -- one
  | .inl (.inr n) => Fin (n + 1) -- n coefficients and an approximate root
  | .inr _ => Empty -- the image of a source element

/-- Finite expressions used to generate a Henselian subpair from a source ring. -/
abbrev HenselianClosureTerm (A : Type u) := WType (henselianClosureOperands A)

/-- Reconstruct a polynomial from a finite coefficient vector. -/
def henselianClosurePolynomial {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    Polynomial R := ∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ i.val

private theorem henselianClosurePolynomial_coeff (R : Type*) [CommRing R] (p : Polynomial R) :
    henselianClosurePolynomial (p.natDegree + 1) (fun i => p.coeff i.val) = p := by
  simpa only [henselianClosurePolynomial, Finset.sum_range] using
    p.as_sum_range_C_mul_X_pow.symm

private theorem henselianClosurePolynomial_map {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (n : ℕ) (v : Fin n → R) :
    (henselianClosurePolynomial n v).map g = henselianClosurePolynomial n (fun i => g (v i)) := by
  simp [henselianClosurePolynomial, Polynomial.map_sum]

/-- The simple root in the specified residue class, or zero when the lifting conditions fail.
The existence proof is the supplied target's Henselian property; no Henselization is used. -/
def henselianRootValue (Y : HenselianPairCat.{u}) (p : Polynomial Y.obj.ring)
    (a₀ : Y.obj.ring) : Y.obj.ring := by
  classical
  exact if h : p.Monic ∧ p.eval a₀ ∈ Y.obj.ideal ∧
      IsUnit (Ideal.Quotient.mk Y.obj.ideal (p.derivative.eval a₀)) then
    (Y.property.is_henselian p h.1 a₀ h.2.1 h.2.2).choose else 0

/-- The selected root has both the root equation and the prescribed residue class. -/
theorem henselianRootValue_spec (Y : HenselianPairCat.{u}) (p : Polynomial Y.obj.ring)
    (a₀ : Y.obj.ring) (hp : p.Monic) (hz : p.eval a₀ ∈ Y.obj.ideal)
    (hu : IsUnit (Ideal.Quotient.mk Y.obj.ideal (p.derivative.eval a₀))) :
    p.IsRoot (henselianRootValue Y p a₀) ∧
      henselianRootValue Y p a₀ - a₀ ∈ Y.obj.ideal := by
  classical
  have h : p.Monic ∧ p.eval a₀ ∈ Y.obj.ideal ∧
      IsUnit (Ideal.Quotient.mk Y.obj.ideal (p.derivative.eval a₀)) := ⟨hp, hz, hu⟩
  simp only [henselianRootValue, dif_pos h]
  exact (Y.property.is_henselian p hp a₀ hz hu).choose_spec

/-- The lifting operation is the unique root in the requested residue class. -/
theorem henselianRootValue_eq (Y : HenselianPairCat.{u}) (p : Polynomial Y.obj.ring)
    (a₀ : Y.obj.ring) (hp : p.Monic) (hz : p.eval a₀ ∈ Y.obj.ideal)
    (hu : IsUnit (Ideal.Quotient.mk Y.obj.ideal (p.derivative.eval a₀)))
    (a : Y.obj.ring) (ha : p.IsRoot a) (haI : a - a₀ ∈ Y.obj.ideal) :
    henselianRootValue Y p a₀ = a := by
  have hr := henselianRootValue_spec Y p a₀ hp hz hu
  exact simpleRoot_unique Y.obj.ideal Y.property.jac p a₀ _ a hu hr.1 ha hr.2 haI

/-- Interpret a single closure operation in the supplied Henselian target. -/
def henselianClosureOperate {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) :
    (Σ a, henselianClosureOperands A a → Y.obj.ring) → Y.obj.ring
  | ⟨.inl (.inl 0), v⟩ => v false + v true
  | ⟨.inl (.inl 1), v⟩ => v false * v true
  | ⟨.inl (.inl 2), v⟩ => -v ()
  | ⟨.inl (.inl 3), v⟩ => Ring.inverse (v ())
  | ⟨.inl (.inl 4), _⟩ => 0
  | ⟨.inl (.inl 5), _⟩ => 1
  | ⟨.inl (.inr n), v⟩ =>
      henselianRootValue Y (henselianClosurePolynomial n (fun i => v i.castSucc)) (v (Fin.last n))
  | ⟨.inr a, _⟩ => f a

/-- Evaluate the finite closure expressions in the receiving Henselian pair. -/
def henselianClosureEval {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) : HenselianClosureTerm A → Y.obj.ring :=
  WType.elim _ (henselianClosureOperate Y f)

/-- The generated subring, obtained by iterating ring operations, inverses and simple-root lifts. -/
def henselianImageSubring {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) : Subring Y.obj.ring where
  carrier := Set.range (henselianClosureEval Y f)
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨WType.mk (.inl (.inl 0)) (Bool.rec a b), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨WType.mk (.inl (.inl 1)) (Bool.rec a b), rfl⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨WType.mk (.inl (.inl 2)) (fun _ => a), rfl⟩
  zero_mem' := ⟨WType.mk (.inl (.inl 4)) Empty.elim, rfl⟩
  one_mem' := ⟨WType.mk (.inl (.inl 5)) Empty.elim, rfl⟩

/-- The source image is contained in the generated subring. -/
theorem mem_henselianImageSubring {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) (a : A) : f a ∈ henselianImageSubring Y f :=
  ⟨WType.mk (.inr a) Empty.elim, rfl⟩

/-- The generated subring contains the ambient inverse of each of its units. -/
theorem inverse_mem_henselianImageSubring {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) {a : Y.obj.ring} (ha : a ∈ henselianImageSubring Y f) :
    Ring.inverse a ∈ henselianImageSubring Y f := by
  obtain ⟨t, rfl⟩ := ha
  exact ⟨WType.mk (.inl (.inl 3)) (fun _ => t), rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The generated subring contains every simple-root lift requested over that subring. -/
theorem root_mem_henselianImageSubring {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) (p : Polynomial (henselianImageSubring Y f))
    (a₀ : henselianImageSubring Y f) :
    henselianRootValue Y (p.map (henselianImageSubring Y f).subtype) a₀ ∈
      henselianImageSubring Y f := by
  classical
  obtain ⟨t, ht⟩ := a₀.property
  choose ts hts using fun i : Fin (p.natDegree + 1) => (p.coeff i.val).property
  refine ⟨WType.mk (.inl (.inr (p.natDegree + 1))) (Fin.lastCases t ts), ?_⟩
  change henselianRootValue Y
    (henselianClosurePolynomial (p.natDegree + 1) (fun i =>
      henselianClosureEval Y f (Fin.lastCases t ts i.castSucc)))
    (henselianClosureEval Y f (Fin.lastCases t ts (Fin.last _))) = _
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, hts, ht]
  change henselianRootValue Y
    (henselianClosurePolynomial (p.natDegree + 1)
      (fun i => (henselianImageSubring Y f).subtype (p.coeff i.val)))
    ((henselianImageSubring Y f).subtype a₀) = _
  rw [← henselianClosurePolynomial_map, henselianClosurePolynomial_coeff]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the target ideal makes the generated subring a Henselian pair. -/
theorem henselianImageSubring_henselian {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) :
    HenselianRing (henselianImageSubring Y f)
      (Ideal.comap (henselianImageSubring Y f).subtype Y.obj.ideal) := by
  let S := henselianImageSubring Y f
  let I := Ideal.comap S.subtype Y.obj.ideal
  change HenselianRing S I
  constructor
  · intro x hx
    rw [Ideal.mem_jacobson_bot]
    intro y
    have hu : IsUnit ((x : Y.obj.ring) * y + 1) :=
      Ideal.mem_jacobson_bot.mp (Y.property.jac hx) y
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨Ring.inverse ((x : Y.obj.ring) * y + 1),
      inverse_mem_henselianImageSubring Y f (x * y + 1).property⟩, ?_⟩
    apply Subtype.ext
    exact Ring.mul_inverse_cancel _ hu
  · intro p hp a₀ hz hu
    let q := Ideal.quotientMap Y.obj.ideal S.subtype (I := I) le_rfl
    have hz' : (p.map S.subtype).eval (a₀ : Y.obj.ring) ∈ Y.obj.ideal := by
      change (p.map S.subtype).eval (S.subtype a₀) ∈ Y.obj.ideal
      rw [Polynomial.eval_map_apply]
      exact hz
    have hu' : IsUnit (Ideal.Quotient.mk Y.obj.ideal
        ((p.map S.subtype).derivative.eval (a₀ : Y.obj.ring))) := by
      rw [Polynomial.derivative_map]
      change IsUnit (Ideal.Quotient.mk Y.obj.ideal
        ((p.derivative.map S.subtype).eval (S.subtype a₀)))
      rw [Polynomial.eval_map_apply]
      exact hu.map q
    have hr := henselianRootValue_spec Y (p.map S.subtype) a₀ (hp.map _) hz' hu'
    refine ⟨⟨henselianRootValue Y (p.map S.subtype) a₀,
      root_mem_henselianImageSubring Y f p a₀⟩, ?_, ?_⟩
    · apply Subtype.val_injective
      simp only [Polynomial.IsRoot] at hr ⊢
      change S.subtype (p.eval _) = S.subtype 0
      rw [← Polynomial.eval_map_apply, map_zero]
      exact hr.1
    · exact hr.2

/-- Finite closure expressions have cardinality at most the source cardinality or countable. -/
theorem henselianClosureTerm_cardinalMk_le (A : Type u) :
    Cardinal.mk (HenselianClosureTerm A) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  classical
  letI : ∀ a, Finite (henselianClosureOperands A a) := by
    rintro ((i | n) | a)
    · fin_cases i <;> (dsimp only [henselianClosureOperands]; infer_instance)
    · dsimp only [henselianClosureOperands]; infer_instance
    · dsimp only [henselianClosureOperands]; infer_instance
  apply WType.cardinalMk_le_max_aleph0_of_finite'.trans
  simp only [Cardinal.mk_sum, Cardinal.mk_nat, Cardinal.lift_uzero,
    Cardinal.lift_add, Cardinal.lift_aleph0]
  have hfin : Cardinal.lift.{u, 0} (Cardinal.mk (Fin 6)) ≤ Cardinal.aleph0 :=
    (Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite _)).le
  have hcount : Cardinal.lift.{u, 0} (Cardinal.mk (Fin 6)) + Cardinal.aleph0 =
      Cardinal.aleph0 := Cardinal.add_eq_right le_rfl hfin
  rw [hcount]
  obtain h | h := le_total (Cardinal.mk A) Cardinal.aleph0
  · rw [max_eq_right h, Cardinal.add_eq_left le_rfl h, max_self]
  · rw [max_eq_left h, Cardinal.add_eq_right h h, max_eq_left h]

/-- The generated Henselian subpair satisfies the required source-dependent cardinal bound. -/
theorem henselianImageSubring_cardinalMk_le {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) :
    Cardinal.mk (henselianImageSubring Y f) ≤ max (Cardinal.mk A) Cardinal.aleph0 := by
  exact (Cardinal.mk_range_le (f := henselianClosureEval Y f)).trans
    (henselianClosureTerm_cardinalMk_le A)

/-- A fixed small free ring maps onto the generated Henselian subring. -/
def henselianImagePresentation {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) :
    FreeCommRing (HenselianClosureTerm A) →+* henselianImageSubring Y f :=
  FreeCommRing.lift (fun t => ⟨henselianClosureEval Y f t, ⟨t, rfl⟩⟩)

/-- Every generated element is represented by a variable of the fixed free ring. -/
theorem henselianImagePresentation_surjective {A : Type u} (Y : HenselianPairCat.{u})
    (f : A → Y.obj.ring) : Function.Surjective (henselianImagePresentation Y f) := by
  intro s
  obtain ⟨t, ht⟩ := s.property
  refine ⟨FreeCommRing.of t, ?_⟩
  rw [henselianImagePresentation, FreeCommRing.lift_of]
  exact Subtype.ext ht

/-- Small representatives: quotients of one fixed free ring, a Henselian ideal, and a source map.
Every field has size `u`; the ambient receiving pair is not part of the index. -/
structure HenselianSolutionIndex (X : RingPairCat.{u}) : Type u where
  relation : Ideal (FreeCommRing (HenselianClosureTerm X.ring))
  ideal : Ideal (FreeCommRing (HenselianClosureTerm X.ring) ⧸ relation)
  henselian : HenselianRing _ ideal
  unit : X ⟶ pairOfIdeal ideal

set_option backward.isDefEq.respectTransparency false in
/-- The small quotient representatives form a solution set for the inclusion of Henselian pairs. -/
theorem henselianPairInclusion_solutionSetCondition :
    SolutionSetCondition.{u} henselianPairInclusion.{u} := by
  intro X
  refine ⟨HenselianSolutionIndex X,
    (fun i => ⟨pairOfIdeal i.ideal, i.henselian⟩), (fun i => i.unit), ?_⟩
  intro Y h
  let S := henselianImageSubring Y (ringHom h)
  let I := Ideal.comap S.subtype Y.obj.ideal
  let f : X.ring →+* S := (ringHom h).codRestrict S (mem_henselianImageSubring Y (ringHom h))
  let q := henselianImagePresentation Y (ringHom h)
  let e := q.quotientKerEquivOfSurjective (henselianImagePresentation_surjective Y (ringHom h))
  let J := Ideal.comap e.toRingHom I
  let ei : pairOfIdeal J ≅ pairOfIdeal I :=
    { hom := homOfRingHom e.toRingHom le_rfl
      inv := homOfRingHom e.symm.toRingHom (by
        intro s hs
        change s ∈ I at hs
        change e (e.symm s) ∈ I
        rw [e.apply_symm_apply]
        exact hs)
      hom_inv_id := by
        apply hom_ext
        apply RingHom.ext
        intro x
        exact e.symm_apply_apply x
      inv_hom_id := by
        apply hom_ext
        apply RingHom.ext
        intro x
        exact e.apply_symm_apply x }
  have hJ : henselianPairProperty (pairOfIdeal J) :=
    henselianPairProperty_of_iso ei.symm (henselianImageSubring_henselian Y (ringHom h))
  let unit : X ⟶ pairOfIdeal J := homOfRingHom (e.symm.toRingHom.comp f) (by
    intro x hx
    change e (e.symm (f x)) ∈ I
    rw [e.apply_symm_apply]
    exact ringHom_ideal_le_comap h hx)
  let i : HenselianSolutionIndex X := ⟨RingHom.ker q, J, hJ, unit⟩
  refine ⟨i, ObjectProperty.homMk (homOfRingHom (S.subtype.comp e.toRingHom) le_rfl), ?_⟩
  apply hom_ext
  ext x
  change (e (e.symm (f x)) : Y.obj.ring) = ringHom h x
  rw [e.apply_symm_apply]
  rfl

/-- The Henselian full subcategory has all small limits, by the proved closure property. -/
instance henselianPairCat_hasLimits : HasLimits HenselianPairCat.{u} where
  has_limits_of_shape _ _ := inferInstance

/-- The inclusion of Henselian pairs into ring pairs is a right adjoint. -/
@[stacks 0A02 "Lemma 15.12.1", instance]
theorem henselianPairInclusion_isRightAdjoint :
    henselianPairInclusion.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition henselianPairInclusion
    henselianPairInclusion_solutionSetCondition

/-- Explicit universal-arrow data exhibiting a Henselian pair over `X`. -/
@[stacks 0A02 "universal Henselian pair"]
structure PairHenselizationData (X : RingPairCat.{u}) where
  obj : HenselianPairCat.{u}
  unit : X ⟶ henselianPairInclusion.obj obj
  universal :
    ∀ Z : HenselianPairCat.{u},
      Function.Bijective fun f : obj ⟶ Z ↦ unit ≫ henselianPairInclusion.map f

namespace PairHenselizationData

/-- Composition with the universal unit maps a Henselian-pair morphism to a morphism over
the original ring pair. -/
def comparisonMap {X : RingPairCat.{u}} (D : PairHenselizationData X)
    (Z : HenselianPairCat.{u}) :
    (D.obj ⟶ Z) → (X ⟶ henselianPairInclusion.obj Z) :=
  fun f ↦ D.unit ≫ henselianPairInclusion.map f

/-- Composition with the universal unit is a bijection on morphisms to every Henselian pair. -/
theorem comparisonMap_bijective {X : RingPairCat.{u}} (D : PairHenselizationData X)
    (Z : HenselianPairCat.{u}) : Function.Bijective (D.comparisonMap Z) :=
  D.universal Z

end PairHenselizationData

end RingPairCat
