module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.LocallyConstant.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.GroupAction
public import ReasLib.Topology.LocallyConstant.Algebra

/-!
# Affine profinite translation presentation

This module records the affine scheme `Y = Spec(LocallyConstant G k)` of a
profinite group over a field, the discrete coproduct `Γ = ∐_G Spec(k)`, and the left
translation action used to present the quotient algebraic space `X = Y / Γ`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.PreRelation
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation

/-- The base scheme `Spec(k)`. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- The coordinate ring of locally constant `k`-valued maps on a profinite group. -/
abbrev coordRing (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : Type u :=
  LocallyConstant G k

/-- The structure morphism of the coordinate ring as a `k`-algebra. -/
def algebraHom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    CommRingCat.of k ⟶ CommRingCat.of (coordRing k G) :=
  CommRingCat.ofHom (algebraMap k (coordRing k G))

/-- `algebraHom` is `algebraMap` of the locally constant coordinate ring. -/
theorem algebraHom_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    algebraHom k G = CommRingCat.ofHom (algebraMap k (coordRing k G)) := by rfl

/-- The affine scheme `Y = Spec(LocallyConstant G k)` over `Spec(k)`. -/
abbrev YOver (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : Over (base k) :=
  OverSpec.affine (algebraHom k G)

/-- `YOver` is the affine object associated to `algebraHom`. -/
theorem YOver_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    YOver k G = OverSpec.affine (algebraHom k G) := by rfl

/-- The underlying scheme of `YOver` is the spectrum of the coordinate ring. -/
theorem YOver_left (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    (YOver k G).left = Spec (CommRingCat.of (coordRing k G)) := by rfl

/-- The structure morphism of `YOver` is `Spec.map` of `algebraHom`. -/
theorem YOver_hom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    (YOver k G).hom = Spec.map (algebraHom k G) := by rfl

/-- The affine scheme `Y` is reduced. -/
instance instIsReduced_Y (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    AlgebraicGeometry.IsReduced (YOver k G).left := by
  change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (coordRing k G)))
  infer_instance

/-- Precomposition of locally constant functions along left multiplication by `g`. -/
def translateRingHom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    coordRing k G →+* coordRing k G :=
  LocallyConstant.comapRingHom (ContinuousMap.mulLeft g)

/-- `translateRingHom` is `comap` along left multiplication. -/
theorem translateRingHom_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    translateRingHom k G g = LocallyConstant.comapRingHom (ContinuousMap.mulLeft g) := by rfl

/-- The scheme morphism of left translation by `g` on `Y`. -/
def translateLeft (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    (YOver k G).left ⟶ (YOver k G).left :=
  Spec.map (CommRingCat.ofHom (translateRingHom k G g))

/-- `translateLeft` is `Spec.map` of precomposition along left multiplication. -/
theorem translateLeft_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    translateLeft k G g = Spec.map (CommRingCat.ofHom (translateRingHom k G g)) := by rfl

/-- Left translation commutes with the structure morphism of `Y`. -/
theorem translate_w (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    translateLeft k G g ≫ (YOver k G).hom = (YOver k G).hom := by
  change Spec.map (CommRingCat.ofHom (translateRingHom k G g)) ≫
      Spec.map (algebraHom k G) = Spec.map (algebraHom k G)
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext f
  rfl

/-- Left translation by `g` as a morphism of `Y` over `Spec(k)`. -/
def translate (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    YOver k G ⟶ YOver k G :=
  Over.homMk (translateLeft k G g) (translate_w k G g)

/-- The underlying scheme morphism of `translate` is `translateLeft`. -/
theorem translate_left (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    (translate k G g).left = translateLeft k G g := by rfl

/-- Translation by the identity is the identity morphism. -/
theorem translate_one (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    translate k G 1 = 𝟙 (YOver k G) := by
  apply CostructuredArrow.hom_ext
  change Spec.map (CommRingCat.ofHom (translateRingHom k G 1)) = 𝟙 _
  rw [← Spec.map_id (CommRingCat.of (coordRing k G))]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext f x
  change f (1 * x) = f x
  simp

/-- Left translation by `g * h` is translation by `h` followed by translation by `g`. -/
theorem translate_mul (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g h : G) :
    translate k G (g * h) = translate k G h ≫ translate k G g := by
  apply CostructuredArrow.hom_ext
  change Spec.map (CommRingCat.ofHom (translateRingHom k G (g * h))) =
      Spec.map (CommRingCat.ofHom (translateRingHom k G h)) ≫
        Spec.map (CommRingCat.ofHom (translateRingHom k G g))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext f x
  change f ((g * h) * x) = f (g * (h * x))
  rw [mul_assoc]

/-- Translation by `g` is inverted by translation by `g⁻¹`. -/
theorem translate_inv (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    translate k G g ≫ translate k G g⁻¹ = 𝟙 (YOver k G) := by
  rw [← translate_one k G]
  simpa using (translate_mul k G g⁻¹ g).symm

/-- Translation by `g⁻¹` is inverted by translation by `g`. -/
theorem translate_inv' (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    translate k G g⁻¹ ≫ translate k G g = 𝟙 (YOver k G) := by
  rw [← translate_one k G]
  simpa using (translate_mul k G g g⁻¹).symm

/-- Left translation by `g` as an automorphism of `Y` over `Spec(k)`. -/
def translateAut (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) : Aut (YOver k G) where
  hom := translate k G g
  inv := translate k G g⁻¹
  hom_inv_id := translate_inv k G g
  inv_hom_id := translate_inv' k G g

/-- The forward map of `translateAut` is translation by `g`. -/
theorem translateAut_hom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    (translateAut k G g).hom = translate k G g := by rfl

/-- The inverse map of `translateAut` is translation by `g⁻¹`. -/
theorem translateAut_inv (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    (translateAut k G g).inv = translate k G g⁻¹ := by rfl

/-- The left translation action of `G` on `Y`. -/
def action (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : G →* Aut (YOver k G) where
  toFun g := translateAut k G g
  map_one' := by
    apply Iso.ext
    exact translate_one k G
  map_mul' g h := by
    apply Iso.ext
    exact translate_mul k G g h

/-- The action of `g` is translation by `g`. -/
theorem action_apply (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    action k G g = translateAut k G g := by rfl

/-- A non-identity left translation has no fixed point on the affine presentation.
A finite quotient separating `g` from `1` gives a finite partition into clopen fibers.
Their characteristic functions sum to `1`, and each is orthogonal to its translate. -/
theorem translateLeft_apply_ne (k : Type u) [Field k] (G : ProfiniteGrp.{u})
    (g : G) (hg : g ≠ 1) (p : (YOver k G).left) :
    translateLeft k G g p ≠ p := by
  change PrimeSpectrum.comap (translateRingHom k G g) p ≠ p
  classical
  intro hp
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := G) (isClosed_singleton (x := g)).isOpen_compl
    (show (1 : G) ∈ ({g} : Set G)ᶜ from Ne.symm hg)
  have hgN : g ∉ N := fun h ↦ hN h rfl
  letI : DiscreteTopology (G ⧸ N.toSubgroup) :=
    QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
  letI : Finite (G ⧸ N.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen N.toSubgroup N.toOpenSubgroup.isOpen
  letI : Fintype (G ⧸ N.toSubgroup) := Fintype.ofFinite _
  let q : LocallyConstant G (G ⧸ N.toSubgroup) :=
    ⟨QuotientGroup.mk, (IsLocallyConstant.iff_continuous _).mpr
      QuotientGroup.continuous_mk⟩
  let f (i : G ⧸ N.toSubgroup) : coordRing k G :=
    ⟨fun x ↦ if q x = i then 1 else 0,
      q.isLocallyConstant.comp (fun j ↦ if j = i then (1 : k) else 0)⟩
  have hsum : ∑ i, f i = 1 := by
    ext x
    change (LocallyConstant.evalRingHom x) (∑ i, f i) = 1
    rw [map_sum]
    change (∑ i, if q x = i then (1 : k) else 0) = 1
    simp
  obtain ⟨i, hi⟩ : ∃ i, f i ∉ p.asIdeal := by
    by_contra! h
    exact p.isPrime.one_notMem (hsum ▸ p.asIdeal.sum_mem (fun i _ ↦ h i))
  have hm (a : coordRing k G) :
      translateRingHom k G g a ∈ p.asIdeal ↔ a ∈ p.asIdeal := by
    change a ∈ (PrimeSpectrum.comap (translateRingHom k G g) p).asIdeal ↔ _
    rw [hp]
  have hzero : f i * translateRingHom k G g (f i) = 0 := by
    ext x
    change (if q x = i then (1 : k) else 0) *
      (if q (g * x) = i then (1 : k) else 0) = 0
    by_cases hx : q x = i
    · have hgx : q (g * x) ≠ i := by
        intro h
        have he : (QuotientGroup.mk' N.toSubgroup) g * q x = 1 * q x := by
          change (QuotientGroup.mk' N.toSubgroup) g *
            (QuotientGroup.mk' N.toSubgroup) x = 1 * (QuotientGroup.mk' N.toSubgroup) x
          rw [← map_mul, one_mul]
          exact h.trans hx.symm
        have he' := mul_right_cancel he
        exact hgN ((QuotientGroup.eq_one_iff g).mp he')
      simp [hx, hgx]
    · simp [hx]
  exact (p.isPrime.mem_or_mem (hzero ▸ p.asIdeal.zero_mem)).elim hi
    (fun h ↦ hi ((hm (f i)).mp h))

/-- The translation action on the spectrum of locally constant functions is residue-field free. -/
instance instIsResidueFieldFree_action (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    IsResidueFieldFree (action k G) := by
  constructor
  intro p g hg hp
  exact (translateLeft_apply_ne k G g hg p hp).elim

/-- The discrete coproduct `Γ = ∐_G Spec(k)` over `Spec(k)`. -/
def ΓOver (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : Over (base k) :=
  ∐ fun _ : G ↦ Over.mk (𝟙 (base k))

/-- `ΓOver` is the coproduct of copies of `Spec(k)` indexed by `G`. -/
theorem ΓOver_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    ΓOver k G = ∐ fun _ : G ↦ Over.mk (𝟙 (base k)) := by rfl

/-- The structure morphism of `Γ` over `Spec(k)`, as a morphism of over-objects. -/
def ΓToBase (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    ΓOver k G ⟶ Over.mk (𝟙 (base k)) :=
  Sigma.desc fun _ : G ↦ 𝟙 (Over.mk (𝟙 (base k)))

/-- `ΓToBase` is the coproduct fold of identities. -/
theorem ΓToBase_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    ΓToBase k G = Sigma.desc fun _ : G ↦ 𝟙 (Over.mk (𝟙 (base k))) := by rfl

/-- Evaluation of locally constant functions at the identity of `G`. -/
def originRingHom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : coordRing k G →+* k :=
  LocallyConstant.evalRingHom (1 : G)

/-- `originRingHom` is evaluation at `1`. -/
theorem originRingHom_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    originRingHom k G = LocallyConstant.evalRingHom (1 : G) := by rfl

/-- The scheme morphism `Spec(k) ⟶ Y` associated to the origin of `G`. -/
def originLeft (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    base k ⟶ (YOver k G).left :=
  Spec.map (CommRingCat.ofHom (originRingHom k G))

/-- `originLeft` is `Spec.map` of evaluation at `1`. -/
theorem originLeft_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    originLeft k G = Spec.map (CommRingCat.ofHom (originRingHom k G)) := by rfl

/-- The origin morphism is a section of the structure morphism of `Y`. -/
theorem origin_w (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    originLeft k G ≫ (YOver k G).hom = 𝟙 (base k) := by
  change Spec.map (CommRingCat.ofHom (originRingHom k G)) ≫
      Spec.map (algebraHom k G) = 𝟙 (base k)
  rw [← Spec.map_comp, ← Spec.map_id (CommRingCat.of k)]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext f
  rfl

/-- The origin of `G` as a `k`-point of `Y` over `Spec(k)`. -/
def originHom (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    Over.mk (𝟙 (base k)) ⟶ YOver k G :=
  Over.homMk (originLeft k G) (origin_w k G)

/-- The underlying scheme morphism of `originHom` is `originLeft`. -/
theorem originHom_left (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    (originHom k G).left = originLeft k G := by rfl

/-- The orbit map `Γ ⟶ Y` sending the `g`-component to the translate of the origin by `g`. -/
def orbit (k : Type u) [Field k] (G : ProfiniteGrp.{u}) : ΓOver k G ⟶ YOver k G :=
  Sigma.desc fun g : G ↦ originHom k G ≫ (action k G g).hom

/-- `orbit` is the coproduct fold of the translated origins. -/
theorem orbit_eq (k : Type u) [Field k] (G : ProfiniteGrp.{u}) :
    orbit k G = Sigma.desc fun g : G ↦ originHom k G ≫ (action k G g).hom := by rfl

/-- On the `g`-summand, the orbit map is translation of the origin by `g`. -/
theorem orbit_ι (k : Type u) [Field k] (G : ProfiniteGrp.{u}) (g : G) :
    Sigma.ι (fun _ : G ↦ Over.mk (𝟙 (base k))) g ≫ orbit k G =
      originHom k G ≫ (action k G g).hom := by
  exact Sigma.ι_desc _ _

end AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation
