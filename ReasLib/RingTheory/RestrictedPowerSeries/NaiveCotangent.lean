module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.RingTheory.RestrictedPowerSeries

/-!
# Restricted-power-series presentations and their Jacobian complexes

Presentations `B = A{x_ι} / J` of an `A`-algebra as a quotient of a
restricted power series ring, together with the two-term Jacobian complex
`(J / J² ⟶ ⊕ᵢ B dx_i)`.
-/

@[expose] public section

open Algebra.Extension
open CategoryTheory
open RestrictedPowerSeries

noncomputable section

universe u

namespace Algebra.NaiveCotangent.Restricted

/-- A presentation of an `A`-algebra `B` as a quotient of a restricted power
series ring `A{x_ι}`. -/
structure Presentation (A B : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsLinearTopology A A] [CommRing B] [Algebra A B]
    (ι : Type u) where
  /-- The structure map `A{x_ι} →ₐ[A] B`. -/
  toAlgHom : RestrictedPowerSeries ι A →ₐ[A] B
  /-- The structure map is surjective. -/
  surjective : Function.Surjective toAlgHom

namespace Presentation

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsLinearTopology A A] [CommRing B] [Algebra A B]
variable {ι : Type u}

/-- The quotient presentation `B = A{x_ι} / J`. -/
def ofQuotient (J : Ideal (RestrictedPowerSeries ι A)) :
    Presentation A (RestrictedPowerSeries ι A ⧸ J) ι where
  toAlgHom := Ideal.Quotient.mkₐ A J
  surjective := Ideal.Quotient.mk_surjective

/-- Bundle a surjective map out of `A{x_ι}` as a restricted-power-series
presentation. -/
def ofSurjective (f : RestrictedPowerSeries ι A →ₐ[A] B) (hf : Function.Surjective f) :
    Presentation A B ι where
  toAlgHom := f
  surjective := hf

/-- Convert a closed restricted-power-series quotient isomorphism into a
restricted presentation. -/
def ofClosedQuotient {K : Ideal (RestrictedPowerSeries ι A)}
    (e : RestrictedPowerSeries ι A ⧸ K ≃+* B)
    (he : ∀ a : A,
      e (algebraMap A (RestrictedPowerSeries ι A ⧸ K) a) = algebraMap A B a) :
    Presentation A B ι :=
  ofSurjective
    ((AlgEquiv.ofRingEquiv he).toAlgHom.comp (Ideal.Quotient.mkₐ A K))
    ((AlgEquiv.ofRingEquiv he).surjective.comp Ideal.Quotient.mk_surjective)

variable (P : Presentation A B ι)

/-- A restricted presentation is topological when its structure map gives the
quotient topology on the target. -/
def IsTopological [TopologicalSpace B] : Prop :=
  Topology.IsQuotientMap P.toAlgHom

/-- A presentation is topological exactly when its structure map is a quotient map. -/
theorem isTopological_iff [TopologicalSpace B] :
    P.IsTopological ↔ Topology.IsQuotientMap P.toAlgHom := Iff.rfl

/-- The kernel `J` of a restricted-power-series presentation. -/
abbrev ker : Ideal (RestrictedPowerSeries ι A) :=
  RingHom.ker P.toAlgHom

/-- The algebra extension associated with a restricted-power-series
presentation, used to view `J / J²` as a `B`-module. -/
def toExtension : Algebra.Extension A B :=
  Algebra.Extension.ofSurjective P.toAlgHom P.surjective

/-- A restricted-power-series presentation is a surjective `A`-algebra map from
`A{x_ι}`. -/
theorem toAlgHom_surjective : Function.Surjective P.toAlgHom := P.surjective

/-- The kernel of `toExtension` recovers the kernel of the presentation map. -/
theorem toExtension_ker : P.toExtension.ker = P.ker := rfl

/-- The structure map of `ofQuotient J` is the canonical quotient map. -/
theorem ofQuotient_toAlgHom (J : Ideal (RestrictedPowerSeries ι A))
    (x : RestrictedPowerSeries ι A) :
    (ofQuotient J).toAlgHom x = Ideal.Quotient.mk J x := rfl

/-- The structure map of `ofSurjective f hf` is `f`. -/
theorem ofSurjective_toAlgHom (f : RestrictedPowerSeries ι A →ₐ[A] B)
    (hf : Function.Surjective f) :
    (ofSurjective f hf).toAlgHom = f := rfl

/-- The structure map of `ofClosedQuotient` is the given equivalence composed
with the canonical quotient map. -/
theorem ofClosedQuotient_toAlgHom {K : Ideal (RestrictedPowerSeries ι A)}
    (e : RestrictedPowerSeries ι A ⧸ K ≃+* B)
    (he : ∀ a : A,
      e (algebraMap A (RestrictedPowerSeries ι A ⧸ K) a) = algebraMap A B a)
    (x : RestrictedPowerSeries ι A) :
    (ofClosedQuotient e he).toAlgHom x =
      e (Ideal.Quotient.mk K x) := rfl

end Presentation

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsLinearTopology A A]
variable {ι : Type u}
variable {B : Type u} [CommRing B] [Algebra A B]

/-- Partial derivatives of restricted power series commute with reduction
modulo open ideals. -/
theorem pderiv_compatible (i : ι) (f : RestrictedPowerSeries ι A) :
    Compatible fun J : OpenIdeal A ↦ MvPolynomial.pderiv i (f.1 J) := by
  intro I J h
  rw [← MvPolynomial.pderiv_map]
  rw [f.2 I J h]

/-- The coefficient action reduces to multiplication by a constant at each stage. -/
theorem component_smul_eq_C_mul (J : OpenIdeal A) (a : A)
    (f : RestrictedPowerSeries ι A) :
    component J (a • f) =
      MvPolynomial.C (Ideal.Quotient.mk J.1 a) * component J f := by
  rw [Algebra.smul_def, ← ofPolynomial_C, map_mul, ofPolynomial_apply,
    MvPolynomial.map_C]

/-- The partial derivative of a restricted power series with respect to the
variable `i`, obtained componentwise from `MvPolynomial.pderiv`. -/
def pderiv (i : ι) :
    RestrictedPowerSeries ι A →ₗ[A] RestrictedPowerSeries ι A where
  toFun f := ⟨fun J ↦ MvPolynomial.pderiv i (f.1 J), pderiv_compatible i f⟩
  map_add' := by
    intro f g
    apply RestrictedPowerSeries.ext
    intro J
    change MvPolynomial.pderiv i ((f + g).1 J) =
      MvPolynomial.pderiv i (f.1 J) + MvPolynomial.pderiv i (g.1 J)
    exact (MvPolynomial.pderiv i).map_add _ _
  map_smul' := by
    intro a f
    apply RestrictedPowerSeries.ext
    intro J
    let df : RestrictedPowerSeries ι A :=
      ⟨fun K ↦ MvPolynomial.pderiv i (f.1 K), pderiv_compatible i f⟩
    change MvPolynomial.pderiv i (component J (a • f)) = component J (a • df)
    rw [component_smul_eq_C_mul, component_smul_eq_C_mul]
    exact MvPolynomial.pderiv_C_mul

/-- Evaluating a restricted partial at an open ideal recovers the ordinary
polynomial partial of that component. -/
theorem pderiv_component (i : ι) (J : OpenIdeal A) (f : RestrictedPowerSeries ι A) :
    component J (pderiv i f) = MvPolynomial.pderiv i (component J f) := by
  change (pderiv i f).1 J = MvPolynomial.pderiv i (f.1 J)
  rfl

/-- Restricted partial derivatives satisfy the product rule componentwise. -/
theorem pderiv_mul (i : ι) (f g : RestrictedPowerSeries ι A) :
    pderiv i (f * g) = f * pderiv i g + g * pderiv i f := by
  apply RestrictedPowerSeries.ext
  intro J
  change MvPolynomial.pderiv i (f.1 J * g.1 J) =
    f.1 J * MvPolynomial.pderiv i (g.1 J) + g.1 J * MvPolynomial.pderiv i (f.1 J)
  simpa only [mul_comm, add_comm] using
    (MvPolynomial.pderiv_mul (i := i) (f := f.1 J) (g := g.1 J))

/-- Restricted partials extend ordinary polynomial partials along
`ofPolynomial`. -/
theorem pderiv_ofPolynomial (i : ι) (g : MvPolynomial ι A) :
    pderiv i (ofPolynomial g) = ofPolynomial (MvPolynomial.pderiv i g) := by
  apply RestrictedPowerSeries.ext
  intro J
  calc
    component J (pderiv i (ofPolynomial g)) =
        MvPolynomial.pderiv i (component J (ofPolynomial g)) :=
      pderiv_component i J (ofPolynomial g)
    _ = MvPolynomial.pderiv i
          (MvPolynomial.map (Ideal.Quotient.mk J.1) g) := by
      rw [RestrictedPowerSeries.ofPolynomial_apply]
    _ = MvPolynomial.map (Ideal.Quotient.mk J.1) (MvPolynomial.pderiv i g) :=
      MvPolynomial.pderiv_map
    _ = component J (ofPolynomial (MvPolynomial.pderiv i g)) :=
      (RestrictedPowerSeries.ofPolynomial_apply _ _).symm

/-- The representative Jacobian on the kernel of a restricted presentation,
sending `g ∈ J` to the images of the restricted partials `∂g / ∂x_i`. -/
def jacobianOnKer (P : Presentation A B ι) :
    P.ker →ₗ[A] (ι → B) where
  toFun g i := P.toAlgHom (pderiv i (g : RestrictedPowerSeries ι A))
  map_add' := by
    intro f g
    ext i
    change P.toAlgHom (pderiv i ((f + g : P.ker) : RestrictedPowerSeries ι A)) =
      P.toAlgHom (pderiv i (f : RestrictedPowerSeries ι A)) +
        P.toAlgHom (pderiv i (g : RestrictedPowerSeries ι A))
    exact (P.toAlgHom.toLinearMap.comp (pderiv i)).map_add
      (f : RestrictedPowerSeries ι A) (g : RestrictedPowerSeries ι A)
  map_smul' := by
    intro a f
    ext i
    exact (P.toAlgHom.toLinearMap.comp (pderiv i)).map_smul a
      (f : RestrictedPowerSeries ι A)

/-- The representative Jacobian is given on kernel elements by restricted
partials. -/
theorem jacobianOnKer_apply (P : Presentation A B ι) (g : P.ker) (i : ι) :
    jacobianOnKer P g i = P.toAlgHom (pderiv i (g : RestrictedPowerSeries ι A)) :=
  rfl

/-- The representative Jacobian vanishes on `J²`. -/
theorem jacobianOnKer_square (P : Presentation A B ι) :
    ((P.ker • ⊤ : Submodule (RestrictedPowerSeries ι A) P.ker).restrictScalars A) ≤
      LinearMap.ker (jacobianOnKer P) := by
  intro x hx
  change x ∈ P.ker • (⊤ : Submodule (RestrictedPowerSeries ι A) P.ker) at hx
  change jacobianOnKer P x = 0
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr g hg
    ext i
    change P.toAlgHom (pderiv i (r * (g : RestrictedPowerSeries ι A))) = 0
    rw [pderiv_mul, map_add, map_mul, map_mul,
      show P.toAlgHom r = 0 from hr,
      show P.toAlgHom (g : RestrictedPowerSeries ι A) = 0 from g.property]
    simp
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

/-- The Jacobian of a restricted presentation, obtained by descending the
representative map on `J` through `J / J²`. -/
def jacobian [Fintype ι] (P : Presentation A B ι) :
    P.toExtension.Cotangent →ₗ[B] (ι → B) where
  toFun x :=
    let p := (P.ker • ⊤ : Submodule (RestrictedPowerSeries ι A) P.ker)
    Submodule.liftQ (p.restrictScalars A) (jacobianOnKer P) (jacobianOnKer_square P)
      ((Submodule.Quotient.restrictScalarsEquiv A p).symm
        (Algebra.Extension.Cotangent.val x))
  map_add' := by
    intro x y
    let p := (P.ker • ⊤ : Submodule (RestrictedPowerSeries ι A) P.ker)
    let l := (Submodule.liftQ (p.restrictScalars A) (jacobianOnKer P)
      (jacobianOnKer_square P)).comp
        (Submodule.Quotient.restrictScalarsEquiv A p).symm.toLinearMap
    exact l.map_add x.val y.val
  map_smul' := by
    intro a x
    obtain ⟨g, rfl⟩ := Cotangent.mk_surjective x
    change P.ker at g
    obtain ⟨r, rfl⟩ := P.surjective a
    have h : P.toAlgHom r • Cotangent.mk (P := P.toExtension) g =
        Cotangent.mk (P := P.toExtension) (r • g) := by
      exact ((Cotangent.mk (P := P.toExtension)).map_smul r g).symm
    rw [h]
    ext i
    change P.toAlgHom (pderiv i (r * (g : RestrictedPowerSeries ι A))) =
      P.toAlgHom r * P.toAlgHom (pderiv i (g : RestrictedPowerSeries ι A))
    rw [pderiv_mul, map_add, map_mul, map_mul,
      show P.toAlgHom (g : RestrictedPowerSeries ι A) = 0 from g.property]
    simp

/-- The Jacobian sends the residue of `g ∈ J` to the images of the restricted
partials `∂g / ∂x_i`. -/
theorem jacobian_apply [Fintype ι] (P : Presentation A B ι)
    {g : RestrictedPowerSeries ι A} (hg : g ∈ P.ker) (i : ι) :
    jacobian P (Algebra.Extension.Cotangent.mk ⟨g, hg⟩) i =
      P.toAlgHom (pderiv i g) := rfl

/-- The two-term completed naive cotangent complex of a restricted
presentation, with degree-one term `J / J²`, degree-zero term `⊕ᵢ B dx_i`, and
differential the Jacobian of restricted partials. Cohomological degrees `-1` and `0`
are encoded as homological degrees `1` and `0` on `ChainComplex ℕ`. -/
def complex [Fintype ι] (P : Presentation A B ι) :
    ChainComplex (ModuleCat B) ℕ :=
  ChainComplex.mk'
    (ModuleCat.of B (ι → B))
    (ModuleCat.of B P.toExtension.Cotangent)
    (ModuleCat.ofHom (jacobian P))
    (fun {_ _} _ ↦ ⟨ModuleCat.of B PUnit, 0, CategoryTheory.Limits.zero_comp⟩)

/-- The differential of the restricted naive cotangent complex in degrees
`1 → 0` is the Jacobian. -/
theorem complex_d_one_zero [Fintype ι] (P : Presentation A B ι) :
    (complex P).d 1 0 = ModuleCat.ofHom (jacobian P) := rfl

/-- The degree-zero component is the free `B`-module on the variables. -/
def componentZeroIso [Fintype ι] (P : Presentation A B ι) :
    (complex P).X 0 ≅ ModuleCat.of B (ι → B) :=
  Iso.refl _

/-- The degree-one component is the conormal module `J / J²`. -/
def componentOneIso [Fintype ι] (P : Presentation A B ι) :
    (complex P).X 1 ≅ ModuleCat.of B P.toExtension.Cotangent :=
  Iso.refl _

/-- Higher components of the restricted Jacobian complex are the zero object of
`ModuleCat`. -/
def componentSuccIsoUnit [Fintype ι] (P : Presentation A B ι) (n : ℕ) :
    (complex P).X (n + 2) ≅ ModuleCat.of B PUnit :=
  ChainComplex.mk'XIso
    (ModuleCat.of B (ι → B))
    (ModuleCat.of B P.toExtension.Cotangent)
    (ModuleCat.ofHom (jacobian P))
    (fun {_ _} _ ↦ ⟨ModuleCat.of B PUnit, 0, CategoryTheory.Limits.zero_comp⟩)
    n

/-- The completed naive cotangent complex of a restricted presentation is its
two-term conormal Jacobian complex. -/
abbrev naiveCotangent [Fintype ι] (P : Presentation A B ι) :
    ChainComplex (ModuleCat B) ℕ := complex P

namespace Presentation

variable {ι' ι'' : Type u}
variable {P : Presentation A B ι} {Q : Presentation A B ι'} {T : Presentation A B ι''}

/-- A morphism of restricted-power-series presentations is an `A`-algebra map
of the restricted power series rings that is continuous and commutes with the
two structure maps to `B`. -/
structure Hom (P : Presentation A B ι) (Q : Presentation A B ι') where
  /-- The underlying `A`-algebra map `A{x_ι} →ₐ[A] A{y_ι'}`. -/
  toAlgHom : RestrictedPowerSeries ι A →ₐ[A] RestrictedPowerSeries ι' A
  /-- The underlying algebra map is continuous. -/
  continuous_toAlgHom : Continuous toAlgHom
  /-- The algebra map commutes with the two structure maps to `B`. -/
  commutes : Q.toAlgHom.comp toAlgHom = P.toAlgHom

namespace Hom

/-- The identity morphism of a restricted-power-series presentation commutes
with the structure map to `B`. -/
private theorem id_commutes (P : Presentation A B ι) :
    P.toAlgHom.comp (AlgHom.id A (RestrictedPowerSeries ι A)) = P.toAlgHom :=
  by simp

/-- The identity morphism of a restricted-power-series presentation. -/
@[no_expose] protected def id (P : Presentation A B ι) : Hom P P where
  toAlgHom := AlgHom.id A (RestrictedPowerSeries ι A)
  continuous_toAlgHom := continuous_id
  commutes := id_commutes P

/-- A morphism of presentations is compatible with the two structure maps to
`B`. -/
theorem toAlgHom_commutes (f : Hom P Q) (x : RestrictedPowerSeries ι A) :
    Q.toAlgHom (f.toAlgHom x) = P.toAlgHom x :=
  by
    have h := congrArg (fun h : RestrictedPowerSeries ι A →ₐ[A] B => h x) f.commutes
    simpa using h

/-- The image of the source variable `x_i` under a presentation morphism. -/
def val (f : Hom P Q) (i : ι) : RestrictedPowerSeries ι' A :=
  f.toAlgHom (ofPolynomial (MvPolynomial.X i))

/-- `val` is evaluation of the underlying algebra map on the source variable. -/
theorem val_apply (f : Hom P Q) (i : ι) :
    f.val i = f.toAlgHom (ofPolynomial (MvPolynomial.X i)) :=
  rfl

/-- The algebra-map compatibility needed to view a presentation morphism as a
morphism of extensions. -/
private theorem toExtensionHom_commutes (f : Hom P Q) :
    (IsScalarTower.toAlgHom A Q.toExtension.Ring B).comp f.toAlgHom =
      (IsScalarTower.toAlgHom A B B).comp
        (IsScalarTower.toAlgHom A P.toExtension.Ring B) :=
  by
    ext x
    exact toAlgHom_commutes f x

/-- The morphism of algebra extensions induced by a morphism of restricted
presentations. -/
@[no_expose] def toExtensionHom (f : Hom P Q) : P.toExtension.Hom Q.toExtension :=
  Extension.Hom.ofAlgHom f.toAlgHom (toExtensionHom_commutes f)

/-- Compatibility of composed presentation morphisms with the structure maps to
`B`. -/
private theorem comp_commutes (f : Hom Q T) (g : Hom P Q) :
    T.toAlgHom.comp (f.toAlgHom.comp g.toAlgHom) = P.toAlgHom :=
  by
    ext x
    simp only [AlgHom.comp_apply]
    rw [toAlgHom_commutes f, toAlgHom_commutes g]

/-- Composition of morphisms of restricted-power-series presentations. -/
@[no_expose] def comp (f : Hom Q T) (g : Hom P Q) : Hom P T where
  toAlgHom := f.toAlgHom.comp g.toAlgHom
  continuous_toAlgHom := f.continuous_toAlgHom.comp g.continuous_toAlgHom
  commutes := comp_commutes f g

/-- The Jacobian matrix of a morphism of presentations, acting on the free
module of Kähler generators. -/
def jacobianOnVars [Fintype ι] (f : Hom P Q) : (ι → B) →ₗ[B] (ι' → B) :=
  LinearMap.pi fun j ↦
    ∑ i, LinearMap.smulRight (LinearMap.proj i) (Q.toAlgHom (pderiv j (f.val i)))

/-- The Jacobian of a presentation morphism is given on coordinates by
restricted partials of the images of the source variables. -/
theorem jacobianOnVars_apply [Fintype ι] (f : Hom P Q) (dx : ι → B) (j : ι') :
    jacobianOnVars f dx j = ∑ i, dx i * Q.toAlgHom (pderiv j (f.val i)) :=
  by
    simp [jacobianOnVars, val_apply]

end Hom

end Presentation

variable {ι' : Type u}
variable {P : Presentation A B ι} {Q : Presentation A B ι'}

/-- The degree-one component of the chain map induced by a morphism of
presentations commutes with the Jacobian differentials. -/
private theorem chainMap_one_zero_comm [Fintype ι] [Fintype ι'] (f : Presentation.Hom P Q) :
    ModuleCat.ofHom (Cotangent.map f.toExtensionHom) ≫ (complex Q).d 1 0 =
      (complex P).d 1 0 ≫ ModuleCat.ofHom (Presentation.Hom.jacobianOnVars f) :=
  sorry

/-- Higher components of the induced chain map are zero, and the resulting
squares commute. -/
private theorem chainMap_succ_comm [Fintype ι] [Fintype ι'] (f : Presentation.Hom P Q) (n : ℕ)
    (p :
      Σ' (zero : (complex P).X n ⟶ (complex Q).X n)
        (one : (complex P).X (n + 1) ⟶ (complex Q).X (n + 1)),
        one ≫ (complex Q).d (n + 1) n = (complex P).d (n + 1) n ≫ zero) :
    (0 : (complex P).X (n + 2) ⟶ (complex Q).X (n + 2)) ≫ (complex Q).d (n + 2) (n + 1) =
      (complex P).d (n + 2) (n + 1) ≫ p.2.1 := by
  have h : (complex P).d (n + 2) (n + 1) = 0 := by
    unfold complex
    rw [ChainComplex.mk'_d]
    exact CategoryTheory.Limits.comp_zero
  rw [CategoryTheory.Limits.zero_comp, h, CategoryTheory.Limits.zero_comp]

/-- The map of restricted naive cotangent complexes induced by a morphism of
presentations, given on `J / J²` by the conormal map and on `dx_i` by the
Jacobian of the images of the variables. -/
@[no_expose] def chainMap [Fintype ι] [Fintype ι'] (f : Presentation.Hom P Q) :
    complex P ⟶ complex Q :=
  ChainComplex.mkHom _ _
    (ModuleCat.ofHom (Presentation.Hom.jacobianOnVars f))
    (ModuleCat.ofHom (Cotangent.map f.toExtensionHom))
    (chainMap_one_zero_comm f)
    (fun n p ↦ ⟨0, chainMap_succ_comm f n p⟩)

/-- The degree-zero component of an induced chain map is the Jacobian of the
images of the variables. -/
theorem chainMap_f_zero [Fintype ι] [Fintype ι'] (f : Presentation.Hom P Q) :
    (chainMap f).f 0 = ModuleCat.ofHom (Presentation.Hom.jacobianOnVars f) := by
  exact ChainComplex.mkHom_f_0 ..

/-- The degree-one component of an induced chain map is the induced conormal
map. -/
theorem chainMap_f_one [Fintype ι] [Fintype ι'] (f : Presentation.Hom P Q) :
    (chainMap f).f 1 = ModuleCat.ofHom (Cotangent.map f.toExtensionHom) := by
  exact ChainComplex.mkHom_f_1 ..

end Algebra.NaiveCotangent.Restricted
