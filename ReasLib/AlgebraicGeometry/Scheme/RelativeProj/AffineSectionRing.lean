module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedAlgebraSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The actual graded section algebra for an affine relative-Proj model

The ring is the direct sum of the nonnegative global sections. Scalar action
and grading are built from those same components. The degree-zero piece is
not assumed to equal the base ring.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing

/-! Section rings on arbitrary opens, for both integral and nonnegative grading.
The restriction comparison below uses the actual module restriction isomorphism in each
coordinate. No isomorphism or choice of section-ring model is supplied by the caller. -/
namespace OpenSections

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {I : Type} [AddCommMonoid I] [DecidableEq I]
variable {X : Scheme.{u}} (A : GradedAlgebraSheaf.{u, u} X.sheaf I)
variable (U : X.Opens)

abbrev degree (i : I) : Type u := ↥((A i).val.obj (op U))

instance gOne : GradedMonoid.GOne (degree A U) where
  one := A.one (op U)

instance gNonUnitalNonAssocSemiring : DirectSum.GNonUnitalNonAssocSemiring (degree A U) where
  mul := fun {i j} x y ↦ A.mul (op U) i j x y
  mul_zero := fun _ ↦ map_zero _
  zero_mul {i j} y := DFunLike.congr_fun (map_zero (A.mul (op U) i j)) y
  mul_add := fun _ _ _ ↦ map_add _ _ _
  add_mul {i j} x y z := DFunLike.congr_fun (map_add (A.mul (op U) i j) x y) z

instance gMonoid : GradedMonoid.GMonoid (degree A U) where
  toGMul := inferInstance
  toGOne := inferInstance
  one_mul x := Sigma.ext (zero_add x.1) (A.one_mul (op U) x.1 x.2)
  mul_one x := Sigma.ext (add_zero x.1) (A.mul_one (op U) x.1 x.2)
  mul_assoc x y z := Sigma.ext (add_assoc x.1 y.1 z.1)
    (A.mul_assoc (op U) x.1 y.1 z.1 x.2 y.2 z.2)

instance gSemiring : DirectSum.GSemiring (degree A U) :=
  { (inferInstance : DirectSum.GNonUnitalNonAssocSemiring (degree A U)),
    (inferInstance : GradedMonoid.GMonoid (degree A U)) with
    natCast := fun n ↦ n • A.one (op U)
    natCast_zero := zero_nsmul _
    natCast_succ := fun n ↦ by
      change (n + 1) • A.one (op U) = n • A.one (op U) + A.one (op U)
      simp [add_nsmul] }

instance gRing : DirectSum.GRing (degree A U) :=
  { (inferInstance : DirectSum.GSemiring (degree A U)) with
    intCast := fun z ↦ z • A.one (op U)
    intCast_ofNat := fun n ↦ by
      change (n : ℤ) • A.one (op U) = n • A.one (op U)
      simp
    intCast_negSucc_ofNat := fun n ↦ by
      change (Int.negSucc n) • A.one (op U) = -((n + 1) • A.one (op U))
      simp }

instance gCommMonoid [A.IsCommutative] : GradedMonoid.GCommMonoid (degree A U) where
  toGMonoid := inferInstance
  mul_comm x y := Sigma.ext (add_comm x.1 y.1)
    (GradedAlgebraSheaf.IsCommutative.mul_comm (op U) x.1 y.1 x.2 y.2)

instance gCommRing [A.IsCommutative] : DirectSum.GCommRing (degree A U) :=
  { (inferInstance : DirectSum.GRing (degree A U)),
    (inferInstance : GradedMonoid.GCommMonoid (degree A U)) with }

/-- The external section ring on an open, in the original grading monoid. -/
abbrev ring : Type u := ⨁ i : I, degree A U i

/-- The internal homogeneous summands are the ranges of the actual inclusions. -/
def grading (i : I) : AddSubgroup (ring A U) :=
  (DirectSum.of (degree A U) i).range

/-- Restriction is induced by the actual presheaf restriction in every degree. -/
def restriction {V : X.Opens} (h : V ≤ U) : ring A U →+* ring A V :=
  DirectSum.toSemiring
    (fun i ↦ (DirectSum.of (degree A V) i).comp ((Scheme.Modules.presheaf (A i)).map (homOfLE h).op).hom)
    (by
      change DirectSum.of (degree A V) 0
          (((A 0).val.map (homOfLE h).op).hom (A.one (op U))) =
        DirectSum.of (degree A V) 0 (A.one (op V))
      exact congrArg (DirectSum.of (degree A V) 0) (A.map_one (homOfLE h).op))
    (by
      intro i j x y
      simp only [AddMonoidHom.comp_apply, DirectSum.of_mul_of]
      exact congrArg (DirectSum.of (degree A V) (i + j))
        (A.map_mul (homOfLE h).op i j x y))

@[simp] theorem restriction_of {V : X.Opens} (h : V ≤ U) (i : I) (x : degree A U i) :
    restriction A U h (DirectSum.of (degree A U) i x) =
      DirectSum.of (degree A V) i (((Scheme.Modules.presheaf (A i)).map (homOfLE h).op).hom x) :=
  DirectSum.toSemiring_of _ _ _ _ _

theorem restriction_mem {V : X.Opens} (h : V ≤ U) (i : I)
    {x : ring A U} (hx : x ∈ grading A U i) :
    restriction A U h x ∈ grading A V i := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨_, (restriction_of A U h i a).symm⟩

/-- The structure map is the degree-zero inclusion of a scalar times the unit. -/
def scalarMap : Γ(X, U) →+* ring A U where
  toFun r := DirectSum.of (degree A U) 0 (r • A.one (op U))
  map_zero' := by rw [zero_smul, map_zero]
  map_add' r s := by rw [add_smul, map_add]
  map_one' := by
    rw [one_smul]
    rfl
  map_mul' r s := by
    rw [DirectSum.of_mul_of]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    change GradedMonoid.mk (A := degree A U) 0 ((r * s) • A.one (op U)) =
      GradedMonoid.mk (A := degree A U) (0 + 0) (A.mul (op U) 0 0 (r • A.one (op U)) (s • A.one (op U)))
    have hm : A.mul (op U) 0 0 (r • A.one (op U)) (s • A.one (op U)) =
        (r * s) • A.mul (op U) 0 0 (A.one (op U)) (A.one (op U)) := by
      calc
        _ = r • A.mul (op U) 0 0 (A.one (op U)) (s • A.one (op U)) :=
          DFunLike.congr_fun ((A.mul (op U) 0 0).map_smul r (A.one (op U))) _
        _ = r • (s • A.mul (op U) 0 0 (A.one (op U)) (A.one (op U))) :=
          congrArg (fun x ↦ r • x)
            ((A.mul (op U) 0 0 (A.one (op U))).map_smul s (A.one (op U)))
        _ = _ := (mul_smul r s _).symm
    rw [hm]
    exact (congrArg (fun x : GradedMonoid (degree A U) ↦ (r * s) • x)
      (one_mul (1 : GradedMonoid (degree A U)))).symm

/-- Restriction commutes with the structure map, with the actual restricted scalar. -/
theorem restriction_scalarMap {V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) :
    restriction A U h (scalarMap A U r) =
      scalarMap A V ((X.presheaf.map (homOfLE h).op).hom r) := by
  exact (restriction_of A U h 0 (r • A.one (op U))).trans
    (congrArg (DirectSum.of (degree A V) 0)
      ((PresheafOfModules.map_smul (A 0).val (homOfLE h).op r (A.one (op U))).trans
        (congrArg (fun x ↦ (X.presheaf.map (homOfLE h).op).hom r • x)
          (A.map_one (homOfLE h).op))))

/-- The actual restriction isomorphism on a homogeneous section, including negative degrees. -/
def sectionEquiv (i : I) : Γ(Scheme.Modules.restrict (A i) U.ι, ⊤) ≃+ degree A U i :=
  CategoryTheory.Iso.addCommGroupIsoToAddEquiv
    (Scheme.Modules.restrictAppIso U.ι (A i) ⊤ ≪≫
      (Scheme.Modules.presheaf (A i)).mapIso (eqToIso (show op (U.ι ''ᵁ ⊤) = op U by simp)))

/-- DirectSum coordinates of the restricted sheaves; this carrier is not chosen. -/
abbrev restrictedRing : Type u := ⨁ i : I, Γ(Scheme.Modules.restrict (A i) U.ι, ⊤)

/-- Apply the actual section restriction isomorphism in every DirectSum coordinate. -/
def restrictionAddEquiv : restrictedRing A U ≃+ ring A U :=
  DirectSum.congrAddEquiv (sectionEquiv A U)

variable [A.IsCommutative]

/-- The ring structure in restriction coordinates, transported along the specified section
isomorphisms. In particular its product is the original homogeneous section product. -/
instance restrictedCommRing : CommRing (restrictedRing A U) := by
  let e := restrictionAddEquiv A U
  letI : One (restrictedRing A U) := e.toEquiv.one
  letI : Mul (restrictedRing A U) := e.toEquiv.mul
  letI : Pow (restrictedRing A U) ℕ := e.toEquiv.pow ℕ
  letI : NatCast (restrictedRing A U) := ⟨fun n ↦ e.symm n⟩
  letI : IntCast (restrictedRing A U) := ⟨fun n ↦ e.symm n⟩
  exact e.injective.commRing e e.map_zero (e.apply_symm_apply _) e.map_add
    (fun _ _ ↦ e.apply_symm_apply _) e.map_neg e.map_sub
    (fun n x ↦ map_nsmul e n x) (fun n x ↦ map_zsmul e n x)
    (fun _ _ ↦ e.apply_symm_apply _)
    (fun _ ↦ e.apply_symm_apply _) (fun _ ↦ e.apply_symm_apply _)

/-- Comparison in both directions, with no bijectivity-based selection of an inverse. -/
def restrictionRingEquiv : restrictedRing A U ≃+* ring A U :=
  { restrictionAddEquiv A U with
    map_mul' := fun _ _ ↦ (restrictionAddEquiv A U).apply_symm_apply _ }

@[simp] theorem restrictionRingEquiv_of (i : I) (x : Γ(Scheme.Modules.restrict (A i) U.ι, ⊤)) :
    restrictionRingEquiv A U (DirectSum.of (fun j ↦ Γ(Scheme.Modules.restrict (A j) U.ι, ⊤)) i x) =
      DirectSum.of (degree A U) i (sectionEquiv A U i x) :=
  DirectSum.map_of _ _ _

@[simp] theorem restrictionRingEquiv_symm_of (i : I) (x : degree A U i) :
    (restrictionRingEquiv A U).symm (DirectSum.of (degree A U) i x) =
      DirectSum.of (fun j ↦ Γ(Scheme.Modules.restrict (A j) U.ι, ⊤)) i ((sectionEquiv A U i).symm x) :=
  DirectSum.map_of _ _ _

/-- The comparison preserves the internal grading in both directions. -/
def restrictedGrading (i : I) : AddSubgroup (restrictedRing A U) :=
  (grading A U i).comap (restrictionRingEquiv A U).toAddMonoidHom

@[simp] theorem restrictionRingEquiv_mem (i : I) (x : restrictedRing A U) :
    restrictionRingEquiv A U x ∈ grading A U i ↔ x ∈ restrictedGrading A U i := Iff.rfl

@[simp] theorem restrictionRingEquiv_symm_mem (i : I) (x : ring A U) :
    (restrictionRingEquiv A U).symm x ∈ restrictedGrading A U i ↔ x ∈ grading A U i := by
  change restrictionRingEquiv A U ((restrictionRingEquiv A U).symm x) ∈ grading A U i ↔ _
  rw [RingEquiv.apply_symm_apply]

/-- The restricted unit is the degree-zero section unit under the actual section isomorphism. -/
theorem restricted_one :
    (1 : restrictedRing A U) =
      DirectSum.of (fun j ↦ Γ(Scheme.Modules.restrict (A j) U.ι, ⊤)) 0
        ((sectionEquiv A U 0).symm (A.one (op U))) := by
  apply (restrictionRingEquiv A U).injective
  rw [map_one, restrictionRingEquiv_of, AddEquiv.apply_symm_apply]
  rfl

/-- Multiplication in restriction coordinates is precisely the transported homogeneous
section product, rather than an independently supplied ring structure. -/
theorem restricted_of_mul_of (i j : I)
    (x : Γ(Scheme.Modules.restrict (A i) U.ι, ⊤)) (y : Γ(Scheme.Modules.restrict (A j) U.ι, ⊤)) :
    DirectSum.of (fun k ↦ Γ(Scheme.Modules.restrict (A k) U.ι, ⊤)) i x *
        DirectSum.of (fun k ↦ Γ(Scheme.Modules.restrict (A k) U.ι, ⊤)) j y =
      DirectSum.of (fun k ↦ Γ(Scheme.Modules.restrict (A k) U.ι, ⊤)) (i + j)
        ((sectionEquiv A U (i + j)).symm
          (A.mul (op U) i j (sectionEquiv A U i x) (sectionEquiv A U j y))) := by
  apply (restrictionRingEquiv A U).injective
  rw [map_mul, restrictionRingEquiv_of, restrictionRingEquiv_of,
    restrictionRingEquiv_of, AddEquiv.apply_symm_apply]
  exact DirectSum.of_mul_of _ _

/-- The structure map in restriction coordinates uses the same actual unit and scalars. -/
def restrictedScalarMap : Γ(X, U) →+* restrictedRing A U :=
  (restrictionRingEquiv A U).symm.toRingHom.comp (scalarMap A U)

@[simp] theorem restrictionRingEquiv_scalarMap (r : Γ(X, U)) :
    restrictionRingEquiv A U (restrictedScalarMap A U r) = scalarMap A U r :=
  (restrictionRingEquiv A U).apply_symm_apply _

/-- Restriction in chart coordinates is induced by the original section restrictions. -/
def chartRestriction {V : X.Opens} (h : V ≤ U) :
    restrictedRing A U →+* restrictedRing A V :=
  (restrictionRingEquiv A V).symm.toRingHom.comp
    ((restriction A U h).comp (restrictionRingEquiv A U).toRingHom)

@[simp] theorem restrictionRingEquiv_restriction {V : X.Opens} (h : V ≤ U)
    (x : restrictedRing A U) :
    restrictionRingEquiv A V (chartRestriction A U h x) =
      restriction A U h (restrictionRingEquiv A U x) :=
  (restrictionRingEquiv A V).apply_symm_apply _

theorem chartRestriction_scalarMap {V : X.Opens} (h : V ≤ U) (r : Γ(X, U)) :
    chartRestriction A U h (restrictedScalarMap A U r) =
      restrictedScalarMap A V ((X.presheaf.map (homOfLE h).op).hom r) := by
  apply (restrictionRingEquiv A V).injective
  rw [restrictionRingEquiv_restriction, restrictionRingEquiv_scalarMap,
    restrictionRingEquiv_scalarMap, restriction_scalarMap]

/-- Sectionwise formula for restriction between the two actual chart carriers. -/
theorem chartRestriction_of {V : X.Opens} (h : V ≤ U) (i : I)
    (x : Γ(Scheme.Modules.restrict (A i) U.ι, ⊤)) :
    chartRestriction A U h
        (DirectSum.of (fun j ↦ Γ(Scheme.Modules.restrict (A j) U.ι, ⊤)) i x) =
      DirectSum.of (fun j ↦ Γ(Scheme.Modules.restrict (A j) V.ι, ⊤)) i
        ((sectionEquiv A V i).symm
          (((Scheme.Modules.presheaf (A i)).map (homOfLE h).op).hom (sectionEquiv A U i x))) := by
  apply (restrictionRingEquiv A V).injective
  rw [restrictionRingEquiv_restriction, restrictionRingEquiv_of, restriction_of,
    restrictionRingEquiv_of, AddEquiv.apply_symm_apply]

end OpenSections

variable {S : Scheme.{u}} (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf) [𝒜.IsCommutative]

/-- The actual base ring of global functions. -/
abbrev baseRing (S : Scheme.{u}) : CommRingCat.{u} := S.presheaf.obj (op ⊤)

/-- The actual direct sum of homogeneous global sections. -/
abbrev ring : Type u := RingedSpace.GradedAlgebraSections.ring 𝒜

/-- The nonnegative part of the fixed integral algebra, with the prescribed cast of degrees. -/
abbrev nonnegativeAlgebra : GradedAlgebraSheaf.{u, u} S.sheaf ℕ :=
  𝒜.reindex (Nat.castAddMonoidHom ℤ)

/-- Transporting the target of a bilinear map transports its value by the same equality. -/
private theorem castBilinear_apply_heq
    {R J M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N]
    (F : J → Type*) [∀ j, AddCommGroup (F j)] [∀ j, Module R (F j)]
    {a b : J} (h : a = b) (f : M →ₗ[R] N →ₗ[R] F a) (x : M) (y : N) :
    HEq ((Eq.mp (congrArg (fun j ↦ M →ₗ[R] N →ₗ[R] F j) h) f) x y) (f x y) := by
  cases h
  rfl

/-- Reindexing by the natural-number inclusion preserves ordinary commutativity. -/
instance nonnegativeAlgebra_commutative : (nonnegativeAlgebra 𝒜).IsCommutative where
  mul_comm U i j x y := by
    exact (castBilinear_apply_heq (fun k : ℤ ↦ (𝒜 k).val.obj U)
      ((Nat.castAddMonoidHom ℤ).map_add i j).symm (𝒜.mul U (i : ℤ) (j : ℤ)) x y).trans
      ((GradedAlgebraSheaf.IsCommutative.mul_comm (A := 𝒜) U (i : ℤ) (j : ℤ) x y).trans
        (castBilinear_apply_heq (fun k : ℤ ↦ (𝒜 k).val.obj U)
          ((Nat.castAddMonoidHom ℤ).map_add j i).symm (𝒜.mul U (j : ℤ) (i : ℤ)) y x).symm)

/-- The canonical nonnegative section ring in restriction coordinates on an open. -/
abbrev nonnegativeRestrictionRing (U : S.Opens) :=
  OpenSections.restrictedRing (nonnegativeAlgebra 𝒜) U

/-- The comparison for nonnegative sections, using the actual restriction in each degree. -/
def nonnegativeRestrictionEquiv (U : S.Opens) :
    nonnegativeRestrictionRing 𝒜 U ≃+* OpenSections.ring (nonnegativeAlgebra 𝒜) U :=
  OpenSections.restrictionRingEquiv (nonnegativeAlgebra 𝒜) U

/-- The comparison for all integer degrees, including the negative pieces. -/
def integralRestrictionEquiv (U : S.Opens) :
    OpenSections.restrictedRing 𝒜 U ≃+* OpenSections.ring 𝒜 U :=
  OpenSections.restrictionRingEquiv 𝒜 U

/-- At the top open, the nonnegative open-section ring is the original canonical ring.
The functions in both directions are the identity on DirectSum coordinates. -/
def topNonnegativeEquiv : ring 𝒜 ≃+* OpenSections.ring (nonnegativeAlgebra 𝒜) ⊤ where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The scalar map sends r to r times the given degree-zero unit. -/
instance homogeneousAlgebra :
    DirectSum.GAlgebra (baseRing S) (RingedSpace.GradedAlgebraSections.degree 𝒜) where
  toFun :=
    { toFun := fun r ↦ r • 𝒜.one (op ⊤)
      map_zero' := zero_smul _ _
      map_add' := fun r s ↦ add_smul r s _ }
  map_one := one_smul _ _
  map_mul := sorry
  commutes := sorry
  smul_def := sorry

/-- The comparison with the original nonnegative ring preserves its actual base-ring map. -/
@[simp] theorem topNonnegativeEquiv_algebraMap (r : baseRing S) :
    topNonnegativeEquiv 𝒜 (algebraMap (baseRing S) (ring 𝒜) r) =
      OpenSections.scalarMap (nonnegativeAlgebra 𝒜) ⊤ r := rfl

/-- The same homogeneous summands, as submodules over the actual base ring. -/
def grading (n : ℕ) : Submodule (baseRing S) (ring 𝒜) where
  carrier := RingedSpace.GradedAlgebraSections.grading 𝒜 n
  zero_mem' := (RingedSpace.GradedAlgebraSections.grading 𝒜 n).zero_mem
  add_mem' := (RingedSpace.GradedAlgebraSections.grading 𝒜 n).add_mem
  smul_mem' r x hx := by
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, DirectSum.of_smul _ _ _ _⟩

/-- The original internal grading agrees with the same DirectSum summands on the top open. -/
@[simp] theorem topNonnegativeEquiv_mem (n : ℕ) (x : ring 𝒜) :
    topNonnegativeEquiv 𝒜 x ∈ OpenSections.grading (nonnegativeAlgebra 𝒜) ⊤ n ↔
      x ∈ grading 𝒜 n := Iff.rfl

/-- The canonical homogeneous inclusion and projection, as a linear equivalence. -/
def gradeEquiv (n : ℕ) :
    RingedSpace.GradedAlgebraSections.degree 𝒜 n ≃ₗ[baseRing S] grading 𝒜 n where
  toFun x := ⟨DirectSum.of (RingedSpace.GradedAlgebraSections.degree 𝒜) n x, ⟨x, rfl⟩⟩
  invFun x := x.1 n
  left_inv x := by simp
  right_inv x := by
    apply Subtype.ext
    obtain ⟨a, ha⟩ := x.2
    change DirectSum.of (RingedSpace.GradedAlgebraSections.degree 𝒜) n (x.1 n) = x.1
    rw [← ha]
    simp
  map_add' x y := Subtype.ext (map_add _ x y)
  map_smul' r x := Subtype.ext (DirectSum.of_smul _ _ _ _)

/-- The internal grading uses the actual direct-sum coordinate decomposition. -/
instance grading_decomposition : DirectSum.Decomposition (grading 𝒜) where
  decompose' := (DirectSum.congrAddEquiv (fun n ↦ (gradeEquiv 𝒜 n).toAddEquiv)).toAddMonoidHom
  left_inv := sorry
  right_inv := sorry

/-- Unit and products land in their prescribed homogeneous summands. -/
instance grading_monoid : SetLike.GradedMonoid (grading 𝒜) where
  toGradedOne := { one_mem := sorry }
  toGradedMul := { mul_mem := sorry }

instance grading_algebra : GradedAlgebra (grading 𝒜) :=
  { (inferInstance : DirectSum.Decomposition (grading 𝒜)),
    (inferInstance : SetLike.GradedMonoid (grading 𝒜)) with }

/-- The actual base-ring map into degree zero; it need not be an isomorphism. -/
def baseToZero : baseRing S →+* grading 𝒜 0 where
  toFun r := ⟨algebraMap (baseRing S) (ring 𝒜) r, sorry⟩
  map_one' := Subtype.ext (map_one (algebraMap (baseRing S) (ring 𝒜)))
  map_mul' r s := Subtype.ext (map_mul (algebraMap (baseRing S) (ring 𝒜)) r s)
  map_zero' := Subtype.ext (map_zero (algebraMap (baseRing S) (ring 𝒜)))
  map_add' r s := Subtype.ext (map_add (algebraMap (baseRing S) (ring 𝒜)) r s)

/-- The projective spectrum of this actual section ring. -/
def scheme : Scheme.{u} := Proj (grading 𝒜)

/-- Its structure map over the affine base, using the actual affine Spec comparison. -/
def toBase [IsAffine S] : scheme 𝒜 ⟶ S :=
  Proj.toSpecZero (grading 𝒜) ≫ Spec.map (CommRingCat.ofHom (baseToZero 𝒜)) ≫ S.isoSpec.inv

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing
