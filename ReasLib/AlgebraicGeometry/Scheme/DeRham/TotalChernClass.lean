module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.FirstChern
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Pullback
public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The even absolute de Rham algebra

The algebra and its maps below are fixed by de Rham cohomology, rather than supplied by
a realization model. The geometric domain needed to construct total Chern classes is
separate: in particular, this file does not choose a projective bundle from an existence
statement. The namespace avoids the older Chapter 50 realization-model declarations.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Even

/-- The unique structure morphism to the universe-compatible model of `Spec ℤ`. -/
def base (X : Scheme.{u}) : X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  specULiftZIsTerminal.from X

/-- The square defining absolute de Rham pullback. -/
theorem baseSquare {X Y : Scheme.{u}} (f : X ⟶ Y) :
    CommSq f (base X) (base Y) (𝟙 _) := by
  constructor
  exact specULiftZIsTerminal.hom_ext _ _

/-- The degree `i` piece is actual relative de Rham cohomology over `Spec ℤ`. -/
abbrev piece (X : Scheme.{u}) (i : ℕ) : Type u := cohomology (base X) (2 * (i : ℤ))

/-- The underlying additive group is the direct sum, not the product, of the even groups. -/
abbrev Algebra (X : Scheme.{u}) := ⨁ i : ℕ, piece X i

/-- Cup multiplication with the explicit equality of cohomological degrees. -/
def cup (X : Scheme.{u}) (i j : ℕ) : piece X i →+ piece X j →+ piece X (i + j) :=
  let transport : cohomology (base X) (2 * (i : ℤ) + 2 * (j : ℤ)) →+
      piece X (i + j) :=
    (eqToHom (congrArg (cohomology (base X)) (by push_cast; ring))).hom.toAddMonoidHom
  let product := (CanonicalAction.cupBilinear (base X)
    (2 * (i : ℤ)) (2 * (j : ℤ))).toAddMonoidHom
  { toFun := fun a ↦ transport.comp (product a).toAddMonoidHom
    map_zero' := by ext b; simp
    map_add' := by intro a b; ext c; simp }

/-- The homogeneous unit is the class of the constant section one. -/
def unit (X : Scheme.{u}) : piece X 0 := ClassAction.cohomologyOneCanonical (base X)

instance pieceGOne (X : Scheme.{u}) : GradedMonoid.GOne (piece X) := ⟨unit X⟩

instance pieceGNonUnitalNonAssocSemiring (X : Scheme.{u}) :
    DirectSum.GNonUnitalNonAssocSemiring (piece X) where
  mul := fun {i j} a b ↦ cup X i j a b
  mul_zero := fun _ ↦ map_zero _
  zero_mul := fun b ↦ by change cup X _ _ 0 b = 0; simp
  mul_add := fun _ _ _ ↦ map_add _ _ _
  add_mul := fun _ _ _ ↦ by change cup X _ _ (_ + _) _ = _; simp

/-- The constant-one de Rham class is a left unit for cup product.
This is a de Rham unit-law obligation, with the multiplication already specified. -/
theorem cup_one_mul (X : Scheme.{u}) (a : GradedMonoid (piece X)) :
    1 * a = a := sorry

/-- Associativity of the specified de Rham cup product, including degree transports. -/
theorem cup_assoc (X : Scheme.{u}) (a b c : GradedMonoid (piece X)) :
    a * b * c = a * (b * c) := sorry

/-- The Koszul sign is one on the even cohomological degrees. -/
theorem cup_comm (X : Scheme.{u}) (a b : GradedMonoid (piece X)) :
    a * b = b * a := sorry

instance pieceGCommRing (X : Scheme.{u}) : DirectSum.GCommRing (piece X) where
  one := unit X
  mul := fun {i j} a b ↦ cup X i j a b
  mul_zero := fun _ ↦ map_zero _
  zero_mul := fun b ↦ by change cup X _ _ 0 b = 0; simp
  mul_add := fun _ _ _ ↦ map_add _ _ _
  add_mul := fun _ _ _ ↦ by change cup X _ _ (_ + _) _ = _; simp
  one_mul := cup_one_mul X
  mul_one := fun a ↦ (cup_comm X a 1).trans (cup_one_mul X a)
  mul_assoc := cup_assoc X
  mul_comm := cup_comm X
  natCast := fun n ↦ n • unit X
  natCast_zero := zero_nsmul _
  natCast_succ := fun n ↦ by simp [add_nsmul]
  intCast := fun n ↦ n • unit X
  intCast_ofNat := fun n ↦ by simp
  intCast_negSucc_ofNat := fun n ↦ by simp

/-- The direct-sum algebra has the commutative ring structure induced by cup product. -/
instance algebraCommRing (X : Scheme.{u}) : CommRing (Algebra X) := inferInstance

/-- Multiplication of homogeneous inclusions is cup multiplication. -/
theorem of_mul_of (X : Scheme.{u}) (i j : ℕ) (a : piece X i) (b : piece X j) :
    DirectSum.of (piece X) i a * DirectSum.of (piece X) j b =
      DirectSum.of (piece X) (i + j) (cup X i j a b) :=
  DirectSum.of_mul_of a b

/-- The degree `i` submodule is the image of the actual homogeneous inclusion. -/
def grade (X : Scheme.{u}) (i : ℕ) : Submodule ℤ (Algebra X) :=
  LinearMap.range (DirectSum.lof ℤ ℕ (piece X) i)

/-- The inverse to a homogeneous inclusion is evaluation at its degree; no choice is used. -/
def componentEquiv (X : Scheme.{u}) (i : ℕ) : grade X i ≃+ piece X i where
  toFun := fun a ↦ a.val i
  invFun := fun a ↦ ⟨DirectSum.of (piece X) i a, ⟨a, rfl⟩⟩
  left_inv := by
    rintro ⟨a, b, rfl⟩
    apply Subtype.ext
    change DirectSum.of (piece X) i ((DirectSum.of (piece X) i b) i) =
      DirectSum.of (piece X) i b
    simp
  right_inv := by intro a; simp
  map_add' := by intros; rfl

/-- Include an even cohomology class in its homogeneous submodule. -/
def inclusion (X : Scheme.{u}) (i : ℕ) : piece X i →+ grade X i :=
  (componentEquiv X i).symm.toAddMonoidHom

@[simp] theorem inclusion_coe (X : Scheme.{u}) (i : ℕ) (a : piece X i) :
    (inclusion X i a : Algebra X) = DirectSum.of (piece X) i a := rfl

/-- Decomposition replaces each coordinate by its homogeneous inclusion. -/
def decompose (X : Scheme.{u}) : Algebra X →+ ⨁ i, grade X i :=
  DirectSum.toAddMonoid fun i ↦
    (DirectSum.of (fun j ↦ ↥(grade X j)) i).comp (inclusion X i)

instance gradeDecomposition (X : Scheme.{u}) : DirectSum.Decomposition (grade X) :=
  DirectSum.Decomposition.ofAddHom (grade X) (decompose X)
    (by
      apply DFinsupp.addHom_ext'
      intro i
      apply AddMonoidHom.ext
      intro a
      change DirectSum.coeAddMonoidHom (grade X)
        (decompose X (DirectSum.of (piece X) i a)) = DirectSum.of (piece X) i a
      rw [decompose, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
        DirectSum.coeAddMonoidHom_of, inclusion_coe])
    (by
      apply DFinsupp.addHom_ext'
      intro i
      apply AddMonoidHom.ext
      intro a
      change decompose X (DirectSum.coeAddMonoidHom (grade X)
        (DirectSum.of (fun j ↦ ↥(grade X j)) i a)) =
          DirectSum.of (fun j ↦ ↥(grade X j)) i a
      rw [DirectSum.coeAddMonoidHom_of]
      obtain ⟨b, hb⟩ := a.property
      have ha : a = inclusion X i b := Subtype.ext hb.symm
      rw [ha]
      change decompose X (DirectSum.of (piece X) i b) =
        DirectSum.of (fun j ↦ ↥(grade X j)) i (inclusion X i b)
      rw [decompose, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply])

instance gradeMonoid (X : Scheme.{u}) : SetLike.GradedMonoid (grade X) where
  one_mem := ⟨unit X, rfl⟩
  mul_mem := by
    rintro i j a b ⟨a', rfl⟩ ⟨b', rfl⟩
    exact ⟨cup X i j a' b', (of_mul_of X i j a' b').symm⟩

instance gradedAlgebra (X : Scheme.{u}) : GradedAlgebra (grade X) :=
  { gradeDecomposition X, gradeMonoid X with }

/-- Pullback is induced by the specified relative de Rham complex map. -/
def pullbackPiece {X Y : Scheme.{u}} (f : X ⟶ Y) (i : ℕ) : piece Y i →+ piece X i :=
  letI := RingedSite.Hom.modulePushforwardToDerived.hasRightDerived
    (Cohomology.coefficientHom (baseSquare f))
  (Cohomology.restrictedPullback (baseSquare f) (2 * (i : ℤ))).hom.toAddMonoidHom

/-- Absolute de Rham pullback, extended coordinatewise to the direct sum. -/
def pullback {X Y : Scheme.{u}} (f : X ⟶ Y) : Algebra Y →+ Algebra X :=
  DirectSum.map (pullbackPiece f)

@[simp] theorem pullback_of {X Y : Scheme.{u}} (f : X ⟶ Y)
    (i : ℕ) (a : piece Y i) :
    pullback f (DirectSum.of (piece Y) i a) =
      DirectSum.of (piece X) i (pullbackPiece f i a) := DirectSum.map_of _ _ _

/-- Pullback preserves the unit of the actual de Rham algebra. -/
theorem pullback_one {X Y : Scheme.{u}} (f : X ⟶ Y) :
    pullback f 1 = 1 := sorry

/-- Pullback preserves the actual de Rham cup product. -/
theorem pullback_mul {X Y : Scheme.{u}} (f : X ⟶ Y) (a b : Algebra Y) :
    pullback f (a * b) = pullback f a * pullback f b := sorry

/-- Pullback along the identity square is the identity on even de Rham cohomology. -/
theorem pullback_id (X : Scheme.{u}) (a : Algebra X) :
    pullback (𝟙 X) a = a := sorry

/-- Pullbacks of the specified de Rham complex maps compose contravariantly. -/
theorem pullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (a : Algebra Z) :
    pullback (f ≫ g) a = pullback f (pullback g a) := sorry

/-- Pullback bundled as a ring homomorphism; its function is fixed independently of its laws. -/
def pullbackRingHom {X Y : Scheme.{u}} (f : X ⟶ Y) : Algebra Y →+* Algebra X :=
  { pullback f with map_one' := pullback_one f, map_mul' := pullback_mul f }

/-- The canonical contravariant even de Rham algebra on all schemes.
It can be restricted to qcqs schemes by precomposing with the opposite inclusion. -/
def functor : Scheme.{u}ᵒᵖ ⥤ RingCat.{u} where
  obj X := RingCat.of (Algebra X.unop)
  map f := RingCat.ofHom (pullbackRingHom f.unop)
  map_id X := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    exact pullback_id X.unop a
  map_comp f g := by
    apply RingCat.hom_ext
    apply RingHom.ext
    intro a
    exact pullback_comp g.unop f.unop a

/-- Pullback preserves the displayed homogeneous submodules. -/
theorem pullback_mem {X Y : Scheme.{u}} (f : X ⟶ Y) (i : ℕ) (a : grade Y i) :
    pullback f a ∈ grade X i := by
  obtain ⟨b, hb⟩ := a.property
  refine ⟨pullbackPiece f i b, ?_⟩
  change DirectSum.of (piece X) i _ = _
  rw [← hb]
  exact (pullback_of f i b).symm

/-- The degree-one class uses the existing `dlog` Picard first-Chern homomorphism. -/
def firstChern (X : Scheme.{u}) : X.PicardGroup →+ grade X 1 :=
  (inclusion X 1).comp (firstChernClassOfPicard (base X))

/-- The canonical first Chern class is exactly the existing relative de Rham class. -/
@[simp] theorem firstChern_component (X : Scheme.{u}) (L : X.PicardGroup) :
    componentEquiv X 1 (firstChern X L) = firstChernClassOfPicard (base X) L :=
  (componentEquiv X 1).apply_symm_apply _

/-- Naturality of the existing `dlog` Chern class for the specified absolute pullback. -/
theorem firstChern_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.PicardGroup) :
    pullback f (firstChern Y L) =
      (firstChern X (Scheme.Hom.picardPullback f L) : Algebra X) := sorry

end AlgebraicGeometry.Scheme.DeRham.Even
