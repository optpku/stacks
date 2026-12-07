module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.HomologyMaps
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits.Product
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.Representability
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category

/-!
# Two-step property I embeddings
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open scoped DifferentialGradedModule

namespace DifferentialGradedModule.PropertyI

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

/-- A two-step property I embedding records an admissible extension of two products of shifts of
`Aᵛ`, together with a map which is monic on the underlying graded module and on incoming
differential cokernels. -/
@[stacks 09KT "two-step property-I embeddings"]
structure Embedding (M : DifferentialGradedModule.{u, v} A) where
  /-- The admissible two-step presentation of the target. -/
  sequence : ShortComplex (DifferentialGradedModule.{u, v} A)
  /-- The presentation is admissibly short exact. -/
  admissible : DifferentialGradedModule.IsAdmissibleShortExact sequence
  /-- The chosen product-of-dual-shifts presentation of the left term. -/
  leftPiece : Piece A sequence.X₁
  /-- The chosen product-of-dual-shifts presentation of the right term. -/
  rightPiece : Piece A sequence.X₃
  /-- The embedding map into the middle term. -/
  ι : M ⟶ sequence.X₂
  /-- The embedding is monic after forgetting the differential. -/
  gradedMono : Mono ((forgetToGraded A).map ι)
  /-- The embedding is monic on incoming-differential cokernels in every degree. -/
  cokernelMono : Hom.MonoOnDifferentialCokernels ι

namespace Embedding

set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] toGraded

/-- The target module of a two-step property I embedding. -/
abbrev target {M : DifferentialGradedModule.{u, v} A} (E : Embedding A M) :=
  E.sequence.X₂

/-- The left term of a two-step property I embedding is a product of shifted dual regular
modules. -/
theorem left_mem {M : DifferentialGradedModule.{u, v} A} (E : Embedding A M) :
    IsProductOfShifts A E.sequence.X₁ := ⟨E.leftPiece⟩

/-- The right term of a two-step property I embedding is a product of shifted dual regular
modules. -/
theorem right_mem {M : DifferentialGradedModule.{u, v} A} (E : Embedding A M) :
    IsProductOfShifts A E.sequence.X₃ := ⟨E.rightPiece⟩

/-- A two-step property I embedding is monic in the category of right DG modules. -/
instance ιMono {M : DifferentialGradedModule.{u, v} A} (E : Embedding A M) : Mono E.ι :=
  Functor.mono_of_mono_map (forgetToGraded A) E.gradedMono

/-- The target of a two-step property I embedding has property I. -/
theorem target_hasPropertyI {M : DifferentialGradedModule.{u, v} A} (E : Embedding A M) :
    HasPropertyI A E.target := sorry

/-- All homogeneous characters, rather than a choice of one separating character per element.
The degree `k` character is a character of `M^{-k}`. -/
abbrev characterIndex (M : DifferentialGradedModule.{u, v} A) : Type v :=
  Σ k : ℤ, CharacterModule (M.X (-k))

/-- All closed character maps.  By 09K4 these are precisely the characters annihilating
incoming boundaries.  Keeping all maps avoids selecting any character using existence. -/
abbrev closedCharacterIndex (M : DifferentialGradedModule.{u, v} A) : Type v :=
  Σ k : ℤ, (M ⟶ Aᵛ[k])

/-- The two kinds of factors in the good-sub construction. -/
abbrev factorIndex (M : DifferentialGradedModule.{u, v} A) : Type v :=
  characterIndex A M ⊕ closedCharacterIndex A M

/-- Both kinds of left factors have shift `k`. -/
def factorDegree (M : DifferentialGradedModule.{u, v} A) : factorIndex A M → ℤ :=
  Sum.elim Sigma.fst Sigma.fst

/-- The left factors: one `Aᵛ[k]` for every homogeneous or closed character. -/
def leftFactor (M : DifferentialGradedModule.{u, v} A) (i : factorIndex A M) :
    DifferentialGradedModule.{u, v} A := DifferentialGradedModule.shift A.dualRegularModule (factorDegree A M i)

/-- The middle factors.  For a homogeneous character use the dual two-generator disk,
in identity-cone coordinates; for a closed character use `Aᵛ[k]` itself.  The disk row is
`Aᵛ[k] → Cone(id_{Aᵛ[k]}) → (Aᵛ[k])[1]`. -/
def middleFactor (M : DifferentialGradedModule.{u, v} A) :
    factorIndex A M → DifferentialGradedModule.{u, v} A
  | .inl i => mappingCone (𝟙 (Aᵛ[i.1]))
  | .inr i => Aᵛ[i.1]

/-- Only the disk factors contribute to the right term, with shift `k + 1`. -/
def rightFactor (M : DifferentialGradedModule.{u, v} A) (i : characterIndex A M) :
    DifferentialGradedModule.{u, v} A := DifferentialGradedModule.shift A.dualRegularModule (i.1 + 1)

/-- Coordinate inclusions into disks, or the identity on the added closed-character factors. -/
def factorInclusion (M : DifferentialGradedModule.{u, v} A) (i : factorIndex A M) :
    leftFactor A M i ⟶ middleFactor A M i :=
  match i with
  | .inl i => MappingCone.inclusion (𝟙 (Aᵛ[i.1]))
  | .inr _ => 𝟙 _

/-- The left map of the two-step row, formed by the actual degreewise product lift. -/
def twoStepInclusion (M : DifferentialGradedModule.{u, v} A) :
    Product.obj (leftFactor A M) ⟶ Product.obj (middleFactor A M) :=
  Product.lift _ fun i ↦ Product.proj _ i ≫ factorInclusion A M i

/-- The right map projects each disk to its second coordinate and reindexes the successive
shifts using the explicit shift-addition isomorphism. -/
def twoStepProjection (M : DifferentialGradedModule.{u, v} A) :
    Product.obj (middleFactor A M) ⟶ Product.obj (rightFactor A M) :=
  Product.lift _ fun i ↦
    Product.proj _ (.inl i) ≫ MappingCone.projection (𝟙 (Aᵛ[i.1])) ≫
      (Shift.addApp A.dualRegularModule i.1 1).inv

/-- The actual two-step row, with no kernel or cokernel object chosen from existence. -/
def twoStepSequence (M : DifferentialGradedModule.{u, v} A) :
    ShortComplex (DifferentialGradedModule.{u, v} A) where
  f := twoStepInclusion A M
  g := twoStepProjection A M
  zero := by
    apply hom_ext
    intro n x
    funext i
    change (Shift.addApp A.dualRegularModule i.1 1).inv.hom n 0 = 0
    exact map_zero _

private theorem castCharacterAction {N : ℤ → ModuleCat.{v} R} {P Q : ModuleCat.{v} R}
    {i j : ℤ} (h : i = j) (f : P →ₗ[R] Q →ₗ[R] N i) (x : P) (a : Q) :
    ModuleCat.castLinearMap
        (congrArg (fun n ↦ ModuleCat.of R (Q →ₗ[R] N n)) h) f x a =
      cast (congrArg (fun n ↦ (N n : Type v)) h) (f x a) := by
  cases h
  rfl

/-- The homogeneous character's action-pairing map, regarded as a degree-zero graded map
into the corresponding shifted dual. -/
def characterGradedMap (M : DifferentialGradedModule.{u, v} A) (i : characterIndex A M) :
    Graded.Hom M.toGraded (Aᵛ[i.1]).toGraded where
  hom n := PontryaginRepresentable.gradedHomOfCharacter M i.1 i.2 n
  comm_smul p q x a := by
    change PontryaginRepresentable.gradedHomOfCharacter M i.1 i.2 (p + q) (M.smul p q x a) =
      ModuleCat.castLinearMap
        (congrArg (fun n ↦ ModuleCat.of R (A.X q →ₗ[R] A.dualRegularModule.X n))
          (shift_smul_index p q i.1)) (A.dualRegularModule.smul (p + i.1) q) _ a
    rw [castCharacterAction (shift_smul_index p q i.1)]
    exact (PontryaginRepresentable.gradedHomOfCharacter M i.1 i.2).property p q x a

/-- Disk coordinates for the character indexed by `i`: its graded evaluation and its
failure to commute with the differential. -/
def diskMapLinear (M : DifferentialGradedModule.{u, v} A) (i : characterIndex A M) (n : ℤ) :
    M.X n →ₗ[R] (mappingCone (𝟙 (Aᵛ[i.1]))).X n :=
  let f := characterGradedMap A M i
  (f.hom n).prod (((f.hom (n + 1)).comp (M.d n)) - ((Aᵛ[i.1]).d n).comp (f.hom n))

/-- The differential defect of the graded character map respects the identity-cone action. -/
theorem diskMap_comm_smul (M : DifferentialGradedModule.{u, v} A) (i : characterIndex A M)
    (p q : ℤ) (x : M.X p) (a : A.X q) :
    diskMapLinear A M i (p + q) (M.smul p q x a) =
      (mappingCone (𝟙 (Aᵛ[i.1]))).smul p q (diskMapLinear A M i p x) a := sorry

/-- The disk-evaluation DG morphism, given by the displayed pair in every degree. -/
def diskMap (M : DifferentialGradedModule.{u, v} A) (i : characterIndex A M) :
    M ⟶ mappingCone (𝟙 (Aᵛ[i.1])) where
  hom := diskMapLinear A M i
  comm_d n x := by
    let f := characterGradedMap A M i
    let N := Aᵛ[i.1]
    apply Prod.ext
    · change f.hom (n + 1) (M.d n x) =
        N.d n (f.hom n x) + (f.hom (n + 1) (M.d n x) - N.d n (f.hom n x))
      abel
    · change f.hom (n + 1 + 1) (M.d (n + 1) (M.d n x)) -
          N.d (n + 1) (f.hom (n + 1) (M.d n x)) =
        0 + -(N.d (n + 1) (f.hom (n + 1) (M.d n x) - N.d n (f.hom n x)))
      rw [zero_add, M.d_sq, map_zero, map_sub, N.d_sq]
      abel
  comm_smul := diskMap_comm_smul A M i

/-- The disk lift of every homogeneous character, together with evaluation at every closed
character.  Its disk coordinates are `(h x, h (d x) - d (h x))`. -/
def twoStepMap (M : DifferentialGradedModule.{u, v} A) :
    M ⟶ Product.obj (middleFactor A M) :=
  Product.lift _ fun i ↦ match i with
    | .inl i => diskMap A M i
    | .inr i => i.2

/-- The explicitly specified row is split exact on graded modules: use the first-coordinate
retractions on disks, their second-coordinate sections, and the identity on closed factors. -/
theorem twoStep_admissible (M : DifferentialGradedModule.{u, v} A) :
    DifferentialGradedModule.IsAdmissibleShortExact (twoStepSequence A M) := sorry

/-- Homogeneous characters separate elements, so the displayed disk-evaluation map is monic
on the underlying graded module. -/
theorem twoStep_gradedMono (M : DifferentialGradedModule.{u, v} A) :
    Mono ((forgetToGraded A).map (twoStepMap A M)) := sorry

/-- Characters annihilating incoming boundaries separate their cokernel classes.  All their
DG maps occur among the closed-character coordinates of the displayed evaluation map. -/
theorem twoStep_cokernelMono (M : DifferentialGradedModule.{u, v} A) :
    Hom.MonoOnDifferentialCokernels (twoStepMap A M) := sorry

/-- The good-sub embedding, with both product indices, all shifts, and both directions of the
piece isomorphisms specified.  The latter use the coordinatewise universal maps of `Product`. -/
def ofModule (M : DifferentialGradedModule.{u, v} A) : Embedding A M where
  sequence := twoStepSequence A M
  admissible := twoStep_admissible A M
  leftPiece :=
    { index := factorIndex A M
      degree := factorDegree A M
      iso := (Product.iso (leftFactor A M)).symm }
  rightPiece :=
    { index := characterIndex A M
      degree := fun i ↦ i.1 + 1
      iso := (Product.iso (rightFactor A M)).symm }
  ι := twoStepMap A M
  gradedMono := twoStep_gradedMono A M
  cokernelMono := twoStep_cokernelMono A M

/-- The left piece's forward map is the specified product comparison. -/
@[simp] theorem ofModule_leftPiece_hom (M : DifferentialGradedModule.{u, v} A) :
    (ofModule A M).leftPiece.iso.hom = (Product.iso (leftFactor A M)).inv := rfl

/-- The left piece's inverse is the specified product comparison in the other direction. -/
@[simp] theorem ofModule_leftPiece_inv (M : DifferentialGradedModule.{u, v} A) :
    (ofModule A M).leftPiece.iso.inv = (Product.iso (leftFactor A M)).hom := rfl

/-- The right piece's forward map is the specified product comparison. -/
@[simp] theorem ofModule_rightPiece_hom (M : DifferentialGradedModule.{u, v} A) :
    (ofModule A M).rightPiece.iso.hom = (Product.iso (rightFactor A M)).inv := rfl

/-- The right piece's inverse is the specified product comparison in the other direction. -/
@[simp] theorem ofModule_rightPiece_inv (M : DifferentialGradedModule.{u, v} A) :
    (ofModule A M).rightPiece.iso.inv = (Product.iso (rightFactor A M)).hom := rfl

/-- Lemma 22.21.3 (09KT): every right DG `A`-module admits the concrete good-sub embedding. -/
@[stacks 09KT]
theorem nonempty (M : DifferentialGradedModule.{u, v} A) :
    Nonempty (Embedding A M) := ⟨ofModule A M⟩

end Embedding

end DifferentialGradedModule.PropertyI
