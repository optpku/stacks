module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Module

/-!
# Graded bimodule sheaves

Graded bimodule sheaves over algebra sheaves on a ringed site have compatible left and right
actions graded by an additive monoid. Their degree-preserving homomorphisms have explicit
identity and composition operations and an unregistered category datum.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {ι : Type} [AddMonoid ι]

open scoped SheafOfModules.RingedSite.GradedModuleSheaf

/-- A graded `(A, B)`-bimodule sheaf is a right graded `B`-module
sheaf equipped with a restriction-compatible left graded `A`-action satisfying the left unit,
left associativity, and mixed associativity laws. -/
@[stacks 0FR5]
structure GradedBimodule
    (𝒪 : Sheaf J CommRingCat.{max u v})
    (A B : GradedAlgebraSheaf 𝒪 ι) where
  /-- The underlying right graded `B`-module. -/
  toRightModule : GradedModuleSheaf B
  /-- The left graded `A`-action on local sections. -/
  leftMul :
    ∀ n m (U : Cᵒᵖ),
      A.sections U n →ₗ[𝒪.obj.obj U]
        toRightModule.sections U m →ₗ[𝒪.obj.obj U] toRightModule.sections U (n + m)
  /-- The left action commutes with restriction. -/
  map_leftMul :
    ∀ {n m : ι} {U V : Cᵒᵖ} (f : U ⟶ V)
      (a : A.sections U n) (x : toRightModule.sections U m),
      (((toRightModule.obj (n + m)).val.map f).hom) (leftMul n m U a x) =
        leftMul n m V (((A.obj n).val.map f).hom a) (((toRightModule.obj m).val.map f).hom x)
  /-- The left action is associative with multiplication on `A`. -/
  left_assoc :
    ∀ i j k (U : Cᵒᵖ)
      (a : A.sections U i) (a' : A.sections U j) (x : toRightModule.sections U k),
      HEq (leftMul (i + j) k U (A.mul U i j a a') x)
        (leftMul i (j + k) U a (leftMul j k U a' x))
  /-- The unit of `A` in degree zero acts trivially on the left. -/
  one_left :
    ∀ n (U : Cᵒᵖ) (x : toRightModule.sections U n),
      HEq (leftMul 0 n U (A.one U) x) x
  /-- The left `A`-action commutes with the right `B`-action. -/
  middle_assoc :
    ∀ i j k (U : Cᵒᵖ)
      (a : A.sections U i) (x : toRightModule.sections U j) (b : B.sections U k),
      HEq (toRightModule.smul (i + j) k U (leftMul i j U a x) b)
        (leftMul i (j + k) U a (toRightModule.smul j k U x b))

namespace GradedBimodule

/-- Scoped notation for graded `(A, B)`-bimodule sheaves. -/
scoped[SheafOfModules.RingedSite.GradedBimodule] notation:max "Mod(" A ", " B ")" =>
  _root_.SheafOfModules.RingedSite.GradedBimodule _ A B

end GradedBimodule

open scoped SheafOfModules.RingedSite.GradedBimodule

namespace GradedBimodule

/-- The underlying graded object of a graded bimodule sheaf. -/
def toGradedObject
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) :
    GradedObject ι (SheafOfModules.{max u v, v, u, max u v} (ringSheaf J 𝒪)) :=
  M.toRightModule.obj

/-- The degree-`n` term of the underlying graded object is the degree-`n` module sheaf. -/
@[simp]
theorem toGradedObject_apply
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) (n : ι) :
    M.toGradedObject n = M.toRightModule.obj n := sorry

/-- The degree-`n` local sections of a graded bimodule sheaf. -/
abbrev sections
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B))
    (U : Cᵒᵖ) (n : ι) : Type (max u v) :=
  (M.toRightModule.obj n).val.obj U

/-- Associativity of the left action as an equality after the degree-index transport. -/
theorem left_assoc_cast
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) (i j k : ι) (U : Cᵒᵖ)
    (a : A.sections U i) (a' : A.sections U j) (x : M.sections U k) :
    cast (congrArg (M.sections U) (add_assoc i j k))
      (M.leftMul (i + j) k U (A.mul U i j a a') x) =
        M.leftMul i (j + k) U a (M.leftMul j k U a' x) := sorry

/-- The left degree-zero unit action as an equality after the degree-index transport. -/
theorem one_left_cast
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) (n : ι) (U : Cᵒᵖ) (x : M.sections U n) :
    cast (congrArg (M.sections U) (zero_add n))
      (M.leftMul 0 n U (A.one U) x) = x := sorry

/-- Compatibility of the left and right actions as an equality after the degree-index transport. -/
theorem middle_assoc_cast
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) (i j k : ι) (U : Cᵒᵖ)
    (a : A.sections U i) (x : M.sections U j) (b : B.sections U k) :
    cast (congrArg (M.sections U) (add_assoc i j k))
      (M.toRightModule.smul (i + j) k U (M.leftMul i j U a x) b) =
        M.leftMul i (j + k) U a (M.toRightModule.smul j k U x b) := sorry

/-- A homomorphism of graded bimodule sheaves is a homomorphism of the
underlying right graded modules that also commutes with the left action. -/
@[stacks 0FR5]
structure Hom
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M N : Mod(A, B)) where
  /-- The underlying homomorphism of right graded modules. -/
  toRightHom : GradedModuleSheaf.Hom M.toRightModule N.toRightModule
  /-- Compatibility with the left graded action. -/
  left_comm :
    ∀ n m (U : Cᵒᵖ) (a : A.sections U n) (x : M.sections U m),
      (((toRightHom.hom (n + m)).val.app U).hom) (M.leftMul n m U a x) =
        N.leftMul n m U a ((((toRightHom.hom m).val.app U).hom) x)

namespace Hom

/-- The identity homomorphism of a graded bimodule sheaf. -/
def id
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) : Hom M M where
  toRightHom := GradedModuleSheaf.Hom.id M.toRightModule
  left_comm := sorry

/-- The composite of graded bimodule sheaf homomorphisms. -/
def comp
    {A B : GradedAlgebraSheaf 𝒪 ι}
    {M N P : Mod(A, B)}
    (f : Hom M N) (g : Hom N P) : Hom M P where
  toRightHom := GradedModuleSheaf.Hom.comp f.toRightHom g.toRightHom
  left_comm := sorry

/-- The underlying right-module map of the identity bimodule map is the identity. -/
@[simp]
theorem id_toRightHom
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) :
    (id M).toRightHom = GradedModuleSheaf.Hom.id M.toRightModule := sorry

/-- The underlying right-module map of a composite is the composite of right-module maps. -/
@[simp]
theorem comp_toRightHom
    {A B : GradedAlgebraSheaf 𝒪 ι}
    {M N P : Mod(A, B)}
    (f : Hom M N) (g : Hom N P) :
    (comp f g).toRightHom = GradedModuleSheaf.Hom.comp f.toRightHom g.toRightHom := sorry

end Hom

/-- The degree-`n` component of the identity bimodule map is the identity. -/
@[simp]
theorem id_hom
    {A B : GradedAlgebraSheaf 𝒪 ι}
    (M : Mod(A, B)) (n : ι) :
    (Hom.id M).toRightHom.hom n = 𝟙 (M.toRightModule.obj n) := sorry

/-- The degree-`n` component of a composite bimodule map is the composite of components. -/
@[simp]
theorem comp_hom
    {A B : GradedAlgebraSheaf 𝒪 ι}
    {M N P : Mod(A, B)}
    (f : Hom M N) (g : Hom N P) (n : ι) :
    (Hom.comp f g).toRightHom.hom n = f.toRightHom.hom n ≫ g.toRightHom.hom n := sorry

/-- Two graded bimodule homomorphisms are equal when their degreewise components agree. -/
@[ext]
theorem hom_ext
    {A B : GradedAlgebraSheaf 𝒪 ι}
    {M N : Mod(A, B)} (f g : Hom M N)
    (h : ∀ n : ι, f.toRightHom.hom n = g.toRightHom.hom n) : f = g := sorry

/-- The underlying right graded-module map determines a graded bimodule homomorphism. -/
theorem toRightHom_injective
    {A B : GradedAlgebraSheaf 𝒪 ι}
    {M N : Mod(A, B)} :
    Function.Injective (fun f : Hom M N ↦ f.toRightHom) := sorry

/-- Identity and composition make graded bimodule sheaves into a category. -/
@[reducible, stacks 0FR5]
def category
    (A B : GradedAlgebraSheaf 𝒪 ι) :
    Category (Mod(A, B)) where
  Hom M N := Hom M N
  id := Hom.id
  comp := Hom.comp
  id_comp := sorry
  comp_id := sorry
  assoc := sorry

end GradedBimodule
/-- A bimodule whose left algebra degrees act through `σ` on the right grading.
The right module and its full integer grading are retained. -/
structure GradedBimoduleAlong {κ : Type} [AddMonoid κ]
    (𝒪 : Sheaf J CommRingCat.{max u v})
    (A : GradedAlgebraSheaf 𝒪 ι) (B : GradedAlgebraSheaf 𝒪 κ) (σ : ι →+ κ) where
  toRightModule : GradedModuleSheaf B
  leftMul : ∀ n m (U : Cᵒᵖ), A.sections U n →ₗ[𝒪.obj.obj U]
    toRightModule.sections U m →ₗ[𝒪.obj.obj U] toRightModule.sections U (σ n + m)
  map_leftMul : ∀ {n m} {U V : Cᵒᵖ} (f : U ⟶ V)
      (a : A.sections U n) (x : toRightModule.sections U m),
    ((toRightModule.obj (σ n + m)).val.map f).hom (leftMul n m U a x) =
      leftMul n m V (((A.obj n).val.map f).hom a) (((toRightModule.obj m).val.map f).hom x)
  left_assoc : ∀ i j k (U : Cᵒᵖ)
      (a : A.sections U i) (a' : A.sections U j) (x : toRightModule.sections U k),
    HEq (leftMul (i + j) k U (A.mul U i j a a') x)
      (leftMul i (σ j + k) U a (leftMul j k U a' x))
  one_left : ∀ n (U : Cᵒᵖ) (x : toRightModule.sections U n),
    HEq (leftMul 0 n U (A.one U) x) x
  middle_assoc : ∀ i j k (U : Cᵒᵖ)
      (a : A.sections U i) (x : toRightModule.sections U j) (b : B.sections U k),
    HEq (toRightModule.smul (σ i + j) k U (leftMul i j U a x) b)
      (leftMul i (j + k) U a (toRightModule.smul j k U x b))

namespace GradedBimoduleAlong

variable {κ : Type} [AddMonoid κ] {A : GradedAlgebraSheaf 𝒪 ι}
variable {B : GradedAlgebraSheaf 𝒪 κ} {σ : ι →+ κ}

/-- The underlying homogeneous sections. -/
abbrev sections (M : GradedBimoduleAlong 𝒪 A B σ) (U : Cᵒᵖ) (n : κ) :=
  (M.toRightModule.obj n).val.obj U

/-- Bimodule maps preserve both actions. -/
structure Hom (M N : GradedBimoduleAlong 𝒪 A B σ) where
  toRightHom : GradedModuleSheaf.Hom M.toRightModule N.toRightModule
  left_comm : ∀ n m (U : Cᵒᵖ) (a : A.sections U n) (x : M.sections U m),
    ((toRightHom.hom (σ n + m)).val.app U).hom (M.leftMul n m U a x) =
      N.leftMul n m U a (((toRightHom.hom m).val.app U).hom x)

namespace Hom

/-- The componentwise identity bimodule map. -/
def id (M : GradedBimoduleAlong 𝒪 A B σ) : Hom M M where
  toRightHom := GradedModuleSheaf.Hom.id M.toRightModule
  left_comm _ _ _ _ _ := rfl

/-- Componentwise composition of bimodule maps. -/
def comp {M N P : GradedBimoduleAlong 𝒪 A B σ} (f : Hom M N) (g : Hom N P) :
    Hom M P where
  toRightHom := GradedModuleSheaf.Hom.comp f.toRightHom g.toRightHom
  left_comm n m U a x := by
    change ((g.toRightHom.hom (σ n + m)).val.app U).hom
      (((f.toRightHom.hom (σ n + m)).val.app U).hom (M.leftMul n m U a x)) = _
    rw [f.left_comm, g.left_comm]
    rfl

end Hom
/-- Multiplication respects heterogeneous equality of homogeneous sections. -/
theorem mul_heq (B : GradedAlgebraSheaf 𝒪 κ) (U : Cᵒᵖ)
    {i i' j j' : κ} (hi : i = i') (hj : j = j')
    {a : B.sections U i} {a' : B.sections U i'}
    {b : B.sections U j} {b' : B.sections U j'} (ha : HEq a a') (hb : HEq b b') :
    HEq (B.mul U i j a b) (B.mul U i' j' a' b') := by
  subst i'
  subst j'
  cases eq_of_heq ha
  cases eq_of_heq hb
  rfl

/-- Transporting the output degree of a bilinear map transports its value. -/
theorem cast_mul_heq (B : GradedAlgebraSheaf 𝒪 κ) (U : Cᵒᵖ)
    {n n' : κ} (h : n = n') (i j : κ)
    (μ : B.sections U i →ₗ[𝒪.obj.obj U] B.sections U j →ₗ[𝒪.obj.obj U] B.sections U n)
    (a : B.sections U i) (b : B.sections U j) :
    HEq ((Eq.mp (congrArg (fun k ↦ B.sections U i →ₗ[𝒪.obj.obj U]
      B.sections U j →ₗ[𝒪.obj.obj U] B.sections U k) h) μ) a b) (μ a b) := by
  subst n'
  rfl

/-- The product in the reindexed algebra is the original product with its degree transported. -/
theorem reindex_mul_heq (B : GradedAlgebraSheaf 𝒪 κ) (σ : ι →+ κ) (U : Cᵒᵖ)
    (i j : ι) (a : B.sections U (σ i)) (b : B.sections U (σ j)) :
    HEq ((B.reindex σ).mul U i j a b) (B.mul U (σ i) (σ j) a b) :=
  cast_mul_heq B U (σ.map_add i j).symm (σ i) (σ j) _ a b

/-- The unit of the reindexed algebra is the original unit with its degree transported. -/
theorem reindex_one_heq (B : GradedAlgebraSheaf 𝒪 κ) (σ : ι →+ κ) (U : Cᵒᵖ) :
    HEq ((B.reindex σ).one U) (B.one U) := by
  change HEq (Eq.mp (congrArg (B.sections U) σ.map_zero.symm) (B.one U)) (B.one U)
  exact cast_heq _ _

variable (q : GradedAlgebraSheaf.Hom.{u, v} A (B.reindex σ))

/-- Restriction of the left regular action along a graded algebra homomorphism. -/
def ofHomLeftMul (i : ι) (j : κ) (U : Cᵒᵖ) :
    A.sections U i →ₗ[𝒪.obj.obj U] B.sections U j →ₗ[𝒪.obj.obj U]
      B.sections U (σ i + j) :=
  (B.mul U (σ i) j).comp ((q.hom i).val.app U).hom

/-- The induced action multiplies by the specified homogeneous image. -/
@[simp]
theorem ofHomLeftMul_apply (i : ι) (j : κ) (U : Cᵒᵖ)
    (a : A.sections U i) (x : B.sections U j) :
    ofHomLeftMul q i j U a x = B.mul U (σ i) j (((q.hom i).val.app U).hom a) x := rfl

/-- This action commutes with restriction of sections. -/
theorem ofHom_map_leftMul (i : ι) (j : κ) {U V : Cᵒᵖ} (g : U ⟶ V)
    (a : A.sections U i) (x : B.sections U j) :
    ((B.obj (σ i + j)).val.map g).hom (ofHomLeftMul q i j U a x) =
      ofHomLeftMul q i j V (((A.obj i).val.map g).hom a) (((B.obj j).val.map g).hom x) :=
  (B.map_mul g (σ i) j (((q.hom i).val.app U).hom a) x).trans
    (congrArg (fun z ↦ B.mul V (σ i) j z (((B.obj j).val.map g).hom x))
      (PresheafOfModules.naturality_apply (q.hom i).val g a).symm)

/-- The homomorphism's multiplication law supplies associativity of the induced action. -/
theorem ofHom_left_assoc (i j : ι) (k : κ) (U : Cᵒᵖ)
    (a : A.sections U i) (a' : A.sections U j) (x : B.sections U k) :
    HEq (ofHomLeftMul q (i + j) k U (A.mul U i j a a') x)
      (ofHomLeftMul q i (σ j + k) U a (ofHomLeftMul q j k U a' x)) := by
  have hp : HEq (((q.hom (i + j)).val.app U).hom (A.mul U i j a a'))
      (B.mul U (σ i) (σ j) (((q.hom i).val.app U).hom a)
        (((q.hom j).val.app U).hom a')) :=
    (heq_of_eq (q.map_mul U i j a a')).trans (reindex_mul_heq B σ U i j _ _)
  exact (mul_heq B U (σ.map_add i j) rfl hp (HEq.rfl : HEq x x)).trans
    (B.mul_assoc U (σ i) (σ j) k _ _ x)

/-- The homomorphism's unit law supplies the unit law of the induced action. -/
theorem ofHom_one_left (n : κ) (U : Cᵒᵖ) (x : B.sections U n) :
    HEq (ofHomLeftMul q 0 n U (A.one U) x) x := by
  have hp : HEq (((q.hom 0).val.app U).hom (A.one U)) (B.one U) :=
    (heq_of_eq (q.map_one U)).trans (reindex_one_heq B σ U)
  exact (mul_heq B U σ.map_zero rfl hp (HEq.rfl : HEq x x)).trans (B.one_mul U n x)

/-- Left multiplication by the image of `q` commutes with the right regular action. -/
theorem ofHom_middle_assoc (i : ι) (j k : κ) (U : Cᵒᵖ)
    (a : A.sections U i) (x : B.sections U j) (b : B.sections U k) :
    HEq (B.mul U (σ i + j) k (ofHomLeftMul q i j U a x) b)
      (ofHomLeftMul q i (j + k) U a (B.mul U j k x b)) :=
  B.mul_assoc U (σ i) j k (((q.hom i).val.app U).hom a) x b

/-- The right regular module of `B` with its left action restricted along the specified `q`.
All data are the original multiplication and component maps; no action is selected. -/
def ofHom : GradedBimoduleAlong 𝒪 A B σ where
  toRightModule := B.toModule
  leftMul := ofHomLeftMul q
  map_leftMul := ofHom_map_leftMul q _ _
  left_assoc := ofHom_left_assoc q
  one_left := ofHom_one_left q
  middle_assoc := ofHom_middle_assoc q

end GradedBimoduleAlong

namespace GradedBimodule

/-- The established same-degree bimodule is the identity change-of-grading case. -/
def toAlong {A B : GradedAlgebraSheaf 𝒪 ι} (M : GradedBimodule 𝒪 A B) :
    GradedBimoduleAlong 𝒪 A B (AddMonoidHom.id ι) where
  toRightModule := M.toRightModule
  leftMul := M.leftMul
  map_leftMul := M.map_leftMul
  left_assoc := M.left_assoc
  one_left := M.one_left
  middle_assoc := M.middle_assoc

end GradedBimodule

end

end SheafOfModules.RingedSite
