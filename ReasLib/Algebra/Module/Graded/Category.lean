module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.Algebra.Module.GradedModule
public import ReasLib.CategoryTheory.Graded.DegreeZero
public import ReasLib.Algebra.Module.Graded.HomogeneousMap.Translation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The graded category of right graded modules

This file packages the standard mathlib presentation of an internally graded algebra, namely a
family `𝒜 : ι → Submodule R A` with a `GradedAlgebra 𝒜` instance.  A right graded module uses the
opposite algebra action, a `DirectSum.Decomposition` of its homogeneous pieces, and
`SetLike.GradedSMul` for compatibility of the action with those pieces.

Morphisms in the ambient graded category are finite sums of homogeneous right-linear maps.  The
ordinary category of graded modules is its degree-zero category.

The short `Right.HomogeneousMap` operations below are reducible typed bridges to the generic
translation owner; this module owns the right-module model and total graded category, not a second
homogeneous-map data representation.
-/

@[expose] public section

noncomputable section

universe x w v u

open CategoryTheory

namespace GradedModule

variable {ι : Type x}
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]

/-- The grading on `Aᵐᵒᵖ` obtained from an internal grading on `A`. -/
def oppositeGrading (𝒜 : ι → Submodule R A) : ι → Submodule R Aᵐᵒᵖ :=
  fun i ↦ (𝒜 i).map (MulOpposite.opLinearEquiv R).toLinearMap

/-- Membership in `oppositeGrading 𝒜` is membership in the corresponding piece of `𝒜`. -/
@[simp]
theorem op_mem_oppositeGrading_iff (𝒜 : ι → Submodule R A) {i : ι} {a : A} :
    MulOpposite.op a ∈ oppositeGrading 𝒜 i ↔ a ∈ 𝒜 i := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact (MulOpposite.op_injective h) ▸ hb
  · intro ha
    exact ⟨a, ha, rfl⟩

variable [DecidableEq ι] [AddCommMonoid ι]

/-- A right graded module over the internally graded algebra `𝒜`.

The mathematical payload is the right `A`-module, its internal direct-sum grading, and the
canonical mathlib `SetLike.GradedSMul` compatibility condition. -/
@[stacks 09MN "right graded modules over an internally graded algebra"]
structure Right (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] where
  /-- The underlying type. -/
  carrier : Type w
  /-- The additive group of the underlying module. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The underlying `R`-module. -/
  [moduleBase : Module R carrier]
  /-- The right `A`-module, represented as a left `Aᵐᵒᵖ`-module. -/
  [moduleOpposite : Module Aᵐᵒᵖ carrier]
  /-- Restriction of the right action along `R → Aᵐᵒᵖ` agrees with the `R`-module structure. -/
  [isScalarTower : IsScalarTower R Aᵐᵒᵖ carrier]
  /-- The homogeneous pieces of the module. -/
  grading : ι → Submodule R carrier
  /-- The homogeneous pieces form an internal direct-sum decomposition. -/
  [decomposition : DirectSum.Decomposition grading]
  /-- The right action adds the degree of a homogeneous algebra element. -/
  [gradedSMul : SetLike.GradedSMul (oppositeGrading 𝒜) grading]

namespace Right

variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

attribute [instance] Right.addCommGroup Right.moduleBase Right.moduleOpposite
  Right.isScalarTower Right.decomposition Right.gradedSMul

/-- A right graded module coerces to its underlying type. -/
instance instCoeSort : CoeSort (Right (R := R) (A := A) 𝒜) (Type w) where
  coe M := M.carrier

/-- The stored right action of a graded module. -/
def action (M : Right (R := R) (A := A) 𝒜) (x : M) (a : A) : M :=
  MulOpposite.op a • x

/-- Right multiplication by homogeneous elements adds their degrees. -/
theorem smul_mem (M : Right (R := R) (A := A) 𝒜) {i j : ι} {x : M} {a : A}
    (hx : x ∈ M.grading i) (ha : a ∈ 𝒜 j) :
    M.action x a ∈ M.grading (i + j) := by
  simpa only [action, vadd_eq_add, add_comm j i] using
    (SetLike.GradedSMul.smul_mem
      ((op_mem_oppositeGrading_iff 𝒜).2 ha) hx)

/-- A homogeneous right-linear map of degree `n` between right graded modules. -/
@[stacks 09MN "homogeneous maps between right graded modules"]
abbrev HomogeneousMap (L M : Right (R := R) (A := A) 𝒜) (n : ι) :=
  GradedModule.HomogeneousMap Aᵐᵒᵖ L.grading M.grading n

/-- A right-linear map is homogeneous of degree `n` exactly when it sends the degree-`i`
piece into the degree-`i + n` piece for every `i`. -/
@[simp]
theorem HomogeneousMap.mem_iff (L M : Right (R := R) (A := A) 𝒜) (n : ι)
    (f : L →ₗ[Aᵐᵒᵖ] M) :
    f ∈ HomogeneousMap L M n ↔
      ∀ i (x : L), x ∈ L.grading i → f x ∈ M.grading (i + n) := Iff.rfl

/-- Composition of homogeneous right-linear maps adds their degrees. -/
@[stacks 09MN "composition of homogeneous maps"]
abbrev HomogeneousMap.comp {K L M : Right (R := R) (A := A) 𝒜} {m n : ι}
    (g : HomogeneousMap L M m) (f : HomogeneousMap K L n) :
    HomogeneousMap K M (n + m) :=
  GradedModule.HomogeneousMap.comp g f

/-- Homogeneous composition is ordinary composition on the underlying right-linear maps. -/
@[simp]
theorem HomogeneousMap.comp_apply {K L M : Right (R := R) (A := A) 𝒜} {m n : ι}
    (g : HomogeneousMap L M m) (f : HomogeneousMap K L n) (x : K) :
    GradedModule.MapsTo.toLinearMap (HomogeneousMap.comp g f) x =
      GradedModule.MapsTo.toLinearMap g (GradedModule.MapsTo.toLinearMap f x) := by
  simp only [HomogeneousMap.comp, GradedModule.HomogeneousMap.comp,
    GradedModule.MapsTo.castDegree_apply, GradedModule.MapsTo.comp_apply]

/-- Composition specialized to degree-zero homogeneous maps. -/
@[stacks 09MN "composition of degree-zero homogeneous maps"]
abbrev HomogeneousMap.compZero {K L M : Right (R := R) (A := A) 𝒜}
    (g : HomogeneousMap L M 0) (f : HomogeneousMap K L 0) :
    HomogeneousMap K M 0 :=
  GradedModule.HomogeneousMap.compZero g f

/-- Degree-zero homogeneous composition is ordinary composition on underlying maps. -/
@[simp]
theorem HomogeneousMap.compZero_apply {K L M : Right (R := R) (A := A) 𝒜}
    (g : HomogeneousMap L M 0) (f : HomogeneousMap K L 0) (x : K) :
    GradedModule.MapsTo.toLinearMap (HomogeneousMap.compZero g f) x =
      GradedModule.MapsTo.toLinearMap g (GradedModule.MapsTo.toLinearMap f x) := by
  simp only [HomogeneousMap.compZero, GradedModule.HomogeneousMap.compZero,
    GradedModule.MapsTo.castDegree_apply, HomogeneousMap.comp_apply]

/-- Postcomposition by a degree-zero map preserves the degree of a homogeneous map. -/
@[stacks 09MN "degree-zero postcomposition for right graded modules"]
abbrev HomogeneousMap.postcompZero {K L M : Right (R := R) (A := A) 𝒜} {n : ι}
    (g : HomogeneousMap L M 0) (f : HomogeneousMap K L n) :
    HomogeneousMap K M n :=
  GradedModule.HomogeneousMap.postcompZero g f

/-- Degree-zero postcomposition is ordinary composition on underlying maps. -/
@[simp]
theorem HomogeneousMap.postcompZero_apply
    {K L M : Right (R := R) (A := A) 𝒜} {n : ι}
    (g : HomogeneousMap L M 0) (f : HomogeneousMap K L n) (x : K) :
    GradedModule.MapsTo.toLinearMap (HomogeneousMap.postcompZero g f) x =
      GradedModule.MapsTo.toLinearMap g (GradedModule.MapsTo.toLinearMap f x) := by
  simp only [HomogeneousMap.postcompZero, GradedModule.HomogeneousMap.postcompZero,
    GradedModule.MapsTo.castDegree_apply, HomogeneousMap.comp_apply]

/-- Precomposition by a degree-zero map preserves the degree of a homogeneous map. -/
@[stacks 09MN "degree-zero precomposition for right graded modules"]
abbrev HomogeneousMap.precompZero {K L M : Right (R := R) (A := A) 𝒜} {n : ι}
    (g : HomogeneousMap L M n) (f : HomogeneousMap K L 0) :
    HomogeneousMap K M n :=
  GradedModule.HomogeneousMap.precompZero g f

/-- Degree-zero precomposition is ordinary composition on underlying maps. -/
@[simp]
theorem HomogeneousMap.precompZero_apply
    {K L M : Right (R := R) (A := A) 𝒜} {n : ι}
    (g : HomogeneousMap L M n) (f : HomogeneousMap K L 0) (x : K) :
    GradedModule.MapsTo.toLinearMap (HomogeneousMap.precompZero g f) x =
      GradedModule.MapsTo.toLinearMap g (GradedModule.MapsTo.toLinearMap f x) := by
  simp only [HomogeneousMap.precompZero, GradedModule.HomogeneousMap.precompZero,
    GradedModule.MapsTo.castDegree_apply, HomogeneousMap.comp_apply]

/-- Postcomposition by a fixed degree-zero map is linear on each homogeneous component. -/
@[stacks 09MN "linear degree-zero postcomposition for right graded modules"]
abbrev HomogeneousMap.postcompZeroLinear
    {K L M : Right (R := R) (A := A) 𝒜} {n : ι}
    (g : HomogeneousMap L M 0) :
    HomogeneousMap K L n →ₗ[R] HomogeneousMap K M n :=
  GradedModule.HomogeneousMap.postcompZeroLinear g

/-- Precomposition by a fixed degree-zero map is linear on each homogeneous component. -/
@[stacks 09MN "linear degree-zero precomposition for right graded modules"]
abbrev HomogeneousMap.precompZeroLinear
    {K L M : Right (R := R) (A := A) 𝒜} {n : ι}
    (f : HomogeneousMap K L 0) :
    HomogeneousMap L M n →ₗ[R] HomogeneousMap K M n :=
  GradedModule.HomogeneousMap.precompZeroLinear f

/-- The identity right-linear map is homogeneous of degree zero. -/
@[stacks 09MN "degree-zero identity for right graded modules"]
abbrev HomogeneousMap.id (M : Right (R := R) (A := A) 𝒜) : HomogeneousMap M M 0 :=
  GradedModule.HomogeneousMap.id

/-- Composing a degree-zero homogeneous map with the identity on its source changes nothing. -/
@[simp]
theorem HomogeneousMap.compZero_id {K L : Right (R := R) (A := A) 𝒜}
    (f : HomogeneousMap K L 0) :
    HomogeneousMap.compZero f (HomogeneousMap.id K) = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [HomogeneousMap.compZero_apply, HomogeneousMap.id,
    GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
    GradedModule.MapsTo.id_apply]

/-- Postcomposing a degree-zero homogeneous map with the identity changes nothing. -/
@[simp]
theorem HomogeneousMap.id_compZero {K L : Right (R := R) (A := A) 𝒜}
    (f : HomogeneousMap K L 0) :
    HomogeneousMap.compZero (HomogeneousMap.id L) f = f := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [HomogeneousMap.compZero_apply, HomogeneousMap.id,
    GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
    GradedModule.MapsTo.id_apply]

/-- Degree-zero homogeneous composition is associative. -/
theorem HomogeneousMap.compZero_assoc {K L M N : Right (R := R) (A := A) 𝒜}
    (h : HomogeneousMap M N 0) (g : HomogeneousMap L M 0)
    (f : HomogeneousMap K L 0) :
    HomogeneousMap.compZero (HomogeneousMap.compZero h g) f =
      HomogeneousMap.compZero h (HomogeneousMap.compZero g f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [HomogeneousMap.compZero_apply, HomogeneousMap.id,
    GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
    GradedModule.MapsTo.id_apply]

/-- Morphisms in the ambient graded category are finite sums of homogeneous maps. -/
@[stacks 09MN "graded Hom as a direct sum of homogeneous maps"]
abbrev Hom (L M : Right (R := R) (A := A) 𝒜) :=
  DirectSum ι (fun n ↦ HomogeneousMap L M n)

/-- Include one homogeneous component into the total graded Hom module. -/
abbrev Hom.of (L M : Right (R := R) (A := A) 𝒜) (n : ι) :
    HomogeneousMap L M n →ₗ[R] Hom L M :=
  DirectSum.lof R ι (fun i ↦ HomogeneousMap L M i) n

/-- Forget the finite homogeneous decomposition and sum the underlying right-linear maps. -/
def Hom.toLinearMap (L M : Right (R := R) (A := A) 𝒜) :
    Hom L M →ₗ[R] (L →ₗ[Aᵐᵒᵖ] M) :=
  DirectSum.toModule R ι (L →ₗ[Aᵐᵒᵖ] M)
    (fun n ↦ (HomogeneousMap L M n).subtype)

/-- On one homogeneous component, `Hom.toLinearMap` returns its underlying map. -/
@[simp]
theorem Hom.toLinearMap_of (L M : Right (R := R) (A := A) 𝒜) (n : ι)
    (f : HomogeneousMap L M n) :
    Hom.toLinearMap L M (Hom.of L M n f) = f := by
  simpa only [Hom.toLinearMap, Hom.of, Submodule.subtype_apply] using
    (DirectSum.toModule_lof R (φ := fun n ↦ (HomogeneousMap L M n).subtype) n f)

/-- Postcomposition by a degree-zero map, extended over every homogeneous summand. -/
@[stacks 09MN "postcomposition on total graded Hom"]
def Hom.postcompZero {K L M : Right (R := R) (A := A) 𝒜}
    (g : HomogeneousMap L M 0) : Hom K L →ₗ[R] Hom K M :=
  DirectSum.lmap (fun _ ↦ HomogeneousMap.postcompZeroLinear g)

/-- Precomposition by a degree-zero map, extended over every homogeneous summand. -/
@[stacks 09MN "precomposition on total graded Hom"]
def Hom.precompZero {K L M : Right (R := R) (A := A) 𝒜}
    (f : HomogeneousMap K L 0) : Hom L M →ₗ[R] Hom K M :=
  DirectSum.lmap (fun _ ↦ HomogeneousMap.precompZeroLinear f)

/-- Total postcomposition sends a homogeneous inclusion to the corresponding composite. -/
@[simp]
theorem Hom.postcompZero_of {K L M : Right (R := R) (A := A) 𝒜}
    (g : HomogeneousMap L M 0) (n : ι) (f : HomogeneousMap K L n) :
    Hom.postcompZero g (Hom.of K L n f) =
      Hom.of K M n (HomogeneousMap.postcompZero g f) := by
  exact DirectSum.lmap_lof _ _ _

/-- Total precomposition sends a homogeneous inclusion to the corresponding composite. -/
@[simp]
theorem Hom.precompZero_of {K L M : Right (R := R) (A := A) 𝒜}
    (f : HomogeneousMap K L 0) (n : ι) (g : HomogeneousMap L M n) :
    Hom.precompZero f (Hom.of L M n g) =
      Hom.of K M n (HomogeneousMap.precompZero g f) := by
  exact DirectSum.lmap_lof _ _ _

/-- Postcomposition by the degree-zero identity is the identity on total Hom. -/
@[simp]
theorem Hom.postcompZero_id (K L : Right (R := R) (A := A) 𝒜) :
    Hom.postcompZero (K := K) (HomogeneousMap.id L) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    Hom.postcompZero_of, Hom.precompZero_of]
  congr 1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [HomogeneousMap.postcompZero_apply, HomogeneousMap.precompZero_apply,
    HomogeneousMap.compZero_apply, HomogeneousMap.id,
    GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
    GradedModule.MapsTo.id_apply]

/-- Precomposition by the degree-zero identity is the identity on total Hom. -/
@[simp]
theorem Hom.precompZero_id (K L : Right (R := R) (A := A) 𝒜) :
    Hom.precompZero (M := L) (HomogeneousMap.id K) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    Hom.postcompZero_of, Hom.precompZero_of]
  congr 1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [HomogeneousMap.postcompZero_apply, HomogeneousMap.precompZero_apply,
    HomogeneousMap.compZero_apply, HomogeneousMap.id,
    GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
    GradedModule.MapsTo.id_apply]

/-- Successive degree-zero postcompositions compose in their evident order. -/
theorem Hom.postcompZero_comp {K L M N : Right (R := R) (A := A) 𝒜}
    (h : HomogeneousMap M N 0) (g : HomogeneousMap L M 0) :
    Hom.postcompZero (K := K) (HomogeneousMap.compZero h g) =
      (Hom.postcompZero h).comp (Hom.postcompZero g) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    Hom.postcompZero_of, Hom.precompZero_of]
  congr 1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [HomogeneousMap.postcompZero_apply, HomogeneousMap.precompZero_apply,
    HomogeneousMap.compZero_apply, HomogeneousMap.id,
    GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
    GradedModule.MapsTo.id_apply]

/-- Successive degree-zero precompositions compose contravariantly. -/
theorem Hom.precompZero_comp {K L M N : Right (R := R) (A := A) 𝒜}
    (g : HomogeneousMap L M 0) (f : HomogeneousMap K L 0) :
    Hom.precompZero (M := N) (HomogeneousMap.compZero g f) =
      (Hom.precompZero f).comp (Hom.precompZero g) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    Hom.postcompZero_of, Hom.precompZero_of]
  congr 1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [HomogeneousMap.postcompZero_apply, HomogeneousMap.precompZero_apply,
    HomogeneousMap.compZero_apply, HomogeneousMap.id,
    GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
    GradedModule.MapsTo.id_apply]

/-- Degree-zero precomposition and postcomposition commute on total Hom. -/
theorem Hom.postcompZero_precompZero
    {K L M N : Right (R := R) (A := A) 𝒜}
    (g : HomogeneousMap M N 0) (f : HomogeneousMap K L 0) :
    (Hom.postcompZero g).comp (Hom.precompZero f) =
      (Hom.precompZero f).comp (Hom.postcompZero g) := by
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro f
  simp only [LinearMap.comp_apply, LinearMap.id_apply,
    Hom.postcompZero_of, Hom.precompZero_of]
  congr 1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp only [HomogeneousMap.postcompZero_apply, HomogeneousMap.precompZero_apply,
    HomogeneousMap.compZero_apply, HomogeneousMap.id,
    GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
    GradedModule.MapsTo.id_apply]

/-- Composition by a fixed homogeneous map, extended linearly over the source Hom direct sum. -/
def HomogeneousMap.postcomp {K L M : Right (R := R) (A := A) 𝒜} {m : ι}
    (g : HomogeneousMap L M m) : Hom K L →ₗ[R] Hom K M :=
  DirectSum.toModule R ι (Hom K M) (fun n ↦
    (Hom.of K M (n + m)).comp
      ({ toFun := fun f ↦ HomogeneousMap.comp g f
         map_add' := by
           intro f f'
           apply Subtype.ext
           apply LinearMap.ext
           intro x
           simp only [HomogeneousMap.comp_apply, Submodule.coe_add,
             LinearMap.add_apply, map_add]
         map_smul' := by
           intro r f
           apply Subtype.ext
           apply LinearMap.ext
           intro x
           simp only [HomogeneousMap.comp_apply, Submodule.coe_smul,
             LinearMap.smul_apply]
           exact (GradedModule.MapsTo.toLinearMap g).map_smul_of_tower r
             (GradedModule.MapsTo.toLinearMap f x) } :
        HomogeneousMap K L n →ₗ[R] HomogeneousMap K M (n + m)))

/-- Bilinear composition on the total graded Hom modules. -/
def Hom.compLinear {K L M : Right (R := R) (A := A) 𝒜} :
    Hom L M →ₗ[R] Hom K L →ₗ[R] Hom K M :=
  DirectSum.toModule R ι (Hom K L →ₗ[R] Hom K M) (fun m ↦
    { toFun := HomogeneousMap.postcomp
      map_add' := by
        intro g g'
        apply DirectSum.linearMap_ext
        intro n
        apply LinearMap.ext
        intro f
        simp only [HomogeneousMap.postcomp, DirectSum.toModule_lof,
          LinearMap.comp_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← map_add]
        congr 1
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        simp only [HomogeneousMap.comp_apply, Submodule.coe_add, LinearMap.add_apply]
      map_smul' := by
        intro r g
        apply DirectSum.linearMap_ext
        intro n
        apply LinearMap.ext
        intro f
        simp only [HomogeneousMap.postcomp, DirectSum.toModule_lof,
          LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← (Hom.of K M (n + m)).map_smul]
        congr 1
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        simp only [HomogeneousMap.comp_apply, Submodule.coe_smul, LinearMap.smul_apply,
          RingHom.id_apply] })

/-- Composition on total graded Hom modules. -/
def Hom.comp {K L M : Right (R := R) (A := A) 𝒜}
    (g : Hom L M) (f : Hom K L) : Hom K M :=
  Hom.compLinear g f

/-- The identity in the total Hom module is the degree-zero homogeneous identity. -/
def Hom.id (M : Right (R := R) (A := A) 𝒜) : Hom M M :=
  Hom.of M M 0 (HomogeneousMap.id M)

/-- Composition of homogeneous inclusions is the inclusion of their composite. -/
@[simp]
theorem Hom.comp_of_of {K L M : Right (R := R) (A := A) 𝒜} {m n : ι}
    (g : HomogeneousMap L M m) (f : HomogeneousMap K L n) :
    Hom.comp (Hom.of L M m g) (Hom.of K L n f) =
      Hom.of K M (n + m) (HomogeneousMap.comp g f) := by
  simp only [Hom.comp, Hom.compLinear, HomogeneousMap.postcomp,
    DirectSum.toModule_lof, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Equal underlying homogeneous maps with equal degrees have equal total inclusions. -/
theorem Hom.of_eq_of_degree_eq {L M : Right (R := R) (A := A) 𝒜} {m n : ι}
    (h : m = n) (f : HomogeneousMap L M m) (g : HomogeneousMap L M n)
    (hfg : GradedModule.MapsTo.toLinearMap f = GradedModule.MapsTo.toLinearMap g) :
    Hom.of L M m f = Hom.of L M n g := by
  subst n
  exact congrArg (Hom.of L M m) (Subtype.ext hfg)

/-- Right graded modules form a category whose morphisms are finite sums of homogeneous maps. -/
instance instCategory : Category (Right (R := R) (A := A) 𝒜) where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp := by
    intro K L f
    change Hom.compLinear f (Hom.id K) = f
    refine DirectSum.induction_on f ?_ ?_ ?_
    · simp only [map_zero, LinearMap.zero_apply]
    · intro n f
      change Hom.comp (Hom.of K L n f) (Hom.id K) = Hom.of K L n f
      rw [Hom.id, Hom.comp_of_of]
      apply Hom.of_eq_of_degree_eq (zero_add n)
      apply LinearMap.ext
      intro x
      simp only [HomogeneousMap.comp_apply, HomogeneousMap.id,
        GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
        GradedModule.MapsTo.id_apply]
    · intro f g hf hg
      simp only [map_add, LinearMap.add_apply, hf, hg]
  comp_id := by
    intro K L f
    change Hom.compLinear (Hom.id L) f = f
    refine DirectSum.induction_on f ?_ ?_ ?_
    · exact map_zero _
    · intro n f
      change Hom.comp (Hom.id L) (Hom.of K L n f) = Hom.of K L n f
      rw [Hom.id, Hom.comp_of_of]
      apply Hom.of_eq_of_degree_eq (add_zero n)
      apply LinearMap.ext
      intro x
      simp only [HomogeneousMap.comp_apply, HomogeneousMap.id,
        GradedModule.HomogeneousMap.id, GradedModule.MapsTo.castDegree_apply,
        GradedModule.MapsTo.id_apply]
    · intro f g hf hg
      simp only [map_add, hf, hg]
  assoc := by
    intro K L M N f g h
    change Hom.compLinear h (Hom.compLinear g f) =
      Hom.compLinear (Hom.compLinear h g) f
    refine DirectSum.induction_on h ?_ ?_ ?_
    · simp only [map_zero, LinearMap.zero_apply]
    · intro l h
      refine DirectSum.induction_on g ?_ ?_ ?_
      · simp only [map_zero, LinearMap.zero_apply]
      · intro m g
        refine DirectSum.induction_on f ?_ ?_ ?_
        · simp only [map_zero]
        · intro n f
          change Hom.comp (Hom.of M N l h)
              (Hom.comp (Hom.of L M m g) (Hom.of K L n f)) =
            Hom.comp (Hom.comp (Hom.of M N l h) (Hom.of L M m g))
              (Hom.of K L n f)
          simp only [Hom.comp_of_of]
          apply Hom.of_eq_of_degree_eq (add_assoc n m l)
          apply LinearMap.ext
          intro x
          simp only [HomogeneousMap.comp_apply]
        · intro f f' hf hf'
          simp only [map_add, hf, hf']
      · intro g g' hg hg'
        simp only [map_add, LinearMap.add_apply, hg, hg']
    · intro h h' hh hh'
      simp only [map_add, LinearMap.add_apply, hh, hh']

/-- The graded-module category is preadditive. -/
instance instPreadditive : Preadditive (Right (R := R) (A := A) 𝒜) where
  homGroup := fun X Y ↦ inferInstanceAs (AddCommGroup (Hom X Y))
  add_comp := by
    intro K L M f g h
    exact (Hom.compLinear h).map_add f g
  comp_add := by
    intro K L M f g h
    exact LinearMap.congr_fun (Hom.compLinear.map_add g h) f

/-- The graded-module category is `R`-linear. -/
instance instLinear : Linear R (Right (R := R) (A := A) 𝒜) where
  homModule := fun X Y ↦ inferInstanceAs (Module R (Hom X Y))
  smul_comp := by
    intro K L M r f g
    exact (Hom.compLinear g).map_smul r f
  comp_smul := by
    intro K L M f r g
    exact LinearMap.congr_fun (Hom.compLinear.map_smul r g) f

/-- The degree-`n` submodule of the total graded Hom module. -/
def homDegree (L M : Right (R := R) (A := A) 𝒜) (n : ι) : Submodule R (Hom L M) :=
  (Hom.of L M n).range

/-- The canonical inclusion of homogeneous maps into the corresponding Hom-degree submodule. -/
def homogeneousMapToDegree (L M : Right (R := R) (A := A) 𝒜) (n : ι) :
    HomogeneousMap L M n →ₗ[R] homDegree L M n where
  toFun f := ⟨Hom.of L M n f, ⟨f, rfl⟩⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    exact (Hom.of L M n).map_add f g
  map_smul' := by
    intro r f
    apply Subtype.ext
    exact (Hom.of L M n).map_smul r f

/-- Homogeneous maps identify with their summands in the total graded Hom module. -/
def homogeneousMapEquivDegree (L M : Right (R := R) (A := A) 𝒜) (n : ι) :
    HomogeneousMap L M n ≃ₗ[R] homDegree L M n where
  toFun := homogeneousMapToDegree L M n
  invFun f := DirectSum.component R ι (fun i ↦ HomogeneousMap L M i) n f.1
  left_inv := by
    intro f
    exact DirectSum.component.lof_self R (M := fun i ↦ HomogeneousMap L M i) _ f
  right_inv := by
    rintro ⟨_, f, rfl⟩
    apply Subtype.ext
    change Hom.of L M n (DirectSum.component R ι _ n (Hom.of L M n f)) = _
    rw [DirectSum.component.lof_self]
  map_add' := (homogeneousMapToDegree L M n).map_add
  map_smul' := (homogeneousMapToDegree L M n).map_smul

/-- Decompose a total graded Hom into its canonical embedded homogeneous summands. -/
def homDecompose (L M : Right (R := R) (A := A) 𝒜) :
    Hom L M →ₗ[R] DirectSum ι (fun n ↦ homDegree L M n) :=
  DirectSum.toModule R ι (DirectSum ι (fun n ↦ homDegree L M n)) (fun n ↦
    (DirectSum.lof R ι (fun i ↦ homDegree L M i) n).comp
      (homogeneousMapEquivDegree L M n).toLinearMap)

/-- The degree submodules give the canonical direct-sum decomposition of every Hom module. -/
instance instHomDecomposition (L M : Right (R := R) (A := A) 𝒜) :
    DirectSum.Decomposition (homDegree L M) :=
  DirectSum.Decomposition.ofLinearMap (homDegree L M) (homDecompose L M)
    (by
      apply DirectSum.linearMap_ext
      intro n
      apply LinearMap.ext
      intro f
      simp only [LinearMap.comp_apply]
      rw [homDecompose, DirectSum.toModule_lof]
      change DirectSum.coeLinearMap (homDegree L M)
          (DirectSum.lof R ι _ n (homogeneousMapEquivDegree L M n f)) = _
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      rfl)
    (by
      apply DirectSum.linearMap_ext
      intro n
      apply LinearMap.ext
      rintro ⟨_, f, rfl⟩
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      change homDecompose L M (Hom.of L M n f) = _
      simp only [homDecompose, DirectSum.toModule_lof, LinearMap.comp_apply]
      rfl)

/-- Right graded modules and finite sums of homogeneous maps form a graded `R`-linear category. -/
@[stacks 09MN "graded category of right graded modules"]
instance gradedCategory : GradedCategory R (Right (R := R) (A := A) 𝒜) ι where
  homDegree := homDegree
  homDecomposition := fun L M ↦ instHomDecomposition (𝒜 := 𝒜) L M
  id_mem_homDegree_zero := fun M ↦ ⟨HomogeneousMap.id M, rfl⟩
  comp_mem := by
    intro K L M i j f g hf hg
    obtain ⟨f, rfl⟩ := hf
    obtain ⟨g, rfl⟩ := hg
    exact ⟨HomogeneousMap.comp g f, (Hom.comp_of_of g f).symm⟩

/-- The ordinary category of right graded modules is the degree-zero category of the ambient
graded category. -/
@[stacks 09MN "degree-zero category of right graded modules"]
abbrev DegreeZero :=
  GradedCategory.DegreeZero (R := R) (Right (R := R) (A := A) 𝒜) ι

/-- A degree-zero morphism is exactly a right-linear map preserving every homogeneous piece. -/
@[stacks 09MN "degree-zero morphisms of right graded modules"]
def degreeZeroHomEquiv (L M : Right (R := R) (A := A) 𝒜) :
    HomogeneousMap L M 0 ≃ₗ[R]
      ((⟨L⟩ : GradedCategory.DegreeZero (R := R)
          (Right (R := R) (A := A) 𝒜) ι) ⟶
        (⟨M⟩ : GradedCategory.DegreeZero (R := R)
          (Right (R := R) (A := A) 𝒜) ι)) where
  toFun f := ⟨Hom.of L M 0 f, ⟨f, rfl⟩⟩
  invFun f := DirectSum.component R ι (fun i ↦ HomogeneousMap L M i) 0 f.hom
  left_inv := by
    intro f
    exact DirectSum.component.lof_self R (M := fun i ↦ HomogeneousMap L M i) _ f
  right_inv := by
    rintro ⟨_, f, rfl⟩
    apply InducedWideCategory.Hom.ext
    exact congrArg (Hom.of L M 0) (DirectSum.component.lof_self R (M := fun i ↦ HomogeneousMap L M i) 0 f)
  map_add' := by
    intro f g
    apply InducedWideCategory.Hom.ext
    exact map_add (Hom.of L M 0) f g
  map_smul' := by
    intro r f
    apply InducedWideCategory.Hom.ext
    exact (Hom.of L M 0).map_smul r f

/-- The ambient total morphism underlying a degree-zero homogeneous map is its canonical direct
sum inclusion. -/
@[simp]
theorem degreeZeroHomEquiv_hom (L M : Right (R := R) (A := A) 𝒜)
    (f : HomogeneousMap L M 0) :
    (degreeZeroHomEquiv L M f).hom = Hom.of L M 0 f := rfl

end Right

end GradedModule
