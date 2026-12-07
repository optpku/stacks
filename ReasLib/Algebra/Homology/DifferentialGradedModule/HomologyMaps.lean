module

public import ReasLib.Algebra.Homology.CochainComplex.Cokernel
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.HomologicalComplex.HomologyMaps

/-!
# Cycles and differential-cokernel maps of DG-module morphisms

This leaf lifts two recurring degreewise conditions from the underlying cochain complex to the
public right-DG-module API.
@stack 0653
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule.Hom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/-- The map on cycles in degree `n` induced by a right-DG-module morphism. -/
abbrev cyclesMap {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) (n : ℤ) :=
  HomologicalComplex.cyclesMap f.toCochainMap n

/-- A right-DG-module morphism is epic on cycles when its underlying cochain map is epic on
cycles. -/
@[stacks 0FSE "epimorphic on cycles for DG-module morphisms"]
abbrev EpiOnCycles {M N : DifferentialGradedModule.{u, v} A} (f : M ⟶ N) : Prop :=
  f.toCochainMap.EpiOnCycles

/-- The map on incoming-differential cokernels in degree `n` induced by a right-DG-module
morphism. -/
abbrev differentialCokernelMap {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) (n : ℤ) :=
  CochainComplex.differentialCokernelMap f.toCochainMap n

/-- A right-DG-module morphism is monic on differential cokernels when every induced map on an
incoming-differential cokernel is monic. -/
@[stacks 0653 "monicity on DG-module incoming differential cokernels"]
abbrev MonoOnDifferentialCokernels {M N : DifferentialGradedModule.{u, v} A}
    (f : M ⟶ N) : Prop :=
  CochainComplex.MonoOnDifferentialCokernels f.toCochainMap

namespace EpiOnCycles

/-- An epic-on-cycles morphism has an epic cycles map in each specified degree. -/
theorem epi {M N : DifferentialGradedModule.{u, v} A} {f : M ⟶ N}
    (hf : f.EpiOnCycles) (n : ℤ) : Epi (f.cyclesMap n) := hf n

end EpiOnCycles

namespace MonoOnDifferentialCokernels

/-- A morphism monic on differential cokernels has a monic induced map in each specified
degree. -/
theorem mono {M N : DifferentialGradedModule.{u, v} A} {f : M ⟶ N}
    (hf : f.MonoOnDifferentialCokernels) (n : ℤ) :
    Mono (f.differentialCokernelMap n) := hf n

end MonoOnDifferentialCokernels

end DifferentialGradedModule.Hom

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}

/-- A degreewise submodule stable under the differential and the homogeneous right action.
This small interface supports explicit quotients without choosing categorical cokernels. -/
structure DegreewiseSubmodule (M : DifferentialGradedModule.{u, w} A) where
  obj : ∀ n : ℤ, Submodule R (M.X n)
  d_mem : ∀ n x, x ∈ obj n → M.d n x ∈ obj (n + 1)
  smul_mem : ∀ p i x, x ∈ obj p → ∀ a, M.smul p i x a ∈ obj (p + i)

namespace DegreewiseSubmodule

variable {M : DifferentialGradedModule.{u, w} A} (S : DegreewiseSubmodule M)

/-- The actual quotient modules. -/
abbrev quotientX (n : ℤ) : ModuleCat.{w} R := ModuleCat.of R (M.X n ⧸ S.obj n)

/-- The quotient differential, induced by the original differential. -/
def quotientD (n : ℤ) : S.quotientX n →ₗ[R] S.quotientX (n + 1) :=
  (S.obj n).mapQ (S.obj (n + 1)) (M.d n) (S.d_mem n)

/-- The action descends in the module variable; the algebra variable is unchanged. -/
def quotientSmul (p i : ℤ) :
    S.quotientX p →ₗ[R] A.X i →ₗ[R] S.quotientX (p + i) :=
  (S.obj p).liftQ
    (LinearMap.compr₂ (M.smul p i) (S.obj (p + i)).mkQ)
    (by
      intro x hx
      apply LinearMap.ext
      intro a
      exact (Submodule.Quotient.mk_eq_zero (S.obj (p + i))).2 (S.smul_mem p i x hx a))

/-- Degreewise linear maps commute with transport of the degree. -/
theorem map_cast {X Y : ℤ → ModuleCat.{w} R} (f : ∀ n, X n →ₗ[R] Y n)
    {m n : ℤ} (h : m = n) (x : X m) :
    f n (cast (congrArg (fun j ↦ (X j : Type w)) h) x) =
      cast (congrArg (fun j ↦ (Y j : Type w)) h) (f m x) := by
  subst n
  rfl

/-- The quotient differential squares to zero. -/
theorem quotientD_sq (n : ℤ) (x : S.quotientX n) :
    S.quotientD (n + 1) (S.quotientD n x) = 0 := by
  refine Quotient.inductionOn' x fun x ↦ ?_
  change (S.obj (n + 1 + 1)).mkQ (M.d (n + 1) (M.d n x)) = 0
  rw [M.d_sq, map_zero]

/-- The quotient action has the same unit. -/
theorem quotientSmul_one (r : R) (p : ℤ) (x : S.quotientX p) :
    S.quotientSmul p 0 x (r • A.one) =
      cast (zeroActionTarget (M := S.quotientX) p) (r • x) := by
  refine Quotient.inductionOn' x fun x ↦ ?_
  change (S.obj (p + 0)).mkQ (M.smul p 0 x (r • A.one)) = _
  rw [M.smul_one]
  exact map_cast (X := M.X) (Y := S.quotientX) (fun n ↦ (S.obj n).mkQ) (Int.add_zero p).symm (r • x)

/-- Associativity descends to the quotient action. -/
theorem quotientSmul_mul (p i j : ℤ) (x : S.quotientX p) (a : A.X i) (b : A.X j) :
    S.quotientSmul p (i + j) x (A.mul i j a b) =
      cast (mulActionTarget (M := S.quotientX) p i j)
        (S.quotientSmul (p + i) j (S.quotientSmul p i x a) b) := by
  refine Quotient.inductionOn' x fun x ↦ ?_
  change (S.obj (p + (i + j))).mkQ (M.smul p (i + j) x (A.mul i j a b)) = _
  rw [M.smul_mul]
  exact map_cast (X := M.X) (Y := S.quotientX) (fun n ↦ (S.obj n).mkQ) (add_assoc p i j) _

/-- The Leibniz rule descends to the explicit quotient. -/
theorem quotientCommD (p i : ℤ) (x : S.quotientX p) (a : A.X i) :
    S.quotientD (p + i) (S.quotientSmul p i x a) =
      cast (dLeftActionTarget (M := S.quotientX) p i)
        (S.quotientSmul (p + 1) i (S.quotientD p x) a) +
      (p.negOnePow : R) • cast (dRightActionTarget (M := S.quotientX) p i)
        (S.quotientSmul p (i + 1) x (A.d i a)) := by
  refine Quotient.inductionOn' x fun x ↦ ?_
  change (S.obj (p + i + 1)).mkQ (M.d (p + i) (M.smul p i x a)) = _
  rw [M.comm_d, map_add, map_smul]
  congr 1
  · exact map_cast (X := M.X) (Y := S.quotientX) (fun n ↦ (S.obj n).mkQ) (by omega : (p + 1) + i = p + i + 1) _
  · congr 1
    exact map_cast (X := M.X) (Y := S.quotientX) (fun n ↦ (S.obj n).mkQ) (by omega : p + (i + 1) = p + i + 1) _

/-- A genuine degreewise quotient DG module.  No existence or invertibility assertion is
used to obtain any of its module, differential, or action data. -/
def quotient : DifferentialGradedModule.{u, w} A where
  X := S.quotientX
  d := S.quotientD
  smul := S.quotientSmul
  d_sq := S.quotientD_sq
  smul_one := S.quotientSmul_one
  smul_mul := S.quotientSmul_mul
  comm_d := S.quotientCommD

/-- The concrete quotient map. -/
def π : M ⟶ S.quotient where
  hom n := (S.obj n).mkQ
  comm_d _ _ := rfl
  comm_smul _ _ _ _ := rfl

/-- The differential restricted to a stable submodule. -/
def subD (n : ℤ) : S.obj n →ₗ[R] S.obj (n + 1) :=
  (M.d n).restrict (S.d_mem n)

/-- The right action restricted to a stable submodule. -/
def subSmul (p i : ℤ) : S.obj p →ₗ[R] A.X i →ₗ[R] S.obj (p + i) where
  toFun x := (M.smul p i x).codRestrict (S.obj (p + i)) (S.smul_mem p i x x.property)
  map_add' x y := by ext a; exact congrArg (fun f ↦ f a) (map_add (M.smul p i) x.val y.val)
  map_smul' r x := by ext a; exact congrArg (fun f ↦ f a) (map_smul (M.smul p i) r x.val)

/-- The restricted differential squares to zero. -/
theorem subD_sq (n : ℤ) (x : S.obj n) : S.subD (n + 1) (S.subD n x) = 0 :=
  Subtype.ext (M.d_sq n x.val)

/-- The restricted action has the original unit. -/
theorem subSmul_one (r : R) (p : ℤ) (x : S.obj p) :
    S.subSmul p 0 x (r • A.one) =
      cast (zeroActionTarget (M := fun n ↦ ModuleCat.of R (S.obj n)) p) (r • x) := by
  apply Subtype.ext
  change M.smul p 0 x.val (r • A.one) = _
  rw [M.smul_one]
  exact (map_cast (X := fun n ↦ ModuleCat.of R (S.obj n)) (Y := M.X) (fun n ↦ (S.obj n).subtype) (Int.add_zero p).symm (r • x)).symm

/-- Associativity of the restricted action. -/
theorem subSmul_mul (p i j : ℤ) (x : S.obj p) (a : A.X i) (b : A.X j) :
    S.subSmul p (i + j) x (A.mul i j a b) =
      cast (mulActionTarget (M := fun n ↦ ModuleCat.of R (S.obj n)) p i j)
        (S.subSmul (p + i) j (S.subSmul p i x a) b) := by
  apply Subtype.ext
  change M.smul p (i + j) x.val (A.mul i j a b) = _
  rw [M.smul_mul]
  exact (map_cast (X := fun n ↦ ModuleCat.of R (S.obj n)) (Y := M.X) (fun n ↦ (S.obj n).subtype) (add_assoc p i j) (S.subSmul (p + i) j (S.subSmul p i x a) b)).symm

/-- The Leibniz rule restricts to a stable submodule. -/
theorem subCommD (p i : ℤ) (x : S.obj p) (a : A.X i) :
    S.subD (p + i) (S.subSmul p i x a) =
      cast (dLeftActionTarget (M := fun n ↦ ModuleCat.of R (S.obj n)) p i)
        (S.subSmul (p + 1) i (S.subD p x) a) +
      (p.negOnePow : R) • cast (dRightActionTarget (M := fun n ↦ ModuleCat.of R (S.obj n)) p i)
        (S.subSmul p (i + 1) x (A.d i a)) := by
  apply Subtype.ext
  change M.d (p + i) (M.smul p i x.val a) = _
  rw [M.comm_d]
  congr 1
  · exact (map_cast (X := fun n ↦ ModuleCat.of R (S.obj n)) (Y := M.X) (fun n ↦ (S.obj n).subtype) (by omega : (p + 1) + i = p + i + 1) (S.subSmul (p + 1) i (S.subD p x) a)).symm
  · congr 1
    exact (map_cast (X := fun n ↦ ModuleCat.of R (S.obj n)) (Y := M.X) (fun n ↦ (S.obj n).subtype) (by omega : p + (i + 1) = p + i + 1) (S.subSmul p (i + 1) x (A.d i a))).symm

/-- The explicit DG submodule. -/
def asModule : DifferentialGradedModule.{u, w} A where
  X n := ModuleCat.of R (S.obj n)
  d := S.subD
  smul := S.subSmul
  d_sq := S.subD_sq
  smul_one := S.subSmul_one
  smul_mul := S.subSmul_mul
  comm_d := S.subCommD

/-- The actual inclusion of the degreewise submodules. -/
def ι : S.asModule ⟶ M where
  hom n := (S.obj n).subtype
  comm_d _ _ := rfl
  comm_smul _ _ _ _ := rfl

/-- The map induced by an inclusion of stable degreewise submodules. -/
def map (T : DegreewiseSubmodule M) (h : ∀ n, S.obj n ≤ T.obj n) :
    S.quotient ⟶ T.quotient where
  hom n := (S.obj n).mapQ (T.obj n) LinearMap.id (h n)
  comm_d n x := by
    refine Quotient.inductionOn' x fun x ↦ ?_
    rfl
  comm_smul p i x a := by
    refine Quotient.inductionOn' x fun x ↦ ?_
    rfl

/-- Quotienting by the image of a DG map, as a stable degreewise submodule. -/
def range {N : DifferentialGradedModule.{u, w} A} (f : N ⟶ M) :
    DegreewiseSubmodule M where
  obj n := LinearMap.range (f.hom n)
  d_mem n _ hx := by
    obtain ⟨x, rfl⟩ := hx
    exact ⟨N.d n x, f.comm_d n x⟩
  smul_mem p i _ hx a := by
    obtain ⟨x, rfl⟩ := hx
    exact ⟨N.smul p i x a, f.comm_smul p i x a⟩

end DegreewiseSubmodule

namespace Hom

/-- The explicit DG cokernel, computed as the quotient by the degreewise range. -/
def explicitCokernel {M N : DifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    DifferentialGradedModule.{u, w} A := (DegreewiseSubmodule.range f).quotient

/-- Projection to the explicit cokernel. -/
def explicitCokernelπ {M N : DifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    N ⟶ f.explicitCokernel := (DegreewiseSubmodule.range f).π

/-- The original map is killed by its explicit cokernel projection. -/
@[reassoc (attr := simp)]
theorem comp_explicitCokernelπ {M N : DifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    f ≫ f.explicitCokernelπ = 0 := by
  apply hom_ext
  intro n x
  change (Submodule.Quotient.mk (f.hom n x) : N.X n ⧸ LinearMap.range (f.hom n)) = 0
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩

/-- The stable degreewise kernel of a DG morphism. -/
def kernelSubmodule {M N : DifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    DegreewiseSubmodule M where
  obj n := LinearMap.ker (f.hom n)
  d_mem n x hx := by
    change f.hom (n + 1) (M.d n x) = 0
    rw [f.comm_d, show f.hom n x = 0 from hx, map_zero]
  smul_mem p i x hx a := by
    change f.hom (p + i) (M.smul p i x a) = 0
    rw [f.comm_smul, show f.hom p x = 0 from hx, map_zero, LinearMap.zero_apply]

/-- The kernel DG module is an actual subtype in every degree. -/
def explicitKernel {M N : DifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    DifferentialGradedModule.{u, w} A := f.kernelSubmodule.asModule

/-- The explicit kernel inclusion. -/
def explicitKernelι {M N : DifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    f.explicitKernel ⟶ M := f.kernelSubmodule.ι

/-- The canonical factorization of a map killed by a subsequent map through its kernel. -/
def explicitKernelLift {L M N : DifferentialGradedModule.{u, w} A} (f : L ⟶ M)
    (g : M ⟶ N) (h : f ≫ g = 0) : L ⟶ g.explicitKernel where
  hom n := (f.hom n).codRestrict (LinearMap.ker (g.hom n)) (by
    intro x
    exact congrArg (fun k : L ⟶ N ↦ k.hom n x) h)
  comm_d n x := Subtype.ext (f.comm_d n x)
  comm_smul p i x a := Subtype.ext (f.comm_smul p i x a)

/-- The degreewise kernel subtype satisfies the categorical kernel universal property.
Its lift is the explicit restriction of the given morphism. -/
def explicitKernelIsLimit {M N : DifferentialGradedModule.{u, w} A} (f : M ⟶ N) :
    CategoryTheory.Limits.IsLimit
      (CategoryTheory.Limits.KernelFork.ofι (f := f) f.explicitKernelι (by
        apply hom_ext
        intro n x
        exact x.property)) := by
  refine CategoryTheory.Limits.isLimitAux _
    (fun s ↦ explicitKernelLift s.ι f s.condition) ?_ ?_
  · intro s
    rfl
  · intro s m hm
    apply hom_ext
    intro n x
    apply Subtype.ext
    exact congrArg (fun g : s.pt ⟶ M ↦ g.hom n x) hm

end Hom
end DifferentialGradedModule
