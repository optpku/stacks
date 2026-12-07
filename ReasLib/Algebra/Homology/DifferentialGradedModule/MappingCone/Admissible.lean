module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Triangle
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Triangle

/-!
# The Admissible Short Exact Sequence of a Mapping Cone

The standard maps `L ⟶ mappingCone f ⟶ K[1]` form a short complex which is split after
forgetting the differential but retaining the graded right action.  This file owns the explicit
graded retraction and section, so downstream constructions can use the cone row without choosing
a splitting.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.MappingCone

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}
variable {K L : DifferentialGradedModule.{u, v} A}

private theorem coneRow_hom_ext {M N : DifferentialGradedModule.{u, v} A}
    {f g : M ⟶ N} (h : ∀ n, ∀ x : M.X n, f.hom n x = g.hom n x) : f = g := by
  have h' : f.hom = g.hom := funext fun n ↦ LinearMap.ext (h n)
  cases f
  cases g
  cases h'
  rfl

private theorem coneRow_cast_eval {P N N' : ModuleCat.{v} R} {B : ModuleCat.{w} R}
    (h : N = N') (g : P →ₗ[R] B →ₗ[R] N) (x : P) (a : B) :
    ModuleCat.castLinearMap
        (congrArg (fun T : ModuleCat.{v} R ↦ ModuleCat.of R (B →ₗ[R] T)) h) g x a =
      ModuleCat.castLinearMap h (g x) a := by
  cases h
  rfl

/-- The canonical short complex `L ⟶ mappingCone f ⟶ K[1]`. -/
def shortComplex (f : K ⟶ L) :
    CategoryTheory.ShortComplex (DifferentialGradedModule.{u, v} A) where
  f := inclusion f
  g := projection f
  zero := by
    apply coneRow_hom_ext
    intro n x
    rfl

/-- The first map in the cone short complex is the target inclusion. -/
@[simp]
theorem shortComplex_f (f : K ⟶ L) : (shortComplex f).f = inclusion f := rfl

/-- The second map in the cone short complex is the shifted-source projection. -/
@[simp]
theorem shortComplex_g (f : K ⟶ L) : (shortComplex f).g = projection f := rfl

/-- The graded retraction of the target inclusion is projection to the first cone coordinate. -/
def gradedRetraction (f : K ⟶ L) :
    Graded.Hom (mappingCone f).toGraded L.toGraded where
  hom n := LinearMap.fst R (L.X n) (K.X (n + 1))
  comm_smul p i x a := by
    rfl

/-- The graded section of the shifted-source projection is inclusion into the second cone
coordinate. -/
def gradedSection (f : K ⟶ L) :
    Graded.Hom (K[1]).toGraded (mappingCone f).toGraded where
  hom n := LinearMap.inr R (L.X n) (K.X (n + 1))
  comm_smul p i x a := by
    apply Prod.ext
    · change (0 : L.X (p + i)) = L.smul p i 0 a
      simp
    · change ModuleCat.castLinearMap
          (congrArg (fun n : ℤ ↦ ModuleCat.of R (A.X i →ₗ[R] K.X n))
            (shift_smul_index p i 1)) (K.smul (p + 1) i) x a =
        ModuleCat.castLinearMap (congrArg K.X (mappingCone_smul_index p i))
          (K.smul (p + 1) i x) a
      exact coneRow_cast_eval _ _ _ _

/-- The cone-row graded retraction is the first-coordinate projection in every degree. -/
@[simp]
theorem gradedRetraction_hom (f : K ⟶ L) (n : ℤ) :
    (gradedRetraction f).hom n = LinearMap.fst R (L.X n) (K.X (n + 1)) := rfl

/-- The cone-row graded section is the second-coordinate inclusion in every degree. -/
@[simp]
theorem gradedSection_hom (f : K ⟶ L) (n : ℤ) :
    (gradedSection f).hom n = LinearMap.inr R (L.X n) (K.X (n + 1)) := rfl

/-- The canonical graded `A`-linear splitting of the cone short complex. -/
@[stacks 09KB "graded splitting of the mapping-cone short exact sequence"]
def gradedSplitting (f : K ⟶ L) :
    ShortComplex.GradedSplitting (shortComplex f) where
  r := gradedRetraction f
  s := gradedSection f
  f_r := by
    apply Graded.hom_ext
    intro n
    rfl
  s_g := by
    apply Graded.hom_ext
    intro n
    rfl
  id := by
    apply Graded.hom_ext
    intro n
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change x.1 + 0 = x.1
      exact add_zero _
    · change 0 + x.2 = x.2
      exact zero_add _

/-- The cone short complex is short exact. -/
theorem shortExact (f : K ⟶ L) : (shortComplex f).ShortExact := by
  haveI : Mono ((forgetToGraded A).map (inclusion f)) := (gradedSplitting f).mono_f
  haveI : Epi ((forgetToGraded A).map (projection f)) := (gradedSplitting f).epi_g
  haveI : Mono (inclusion f) := (forgetToGraded A).mono_of_mono_map inferInstance
  haveI : Epi (projection f) := (forgetToGraded A).epi_of_epi_map inferInstance
  let lift {M : DifferentialGradedModule.{u, v} A} (k : M ⟶ mappingCone f)
      (hk : k ≫ projection f = 0) : M ⟶ L :=
    { hom := fun n ↦ (LinearMap.fst R (L.X n) (K.X (n + 1))).comp (k.hom n)
      comm_d := by
        intro n x
        have h := congrArg Prod.fst (k.comm_d n x)
        have hz := congrArg (fun t : M ⟶ K[1] ↦ t.hom n x) hk
        change (k.hom n x).2 = 0 at hz
        change (k.hom (n + 1) (M.d n x)).1 =
          L.d n (k.hom n x).1 + f.hom (n + 1) (k.hom n x).2 at h
        change (k.hom (n + 1) (M.d n x)).1 = L.d n (k.hom n x).1
        simpa only [hz, map_zero, add_zero] using h
      comm_smul := by
        intro p i x a
        exact congrArg Prod.fst (k.comm_smul p i x a) }
  have hi : Limits.IsLimit (Limits.KernelFork.ofι (shortComplex f).f
      (shortComplex f).zero) := by
    apply Limits.KernelFork.IsLimit.ofι _ _ (fun k hk ↦ lift k hk)
    · intro M k hk
      apply coneRow_hom_ext
      intro n x
      have hz := congrArg (fun t : M ⟶ K[1] ↦ t.hom n x) hk
      change (k.hom n x).2 = 0 at hz
      apply Prod.ext
      · rfl
      · exact hz.symm
    · intro M k hk m hm
      apply coneRow_hom_ext
      intro n x
      exact congrArg (fun t : M ⟶ mappingCone f ↦ (t.hom n x).1) hm
  exact
    { exact := (shortComplex f).exact_of_f_is_kernel hi
      mono_f := show Mono (inclusion f) from inferInstance
      epi_g := show Epi (projection f) from inferInstance }

/-- The cone short exact sequence is admissible after retaining the graded `A`-module action. -/
theorem isAdmissibleShortExact (f : K ⟶ L) :
    DifferentialGradedModule.IsAdmissibleShortExact (shortComplex f) := by
  exact isAdmissibleShortExact_of_gradedSplitting (shortExact f) (gradedSplitting f)

/-- The connecting morphism of the canonical cone splitting is `f[1]`. -/
theorem connectingHom_eq (f : K ⟶ L) :
    (gradedSplitting f).connectingHom = shiftMap f 1 := by
  apply coneRow_hom_ext
  intro n x
  change L.d n 0 + f.hom (n + 1) x = f.hom (n + 1) x
  simp

/-- Lemma 22.9.1 (09KB): the triangle associated to the cone short exact sequence is
`(L, mappingCone f, K[1], inclusion f, projection f, shiftMap f 1)`. -/
@[stacks 09KB]
theorem associatedTriangle_eq (f : K ⟶ L) :
    ShortComplex.associatedTriangle (shortComplex f) (gradedSplitting f) =
      Triangle.mk (inclusion f) (projection f) (shiftMap f 1) := by
  change Triangle.mk (inclusion f) (projection f) (gradedSplitting f).connectingHom = _
  rw [connectingHom_eq]

/-- In the intrinsic DG homotopy category, the cone-row associated triangle is the image of its
explicit module-level presentation. -/
theorem associatedTriangleK_eq (f : K ⟶ L) :
    ShortComplex.associatedTriangleK (shortComplex f) (gradedSplitting f) =
      (toK A).mapTriangle.obj
        (Triangle.mk (inclusion f) (projection f) (shiftMap f 1)) := by
  unfold ShortComplex.associatedTriangleK
  rw [associatedTriangle_eq]

end DifferentialGradedModule.MappingCone
