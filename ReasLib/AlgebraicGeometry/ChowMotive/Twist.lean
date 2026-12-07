module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.WeilCohomology.Trace
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Idempotents

noncomputable section

universe u v w

namespace ChowMotive

variable {k : Type u} [Field k]

/-- Simultaneously shifting two Tate indices preserves their difference. -/
theorem twistDegree (a b n : ℤ) : b - a = (b + n) - (a + n) := by
  omega

/-- Shift the Tate index of a motive, retaining its scheme and projector. -/
def twist (M : Karoubi (Correspondence.GradedCategory k)) (n : ℤ) :
    Karoubi (Correspondence.GradedCategory k) where
  X := (M.X.1, M.X.2 + n)
  p := Correspondence.castDegree (twistDegree M.X.2 M.X.2 n) M.p
  idem := sorry

/-- Twisting adds to the underlying Tate index. -/
theorem twist_index (M : Karoubi (Correspondence.GradedCategory k)) (n : ℤ) :
    (twist M n).X.2 = M.X.2 + n := rfl

/-- Twist a morphism by transporting its correspondence degree. -/
def twistHom {M N : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (n : ℤ) : twist M n ⟶ twist N n where
  f := Correspondence.castDegree (twistDegree M.X.2 N.X.2 n) f.f
  comm := sorry

/-- The underlying correspondence of a twisted morphism is its degree transport. -/
theorem twistHom_f {M N : Karoubi (Correspondence.GradedCategory k)}
    (f : M ⟶ N) (n : ℤ) :
    (twistHom f n).f =
      Correspondence.castDegree (twistDegree M.X.2 N.X.2 n) f.f := rfl

/-- The Tate-twist functor on arbitrary Chow motives. -/
def twistFunctor (k : Type u) [Field k] (n : ℤ) :
    Karoubi (Correspondence.GradedCategory k) ⥤
      Karoubi (Correspondence.GradedCategory k) where
  obj M := twist M n
  map f := twistHom f n
  map_id := sorry
  map_comp := sorry

end ChowMotive

namespace WeilCohomology.Tate

open scoped TensorProduct

variable {F : Type u} [Field F]
variable {L : Type v} [AddCommGroup L] [Module F L]

/-- Tensor morphisms with the identity of the actual external Tate power.
This construction uses no coordinate or chosen trivialization of the line. -/
def externalModuleMap (n : ℤ) {M N : ModuleCat.{w} F} (f : M ⟶ N) :
    ModuleCat.of F (Twist F L M n) ⟶ ModuleCat.of F (Twist F L N n) :=
  ModuleCat.ofHom (twistMap f.hom n)

/-- External tensoring preserves identities. -/
theorem externalModuleMap_id (n : ℤ) (M : ModuleCat.{w} F) :
    externalModuleMap (L := L) n (𝟙 M) = 𝟙 (ModuleCat.of F (Twist F L M n)) := by
  apply ModuleCat.hom_ext
  ext a t
  rfl

/-- External tensoring preserves composition. -/
theorem externalModuleMap_comp (n : ℤ) {M N P : ModuleCat.{w} F}
    (f : M ⟶ N) (g : N ⟶ P) :
    externalModuleMap (L := L) n (f ≫ g) =
      externalModuleMap (L := L) n f ≫ externalModuleMap (L := L) n g := by
  apply ModuleCat.hom_ext
  ext a t
  rfl

/-- The external Tate tensor functor, including negative powers of the dual line.
It does not change a grading index. -/
def externalModuleFunctor (L : Type v) [AddCommGroup L] [Module F L] (n : ℤ) :
    ModuleCat.{w} F ⥤ ModuleCat.{max u v w} F where
  obj M := ModuleCat.of F (Twist F L M n)
  map f := externalModuleMap n f
  map_id := externalModuleMap_id n
  map_comp f g := externalModuleMap_comp n f g

/-- The external Tate action on a pure tensor is the original map on its
cohomology factor and the identity on its Tate factor. -/
@[simp] theorem externalModuleMap_tmul (n : ℤ) {M N : ModuleCat.{w} F}
    (f : M ⟶ N) (a : M) (t : Power F L n) :
    (externalModuleMap (L := L) n f).hom (a ⊗ₜ[F] t) = f.hom a ⊗ₜ[F] t := rfl

/-- The existing coordinate adapter, bundled for module-category maps.
The powers are genuine external powers; the comparison between different
powers uses `coordinate hL`, and is not a coordinate-free natural operation. -/
def coordinateModuleMap (hL : Module.finrank F L = 1) (m n : ℤ)
    {M N : ModuleCat.{w} F} (f : M ⟶ N) :
    ModuleCat.of F (Twist F L M m) ⟶ ModuleCat.of F (Twist F L N n) :=
  ModuleCat.ofHom (map hL f.hom m n)

@[simp] theorem coordinateModuleMap_id (hL : Module.finrank F L = 1)
    (m : ℤ) (M : ModuleCat.{w} F) :
    coordinateModuleMap hL m m (𝟙 M) = 𝟙 (ModuleCat.of F (Twist F L M m)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (trivialization hL M m).symm_apply_apply x

theorem coordinateModuleMap_comp (hL : Module.finrank F L = 1)
    (m n p : ℤ) {M N P : ModuleCat.{w} F} (f : M ⟶ N) (g : N ⟶ P) :
    coordinateModuleMap hL m p (f ≫ g) =
      coordinateModuleMap hL m n f ≫ coordinateModuleMap hL n p g := by
  apply ModuleCat.hom_ext
  ext x
  simp [coordinateModuleMap, map]

/-- Pure tensor computation in precisely the coordinates used by `Tate.map`. -/
@[simp] theorem coordinateModuleMap_tmul (hL : Module.finrank F L = 1)
    (m n : ℤ) {M N : ModuleCat.{w} F} (f : M ⟶ N)
    (a : M) (t : Power F L m) :
    (coordinateModuleMap hL m n f).hom (a ⊗ₜ[F] t) =
      (trivialization hL N n).symm (coordinate hL m t • f.hom a) := by
  simp [coordinateModuleMap, map]

/-- Decoding gives the original map on decoded input. -/
@[simp] theorem coordinateModuleMap_decode (hL : Module.finrank F L = 1)
    (m n : ℤ) {M N : ModuleCat.{w} F} (f : M ⟶ N)
    (a : Twist F L M m) :
    trivialization hL N n ((coordinateModuleMap hL m n f).hom a) =
      f.hom (trivialization hL M m a) := by
  simp [coordinateModuleMap, map]

end WeilCohomology.Tate
