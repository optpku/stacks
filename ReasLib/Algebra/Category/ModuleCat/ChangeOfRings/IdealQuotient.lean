module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Coextension of scalars along an ideal quotient

Coextension from a commutative ring to its quotient by an ideal is naturally isomorphic to the
functor of elements annihilated by that ideal.
-/

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.ModuleCat.IdealTorsion

variable {A : Type u} [CommRing A]

/-- A linear map carries the submodule annihilated by an ideal into the corresponding
submodule of its codomain. -/
theorem map_mem (I : Ideal A) {M N : ModuleCat.{max u v} A} (f : M ⟶ N)
    (x : Submodule.torsionBySet A M I) : f x ∈ Submodule.torsionBySet A N I := by
  apply (Submodule.mem_torsionBySet_iff _ _).mpr
  intro a
  rw [← f.hom.map_smul, (Submodule.mem_torsionBySet_iff _ _).mp x.property a,
    f.hom.map_zero]

/-- The map on ideal-annihilated submodules induced by a linear map. -/
def map (I : Ideal A) {M N : ModuleCat.{max u v} A} (f : M ⟶ N) :
    ModuleCat.of (A ⧸ I) (Submodule.torsionBySet A M I) ⟶
      ModuleCat.of (A ⧸ I) (Submodule.torsionBySet A N I) :=
  ModuleCat.ofHom <|
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective <|
      (f.hom.comp (Submodule.subtype (Submodule.torsionBySet A M I))).codRestrict
        (Submodule.torsionBySet A N I) (map_mem I f)

/-- The induced map acts by the original linear map on underlying elements. -/
theorem map_apply (I : Ideal A) {M N : ModuleCat.{max u v} A} (f : M ⟶ N)
    (x : Submodule.torsionBySet A M I) : (map I f x : N) = f x := by rfl

/-- The ideal-torsion map induced by an identity morphism is the identity. -/
theorem map_id (I : Ideal A) (M : ModuleCat.{max u v} A) :
    map I (𝟙 M) = 𝟙 (ModuleCat.of (A ⧸ I) (Submodule.torsionBySet A M I)) := by
  ext x
  rfl

/-- Taking ideal-torsion submodules respects composition. -/
theorem map_comp (I : Ideal A) {M N P : ModuleCat.{max u v} A} (f : M ⟶ N) (g : N ⟶ P) :
    map I (f ≫ g) = map I f ≫ map I g := by
  ext x
  rfl

/-- The functor sending an `A`-module `M` to the `A ⧸ I`-module of elements annihilated
by every element of `I`. -/
def functor (I : Ideal A) : ModuleCat.{max u v} A ⥤ ModuleCat.{max u v} (A ⧸ I) where
  obj M := ModuleCat.of (A ⧸ I) (Submodule.torsionBySet A M I)
  map f := map I f
  map_id := map_id I
  map_comp := map_comp I

/-- The object part of `functor` is the submodule annihilated by every element of `I`. -/
theorem obj (I : Ideal A) (M : ModuleCat.{max u v} A) :
    (functor I).obj M = ModuleCat.of (A ⧸ I) (Submodule.torsionBySet A M I) := by rfl

/-- The map part of `functor` is induced by restricting the original linear map. -/
theorem map_eq (I : Ideal A) {M N : ModuleCat.{max u v} A} (f : M ⟶ N) :
    (functor I).map f = map I f := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at `1 : A ⧸ I` of a map `A ⧸ I →ₗ[A] M` is annihilated by `I`. -/
theorem eval_mem (I : Ideal A) (M : ModuleCat.{max u v} A)
    (g : (ModuleCat.coextendScalars (Ideal.Quotient.mk I)).obj M) :
    ((ModuleCat.RestrictionCoextensionAdj.counit' (Ideal.Quotient.mk I)).app M) g ∈
      Submodule.torsionBySet A M I := by
  change ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M g (1 : A ⧸ I) ∈
    Submodule.torsionBySet A M I
  apply (Submodule.mem_torsionBySet_iff _ _).mpr
  intro a
  change (a : A) • ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M g (1 : A ⧸ I) = 0
  rw [← LinearMap.map_smul]
  change ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M g
    (Ideal.Quotient.mk I a * 1) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr a.property, zero_mul, map_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at `1 : A ⧸ I` as an `A ⧸ I`-linear morphism from coextension to the
ideal-annihilated submodule. -/
def eval (I : Ideal A) (M : ModuleCat.{max u v} A) :
    (ModuleCat.coextendScalars (Ideal.Quotient.mk I)).obj M ⟶ (functor I).obj M :=
  ModuleCat.ofHom
    { toFun := fun g ↦ ⟨((ModuleCat.RestrictionCoextensionAdj.counit'
        (Ideal.Quotient.mk I)).app M) g, eval_mem I M g⟩
      map_add' := by
        intro g h
        apply Subtype.ext
        exact (ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M).map_add g h
          |> fun h ↦ congrArg (fun k ↦ k (1 : A ⧸ I)) h
      map_smul' := by
        intro q g
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        apply Subtype.ext
        change ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M g
          (1 * Ideal.Quotient.mk I a) =
          a • ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M g (1 : A ⧸ I)
        rw [one_mul, ← LinearMap.map_smul]
        congr 1
        change Ideal.Quotient.mk I a = Ideal.Quotient.mk I a * 1
        exact (mul_one _).symm }

/-- Evaluation at the quotient-ring unit is the underlying formula for `eval`. -/
theorem eval_apply (I : Ideal A) (M : ModuleCat.{max u v} A)
    (g : (ModuleCat.coextendScalars (Ideal.Quotient.mk I)).obj M) :
    (eval I M g).1 =
      ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M g (1 : A ⧸ I) := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- An ideal-annihilated element determines the linear map from `A ⧸ I` obtained by
scalar multiplication followed by inclusion into the ambient module. -/
def lift (I : Ideal A) (M : ModuleCat.{max u v} A) :
    (functor I).obj M ⟶ (ModuleCat.coextendScalars (Ideal.Quotient.mk I)).obj M :=
  ModuleCat.ofHom
    { toFun := fun x ↦ (ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M).symm
        { toFun := fun (q : A ⧸ I) ↦ ((q • x : Submodule.torsionBySet A M I) : M)
          map_add' := by
            intro q r
            change A ⧸ I at q r
            exact congrArg Subtype.val (add_smul q r x)
          map_smul' := by
            intro a q
            change A ⧸ I at q
            change (((Ideal.Quotient.mk I a * q) • x :
              Submodule.torsionBySet A M I) : M) = a • _
            rw [mul_smul, Submodule.torsionBySet.mk_smul]
            rfl }
      map_add' := by
        intro x y
        apply (ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M).injective
        ext q
        change A ⧸ I at q
        exact congrArg Subtype.val (smul_add q x y)
      map_smul' := by
        intro q x
        apply (ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M).injective
        ext r
        change A ⧸ I at r
        exact congrArg Subtype.val (mul_smul r q x).symm }

/-- Under the concrete coextension equivalence, `lift` sends `x` to the map `q ↦ q • x`. -/
theorem lift_apply (I : Ideal A) (M : ModuleCat.{max u v} A)
    (x : Submodule.torsionBySet A M I) (q : A ⧸ I) :
    ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M (lift I M x) q =
      ((q • x : Submodule.torsionBySet A M I) : M) := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation followed by the canonical lift is the identity on coextension. -/
theorem eval_lift (I : Ideal A) (M : ModuleCat.{max u v} A) :
    eval I M ≫ lift I M = 𝟙 ((ModuleCat.coextendScalars (Ideal.Quotient.mk I)).obj M) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro g
  apply (ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M).injective
  ext q
  change A ⧸ I at q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  change a • ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M g (1 : A ⧸ I) =
    ModuleCat.CoextendScalars.equiv (Ideal.Quotient.mk I) M g (Ideal.Quotient.mk I a)
  rw [← LinearMap.map_smul]
  congr 1
  change Ideal.Quotient.mk I a * 1 = Ideal.Quotient.mk I a
  exact mul_one _

set_option backward.isDefEq.respectTransparency false in
/-- The canonical lift followed by evaluation is the identity on the ideal-annihilated
submodule. -/
theorem lift_eval (I : Ideal A) (M : ModuleCat.{max u v} A) :
    lift I M ≫ eval I M = 𝟙 ((functor I).obj M) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg Subtype.val (one_smul (A ⧸ I) x)

/-- Coextension along `A ⟶ A ⧸ I` is objectwise isomorphic to the submodule annihilated
by `I`. -/
noncomputable def iso (I : Ideal A) (M : ModuleCat.{max u v} A) :
    (ModuleCat.coextendScalars (Ideal.Quotient.mk I)).obj M ≅ (functor I).obj M :=
  CategoryTheory.Iso.mk (eval I M) (lift I M) (eval_lift I M) (lift_eval I M)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at `1` commutes with every morphism of `A`-modules. -/
theorem eval_naturality (I : Ideal A) {M N : ModuleCat.{max u v} A} (f : M ⟶ N) :
    (ModuleCat.coextendScalars (Ideal.Quotient.mk I)).map f ≫ eval I N =
      eval I M ≫ (functor I).map f := by
  ext g
  apply Subtype.ext
  rfl

/-- Coextension along `A ⟶ A ⧸ I` is naturally isomorphic to the ideal-torsion functor. -/
noncomputable def natIso (I : Ideal A) :
    ModuleCat.coextendScalars (Ideal.Quotient.mk I) ≅ functor I :=
  NatIso.ofComponents (fun M ↦ iso I M) (eval_naturality I)

/-- A component of `natIso` is the canonical objectwise isomorphism. -/
theorem natIso_app (I : Ideal A) (M : ModuleCat.{max u v} A) :
    (natIso I).app M = iso I M := by rfl

/-- The forward component of `natIso` is evaluation at `1`. -/
theorem natIso_hom_app (I : Ideal A) (M : ModuleCat.{max u v} A) :
    (natIso I).hom.app M = eval I M := by rfl

/-- The inverse component of `natIso` is the canonical lift from the ideal-annihilated
submodule. -/
theorem natIso_inv_app (I : Ideal A) (M : ModuleCat.{max u v} A) :
    (natIso I).inv.app M = lift I M := by rfl

end CategoryTheory.ModuleCat.IdealTorsion
