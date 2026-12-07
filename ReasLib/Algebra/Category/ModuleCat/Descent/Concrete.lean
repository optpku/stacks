module

public import ReasLib.Algebra.Module.DescentDatum.Reconstruction

/-!
# The category of concrete module descent data

Objects and morphisms wrap the existing fixed-carrier owners
`Module.DescentDatum` and `Module.DescentDatum.Hom`. The underlying `R`-module
is always restriction along the algebra map; no second descent model is used.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped TensorProduct TensorProduct.Right

namespace ModuleCat
universe u
variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- Restriction along the algebra map has its canonical scalar tower. -/
instance descentRestrictionTower (M : ModuleCat.{u} A) :
    IsScalarTower R A ((restrictScalars (algebraMap R A)).obj M) where
  smul_assoc r a m := by
    change (r • a) • (m : M) = (algebraMap R A r) • a • (m : M)
    rw [Algebra.smul_def, mul_smul]

/-- The restricted base action commutes with the algebra action. -/
instance descentRestrictionComm (M : ModuleCat.{u} A) :
    SMulCommClass R A ((restrictScalars (algebraMap R A)).obj M) where
  smul_comm r a m := by
    change (algebraMap R A r) • a • (m : M) = a • (algebraMap R A r) • (m : M)
    exact smul_comm _ _ _

/-- Concrete module descent data, bundled using the fixed-carrier owner. -/
structure ConcreteDescentData where
  module : ModuleCat.{u} A
  datum : Module.DescentDatum R A ((restrictScalars (algebraMap R A)).obj module)

namespace ConcreteDescentData
variable {R A}

instance : Category (ConcreteDescentData R A) where
  Hom D E := Module.DescentDatum.Hom D.datum E.datum
  id D := Module.DescentDatum.Hom.id D.datum
  comp f g := Module.DescentDatum.Hom.comp f g
  id_comp f := Module.DescentDatum.Hom.id_comp f
  comp_id f := Module.DescentDatum.Hom.comp_id f
  assoc f g h := Module.DescentDatum.Hom.assoc f g h

/-- Forget the descent equivalence, retaining its module and linear maps. -/
def forget : ConcreteDescentData R A ⥤ ModuleCat.{u} A where
  obj D := D.module
  map f := ModuleCat.ofHom f.hom

/-- A descent morphism carries invariant elements to invariant elements. -/
theorem map_mem_h0 {D E : ConcreteDescentData R A} (f : D ⟶ E)
    (n : D.datum.h0Module) : f.hom n ∈ E.datum.h0Module := by
  rw [Module.DescentDatum.mem_h0Module_iff]
  have hn := (Module.DescentDatum.mem_h0Module_iff D.datum n).mp n.property
  have h := LinearMap.congr_fun f.comm ((n : (restrictScalars (algebraMap R A)).obj D.module) ⊗ₜ[R] (1 : A))
  change E.datum.equiv (f.hom n ⊗ₜ[R] (1 : A)) =
    Module.DescentDatum.mapSecond f.hom (D.datum.equiv (n ⊗ₜ[R] (1 : A))) at h
  rw [← hn] at h
  exact h.symm

/-- The inverse candidate of Stacks 023N(3), on both objects and morphisms. -/
def h0Functor : ConcreteDescentData R A ⥤ ModuleCat.{u} R where
  obj D := ModuleCat.of R D.datum.h0Module
  map {D E} f := ModuleCat.ofHom
    { toFun := fun n ↦ ⟨f.hom n, map_mem_h0 f n⟩
      map_add' := by intro x y; apply Subtype.ext; exact f.hom.map_add x y
      map_smul' := by
        intro r n
        apply Subtype.ext
        exact (f.hom.restrictScalars R).map_smul r n }
  map_id D := by ext n; rfl
  map_comp f g := by ext n; rfl

/-- The degree-zero invariant functor uses the existing `h0Module` literally. -/
theorem h0Functor_obj (D : ConcreteDescentData R A) :
    h0Functor.obj D = ModuleCat.of R D.datum.h0Module := rfl

end ConcreteDescentData
end ModuleCat
