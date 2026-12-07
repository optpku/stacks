module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Restriction
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Generators
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Adjunction

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor.TensorAdequate

/- The ambient construction is defined directly from the small generator
   diagram in `Adequacy.Colimits`; this accessor does not inspect or choose
   data from `exists_coreflection`. -/
noncomputable def ambientQ0 (A : CommRingCat.{u}) :
    ModuleValuedFunctor.bundled.{u, u} A ⥤ ModuleValuedFunctor.bundled.{u, u} A :=
  q0 (A := A)

noncomputable def ambientQ0ToId (A : CommRingCat.{u}) :
    ambientQ0 A ⟶ 𝟭 _ :=
  q0ToId (A := A)

/-- Every module-valued functor admits a universal morphism from a tensor-adequate
module-valued functor. -/
theorem exists_coreflection (A : CommRingCat.{u})
    (F : ModuleValuedFunctor.bundled.{u, u} A) :
    ∃ (Q : ModuleValuedFunctor.TensorAdeq A) (q : Q.obj ⟶ F),
      ∀ G : ModuleValuedFunctor.TensorAdeq A,
        Function.Bijective (fun f : G.obj ⟶ Q.obj ↦ f ≫ q) := by
  exact ⟨(coreflector A).obj F, q0Counit F, fun G ↦ q0Counit_bijective G F⟩

end ModuleValuedFunctor.TensorAdequate
