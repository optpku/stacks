module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.ModuleAbelian
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.Sites

/-!
# Weak Serre subcategories of quasi-coherent modules on algebraic stacks

Quasi-coherent modules on the lisse-étale and flat-fppf sites form weak Serre
subcategories of all modules on those sites. In particular, kernels and
cokernels of morphisms between quasi-coherent modules are quasi-coherent.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped ZeroObject

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace lisseEtaleQCoh

/-- Four-out-of-five closure for native quasi-coherence in the original section
universe. This is the remaining geometric proof obligation. -/
theorem native_prop_X₂_of_exact₄ (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{z}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}]
    [∀ x, HasWeakSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((lisseEtaleTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}]
    {A : ComposableArrows (SheafOfModules.{z} (lisseEtaleStructureSheaf X)) 4}
    (hA : A.Exact)
    (h₀ : lisseEtaleNativeQuasiCoherent.{u, z} X (A.obj 0))
    (h₁ : lisseEtaleNativeQuasiCoherent.{u, z} X (A.obj 1))
    (h₃ : lisseEtaleNativeQuasiCoherent.{u, z} X (A.obj 3))
    (h₄ : lisseEtaleNativeQuasiCoherent.{u, z} X (A.obj 4)) :
    lisseEtaleNativeQuasiCoherent.{u, z} X (A.obj 2) := by
  sorry

/-- Nonemptiness is witnessed by the actual zero module with empty local
presentations. Only four-out-of-five closure is left as a named obligation. -/
instance native_isWeakSerreClass (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{z}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}]
    [∀ x, HasWeakSheafify ((lisseEtaleTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((lisseEtaleTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :
    (lisseEtaleNativeQuasiCoherent.{u, z} X).IsWeakSerreClass where
  exists_prop := ⟨0, SheafOfModules.CoefficientLift.nativeQuasicoherent_zero _⟩
  prop_X₂_of_exact₄ := native_prop_X₂_of_exact₄ X

/-- Quasi-coherent lisse-étale modules on an algebraic stack form a weak Serre
subcategory of all lisse-étale modules. -/
@[stacks 07B4]
instance isWeakSerreClass (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (lisseEtaleQuasiCoherent X).IsWeakSerreClass :=
  native_isWeakSerreClass.{u, u} X

/-- The old mathlib property retains its weak Serre interface through the
fully proved same-universe bridge. -/
instance original_isWeakSerreClass (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (SheafOfModules.isQuasicoherent (lisseEtaleStructureSheaf X)).IsWeakSerreClass where
  exists_prop := ⟨0, (mem_lisseEtaleQCoh_iff _).mp
    (SheafOfModules.CoefficientLift.nativeQuasicoherent_zero _)⟩
  prop_X₂_of_exact₄ hA h₀ h₁ h₃ h₄ :=
    (mem_lisseEtaleQCoh_iff _).mp (native_prop_X₂_of_exact₄ X hA
      ((mem_lisseEtaleQCoh_iff _).mpr h₀) ((mem_lisseEtaleQCoh_iff _).mpr h₁)
      ((mem_lisseEtaleQCoh_iff _).mpr h₃) ((mem_lisseEtaleQCoh_iff _).mpr h₄))

/-- The kernel of a morphism of quasi-coherent lisse-étale modules is
quasi-coherent. -/
instance isQuasicoherent_kernel {X : GroupoidsOver S} [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F G : SheafOfModules.{u} (lisseEtaleStructureSheaf X)}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    (kernel f).IsQuasicoherent :=
  (mem_lisseEtaleQCoh_iff _).mp
    ((lisseEtaleQuasiCoherent X).prop_kernel f
      ((mem_lisseEtaleQCoh_iff F).mpr inferInstance)
      ((mem_lisseEtaleQCoh_iff G).mpr inferInstance))

/-- The cokernel of a morphism of quasi-coherent lisse-étale modules is
quasi-coherent. -/
instance isQuasicoherent_cokernel {X : GroupoidsOver S} [AlgebraicStack X]
    [HasSheafify (lisseEtaleTopology X) AddCommGrpCat.{u}]
    [(lisseEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F G : SheafOfModules.{u} (lisseEtaleStructureSheaf X)}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    (cokernel f).IsQuasicoherent :=
  (mem_lisseEtaleQCoh_iff _).mp
    ((lisseEtaleQuasiCoherent X).prop_cokernel f
      ((mem_lisseEtaleQCoh_iff F).mpr inferInstance)
      ((mem_lisseEtaleQCoh_iff G).mpr inferInstance))

end lisseEtaleQCoh

namespace flatFppfQCoh

/-- Four-out-of-five closure for native quasi-coherence in the original section
universe. This is the remaining geometric proof obligation. -/
theorem native_prop_X₂_of_exact₄ (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{z}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}]
    [∀ x, HasWeakSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((flatFppfTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}]
    {A : ComposableArrows (SheafOfModules.{z} (flatFppfStructureSheaf X)) 4}
    (hA : A.Exact)
    (h₀ : flatFppfNativeQuasiCoherent.{u, z} X (A.obj 0))
    (h₁ : flatFppfNativeQuasiCoherent.{u, z} X (A.obj 1))
    (h₃ : flatFppfNativeQuasiCoherent.{u, z} X (A.obj 3))
    (h₄ : flatFppfNativeQuasiCoherent.{u, z} X (A.obj 4)) :
    flatFppfNativeQuasiCoherent.{u, z} X (A.obj 2) := by
  sorry

/-- Nonemptiness is witnessed by the actual zero module with empty local
presentations. Only four-out-of-five closure is left as a named obligation. -/
instance native_isWeakSerreClass (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{z}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{z}]
    [∀ x, HasWeakSheafify ((flatFppfTopology X).over x) AddCommGrpCat.{max u z}]
    [∀ x, ((flatFppfTopology X).over x).WEqualsLocallyBijective AddCommGrpCat.{max u z}] :
    (flatFppfNativeQuasiCoherent.{u, z} X).IsWeakSerreClass where
  exists_prop := ⟨0, SheafOfModules.CoefficientLift.nativeQuasicoherent_zero _⟩
  prop_X₂_of_exact₄ := native_prop_X₂_of_exact₄ X

/-- Quasi-coherent flat-fppf modules on an algebraic stack form a weak Serre
subcategory of all flat-fppf modules. -/
@[stacks 07B4]
instance isWeakSerreClass (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (flatFppfQuasiCoherent X).IsWeakSerreClass :=
  native_isWeakSerreClass.{u, u} X

/-- The old mathlib property retains its weak Serre interface through the
fully proved same-universe bridge. -/
instance original_isWeakSerreClass (X : GroupoidsOver S) [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}] :
    (SheafOfModules.isQuasicoherent (flatFppfStructureSheaf X)).IsWeakSerreClass where
  exists_prop := ⟨0, (mem_flatFppfQCoh_iff _).mp
    (SheafOfModules.CoefficientLift.nativeQuasicoherent_zero _)⟩
  prop_X₂_of_exact₄ hA h₀ h₁ h₃ h₄ :=
    (mem_flatFppfQCoh_iff _).mp (native_prop_X₂_of_exact₄ X hA
      ((mem_flatFppfQCoh_iff _).mpr h₀) ((mem_flatFppfQCoh_iff _).mpr h₁)
      ((mem_flatFppfQCoh_iff _).mpr h₃) ((mem_flatFppfQCoh_iff _).mpr h₄))

/-- The kernel of a morphism of quasi-coherent flat-fppf modules is
quasi-coherent. -/
instance isQuasicoherent_kernel {X : GroupoidsOver S} [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F G : SheafOfModules.{u} (flatFppfStructureSheaf X)}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    (kernel f).IsQuasicoherent :=
  (mem_flatFppfQCoh_iff _).mp
    ((flatFppfQuasiCoherent X).prop_kernel f
      ((mem_flatFppfQCoh_iff F).mpr inferInstance)
      ((mem_flatFppfQCoh_iff G).mpr inferInstance))

/-- The cokernel of a morphism of quasi-coherent flat-fppf modules is
quasi-coherent. -/
instance isQuasicoherent_cokernel {X : GroupoidsOver S} [AlgebraicStack X]
    [HasSheafify (flatFppfTopology X) AddCommGrpCat.{u}]
    [(flatFppfTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F G : SheafOfModules.{u} (flatFppfStructureSheaf X)}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (f : F ⟶ G) :
    (cokernel f).IsQuasicoherent :=
  (mem_flatFppfQCoh_iff _).mp
    ((flatFppfQuasiCoherent X).prop_cokernel f
      ((mem_flatFppfQCoh_iff F).mpr inferInstance)
      ((mem_flatFppfQCoh_iff G).mpr inferInstance))

end flatFppfQCoh

end AlgebraicGeometry.AlgebraicStack
