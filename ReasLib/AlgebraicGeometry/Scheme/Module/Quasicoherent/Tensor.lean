module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality

/-!
# Tensoring quasicoherent scheme modules

The tensor functor and its kernel natural transformations are restrictions of
the canonical ambient tensor on scheme modules. They require no geometric
hypotheses on the scheme.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

/-- The ambient tensor product preserves quasicoherence, so it can be restricted
to the full subcategory `Scheme.QCoh`. -/
theorem tensorRightPreservesQuasiCoherent {P : Scheme.{u}} (K : Scheme.QCoh P) :
    Scheme.quasiCoherentModuleProperty P ≤
      (Scheme.quasiCoherentModuleProperty P).inverseImage
        (CategoryTheory.MonoidalCategory.tensorRight K.obj) := sorry

/-- The tensor-by-kernel functor on quasicoherent modules. -/
noncomputable def tensorRight {P : Scheme.{u}} (K : Scheme.QCoh P) :
    Scheme.QCoh P ⥤ Scheme.QCoh P :=
  ObjectProperty.FullSubcategory.restrict
    (CategoryTheory.MonoidalCategory.tensorRight K.obj)
    (tensorRightPreservesQuasiCoherent K)

/-- The underlying module of `tensorRight K` is the ambient tensor product. -/
theorem tensorRight_obj {P : Scheme.{u}} (K : Scheme.QCoh P) (F : Scheme.QCoh P) :
    ((tensorRight K).obj F).obj =
      (CategoryTheory.MonoidalCategory.tensorRight K.obj).obj F.obj := sorry

/-- The underlying map in the left variable is the ambient tensor map. -/
theorem tensorRight_map {P : Scheme.{u}} (K : Scheme.QCoh P)
    {F G : Scheme.QCoh P} (φ : F ⟶ G) :
    ((tensorRight K).map φ).hom = φ.hom ▷ K.obj := rfl

/-- A morphism of kernels induces a natural transformation of tensor-by-kernel
functors on quasicoherent modules. -/
def tensorRightHom {P : Scheme.{u}} {K K' : Scheme.QCoh P} (α : K ⟶ K') :
    tensorRight K ⟶ tensorRight K' :=
  FullSubcategory.restrict.natTrans
    (tensorRightPreservesQuasiCoherent K)
    (tensorRightPreservesQuasiCoherent K')
    ((curriedTensor P.Modules).flip.map α.hom)

/-- The underlying component of a kernel map tensors it with the source object. -/
theorem tensorRightHom_app_hom {P : Scheme.{u}} {K K' : Scheme.QCoh P}
    (α : K ⟶ K') (F : Scheme.QCoh P) :
    ((tensorRightHom α).app F).hom = F.obj ◁ α.hom := rfl

end AlgebraicGeometry.Scheme.QCoh
