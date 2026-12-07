module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Map.Affine
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Algebra.Total

/-!
# Base change for conormal algebras

The canonical map of conormal algebras associated to a cartesian square of scheme immersions
is degreewise an epimorphism and is an isomorphism under flat base change.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.ConormalAlgebra

variable {Z X Z' X' : Scheme.{u}}
variable {f : Z ⟶ Z'} {i : Z ⟶ X} {i' : Z' ⟶ X'} {g : X ⟶ X'}
variable [IsImmersion i] [IsImmersion i']

/-- Every homogeneous component of the canonical conormal-algebra comparison associated to a
cartesian square of scheme immersions is an epimorphism. -/
theorem map_component_epi_of_isPullback (sq : IsPullback f i i' g) (n : ℕ) :
    Epi ((map sq.toCommSq).hom n) := sorry

/-- The canonical conormal-algebra comparison associated to a cartesian square of scheme
immersions is an isomorphism when the ambient morphism is flat. -/
theorem map_isIso_of_isPullback_of_flat [Flat g] (sq : IsPullback f i i' g) :
    IsIso (C := SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} Z.sheaf ℕ)
      (map sq.toCommSq) := sorry


/-- Totalize the pushforward-side adjoints of the canonical graded comparison. -/
def mapTotalLinear (sq : CommSq f i i' g) :
    QcAlgebraUnder.underlyingModule Z' (total i') ⟶
      (Modules.pushforward f).obj (QcAlgebraUnder.underlyingModule Z (total i)) :=
  (totalUnderlyingModuleIso i').inv ≫ Sigma.desc (fun n ↦
    mapAdjoint sq n ≫ (Modules.pushforward f).map
      (Sigma.ι (Scheme.ConormalAlgebra i).toGradedObject n ≫
        (totalUnderlyingModuleIso i).hom))

/-- The total comparison acts on sections by the specified coproduct descent. -/
def mapTotalFunction (sq : CommSq f i i' g) (U : (Z'.Opens)ᵒᵖ) :
    (total i').obj.right.obj.obj U →
      (total i).obj.right.obj.obj ((TopologicalSpace.Opens.map f.base).op.obj U) :=
  fun x ↦ ((mapTotalLinear sq).val.app U).hom x

/-- Totalization of the conormal comparison preserves the unit. -/
theorem mapTotalFunction_one (sq : CommSq f i i' g) (U : (Z'.Opens)ᵒᵖ) :
    mapTotalFunction sq U 1 = 1 := sorry

/-- Totalization of the conormal comparison preserves multiplication. -/
theorem mapTotalFunction_mul (sq : CommSq f i i' g) (U : (Z'.Opens)ᵒᵖ)
    (a b : (total i').obj.right.obj.obj U) :
    mapTotalFunction sq U (a * b) = mapTotalFunction sq U a * mapTotalFunction sq U b := sorry

/-- The ring map induced on total conormal sections by the canonical graded comparison. -/
def mapTotalRingHom (sq : CommSq f i i' g) (U : (Z'.Opens)ᵒᵖ) :
    ((total i').obj.right.obj.obj U : Type u) →+*
      ((total i).obj.right.obj.obj ((TopologicalSpace.Opens.map f.base).op.obj U) : Type u) :=
    { toFun := mapTotalFunction sq U
      map_zero' := ((mapTotalLinear sq).val.app U).hom.map_zero
      map_one' := mapTotalFunction_one sq U
      map_add' := ((mapTotalLinear sq).val.app U).hom.map_add
      map_mul' := mapTotalFunction_mul sq U }

/-- The total section-ring map as a morphism of commutative rings. -/
def mapTotalApp (sq : CommSq f i i' g) (U : (Z'.Opens)ᵒᵖ) :
    (total i').obj.right.obj.obj U ⟶
      (total i).obj.right.obj.obj ((TopologicalSpace.Opens.map f.base).op.obj U) :=
  ConcreteCategory.ofHom (C := CommRingCat) (mapTotalRingHom sq U)

/-- The section maps on total conormal algebras commute with restriction. -/
theorem mapTotalApp_naturality (sq : CommSq f i i' g)
    {U V : (Z'.Opens)ᵒᵖ} (h : U ⟶ V) :
    (total i').obj.right.obj.map h ≫ mapTotalApp sq V =
      mapTotalApp sq U ≫
        (total i).obj.right.obj.map ((TopologicalSpace.Opens.map f.base).op.map h) := by
  apply ConcreteCategory.hom_ext
  intro x
  exact ConcreteCategory.congr_hom ((mapTotalLinear sq).val.naturality h) x

/-- The sheaf map on total conormal algebras uses the canonical graded adjoints. -/
def mapTotalSheaf (sq : CommSq f i i' g) :
    (total i').obj.right ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj (total i).obj.right :=
  let α : (total i').obj.right.obj ⟶
      (TopologicalSpace.Opens.map f.base).op ⋙ (total i).obj.right.obj :=
    { app := fun U ↦ mapTotalApp sq U
      naturality := fun _ _ h ↦ mapTotalApp_naturality sq h }
  ⟨α⟩

/-- The total comparison respects the specified structure maps. -/
theorem mapTotalSheaf_structure (sq : CommSq f i i' g) :
    (total i').obj.hom ≫ mapTotalSheaf sq =
      RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).map (total i).obj.hom := sorry

/-- The adjoint total conormal-algebra map, with no existence-selected algebra map. -/
def mapTotal (sq : CommSq f i i' g) :
    (total i').obj ⟶ Under.mk
      (RingedSpace.Hom.commRingSheafPushforwardMap f.toShHom ≫
        (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).map (total i).obj.hom) :=
  Under.homMk (mapTotalSheaf sq) (mapTotalSheaf_structure sq)

end AlgebraicGeometry.Scheme.ConormalAlgebra
