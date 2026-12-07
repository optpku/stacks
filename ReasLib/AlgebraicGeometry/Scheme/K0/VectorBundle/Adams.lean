module

public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.SymmetricPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.AlgebraSheaf.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Properties
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.Properties

public import ReasLib.LinearAlgebra.TensorPower.Symmetric.Lift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction

/-!
# The second Adams operation on the Grothendieck ring of vector bundles

The operation is constructed from the generator formula
`[Sym²(E)] - [Λ²(E)]`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.VectorBundleK0

variable {X Y : Scheme.{u}}

/-- The symmetric square of a finite locally free module, as a vector bundle. -/
noncomputable def symmetricSquareObj (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) :=
  ⟨RingedSpace.SymmetricPower.sheaf E.obj 2,
    @SheafOfModules.RingedSite.SymmetricPower.isFiniteLocallyFree
      _ _ _ _ _ _ _ E.obj 2 _ _ E.property⟩

/-- The underlying module of `symmetricSquareObj X E` is `Sym[2] E.obj`. -/
theorem symmetricSquareObj_obj (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    (symmetricSquareObj X E).obj = RingedSpace.SymmetricPower.sheaf E.obj 2 := rfl

/-- The exterior square of a finite locally free module, as a vector bundle. -/
noncomputable def exteriorSquareObj (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) :=
  ⟨RingedSpace.ExteriorPower.sheaf E.obj 2,
    @SheafOfModules.RingedSite.ExteriorPower.isFiniteLocallyFree
      _ _ _ _ _ _ _ E.obj 2 _ _ E.property⟩

/-- The underlying module of `exteriorSquareObj X E` is `Λ[2] E.obj`. -/
theorem exteriorSquareObj_obj (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    (exteriorSquareObj X E).obj = RingedSpace.ExteriorPower.sheaf E.obj 2 := rfl

/-- The second Adams value of a vector bundle is `[Sym²(E)] - [Λ²(E)]`. -/
noncomputable def adamsTwoValue (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    VectorBundleK0 X :=
  ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
      (symmetricSquareObj X E) -
    ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
      (exteriorSquareObj X E)

/-- `adamsTwoValue` is the difference of the symmetric- and exterior-square classes. -/
theorem adamsTwoValue_eq (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    adamsTwoValue X E =
      ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
          (symmetricSquareObj X E) -
        ObjectProperty.GrothendieckGroup.of
          (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
          (exteriorSquareObj X E) := rfl

/-- Second Adams values kill the short-exact relations defining vector-bundle `K₀`. -/
theorem relations_le_ker_adamsTwo (X : Scheme.{u}) :
    ObjectProperty.GrothendieckGroup.relations
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) ≤
      (FreeAbelianGroup.lift (adamsTwoValue X)).ker := sorry

/-- The additive second Adams operation on vector-bundle `K₀`. -/
noncomputable def adamsTwoAdd (X : Scheme.{u}) : VectorBundleK0 X →+ VectorBundleK0 X :=
  ObjectProperty.GrothendieckGroup.lift
    (adamsTwoValue X) (relations_le_ker_adamsTwo X)

/-- The additive second Adams operation evaluates by `[Sym²(E)] - [Λ²(E)]`. -/
theorem adamsTwoAdd_of (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    adamsTwoAdd X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
      adamsTwoValue X E := by
  exact FreeAbelianGroup.lift_apply_of _ E

open scoped TensorProduct

/-- Multiply the entries of a pure symmetric tensor over the coefficient ring. -/
private def scalarSym (R : Type u) [CommRing R] :
    (SymmetricPower R (SymmetricPower.UFin.{u} 2) R) →ₗ[R] R :=
  SymmetricPower.lift (MultilinearMap.mkPiAlgebra R _ R) (by
    intro e m
    exact Equiv.prod_comp e m)
private theorem scalarSym_tprod (R : Type u) [CommRing R]
    (m : SymmetricPower.UFin 2 → R) :
    scalarSym R (SymmetricPower.tprod R m) = ∏ i, m i := by
  exact SymmetricPower.lift_tprod _ _ m
/-- Explicit inverse: `r` times the pure tensor whose entries are both one. -/
private def scalarSymIso (R : Type u) [CommRing R] :
    ModuleCat.of R ((SymmetricPower R (SymmetricPower.UFin.{u} 2) R)) ≅ ModuleCat.of R R := by
  let g : R →ₗ[R] (SymmetricPower R (SymmetricPower.UFin.{u} 2) R) :=
    LinearMap.id.smulRight (SymmetricPower.tprod R (fun _ ↦ 1))
  have hg : g.comp (scalarSym R) = LinearMap.id := by
    apply SymmetricPower.linearMap_ext
    intro m
    change scalarSym R (SymmetricPower.tprod R m) •
      SymmetricPower.tprod R (fun _ ↦ 1) = SymmetricPower.tprod R m
    rw [scalarSym_tprod]
    simpa using ((SymmetricPower.tprod R).map_smul_univ m (fun _ ↦ (1 : R))).symm
  have hf : (scalarSym R).comp g = LinearMap.id := by
    apply LinearMap.ext
    intro r
    change scalarSym R (r • SymmetricPower.tprod R (fun _ ↦ 1)) = r
    rw [map_smul, scalarSym_tprod]
    simp
  exact
    { hom := ModuleCat.ofHom (scalarSym R)
      inv := ModuleCat.ofHom g
      hom_inv_id := ModuleCat.hom_ext hg
      inv_hom_id := ModuleCat.hom_ext hf }

set_option backward.isDefEq.respectTransparency false in
private def unitSymPresheafIso (X : AlgebraicGeometry.Scheme.{u}) :
    RingedSpace.SymmetricPower.presheaf (unitObject X).obj 2 ≅
      (unitObject X).obj.val :=
  PresheafOfModules.isoMk (fun U ↦ scalarSymIso (X.sheaf.obj.obj U)) (by
    intro U V f
    apply ModuleCat.hom_ext
    apply SymmetricPower.linearMap_ext (R := X.sheaf.obj.obj U)
    intro m
    change scalarSym (X.sheaf.obj.obj V)
        (ModuleCat.symmetricPower.mapRestrictScalars (X.sheaf.obj.map f).hom
          ((unitObject X).obj.val.map f) 2
            (SymmetricPower.tprod _ m)) =
      (X.sheaf.obj.map f).hom (scalarSym (X.sheaf.obj.obj U) (SymmetricPower.tprod _ m))
    erw [ModuleCat.symmetricPower.mapRestrictScalars_mk]
    simp only [ModuleCat.symmetricPower.mk, scalarSym_tprod, map_prod]
    erw [scalarSym_tprod]
    rfl)

/-- Every alternating bilinear map out of a rank-one free module is zero. -/
private theorem unitExteriorPresheaf_isZero (X : Scheme.{u}) :
    Limits.IsZero (RingedSpace.ExteriorPower.presheaf (unitObject X).obj 2) := by
  apply (Limits.IsZero.iff_id_eq_zero _).2
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span (X.sheaf.obj.obj U) 2 _)
  intro m
  change exteriorPower.ιMulti (X.sheaf.obj.obj U) 2 m = 0
  have h : exteriorPower.ιMulti (X.sheaf.obj.obj U) 2 (M := X.sheaf.obj.obj U) = 0 :=
    Subsingleton.elim _ _
  exact congrArg (fun a ↦ a m) h

private theorem unitExterior_isZero (X : Scheme.{u}) :
    Limits.IsZero (exteriorSquareObj X
      (unitObject X)).obj := by
  exact (moduleSheafification X.sheaf).map_isZero (unitExteriorPresheaf_isZero X)

private def unitSymIso (X : Scheme.{u}) :
    (symmetricSquareObj X (unitObject X)).obj ≅
      (unitObject X).obj :=
  (moduleSheafification X.sheaf).mapIso (unitSymPresheafIso X) ≪≫
    SheafOfModules.RingedSite.moduleSheafificationValIso X.sheaf _

/-- The additive second Adams operation preserves the multiplicative unit. -/
theorem adamsTwo_map_one (X : Scheme.{u}) :
    adamsTwoAdd X (1 : VectorBundleK0 X) = 1 := by
  rw [one_eq, adamsTwoAdd_of]
  change ObjectProperty.GrothendieckGroup.of _ _ - ObjectProperty.GrothendieckGroup.of _ _ = _
  rw [ObjectProperty.GrothendieckGroup.of_isZero _ (unitExterior_isZero X), sub_zero]
  exact ObjectProperty.GrothendieckGroup.of_iso
    (exteriorSquareObj X (unitObject X))
    (unitExterior_isZero X) (ObjectProperty.isoMk _ (unitSymIso X))

/-- The additive second Adams operation preserves tensor-induced multiplication. -/
theorem adamsTwo_map_mul (X : Scheme.{u}) (a b : VectorBundleK0 X) :
    adamsTwoAdd X (a * b) = adamsTwoAdd X a * adamsTwoAdd X b := sorry

/-- The second Adams operation on the Grothendieck ring of vector bundles. -/
noncomputable def adamsTwo (X : Scheme.{u}) : VectorBundleK0 X →+* VectorBundleK0 X :=
  { adamsTwoAdd X with
    map_one' := adamsTwo_map_one X
    map_mul' := adamsTwo_map_mul X }

/-- The additive part of `adamsTwo X` is `adamsTwoAdd X`. -/
theorem adamsTwo_toAddMonoidHom (X : Scheme.{u}) :
    (adamsTwo X).toAddMonoidHom = adamsTwoAdd X := rfl

/-- The second Adams operation evaluates by `[Sym²(E)] - [Λ²(E)]` on generators. -/
theorem adamsTwo_of (X : Scheme.{u})
    (E : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)) :
    adamsTwo X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) E) =
      adamsTwoValue X E :=
  adamsTwoAdd_of X E

/-- On an invertible module, the second Adams operation is its tensor-square class. -/
theorem adamsTwo_of_invertible (X : Scheme.{u})
    (L : ObjectProperty.FullSubcategory
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules))
    [Scheme.Modules.Invertible L.obj] :
    adamsTwo X (ObjectProperty.GrothendieckGroup.of
      (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules) L) =
      ObjectProperty.GrothendieckGroup.of
        (SheafOfModules.IsFiniteLocallyFree : ObjectProperty X.Modules)
        (tensorObj X L L) := sorry

/-- The second Adams operation commutes with pullback. -/
theorem adamsTwo_pullback (f : X ⟶ Y) :
    (adamsTwo X).comp (pullback f) = (pullback f).comp (adamsTwo Y) := sorry

end AlgebraicGeometry.Scheme.VectorBundleK0
