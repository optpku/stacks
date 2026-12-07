module

public import ReasLib.Algebra.Amitsur.Complex
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Cech
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Over

/-!
# Amitsur complexes for finite families on ringed sites

This module constructs the restriction homomorphism from a covered object to the
coproduct of a finite family and its ordinary Amitsur complex with coefficients.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w v u

namespace SheafOfModules.RingedSite.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The restriction homomorphism from sections on the covered object to sections on the
coproduct of a finite family. -/
def coproductSectionsMap (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C) {n : ℕ}
    (family : Fin n → Over U) [HasCoproduct (fun i ↦ (family i).left)] :
    𝒪.obj (op U) →+*
      𝒪.obj (op ((FormalCoproduct.Over.coproductSingleton
        (FormalCoproduct.mk (Fin n) family)).obj PUnit.unit).left) :=
  CommRingCat.Hom.hom (𝒪.map
    ((FormalCoproduct.Over.coproductSingleton
      (FormalCoproduct.mk (Fin n) family)).obj PUnit.unit).hom.op)

/-- `coproductSectionsMap` is the restriction map along the unique coproduct arrow to the
covered object. -/
theorem coproductSectionsMap_def (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C) {n : ℕ}
    (family : Fin n → Over U) [HasCoproduct (fun i ↦ (family i).left)] :
    coproductSectionsMap 𝒪 U family =
      CommRingCat.Hom.hom (𝒪.map
        ((FormalCoproduct.Over.coproductSingleton
          (FormalCoproduct.mk (Fin n) family)).obj PUnit.unit).hom.op) := by rfl

/-- The ordinary Amitsur complex for the coproduct restriction map, with coefficients in the
module of sections over the covered object. -/
def amitsurComplex (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C) {n : ℕ}
    (family : Fin n → Over U) [HasCoproduct (fun i ↦ (family i).left)]
    (M : PresheafOfModules.{w} (𝒪 ⋙ forget₂ CommRingCat RingCat)) :
    CochainComplex (ModuleCat.{w} (𝒪.obj (op U))) ℕ :=
  @Algebra.Amitsur.complex (𝒪.obj (op U))
    (𝒪.obj (op ((FormalCoproduct.Over.coproductSingleton
      (FormalCoproduct.mk (Fin n) family)).obj PUnit.unit).left)) (M.obj (op U))
    _ _ (coproductSectionsMap 𝒪 U family).toAlgebra _ _

/-- `amitsurComplex` is the ordinary Amitsur complex of the explicit coproduct sections map. -/
theorem amitsurComplex_def (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C) {n : ℕ}
    (family : Fin n → Over U) [HasCoproduct (fun i ↦ (family i).left)]
    (M : PresheafOfModules.{w} (𝒪 ⋙ forget₂ CommRingCat RingCat)) :
    amitsurComplex 𝒪 U family M =
      @Algebra.Amitsur.complex (𝒪.obj (op U))
        (𝒪.obj (op ((FormalCoproduct.Over.coproductSingleton
          (FormalCoproduct.mk (Fin n) family)).obj PUnit.unit).left)) (M.obj (op U))
        _ _ (coproductSectionsMap 𝒪 U family).toAlgebra _ _ := by rfl

/-! ## The canonical tensor-to-intersection comparison

The maps below use the coproduct inclusions and the projections of the *actual*
products in `Over U`. In particular no choice of an abstract comparison
isomorphism enters the construction.
-/

open scoped TensorProduct

variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C) {n : ℕ}
    (family : Fin n → Over U) [HasCoproduct (fun i ↦ (family i).left)]
    [HasFiniteProducts (Over U)]
    (M : PresheafOfModules.{w} (𝒪 ⋙ forget₂ CommRingCat RingCat))

/-- The coproduct restriction, displayed without the singleton wrapper. -/
abbrev comparisonRingMap : 𝒪.obj (op U) →+*
    𝒪.obj (op (∐ fun i ↦ (family i).left)) :=
  (𝒪.map (Sigma.desc (fun i ↦ (family i).hom)).op).hom

/-- The family in the coefficient universe used by the module-valued Čech complex. -/
abbrev liftedFamily : ULift.{w} (Fin n) → Over U := fun i ↦ family i.down

/-- The actual iterated intersection at a simplex and a tuple of chart indices. -/
abbrev comparisonIntersection (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) : Over U :=
  ∏ᶜ (fun k : (ToType q) ↦ family (a k).down)

/-- Project an iterated intersection to its `k`-th chart and include that chart in
its actual finite coproduct. -/
def comparisonProjection (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) (k : (ToType q)) :
    (comparisonIntersection U family q a).left ⟶ ∐ fun i ↦ (family i).left :=
  (Pi.π (fun j : (ToType q) ↦ family (a j).down) k).left ≫
    Sigma.ι (fun i ↦ (family i).left) (a k).down

@[reassoc] theorem comparisonProjection_comp (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) (k : (ToType q)) :
    comparisonProjection U family q a k ≫ Sigma.desc (fun i ↦ (family i).hom) =
      (comparisonIntersection U family q a).hom := by
  simp only [comparisonProjection, Category.assoc, Sigma.ι_desc]
  exact Over.w (Pi.π (fun j : (ToType q) ↦ family (a j).down) k)

/-- Sections on an intersection, as an algebra over the target sections. -/
abbrev comparisonAlgebra (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) : CommAlgCat (𝒪.obj (op U)) :=
  letI := (𝒪.map (comparisonIntersection U family q a).hom.op).hom.toAlgebra
  CommAlgCat.of (𝒪.obj (op U))
    (𝒪.obj (op (comparisonIntersection U family q a).left))

set_option backward.isDefEq.respectTransparency false in
/-- Restriction from coproduct sections along one of the actual projections. -/
def comparisonAlgebraLeg (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) (k : (ToType q)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    CommAlgCat.of (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) ⟶ comparisonAlgebra 𝒪 U family q a := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  letI := (𝒪.map (comparisonIntersection U family q a).hom.op).hom.toAlgebra
  refine CommAlgCat.ofHom
    { toRingHom := (𝒪.map (comparisonProjection U family q a k).op).hom
      commutes' := ?_ }
  intro r
  change (𝒪.map (comparisonProjection U family q a k).op)
      ((𝒪.map (Sigma.desc (fun i ↦ (family i).hom)).op) r) =
    (𝒪.map (comparisonIntersection U family q a).hom.op) r
  rw [← CommRingCat.comp_apply, ← 𝒪.map_comp, ← op_comp,
    comparisonProjection_comp]

/-- The universal tensor-algebra map to sections on an actual iterated
intersection. Its restriction to each algebra factor is the corresponding
geometric projection restriction. -/
def comparisonAlgebraMap (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    ((Algebra.Amitsur.ringArrow (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left)))).cechConerve.obj q) ⟶
        comparisonAlgebra 𝒪 U family q a := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  letI := (𝒪.map (comparisonIntersection U family q a).hom.op).hom.toAlgebra
  exact WidePushout.desc
    (CommAlgCat.ofHom (Algebra.ofId _ _))
    (fun k ↦ comparisonAlgebraLeg 𝒪 U family q a k)
    (fun k ↦ by ext)

/-- The map on a tensor-algebra factor is the restriction along its geometric
projection, in every degree. -/
@[reassoc] theorem comparisonAlgebraMap_ι (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) (k : (ToType q)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    WidePushout.ι (fun _ : Fin (q.len + 1) ↦
      (Algebra.Amitsur.ringArrow (𝒪.obj (op U))
        (𝒪.obj (op (∐ fun i ↦ (family i).left)))).hom) k ≫
      comparisonAlgebraMap 𝒪 U family q a = comparisonAlgebraLeg 𝒪 U family q a k := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  unfold comparisonAlgebraMap
  apply WidePushout.ι_desc

/-- Extend the coefficient restriction to the algebra of an intersection. This
is the scalar-extension adjunction applied to the actual presheaf restriction. -/
def comparisonCoefficientMap (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) :
    (ModuleCat.extendScalars
      (𝒪.map (comparisonIntersection U family q a).hom.op).hom).obj
        (M.obj (op U)) ⟶ M.obj (op (comparisonIntersection U family q a).left) :=
  ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars _
    (M.map (comparisonIntersection U family q a).hom.op)

/-- The coefficient comparison on a single actual intersection, over the base
ring. It sends `b ⊗ m` to `b` acting on the restriction of `m`. -/
def comparisonModuleComponent (q : SimplexCategory)
    (a : (ToType q) → ULift.{w} (Fin n)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    (Algebra.Amitsur.tensorAugmented (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) (M.obj (op U))).right.obj q ⟶
    (ModuleCat.restrictScalars
      (𝒪.map (comparisonIntersection U family q a).hom.op).hom).obj
        (M.obj (op (comparisonIntersection U family q a).left)) := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  letI := (𝒪.map (comparisonIntersection U family q a).hom.op).hom.toAlgebra
  exact (Algebra.Amitsur.coefficientFunctor (𝒪.obj (op U)) (M.obj (op U))).map
      (comparisonAlgebraMap 𝒪 U family q a) ≫
    (ModuleCat.restrictScalars
      (𝒪.map (comparisonIntersection U family q a).hom.op).hom).map
        (comparisonCoefficientMap 𝒪 U family M q a)

/-- The section-module presheaf on the slice, with scalars restricted to `𝒪(U)`. -/
abbrev comparisonSections : (Over U)ᵒᵖ ⥤ ModuleCat.{w} (𝒪.obj (op U)) :=
  ((PresheafOfModules.forgetToPresheafModuleCat
    (op (Over.mk (𝟙 U))) (SheafOfModules.RingedSite.overInitial U)).obj
      ((PresheafOfModules.pushforward₀ (Over.forget U)
        (𝒪 ⋙ forget₂ CommRingCat RingCat)).obj M))

/-- The actual geometric Čech cosimplicial module of the family. -/
abbrev comparisonTarget : CosimplicialObject (ModuleCat.{w} (𝒪.obj (op U))) :=
  (FormalCoproduct.cosimplicialObjectFunctor
    (FormalCoproduct.mk _ (liftedFamily U family)).cech).obj
      (comparisonSections 𝒪 U M)

/-- The tensor restrictions on all tuples, assembled using the product universal
property. This is the specified forward comparison in every degree. -/
def comparisonDegree (q : SimplexCategory) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    (Algebra.Amitsur.tensorAugmented (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) (M.obj (op U))).right.obj q ⟶
        (comparisonTarget 𝒪 U family M).obj q := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  apply Pi.lift
  intro a
  let V := comparisonIntersection U family q a
  change _ ⟶ (ModuleCat.restrictScalars
    (𝒪.map (Over.mkIdTerminal.from V).left.op).hom).obj (M.obj (op V.left))
  have h : (𝒪.map (Over.mkIdTerminal.from V).left.op).hom =
      (𝒪.map V.hom.op).hom := by rw [Over.mkIdTerminal_from_left]
  exact comparisonModuleComponent 𝒪 U family M q a ≫
    ((ModuleCat.restrictScalarsCongr h).symm.app (M.obj (op V.left))).hom

/-- Reindex an actual iterated intersection along a simplex map. -/
def comparisonIntersectionMap {p q : SimplexCategory} (f : p ⟶ q)
    (a : ToType q → ULift.{w} (Fin n)) :
    comparisonIntersection U family q a ⟶
      comparisonIntersection U family p (a ∘ f.toOrderHom) :=
  Pi.lift (fun k ↦ Pi.π (fun j : ToType q ↦ family (a j).down) (f.toOrderHom k))

/-- Reindexing followed by a chart projection is the corresponding original projection. -/
@[reassoc] theorem comparisonIntersectionMap_projection {p q : SimplexCategory} (f : p ⟶ q)
    (a : ToType q → ULift.{w} (Fin n)) (k : ToType p) :
    (comparisonIntersectionMap U family f a).left ≫
      comparisonProjection U family p (a ∘ f.toOrderHom) k =
        comparisonProjection U family q a (f.toOrderHom k) := by
  unfold comparisonProjection
  rw [← Category.assoc]
  change ((comparisonIntersectionMap U family f a) ≫
    Pi.π (fun j : ToType p ↦ family (a (f.toOrderHom j)).down) k).left ≫ _ = _
  simp [comparisonIntersectionMap]

/-- Restrict sections along the actual reindexing map of intersections. -/
def comparisonAlgebraRestriction {p q : SimplexCategory} (f : p ⟶ q)
    (a : ToType q → ULift.{w} (Fin n)) :
    comparisonAlgebra 𝒪 U family p (a ∘ f.toOrderHom) ⟶
      comparisonAlgebra 𝒪 U family q a := by
  letI := (𝒪.map (comparisonIntersection U family p (a ∘ f.toOrderHom)).hom.op).hom.toAlgebra
  letI := (𝒪.map (comparisonIntersection U family q a).hom.op).hom.toAlgebra
  refine CommAlgCat.ofHom
    { toRingHom := (𝒪.map (comparisonIntersectionMap U family f a).left.op).hom
      commutes' := ?_ }
  intro r
  change (𝒪.map (comparisonIntersectionMap U family f a).left.op)
      ((𝒪.map (comparisonIntersection U family p (a ∘ f.toOrderHom)).hom.op) r) =
    (𝒪.map (comparisonIntersection U family q a).hom.op) r
  rw [← CommRingCat.comp_apply, ← 𝒪.map_comp, ← op_comp, Over.w]

/-- Tensor-factor reindexing agrees with restriction along the geometric simplex map. -/
theorem comparisonAlgebraMap_naturality {p q : SimplexCategory} (f : p ⟶ q)
    (a : ToType q → ULift.{w} (Fin n)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    (Algebra.Amitsur.ringArrow (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left)))).cechConerve.map f ≫
        comparisonAlgebraMap 𝒪 U family q a =
      comparisonAlgebraMap 𝒪 U family p (a ∘ f.toOrderHom) ≫
        comparisonAlgebraRestriction 𝒪 U family f a := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  letI := (𝒪.map (comparisonIntersection U family q a).hom.op).hom.toAlgebra
  apply WidePushout.hom_ext
  · intro k
    simp only [Arrow.cechConerve_map, WidePushout.ι_desc_assoc,
      comparisonAlgebraMap_ι, comparisonAlgebraMap_ι_assoc]
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro b
    change (𝒪.map (comparisonProjection U family q a (f.toOrderHom k)).op) b =
      (𝒪.map (comparisonIntersectionMap U family f a).left.op)
        ((𝒪.map (comparisonProjection U family p (a ∘ f.toOrderHom) k).op) b)
    rw [← CommRingCat.comp_apply, ← 𝒪.map_comp, ← op_comp,
      comparisonIntersectionMap_projection]
  · apply CommAlgCat.hom_ext
    change (_ : 𝒪.obj (op U) →ₐ[𝒪.obj (op U)]
      𝒪.obj (op (comparisonIntersection U family q a).left)) = _
    exact Subsingleton.elim _ _

/-- On pure tensors the coefficient comparison multiplies the restricted coefficient
by the image of the algebra factor. -/
@[simp] theorem comparisonModuleComponent_tmul (q : SimplexCategory)
    (a : ToType q → ULift.{w} (Fin n)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    ∀ (b : (Algebra.Amitsur.ringArrow (𝒪.obj (op U))
        (𝒪.obj (op (∐ fun i ↦ (family i).left)))).cechConerve.obj q)
      (m : M.obj (op U)),
      comparisonModuleComponent 𝒪 U family M q a (b ⊗ₜ[𝒪.obj (op U)] m) =
        (comparisonAlgebraMap 𝒪 U family q a).hom b •
          M.map (comparisonIntersection U family q a).hom.op m := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  intro b m
  rfl

omit [HasCoproduct (fun i ↦ (family i).left)] in
/-- Each component of a geometric Čech simplex map is the actual restriction
from the reindexed intersection. -/
@[reassoc] theorem comparisonTarget_map_π {p q : SimplexCategory} (f : p ⟶ q)
    (a : ToType q → ULift.{w} (Fin n)) :
    (comparisonTarget 𝒪 U family M).map f ≫
      Pi.π (fun c : ToType q → ULift.{w} (Fin n) ↦
        (comparisonSections 𝒪 U M).obj (op (comparisonIntersection U family q c))) a =
    Pi.π (fun c : ToType p → ULift.{w} (Fin n) ↦
        (comparisonSections 𝒪 U M).obj (op (comparisonIntersection U family p c)))
      (a ∘ f.toOrderHom) ≫
        (comparisonSections 𝒪 U M).map (comparisonIntersectionMap U family f a).op := by
  change (Pi.lift (fun b : ToType q → ULift.{w} (Fin n) ↦
    Pi.π (fun c : ToType p → ULift.{w} (Fin n) ↦
      (comparisonSections 𝒪 U M).obj (op (comparisonIntersection U family p c)))
      (b ∘ f.toOrderHom) ≫
    (comparisonSections 𝒪 U M).map (comparisonIntersectionMap U family f b).op)) ≫
      Pi.π _ a = _
  exact Pi.lift_π _ _

/-- The component of the degreewise comparison is the specified tensor restriction,
with the canonical identification of the base scalar structures. -/
@[reassoc] theorem comparisonDegree_π (q : SimplexCategory)
    (a : ToType q → ULift.{w} (Fin n)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    let V := comparisonIntersection U family q a
    let h : (𝒪.map (Over.mkIdTerminal.from V).left.op).hom =
        (𝒪.map V.hom.op).hom := by rw [Over.mkIdTerminal_from_left]
    comparisonDegree 𝒪 U family M q ≫
      Pi.π (fun c : ToType q → ULift.{w} (Fin n) ↦
        (comparisonSections 𝒪 U M).obj (op (comparisonIntersection U family q c))) a =
      comparisonModuleComponent 𝒪 U family M q a ≫
        ((ModuleCat.restrictScalarsCongr h).symm.app (M.obj (op V.left))).hom := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  unfold comparisonDegree
  exact Pi.lift_π _ _

/-- Compatibility of the specified tensor restrictions with all simplex maps.
This includes every coface and codegeneracy, rather than only degree zero. -/
theorem comparisonDegree_naturality {p q : SimplexCategory} (f : p ⟶ q) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    (Algebra.Amitsur.tensorAugmented (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) (M.obj (op U))).right.map f ≫
        comparisonDegree 𝒪 U family M q =
      comparisonDegree 𝒪 U family M p ≫ (comparisonTarget 𝒪 U family M).map f := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  apply Pi.hom_ext
  intro a
  change ToType q → ULift.{w} (Fin n) at a
  change (_ ≫ _) ≫ Pi.π (fun c : ToType q → ULift.{w} (Fin n) ↦
    (comparisonSections 𝒪 U M).obj (op (comparisonIntersection U family q c))) a =
    (_ ≫ _) ≫ Pi.π (fun c : ToType q → ULift.{w} (Fin n) ↦
      (comparisonSections 𝒪 U M).obj (op (comparisonIntersection U family q c))) a
  rw [Category.assoc, Category.assoc, comparisonTarget_map_π]
  rw [comparisonDegree_π, comparisonDegree_π_assoc]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b m
  change comparisonModuleComponent 𝒪 U family M q a
      (((Algebra.Amitsur.ringArrow (𝒪.obj (op U))
        (𝒪.obj (op (∐ fun i ↦ (family i).left)))).cechConerve.map f).hom b ⊗ₜ[𝒪.obj (op U)] m) =
    M.map (comparisonIntersectionMap U family f a).left.op
      (comparisonModuleComponent 𝒪 U family M p (a ∘ f.toOrderHom)
        (b ⊗ₜ[𝒪.obj (op U)] m))
  rw [comparisonModuleComponent_tmul, comparisonModuleComponent_tmul, M.map_smul]
  have h := congrArg (fun g ↦ g.hom b) (comparisonAlgebraMap_naturality 𝒪 U family f a)
  change (comparisonAlgebraMap 𝒪 U family q a).hom
      (((Algebra.Amitsur.ringArrow (𝒪.obj (op U))
        (𝒪.obj (op (∐ fun i ↦ (family i).left)))).cechConerve.map f).hom b) =
    (𝒪.map (comparisonIntersectionMap U family f a).left.op)
      ((comparisonAlgebraMap 𝒪 U family p (a ∘ f.toOrderHom)).hom b) at h
  rw [h]
  congr 1
  rw [← M.map_comp_apply, ← op_comp, Over.w]

/-- Restrict a section on the covered object to every actual intersection. -/
def comparisonRestriction (q : SimplexCategory) :
    M.obj (op U) ⟶ (comparisonTarget 𝒪 U family M).obj q := by
  apply Pi.lift
  intro a
  let V := comparisonIntersection U family q a
  change _ ⟶ (ModuleCat.restrictScalars
    (𝒪.map (Over.mkIdTerminal.from V).left.op).hom).obj (M.obj (op V.left))
  have h : (𝒪.map (Over.mkIdTerminal.from V).left.op).hom =
      (𝒪.map V.hom.op).hom := by rw [Over.mkIdTerminal_from_left]
  exact M.map V.hom.op ≫
    ((ModuleCat.restrictScalarsCongr h).symm.app (M.obj (op V.left))).hom

/-- The tensor comparison respects the actual geometric augmentation: `1 ⊗ m`
restricts to the coefficient section on each intersection. -/
theorem comparisonDegree_augmentation :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    Algebra.Amitsur.augmentationMap (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) (M.obj (op U)) ≫
        comparisonDegree 𝒪 U family M (SimplexCategory.mk 0) =
      comparisonRestriction 𝒪 U family M (SimplexCategory.mk 0) := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  apply Pi.hom_ext
  intro a
  change (_ ≫ _) ≫ Pi.π (fun c : ToType (SimplexCategory.mk 0) → ULift.{w} (Fin n) ↦
    (comparisonSections 𝒪 U M).obj (op (comparisonIntersection U family (SimplexCategory.mk 0) c))) a = _
  rw [Category.assoc, comparisonDegree_π]
  simp only [comparisonRestriction, Pi.lift_π]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change comparisonModuleComponent 𝒪 U family M (SimplexCategory.mk 0) a
      ((WidePushout.head (fun _ : Fin 1 ↦
        (Algebra.Amitsur.ringArrow (𝒪.obj (op U))
          (𝒪.obj (op (∐ fun i ↦ (family i).left)))).hom)).hom 1 ⊗ₜ[𝒪.obj (op U)] m) =
    M.map (comparisonIntersection U family (SimplexCategory.mk 0) a).hom.op m
  rw [map_one, comparisonModuleComponent_tmul, map_one, one_smul]

/-- The canonical tensor-to-geometric Čech morphism of cosimplicial modules. -/
def comparisonCosimplicial :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    (Algebra.Amitsur.tensorAugmented (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) (M.obj (op U))).right ⟶
        comparisonTarget 𝒪 U family M := by
  letI := (comparisonRingMap 𝒪 U family).toAlgebra
  exact { app := comparisonDegree 𝒪 U family M
          naturality := fun _ _ f ↦ comparisonDegree_naturality 𝒪 U family M f }

/-- The actual Amitsur-to-Čech complex map is obtained by alternating the
specified geometric tensor restrictions. -/
def comparisonComplex :
    amitsurComplex 𝒪 U family M ⟶
      (cechComplexFunctor (liftedFamily U family)).obj (comparisonSections 𝒪 U M) :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).map
    (comparisonCosimplicial 𝒪 U family M)

/-- The component in every degree is the displayed tensor-to-intersection map. -/
@[simp] theorem comparisonComplex_f (p : ℕ) :
    (comparisonComplex 𝒪 U family M).f p =
      comparisonDegree 𝒪 U family M (SimplexCategory.mk p) := rfl

/-- The ordinary complex comparison respects the geometric augmentation. -/
theorem comparisonComplex_augmentation :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    Algebra.Amitsur.augmentationMap (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) (M.obj (op U)) ≫
        (comparisonComplex 𝒪 U family M).f 0 =
      comparisonRestriction 𝒪 U family M (SimplexCategory.mk 0) :=
  comparisonDegree_augmentation 𝒪 U family M

/-- Every coface commutes with the canonical comparison. -/
@[reassoc] theorem comparisonDegree_coface (p : ℕ) (i : Fin (p + 2)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    (Algebra.Amitsur.tensorAugmented (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) (M.obj (op U))).right.δ i ≫
        comparisonDegree 𝒪 U family M (SimplexCategory.mk (p + 1)) =
      comparisonDegree 𝒪 U family M (SimplexCategory.mk p) ≫
        (comparisonTarget 𝒪 U family M).δ i :=
  comparisonDegree_naturality 𝒪 U family M (SimplexCategory.δ i)

/-- Every codegeneracy also commutes with the canonical comparison. -/
@[reassoc] theorem comparisonDegree_codegeneracy (p : ℕ) (i : Fin (p + 1)) :
    letI := (comparisonRingMap 𝒪 U family).toAlgebra
    (Algebra.Amitsur.tensorAugmented (𝒪.obj (op U))
      (𝒪.obj (op (∐ fun i ↦ (family i).left))) (M.obj (op U))).right.σ i ≫
        comparisonDegree 𝒪 U family M (SimplexCategory.mk p) =
      comparisonDegree 𝒪 U family M (SimplexCategory.mk (p + 1)) ≫
        (comparisonTarget 𝒪 U family M).σ i :=
  comparisonDegree_naturality 𝒪 U family M (SimplexCategory.σ i)

/-- Alternating the cofaces gives the actual Čech differential compatibility. -/
@[reassoc] theorem comparisonComplex_d (p : ℕ) :
    (amitsurComplex 𝒪 U family M).d p (p + 1) ≫
        (comparisonComplex 𝒪 U family M).f (p + 1) =
      (comparisonComplex 𝒪 U family M).f p ≫
        ((cechComplexFunctor (liftedFamily U family)).obj
          (comparisonSections 𝒪 U M)).d p (p + 1) :=
  ((comparisonComplex 𝒪 U family M).comm p (p + 1)).symm

end SheafOfModules.RingedSite.Cech
