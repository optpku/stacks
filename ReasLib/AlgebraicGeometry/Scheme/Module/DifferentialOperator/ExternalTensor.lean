module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.DifferentialOperator
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.FiniteOrder
public import ReasLib.AlgebraicGeometry.Scheme.Module.ExternalTensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Tensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import ReasLib.Algebra.Module.DifferentialOperator.BaseChange

/-!
# Differential operators on external tensor products

This file records one-sided and two-sided finite-order differential operators on external
tensor products, together with the bilinear external tensor product functor they determine.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.DifferentialOperator

/-- A differential operator on an external tensor product acts on every local pure tensor as
the given operator on the left factor and the identity on the right factor. -/
def IsExternalTensorProductRight
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F F' : X.Modules} (G : Y.Modules) {k : ℕ}
    (D : Diff(a.toShHom ; k ; F, F'))
    (D' : Diff((Limits.pullback.snd a b).toShHom ; k ;
      externalTensorProduct a b F G, externalTensorProduct a b F' G)) : Prop :=
  ∀ (U : X.Opens) (V : Y.Opens) (s : Γ(F, U)) (t : Γ(G, V)),
    let W : (Limits.pullback a b).Opens :=
      Limits.pullback.fst a b ⁻¹ᵁ U ⊓ Limits.pullback.snd a b ⁻¹ᵁ V
    let sPullback :=
      ((((Scheme.Modules.pullback (Limits.pullback.fst a b)).obj F).val.map
        (homOfLE inf_le_left).op).hom)
        (((((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.fst a b)).unit.app F).val.app (op U)).hom) s)
    let tPullback :=
      ((((Scheme.Modules.pullback (Limits.pullback.snd a b)).obj G).val.map
        (homOfLE inf_le_right).op).hom)
        (((((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.snd a b)).unit.app G).val.app (op V)).hom) t)
    let Ds :=
      (((SheafOfModules.RingedSite.DifferentialOperators.toHom D).val.app (op U)).hom) s
    let DsPullback :=
      ((((Scheme.Modules.pullback (Limits.pullback.fst a b)).obj F').val.map
        (homOfLE inf_le_left).op).hom)
        (((((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.fst a b)).unit.app F').val.app (op U)).hom) Ds)
    ((SheafOfModules.RingedSite.DifferentialOperators.toHom D').val.app (op W)).hom
        (SheafOfModules.RingedSite.tensorSection
          (Limits.pullback a b).sheaf (op W) sPullback tPullback) =
      SheafOfModules.RingedSite.tensorSection (Limits.pullback a b).sheaf (op W)
        DsPullback tPullback

/-- An order-`k` differential operator extends uniquely to the external tensor product with a
quasicoherent right factor, relative to the second projection of the fiber product. -/
theorem existsUnique_externalTensorProductRight
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    (F F' : X.Modules) [F.IsQuasicoherent] [F'.IsQuasicoherent]
    (G : Y.Modules) [G.IsQuasicoherent] (k : ℕ)
    (D : Diff(a.toShHom ; k ; F, F')) :
    ∃! D' : Diff((Limits.pullback.snd a b).toShHom ; k ;
      externalTensorProduct a b F G, externalTensorProduct a b F' G),
      IsExternalTensorProductRight a b G D D' := sorry

/-- A finite-order operator on an external tensor product acts on every local pure tensor by
applying the two given operators to its factors. -/
def IsExternalTensorProduct
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F F' : X.Modules} {G G' : Y.Modules}
    (D : SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder
      (J := Opens.grothendieckTopology X)
      (RingedSpace.Hom.inverseImageStructureSheafHomComm a.toShHom) F F')
    (E : SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder
      (J := Opens.grothendieckTopology Y)
      (RingedSpace.Hom.inverseImageStructureSheafHomComm b.toShHom) G G')
    (DE : SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder
      (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
      (RingedSpace.Hom.inverseImageStructureSheafHomComm
        (Limits.pullback.fst a b ≫ a).toShHom)
      (externalTensorProduct a b F G) (externalTensorProduct a b F' G')) : Prop :=
  ∀ (U : X.Opens) (V : Y.Opens) (s : Γ(F, U)) (t : Γ(G, V)),
    let W : (Limits.pullback a b).Opens :=
      Limits.pullback.fst a b ⁻¹ᵁ U ⊓ Limits.pullback.snd a b ⁻¹ᵁ V
    let sPullback :=
      ((((Scheme.Modules.pullback (Limits.pullback.fst a b)).obj F).val.map
        (homOfLE inf_le_left).op).hom)
        (((((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.fst a b)).unit.app F).val.app (op U)).hom) s)
    let tPullback :=
      ((((Scheme.Modules.pullback (Limits.pullback.snd a b)).obj G).val.map
        (homOfLE inf_le_right).op).hom)
        (((((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.snd a b)).unit.app G).val.app (op V)).hom) t)
    let Ds :=
      (((SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder.toHom D).val.app
        (op U)).hom) s
    let Et :=
      (((SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder.toHom E).val.app
        (op V)).hom) t
    let DsPullback :=
      ((((Scheme.Modules.pullback (Limits.pullback.fst a b)).obj F').val.map
        (homOfLE inf_le_left).op).hom)
        (((((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.fst a b)).unit.app F').val.app (op U)).hom) Ds)
    let EtPullback :=
      ((((Scheme.Modules.pullback (Limits.pullback.snd a b)).obj G').val.map
        (homOfLE inf_le_right).op).hom)
        (((((Scheme.Modules.pullbackPushforwardAdjunction
          (Limits.pullback.snd a b)).unit.app G').val.app (op V)).hom) Et)
    ((SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder.toHom DE).val.app
        (op W)).hom
        (SheafOfModules.RingedSite.tensorSection
          (Limits.pullback a b).sheaf (op W) sPullback tPullback) =
      SheafOfModules.RingedSite.tensorSection (Limits.pullback a b).sheaf (op W)
        DsPullback EtPullback

/-- Two finite-order relative differential operators determine a unique finite-order operator
on their external tensor products, characterized on local pure tensors. -/
theorem existsUnique_externalTensorProduct
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F F' : X.Modules} [F.IsQuasicoherent] [F'.IsQuasicoherent]
    {G G' : Y.Modules} [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (D : SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder
      (J := Opens.grothendieckTopology X)
      (RingedSpace.Hom.inverseImageStructureSheafHomComm a.toShHom) F F')
    (E : SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder
      (J := Opens.grothendieckTopology Y)
      (RingedSpace.Hom.inverseImageStructureSheafHomComm b.toShHom) G G') :
    ∃! DE : SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder
      (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
      (RingedSpace.Hom.inverseImageStructureSheafHomComm
        (Limits.pullback.fst a b ≫ a).toShHom)
      (externalTensorProduct a b F G) (externalTensorProduct a b F' G'),
      IsExternalTensorProduct a b D E DE := sorry


/-! The construction below uses affine rectangles over affine base opens. The only inverses
are of specified canonical comparison morphisms: affine tensor-to-sections, principal-parts
restriction, and restriction of a sheaf to the refined affine basis. In particular no operator is selected from an existence
statement. -/
namespace ExternalConstruction

open SheafOfModules.RingedSite
open Hom.FiniteOrderDifferentialOperatorCat (coefficientMap)

variable {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

/-- An affine rectangle in the fibre product over a common affine base open. -/
structure Rectangle where
  base : S.Opens
  left : X.Opens
  right : Y.Opens
  base_affine : IsAffineOpen base
  left_affine : IsAffineOpen left
  right_affine : IsAffineOpen right
  left_le : left ≤ a ⁻¹ᵁ base
  right_le : right ≤ b ⁻¹ᵁ base

namespace Rectangle

variable {a b}

/-- The actual open subset represented by a rectangle. -/
def opens (i : Rectangle a b) : (Limits.pullback a b).Opens :=
  Limits.pullback.fst a b ⁻¹ᵁ i.left ⊓ Limits.pullback.snd a b ⁻¹ᵁ i.right

/-- The rectangle lies over its specified base open. -/
theorem le_base (i : Rectangle a b) :
    i.opens ≤ (Limits.pullback.fst a b ≫ a) ⁻¹ᵁ i.base := by
  intro z hz
  exact i.left_le hz.1

abbrev leftModule (i : Rectangle a b) (F : X.Modules) :=
  Hom.FiniteOrderDifferentialOperatorCat.Sections.module a i.base i.left i.left_le F

abbrev rightModule (i : Rectangle a b) (G : Y.Modules) :=
  Hom.FiniteOrderDifferentialOperatorCat.Sections.module b i.base i.right i.right_le G

abbrev targetModule (i : Rectangle a b) (M : (Limits.pullback a b).Modules) :=
  Hom.FiniteOrderDifferentialOperatorCat.Sections.module
    (Limits.pullback.fst a b ≫ a) i.base i.opens i.le_base M

/-- Pull a left section to the rectangle using the actual pullback adjunction unit. -/
def leftSection (i : Rectangle a b) (F : X.Modules) (s : Γ(F, i.left)) :
    Γ((Scheme.Modules.pullback (Limits.pullback.fst a b)).obj F, i.opens) :=
  (((Scheme.Modules.pullback (Limits.pullback.fst a b)).obj F).val.map
    (homOfLE inf_le_left).op).hom
      ((((Scheme.Modules.pullbackPushforwardAdjunction
        (Limits.pullback.fst a b)).unit.app F).val.app (op i.left)).hom s)

/-- Pull a right section to the rectangle using the actual pullback adjunction unit. -/
def rightSection (i : Rectangle a b) (G : Y.Modules) (t : Γ(G, i.right)) :
    Γ((Scheme.Modules.pullback (Limits.pullback.snd a b)).obj G, i.opens) :=
  (((Scheme.Modules.pullback (Limits.pullback.snd a b)).obj G).val.map
    (homOfLE inf_le_right).op).hom
      ((((Scheme.Modules.pullbackPushforwardAdjunction
        (Limits.pullback.snd a b)).unit.app G).val.app (op i.right)).hom t)

/-- The canonical pure tensor section on a rectangle. -/
def pure (i : Rectangle a b) (F : X.Modules) (G : Y.Modules)
    (s : i.leftModule F) (t : i.rightModule G) :
    i.targetModule (externalTensorProduct a b F G) :=
  tensorSection (Limits.pullback a b).sheaf (op i.opens)
    (i.leftSection F s) (i.rightSection G t)

/-- The canonical pairing is bilinear over the specified base-open section ring. -/
theorem pure_laws (i : Rectangle a b) (F : X.Modules) (G : Y.Modules) :
    (∀ s s' t, i.pure F G (s + s') t = i.pure F G s t + i.pure F G s' t) ∧
    (∀ (r : Γ(S, i.base)) s t,
      i.pure F G (r • s) t = r • i.pure F G s t) ∧
    (∀ s t t', i.pure F G s (t + t') = i.pure F G s t + i.pure F G s t') ∧
    (∀ (r : Γ(S, i.base)) s t,
      i.pure F G s (r • t) = r • i.pure F G s t) := by
  sorry

/-- The canonical affine tensor-to-sections comparison, defined on generators by pullback
of the two sections and pure tensoring. -/
def tensorToSections (i : Rectangle a b) (F : X.Modules) (G : Y.Modules) :
    ModuleCat.of Γ(S, i.base)
        (TensorProduct Γ(S, i.base) (i.leftModule F) (i.rightModule G)) ⟶
      i.targetModule (externalTensorProduct a b F G) := by
  let L := i.leftModule F
  let N := i.rightModule G
  let P := i.targetModule (externalTensorProduct a b F G)
  letI : Module Γ(S, i.base) L := L.isModule
  letI : Module Γ(S, i.base) N := N.isModule
  letI : Module Γ(S, i.base) P := P.isModule
  letI : SMulCommClass Γ(S, i.base) Γ(S, i.base) P :=
    ⟨fun r t x ↦ by rw [smul_smul, smul_smul, mul_comm r t]⟩
  let pair : L →ₗ[Γ(S, i.base)] N →ₗ[Γ(S, i.base)] P :=
    { toFun := fun x ↦
        { toFun := i.pure F G x
          map_add' := (i.pure_laws F G).2.2.1 x
          map_smul' := fun r t ↦ (i.pure_laws F G).2.2.2 r x t }
      map_add' := by
        intro x x'
        ext t
        exact (i.pure_laws F G).1 x x' t
      map_smul' := by
        intro r x
        ext t
        exact (i.pure_laws F G).2.1 r x t }
  exact ModuleCat.ofHom
    (X := ModuleCat.of Γ(S, i.base) (TensorProduct Γ(S, i.base) L N))
    (Y := P) (TensorProduct.lift pair)

/-- On affine rectangles the specified tensor-to-sections comparison is invertible for
quasicoherent factors. No flatness or finite-type hypothesis is needed. -/
theorem tensorToSections_isIso (i : Rectangle a b)
    (F : X.Modules) [F.IsQuasicoherent] (G : Y.Modules) [G.IsQuasicoherent] :
    IsIso (i.tensorToSections F G) := by
  sorry

/-- On a rectangle the operator is exactly the tensor product of the two section operators,
transported by the specified affine comparisons. -/
def map (i : Rectangle a b)
    {F F' : X.Modules} [F.IsQuasicoherent] [F'.IsQuasicoherent]
    {G G' : Y.Modules} [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (D : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology X) (coefficientMap a) F F')
    (E : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology Y) (coefficientMap b) G G') :
    i.targetModule (externalTensorProduct a b F G) →ₗ[Γ(S, i.base)]
      i.targetModule (externalTensorProduct a b F' G') := by
  letI := i.tensorToSections_isIso F G
  exact (i.tensorToSections F' G').hom.comp
    ((TensorProduct.map
      (Hom.FiniteOrderDifferentialOperatorCat.Sections.operator a i.base i.left i.left_le D)
      (Hom.FiniteOrderDifferentialOperatorCat.Sections.operator b i.base i.right i.right_le E)).comp
        (inv (i.tensorToSections F G)).hom)

/-- On an affine rectangle the actual tensor map has the sum of the input order bounds. -/
theorem map_order
    {F F' : X.Modules} [F.IsQuasicoherent] [F'.IsQuasicoherent]
    {G G' : Y.Modules} [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (D : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology X) (coefficientMap a) F F')
    (E : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology Y) (coefficientMap b) G G')
    (i : Rectangle a b) {k l : ℕ}
    (hD : IsDifferentialOperatorOfOrder (J := Opens.grothendieckTopology X) (coefficientMap a) D.1 k)
    (hE : IsDifferentialOperatorOfOrder (J := Opens.grothendieckTopology Y) (coefficientMap b) E.1 l) :
    ModuleCat.IsDifferentialOperatorOfOrder
      ((Limits.pullback.fst a b ≫ a).appLE i.base i.opens i.le_base).hom
      (ModuleCat.ofHom (X := i.targetModule (externalTensorProduct a b F G))
        (Y := i.targetModule (externalTensorProduct a b F' G')) (i.map D E)) (k + l) := by
  sorry

end Rectangle

/-- Quasicoherence of an external tensor product is inherited from pullback and tensor. -/
theorem external_isQuasicoherent (F : X.Modules) [F.IsQuasicoherent]
    (G : Y.Modules) [G.IsQuasicoherent] : (externalTensorProduct a b F G).IsQuasicoherent := by
  exact Scheme.QCoh.tensorRightPreservesQuasiCoherent
    ((Scheme.QCoh.pullback (Limits.pullback.snd a b)).obj ⟨G, inferInstance⟩)
    ((Scheme.QCoh.pullback (Limits.pullback.fst a b)).obj ⟨F, inferInstance⟩).obj
    ((Scheme.QCoh.pullback (Limits.pullback.fst a b)).obj ⟨F, inferInstance⟩).property

/-- An arbitrary affine refinement of an affine rectangle. Rectangles cover the fibre product;
their affine refinements, rather than rectangles alone, form a Zariski basis. -/
structure Chart where
  rectangle : Rectangle a b
  opens : (Limits.pullback a b).Opens
  affine : IsAffineOpen opens
  le_rectangle : opens ≤ rectangle.opens

namespace Chart

variable {a b}

/-- The base-ring map on the containing rectangle. -/
abbrev baseMap (i : Chart a b) :=
  ((Limits.pullback.fst a b ≫ a).appLE
    i.rectangle.base i.rectangle.opens i.rectangle.le_base).hom

/-- The actual restriction map of structure rings. -/
abbrev restrictionRing (i : Chart a b) :=
  ((Limits.pullback a b : Scheme.{u}).presheaf.map (homOfLE i.le_rectangle).op).hom

/-- Section modules on the refined affine open, with the composite base action explicit. -/
abbrev targetModule (i : Chart a b) (M : (Limits.pullback a b).Modules) :=
  (ModuleCat.restrictScalars (i.restrictionRing.comp i.baseMap)).obj (M.val.obj (op i.opens))

/-- The fixed principal-parts comparison for restriction from a rectangle to its affine
refinement. Its forward map uses only the actual section restriction. -/
abbrev principalPartsComparison (i : Chart a b) (M : (Limits.pullback a b).Modules) (k : ℕ) :=
  ModuleCat.DifferentialOperators.principalPartsExtensionComparison
    i.baseMap i.restrictionRing k (M.val.map (homOfLE i.le_rectangle).op)

/-- Affine open immersions are formally etale and quasicoherent modules have the canonical
scalar-extension description of their sections. Hence this specific comparison is invertible. -/
theorem principalPartsComparison_isIso (i : Chart a b)
    (M : (Limits.pullback a b).Modules) [M.IsQuasicoherent] (k : ℕ) :
    IsIso (i.principalPartsComparison M k) := by
  sorry

/-- Extend the rectangle tensor map to an arbitrary affine refinement through principal parts.
The bound is the sum of the least bounds in the supplied operators' own finite-order proofs. -/
def map (i : Chart a b)
    {F F' : X.Modules} [F.IsQuasicoherent] [F'.IsQuasicoherent]
    {G G' : Y.Modules} [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (D : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology X) (coefficientMap a) F F')
    (E : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology Y) (coefficientMap b) G G') :
    i.targetModule (externalTensorProduct a b F G) →ₗ[Γ(S, i.rectangle.base)]
      i.targetModule (externalTensorProduct a b F' G') := by
  letI : (externalTensorProduct a b F G).IsQuasicoherent :=
    external_isQuasicoherent a b F G
  let k := Hom.FiniteOrderDifferentialOperatorCat.Sections.orderBound a D
  let l := Hom.FiniteOrderDifferentialOperatorCat.Sections.orderBound b E
  letI : IsIso (i.principalPartsComparison (externalTensorProduct a b F G) (k + l)) :=
    i.principalPartsComparison_isIso _ _
  exact (ModuleCat.DifferentialOperators.toHom
    (ModuleCat.DifferentialOperators.extensionByPrincipalParts i.baseMap i.restrictionRing (k + l)
      ((externalTensorProduct a b F G).val.map (homOfLE i.le_rectangle).op)
      ((externalTensorProduct a b F' G').val.map (homOfLE i.le_rectangle).op)
      (ModuleCat.DifferentialOperators.ofHom
        (ModuleCat.ofHom (X := i.rectangle.targetModule (externalTensorProduct a b F G))
          (Y := i.rectangle.targetModule (externalTensorProduct a b F' G')) (i.rectangle.map D E))
        (i.rectangle.map_order D E
          (Hom.FiniteOrderDifferentialOperatorCat.Sections.orderBound_spec a D)
          (Hom.FiniteOrderDifferentialOperatorCat.Sections.orderBound_spec b E))))).hom

/-- The extended maps commute with restriction between arbitrary affine refinements,
including refinements with different containing rectangles and base opens. -/
theorem map_restrict
    {F F' : X.Modules} [F.IsQuasicoherent] [F'.IsQuasicoherent]
    {G G' : Y.Modules} [G.IsQuasicoherent] [G'.IsQuasicoherent]
    (D : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology X) (coefficientMap a) F F')
    (E : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology Y) (coefficientMap b) G G')
    (i j : Chart a b) (h : j.opens ≤ i.opens)
    (x : Γ(externalTensorProduct a b F G, i.opens)) :
    ((externalTensorProduct a b F' G').val.map (homOfLE h).op).hom (i.map D E x) =
      j.map D E (((externalTensorProduct a b F G).val.map (homOfLE h).op).hom x) := by
  sorry

end Chart

/-- Identity restriction acts identically on the underlying abelian section module. -/
theorem sections_map_id (M : (Limits.pullback a b).Modules)
    (U : (Limits.pullback a b).Opens) (x : Γ(M, U)) :
    M.presheaf.map (𝟙 (op U)) x = x := by
  calc
    M.presheaf.map (𝟙 (op U)) x = (𝟙 Γ(M, U)) x :=
      congrArg (fun f : Γ(M, U) ⟶ Γ(M, U) ↦ f x) (M.presheaf.map_id (op U))
    _ = x := AddCommGrpCat.id_apply _ x

/-- Compatible sections on all refined affine charts contained in an open. Compatibility is a
property of specified sections, not an existence assertion for an operator. -/
def matchingSubgroup (M : (Limits.pullback a b).Modules) (U : (Limits.pullback a b).Opens) :
    AddSubgroup (∀ i : {i : Chart a b // i.opens ≤ U}, Γ(M, i.val.opens)) where
  carrier := { s | ∀ (i j : {i : Chart a b // i.opens ≤ U})
      (h : j.val.opens ≤ i.val.opens),
    M.presheaf.map (homOfLE h).op (s i) = s j }
  zero_mem' := by simp
  add_mem' := by
    intro s t hs ht i j h
    simp only [Pi.add_apply, map_add, hs i j h, ht i j h]
  neg_mem' := by
    intro s hs i j h
    simp only [Pi.neg_apply, map_neg, hs i j h]

/-- Restrict an actual section to every refined affine chart in the open. -/
def restrictToCharts (M : (Limits.pullback a b).Modules)
    (U : (Limits.pullback a b).Opens) :
    AddCommGrpCat.of Γ(M, U) ⟶ AddCommGrpCat.of (matchingSubgroup a b M U) :=
  AddCommGrpCat.ofHom
    { toFun := fun x ↦ ⟨fun i ↦ M.presheaf.map (homOfLE i.property).op x, by
        intro i j h
        exact congrArg (fun f ↦ f x) (M.presheaf.map_comp
          (homOfLE i.property).op (homOfLE h).op).symm⟩
      map_zero' := by apply Subtype.ext; funext i; exact map_zero _
      map_add' := by intros; apply Subtype.ext; funext i; exact map_add _ _ _ }

/-- Affine refinements of rectangles form a basis of the fibre product topology, so a sheaf section is
recovered by inverting this particular restriction morphism. -/
theorem restrictToCharts_isIso (M : (Limits.pullback a b).Modules)
    (U : (Limits.pullback a b).Opens) : IsIso (restrictToCharts a b M U) := by
  sorry

variable {F F' : X.Modules} [F.IsQuasicoherent] [F'.IsQuasicoherent]
variable {G G' : Y.Modules} [G.IsQuasicoherent] [G'.IsQuasicoherent]
variable (D : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology X) (coefficientMap a) F F')
variable (E : DifferentialOperators.FiniteOrder (J := Opens.grothendieckTopology Y) (coefficientMap b) G G')

/-- Apply the explicit refined-chart operators to the restrictions of a section. -/
def mappedFamily (U : (Limits.pullback a b).Opens)
    (x : Γ(externalTensorProduct a b F G, U)) :
    matchingSubgroup a b (externalTensorProduct a b F' G') U :=
  ⟨fun i ↦ i.val.map D E
      ((externalTensorProduct a b F G).presheaf.map (homOfLE i.property).op x), by
    intro i j h
    change ((externalTensorProduct a b F' G').val.map (homOfLE h).op).hom
        (i.val.map D E _) = _
    rw [Chart.map_restrict]
    congr 1
    exact congrArg (fun f ↦ f x) ((externalTensorProduct a b F G).presheaf.map_comp
      (homOfLE i.property).op (homOfLE h).op).symm⟩

/-- The global section action is the unique amalgamation of the explicit affine tensor maps.
The inverse here is solely of the specified sheaf restriction morphism. -/
def sectionMap (U : (Limits.pullback a b).Opens)
    (x : Γ(externalTensorProduct a b F G, U)) :
    Γ(externalTensorProduct a b F' G', U) := by
  letI := restrictToCharts_isIso a b (externalTensorProduct a b F' G') U
  exact inv (restrictToCharts a b (externalTensorProduct a b F' G') U)
    (mappedFamily a b D E U x)

/-- Restriction of the amalgamation is the specified extended affine tensor map. -/
theorem sectionMap_on_chart (U : (Limits.pullback a b).Opens)
    (x : Γ(externalTensorProduct a b F G, U))
    (i : Chart a b) (hi : i.opens ≤ U) :
    (externalTensorProduct a b F' G').presheaf.map (homOfLE hi).op
        (sectionMap a b D E U x) =
      i.map D E ((externalTensorProduct a b F G).presheaf.map (homOfLE hi).op x) := by
  let f := restrictToCharts a b (externalTensorProduct a b F' G') U
  letI : IsIso f := restrictToCharts_isIso a b _ U
  exact congrArg
    (fun g : AddCommGrpCat.of (matchingSubgroup a b (externalTensorProduct a b F' G') U) ⟶
        AddCommGrpCat.of (matchingSubgroup a b (externalTensorProduct a b F' G') U) ↦
      (g (mappedFamily a b D E U x)).val ⟨i, hi⟩)
    (IsIso.inv_hom_id f)

/-- Additivity, inverse-image-base linearity, and naturality of the amalgamated section maps. -/
theorem sectionMap_laws :
    (∀ U (x y : Γ(externalTensorProduct a b F G, U)),
      sectionMap a b D E U (x + y) = sectionMap a b D E U x + sectionMap a b D E U y) ∧
    (∀ U,
      letI : Module
          (((TopCat.Sheaf.pullback CommRingCat.{u}
            (Limits.pullback.fst a b ≫ a).toShHom.hom.base).obj S.sheaf).obj.obj (op U))
          Γ(externalTensorProduct a b F' G', U) :=
        (((restrictionAlong
          (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
          (coefficientMap (Limits.pullback.fst a b ≫ a))).obj
            (externalTensorProduct a b F' G')).val.obj (op U)).isModule
      ∀ (r : ((TopCat.Sheaf.pullback CommRingCat.{u}
          (Limits.pullback.fst a b ≫ a).toShHom.hom.base).obj S.sheaf).obj.obj (op U))
        (x : ((restrictionAlong
          (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
          (coefficientMap (Limits.pullback.fst a b ≫ a))).obj
          (externalTensorProduct a b F G)).val.obj (op U)),
        sectionMap a b D E U (r • x) = r • sectionMap a b D E U x) ∧
    (∀ U V (h : V ≤ U) (x : Γ(externalTensorProduct a b F G, U)),
      sectionMap a b D E V
          (((externalTensorProduct a b F G).val.map (homOfLE h).op).hom x) =
        ((externalTensorProduct a b F' G').val.map (homOfLE h).op).hom
          (sectionMap a b D E U x)) := by
  sorry

/-- The actual restricted-scalar sheaf morphism assembled from the affine tensor maps. -/
def hom :
    (restrictionAlong
        (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
        (coefficientMap (Limits.pullback.fst a b ≫ a))).obj
        (externalTensorProduct a b F G) ⟶
      (restrictionAlong
        (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
        (coefficientMap (Limits.pullback.fst a b ≫ a))).obj
        (externalTensorProduct a b F' G') :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom
        (X := ((restrictionAlong
          (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
          (coefficientMap (Limits.pullback.fst a b ≫ a))).obj
            (externalTensorProduct a b F G)).val.obj U)
        (Y := ((restrictionAlong
          (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
          (coefficientMap (Limits.pullback.fst a b ≫ a))).obj
            (externalTensorProduct a b F' G')).val.obj U)
        { toFun := sectionMap a b D E U.unop
          map_add' := (sectionMap_laws a b D E).1 U.unop
          map_smul' := (sectionMap_laws a b D E).2.1 U.unop },
      naturality := by
        intro U V f
        ext x
        exact (sectionMap_laws a b D E).2.2 U.unop V.unop f.unop.le x }⟩

/-- Tensoring the two order bounds adds them. This refers to the constructed morphism,
not to an existentially supplied extension. -/
theorem hom_order {k l : ℕ}
    (hD : IsDifferentialOperatorOfOrder (J := Opens.grothendieckTopology X) (coefficientMap a) D.1 k)
    (hE : IsDifferentialOperatorOfOrder (J := Opens.grothendieckTopology Y) (coefficientMap b) E.1 l) :
    IsDifferentialOperatorOfOrder
      (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
      (coefficientMap (Limits.pullback.fst a b ≫ a))
      (hom a b D E) (k + l) := by
  sorry

/-- The canonical finite-order external tensor operator. Local extension uses the least
bounds in the input certificates; the final finite-order assertion is a Prop field. -/
def operator : DifferentialOperators.FiniteOrder
    (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
    (coefficientMap (Limits.pullback.fst a b ≫ a))
    (externalTensorProduct a b F G) (externalTensorProduct a b F' G') :=
  ⟨hom a b D E, by
    obtain ⟨k, hk⟩ := D.2
    obtain ⟨l, hl⟩ := E.2
    exact ⟨k + l, hom_order a b D E hk hl⟩⟩

/-- The constructed operator has the pure-tensor formula on arbitrary local opens. -/
theorem operator_isExternalTensorProduct :
    IsExternalTensorProduct a b D E (operator a b D E) := by
  sorry

end ExternalConstruction

end AlgebraicGeometry.Scheme.Modules.DifferentialOperator

namespace AlgebraicGeometry.Scheme.Hom

/-- A functor between finite-order differential-operator categories is the external tensor
product functor when it has the usual object formula, acts on local pure tensors by the two
input operators, preserves identities and composition, and is additive in each variable. -/
structure IsExternalTensorProductFunctor
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    (T : FiniteOrderDifferentialOperatorCat a × FiniteOrderDifferentialOperatorCat b ⥤
      FiniteOrderDifferentialOperatorCat (Limits.pullback.fst a b ≫ a)) : Prop where
  /-- The object map is the external tensor product of the underlying quasicoherent modules. -/
  obj_eq (F : FiniteOrderDifferentialOperatorCat a)
      (G : FiniteOrderDifferentialOperatorCat b) :
    FiniteOrderDifferentialOperatorCat.underlying (Limits.pullback.fst a b ≫ a)
        (T.obj (F, G)) =
      Scheme.Modules.externalTensorProduct a b
        (FiniteOrderDifferentialOperatorCat.underlying a F)
        (FiniteOrderDifferentialOperatorCat.underlying b G)
  /-- On morphisms, the functor applies the two operators to the corresponding factors of
  every local pure tensor. -/
  map_isExternalTensorProduct
      {F F' : FiniteOrderDifferentialOperatorCat a}
      {G G' : FiniteOrderDifferentialOperatorCat b}
      (D : F ⟶ F') (E : G ⟶ G') :
    Scheme.Modules.DifferentialOperator.IsExternalTensorProduct a b D E
      (FiniteOrderDifferentialOperatorCat.transport (Limits.pullback.fst a b ≫ a)
        (obj_eq F G) (obj_eq F' G')
        (T.map ((D, E) : (F, G) ⟶ (F', G'))))
  /-- The specified morphism action preserves pairs of identity operators. -/
  map_id (F : FiniteOrderDifferentialOperatorCat a)
      (G : FiniteOrderDifferentialOperatorCat b) :
    T.map (𝟙 F, 𝟙 G) = 𝟙 (T.obj (F, G))
  /-- The specified morphism action preserves simultaneous composition. -/
  map_comp
      {F₁ F₂ F₃ : FiniteOrderDifferentialOperatorCat a}
      {G₁ G₂ G₃ : FiniteOrderDifferentialOperatorCat b}
      (D₁ : F₁ ⟶ F₂) (D₂ : F₂ ⟶ F₃)
      (E₁ : G₁ ⟶ G₂) (E₂ : G₂ ⟶ G₃) :
    T.map ((D₁ ≫ D₂, E₁ ≫ E₂) : (F₁, G₁) ⟶ (F₃, G₃)) =
      T.map ((D₁, E₁) : (F₁, G₁) ⟶ (F₂, G₂)) ≫
        T.map ((D₂, E₂) : (F₂, G₂) ⟶ (F₃, G₃))
  /-- The specified morphism action is additive in its first variable. -/
  map_add_left
      {F F' : FiniteOrderDifferentialOperatorCat a}
      {G G' : FiniteOrderDifferentialOperatorCat b}
      (D D' : F ⟶ F') (E : G ⟶ G') :
    T.map ((D + D', E) : (F, G) ⟶ (F', G')) =
      T.map ((D, E) : (F, G) ⟶ (F', G')) +
        T.map ((D', E) : (F, G) ⟶ (F', G'))
  /-- The specified morphism action is additive in its second variable. -/
  map_add_right
      {F F' : FiniteOrderDifferentialOperatorCat a}
      {G G' : FiniteOrderDifferentialOperatorCat b}
      (D : F ⟶ F') (E E' : G ⟶ G') :
    T.map ((D, E + E') : (F, G) ⟶ (F', G')) =
      T.map ((D, E) : (F, G) ⟶ (F', G')) +
        T.map ((D, E') : (F, G) ⟶ (F', G'))

namespace IsExternalTensorProductFunctor

/-- The object comparison supplied by an external tensor product functor specification. -/
noncomputable def objIso
    {X S Y : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S}
    {T : FiniteOrderDifferentialOperatorCat a × FiniteOrderDifferentialOperatorCat b ⥤
      FiniteOrderDifferentialOperatorCat (Limits.pullback.fst a b ≫ a)}
    (h : IsExternalTensorProductFunctor a b T)
    (F : FiniteOrderDifferentialOperatorCat a)
    (G : FiniteOrderDifferentialOperatorCat b) :
    FiniteOrderDifferentialOperatorCat.underlying (Limits.pullback.fst a b ≫ a)
        (T.obj (F, G)) ≅
      Scheme.Modules.externalTensorProduct a b
        (FiniteOrderDifferentialOperatorCat.underlying a F)
        (FiniteOrderDifferentialOperatorCat.underlying b G) :=
  eqToIso (h.obj_eq F G)

end IsExternalTensorProductFunctor

/-- There is a unique functor on quasicoherent modules and finite-order relative differential
operators whose object map is external tensor product and whose morphism map applies the two
operators separately to local pure tensors; it is additive in each variable. -/
theorem existsUnique_externalTensorProductFunctor
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) :
    ∃! T : FiniteOrderDifferentialOperatorCat a × FiniteOrderDifferentialOperatorCat b ⥤
      FiniteOrderDifferentialOperatorCat (Limits.pullback.fst a b ≫ a),
      IsExternalTensorProductFunctor a b T := sorry


open FiniteOrderDifferentialOperatorCat

/-- External tensor products of quasicoherent objects are quasicoherent. The certificate is
inherited from the existing pullback and tensor functors on quasicoherent modules. -/
theorem externalTensorProduct_underlying_isQuasicoherent
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    (F : FiniteOrderDifferentialOperatorCat a) (G : FiniteOrderDifferentialOperatorCat b) :
    (Scheme.Modules.externalTensorProduct a b (underlying a F) (underlying b G)).IsQuasicoherent :=
  Scheme.Modules.DifferentialOperator.ExternalConstruction.external_isQuasicoherent
    a b (underlying a F) (underlying b G)

/-- The actual external tensor product as an object of the finite-order category. -/
def externalTensorProductObj
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    (F : FiniteOrderDifferentialOperatorCat a) (G : FiniteOrderDifferentialOperatorCat b) :
    FiniteOrderDifferentialOperatorCat (Limits.pullback.fst a b ≫ a) :=
  ofQCoh _ ⟨Scheme.Modules.externalTensorProduct a b (underlying a F) (underlying b G),
    externalTensorProduct_underlying_isQuasicoherent a b F G⟩

@[simp]
theorem externalTensorProductObj_underlying
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    (F : FiniteOrderDifferentialOperatorCat a) (G : FiniteOrderDifferentialOperatorCat b) :
    underlying (Limits.pullback.fst a b ≫ a) (externalTensorProductObj a b F G) =
      Scheme.Modules.externalTensorProduct a b (underlying a F) (underlying b G) :=
  underlying_ofQCoh _ _

/-- The external tensor action on finite-order categorical morphisms, using the explicit
rectangle construction. -/
def externalTensorProductMap
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F F' : FiniteOrderDifferentialOperatorCat a}
    {G G' : FiniteOrderDifferentialOperatorCat b} (D : F ⟶ F') (E : G ⟶ G') :
    externalTensorProductObj a b F G ⟶ externalTensorProductObj a b F' G' :=
  Scheme.Modules.DifferentialOperator.ExternalConstruction.operator a b D E

/-- The canonical map has order at most the sum of any two supplied order bounds. -/
theorem externalTensorProductMap_order
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F F' : FiniteOrderDifferentialOperatorCat a}
    {G G' : FiniteOrderDifferentialOperatorCat b} (D : F ⟶ F') (E : G ⟶ G')
    {k l : ℕ}
    (hD : SheafOfModules.RingedSite.IsDifferentialOperatorOfOrder
      (J := Opens.grothendieckTopology X) (coefficientMap a) (homToHom a D) k)
    (hE : SheafOfModules.RingedSite.IsDifferentialOperatorOfOrder
      (J := Opens.grothendieckTopology Y) (coefficientMap b) (homToHom b E) l) :
    SheafOfModules.RingedSite.IsDifferentialOperatorOfOrder
      (J := Opens.grothendieckTopology (Limits.pullback a b : Scheme.{u}))
      (coefficientMap (Limits.pullback.fst a b ≫ a))
      (homToHom (Limits.pullback.fst a b ≫ a) (externalTensorProductMap a b D E)) (k + l) :=
  Scheme.Modules.DifferentialOperator.ExternalConstruction.hom_order a b D E hD hE

/-- On every refined affine chart, the map is the actual tensor map followed by the specified
principal-parts localization. -/
theorem externalTensorProductMap_on_chart
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F F' : FiniteOrderDifferentialOperatorCat a}
    {G G' : FiniteOrderDifferentialOperatorCat b} (D : F ⟶ F') (E : G ⟶ G')
    (i : Scheme.Modules.DifferentialOperator.ExternalConstruction.Chart a b)
    (x : Γ(Scheme.Modules.externalTensorProduct a b (underlying a F) (underlying b G),
      i.opens)) :
    ((homToHom (Limits.pullback.fst a b ≫ a) (externalTensorProductMap a b D E)).val.app (op i.opens)).hom x =
      i.map D E x := by
  change Scheme.Modules.DifferentialOperator.ExternalConstruction.sectionMap a b D E i.opens x = _
  have h := Scheme.Modules.DifferentialOperator.ExternalConstruction.sectionMap_on_chart
    a b D E i.opens x i le_rfl
  change (Scheme.Modules.externalTensorProduct a b (underlying a F') (underlying b G')).presheaf.map
      (𝟙 (op i.opens))
      (Scheme.Modules.DifferentialOperator.ExternalConstruction.sectionMap a b D E i.opens x) =
    i.map D E ((Scheme.Modules.externalTensorProduct a b (underlying a F) (underlying b G)).presheaf.map
      (𝟙 (op i.opens)) x) at h
  rw [Scheme.Modules.DifferentialOperator.ExternalConstruction.sections_map_id,
    Scheme.Modules.DifferentialOperator.ExternalConstruction.sections_map_id] at h
  exact h

/-- Identity law for the explicit external tensor action. -/
theorem externalTensorProductMap_id
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    (F : FiniteOrderDifferentialOperatorCat a) (G : FiniteOrderDifferentialOperatorCat b) :
    externalTensorProductMap a b (𝟙 F) (𝟙 G) = 𝟙 (externalTensorProductObj a b F G) := by
  apply (Scheme.Modules.DifferentialOperator.existsUnique_externalTensorProduct
    a b (𝟙 F) (𝟙 G)).unique
      (Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
        a b (𝟙 F) (𝟙 G))
  intro U V s t
  rfl

/-- Composition law for the explicit external tensor action. -/
theorem externalTensorProductMap_comp
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F₁ F₂ F₃ : FiniteOrderDifferentialOperatorCat a}
    {G₁ G₂ G₃ : FiniteOrderDifferentialOperatorCat b}
    (D₁ : F₁ ⟶ F₂) (D₂ : F₂ ⟶ F₃) (E₁ : G₁ ⟶ G₂) (E₂ : G₂ ⟶ G₃) :
    externalTensorProductMap a b (D₁ ≫ D₂) (E₁ ≫ E₂) =
      externalTensorProductMap a b D₁ E₁ ≫ externalTensorProductMap a b D₂ E₂ := by
  apply (Scheme.Modules.DifferentialOperator.existsUnique_externalTensorProduct
    a b (D₁ ≫ D₂) (E₁ ≫ E₂)).unique
      (Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
        a b (D₁ ≫ D₂) (E₁ ≫ E₂))
  have h₁ := Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
    a b D₁ E₁
  have h₂ := Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
    a b D₂ E₂
  intro U V s t
  exact (congrArg
    (fun x ↦ ((SheafOfModules.RingedSite.DifferentialOperators.FiniteOrder.toHom
      (Scheme.Modules.DifferentialOperator.ExternalConstruction.operator a b D₂ E₂)).val.app
        (op (Limits.pullback.fst a b ⁻¹ᵁ U ⊓ Limits.pullback.snd a b ⁻¹ᵁ V))).hom x)
    (h₁ U V s t)).trans
      (h₂ U V (((homToHom a D₁).val.app (op U)).hom s)
        (((homToHom b E₁).val.app (op V)).hom t))

/-- Additivity of the explicit external tensor action in its left argument. -/
theorem externalTensorProductMap_add_left
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F F' : FiniteOrderDifferentialOperatorCat a}
    {G G' : FiniteOrderDifferentialOperatorCat b}
    (D D' : F ⟶ F') (E : G ⟶ G') :
    externalTensorProductMap a b (D + D') E =
      externalTensorProductMap a b D E + externalTensorProductMap a b D' E := by
  apply (Scheme.Modules.DifferentialOperator.existsUnique_externalTensorProduct
    a b (D + D') E).unique
      (Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
        a b (D + D') E)
  have h₁ := Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
    a b D E
  have h₂ := Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
    a b D' E
  intro U V s t
  have h₁' := h₁ U V s t
  have h₂' := h₂ U V s t
  dsimp only [Scheme.Modules.DifferentialOperator.IsExternalTensorProduct] at h₁' h₂' ⊢
  simp only [homToHom_add, SheafOfModules.add_val, PresheafOfModules.add_app,
    ModuleCat.hom_add, LinearMap.add_apply]
  rw (config := { transparency := .all }) [ModuleCat.hom_add, LinearMap.add_apply]
  rw (config := { transparency := .all }) [map_add, map_add, h₁', h₂']
  exact (LinearMap.congr_fun (SheafOfModules.RingedSite.tensorSectionRight_add
    (F := (Scheme.Modules.pullback (Limits.pullback.fst a b)).obj (underlying a F'))
    (G := (Scheme.Modules.pullback (Limits.pullback.snd a b)).obj (underlying b G'))
    (Limits.pullback a b).sheaf
    (op (Limits.pullback.fst a b ⁻¹ᵁ U ⊓ Limits.pullback.snd a b ⁻¹ᵁ V)) _ _) _).symm

/-- Additivity of the explicit external tensor action in its right argument. -/
theorem externalTensorProductMap_add_right
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    {F F' : FiniteOrderDifferentialOperatorCat a}
    {G G' : FiniteOrderDifferentialOperatorCat b}
    (D : F ⟶ F') (E E' : G ⟶ G') :
    externalTensorProductMap a b D (E + E') =
      externalTensorProductMap a b D E + externalTensorProductMap a b D E' := by
  apply (Scheme.Modules.DifferentialOperator.existsUnique_externalTensorProduct
    a b D (E + E')).unique
      (Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
        a b D (E + E'))
  have h₁ := Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
    a b D E
  have h₂ := Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
    a b D E'
  intro U V s t
  have h₁' := h₁ U V s t
  have h₂' := h₂ U V s t
  dsimp only [Scheme.Modules.DifferentialOperator.IsExternalTensorProduct] at h₁' h₂' ⊢
  simp only [homToHom_add, SheafOfModules.add_val, PresheafOfModules.add_app,
    ModuleCat.hom_add, LinearMap.add_apply]
  rw (config := { transparency := .all }) [ModuleCat.hom_add, LinearMap.add_apply]
  rw (config := { transparency := .all }) [map_add, map_add, h₁', h₂']
  exact (SheafOfModules.RingedSite.tensorSection_add_right
    (Limits.pullback a b).sheaf _ _ _ _).symm

/-- The explicit external tensor functor. Its objects are actual external tensor products;
its maps are tensor products on affine rectangles followed by sheaf amalgamation. -/
def externalTensorProductFunctor
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) :
    FiniteOrderDifferentialOperatorCat a × FiniteOrderDifferentialOperatorCat b ⥤
      FiniteOrderDifferentialOperatorCat (Limits.pullback.fst a b ≫ a) where
  obj FG := externalTensorProductObj a b FG.1 FG.2
  map DE := externalTensorProductMap a b DE.1 DE.2
  map_id FG := externalTensorProductMap_id a b FG.1 FG.2
  map_comp DE DE' := externalTensorProductMap_comp a b DE.1 DE'.1 DE.2 DE'.2

/-- The explicit functor carries the established public specification; existing `T/hT`
interfaces can be instantiated without any migration. -/
theorem externalTensorProductFunctor_spec
    {X S Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) :
    IsExternalTensorProductFunctor a b (externalTensorProductFunctor a b) where
  obj_eq := externalTensorProductObj_underlying a b
  map_isExternalTensorProduct := by
    intro F F' G G' D E
    exact Scheme.Modules.DifferentialOperator.ExternalConstruction.operator_isExternalTensorProduct
      a b D E
  map_id := externalTensorProductMap_id a b
  map_comp := externalTensorProductMap_comp a b
  map_add_left := externalTensorProductMap_add_left a b
  map_add_right := externalTensorProductMap_add_right a b

end AlgebraicGeometry.Scheme.Hom
