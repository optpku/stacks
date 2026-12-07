module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.Interleaving
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.LeftSystem.Derived.Interleaving
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.TensorProduct.Derived.FixedLeft
public import ReasLib.CategoryTheory.DerivedCategory.Limit.ProIsomorphism
public import ReasLib.CategoryTheory.Pro.Sequential.Interleaving
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative derived tensor and interleavings

An interleaving of global left derived module systems remains an interleaving after stagewise
relative derived tensor with a fixed right system.  The generic sequential pro-object API then
supplies a representative inverse, and derived limits of the two tensor towers are noncanonically
isomorphic.
-/

@[expose] public section

noncomputable section

universe u x v w

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.Derived.Left.Interleaving

variable {R : Type u} [CommRing R]
variable {A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R)}
variable [∀ (n : ℕ) (i : ℤ), Small.{v} ((A.obj (op n)).X i)]
variable {N N' : Left.Category.{u, x, w} A}

/-- The two tensor maps around an even stage compose to the corresponding transition of the
tensor tower. -/
theorem tensor_evenComp (z : Left.Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (i : ℕ) :
    TensorProduct.Derived.mapLeftLE M (z.evenToOdd i) ≫
        TensorProduct.Derived.mapLeftLE M (z.oddToEven i) =
      (TensorProduct.Derived.tower M N).transitionMap
        (z.reindex.monotone
          (Nat.mul_le_mul_left 2 (Nat.le_add_right i 1))) := by
  rw [TensorProduct.Derived.mapLeftLE_comp, z.evenComp,
    TensorProduct.Derived.mapLeftLE_transition,
    TensorProduct.Derived.tower_transitionMap]

/-- The two tensor maps around an odd stage compose to the corresponding transition of the
other tensor tower. -/
theorem tensor_oddComp (z : Left.Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (i : ℕ) :
    TensorProduct.Derived.mapLeftLE M (z.oddToEven (i + 1)) ≫
        TensorProduct.Derived.mapLeftLE M (z.evenToOdd i) =
      (TensorProduct.Derived.tower M N').transitionMap
        (z.reindex.monotone
          (Nat.add_le_add_right
            (Nat.mul_le_mul_left 2 (Nat.le_add_right i 1)) 1)) := by
  rw [TensorProduct.Derived.mapLeftLE_comp, z.oddComp,
    TensorProduct.Derived.mapLeftLE_transition,
    TensorProduct.Derived.tower_transitionMap]

/-- Stagewise relative derived tensor carries an interleaving of left global derived systems
to an interleaving of sequential systems in `D(R)`. -/
@[stacks 0GZI "relative derived tensor preserves left-system interleavings"]
noncomputable def tensor (z : Left.Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A) :
    Pro.SequentialInterleaving
      (TensorProduct.Derived.tower M N) (TensorProduct.Derived.tower M N') where
  reindex := z.reindex
  strictMono := z.strictMono
  evenToOdd i :=
    TensorProduct.Derived.mapLeftLE M (z.evenToOdd i)
  oddToEven i :=
    TensorProduct.Derived.mapLeftLE M (z.oddToEven i)
  evenComp := tensor_evenComp z M
  oddComp := tensor_oddComp z M

/-- The tensor-tower morphism induced by a left-system interleaving has a representative
inverse. -/
@[stacks 0GZI "relative derived tensor interleavings induce pro-isomorphisms"]
theorem tensor_hasRepresentativeInverse (z : Left.Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A) :
    (tensor z M).hom.HasRepresentativeInverse := by
  exact CategoryTheory.Pro.SequentialInterleaving.hom_hasRepresentativeInverse (tensor z M)

/-- Lemma 24.35.2 (Stacks 0GZI): chosen derived limits of stagewise relative derived tensor
towers are noncanonically isomorphic under an interleaving of the left systems. -/
@[stacks 0GZI "noncanonical isomorphism of interleaved relative derived tensor limits"]
theorem nonemptyIso_tensorDerivedLimit (z : Left.Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {K K' : DerivedCategory (ModuleCat.{max v w} R)}
    (hK : IsDerivedLimit (TensorProduct.Derived.tower M N) K)
    (hK' : IsDerivedLimit (TensorProduct.Derived.tower M N') K') :
    Nonempty (K ≅ K') := by
  exact CategoryTheory.IsDerivedLimit.nonemptyIso_of_hasRepresentativeInverse hK hK'
    (tensor z M).hom (tensor_hasRepresentativeInverse z M)

/-- Lemma 24.35.2 (Stacks 0GZI): chosen derived limits of stagewise relative derived tensor
towers are noncanonically isomorphic under an interleaving of the left systems. -/
@[stacks 0GZI "derived limits of interleaved relative derived tensor towers"]
theorem existsIso_tensorDerivedLimit (z : Left.Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {K K' : DerivedCategory (ModuleCat.{max v w} R)}
    (hK : IsDerivedLimit (TensorProduct.Derived.tower M N) K)
    (hK' : IsDerivedLimit (TensorProduct.Derived.tower M N') K') :
    ∃ f : K ⟶ K', IsIso f := by
  exact CategoryTheory.IsDerivedLimit.existsIso_of_hasRepresentativeInverse hK hK'
    (tensor z M).hom (tensor_hasRepresentativeInverse z M)

end DifferentialGradedModule.InverseSystem.Derived.Left.Interleaving

namespace DifferentialGradedModule.InverseSystem.LeftSystem.Derived.Interleaving

variable {R : Type u} [CommRing R]

/-- Naturality of a relative derived tensor map in the left factor. -/
private theorem represented_mapOver_left_naturality
    {B C : CochainDGAlgebra.{u, x} R}
    [∀ i : ℤ, Small.{v} (B.X i)] [∀ i : ℤ, Small.{v} (C.X i)]
    (φ : B ⟶ C)
    {M : DifferentialGradedModule.Derived.Category.{u, v} B}
    {M' : DifferentialGradedModule.Derived.Category.{u, v} C}
    {N N₂ : DifferentialGradedModule.Derived.Category.{u, w} B.opposite}
    {N' N₂' : DifferentialGradedModule.Derived.Category.{u, w} C.opposite}
    (a : M ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ).obj M')
    (g : N ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ.opposite).obj N')
    (g' : N₂ ⟶ (CochainDGAlgebra.Hom.Derived.restriction φ.opposite).obj N₂')
    (b : N ⟶ N₂) (b' : N' ⟶ N₂')
    (h : g ≫ (CochainDGAlgebra.Hom.Derived.restriction φ.opposite).map b' = b ≫ g') :
    DifferentialGradedModule.TensorProduct.Derived.mapOver φ a g ≫
        ((DifferentialGradedModule.TensorProduct.Derived.functor C).obj M').map b' =
      ((DifferentialGradedModule.TensorProduct.Derived.functor B).obj M).map b ≫
        DifferentialGradedModule.TensorProduct.Derived.mapOver φ a g' := by
  have hr := ((DifferentialGradedModule.TensorProduct.Derived.restrictNatTrans φ).app M').naturality b'
  change ((DifferentialGradedModule.TensorProduct.Derived.functor B).obj
      ((CochainDGAlgebra.Hom.Derived.restriction φ).obj M')).map
        ((CochainDGAlgebra.Hom.Derived.restriction φ.opposite).map b') ≫
      DifferentialGradedModule.TensorProduct.Derived.restrictMap φ M' N₂' =
    DifferentialGradedModule.TensorProduct.Derived.restrictMap φ M' N' ≫
      ((DifferentialGradedModule.TensorProduct.Derived.functor C).obj M').map b' at hr
  unfold DifferentialGradedModule.TensorProduct.Derived.mapOver
  simp only [Category.assoc]
  rw [← hr, ← Functor.map_comp_assoc, h, Functor.map_comp,
    Category.assoc, ← NatTrans.naturality_assoc]

variable {A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R)}
variable [∀ (n : ℕ) (i : ℤ), Small.{v} ((A.obj (op n)).X i)]
variable {N N' : LeftSystem.{u, x, w} A}

/-- The two represented tensor maps around an even stage compose to the corresponding tensor
tower transition. -/
theorem tensor_evenComp (z : Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (i : ℕ) :
    TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.evenToOdd i) ≫
        TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.oddToEven i) =
      (TensorProduct.Derived.RepresentedLeft.tower M N).transitionMap
        (z.reindex.monotone
          (Nat.mul_le_mul_left 2 (Nat.le_add_right i 1))) := by
  rw [TensorProduct.Derived.RepresentedLeft.mapLeftLE_comp, z.evenComp,
    TensorProduct.Derived.RepresentedLeft.mapLeftLE_transition,
    TensorProduct.Derived.RepresentedLeft.tower_transitionMap]

/-- The two represented tensor maps around an odd stage compose to the corresponding transition
of the other tensor tower. -/
theorem tensor_oddComp (z : Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (i : ℕ) :
    TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.oddToEven (i + 1)) ≫
        TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.evenToOdd i) =
      (TensorProduct.Derived.RepresentedLeft.tower M N').transitionMap
        (z.reindex.monotone
          (Nat.add_le_add_right
            (Nat.mul_le_mul_left 2 (Nat.le_add_right i 1)) 1)) := by
  rw [TensorProduct.Derived.RepresentedLeft.mapLeftLE_comp, z.oddComp,
    TensorProduct.Derived.RepresentedLeft.mapLeftLE_transition,
    TensorProduct.Derived.RepresentedLeft.tower_transitionMap]

/-- Stagewise relative derived tensor carries a derived interleaving of ordinary left module
systems to an interleaving of their represented tensor towers. -/
@[stacks 0GZI "relative derived tensor preserves represented left-system interleavings"]
noncomputable def tensor (z : Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A) :
    Pro.SequentialInterleaving
      (TensorProduct.Derived.RepresentedLeft.tower M N)
      (TensorProduct.Derived.RepresentedLeft.tower M N') :=
  (DifferentialGradedModule.InverseSystem.Derived.Left.Interleaving.tensor
      z.toGlobal M).transport
    (TensorProduct.Derived.RepresentedLeft.towerIso M N)
    (TensorProduct.Derived.RepresentedLeft.towerIso M N')

/-- The even-to-odd component of the canonical represented tensor interleaving is the
stagewise tensor of the source-shaped cross-index morphism. -/
@[simp]
theorem tensor_evenToOdd (z : Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (i : ℕ) :
    (tensor z M).evenToOdd i =
      TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.evenToOdd i) := by
  change
    ((DifferentialGradedModule.InverseSystem.Derived.Left.Interleaving.tensor
        z.toGlobal M).transport
      (TensorProduct.Derived.RepresentedLeft.towerIso M N)
      (TensorProduct.Derived.RepresentedLeft.towerIso M N')).evenToOdd i = _
  rw [CategoryTheory.Pro.SequentialInterleaving.transport_evenToOdd]
  change
    (TensorProduct.Derived.RepresentedLeft.towerIso M N).inv.app
        (op (z.reindex (2 * (i + 1)))) ≫
      TensorProduct.Derived.mapLeftLE M
        (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
          (z.evenToOdd i)) ≫
      (TensorProduct.Derived.RepresentedLeft.towerIso M N').hom.app
        (op (z.reindex (2 * i + 1))) =
      TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.evenToOdd i)
  rw [TensorProduct.Derived.RepresentedLeft.towerIso_inv_app,
    TensorProduct.Derived.RepresentedLeft.towerIso_hom_app]
  change
    (TensorProduct.Derived.RepresentedLeft.stageIso M N
        (z.reindex (2 * (i + 1)))).inv ≫
      DifferentialGradedModule.InverseSystem.TensorProduct.Derived.mapLeftLE M
        (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
          (z.evenToOdd i)) ≫
      (TensorProduct.Derived.RepresentedLeft.stageIso M N'
        (z.reindex (2 * i + 1))).hom =
      TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.evenToOdd i)
  let hij := DifferentialGradedModule.InverseSystem.Derived.Left.oddEvenLE z.reindex i
  have hcomp :
      DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
          (z.evenToOdd i) ≫
        (DifferentialGradedModule.InverseSystem.Derived.Left.restriction A hij).map
          ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
            (z.reindex (2 * i + 1))).hom.app N') =
      ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
        (z.reindex (2 * (i + 1)))).hom.app N) ≫ z.evenToOdd i := by
    dsimp [DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal]
    simp only [Functor.comp_obj, Category.assoc]
    rw [← (DifferentialGradedModule.InverseSystem.Derived.Left.restriction A hij).map_comp]
    erw [(DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
      (z.reindex (2 * i + 1))).inv_hom_id_app N']
    simp <;> rfl
  have hnat := represented_mapOver_left_naturality
    (A.transitionMap hij)
    ((DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison A hij).app M)
    (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
      (z.evenToOdd i))
    (z.evenToOdd i)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
      (z.reindex (2 * (i + 1)))).hom.app N)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
      (z.reindex (2 * i + 1))).hom.app N')
    hcomp
  have hnat' :
      DifferentialGradedModule.InverseSystem.TensorProduct.Derived.mapLeftLE M
          (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
            (z.evenToOdd i)) ≫
        (TensorProduct.Derived.RepresentedLeft.stageIso M N'
          (z.reindex (2 * i + 1))).hom =
      (TensorProduct.Derived.RepresentedLeft.stageIso M N
          (z.reindex (2 * (i + 1)))).hom ≫
        TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.evenToOdd i) := by
    simpa only [TensorProduct.Derived.RepresentedLeft.stageIso, Functor.mapIso,
      Iso.app_hom,
      DifferentialGradedModule.InverseSystem.TensorProduct.Derived.mapLeftLE,
      DifferentialGradedModule.InverseSystem.TensorProduct.Derived.RepresentedLeft.mapLeftLE]
      using hnat
  calc
    (TensorProduct.Derived.RepresentedLeft.stageIso M N
        (z.reindex (2 * (i + 1)))).inv ≫
        DifferentialGradedModule.InverseSystem.TensorProduct.Derived.mapLeftLE M
          (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
            (z.evenToOdd i)) ≫
        (TensorProduct.Derived.RepresentedLeft.stageIso M N'
          (z.reindex (2 * i + 1))).hom =
      (TensorProduct.Derived.RepresentedLeft.stageIso M N
        (z.reindex (2 * (i + 1)))).inv ≫
        ((TensorProduct.Derived.RepresentedLeft.stageIso M N
          (z.reindex (2 * (i + 1)))).hom ≫
          TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.evenToOdd i)) := by
      simpa only [Category.assoc] using
        congrArg (fun q ↦
          (TensorProduct.Derived.RepresentedLeft.stageIso M N
            (z.reindex (2 * (i + 1)))).inv ≫ q) hnat'
    _ = TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.evenToOdd i) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]


/-- The odd-to-even component of the canonical represented tensor interleaving is the
stagewise tensor of the source-shaped cross-index morphism. -/
@[simp]
theorem tensor_oddToEven (z : Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    (i : ℕ) :
    (tensor z M).oddToEven i =
      TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.oddToEven i) := by
  change
    ((DifferentialGradedModule.InverseSystem.Derived.Left.Interleaving.tensor
        z.toGlobal M).transport
      (TensorProduct.Derived.RepresentedLeft.towerIso M N)
      (TensorProduct.Derived.RepresentedLeft.towerIso M N')).oddToEven i = _
  rw [CategoryTheory.Pro.SequentialInterleaving.transport_oddToEven]
  change
    (TensorProduct.Derived.RepresentedLeft.towerIso M N').inv.app
        (op (z.reindex (2 * i + 1))) ≫
      TensorProduct.Derived.mapLeftLE M
        (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
          (z.oddToEven i)) ≫
      (TensorProduct.Derived.RepresentedLeft.towerIso M N).hom.app
        (op (z.reindex (2 * i))) =
      TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.oddToEven i)
  rw [TensorProduct.Derived.RepresentedLeft.towerIso_inv_app,
    TensorProduct.Derived.RepresentedLeft.towerIso_hom_app]
  change
    (TensorProduct.Derived.RepresentedLeft.stageIso M N'
        (z.reindex (2 * i + 1))).inv ≫
      DifferentialGradedModule.InverseSystem.TensorProduct.Derived.mapLeftLE M
        (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
          (z.oddToEven i)) ≫
      (TensorProduct.Derived.RepresentedLeft.stageIso M N
        (z.reindex (2 * i))).hom =
      TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.oddToEven i)
  let hij := DifferentialGradedModule.InverseSystem.Derived.Left.evenOddLE z.reindex i
  have hcomp :
      DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
          (z.oddToEven i) ≫
        (DifferentialGradedModule.InverseSystem.Derived.Left.restriction A hij).map
          ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
            (z.reindex (2 * i))).hom.app N) =
      ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
        (z.reindex (2 * i + 1))).hom.app N') ≫ z.oddToEven i := by
    dsimp [DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal]
    simp only [Functor.comp_obj, Category.assoc]
    rw [← (DifferentialGradedModule.InverseSystem.Derived.Left.restriction A hij).map_comp]
    erw [(DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
      (z.reindex (2 * i))).inv_hom_id_app N]
    simp <;> rfl
  have hnat := represented_mapOver_left_naturality
    (A.transitionMap hij)
    ((DifferentialGradedModule.InverseSystem.Derived.Restriction.comparison A hij).app M)
    (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
      (z.oddToEven i))
    (z.oddToEven i)
    ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
      (z.reindex (2 * i + 1))).hom.app N')
    ((DifferentialGradedModule.InverseSystem.Derived.Left.evalFactors A
      (z.reindex (2 * i))).hom.app N)
    hcomp
  have hnat' :
      DifferentialGradedModule.InverseSystem.TensorProduct.Derived.mapLeftLE M
          (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
            (z.oddToEven i)) ≫
        (TensorProduct.Derived.RepresentedLeft.stageIso M N
          (z.reindex (2 * i))).hom =
      (TensorProduct.Derived.RepresentedLeft.stageIso M N'
          (z.reindex (2 * i + 1))).hom ≫
        TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.oddToEven i) := by
    simpa only [TensorProduct.Derived.RepresentedLeft.stageIso, Functor.mapIso,
      Iso.app_hom,
      DifferentialGradedModule.InverseSystem.TensorProduct.Derived.mapLeftLE,
      DifferentialGradedModule.InverseSystem.TensorProduct.Derived.RepresentedLeft.mapLeftLE]
      using hnat
  calc
    (TensorProduct.Derived.RepresentedLeft.stageIso M N'
        (z.reindex (2 * i + 1))).inv ≫
        DifferentialGradedModule.InverseSystem.TensorProduct.Derived.mapLeftLE M
          (DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver.toGlobal
            (z.oddToEven i)) ≫
        (TensorProduct.Derived.RepresentedLeft.stageIso M N
          (z.reindex (2 * i))).hom =
      (TensorProduct.Derived.RepresentedLeft.stageIso M N'
        (z.reindex (2 * i + 1))).inv ≫
        ((TensorProduct.Derived.RepresentedLeft.stageIso M N'
          (z.reindex (2 * i + 1))).hom ≫
          TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.oddToEven i)) := by
      simpa only [Category.assoc] using
        congrArg (fun q ↦
          (TensorProduct.Derived.RepresentedLeft.stageIso M N'
            (z.reindex (2 * i + 1))).inv ≫ q) hnat'
    _ = TensorProduct.Derived.RepresentedLeft.mapLeftLE M (z.oddToEven i) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]


/-- The represented tensor-tower morphism induced by an ordinary left-system interleaving has
a representative inverse. -/
@[stacks 0GZI "represented relative derived tensor interleavings induce pro-isomorphisms"]
theorem tensor_hasRepresentativeInverse (z : Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A) :
    (tensor z M).hom.HasRepresentativeInverse := by
  exact CategoryTheory.Pro.SequentialInterleaving.hom_hasRepresentativeInverse (tensor z M)

/-- Lemma 24.35.2 (Stacks 0GZI): chosen derived limits of represented relative derived tensor
towers are noncanonically isomorphic. -/
@[stacks 0GZI "noncanonical isomorphism of represented relative derived tensor limits"]
theorem nonemptyIso_tensorDerivedLimit (z : Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {K K' : DerivedCategory (ModuleCat.{max v w} R)}
    (hK : IsDerivedLimit (TensorProduct.Derived.RepresentedLeft.tower M N) K)
    (hK' : IsDerivedLimit (TensorProduct.Derived.RepresentedLeft.tower M N') K') :
    Nonempty (K ≅ K') := by
  exact CategoryTheory.IsDerivedLimit.nonemptyIso_of_hasRepresentativeInverse hK hK'
    (tensor z M).hom (tensor_hasRepresentativeInverse z M)

/-- Lemma 24.35.2 (Stacks 0GZI): chosen derived limits of the represented relative derived
tensor towers are noncanonically isomorphic. -/
@[stacks 0GZI "derived limits of represented interleaved tensor towers"]
theorem existsIso_tensorDerivedLimit (z : Interleaving A N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {K K' : DerivedCategory (ModuleCat.{max v w} R)}
    (hK : IsDerivedLimit (TensorProduct.Derived.RepresentedLeft.tower M N) K)
    (hK' : IsDerivedLimit (TensorProduct.Derived.RepresentedLeft.tower M N') K') :
    ∃ f : K ⟶ K', IsIso f := by
  exact CategoryTheory.IsDerivedLimit.existsIso_of_hasRepresentativeInverse hK hK'
    (tensor z M).hom (tensor_hasRepresentativeInverse z M)

end DifferentialGradedModule.InverseSystem.LeftSystem.Derived.Interleaving

namespace DifferentialGradedModule.InverseSystem.LeftSystem.Derived.AreProIsomorphic

variable {R : Type u} [CommRing R]
variable {A : SequentialInverseSystem (CochainDGAlgebra.{u, x} R)}
variable [∀ (n : ℕ) (i : ℤ), Small.{v} ((A.obj (op n)).X i)]
variable {N N' : LeftSystem.{u, x, w} A}

/-- Lemma 24.35.2 (Stacks 0GZI): derived pro-isomorphic ordinary left module systems have
noncanonically isomorphic chosen derived limits after stagewise relative derived tensor. -/
@[stacks 0GZI "derived-limit invariance for derived pro-isomorphic left systems"]
theorem nonemptyIso_tensorDerivedLimit (h : AreProIsomorphic N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {K K' : DerivedCategory (ModuleCat.{max v w} R)}
    (hK : IsDerivedLimit (TensorProduct.Derived.RepresentedLeft.tower M N) K)
    (hK' : IsDerivedLimit (TensorProduct.Derived.RepresentedLeft.tower M N') K') :
    Nonempty (K ≅ K') := by
  rcases h with ⟨z⟩
  exact DifferentialGradedModule.InverseSystem.LeftSystem.Derived.Interleaving.nonemptyIso_tensorDerivedLimit
    z M hK hK'

/-- Lemma 24.35.2 (Stacks 0GZI): derived pro-isomorphic ordinary left module systems have
noncanonically isomorphic chosen derived limits after stagewise relative derived tensor. -/
@[stacks 0GZI "derived-limit invariance for derived pro-isomorphic left systems"]
theorem existsIso_tensorDerivedLimit (h : AreProIsomorphic N N')
    (M : DifferentialGradedModule.InverseSystem.Derived.Category.{u, x, v} A)
    {K K' : DerivedCategory (ModuleCat.{max v w} R)}
    (hK : IsDerivedLimit (TensorProduct.Derived.RepresentedLeft.tower M N) K)
    (hK' : IsDerivedLimit (TensorProduct.Derived.RepresentedLeft.tower M N') K') :
    ∃ f : K ⟶ K', IsIso f := by
  rcases h with ⟨z⟩
  exact DifferentialGradedModule.InverseSystem.LeftSystem.Derived.Interleaving.existsIso_tensorDerivedLimit
    z M hK hK'

end DifferentialGradedModule.InverseSystem.LeftSystem.Derived.AreProIsomorphic
