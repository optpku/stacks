module

public import ReasLib.Algebra.Category.ModuleCat.Tor.Balance

@[expose] public section

noncomputable section
universe u

/-! Compatibility facade for the ReasLib owner of Stacks 00M1. -/

abbrev rowComplexFunctor {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowComplexFunctor R _

abbrev rowComplex {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowComplex R _

abbrev rowCokernelObject {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelObject R _

abbrev rowAugmentation {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowAugmentation R _

abbrev rowCokernelDifferential {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelDifferential R _

abbrev cokernelπ_rowCokernelDifferential {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.cokernelπ_rowCokernelDifferential R _

abbrev rowCokernelDifferential_sq {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelDifferential_sq R _

abbrev rowCokernelComplex {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelComplex R _

abbrev RowsResolve {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.RowsResolve R _

abbrev ColumnsResolve {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.ColumnsResolve R _

@[simp] theorem columnsResolve_iff {R : Type u} [Ring R]
    (A : HomologicalComplex₂ (ModuleCat R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :
    ColumnsResolve A ↔ RowsResolve A.flip :=
  ModuleCat.TorBalance.columnsResolve_iff A

abbrev columnCokernelObject {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.columnCokernelObject R _

abbrev columnCokernelDifferential {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.columnCokernelDifferential R _

abbrev columnCokernelComplex {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.columnCokernelComplex R _

abbrev rowCokernelMapComponent {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelMapComponent R _

abbrev cokernelπ_rowCokernelMapComponent {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.cokernelπ_rowCokernelMapComponent R _

abbrev rowCokernelMapComponent_comm {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelMapComponent_comm R _

abbrev rowCokernelMapComponent_comm_chain {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelMapComponent_comm_chain R _

abbrev rowCokernelMap {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelMap R _

abbrev columnCokernelMap {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.columnCokernelMap R _

abbrev totalToRowCokernelComponent {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.totalToRowCokernelComponent R _

abbrev totalToRowCokernel_comm {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.totalToRowCokernel_comm R _

abbrev totalToRowCokernel {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.totalToRowCokernel R _

abbrev rowCokernelProjection_refinement {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowCokernelProjection_refinement R _

abbrev rowZeroBoundary_refinement {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowZeroBoundary_refinement R _

abbrev rowPositiveBoundary_refinement {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.rowPositiveBoundary_refinement R _

