module

public import ReasLib.Algebra.Category.ModuleCat.Tor.Balance
public import stacks_project.Chap10.Lemma_10_75_3_Support.RowBoundary

@[expose] public section

noncomputable section
universe u

/-! Compatibility facade for the ReasLib owner of Stacks 00M1. -/

abbrev totalToColumnCokernelComponent {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.totalToColumnCokernelComponent R _

abbrev totalToColumnCokernel_comm {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.totalToColumnCokernel_comm R _

abbrev totalToColumnCokernel {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.totalToColumnCokernel R _

abbrev totalToColumnCokernel_eq_flip {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.totalToColumnCokernel_eq_flip R _

abbrev totalToColumnCokernel_quasiIso {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.totalToColumnCokernel_quasiIso R _

@[stacks 00M1 "(1)"]
abbrev resolved_double_complex_homology_comparison {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.resolved_double_complex_homology_comparison R _

@[stacks 00M1 "(2)"]
abbrev resolved_double_complex_homology_comparison_naturality {R : Type u} [Ring R] :=
  @ModuleCat.TorBalance.resolved_double_complex_homology_comparison_naturality R _

