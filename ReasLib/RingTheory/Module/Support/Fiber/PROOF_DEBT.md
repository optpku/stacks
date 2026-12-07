# API rationale: residue-field fiber support

| API | Design reason |
| --- | --- |
| `Module.mem_support_iff_nontrivial_fiber` | The positive form is useful for detecting support points and gives a short, canonical name for Mathlib's tensor-product criterion. |
| `Module.notMem_support_iff_subsingleton_fiber` | The negative form matches the local-surjectivity argument: a finite cokernel is zero at a prime exactly when its residue fiber is subsingleton. |
| `Ideal.Fiber` | Use Mathlib's `κ(p) ⊗[R] M` carrier rather than a chapter-local tensor alias; this keeps scalar structures and later base-change APIs canonical. |
| `LocalizedModule.AtPrime.subsingleton_iff_residueFiber` | Supplies the ideal-level bridge for callers already parameterized by a prime ideal; it avoids rebuilding a `PrimeSpectrum` wrapper or local instances. |
| `LocalizedModule.AtPrime.subsingleton_iff_fiber` | Supplies the bundled-prime specialization used by geometric support arguments, with `Ideal.Fiber` as the canonical target carrier. |

The two theorem bodies are statement-stage proof debt.  The owner has no chapter imports and is
safe to import from later chapters and from other ReasLib leaves.

## Proof-unit manifest

All theorem bodies are exactly `:= sorry`:

| Declaration | File |
|---|---|
| `Module.mem_support_iff_nontrivial_fiber` | `ReasLib/RingTheory/Module/Support/Fiber.lean` |
| `Module.notMem_support_iff_subsingleton_fiber` | `ReasLib/RingTheory/Module/Support/Fiber.lean` |
| `LocalizedModule.AtPrime.subsingleton_iff_residueFiber` | `ReasLib/RingTheory/Module/Support/Fiber.lean` |
| `LocalizedModule.AtPrime.subsingleton_iff_fiber` | `ReasLib/RingTheory/Module/Support/Fiber.lean` |
