# Proof Debt: Principal Basic Opens

This leaf owns a proposition, not mathematical data.  Its deferred proof does
not hide a carrier, map, choice, or instance.

| API decision | Reason |
|---|---|
| Namespace `PrimeSpectrum` | Both `basicOpen` and `zeroLocus` are canonical prime-spectrum operations; the theorem should be found beside those operations rather than under a chapter namespace. |
| Name `iUnion_basicOpen_eq_compl_zeroLocus_range` | The name exposes the two sides and the family packaging without chapter notation.  It also follows Mathlib's `iUnion_*_eq_*` naming pattern. |
| Assumption `[CommSemiring R]` | Prime ideals, `basicOpen`, and `zeroLocus` already have this ambient generality; subtraction and additive inverses play no role. |
| Index `{ι : Sort v}` | The proof uses only an indexed union and `Set.range`; it neither enumerates indices nor forms data indexed by a `Type`. |
| Set-level equality | This is the common interface needed both by open-subset calculations and by bundled-open extensionality, without choosing one downstream packaging. |
| Tag `00E0` | The reusable owner retains traceability to the Stacks lemma from which the identity was extracted. |

The same design applies to the two companion theorems:

| Declaration | API reason |
|---|---|
| `PrimeSpectrum.exists_basicOpen_disjoint_zeroLocus_of_not_mem` | The source's ideal is generalized to its actual input, an arbitrary defining subset `T : Set R`.  No ideal operations occur in the conclusion, so forcing an `Ideal` would prevent reuse for generators, ranges, and images. |
| `PrimeSpectrum.basicOpen_eq_top_iff` | The symmetric criterion is the stable reusable API.  The source's one-way implication remains a compatibility bridge, while downstream arguments may use either direction without reproving it. |
| `PrimeSpectrum.isClosed_compactOpen_of_basicOpen` | Promote the basis-extension step that was private to Lemma 10.26.5.  The owner takes one compact open `U`, rather than returning a nested `∀ U` function, so it composes directly with Mathlib's `SpectralSpace.t2Space_iff_forall_isOpen_isCompact_isClosed`.  Keeping it in `PrimeSpectrum` records that principal basic opens, not arbitrary spectral bases, are the input. |

All companions require only `[CommSemiring R]`: their statements use prime
ideals, zero loci, principal basic opens, units, and the compact-open basis,
but no subtraction.

## Proof-unit manifest

Every entry below currently has proof body exactly `:= sorry`.

| Declaration | File |
|---|---|
| `PrimeSpectrum.exists_basicOpen_disjoint_zeroLocus_of_not_mem` | `ReasLib/RingTheory/Spectrum/Prime/BasicOpen.lean` |
| `PrimeSpectrum.iUnion_basicOpen_eq_compl_zeroLocus_range` | `ReasLib/RingTheory/Spectrum/Prime/BasicOpen.lean` |
| `PrimeSpectrum.basicOpen_eq_top_iff` | `ReasLib/RingTheory/Spectrum/Prime/BasicOpen.lean` |
| `PrimeSpectrum.isClosed_compactOpen_of_basicOpen` | `ReasLib/RingTheory/Spectrum/Prime/BasicOpen.lean` |
| `exists_D_disjoint_zeroLocus_of_not_mem` | `stacks_project/Chap10/Lemma_10_17_2.lean` |
| `iUnion_D_eq_compl_zeroLocus_range` | `stacks_project/Chap10/Lemma_10_17_2.lean` |
| `isUnit_of_D_eq_top` | `stacks_project/Chap10/Lemma_10_17_2.lean` |

## Deferred proof

Prove `PrimeSpectrum.iUnion_basicOpen_eq_compl_zeroLocus_range` pointwise.
Membership in `basicOpen (f i)` means `f i` is not in the prime ideal, while
membership in `zeroLocus (Set.range f)` means every value of `f` is in it.
Equivalently, rewrite with `basicOpen_eq_zeroLocus_compl`, combine the family
using `zeroLocus_iUnion`, and identify the union of singleton ranges with
`Set.range f`.

For `PrimeSpectrum.exists_basicOpen_disjoint_zeroLocus_of_not_mem`, unpack
`p ∉ zeroLocus T` as `¬ T ⊆ p.asIdeal`, choose `f ∈ T` outside the prime, and
use the same membership contradiction for every point of
`basicOpen f ∩ zeroLocus T`.

For `PrimeSpectrum.basicOpen_eq_top_iff`, specialize
`iSup_basicOpen_eq_top_iff` to the singleton family (or use the span-singleton
criterion) in the forward direction; the reverse direction follows because a
proper prime ideal contains no unit.

For `PrimeSpectrum.isClosed_compactOpen_of_basicOpen`, use
`PrimeSpectrum.isCompact_isOpen_iff` to express `U` as a finite union of
principal basic opens, then apply `isClosed_biUnion_finset` to `hbasic`.
