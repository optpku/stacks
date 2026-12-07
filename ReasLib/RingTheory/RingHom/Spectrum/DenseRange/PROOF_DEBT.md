# Dense prime-spectrum range proof debt

All declarations in `DenseRange.lean` are proposition-valued statement-stage placeholders.  No
prime ideal, spectrum point, or preimage witness is selected by this leaf.

Reuse assessment: `thin_bridge`: the kernel and minimal-prime criteria are `reuse_existing`
Mathlib declarations; this leaf adds the intrinsic minimal-point bridge and the domain-facing
pairwise/TFAE organization.

| API | Proof obligation |
| --- | --- |
| `PrimeSpectrum.denseRange_comap_iff_minimalPoints` | Translate `IsMin p` with `PrimeSpectrum.isMin_iff` and reuse `denseRange_comap_iff_minimalPrimes`. |
| `PrimeSpectrum.denseRange_comap_tfae` | Assemble the new minimal-point bridge with Mathlib's `denseRange_comap_iff_ker_le_nilRadical`. |
| `PrimeSpectrum.denseRange_comap_iff_injective` | In a domain, rewrite `nilradical R = ⊥` and use `RingHom.injective_iff_ker_eq_bot`. |
| `PrimeSpectrum.denseRange_comap_iff_genericPoint_mem_range` | Use the uniqueness of the minimal point `(⊥ : PrimeSpectrum R)`. |
| `PrimeSpectrum.denseRange_comap_tfae_of_domain` | Assemble the two domain pairwise bridges. |

## API design reasons

- The owner takes an arbitrary ring homomorphism.  The spectral map, its kernel, and the range
  criterion do not require an `Algebra` wrapper.
- The core dense-range TFAE uses Mathlib's minimal `[CommSemiring R] [CommSemiring S]` layer.  The
  domain specialization retains `CommRing`, matching the source and the kernel/injectivity API
  without speculative semiring generalization.
- Existing Mathlib kernel and minimal-prime theorems are reused rather than wrapped.  The only new
  bridge translates minimal prime ideals to intrinsic minimal points, which is independently
  useful in topology and scheme arguments.
- Pairwise `_iff` theorems are public alongside each TFAE.  This keeps ordinary downstream proofs
  independent of list positions while preserving the textbook's symmetric presentation.
- `PrimeSpectrum` is the mathematical owner, so the leaf names stay short and no root-level
  `ringHom_*` aliases survive.
