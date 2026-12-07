# Prime-spectrum surjectivity proof debt

All declarations in `Surjective.lean` are proposition-valued statement-stage placeholders.
No spectrum point, ideal, or base-change datum is selected by this leaf.

Reuse assessment: `thin_bridge` over Mathlib's `mem_range_comap_iff` and ideal radical API;
the pairwise criteria and TFAE are a new reusable bundle, while the tensor base-change clause
is `reuse_existing` from `Spectrum.BaseChange`.

| API | Proof obligation |
| --- | --- |
| `PrimeSpectrum.comap_surjective_iff_prime_contraction` | Use `PrimeSpectrum.mem_range_comap_iff` pointwise. |
| `PrimeSpectrum.prime_contraction_iff_radicalIdeal_contraction` (source clauses (4) ↔ (3)) | Apply the prime intersection description of a radical ideal; the reverse direction specializes to `p.asIdeal` and `p.isPrime.isRadical`. |
| `PrimeSpectrum.radical_map_comap_iff_prime_contraction` (source clauses (2) ↔ (4)) | Commute `Ideal.comap` with `radical`, reduce to the radical-ideal bridge, and use `Ideal.map_radical_le` for the bookkeeping step. |
| `PrimeSpectrum.comap_surjective_tfae` | Assemble the three pairwise bridges above into the source's four-condition TFAE. |

## API design reasons

- The owner is parametrized by an arbitrary `f : R →+* S`: the four criteria use only
  `Ideal.map`, `Ideal.comap`, radicals, and `PrimeSpectrum.comap`, so an `Algebra R S`
  parameter would unnecessarily narrow reuse.  The chapter facade specializes to
  `algebraMap R S` by context.
- The owner retains `[CommRing R] [CommRing S]`, the minimal stable layer of Mathlib's
  `PrimeSpectrum.mem_range_comap_iff` bridge used here and the layer of the source statement.
  A speculative semiring generalization is not imposed without the corresponding canonical
  pointwise range theorem.
- The TFAE is retained for source recall, but each adjacent mathematical view has a
  named theorem so downstream users need not manipulate list indices or `TFAE.out`.
- `PrimeSpectrum` owns the spectral-to-ideal bridge; no root-level `specComap_*` alias
  or duplicate ideal data owner is introduced.  Radical bookkeeping remains a proof
  concern behind the pairwise statements.
- Tensor-product stability is intentionally not repeated here.  It already belongs to
  `PrimeSpectrum.comap_surjective_baseChange` in `Spectrum.BaseChange`, which keeps the
  leaf dependency direction acyclic and gives callers one canonical base-change API.
