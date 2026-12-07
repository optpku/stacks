# Eventually quasi-polynomial debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `EventuallyQuasiPolynomial` | `promote` | The residue-class notion is independent of graded rings and is useful for quasi-polynomial and Veronese arguments throughout the project. |
| `IsNumericalPolynomial.eventuallyQuasiPolynomial` | `promote` | Period `1` is the canonical bridge and avoids repeated local constructions. |
| `EventuallyQuasiPolynomial.ofResidueSlices` | `promote` | It is the minimal assembly API for downstream residue-class proofs. |
| Veronese-specific projection lemmas | `keep_source` | They depend on a chosen graded algebra and belong in the chapter/source layer until a generic owner is identified. |

## API design reasons

- The predicate is parameterized only by an additive group and an integer-indexed function; no graded
  ring or module assumptions leak into the shared layer.
- `ℕ+` records positivity in the period itself, so users do not carry a separate nonzero proof.
- Eventual equality is retained rather than replaced by pointwise equality, matching the existing
  `IsNumericalPolynomial` owner and the asymptotic meaning of the source statement.

## Deferred obligations

The predicate is concrete.  The period-one and residue-slice proposition proofs are deferred in the
statement stage; no period or residue data is hidden behind `sorry`.
