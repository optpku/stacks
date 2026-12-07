# API Rationale: Lemma 15.115.2

| Recalled API | Design reason |
|---|---|
| `DVR.UniformizerRoot.polynomial` | The defining polynomial is named data so the root extension and its integral model share one canonical equation. |
| `DVR.UniformizerRoot.RootRing` | The integral root ring is an explicit quotient model, allowing ring-theoretic properties to be stated before passing to fractions. |
| `DVR.UniformizerRoot.fractionPolynomial` | The fraction-field polynomial is separated from the integral polynomial to make scalar extension explicit. |
| `DVR.UniformizerRoot.RootExtension` | The field extension receives a named carrier so degree and ramification theorems use a stable type rather than repeated quotient expressions. |
| `DVR.UniformizerRoot.root` | The distinguished root is canonical quotient data and is exposed for generation and power formulas. |
| `DVR.UniformizerRoot.root_pow` | The power equation is the computational rule connecting the distinguished root with the original uniformizer. |
| `DVR.UniformizerRoot.finrank_eq` | The extension degree is stated independently of the later integral-closure and ramification results. |
| `DVR.UniformizerRoot.rootRing_isIntegralClosure` | Identifying the quotient ring with the integral closure lets generic normalization APIs apply to the explicit model. |
| `DVR.UniformizerRoot.rootRing_isDVR` | The DVR instance is packaged for the explicit root ring so valuation and ramification APIs require no local reconstruction. |
| `DVR.UniformizerRoot.ramificationIndex_eq` | The ramification index is computed directly from the root exponent, exposing the key numerical invariant. |
| `DVR.UniformizerRoot.isTotallyRamified` | Total ramification is a structural theorem separate from its numerical index formula. |
| `DVR.UniformizerRoot.isTamelyRamified` | Tameness is supplied under the prime-to-residue-characteristic condition rather than baked into the root construction. |
| `DVR.UniformizerRoot.exists_eq_adjoin_root_pow` | The intermediate-field classification states existence of a power-generated presentation without selecting canonical generators where none exist. |

The owner keeps the explicit polynomial, quotient rings, root, and field extension as one coherent
data model.  Degree, normalization, DVR structure, ramification, and intermediate-field results are
separate propositions so callers impose only the hypotheses they need.
