# Proof Debt: Pseudo-coherence under derived tensor product

## API design reasons

| Owner API | Design reason |
|---|---|
| `DerivedCategory.IsMPseudoCoherent.tensor` | States the sharp visible cutoff `max (m+a) (n+b)` from the two pseudo-coherence and `IsLE` bounds. |
| `DerivedCategory.IsPseudoCoherent.tensor` | Exposes closure of the all-cutoff property without forcing consumers to choose upper bounds. |

Both factors, cutoff bounds, and pseudo-coherence proofs are explicit theorem inputs. The ambient
commutative ring supplies the canonical derived tensor owner. Both theorem bodies are exactly
`:= sorry`, and both targets are propositions.
