# Example 15.64.5 integration

This chapter file recalls the Dedekind-domain Kunneth consequences for tag `0H80`.

## API design reasons

| Recalled API | Design reason |
|---|---|
| `Kunneth.torIsZeroAboveOne` | Supplies the precise higher-Tor vanishing input. |
| `Kunneth.degeneratesAtTwo` | Records page-two degeneration for an explicitly supplied Kunneth spectral sequence. |
| `Kunneth.existsShortExactSequence` | Packages the two edge maps and exactness coherently under existential quantifiers. |

The chapter facade has no proof unit. Vanishing, degeneration, and existential exact-sequence
debt belong to the ReasLib Dedekind Kunneth owner.
