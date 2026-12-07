# Lemma 15.49.1 integration

The chapter directly recalls the generic map-level owner and its complete-local specialization. It
has no local proof debt and neither theorem selects persistent derivation data.

| Recalled API | Design reason |
|---|---|
| `RingHom.exists_derivationExtension_of_completeLocal` | The complete-local specialization retains the source assumptions and removes repeated maximal-ideal and adic-completeness setup from consumers. |
| `RingHom.exists_derivationExtension` | The map-level theorem is the reusable root because it needs only the relevant adic completeness and formal smoothness conditions, rather than complete-local structure. |
