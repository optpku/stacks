# API rationale: Lemma 10.23.2

* `Module.subsingleton_of_localizationSpan` is the reusable zero-module owner.  It is generalized
  from a finite `Finset R` to an arbitrary `Set R`, because zero detection does not use finiteness.
* `Module.FinitePresentation.of_localizationSpan` is already present in Mathlib.  The former
  chapter proof duplicated its finite-cover/kernel argument and introduced several local
  finite/localization instances, so the source now recalls the canonical theorem instead.
* `CategoryTheory.ShortComplex.ShortExact.of_localizationSpan` packages Mathlib's separate
  exactness, injectivity, and surjectivity descent theorems at the natural ModuleCat layer.  It too
  accepts an arbitrary set-indexed cover.
* The three old root names retain the precise finite-cover textbook statements as deprecated
  bridges, so existing Chap15 consumers continue to elaborate while new code imports ReasLib.

All proof bodies are intentionally deferred in the statement stage.  No concrete maps or
localization data are hidden behind `sorry`; the only new declarations are propositions.
