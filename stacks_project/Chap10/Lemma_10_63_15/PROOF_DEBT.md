# API rationale: Lemma 10.63.15

The chapter file is a tagged recall of the reusable predicate and set APIs in
`ReasLib.RingTheory.Ideal.AssociatedPrime.Localization`.

- Clause `(1)` recalls the unconditional forward membership theorem.
- Clause `(2)` recalls the fine-grained descent theorem, so finite generation is required only in
  that direction.
- The untagged `#check` records the symmetric iff available to downstream rewriting.

The former root declarations duplicated predicate and set forms and encoded `AtPrime` in long
names.  Owner namespaces now supply that context, and the chapter carries no proof debt.
