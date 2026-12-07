# Locally nilpotent henselian pairs: API design and proof debt

## API design reason

`Ideal.IsLocallyNilpotent.henselianRing` is a method on the proof that the selected ideal is
locally nilpotent. This keeps the weakest assumptions (`CommRing` only), avoids a global instance
whose prerequisite cannot be inferred, and lets callers install the resulting `HenselianRing`
locally only when later APIs require typeclass syntax.

## Exact proof-unit manifest

1. `Ideal.IsLocallyNilpotent.henselianRing` --
   `ReasLib/RingTheory/Henselian/LocallyNilpotent.lean` -- body exactly `:= sorry`.
