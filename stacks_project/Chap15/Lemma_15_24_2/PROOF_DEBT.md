# Lemma 15.24.2 API rationale

This file is a tagged recall of finite generation of content ideals and has no independent proof
units.

## API design reasons

| Checked interface | Reason for exposing it |
| --- | --- |
| `IsContentIdeal.fg hI` | Preserves the source's flat-module specialization and demonstrates the theorem's direct method-style use on a supplied content-ideal proof. |
| `IsContentIdeal.fg` | Records the stronger owner boundary: leastness plus a finite membership expression suffices, so flatness is not a public assumption. |

No finite generating set is selected as data; the result is the standard Prop-valued `Ideal.FG`.
