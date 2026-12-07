# API Rationale: 15.91.9.2

| Recalled API | Design reason |
|---|---|
| `beauvilleLaszloModuleCechSequence (principalAdicCompletion f) M f` | The completion clause is a direct specialization of the generic module Cech sequence, so a new completion-specific data definition would duplicate the owner and its equations. |

The checked type fixes `ShortComplex (ModuleCat R)` to make the categorical target visible while
letting the canonical principal-adic completion algebra supply all scalar structure. There is no
local proof or data debt.
