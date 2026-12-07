# Example 15.62.2 integration

This facade recalls the change-of-rings Tor spectral-sequence owner and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `ChangeOfRings.existsChangeOfRings` | The source theorem remains proposition-valued existence because the spectral-sequence witness and filtration are not canonical data. |
| `ChangeOfRings.IsChangeOfRings` | A reusable contract packages the page and convergence obligations without exposing the filtered-complex implementation. |
| `ChangeOfRings.IsChangeOfRings.pageTwoIso` | The page-two identification is a named projection so calculations do not unfold the aggregate contract. |
| `ChangeOfRings.IsChangeOfRings.converges` | Convergence is independently accessible because many consumers need the abutment result without rewriting the page. |
| `ChangeOfRings.pageTwo` | The page object preserves its natural `S`-module structure rather than presenting only an underlying abelian group. |
| `ChangeOfRings.abutment` | The abutment likewise retains the `S`-module structure on `Tor^R(M,N)`, matching the change-of-rings action. |
