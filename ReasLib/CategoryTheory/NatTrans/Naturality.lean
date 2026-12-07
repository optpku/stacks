module

public import Mathlib.CategoryTheory.NatTrans
public import Mathlib.CategoryTheory.Functor.Category

namespace CategoryTheory.NatTrans

/--
Compatibility alias for the canonical `NatTrans.naturality` field.

Use `c.naturality f` in new code; this name is retained for existing Stacks
facades and will eventually be removed.
-/
@[deprecated (since := "2026-11-18")] public alias naturality_square := NatTrans.naturality

end CategoryTheory.NatTrans
