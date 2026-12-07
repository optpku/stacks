module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.AlgebraStalk.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.AlgebraStalk.Symmetric
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.AlgebraStalk.Exterior

/-!
# Algebra presheaves and stalks

This file reexports the canonical comparisons from stalks of sectionwise tensor, symmetric,
and exterior algebras to the corresponding algebra of the stalk module. All constructions are
owned at the module-presheaf layer and are independent of sheafification and ringed spaces.

The common base-ring and additive-stalk comparisons are in `AlgebraStalk.Tensor`.
The three algebra-stalk comparison namespaces are available through this entry point.
-/
