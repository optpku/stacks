module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Complex.KFlat.FlatCover
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Existence
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
public import ReasLib.CategoryTheory.Monoidal.Flat.Zero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck

/-!
# Explicit bounded-above flat replacements

The cover at every kernel-pullback stage is the sheafification of the free
presheaf on local sections. Coefficients remain in their original universe.
Flatness always refers to the displayed canonical coefficient-change tensor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped ZeroObject

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.BoundedAboveFlatReplacement

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v w z} RingCat.{max u v w z})]
variable [HasSheafify J AddCommGrpCat.{max u v w z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w z}]
variable (O : Sheaf J CommRingCat.{w})

local instance canonicalTensor :
    MonoidalCategory (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) :=
  Tensor.CoefficientChange.monoidalCategory.{u, v, w, max u v z} O

/-- The specified cover used at each step, including pullbacks of kernels. -/
def covers (M : ringedSiteModuleCategory.{u, v, max u v w z, w} J O) :
    CochainComplex.Minus.TermsIn.Construction.Cover flatObjects M where
  obj := ExplicitFlatCover.source O M
  π := ExplicitFlatCover.map O M
  mem := ExplicitFlatCover.source_isFlat O M
  epi := ExplicitFlatCover.epi_map O M

/-- The actual descending recursion, with the category's zero object above `a`. -/
def complex (a : ℤ)
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) ℤ) :=
  CochainComplex.Minus.TermsIn.Construction.complex flatObjects (covers O)
    0 (isZero_zero _) a K

/-- The augmentation of the actual descending recursion. -/
def comparison (a : ℤ)
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) ℤ)
    (hK : K.IsStrictlyLE a) : complex O a K ⟶ K :=
  CochainComplex.Minus.TermsIn.Construction.comparison flatObjects (covers O)
    0 (isZero_zero _) a K hK

instance complex_strictlyLE (a : ℤ)
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) ℤ) :
    (complex O a K).IsStrictlyLE a :=
  CochainComplex.Minus.TermsIn.Construction.complex_strictlyLE _ _ _ _ _ _

theorem comparison_quasiIso (a : ℤ)
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) ℤ)
    (hK : K.IsStrictlyLE a) : QuasiIso (comparison O a K hK) :=
  CochainComplex.Minus.TermsIn.Construction.comparison_quasiIso _ _ _ _ _ _ _

theorem comparison_epi_f (a : ℤ)
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) ℤ)
    (hK : K.IsStrictlyLE a) (n : ℤ) : Epi ((comparison O a K hK).f n) :=
  CochainComplex.Minus.TermsIn.Construction.comparison_epi_f _ _ _ _ _ _ _ _

/-- Additivity of the canonical transported tensor follows from its faithful
additive monoidal coefficient equivalence. -/
theorem canonicalTensor_preadditive :
    MonoidalPreadditive (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) := by
  let O' := CoefficientLift.commRing.{u, v, w, max u v z} O
  letI : MonoidalCategory (SheafOfModules.{max u v w z}
      (CoefficientLift.ring.{u, v, w, max u v z} (ringSheaf.{u, v, w} J O))) :=
    moduleMonoidalCategory O'
  letI : MonoidalPreadditive (SheafOfModules.{max u v w z}
      (CoefficientLift.ring.{u, v, w, max u v z} (ringSheaf.{u, v, w} J O))) :=
    SheafOfModules.RingedSite.monoidalPreadditive (O := O')
  let E := CoefficientLift.equivalence.{u, v, w, max u v z} (ringSheaf.{u, v, w} J O)
  letI : E.functor.Monoidal :=
    (inferInstance : (Monoidal.equivalenceTransported E.symm).inverse.Monoidal)
  exact monoidalPreadditive_of_faithful E.functor

local instance : MonoidalPreadditive
    (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) :=
  canonicalTensor_preadditive O

/-- All terms are flat for the canonical tensor, including the zero tail. -/
theorem complex_termwiseFlat (a : ℤ)
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) ℤ) :
    HomologicalComplex.IsTermwiseFlat (complex O a K) :=
  CochainComplex.Minus.TermsIn.Construction.term_mem _ _ _ _
    (zero_isFlat) a K

/-- The output is bounded above with the same explicit bound as the input. -/
theorem complex_boundedAbove (a : ℤ)
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) ℤ) :
    CochainComplex.minus _ (complex O a K) := ⟨a, inferInstance⟩

/-- The constructed bounded-above flat complex is K-flat for its canonical tensor. -/
theorem complex_isKFlat (a : ℤ)
    (K : CochainComplex (ringedSiteModuleCategory.{u, v, max u v w z, w} J O) ℤ) :
    (complex O a K).IsKFlat :=
  HomologicalComplex.IsTermwiseFlat.isKFlat_of_boundedAbove
    (complex_termwiseFlat O a K) (complex_boundedAbove O a K)

end SheafOfModules.RingedSite.BoundedAboveFlatReplacement
