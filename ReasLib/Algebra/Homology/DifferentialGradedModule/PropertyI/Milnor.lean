module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Abelian
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Limits.Product
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI
public import ReasLib.CategoryTheory.Filtration.SequentialInverse.Milnor

/-!
# Milnor product sequences for property I filtrations
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule.PropertyI.Filtration

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}
variable {I : DifferentialGradedModule.{u, v} A}

/-- Pin countable products to the concrete degreewise product fans.  The general DG limits
existence instances are not used to select the product data of this sequence. -/
local instance concreteCountableProducts :
    HasCountableProducts (DifferentialGradedModule.{u, v} A) where
  out J := (DifferentialGradedModule.instHasProducts A :
    HasProducts.{0} (DifferentialGradedModule.{u, v} A)) J

/-- The Milnor product short complex associated to a property I filtration. -/
abbrev milnorShortComplex (F : Filtration A I) :
    ShortComplex (DifferentialGradedModule.{u, v} A) :=
  SequentialInverseFiltration.Milnor.shortComplex
    (C := DifferentialGradedModule.{u, v} A) F.underlying

/-- The Milnor difference map of a property I filtration is admissibly epic: after forgetting the
differential, it is the image of a product-preserved Milnor difference map whose successor
transitions are split epimorphisms. -/
theorem milnorDifferenceMap_isAdmissibleEpi (F : Filtration A I) :
    DifferentialGradedModule.IsAdmissibleEpi F.milnorShortComplex.g :=
  SequentialInverseSystem.map_milnorDifferenceMap_isSplitEpi F.tower
    (DifferentialGradedModule.forgetToGraded A) F.admissible

/-- The Milnor product sequence of a property I filtration is short exact.  This is the generic
`SequentialInverseFiltration.Milnor.shortExact_of_map_isSplitEpi` applied to the faithful additive
functor forgetting only the differential: it preserves products, and condition (2) of property (I)
says that it sends every successor transition `I/F_{n+1}I ⟶ I/F_nI` to a split epimorphism. -/
theorem milnorShortComplex_shortExact (F : Filtration A I) :
    F.milnorShortComplex.ShortExact :=
  SequentialInverseFiltration.Milnor.shortExact_of_map_isSplitEpi F.underlying
    (DifferentialGradedModule.forgetToGraded A) F.admissible

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 22.21.1 (09KR): the Milnor product sequence associated to a property I filtration is
admissibly short exact.  Its ordinary short exactness is `milnorShortComplex_shortExact`, while
admissibility of the difference map is `milnorDifferenceMap_isAdmissibleEpi`. -/
@[stacks 09KR]
theorem milnorIsAdmissibleShortExact (F : Filtration A I) :
    DifferentialGradedModule.IsAdmissibleShortExact F.milnorShortComplex := by
  let G := DifferentialGradedModule.forgetToGraded A
  letI : PreservesFiniteLimits G :=
    { preservesFiniteLimits := fun J _ _ ↦
        DifferentialGradedModule.forgetToGradedPreservesLimitsOfShape.{u, v, v, 0, 0} A J }
  letI : PreservesFiniteColimits G :=
    { preservesFiniteColimits := fun J _ _ ↦
        DifferentialGradedModule.forgetToGradedPreservesColimitsOfShape.{u, v, v, 0, 0} A J }
  let T := F.milnorShortComplex.map G
  have hS : T.ShortExact := (milnorShortComplex_shortExact F).map_of_exact G
  letI : Mono T.f := hS.mono_f
  obtain ⟨s⟩ := (milnorDifferenceMap_isAdmissibleEpi F).exists_splitEpi
  let s' : T.X₃ ⟶ T.X₂ := s.section_
  have hs' : s' ≫ T.g = 𝟙 T.X₃ := s.id
  have hk : IsLimit (KernelFork.ofι T.f T.zero) :=
    KernelFork.mapIsLimit _ (milnorShortComplex_shortExact F).fIsKernel G
  obtain ⟨r, hr⟩ := KernelFork.IsLimit.lift' hk (𝟙 T.X₂ - T.g ≫ s')
    (by simp [Category.assoc, hs'])
  let r' : T.X₂ ⟶ T.X₁ := r
  have hr' : r' ≫ T.f = 𝟙 T.X₂ - T.g ≫ s' := hr
  have hf : T.f ≫ r' = 𝟙 T.X₁ := by
    apply (cancel_mono T.f).1
    rw [Category.assoc, hr']
    simp [Preadditive.comp_sub, ← Category.assoc, T.zero]
  exact
    { shortExact := milnorShortComplex_shortExact F
      isAdmissibleMono := ⟨⟨{ retraction := r', id := hf }⟩⟩
      isAdmissibleEpi := milnorDifferenceMap_isAdmissibleEpi F }

end DifferentialGradedModule.PropertyI.Filtration
