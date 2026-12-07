module

public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem

/-!
# Products of denominator classes

This module records that the fraction-calculus and saturation interfaces for morphism
properties are preserved by products of categories.  The component instances are exposed
separately so users that need only one side of the calculus do not have to assume a saturated
multiplicative system.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MorphismProperty

variable {C₁ : Type u₁} {C₂ : Type u₂}
variable [Category.{v₁} C₁] [Category.{v₂} C₂]
variable (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)

namespace HasLeftCalculusOfFractions

/-- The product of two denominator classes admitting left fractions again admits left
fractions, computed componentwise. -/
@[stacks 0FPH "product left calculus of fractions"]
instance prod [W₁.HasLeftCalculusOfFractions] [W₂.HasLeftCalculusOfFractions] :
    (W₁.prod W₂).HasLeftCalculusOfFractions where
  comp_mem f g hf hg :=
    ⟨W₁.comp_mem f.1 g.1 hf.1 hg.1, W₂.comp_mem f.2 g.2 hf.2 hg.2⟩
  exists_leftFraction X Y φ := by
    obtain ⟨ψ₁, h₁⟩ :=
      (RightFraction.mk φ.s.1 φ.hs.1 φ.f.1 : W₁.RightFraction X.1 Y.1).exists_leftFraction
    obtain ⟨ψ₂, h₂⟩ :=
      (RightFraction.mk φ.s.2 φ.hs.2 φ.f.2 : W₂.RightFraction X.2 Y.2).exists_leftFraction
    exact ⟨{ Y' := (ψ₁.Y', ψ₂.Y'), f := (ψ₁.f, ψ₂.f), s := (ψ₁.s, ψ₂.s), hs := ⟨ψ₁.hs, ψ₂.hs⟩ },
      Prod.ext h₁ h₂⟩
  ext X' X Y f₁ f₂ s hs h := by
    obtain ⟨Z₁, t₁, ht₁, h₁⟩ := HasLeftCalculusOfFractions.ext (W := W₁)
      f₁.1 f₂.1 s.1 hs.1 (congrArg _root_.Prod.fst h)
    obtain ⟨Z₂, t₂, ht₂, h₂⟩ := HasLeftCalculusOfFractions.ext (W := W₂)
      f₁.2 f₂.2 s.2 hs.2 (congrArg _root_.Prod.snd h)
    exact ⟨(Z₁, Z₂), (t₁, t₂), ⟨ht₁, ht₂⟩, Prod.ext h₁ h₂⟩

end HasLeftCalculusOfFractions

namespace HasRightCalculusOfFractions

/-- The product of two denominator classes admitting right fractions again admits right
fractions, computed componentwise. -/
@[stacks 0FPH "product right calculus of fractions"]
instance prod [W₁.HasRightCalculusOfFractions] [W₂.HasRightCalculusOfFractions] :
    (W₁.prod W₂).HasRightCalculusOfFractions where
  comp_mem f g hf hg :=
    ⟨W₁.comp_mem f.1 g.1 hf.1 hg.1, W₂.comp_mem f.2 g.2 hf.2 hg.2⟩
  exists_rightFraction X Y φ := by
    obtain ⟨ψ₁, h₁⟩ :=
      (LeftFraction.mk φ.f.1 φ.s.1 φ.hs.1 : W₁.LeftFraction X.1 Y.1).exists_rightFraction
    obtain ⟨ψ₂, h₂⟩ :=
      (LeftFraction.mk φ.f.2 φ.s.2 φ.hs.2 : W₂.LeftFraction X.2 Y.2).exists_rightFraction
    exact ⟨{ X' := (ψ₁.X', ψ₂.X'), s := (ψ₁.s, ψ₂.s), hs := ⟨ψ₁.hs, ψ₂.hs⟩, f := (ψ₁.f, ψ₂.f) },
      Prod.ext h₁ h₂⟩
  ext X Y Y' f₁ f₂ s hs h := by
    obtain ⟨Z₁, t₁, ht₁, h₁⟩ := HasRightCalculusOfFractions.ext (W := W₁)
      f₁.1 f₂.1 s.1 hs.1 (congrArg _root_.Prod.fst h)
    obtain ⟨Z₂, t₂, ht₂, h₂⟩ := HasRightCalculusOfFractions.ext (W := W₂)
      f₁.2 f₂.2 s.2 hs.2 (congrArg _root_.Prod.snd h)
    exact ⟨(Z₁, Z₂), (t₁, t₂), ⟨ht₁, ht₂⟩, Prod.ext h₁ h₂⟩

end HasRightCalculusOfFractions

namespace HasSaturationAxiom

/-- The intrinsic saturation axiom MS4 is preserved by products of morphism properties. -/
@[stacks 0FPH "product saturation axiom"]
instance prod [W₁.HasSaturationAxiom] [W₂.HasSaturationAxiom] :
    (W₁.prod W₂).HasSaturationAxiom where
  mem_of_comp_mem f g h hfg hgh :=
    ⟨HasSaturationAxiom.mem_of_comp_mem f.1 g.1 h.1 hfg.1 hgh.1,
      HasSaturationAxiom.mem_of_comp_mem f.2 g.2 h.2 hfg.2 hgh.2⟩

end HasSaturationAxiom

namespace IsSaturatedMultiplicativeSystem

/-- The product of two saturated multiplicative systems is a saturated multiplicative system. -/
@[stacks 0FPH "product saturated multiplicative system"]
instance prod [W₁.IsSaturatedMultiplicativeSystem]
    [W₂.IsSaturatedMultiplicativeSystem] :
    (W₁.prod W₂).IsSaturatedMultiplicativeSystem :=
  ofComponents (W₁.prod W₂)

end IsSaturatedMultiplicativeSystem

end CategoryTheory.MorphismProperty
