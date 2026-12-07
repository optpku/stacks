module

public import ReasLib.RingTheory.Extension.Presentation.LichtenbaumSchlessinger

/-!
# Comparison of the cotangent complex with the Lichtenbaum–Schlessinger complex
-/

universe u

#check (Algebra.Presentation.LichtenbaumSchlessinger.toComplex :
  ∀ {A B ι σ : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B ι σ),
    Algebra.cotangentComplex A B ⟶
      Algebra.Presentation.LichtenbaumSchlessinger.complex P)

