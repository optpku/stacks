module

public import ReasLib.RingTheory.Etale.WContractible.Localization
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 61.11.7: if `A` is w-contractible and
`Z = V(f₁, …, fᵣ)`, then the specializing localization at
`Ideal.span (s : Set A)` is w-contractible. -/
@[stacks 0987] #check
  (IsWContractibleRing.specializing :
    ∀ {A : Type u} [CommRing A] [IsWContractibleRing.{u, u} A] (s : Finset A),
      IsWContractibleRing.{u, u}
        (Localization.specializing (1 : A) (Ideal.span (s : Set A))))

#check
  (IsWContractibleRing.specializing_of_fg :
    ∀ {A : Type u} [CommRing A] [IsWContractibleRing.{u, u} A] {I : Ideal A},
      I.FG → IsWContractibleRing.{u, u} (Localization.specializing (1 : A) I))
