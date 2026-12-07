module

import StacksCheckRecall
import ReasLib.RingTheory.DividedPowers.Envelope.BaseChange

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

/- Lemma 60.2.6. -/
@[stacks 07HD] #check (@DividedPowerEnvelope.comparison_bijective :
  ∀ {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] [Algebra B B']
    {I : Ideal A} {γ : DividedPowers I} {J : Ideal B}
    {hIJ : Ideal.map (algebraMap A B) I ≤ J}
    {E : DividedPowerEnvelope I γ (algebraMap A B) J hIJ}
    {hIJ' : Ideal.map (algebraMap A B') I ≤ Ideal.map (algebraMap B B') J}
    {E' : DividedPowerEnvelope I γ (algebraMap A B')
      (Ideal.map (algebraMap B B') J) hIJ'}
    [Algebra B E.D] [Algebra B' E'.D]
    [IsScalarTower A B B']
    (hE : DividedPowerEnvelope.IsUniversal γ (algebraMap A B) hIJ E)
    (hE' : DividedPowerEnvelope.IsUniversal γ (algebraMap A B') hIJ' E')
    (hbase : algebraMap B E.D = E.toD)
    (hbase' : algebraMap B' E'.D = E'.toD)
    (hIcomp : Ideal.map (algebraMap A B) I ≤
      (Ideal.map (algebraMap A B') I).comap (algebraMap B B'))
    (hflat : RingHom.Flat
      (Ideal.quotientMap (Ideal.map (algebraMap A B') I)
        (algebraMap B B') hIcomp))
    (htor : IsZero (Tor₁[B](B', B ⧸ Ideal.map (algebraMap A B) I)))
    (ψ : E.D ⟶ E'.D)
    (hψ : ψ.toRingHom.comp E.toD = E'.toD.comp (algebraMap B B')),
    Function.Bijective (DividedPowerEnvelope.comparison hbase hbase' ψ hψ))
