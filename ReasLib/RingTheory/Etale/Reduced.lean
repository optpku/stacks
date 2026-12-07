module

public import Mathlib.RingTheory.RingHom.Etale
public import ReasLib.RingTheory.Etale.Essential
import ReasLib.RingTheory.Smooth.Reduced
import ReasLib.RingTheory.RingHom.FaithfullyFlat.Reduced

/-!
# Reducedness Along Étale Local Homomorphisms

Essentially étale local homomorphisms between Noetherian local rings preserve and reflect
reducedness. This includes the étale homomorphisms of local rings of Stacks, Tag 025O.
-/

@[expose] public section

namespace RingHom.EssEtale

universe u v

/-- An essentially étale local homomorphism between Noetherian local rings preserves and
reflects reducedness (Stacks, Tag 025O). Here essential étaleness expresses the local-ring
notion of Tag 0258; no finite presentation of the ring homomorphism is required. -/
theorem isReduced_iff
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    {f : A →+* B} [IsLocalHom f] (hf : f.EssEtale) :
    IsReduced A ↔ IsReduced B := sorry

end RingHom.EssEtale

namespace RingHom.Etale

/-- An étale local homomorphism between Noetherian local rings preserves and reflects reducedness. -/
theorem isReduced_iff
    {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    {f : A →+* B} [IsLocalHom f] (hf : f.Etale) :
    IsReduced A ↔ IsReduced B :=
  RingHom.EssEtale.isReduced_iff (RingHom.EssEtale.of_etale hf)

end RingHom.Etale
