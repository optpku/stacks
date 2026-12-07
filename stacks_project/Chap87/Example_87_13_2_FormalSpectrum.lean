module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.PresheafColimit
public import ReasLib.AlgebraicGeometry.FormalSpectrum.Colimit
import StacksCheckRecall

universe u

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

export PresheafFormalSpectrum
  (IsDirectedAffineYonedaColimit specResidue stage_maximal_left)

/- The formal-spectrum definition used by Example 87.13.2 is the sheaf colimit
of 0AIF. The full 0CB8 statement is checked in Example_87_13_2. -/
@[stacks 0AIF] #check (AlgebraicGeometry.AffineFormalAlgebraicSpace.spf :
  ∀ (A : Type u) [CommRing A] [TopologicalSpace A]
    [TopologicalRing.IsWeaklyAdmissibleRing A] {S : Scheme.{u}}
    (structureHom : Spec (.of A) ⟶ S),
    Sheaf (Scheme.fppfTopology.over S) (Type u))

/- The auxiliary presheaf enters the formal spectrum through sheafification. -/
#check (AlgebraicGeometry.AffineFormalAlgebraicSpace.spf_iso_sheafify_presheafColimit :
  ∀ (A : Type u) [CommRing A] [TopologicalSpace A]
    [TopologicalRing.IsWeaklyAdmissibleRing A] {S : Scheme.{u}}
    (structureHom : Spec (.of A) ⟶ S),
    spf A structureHom ≅
      (presheafToSheaf (Scheme.fppfTopology.over S) (Type u)).obj
        (PresheafFormalSpectrum.spf A structureHom))

end AlgebraicGeometry.AffineFormalAlgebraicSpace
