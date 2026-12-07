module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace IsMPseudoCoherentOver

/- Lemma 37.59.8: for a morphism of schemes locally of finite type over a base
which induces a closed immersion on reductions, relative `m`-pseudo-coherence is
preserved and reflected by derived pushforward. -/
-- The printed Stacks statement is false: use the nodal curve A = {h ∈ k[s] | h(0) = h(1)}, B = k[s,1/s].
@[stacks 09VG] #check
  (AlgebraicGeometry.Scheme.ModuleDerived.IsMPseudoCoherentOver.iff_pushforward_of_isClosedEmbedding :
    ∀ {X Y S : Scheme.{u}} (i : X ⟶ Y) (g : Y ⟶ S)
      [LocallyOfFiniteType i] [LocallyOfFiniteType g],
      IsClosedImmersion (Scheme.reductionMap i) → ∀ (E : DerivedCategory X.Modules) (m : ℤ),
        IsMPseudoCoherentOver (i ≫ g) E m ↔
          IsMPseudoCoherentOver g
            ((RingedSpace.moduleDerivedPushforward i.toShHom).obj E) m)

end IsMPseudoCoherentOver
end ModuleDerived
end Scheme
end AlgebraicGeometry
