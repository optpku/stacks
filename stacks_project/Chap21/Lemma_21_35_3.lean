module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization.InternalHom
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.35.3

Localized restriction has a canonical oplax-monoidal comparison for derived internal Hom, owned by
ReasLib. The concrete isomorphism entry fixes the K-flat derived tensor and actual
K-injective sheaf RHom; its proof obligations remain visible in the ReasLib owner.
-/

/- Lemma 21.35.3 (08JB): the localized restriction/internal-Hom comparison. -/
@[stacks 08JB "localized restriction and derived internal Hom"] #check
  @RingedSite.Hom.LocalizedRestriction.InternalHom.comparison


/- The source-facing isomorphism concerns the actual sheaf-valued derived internal Hom. -/
@[stacks 08JB "canonical derived sheaf Hom"] #check
  @RingedSite.Hom.LocalizedRestriction.InternalHom.Canonical.comparison_isIso
@[stacks 08JB "K-injective restriction model"] #check
  @RingedSite.Hom.LocalizedRestriction.InternalHom.Canonical.restriction_isomorphic
