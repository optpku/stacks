module

public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.CategoryTheory.Fibered.InheritedTopology

/-!
# Inherited Ringed Sites

This leaf equips an inherited topology along a continuous functor into a
ringed site with the induced structure sheaf.  Although fibred categories are
the main application, the construction itself uses only the projection
functor and therefore belongs at the functor level.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory

namespace Functor

section

variable {X : RingedSite.{u, v, max u v}} {S : Type u} [Category.{v} S]

/-- The ring-valued sheaf on the topology inherited along `p`, obtained by
pushing forward the structure sheaf of the target ringed site. -/
@[stacks 08P8 "inherited structure sheaf"]
abbrev inheritedStructureSheaf
    (p : S ⥤ X.carrier)
    [p.IsContinuous (p.inheritedTopology X.siteTopology) X.siteTopology] :
    Sheaf (p.inheritedTopology X.siteTopology) RingCat.{max u v} :=
  (p.sheafPushforwardContinuous RingCat.{max u v}
    (p.inheritedTopology X.siteTopology) X.siteTopology).obj X.structureSheaf

/-- The ringed site on the topology inherited along `p`, with structure sheaf
`p.inheritedStructureSheaf`. -/
@[stacks 08P8 "inherited ringed site"]
abbrev inheritedRingedSite
    (p : S ⥤ X.carrier)
    [p.IsContinuous (p.inheritedTopology X.siteTopology) X.siteTopology] :
    RingedSite.{u, v, max u v} :=
  RingedSite.ofRingSheaf
    (p.inheritedTopology X.siteTopology)
    (p.inheritedStructureSheaf)

/-- The topology of `p.inheritedRingedSite` is the topology inherited along
`p`. -/
@[simp] theorem inheritedRingedSite_siteTopology
    (p : S ⥤ X.carrier)
    [p.IsContinuous (p.inheritedTopology X.siteTopology) X.siteTopology] :
    p.inheritedRingedSite.siteTopology = p.inheritedTopology X.siteTopology := rfl

/-- The structure sheaf of `p.inheritedRingedSite` is
`p.inheritedStructureSheaf`. -/
@[simp] theorem inheritedRingedSite_structureSheaf
    (p : S ⥤ X.carrier)
    [p.IsContinuous (p.inheritedTopology X.siteTopology) X.siteTopology] :
    p.inheritedRingedSite.structureSheaf = p.inheritedStructureSheaf := rfl

end

section

variable {X : RingedSite.{u, v, max u v}} {S : Type u} [Category.{v} S]

/-- The canonical **reverse** ringed-site map induced along `p`.

This is an auxiliary site-level presentation: because `RingedSite.Hom` has a
contravariant base functor, its geometric direction is
`Sh(X) → Sh(p.inheritedRingedSite)`.  The Stacks projection
`Sh(p.inheritedRingedSite) → Sh(X)` is owned by
`inheritedProjectionToposHom` in `Inherited/Topos.lean`.
-/
@[stacks 08P8 "auxiliary reverse ringed-site presentation"]
abbrev inheritedProjectionRingedSiteHomOfSites
    (p : S ⥤ X.carrier)
    [hSite : IsMorphismOfSites (p.inheritedTopology X.siteTopology) X.siteTopology p] :
    RingedSite.Hom X p.inheritedRingedSite where
  base := p
  isMorphismOfSites := hSite
  structureSheafMap := 𝟙 p.inheritedStructureSheaf

/-- The base functor of `p.inheritedProjectionRingedSiteHomOfSites` is `p`. -/
@[simp] theorem inheritedProjectionRingedSiteHomOfSites_base
    (p : S ⥤ X.carrier)
    [IsMorphismOfSites (p.inheritedTopology X.siteTopology) X.siteTopology p] :
    p.inheritedProjectionRingedSiteHomOfSites.base = p := rfl

/-- The structure-sheaf map of `p.inheritedProjectionRingedSiteHomOfSites` is the
identity of the inherited structure sheaf. -/
@[simp] theorem inheritedProjectionRingedSiteHomOfSites_structureSheafMap
    (p : S ⥤ X.carrier)
    [IsMorphismOfSites (p.inheritedTopology X.siteTopology) X.siteTopology p] :
    p.inheritedProjectionRingedSiteHomOfSites.structureSheafMap = 𝟙 p.inheritedStructureSheaf := rfl

end

end Functor

end CategoryTheory
