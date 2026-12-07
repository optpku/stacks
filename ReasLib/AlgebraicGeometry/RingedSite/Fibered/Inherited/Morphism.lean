module

public import ReasLib.AlgebraicGeometry.RingedSite.Fibered.Inherited
public import ReasLib.AlgebraicGeometry.RingedSite.Fibered.Inherited.Topos
public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Morphism
public import ReasLib.CategoryTheory.Sites.Topos.Morphism

/-!
# Morphisms of Inherited Ringed Sites

This leaf constructs the ringed-site morphism induced by a strictly commuting
triangle of functors into a common ringed site.  The data construction is
generic; fibred-category applications obtain the required triangle from their
projection functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory

namespace Functor

section

variable {D : RingedSite.{u, v, max u v}}
variable {S₁ S₂ : Type u} [Category.{v} S₁] [Category.{v} S₂]
variable {p₁ : S₁ ⥤ D.carrier} {p₂ : S₂ ⥤ D.carrier}

/-- The morphism of inherited ringed topoi induced by a cartesian functor over `D`.

The source is the inherited topos over `p₁` and the target is the inherited topos

over `p₂`, matching the geometric direction in Stacks 08PA. -/
@[stacks 08PA "inherited morphism of ringed topoi"]
noncomputable def inheritedRingedSiteHom
    (F : CartesianBasedFunctor p₁ p₂)
    [p₁.IsFibered] [p₂.IsFibered] :
    RingedSite.ToposHom p₁.inheritedRingedTopos p₂.inheritedRingedTopos :=
  F.inheritedToposHom

end

section

variable {D : RingedSite.{u, v, max u v}}
variable {S S' : Type u} [Category.{v} S] [Category.{v} S']
variable {p : S ⥤ D.carrier} {p' : S' ⥤ D.carrier}

/-- The canonical comparison from the inherited structure sheaf along `p'`
to the direct image of the inherited structure sheaf along `p`, for a
strictly commuting triangle `u ⋙ p = p'`. -/
@[stacks 08PA "inherited structure-sheaf comparison"]
def inheritedStructureSheafComparison
    (u : S' ⥤ S) (hcomm : u ⋙ p = p')
    [hp' : p'.IsContinuous (p'.inheritedTopology D.siteTopology) D.siteTopology]
    [hp : p.IsContinuous (p.inheritedTopology D.siteTopology) D.siteTopology]
    [hSite : IsMorphismOfSites
      (p'.inheritedTopology D.siteTopology)
      (p.inheritedTopology D.siteTopology)
      u] :
    p'.inheritedStructureSheaf ⟶
      (u.sheafPushforwardContinuous RingCat.{max u v}
        (p'.inheritedTopology D.siteTopology)
        (p.inheritedTopology D.siteTopology)).obj p.inheritedStructureSheaf :=
  let e := @Functor.sheafPushforwardContinuousComp'
    _ _ _ _ _ _ u p p'
    (eqToIso hcomm)
    RingCat.{max u v} _
    (p'.inheritedTopology D.siteTopology)
    (p.inheritedTopology D.siteTopology)
    D.siteTopology hSite.toIsContinuous hp hp'
  (e.symm.app D.structureSheaf).hom

/-- Legacy site-level comparison for a strictly commuting triangle.  Its `RingedSite.Hom`
orientation is retained for compatibility; the source-facing geometric morphism is
`inheritedRingedSiteHom` above. -/
def inheritedRingedSiteHom_ofSites
    (u : S' ⥤ S) (hcomm : u ⋙ p = p')
    [hp' : p'.IsContinuous (p'.inheritedTopology D.siteTopology) D.siteTopology]
    [hp : p.IsContinuous (p.inheritedTopology D.siteTopology) D.siteTopology]
    [hSite : IsMorphismOfSites
      (p'.inheritedTopology D.siteTopology)
      (p.inheritedTopology D.siteTopology)
      u] :
    RingedSite.Hom p.inheritedRingedSite p'.inheritedRingedSite where
  base := u
  isMorphismOfSites := hSite
  structureSheafMap := inheritedStructureSheafComparison u hcomm

variable (u : S' ⥤ S) (hcomm : u ⋙ p = p')
variable [p'.IsContinuous (p'.inheritedTopology D.siteTopology) D.siteTopology]
variable [p.IsContinuous (p.inheritedTopology D.siteTopology) D.siteTopology]
variable [IsMorphismOfSites
  (p'.inheritedTopology D.siteTopology)
  (p.inheritedTopology D.siteTopology)
  u]

/-- The base functor of the inherited-ringed-site morphism is `u`. -/
@[simp] theorem inheritedRingedSiteHom_base :
    (inheritedRingedSiteHom_ofSites u hcomm).base = u := rfl

/-- The structure-sheaf map of `inheritedRingedSiteHom_ofSites u hcomm` is the
canonical comparison map. -/
@[simp] theorem inheritedRingedSiteHom_structureSheafMap :
    (inheritedRingedSiteHom_ofSites u hcomm).structureSheafMap =
      inheritedStructureSheafComparison u hcomm := rfl

end

section

variable {D : RingedSite.{u, v, max u v}}
variable {S S' : Type u} [Category.{v} S] [Category.{v} S']
variable {p : S ⥤ D.carrier} {p' : S' ⥤ D.carrier}
variable (u : S' ⥤ S) (hcomm : u ⋙ p = p')
variable [IsMorphismOfSites (p'.inheritedTopology D.siteTopology) D.siteTopology p']
variable [IsMorphismOfSites (p.inheritedTopology D.siteTopology) D.siteTopology p]
variable [IsMorphismOfSites
  (p'.inheritedTopology D.siteTopology)
  (p.inheritedTopology D.siteTopology)
  u]

/-- The auxiliary reverse ringed-site maps for a strictly commuting triangle
form a commutative square. These maps go from the common base to the inherited
ringed sites; the geometric projection triangle is
`CartesianBasedFunctor.inheritedToposHom.projectionTriangle`. -/
theorem inheritedRingedSiteHom_projection :
    @CommSq RingedSite.category.{u, v, max u v}
      (Cat.str RingedSite.category) D p.inheritedRingedSite
      p'.inheritedRingedSite p'.inheritedRingedSite
      p.inheritedProjectionRingedSiteHomOfSites
      p'.inheritedProjectionRingedSiteHomOfSites
      (inheritedRingedSiteHom_ofSites u hcomm)
      (RingedSite.Hom.id p'.inheritedRingedSite) := sorry

/-- Compatibility with the auxiliary reverse site maps, as an equality of
ringed-site morphisms. -/
@[simp]
theorem inheritedRingedSiteHom_projection_w :
    RingedSite.Hom.comp p.inheritedProjectionRingedSiteHomOfSites (inheritedRingedSiteHom_ofSites u hcomm) =
      p'.inheritedProjectionRingedSiteHomOfSites := sorry

end

-- Retain the existing instance names for the auxiliary reverse site map.
namespace inheritedProjectionRingedSiteHom

section

variable {D : RingedSite.{u, v, max u v}} {S : Type u} [Category.{v} S]
variable (p : S ⥤ D.carrier)
variable [IsMorphismOfSites (p.inheritedTopology D.siteTopology) D.siteTopology p]

/-- Localization of the auxiliary reverse site map has the canonical continuous base functor.

This instance is stated at the inherited-ringed-site level, where the displayed topologies are
the ones used by downstream localized topos constructions. -/
@[stacks 08P8 "inherited localization continuity"]
instance localization_isContinuous (U : S) :
    (p.inheritedProjectionRingedSiteHomOfSites.localization U).base.IsContinuous
      (p.inheritedRingedSite.localization U).siteTopology
      (D.localization (p.obj U)).siteTopology := sorry

/-- Finite-limit preservation for the localized auxiliary reverse site map, transferred from the
underlying slice projection. -/
@[stacks 08P8 "inherited localization finite limits"]
instance localization_preservesFiniteLimits (U : S)
    [PreservesFiniteLimits
      ((Over.post p).sheafPullback
        (Type (max u v))
        ((p.inheritedTopology D.siteTopology).over U)
        (D.siteTopology.over (p.obj U)))] :
    PreservesFiniteLimits
      ((p.inheritedProjectionRingedSiteHomOfSites.localization U).base.sheafPullback
        (Type (max u v))
        ((p.inheritedRingedSite.localization U).siteTopology)
        ((D.localization (p.obj U)).siteTopology)) := sorry

end

end inheritedProjectionRingedSiteHom

namespace inheritedRingedSiteHom

section

variable {D : RingedSite.{u, v, max u v}}
variable {S S' : Type u} [Category.{v} S] [Category.{v} S']
variable {p : S ⥤ D.carrier} {p' : S' ⥤ D.carrier}

/-- A strictly commuting inherited-site comparison has the expected equality on objects over
the common base. -/
@[stacks 08PB "inherited comparison projection on objects"]
theorem projection_obj (f : S' ⥤ S) (hcomm : f ⋙ p = p') (U : S') :
    p.obj (f.obj U) = p'.obj U :=
  congrArg (fun q : S' ⥤ D.carrier => q.obj U) hcomm

end

section

variable {D : RingedSite.{u, v, max u v}}
variable {S S' : Type u} [Category.{v} S] [Category.{v} S']
variable {p : S ⥤ D.carrier} {p' : S' ⥤ D.carrier}
variable (f : S' ⥤ S) (hcomm : f ⋙ p = p')
variable [IsMorphismOfSites (p'.inheritedTopology D.siteTopology) D.siteTopology p']
variable [IsMorphismOfSites (p.inheritedTopology D.siteTopology) D.siteTopology p]
variable [IsMorphismOfSites
  (p'.inheritedTopology D.siteTopology)
  (p.inheritedTopology D.siteTopology)
  f]

/-- The slice functor underlying an inherited-ringed-site comparison is continuous for the
localized inherited topologies. -/
@[stacks 08PB "inherited comparison slice continuity"]
instance overPost_isContinuous (U : S') :
    (Over.post (Functor.inheritedRingedSiteHom_ofSites f hcomm).base).IsContinuous
      (p'.inheritedRingedSite.localization U).siteTopology
      (p.inheritedRingedSite.localization
        ((Functor.inheritedRingedSiteHom_ofSites f hcomm).base.obj U)).siteTopology := sorry

/-- Finite-limit preservation for the slice functor underlying an inherited-ringed-site
comparison is transferred from the original comparison functor. -/
@[stacks 08PB "inherited comparison slice finite limits"]
instance overPost_preservesFiniteLimits (U : S')
    [PreservesFiniteLimits
      ((Over.post f).sheafPullback
        (Type (max u v))
        ((p'.inheritedTopology D.siteTopology).over U)
        ((p.inheritedTopology D.siteTopology).over (f.obj U)))] :
    PreservesFiniteLimits
      ((Over.post (Functor.inheritedRingedSiteHom_ofSites f hcomm).base).sheafPullback
        (Type (max u v))
        (p'.inheritedRingedSite.localization U).siteTopology
        (p.inheritedRingedSite.localization
          ((Functor.inheritedRingedSiteHom_ofSites f hcomm).base.obj U)).siteTopology) := sorry

/-- The localization of an inherited-ringed-site comparison is continuous. -/
@[stacks 08PB "inherited comparison localization continuity"]
instance localization_isContinuous (U : S') :
    ((Functor.inheritedRingedSiteHom_ofSites f hcomm).localization U).base.IsContinuous
      (p'.inheritedRingedSite.localization U).siteTopology
      (p.inheritedRingedSite.localization
        ((Functor.inheritedRingedSiteHom_ofSites f hcomm).base.obj U)).siteTopology := sorry

/-- The localization of an inherited-ringed-site comparison preserves finite limits whenever
the inverse image along the original slice comparison does. -/
@[stacks 08PB "inherited comparison localization finite limits"]
instance localization_preservesFiniteLimits (U : S')
    [PreservesFiniteLimits
      ((Over.post f).sheafPullback
        (Type (max u v))
        ((p'.inheritedTopology D.siteTopology).over U)
        ((p.inheritedTopology D.siteTopology).over (f.obj U)))] :
    PreservesFiniteLimits
      (((Functor.inheritedRingedSiteHom_ofSites f hcomm).localization U).base.sheafPullback
        (Type (max u v))
        (p'.inheritedRingedSite.localization U).siteTopology
        (p.inheritedRingedSite.localization
          ((Functor.inheritedRingedSiteHom_ofSites f hcomm).base.obj U)).siteTopology) := sorry

end

end inheritedRingedSiteHom

end Functor

end CategoryTheory
