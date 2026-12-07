module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfSite
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ringed

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Etale
namespace Small

/-- The morphism of universe-lifted small étale ringed sites induced by a scheme morphism. -/
noncomputable def liftedRingedHom {S T : Scheme.{u}} (f : T ⟶ S) :
    RingedSite.Hom (liftedRingedSite T) (liftedRingedSite S) where
  base := Scheme.smallEtalePullback f
  isMorphismOfSites := inferInstance
  structureSheafMap :=
    (sheafCompose S.smallEtaleTopology
      (Scheme.Site.ringUniverseLift.{u, u + 1})).map (ringedHom f).structureSheafMap

/- The lifted construction keeps the canonical comparisons of the underlying small étale
site.  These are data (rather than choices from an existence statement), so they can be
used by the lifted ringed-topos façade without identifying the two universes. -/
noncomputable def liftedRingedHom_idIso (S : Scheme.{u}) :
    (liftedRingedHom (𝟙 S)).base ≅
      (RingedSite.Hom.id (liftedRingedSite S)).base :=
  NatIso.ofComponents
    (fun U ↦
      MorphismProperty.Over.isoMk
        ((Over.forget S).mapIso
          ((Over.pullbackId).app ((MorphismProperty.Over.forget @Etale ⊤ S).obj U)))
        (Over.w ((Over.pullbackId).hom.app
          ((MorphismProperty.Over.forget @Etale ⊤ S).obj U))))
    (by
      intro U V h
      apply MorphismProperty.Over.Hom.ext
      exact congrArg (fun k ↦ (Over.forget S).map k)
        ((Over.pullbackId).hom.naturality
          ((MorphismProperty.Over.forget @Etale ⊤ S).map h)))

noncomputable def liftedRingedHom_compIso {R S T : Scheme.{u}}
    (f : R ⟶ S) (g : S ⟶ T) :
    (RingedSite.Hom.comp (liftedRingedHom f) (liftedRingedHom g)).base ≅
      (liftedRingedHom (f ≫ g)).base :=
  (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g).symm

/-- The lifted structure-map section is the universe lift of pullback on sections. -/
theorem liftedRingedHom_structureSheafMap_app {S T : Scheme.{u}} (f : T ⟶ S)
    (U : S.Etaleᵒᵖ) :
    (liftedRingedHom f).structureSheafMap.hom.app U =
      (Scheme.Site.ringUniverseLift.{u, u + 1}).map
        (RingCat.ofHom (pullback.fst U.unop.hom f).appTop.hom) := rfl

/-- The lifted section formula is compatible with restriction in the étale parameter. -/
theorem liftedRingedHom_structureSheafMap_naturality {S T : Scheme.{u}} (f : T ⟶ S)
    {U V : S.Etale} (h : U ⟶ V) :
    (liftedRingedSite S).structureSheaf.obj.map h.op ≫
        (liftedRingedHom f).structureSheafMap.hom.app (Opposite.op U) =
      (liftedRingedHom f).structureSheafMap.hom.app (Opposite.op V) ≫
        (liftedRingedSite T).structureSheaf.obj.map
          ((Scheme.smallEtalePullback f).map h).op := by
  exact (liftedRingedHom f).structureSheafMap.hom.naturality h.op

end Small

namespace Small

/- The remaining square is the unit compatibility for the lifted ringed-site map.  Its
statement is explicit at the lifted coefficient level, so later proofs can use it without
identifying `RingCat.{u + 1}` with `RingCat.{u}`. -/
theorem liftedRingedHom_idIso_compatibility (S : Scheme.{u}) (U : S.Etaleᵒᵖ) :
    (RingedSite.Hom.id (liftedRingedSite S)).structureSheafMap.hom.app U ≫
        (liftedRingedSite S).structureSheaf.obj.map
          ((liftedRingedHom_idIso S).hom.app U.unop).op =
      (liftedRingedHom (𝟙 S)).structureSheafMap.hom.app U := rfl

end Small
end Etale
end Scheme
end AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
namespace Etale

/-- The base functor of `Small.liftedRingedHom f` is small étale base change along `f`. -/
theorem liftedRingedHom_base {S T : Scheme.{u}} (f : T ⟶ S) :
    (Small.liftedRingedHom f).base = Scheme.smallEtalePullback f := rfl

end Etale
end Scheme
end AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
namespace Hom

/-- The assignment from a scheme morphism to its lifted small étale ringed-topos morphism is
faithful up to 2-isomorphism. -/
theorem eq_of_smallEtaleRingedTopos_twoIso {X Y : Scheme.{u}} {a b : X ⟶ Y}
    (h : Nonempty (RingedSite.ToposHom.TwoIso.{u + 1, u, u + 1, u, u + 1}
      (Etale.Small.liftedRingedHom a).toToposHom
      (Etale.Small.liftedRingedHom b).toToposHom)) :
    a = b := sorry

end Hom
end Scheme
end AlgebraicGeometry

namespace AlgebraicGeometry
namespace Scheme
namespace Hom

/-- Every `2`-morphism from the lifted small étale ringed-topos morphism induced by a scheme morphism to itself is the identity `2`-morphism. -/
theorem smallEtale_twoMorphism_eq_id {X Y : Scheme.{u}} (f : X ⟶ Y)
    (t : RingedSite.ToposHom.TwoMorphism.{u + 1, u, u + 1, u, u + 1}
      (Etale.Small.liftedRingedHom f).toToposHom
      (Etale.Small.liftedRingedHom f).toToposHom) :
    t = RingedSite.ToposHom.TwoMorphism.refl.{u + 1, u, u + 1, u, u + 1} _ := sorry

end Hom
end Scheme
end AlgebraicGeometry
