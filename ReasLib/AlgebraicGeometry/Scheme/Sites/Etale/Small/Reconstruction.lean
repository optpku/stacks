module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small.RingedTopos
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.GlobalSections

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Hom

/-- The explicit final object of the small étale site, with underlying scheme `X`. -/
abbrev smallEtaleFinal (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance

/-- Every étale `X`-scheme has its unique structure morphism to `X`. -/
def smallEtaleFinalIsTerminal (X : Scheme.{u}) : IsTerminal (smallEtaleFinal X) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id U.hom))
    (by
      intro U f
      apply MorphismProperty.Over.Hom.ext
      exact (Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f))

/-- Global sections of the lifted structure sheaf are exactly lifted global functions.
The inverse is the cone of restrictions along the structure morphisms, not a universe
lowering operation on arbitrary sheaves. -/
noncomputable def smallEtaleGlobalSectionsIso (X : Scheme.{u}) :
    RingedSite.Hom.globalSectionsRing (Etale.Small.liftedRingedSite X) ≅
      RingCat.of (ULift.{u + 1} Γ(X, ⊤)) :=
  (limit.isLimit _).conePointUniqueUpToIso
    (limitOfDiagramInitial (smallEtaleFinalIsTerminal X).op
      (Etale.Small.liftedStructureSheaf X).obj)

/-- The lifted map on global functions induced by an arbitrary ringed-topos morphism.
The middle map uses the structure map and the global-section adjunction in universe `u+1`. -/
noncomputable def liftedToposHomGlobalSectionsMap {X Y : Scheme.{u}}
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y)) :
    RingCat.of (ULift.{u + 1} Γ(Y, ⊤)) ⟶ RingCat.of (ULift.{u + 1} Γ(X, ⊤)) :=
  (smallEtaleGlobalSectionsIso Y).inv ≫ g.globalSectionsMap ≫
    (smallEtaleGlobalSectionsIso X).hom

/-- The canonical map `Γ(Y,⊤) ⟶ Γ(X,⊤)` of an arbitrary small étale ringed-topos
morphism. Only the explicit `ULift` of these two rings is transported back to universe `u`.
No localness or affineness hypothesis is needed for this construction. -/
noncomputable def toposHomGlobalSectionsMap {X Y : Scheme.{u}}
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y)) :
    Γ(Y, ⊤) ⟶ Γ(X, ⊤) :=
  CommRingCat.ofHom (ULift.ringEquiv.toRingHom.comp
    ((liftedToposHomGlobalSectionsMap g).hom.comp ULift.ringEquiv.symm.toRingHom))

/-- Explicit universe-transport formula for the canonical global-functions map. -/
theorem toposHomGlobalSectionsMap_up {X Y : Scheme.{u}}
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y))
    (s : Γ(Y, ⊤)) :
    ULift.up ((toposHomGlobalSectionsMap g).hom s) =
      (liftedToposHomGlobalSectionsMap g).hom (ULift.up s) := rfl

/-- Computation on a global function: apply the direct structure map, then the
canonical adjunction equivalence on global sections, and evaluate at `X`. -/
theorem toposHomGlobalSectionsMap_apply {X Y : Scheme.{u}}
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y))
    (s : Γ(Y, ⊤)) :
    (toposHomGlobalSectionsMap g).hom s =
      ULift.down ((smallEtaleGlobalSectionsIso X).hom.hom
        ((ToposHom.ringSectionsEquiv (Etale.Small.liftedStructureSheaf X)).symm
          (g.ringPushforwardSectionsEquiv
            (ToposHom.ringSectionsEquiv
              (g.toTopos.ringDirectImage.obj (Etale.Small.liftedStructureSheaf X))
                (lim.map g.directStructureMap.hom
                  ((smallEtaleGlobalSectionsIso Y).inv.hom (ULift.up s))))))) := rfl

/-- The component of the structure-sheaf map of a morphism of small étale ringed topoi. -/
def toposHomStructureMapApp
    {X Y : Scheme.{u}}
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y))
    (U) :=
  let φ := g.structureMap
  let ψ := φ.hom
  (ψ.app U).hom

/-- The canonical affine Γ–Spec morphism associated with a ring map on global sections.

The ring map is an explicit input.  Thus this constructor does not choose a morphism from an
existence proposition, and the source/target rings remain in the scheme universe `u`. -/
noncomputable def affineGammaSpecHom
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (φ : Γ(Y, ⊤) ⟶ Γ(X, ⊤)) : X ⟶ Y :=
  X.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv

/-- Pullback on global sections recovers the input ring map of the Γ–Spec constructor. -/
theorem affineGammaSpecHom_appTop
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (φ : Γ(Y, ⊤) ⟶ Γ(X, ⊤)) :
    (affineGammaSpecHom φ).appTop = φ := by
  change (X.toSpecΓ ≫ Spec.map φ ≫ Y.isoSpec.inv).appTop = φ
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc,
    ← Scheme.toSpecΓ_appTop Y, ← Scheme.Hom.comp_appTop,
    Scheme.toSpecΓ_isoSpec_inv, Scheme.Hom.id_appTop, Category.id_comp]

/-- Two scheme morphisms inducing 2-isomorphic small étale ringed-topos morphisms to the
same ringed-topos morphism are equal. -/
theorem unique_schemeHom_of_smallEtale_twoIso
    {X Y : Scheme.{u}}
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y))
    {f₁ f₂ : X ⟶ Y}
    (h₁ : Nonempty (ToposHom.TwoIso.{u + 1, u, u + 1, u, u + 1}
      g (Etale.Small.liftedRingedHom f₁).toToposHom))
    (h₂ : Nonempty (ToposHom.TwoIso.{u + 1, u, u + 1, u, u + 1}
      g (Etale.Small.liftedRingedHom f₂).toToposHom)) :
    f₁ = f₂ := sorry

/-- For affine schemes, an objectwise-local morphism of their small étale ringed topoi
is 2-isomorphic to the morphism induced by a unique scheme morphism. -/
theorem existsUnique_schemeHom_of_smallEtale_locallyRingedTopos
    {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y))
    (h_local : ∀ U, IsLocalHom (toposHomStructureMapApp g U)) :
    ExistsUnique fun f : X ⟶ Y ↦
      Nonempty (ToposHom.TwoIso.{u + 1, u, u + 1, u, u + 1}
        g (Etale.Small.liftedRingedHom f).toToposHom) := sorry

/-- For arbitrary schemes, an objectwise-local morphism of their small étale ringed topoi
is 2-isomorphic to the morphism induced by a unique scheme morphism. -/
theorem existsUnique_schemeHom_of_smallEtale_locallyRingedTopos_ofScheme
    {X Y : Scheme.{u}}
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y))
    (h_local : ∀ U, IsLocalHom (toposHomStructureMapApp g U)) :
    ExistsUnique fun f : X ⟶ Y ↦
      Nonempty (ToposHom.TwoIso.{u + 1, u, u + 1, u, u + 1}
        g (Etale.Small.liftedRingedHom f).toToposHom) := sorry

/-- Induced small étale ringed-topos morphisms are 2-isomorphic if and only if the scheme
morphisms coincide. -/
theorem smallEtale_inducedToposHom_twoIso_iff_eq {X Y : Scheme.{u}} {a b : X ⟶ Y} :
    Nonempty (ToposHom.TwoIso.{u + 1, u, u + 1, u, u + 1}
      (Etale.Small.liftedRingedHom a).toToposHom
      (Etale.Small.liftedRingedHom b).toToposHom) ↔ a = b := sorry

/-- A morphism between the small étale ringed topoi of schemes is objectwise local if and
only if it is 2-isomorphic to the morphism induced by a unique scheme morphism. -/
theorem smallEtaleLocallyRingedTopos_fullyFaithful {X Y : Scheme.{u}}
    (g : ToposHom (Etale.Small.liftedRingedSite X) (Etale.Small.liftedRingedSite Y)) :
    (∀ U, IsLocalHom (toposHomStructureMapApp g U)) ↔
      ExistsUnique fun f : X ⟶ Y ↦
        Nonempty (ToposHom.TwoIso.{u + 1, u, u + 1, u, u + 1}
          g (Etale.Small.liftedRingedHom f).toToposHom) := sorry

end Hom
end Scheme
end AlgebraicGeometry
