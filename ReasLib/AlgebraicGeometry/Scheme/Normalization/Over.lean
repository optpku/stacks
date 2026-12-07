module

public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Components
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Absolute normalization of schemes over a base

Normalization and generic-point-preserving morphisms are regarded in the slice over a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Normalization

/-- The scheme over `S` represented by the absolute normalization of `U`. -/
def overNormalization {S : Scheme.{u}} (U : Over S)
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left] : Over S :=
  Over.mk (U.left.normalizationTo ≫ U.hom)

/-- The morphism of schemes over `S` induced by the absolute normalization of `U`. -/
def overNormalizationTo {S : Scheme.{u}} (U : Over S)
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left] :
    overNormalization U ⟶ U :=
  Over.homMk U.left.normalizationTo rfl

/-- The underlying scheme of `overNormalization U` is the absolute normalization of `U`. -/
theorem overNormalization_left {S : Scheme.{u}} (U : Over S)
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left] :
    (overNormalization U).left = U.left.normalization :=
  rfl

/-- An étale morphism of schemes sends generic points to generic points. -/
theorem mapsTo_genericPoints_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Etale f] :
    Set.MapsTo f (genericPoints X) (genericPoints Y) := by
  intro x hx
  change closure {x} ∈ irreducibleComponents X at hx
  change closure {f x} ∈ irreducibleComponents Y
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro Z hZ hsub
  obtain ⟨y, hy⟩ := QuasiSober.sober hZ.closure isClosed_closure
  have hs : y ⤳ f x :=
    hy.specializes (subset_closure (hsub (subset_closure (Set.mem_singleton (f x)))))
  obtain ⟨x', hxx', hfx'⟩ := Flat.generalizingMap f hs
  have heq : x' = x :=
    (hxx'.antisymm (specializes_iff_closure_subset.mpr
      (hx.2 isIrreducible_singleton.closure hxx'.closure_subset))).eq
  calc
    Z ⊆ closure Z := subset_closure
    _ = closure {y} := hy.symm
    _ = closure {f x} := by rw [← hfx', heq]

/-- Composing the absolute normalization morphism with a generic-point-preserving map
still sends generic points to generic points. -/
theorem mapsTo_genericPoints_normalizationTo_comp {X Y : Scheme.{u}}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X] (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    Set.MapsTo (X.normalizationTo ≫ f) (genericPoints X.normalization) (genericPoints Y) := by
  intro x hx
  exact hf ((bijOn_genericPoints X).mapsTo hx)

/-- The coproduct of residue-field spectra is functorial in generic-point-preserving
morphisms of schemes. -/
abbrev genericPointSpectrumCoproductMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    genericPointSpectrumCoproduct X ⟶ genericPointSpectrumCoproduct Y :=
  AlgebraicGeometry.genericPointSpectrumCoproductMap f hf

/-- `genericPointSpectrumCoproductMap f hf` is the coproduct descent of the residue-field
maps of `f` on generic points. -/
theorem genericPointSpectrumCoproductMap_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    genericPointSpectrumCoproductMap f hf =
      Sigma.desc fun η : genericPoints X ↦
        Spec.map (Scheme.Hom.residueFieldMap f η.1) ≫
          Sigma.ι (fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1)) ⟨f η.1, hf η.2⟩ :=
  rfl

/-- The coproduct map of residue-field spectra intertwines the canonical morphisms to the
underlying schemes. -/
theorem genericPointSpectrumCoproductMap_comp {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : Set.MapsTo f (genericPoints X) (genericPoints Y)) :
    genericPointSpectrumCoproductMap f hf ≫ genericPointSpectrumCoproductTo Y =
      genericPointSpectrumCoproductTo X ≫ f := by
  change Sigma.desc (fun η : genericPoints X ↦
      Spec.map (f.residueFieldMap η.1) ≫
        Sigma.ι (fun ξ : genericPoints Y ↦ Spec (Y.residueField ξ.1)) ⟨f η.1, hf η.2⟩) ≫
      Sigma.desc (fun ξ : genericPoints Y ↦ Y.fromSpecResidueField ξ.1) =
    Sigma.desc (fun η : genericPoints X ↦ X.fromSpecResidueField η.1) ≫ f
  apply Sigma.hom_ext
  intro η
  simp only [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
  exact f.SpecMap_residueFieldMap_fromSpecResidueField η.1

/-- The two legs of the comparison cone to `U ×_V V^ν` agree over `V`. -/
theorem overNormalizationToPullback_lift_comm {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    genericPointSpectrumCoproductMap g.left hg ≫
          (genericPointSpectrumCoproductTo V.left).toNormalization ≫
            V.left.normalizationTo =
      genericPointSpectrumCoproductTo U.left ≫ g.left := by
  change genericPointSpectrumCoproductMap g.left hg ≫
      (genericPointSpectrumCoproductTo V.left).toNormalization ≫
        (genericPointSpectrumCoproductTo V.left).fromNormalization = _
  rw [Scheme.Hom.toNormalization_fromNormalization]
  exact genericPointSpectrumCoproductMap_comp g.left hg

/-- The second projection of the comparison lift recovers the coproduct map of `U`. -/
theorem overNormalizationToPullback_lift_snd {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    pullback.lift
          (genericPointSpectrumCoproductMap g.left hg ≫
            (genericPointSpectrumCoproductTo V.left).toNormalization)
          (genericPointSpectrumCoproductTo U.left)
          (overNormalizationToPullback_lift_comm g hg) ≫
        pullback.snd V.left.normalizationTo g.left =
      genericPointSpectrumCoproductTo U.left := by
  apply pullback.lift_snd

/-- The comparison morphism from `U^ν` to the one-sided fibre product `U ×_V V^ν`
along a generic-point-preserving morphism `g`. -/
def overNormalizationToPullback_left {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    U.left.normalization ⟶ pullback V.left.normalizationTo g.left :=
  (genericPointSpectrumCoproductTo U.left).normalizationDesc
    (pullback.lift
      (genericPointSpectrumCoproductMap g.left hg ≫
        (genericPointSpectrumCoproductTo V.left).toNormalization)
      (genericPointSpectrumCoproductTo U.left)
      (overNormalizationToPullback_lift_comm g hg))
    (pullback.snd V.left.normalizationTo g.left)
    (overNormalizationToPullback_lift_snd g hg).symm

/-- The unique lift of a generic-point-preserving morphism of schemes over `S` through
absolute normalization, as a morphism of schemes. -/
def overNormalizationMap_left {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    U.left.normalization ⟶ V.left.normalization :=
  overNormalizationToPullback_left g hg ≫ pullback.fst V.left.normalizationTo g.left

/-- The underlying lifted morphism commutes with the normalization morphisms. -/
theorem overNormalizationMap_left_comp {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    overNormalizationMap_left g hg ≫ V.left.normalizationTo =
      U.left.normalizationTo ≫ g.left := by
  dsimp only [overNormalizationMap_left, overNormalizationToPullback_left]
  rw [Category.assoc, pullback.condition, ← Category.assoc,
    Scheme.Hom.normalizationDesc_comp]

/-- `overNormalizationMap_left g hg` is compatible with the structure morphisms to `S`. -/
theorem overNormalizationMap_w {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    overNormalizationMap_left g hg ≫ (overNormalization V).hom =
      (overNormalization U).hom := by
  change overNormalizationMap_left g hg ≫ (V.left.normalizationTo ≫ V.hom) =
    U.left.normalizationTo ≫ U.hom
  rw [← Category.assoc, overNormalizationMap_left_comp, Category.assoc, Over.w]

/-- The unique lift of a generic-point-preserving morphism of schemes over `S` through
absolute normalization. -/
def overNormalizationMap {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    overNormalization U ⟶ overNormalization V :=
  Over.homMk (overNormalizationMap_left g hg) (overNormalizationMap_w g hg)

/-- The lifted morphism sits over `g` after composing with the absolute normalization
morphisms. -/
theorem overNormalizationMap_comp {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    overNormalizationMap g hg ≫ overNormalizationTo V =
      overNormalizationTo U ≫ g := by
  apply Over.OverMorphism.ext
  exact overNormalizationMap_left_comp g hg

/-- The unique lift of a generic-point-preserving morphism of schemes over `S` through
absolute normalization exists. -/
theorem existsUnique_overNormalizationMap_of_mapsTo {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    ∃! f : overNormalization U ⟶ overNormalization V,
      f ≫ overNormalizationTo V = overNormalizationTo U ≫ g := by
  have hnormal : U.left.normalization.isNormal :=
    Scheme.HasPairwiseDisjointOpenCoverByNormalIntegral.isNormal (cover U.left)
  obtain ⟨f, hf, huniq⟩ := existsUnique_lift_of_isNormal V.left
    (U.left.normalizationTo ≫ g.left) hnormal
    (mapsTo_genericPoints_normalizationTo_comp g.left hg)
  refine ⟨overNormalizationMap g hg, overNormalizationMap_comp g hg, ?_⟩
  intro h hh
  apply Over.OverMorphism.ext
  have hh' : h.left ≫ V.left.normalizationTo = U.left.normalizationTo ≫ g.left :=
    congrArg Over.Hom.left hh
  exact (huniq h.left hh').trans
    (huniq (overNormalizationMap_left g hg) (overNormalizationMap_left_comp g hg)).symm

/-- Compatibility with the normalization arrows. The older `_comp` name is retained
for callers; the genuine composition law is `overNormalizationMap_map_comp`. -/
@[reassoc]
theorem overNormalizationMap_to {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    overNormalizationMap g hg ≫ overNormalizationTo V = overNormalizationTo U ≫ g :=
  overNormalizationMap_comp g hg

/-- Characterization of the actual normalization lift by its structural equation. -/
theorem overNormalizationMap_unique {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left))
    (h : overNormalization U ⟶ overNormalization V)
    (hh : h ≫ overNormalizationTo V = overNormalizationTo U ≫ g) :
    h = overNormalizationMap g hg :=
  (existsUnique_overNormalizationMap_of_mapsTo g hg).unique hh
    (overNormalizationMap_to g hg)

/-- The lift is independent of the proof that generic points are preserved. -/
theorem overNormalizationMap_congr {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (g : U ⟶ V)
    (hg hg' : Set.MapsTo g.left (genericPoints U.left) (genericPoints V.left)) :
    overNormalizationMap g hg = overNormalizationMap g hg' := rfl

/-- The actual lift of an identity is an identity, for any `MapsTo` proof. -/
@[simp]
theorem overNormalizationMap_id {S : Scheme.{u}} (U : Over S)
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    (hU : Set.MapsTo (𝟙 U : U ⟶ U).left (genericPoints U.left) (genericPoints U.left)) :
    overNormalizationMap (𝟙 U) hU = 𝟙 (overNormalization U) := by
  symm
  apply overNormalizationMap_unique (𝟙 U) hU
  simp

/-- Genuine composition law for the actual normalization lifts. The `MapsTo` proof
for the composite can be chosen independently of those for its factors. -/
theorem overNormalizationMap_map_comp {S : Scheme.{u}} {U V W : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens W.left]
    (f : U ⟶ V) (g : V ⟶ W)
    (hf : Set.MapsTo f.left (genericPoints U.left) (genericPoints V.left))
    (hg : Set.MapsTo g.left (genericPoints V.left) (genericPoints W.left))
    (hfg : Set.MapsTo (f ≫ g).left (genericPoints U.left) (genericPoints W.left)) :
    overNormalizationMap (f ≫ g) hfg =
      overNormalizationMap f hf ≫ overNormalizationMap g hg := by
  symm
  apply overNormalizationMap_unique (f ≫ g) hfg
  rw [Category.assoc, overNormalizationMap_to, ← Category.assoc,
    overNormalizationMap_to, Category.assoc]

/-- Transport along an isomorphism uses the same actual normalization maps in both
directions. Preservation of generic points follows from étaleness of isomorphisms. -/
def overNormalizationIso {S : Scheme.{u}} {U V : Over S}
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens U.left]
    [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens V.left]
    (e : U ≅ V) : overNormalization U ≅ overNormalization V where
  hom := overNormalizationMap e.hom (mapsTo_genericPoints_of_etale e.hom.left)
  inv := overNormalizationMap e.inv (mapsTo_genericPoints_of_etale e.inv.left)
  hom_inv_id := by
    rw [← overNormalizationMap_map_comp e.hom e.inv _ _
      (by simpa using (show Set.MapsTo (𝟙 U : U ⟶ U).left
        (genericPoints U.left) (genericPoints U.left) from fun _ hx ↦ hx))]
    simp
  inv_hom_id := by
    rw [← overNormalizationMap_map_comp e.inv e.hom _ _
      (by simpa using (show Set.MapsTo (𝟙 V : V ⟶ V).left
        (genericPoints V.left) (genericPoints V.left) from fun _ hx ↦ hx))]
    simp

end AlgebraicGeometry.Scheme.Normalization
