module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Basis-indexed gluing of schemes

This module describes relative scheme data indexed by a basis of open subsets
of a base scheme, together with equipped global realizations and compatible
isomorphisms between them.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme

/-- Basis-indexed local scheme data over `S`, with transition morphisms along inclusions of basis
opens, pullback compatibility, and the cocycle condition. -/
@[stacks 01LH]
structure BasisSchemeGluing (S : Scheme.{u}) where
  /-- The index type for the selected basis family. -/
  ι : Type v
  /-- The basis open associated to each index. -/
  U : ι → S.Opens
  /-- The chosen family of opens is a basis for the topology on `S`. -/
  isBasis : TopologicalSpace.Opens.IsBasis (Set.range U)
  /-- The local scheme over the basis open `U i`. -/
  X : ι → Scheme.{u}
  /-- The structure morphism from the local piece to its basis open. -/
  f : ∀ i, X i ⟶ (U i).toScheme
  /-- The transition morphism attached to an inclusion `U i ≤ U j`. -/
  rho : ∀ ⦃i j : ι⦄, U i ≤ U j → (X i ⟶ X j)
  /-- Each transition realizes `X i` as the pullback of `X j` over the inclusion of basis opens. -/
  isPullback_rho : ∀ ⦃i j : ι⦄ (hij : U i ≤ U j),
      IsPullback (rho hij) (f i) (f j) (S.homOfLE hij)
  /-- Transitions compose along nested inclusions. -/
  cocycle : ∀ ⦃i j k : ι⦄ (hij : U i ≤ U j) (hjk : U j ≤ U k),
      rho (hij.trans hjk) = rho hij ≫ rho hjk

namespace BasisSchemeGluing

variable {S : Scheme.{u}} (D : BasisSchemeGluing.{u, v} S)

/-- The structure morphism from the local scheme `D.X i` to the ambient base scheme `S`. -/
def localToBase (i : D.ι) : D.X i ⟶ S :=
  D.f i ≫ (D.U i).ι

/-- A morphism `f : X ⟶ S` realizes `D` when its restrictions to the basis opens are identified
with the prescribed local schemes, compatibly with all transition morphisms. -/
@[stacks 01LH]
def Realizes {X : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ iScheme : ∀ i : D.ι, (f ⁻¹ᵁ D.U i).toScheme ≅ D.X i,
    (∀ i : D.ι, (iScheme i).hom ≫ D.f i = f ∣_ D.U i) ∧
      ∀ ⦃i j : D.ι⦄ (hij : D.U i ≤ D.U j),
        (iScheme i).inv ≫ X.homOfLE (f.preimage_mono hij) ≫ (iScheme j).hom =
          D.rho hij

/-- An equipped realization of `D`, including the chosen global scheme, its morphism to `S`,
and compatible identifications of all basis-open restrictions with the prescribed local schemes. -/
structure Realization where
  /-- The scheme obtained by gluing the local schemes. -/
  Y : Scheme.{u}
  /-- The glued scheme's structure morphism to the base scheme. -/
  toBase : Y ⟶ S
  /-- The chosen identification of each basis-open restriction with its prescribed local scheme. -/
  localIso : ∀ i : D.ι, (toBase ⁻¹ᵁ D.U i).toScheme ≅ D.X i
  /-- Each chosen local identification is a morphism over its basis open. -/
  localIso_hom_over : ∀ i : D.ι, (localIso i).hom ≫ D.f i = toBase ∣_ D.U i
  /-- The chosen local identifications recover the prescribed transition morphisms. -/
  localTransition : ∀ ⦃i j : D.ι⦄ (hij : D.U i ≤ D.U j),
    (localIso i).inv ≫ Y.homOfLE (toBase.preimage_mono hij) ≫ (localIso j).hom = D.rho hij

/-- Forgetting the equipped fields shows that the underlying global morphism realizes the datum. -/
def Realization.realizes (R : D.Realization) : D.Realizes R.toBase :=
  ⟨R.localIso, R.localIso_hom_over, R.localTransition⟩

/-- A realization is empty if all its basis charts are empty. -/
theorem Realization.isEmpty_of_local (R : D.Realization)
    (h : ∀ i, IsEmpty (D.X i)) : IsEmpty R.Y := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hx, _⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp D.isBasis
      (TopologicalSpace.Opens.mem_top (R.toBase x))
  exact (h i).false ((R.localIso i).hom ⟨x, hx⟩)

/-- An isomorphism between equipped realizations, including its restrictions to all basis opens
and compatibility with both the ambient inclusions and the chosen local identifications. -/
structure RealizationIso (R R' : D.Realization) where
  /-- The global isomorphism between the realized schemes. -/
  iso : R.Y ≅ R'.Y
  /-- The global isomorphism is over the base scheme `S`. -/
  hom_over : iso.hom ≫ R'.toBase = R.toBase
  /-- The chosen restriction of the global isomorphism to each basis-open preimage. -/
  localIso : ∀ i : D.ι,
    (R.toBase ⁻¹ᵁ D.U i).toScheme ≅ (R'.toBase ⁻¹ᵁ D.U i).toScheme
  /-- Each local restriction agrees with the global isomorphism after the open inclusions. -/
  localIso_hom_ι : ∀ i : D.ι,
    (localIso i).hom ≫ (R'.toBase ⁻¹ᵁ D.U i).ι =
      (R.toBase ⁻¹ᵁ D.U i).ι ≫ iso.hom
  /-- Each local restriction intertwines the two chosen identifications with the prescribed piece. -/
  localIso_hom_localIso : ∀ i : D.ι,
    (localIso i).hom ≫ (R'.localIso i).hom = (R.localIso i).hom

namespace RealizationIso

/-- The underlying global morphism of an isomorphism between equipped realizations. -/
def hom {D : BasisSchemeGluing S} {R R' : D.Realization} (e : D.RealizationIso R R') :
    R.Y ⟶ R'.Y :=
  e.iso.hom

end RealizationIso

section Construction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Order basis indices by inclusion of their associated opens. This order is used locally
for the gluing construction and is not registered as a global instance. -/
@[implicit_reducible]
def basisIndexPreorder : Preorder D.ι := Preorder.lift D.U

attribute [local instance] basisIndexPreorder

/-- The open cover by the selected basis opens, ordered by inclusion of their images. -/
@[implicit_reducible]
def basisOpenCover : Scheme.OpenCover.{v} S where
  I₀ := D.ι
  X i := (D.U i).toScheme
  f i := (D.U i).ι
  mem₀ := by
    rw [presieve₀_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, inferInstance⟩
    obtain ⟨_, ⟨i, rfl⟩, hx, _⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp D.isBasis (TopologicalSpace.Opens.mem_top x)
    exact ⟨i, ⟨x, hx⟩, rfl⟩

local instance : Preorder D.basisOpenCover.I₀ := basisIndexPreorder D

local instance : D.basisOpenCover.LocallyDirected :=
  Cover.LocallyDirected.ofIsBasisOpensRange (by
    intro i j
    change D.U i ≤ D.U j ↔ (D.U i).ι.opensRange ≤ (D.U j).ι.opensRange
    simp only [Scheme.Opens.opensRange_ι]) (by
    simpa only [basisOpenCover, Scheme.Opens.opensRange_ι] using D.isBasis)

/-- Transitions of the basis cover are the usual inclusions of opens. -/
@[simp]
theorem basisOpenCover_trans {i j : D.basisOpenCover.I₀} (h : i ⟶ j) :
    D.basisOpenCover.trans h = S.homOfLE (@leOfHom D.ι (basisIndexPreorder D) _ _ h) := by
  apply (cancel_mono (D.basisOpenCover.f j)).1
  rw [Cover.trans_map]
  exact (S.homOfLE_ι (@leOfHom D.ι (basisIndexPreorder D) _ _ h)).symm

/-- A transition along an identity inclusion is the identity. -/
theorem rho_refl (i : D.ι) : D.rho (le_refl (D.U i)) = 𝟙 (D.X i) := by
  have h : IsPullback (D.rho (le_refl (D.U i))) (D.f i) (D.f i) (𝟙 _) := by
    simpa using D.isPullback_rho (le_refl (D.U i))
  haveI : IsIso (D.rho (le_refl (D.U i))) := h.isIso_fst_of_isIso
  apply (cancel_epi (D.rho (le_refl (D.U i)))).1
  simpa using (D.cocycle (le_refl (D.U i)) (le_refl (D.U i))).symm

/-- The actual relative gluing datum for the basis pieces. No global scheme or local
identifications are supplied by the caller. -/
@[implicit_reducible]
def relativeGluingData : Cover.RelativeGluingData D.basisOpenCover where
  functor :=
    { obj := D.X
      map := fun h ↦ D.rho (@leOfHom D.ι (basisIndexPreorder D) _ _ h)
      map_id := D.rho_refl
      map_comp := fun h h' ↦ D.cocycle (@leOfHom D.ι (basisIndexPreorder D) _ _ h) (@leOfHom D.ι (basisIndexPreorder D) _ _ h') }
  natTrans :=
    { app := D.f
      naturality i j h := by
        change D.rho (@leOfHom D.ι (basisIndexPreorder D) _ _ h) ≫ D.f j = D.f i ≫ D.basisOpenCover.trans h
        simpa only [basisOpenCover_trans] using (D.isPullback_rho (@leOfHom D.ι (basisIndexPreorder D) _ _ h)).w }
  equifibered {i j} h := by
    change IsPullback (D.rho (@leOfHom D.ι (basisIndexPreorder D) _ _ h)) (D.f i) (D.f j) (D.basisOpenCover.trans h)
    simpa only [basisOpenCover_trans] using D.isPullback_rho (@leOfHom D.ι (basisIndexPreorder D) _ _ h)

namespace Realization

variable {D} (R : D.Realization)

/-- The chart inclusion determined by the equipped local identification. -/
def chartι (i : D.ι) : D.X i ⟶ R.Y :=
  (R.localIso i).inv ≫ (R.toBase ⁻¹ᵁ D.U i).ι

@[reassoc (attr := simp)]
theorem chartι_toBase (i : D.ι) :
    R.chartι i ≫ R.toBase = D.localToBase i := by
  rw [chartι, Category.assoc, ← morphismRestrict_ι]
  rw [← R.localIso_hom_over i]
  simp [localToBase]

@[reassoc (attr := simp)]
theorem rho_chartι {i j : D.ι} (hij : D.U i ≤ D.U j) :
    D.rho hij ≫ R.chartι j = R.chartι i := by
  rw [← R.localTransition hij]
  simp [chartι, Scheme.homOfLE_ι]

/-- Pull back the basis cover to the equipped realization. -/
@[implicit_reducible]
def chartCover : R.Y.OpenCover := D.basisOpenCover.pullback₁ R.toBase

local instance : Preorder R.chartCover.I₀ := basisIndexPreorder D

local instance : R.chartCover.LocallyDirected :=
  inferInstanceAs (Cover.LocallyDirected (D.basisOpenCover.pullback₁ R.toBase))

/-- Identify the pulled-back charts using the supplied local isomorphisms. -/
def chartCoverIso (i : D.ι) : (R.chartCover.X i) ≅ D.X i :=
  pullbackRestrictIsoRestrict R.toBase (D.U i) ≪≫ R.localIso i

@[reassoc (attr := simp)]
theorem chartCoverIso_hom_chartι (i : D.ι) :
    (R.chartCoverIso i).hom ≫ R.chartι i = R.chartCover.f i := by
  simp [chartCoverIso, chartι, chartCover, basisOpenCover]

instance (i : D.ι) : Mono (R.chartι i) := by
  dsimp [chartι]
  infer_instance

/-- The supplied transition rule identifies the cover transitions with `rho`. -/
theorem chartCoverIso_naturality {i j : D.ι} (hij : i ⟶ j) :
    R.chartCover.trans hij ≫ (R.chartCoverIso j).hom =
      (R.chartCoverIso i).hom ≫ D.rho (@leOfHom D.ι (basisIndexPreorder D) _ _ hij) := by
  apply (cancel_mono (R.chartι j)).1
  simp only [Category.assoc, chartCoverIso_hom_chartι, rho_chartι,
    Cover.trans_map]

/-- Descend the entire compatible family, using the open-cover colimit. -/
def desc {Z : Scheme.{u}} (m : ∀ i, D.X i ⟶ Z)
    (hm : ∀ ⦃i j⦄ (hij : D.U i ≤ D.U j), D.rho hij ≫ m j = m i) :
    R.Y ⟶ Z :=
  R.chartCover.isColimitCoconeOfLocallyDirected.desc
    { pt := Z
      ι :=
        { app i := (R.chartCoverIso i).hom ≫ m i
          naturality i j hij := by
            dsimp
            simp only [Category.comp_id]
            rw [← Category.assoc, R.chartCoverIso_naturality hij,
              Category.assoc, hm (@leOfHom D.ι (basisIndexPreorder D) _ _ hij)] } }

@[reassoc (attr := simp)]
theorem chartι_desc {Z : Scheme.{u}} (m : ∀ i, D.X i ⟶ Z)
    (hm : ∀ ⦃i j⦄ (hij : D.U i ≤ D.U j), D.rho hij ≫ m j = m i) (i : D.ι) :
    R.chartι i ≫ R.desc m hm = m i := by
  apply (cancel_epi (R.chartCoverIso i).hom).1
  rw [← Category.assoc, R.chartCoverIso_hom_chartι]
  exact R.chartCover.isColimitCoconeOfLocallyDirected.fac _ i

/-- Morphisms from a realization are determined on its equipped charts. -/
@[ext]
theorem hom_ext {Z : Scheme.{u}} {f g : R.Y ⟶ Z}
    (h : ∀ i, R.chartι i ≫ f = R.chartι i ≫ g) : f = g := by
  apply R.chartCover.hom_ext
  intro i
  rw [← R.chartCoverIso_hom_chartι i]
  simpa only [Category.assoc] using congrArg ((R.chartCoverIso i).hom ≫ ·) (h i)

/-- Descending maps over the base preserves their specified structural morphism. -/
theorem desc_over {Z : Scheme.{u}} (m : ∀ i, D.X i ⟶ Z)
    (hm : ∀ ⦃i j⦄ (hij : D.U i ≤ D.U j), D.rho hij ≫ m j = m i)
    (q : Z ⟶ S) (hq : ∀ i, m i ≫ q = D.localToBase i) :
    R.desc m hm ≫ q = R.toBase := by
  apply R.hom_ext
  intro i
  simp [hq]

/-- Descend maps into a pullback directly. The second projection is specified over `S`,
not merely after composition with `g`; no cancellation of `g` is used. -/
def descPullback {T B : Scheme.{u}} (p : T ⟶ B) (g : S ⟶ B)
    (m : ∀ i, D.X i ⟶ pullback p g)
    (hm : ∀ ⦃i j⦄ (hij : D.U i ≤ D.U j), D.rho hij ≫ m j = m i) :
    R.Y ⟶ pullback p g := R.desc m hm

@[reassoc (attr := simp)]
theorem chartι_descPullback {T B : Scheme.{u}} (p : T ⟶ B) (g : S ⟶ B)
    (m : ∀ i, D.X i ⟶ pullback p g)
    (hm : ∀ ⦃i j⦄ (hij : D.U i ≤ D.U j), D.rho hij ≫ m j = m i) (i : D.ι) :
    R.chartι i ≫ R.descPullback p g m hm = m i := R.chartι_desc m hm i

/-- The first projection retains the full prescribed local first projections. -/
theorem descPullback_fst {T B : Scheme.{u}} (p : T ⟶ B) (g : S ⟶ B)
    (m : ∀ i, D.X i ⟶ pullback p g)
    (hm : ∀ ⦃i j⦄ (hij : D.U i ≤ D.U j), D.rho hij ≫ m j = m i) :
    R.descPullback p g m hm ≫ pullback.fst p g =
      R.desc (fun i ↦ m i ≫ pullback.fst p g)
        (fun {_ _} hij ↦ by rw [← Category.assoc, hm hij]) := by
  apply R.hom_ext
  intro i
  simp

/-- The second projection equals the realization's structure map when the local second
projections themselves have this value. -/
@[reassoc (attr := simp)]
theorem descPullback_snd {T B : Scheme.{u}} (p : T ⟶ B) (g : S ⟶ B)
    (m : ∀ i, D.X i ⟶ pullback p g)
    (hm : ∀ ⦃i j⦄ (hij : D.U i ≤ D.U j), D.rho hij ≫ m j = m i)
    (hsnd : ∀ i, m i ≫ pullback.snd p g = D.localToBase i) :
    R.descPullback p g m hm ≫ pullback.snd p g = R.toBase :=
  R.desc_over m hm (pullback.snd p g) hsnd

end Realization

variable [Small.{u} D.ι]

/-- The canonical map from a basis chart into the glued scheme. The locally directed cover
instances used to form the colimit are internal to this definition. -/
def gluedChartι (i : D.ι) : D.X i ⟶ D.relativeGluingData.glued :=
  colimit.ι D.relativeGluingData.functor i

/-- The basis-open restriction isomorphisms of the actual relative gluing construction. They are
the comparison between two pullbacks of the same open immersion. -/
def gluedLocalIso (i : D.ι) :
    (D.relativeGluingData.toBase ⁻¹ᵁ D.U i).toScheme ≅ D.X i :=
  (pullbackRestrictIsoRestrict D.relativeGluingData.toBase (D.U i)).symm ≪≫
    (D.relativeGluingData.isPullback_natTrans_ι_toBase i).flip.isoPullback.symm

@[reassoc (attr := simp)]
theorem gluedLocalIso_inv_ι (i : D.ι) :
    (D.gluedLocalIso i).inv ≫ (D.relativeGluingData.toBase ⁻¹ᵁ D.U i).ι =
      colimit.ι D.relativeGluingData.functor i := by
  simpa only [gluedLocalIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    pullbackRestrictIsoRestrict_hom_ι, relativeGluingData, basisOpenCover] using
      (D.relativeGluingData.isPullback_natTrans_ι_toBase i).flip.isoPullback_hom_fst

@[reassoc (attr := simp)]
theorem gluedLocalIso_inv_over (i : D.ι) :
    (D.gluedLocalIso i).inv ≫ D.relativeGluingData.toBase ∣_ D.U i = D.f i := by
  simpa only [gluedLocalIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    pullbackRestrictIsoRestrict_hom_morphismRestrict, relativeGluingData, basisOpenCover] using
      (D.relativeGluingData.isPullback_natTrans_ι_toBase i).flip.isoPullback_hom_snd

/-- Glue a small basis-indexed datum using mathlib's relative gluing colimit. The local
identifications are derived from the pullback squares of that construction, including both
their base compatibility and their compatibility with all basis inclusions. -/
@[stacks 01LH]
def Realization.glue : D.Realization where
  Y := D.relativeGluingData.glued
  toBase := D.relativeGluingData.toBase
  localIso := D.gluedLocalIso
  localIso_hom_over i := by
    apply (cancel_epi (D.gluedLocalIso i).inv).1
    simp
  localTransition {i j} hij := by
    apply (cancel_mono (D.gluedLocalIso j).inv).1
    apply (cancel_mono (D.relativeGluingData.toBase ⁻¹ᵁ D.U j).ι).1
    calc
      _ = (D.gluedLocalIso i).inv ≫ (D.relativeGluingData.toBase ⁻¹ᵁ D.U i).ι := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]
      _ = colimit.ι D.relativeGluingData.functor i := D.gluedLocalIso_inv_ι i
      _ = D.rho hij ≫ colimit.ι D.relativeGluingData.functor j :=
        (colimit.w D.relativeGluingData.functor (@homOfLE D.ι (basisIndexPreorder D) i j hij)).symm
      _ = _ := by rw [Category.assoc, D.gluedLocalIso_inv_ι j]

end Construction

namespace Realization

/-- A pullback-compatible basis-indexed scheme gluing datum admits an equipped realization over
`S`. -/
@[stacks 01LH]
theorem nonempty (D : BasisSchemeGluing S) : Nonempty D.Realization := sorry

/-- Between any two equipped realizations there is a unique isomorphism over `S` that intertwines
their chosen local identifications. -/
@[stacks 01LH]
theorem existsUniqueIso (R R' : D.Realization) :
    ∃ e : D.RealizationIso R R', ∀ e' : D.RealizationIso R R', e' = e := sorry

end Realization

end BasisSchemeGluing

end AlgebraicGeometry.Scheme
