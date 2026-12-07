module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Sites.Sieves
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood.Transition
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Completion

/-!
# Completion of an algebraic space along a closed subspace

The completion `completionAlongSubspace i` of an algebraic space `X` along a
closed immersion `i : Z ⟶ X` is the fppf sheaf of morphisms into `X` that
fppf-locally factor through some infinitesimal neighbourhood
`Hom.InfinitesimalNeighbourhood.space i n = V(I^{n+1})`. This is the colimit of
the nested closed subspaces `Z_n` in fppf sheaves, not the presheaf of morphisms
that factor through a single neighbourhood globally.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TypeCat
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A Yoneda section of `X` factors through the `n`th infinitesimal neighbourhood
of a closed immersion `i : Z ⟶ X` when it lifts along
`Hom.InfinitesimalNeighbourhood.toAmbient i n`. -/
def factorsThroughNeighbourhood {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ) {U : (Over S)ᵒᵖ}
    (x : X.functorOfPoints.obj U) : Prop :=
  ∃ y : (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints.obj U,
    (Hom.InfinitesimalNeighbourhood.toAmbient i n).app U y = x

/-- Factoring through the `n`th infinitesimal neighbourhood means lifting along
`Hom.InfinitesimalNeighbourhood.toAmbient i n`. -/
theorem factorsThroughNeighbourhood_iff {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ) {U : (Over S)ᵒᵖ}
    (x : X.functorOfPoints.obj U) :
    factorsThroughNeighbourhood i n x ↔
      ∃ y : (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints.obj U,
        (Hom.InfinitesimalNeighbourhood.toAmbient i n).app U y = x :=
  Iff.rfl

/-- The image of a section of the `n`th infinitesimal neighbourhood under
`Hom.InfinitesimalNeighbourhood.toAmbient i n` factors through that
neighbourhood. -/
theorem factorsThroughNeighbourhood_toAmbient {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ)
    {U : (Over S)ᵒᵖ}
    (y : (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints.obj U) :
    factorsThroughNeighbourhood i n
      ((Hom.InfinitesimalNeighbourhood.toAmbient i n).app U y) :=
  ⟨y, rfl⟩

/-- Factoring through an infinitesimal neighbourhood is stable under
precomposition with a morphism of schemes over `S`. -/
theorem factorsThroughNeighbourhood_map {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ) {U V : (Over S)ᵒᵖ} (φ : U ⟶ V)
    {x : X.functorOfPoints.obj U} (hx : factorsThroughNeighbourhood i n x) :
    factorsThroughNeighbourhood i n (X.functorOfPoints.map φ x) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨(Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints.map φ y,
    (Hom.InfinitesimalNeighbourhood.toAmbient i n).naturality_apply φ y⟩

/-- A Yoneda section of `X` fppf-locally factors through some infinitesimal
neighbourhood of `i` when it does so after restriction along an fppf cover. -/
def fppfLocallyFactorsThroughNeighbourhood {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] {U : (Over S)ᵒᵖ}
    (x : X.functorOfPoints.obj U) : Prop :=
  ∃ (ι : Type u) (cover : ι → Over S) (π : (j : ι) → cover j ⟶ U.unop),
    Sieve.ofArrows cover π ∈ Scheme.fppfTopology.over S U.unop ∧
      ∀ j, ∃ n, factorsThroughNeighbourhood i n
        (X.functorOfPoints.map (π j).op x)

/-- Fppf-local factorization is equivalent to factorization through neighbourhoods
on a covering family, with the neighbourhood allowed to vary over the cover. -/
theorem fppfLocallyFactorsThroughNeighbourhood_iff {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] {U : (Over S)ᵒᵖ}
    (x : X.functorOfPoints.obj U) :
    fppfLocallyFactorsThroughNeighbourhood i x ↔
      ∃ (ι : Type u) (cover : ι → Over S) (π : (j : ι) → cover j ⟶ U.unop),
        Sieve.ofArrows cover π ∈ Scheme.fppfTopology.over S U.unop ∧
          ∀ j, ∃ n, factorsThroughNeighbourhood i n
            (X.functorOfPoints.map (π j).op x) :=
  Iff.rfl

/-- A section that factors through some infinitesimal neighbourhood fppf-locally
factors through a neighbourhood. -/
theorem fppfLocallyFactorsThroughNeighbourhood.of_stage {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] {U : (Over S)ᵒᵖ}
    {x : X.functorOfPoints.obj U} (hx : ∃ n, factorsThroughNeighbourhood i n x) :
    fppfLocallyFactorsThroughNeighbourhood i x := by
  refine ⟨PUnit, fun _ => U.unop, fun _ => 𝟙 _, ?_, ?_⟩
  · apply (Scheme.fppfTopology.over S).covering_of_eq_top
    apply Sieve.id_mem_iff_eq_top.mp
    exact Sieve.ofArrows_mk _ _ PUnit.unit
  · intro j
    simpa using hx

/-- Fppf-local factoring through an infinitesimal neighbourhood is stable under
precomposition with a morphism of schemes over `S`. -/
theorem fppfLocallyFactorsThroughNeighbourhood_map {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    {U V : (Over S)ᵒᵖ} (φ : U ⟶ V) {x : X.functorOfPoints.obj U}
    (hx : fppfLocallyFactorsThroughNeighbourhood i x) :
    fppfLocallyFactorsThroughNeighbourhood i (X.functorOfPoints.map φ x) := by
  obtain ⟨ι, cover, π, hcover, hstage⟩ := hx
  refine ⟨ι, fun j => pullback φ.unop (π j),
    fun j => pullback.fst φ.unop (π j), ?_, ?_⟩
  · rw [Sieve.ofArrows_eq_pullback_of_isPullback π
      (fun j => IsPullback.of_hasPullback φ.unop (π j))]
    exact (Scheme.fppfTopology.over S).pullback_stable φ.unop hcover
  · intro j
    obtain ⟨n, hn⟩ := hstage j
    refine ⟨n, ?_⟩
    have he : (π j).op ≫ (pullback.snd φ.unop (π j)).op =
        φ ≫ (pullback.fst φ.unop (π j)).op := by
      simpa only [op_comp, Quiver.Hom.op_unop] using
        congrArg Quiver.Hom.op
          (pullback.condition (f := φ.unop) (g := π j)).symm
    have h := factorsThroughNeighbourhood_map i n
      (pullback.snd φ.unop (π j)).op hn
    rw [← X.functorOfPoints.map_comp_apply, he,
      X.functorOfPoints.map_comp_apply] at h
    exact h

/-- The completion of an algebraic space `X` along a closed subspace given by a
closed immersion `i : Z ⟶ X`, as the fppf sheaf of morphisms into `X` that
fppf-locally factor through some infinitesimal neighbourhood of `i`. -/
def completionAlongSubspace {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] : (Over S)ᵒᵖ ⥤ Type u where
  obj U :=
    { x : X.functorOfPoints.obj U // fppfLocallyFactorsThroughNeighbourhood i x }
  map φ :=
    ofHom fun x ↦
      ⟨X.functorOfPoints.map φ (Subtype.val x),
        fppfLocallyFactorsThroughNeighbourhood_map i φ x.property⟩
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change X.functorOfPoints.map (𝟙 U) x.val = x.val
    rw [X.functorOfPoints.map_id]
    rfl
  map_comp φ ψ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change X.functorOfPoints.map (φ ≫ ψ) x.val =
      X.functorOfPoints.map ψ (X.functorOfPoints.map φ x.val)
    rw [X.functorOfPoints.map_comp]
    rfl

/-- Sections of `completionAlongSubspace i` over `U` are the sections of
`X.functorOfPoints` that fppf-locally factor through some infinitesimal
neighbourhood of `i`. -/
theorem completionAlongSubspace_eq {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (U : (Over S)ᵒᵖ) :
    (completionAlongSubspace i).obj U =
      { x : X.functorOfPoints.obj U //
        fppfLocallyFactorsThroughNeighbourhood i x } :=
  rfl

/-- Membership in a subfunctor's fppf sheafification can be witnessed by a
covering family indexed in the scheme universe. -/
theorem mem_sheafify_iff_small_fppf_family {S : Scheme.{u}}
    {F : (Over S)ᵒᵖ ⥤ Type u} (G : Subfunctor F) {U : (Over S)ᵒᵖ}
    (x : F.obj U) :
    x ∈ (G.sheafify (Scheme.fppfTopology.over S)).obj U ↔
      ∃ (ι : Type u) (cover : ι → Over S) (π : (j : ι) → cover j ⟶ U.unop),
        Sieve.ofArrows cover π ∈ Scheme.fppfTopology.over S U.unop ∧
          ∀ j, F.map (π j).op x ∈ G.obj (op (cover j)) := by
  constructor
  · intro hx
    change G.sieveOfSection x ∈ (Scheme.fppfTopology.over S) U.unop at hx
    rw [GrothendieckTopology.mem_over_iff] at hx
    obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hx
    refine ⟨𝒰.I₀, fun j => Over.mk (𝒰.f j ≫ U.unop.hom),
      fun j => Over.homMk (𝒰.f j), ?_, ?_⟩
    · rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
      exact 𝒰.mem_grothendieckTopology
    · intro j
      exact (Sieve.overEquiv_iff _ _).1 (h𝒰 _ _ (Presieve.ofArrows.mk j))
  · rintro ⟨ι, cover, π, hcover, hmem⟩
    change G.sieveOfSection x ∈ (Scheme.fppfTopology.over S) U.unop
    apply (Scheme.fppfTopology.over S).superset_covering ?_ hcover
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro V f ⟨j⟩
    exact hmem j

/-- The local neighbourhood predicate is membership in the sheafification of
the union of the images of the named neighbourhood inclusions. -/
theorem fppfLocallyFactorsThroughNeighbourhood_iff_mem_range_sheafify
    {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    {U : (Over S)ᵒᵖ} (x : X.functorOfPoints.obj U) :
    fppfLocallyFactorsThroughNeighbourhood i x ↔
      x ∈ ((⨆ n, Subfunctor.range (Hom.InfinitesimalNeighbourhood.toAmbient i n)).sheafify
        (Scheme.fppfTopology.over S)).obj U := by
  rw [mem_sheafify_iff_small_fppf_family]
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  rfl

/-- The completion along a closed subspace is an fppf sheaf on schemes over `S`. -/
theorem isSheaf_completionAlongSubspace {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (completionAlongSubspace i) := by
  let G := (⨆ n, Subfunctor.range (Hom.InfinitesimalNeighbourhood.toAmbient i n)).sheafify
    (Scheme.fppfTopology.over S)
  let e : completionAlongSubspace i ≅ G.toFunctor :=
    { hom :=
        { app := fun U => ofHom fun x =>
            ⟨x.val, (fppfLocallyFactorsThroughNeighbourhood_iff_mem_range_sheafify i x.val).1
              x.property⟩
          naturality := by intros; rfl }
      inv :=
        { app := fun U => ofHom fun x =>
            ⟨x.val, (fppfLocallyFactorsThroughNeighbourhood_iff_mem_range_sheafify i x.val).2
              x.property⟩
          naturality := by intros; rfl }
      hom_inv_id := by
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        rfl
      inv_hom_id := by
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        rfl }
  apply (Presheaf.isSheaf_of_iso_iff e).2
  rw [isSheaf_iff_isSheaf_of_type]
  exact Subfunctor.sheafify_isSheaf _
    ((isSheaf_iff_isSheaf_of_type _ _).1 X.isSheaf)

/-- The completion of an algebraic space along a closed subspace is a formal
algebraic space. -/
instance instIsFormalAlgebraicSpace_completionAlongSubspace {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] :
    FormalAlgebraicSpace.IsFormalAlgebraicSpace (completionAlongSubspace i) :=
  sorry

/-- The coequalizer size condition: there exist objects `U`, `R` of `(Sch/S)_fppf`
and fppf-locally surjective maps from their representables onto the completion
and onto the fibre product of that atlas with itself. -/
theorem exists_presentation_completionAlongSubspace {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] :
    ∃ (U R : Over S) (π : yoneda.obj U ⟶ completionAlongSubspace i)
      (σ : yoneda.obj R ⟶ pullback π π),
        Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) π ∧
          Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) σ :=
  FormalAlgebraicSpace.IsFormalAlgebraicSpace.exists_presentation

namespace completionAlongSubspace

/-- The canonical morphism `completionAlongSubspace i ⟶ X.functorOfPoints` from
the completion along the closed subspace. -/
def ι {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] :
    completionAlongSubspace i ⟶ X.functorOfPoints where
  app _ := ofHom Subtype.val
  naturality := by
    intro U V φ
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- Components of `ι i` are the subtype projections of
`completionAlongSubspace i`. -/
theorem ι_app {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] (U : (Over S)ᵒᵖ) :
    (ι i).app U = ofHom Subtype.val :=
  rfl

/-- The inclusion of the completion into its ambient functor is a monomorphism. -/
theorem mono_ι {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] : Mono (ι i) := by
  letI : ∀ U, Mono ((ι i).app U) := fun U =>
    (CategoryTheory.mono_iff_injective _).2 Subtype.val_injective
  exact NatTrans.mono_of_mono_app (ι i)

/-- A Yoneda section of `X` fppf-locally factors through some infinitesimal
neighbourhood of `i` if and only if it lifts through `ι i`. -/
theorem exists_lift {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] {U : (Over S)ᵒᵖ} (x : X.functorOfPoints.obj U) :
    fppfLocallyFactorsThroughNeighbourhood i x ↔ ∃ y, (ι i).app U y = x := by
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.property

/-- The canonical morphism from the `n`th infinitesimal neighbourhood of a closed
immersion into the formal completion along that closed subspace. -/
def fromStage {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] (n : ℕ) :
    (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints ⟶
      completionAlongSubspace i where
  app U :=
    ofHom fun y ↦
      ⟨(Hom.InfinitesimalNeighbourhood.toAmbient i n).app U y,
        fppfLocallyFactorsThroughNeighbourhood.of_stage i
          ⟨n, factorsThroughNeighbourhood_toAmbient i n y⟩⟩
  naturality := by
    intro U V φ
    apply ConcreteCategory.hom_ext
    intro y
    apply Subtype.ext
    exact (Hom.InfinitesimalNeighbourhood.toAmbient i n).naturality_apply φ y

/-- Postcomposing `fromStage i n` with `ι i` recovers the neighbourhood inclusion
into `X`. -/
theorem fromStage_comp {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] (n : ℕ) :
    fromStage i n ≫ ι i = Hom.InfinitesimalNeighbourhood.toAmbient i n := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro y
  rfl

/-- Neighbourhood transitions are compatible with the cocone maps
`fromStage i n`. -/
theorem fromStage_comp_transition {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] {n m : ℕ} (h : n ≤ m) :
    NatTrans.vcomp (Hom.InfinitesimalNeighbourhood.transition i h)
      (fromStage i m) = fromStage i n := by
  letI := mono_ι i
  apply (cancel_mono (ι i)).1
  exact (Category.assoc (obj := (Over S)ᵒᵖ ⥤ Type u)
      (Hom.InfinitesimalNeighbourhood.transition i h) (fromStage i m) (ι i)).trans
    ((congrArg
      (fun τ : (Hom.InfinitesimalNeighbourhood.space i m).functorOfPoints ⟶
        X.functorOfPoints => NatTrans.vcomp (Hom.InfinitesimalNeighbourhood.transition i h) τ)
      (fromStage_comp i m)).trans
      ((Hom.InfinitesimalNeighbourhood.transition_comp_toAmbient i h).trans
        (fromStage_comp i n).symm))

end completionAlongSubspace

/-- The directed system of infinitesimal neighbourhoods of a closed immersion,
as functors of points. -/
def neighbourhoodSystem {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] : ℕ ⥤ (Over S)ᵒᵖ ⥤ Type u where
  obj n := (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints
  map f := Hom.InfinitesimalNeighbourhood.transition i (leOfHom f)
  map_id n := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl
  map_comp {n m k} f g := by
    apply (cancel_mono (subschemeι (Hom.InfinitesimalNeighbourhood.ideal i k))).1
    change Hom.InfinitesimalNeighbourhood.transition i _ ≫ subschemeι _ =
      (Hom.InfinitesimalNeighbourhood.transition i _ ≫
        Hom.InfinitesimalNeighbourhood.transition i _) ≫ subschemeι _
    exact (inclusion_subschemeι
      (Hom.InfinitesimalNeighbourhood.ideal_le_of_le i (leOfHom (f ≫ g)))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg
          (fun t ↦ Hom.InfinitesimalNeighbourhood.transition i (leOfHom f) ≫ t)
          (inclusion_subschemeι
            (Hom.InfinitesimalNeighbourhood.ideal_le_of_le i (leOfHom g)))).trans
          (inclusion_subschemeι
            (Hom.InfinitesimalNeighbourhood.ideal_le_of_le i (leOfHom f))))).symm

/-- Objects of `neighbourhoodSystem i` are the functors of points of the
infinitesimal neighbourhoods of `i`. -/
theorem neighbourhoodSystem_obj {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ) :
    (neighbourhoodSystem i).obj n =
      (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints :=
  rfl

/-- The cocone of infinitesimal neighbourhoods with vertex
`completionAlongSubspace i`. -/
def fromStageCocone {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] : Cocone (neighbourhoodSystem i) where
  pt := completionAlongSubspace i
  ι :=
    { app := fun n ↦ completionAlongSubspace.fromStage i n
      naturality := by
        intro n m f
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        intro y
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (completionAlongSubspace.fromStage_comp_transition i (leOfHom f)) U) y }

/-- Components of `fromStageCocone i` are the morphisms
`completionAlongSubspace.fromStage i n`. -/
theorem fromStageCocone_ι {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ) :
    (fromStageCocone i).ι.app n = completionAlongSubspace.fromStage i n :=
  rfl

/-- A morphism from `completionAlongSubspace i` to an fppf sheaf is uniquely
determined by a compatible family of morphisms from the infinitesimal
neighbourhoods, so the completion is the colimit of the `Z_n` in fppf sheaves. -/
theorem existsUnique_desc_completionAlongSubspace {S : Scheme.{u}}
    {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    {F : (Over S)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
    (f : (n : ℕ) →
      (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints ⟶ F)
    (hf : ∀ {n m : ℕ} (h : n ≤ m),
      NatTrans.vcomp (Hom.InfinitesimalNeighbourhood.transition i h) (f m) =
        f n) :
    ∃! g : completionAlongSubspace i ⟶ F,
      ∀ n, completionAlongSubspace.fromStage i n ≫ g = f n :=
  sorry

/-- On test objects, `completionAlongSubspace.fromStage i n` is the image of
`Hom.InfinitesimalNeighbourhood.toAmbient i n` in the completion. -/
theorem completionAlongSubspace.fromStage_app {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] (n : ℕ) (U : (Over S)ᵒᵖ)
    (y : (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints.obj U) :
    (completionAlongSubspace.ι i).app U ((completionAlongSubspace.fromStage i n).app U y) =
      (Hom.InfinitesimalNeighbourhood.toAmbient i n).app U y :=
  rfl



/-- Factorization through the named infinitesimal neighbourhood is the represented
pullback kernel-power condition used by the generic completion. -/
theorem factorsThroughNeighbourhood_iff_inStage
    {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    (n : ℕ) {U : (Over S)ᵒᵖ} (x : X.functorOfPoints.obj U) :
    factorsThroughNeighbourhood i n x ↔
      Completion.inStage (i : Z.functorOfPoints ⟶ X.functorOfPoints) n
        (U := Opposite.unop U) x := sorry

/-- Fppf-local factorization describes membership in the generic sheafified union.
The stage may vary over the cover. -/
theorem fppfLocallyFactorsThroughNeighbourhood_iff_mem_completion
    {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]
    {U : (Over S)ᵒᵖ} (x : X.functorOfPoints.obj U) :
    fppfLocallyFactorsThroughNeighbourhood i x ↔
      x ∈ (Completion.subfunctor (i : Z.functorOfPoints ⟶ X.functorOfPoints)).obj U := by
  rw [Completion.subfunctor, mem_sheafify_iff_small_fppf_family]
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Completion.mem_stage_iff,
    ← factorsThroughNeighbourhood_iff_inStage]
  rfl

/-- The two presentations of completion have the same underlying ambient sections.
Both directions preserve the section and only transport its membership proof. -/
def completionAlongSubspaceIsoGeneric
    {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] :
    completionAlongSubspace i ≅
      (Completion.subfunctor (i : Z.functorOfPoints ⟶ X.functorOfPoints)).toFunctor where
  hom :=
    { app := fun U => ofHom fun x =>
        ⟨x.val, (fppfLocallyFactorsThroughNeighbourhood_iff_mem_completion i x.val).1 x.property⟩
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        rfl }
  inv :=
    { app := fun U => ofHom fun x =>
        ⟨x.val, (fppfLocallyFactorsThroughNeighbourhood_iff_mem_completion i x.val).2 x.property⟩
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl

/-- The comparison preserves the inclusion into the ambient functor. -/
theorem completionAlongSubspaceIsoGeneric_hom_comp_ι
    {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i] :
    (completionAlongSubspaceIsoGeneric i).hom ≫
      (Completion.subfunctor (i : Z.functorOfPoints ⟶ X.functorOfPoints)).ι =
        completionAlongSubspace.ι i := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/- The named infinitesimal stage mapped into the generic completion owner. -/
def fromNamedStage {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] (n : ℕ) :
    (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints ⟶
      (Completion.subfunctor (i : Z.functorOfPoints ⟶ X.functorOfPoints)).toFunctor :=
  completionAlongSubspace.fromStage i n ≫ (completionAlongSubspaceIsoGeneric i).hom

theorem fromNamedStage_comp_ι {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] (n : ℕ) :
    fromNamedStage i n ≫ (Completion.subfunctor
      (i : Z.functorOfPoints ⟶ X.functorOfPoints)).ι =
      Hom.InfinitesimalNeighbourhood.toAmbient i n := by
  rw [fromNamedStage, Category.assoc, completionAlongSubspaceIsoGeneric_hom_comp_ι]
  exact completionAlongSubspace.fromStage_comp i n

theorem fromNamedStage_comp_transition {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] {n m : ℕ} (h : n ≤ m) :
    NatTrans.vcomp (Hom.InfinitesimalNeighbourhood.transition i h) (fromNamedStage i m) =
      fromNamedStage i n := by
  exact congrArg
    (fun τ : (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints ⟶
      completionAlongSubspace i => NatTrans.vcomp τ (completionAlongSubspaceIsoGeneric i).hom)
    (completionAlongSubspace.fromStage_comp_transition i h)

def fromNamedStageCocone {S : Scheme.{u}} {X Z : AlgebraicSpace S} (i : Z ⟶ X)
    [IsClosedImmersion i] : Cocone (neighbourhoodSystem i) :=
  (fromStageCocone i).extend (completionAlongSubspaceIsoGeneric i).hom

theorem fromNamedStageCocone_ι {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ) :
    (fromNamedStageCocone i).ι.app n = fromNamedStage i n := rfl

theorem existsUnique_desc_genericCompletion {S : Scheme.{u}} {X Z : AlgebraicSpace S}
    (i : Z ⟶ X) [IsClosedImmersion i] {F : (Over S)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (Scheme.fppfTopology.over S) F)
    (f : (n : ℕ) → (Hom.InfinitesimalNeighbourhood.space i n).functorOfPoints ⟶ F)
    (hf : ∀ {n m : ℕ} (h : n ≤ m),
      NatTrans.vcomp (Hom.InfinitesimalNeighbourhood.transition i h) (f m) = f n) :
    ∃! g : (Completion.subfunctor (i : Z.functorOfPoints ⟶ X.functorOfPoints)).toFunctor ⟶ F,
      ∀ n, fromNamedStage i n ≫ g = f n := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_desc_completionAlongSubspace i hF f hf
  refine ⟨(completionAlongSubspaceIsoGeneric i).inv ≫ g, ?_, ?_⟩
  · intro n
    dsimp only [fromNamedStage]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hg n
  · intro h hh
    have e : (completionAlongSubspaceIsoGeneric i).hom ≫ h = g :=
      huniq _ (by intro n; rw [← Category.assoc]; exact hh n)
    calc
      h = (completionAlongSubspaceIsoGeneric i).inv ≫
        ((completionAlongSubspaceIsoGeneric i).hom ≫ h) := by simp
      _ = (completionAlongSubspaceIsoGeneric i).inv ≫ g := congrArg _ e

end AlgebraicGeometry.AlgebraicSpace
