module

public import Mathlib.Data.List.TFAE
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtalePrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-!
# Locality criteria for morphism properties of algebraic spaces

The criteria are predicates on an arbitrary morphism property. Scheme-square
criteria use a scheme property and its existing lift `AlgebraicSpace.etaleLocal`.
The TFAE theorems keep arbitrary base change separate from étale locality:
étale locality alone does not imply stability under arbitrary base change.

The scheme-square comparison is Stacks, Tag 03MJ,
`tex/spaces-morphisms.tex:4085–4217`. The base-change and Zariski refinements
abstract the arguments of Tags 040Y and 03MM,
`tex/spaces-morphisms.tex:4398–4461,5834–5876`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty Limits

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Locality.Criteria

/-- Every scheme base change has `P`.
Stacks, Tags 040Y (3), 03MM (3), `tex/spaces-morphisms.tex:4405–4406,5841–5842`. -/
def forallScheme {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y), P (pullbackAlongScheme.snd f g)

/-- Every affine-scheme base change has `P`.
Stacks, Tags 040Y (4), 03MM (4), `tex/spaces-morphisms.tex:4407–4408,5843–5844`. -/
def forallAffine {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
    AlgebraicGeometry.IsAffine Z.left → P (pullbackAlongScheme.snd f g)

/-- The scheme criterion expressed using every presentation of a pullback.
Stacks, Tag 03M4 (2), `tex/spaces-morphisms.tex:1996–1998`. -/
def forallSchemeIsPullback {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} {W : AlgebraicSpace S} {g : ofOver Z ⟶ Y}
    {pZ : W ⟶ ofOver Z} {pX : W ⟶ X},
    IsPullback pZ pX g f → P pZ

/-- The affine criterion expressed using every presentation of a pullback.
Stacks, Tag 03L3 (2), `tex/decent-spaces.tex:3952–3953`. -/
def forallAffineIsPullback {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} [AlgebraicGeometry.IsAffine Z.left] {W : AlgebraicSpace S}
    {g : ofOver Z ⟶ Y} {pZ : W ⟶ ofOver Z} {pX : W ⟶ X},
    IsPullback pZ pX g f → P pZ

/-- Every scheme-valued pullback has an apex satisfying the object property `Q`.
Stacks, Tag 03KZ, `tex/decent-spaces.tex:3673–3685`. -/
def forallSchemeObject {S : Scheme.{u}} (Q : AlgebraicSpace S → Prop) :
    MorphismProperty (AlgebraicSpace S) :=
  fun X Y f ↦ ∀ {Z : Over S} {W : AlgebraicSpace S} {g : ofOver Z ⟶ Y}
    {pZ : W ⟶ ofOver Z} {pX : W ⟶ X}, IsPullback pZ pX g f → Q W

/-- Every affine-scheme-valued pullback has an apex satisfying `Q`.
Stacks, Tag 03L3 (3), `tex/decent-spaces.tex:3954–3955`. -/
def forallAffineObject {S : Scheme.{u}} (Q : AlgebraicSpace S → Prop)
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} [AlgebraicGeometry.IsAffine Z.left] {W : AlgebraicSpace S}
    {g : ofOver Z ⟶ Y} {pZ : W ⟶ ofOver Z} {pX : W ⟶ X},
    IsPullback pZ pX g f → Q W

/-- Every étale pullback from an affine scheme has apex satisfying `Q`.
This only tests target charts, and imposes no source-locality condition.
Stacks, Tag 03WG (3), `tex/spaces-morphisms.tex:3699–3700`. -/
def forallAffineEtaleObject {S : Scheme.{u}} (Q : AlgebraicSpace S → Prop)
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∀ {V : Over S} [AlgebraicGeometry.IsAffine V.left] {W : AlgebraicSpace S}
    {g : ofOver V ⟶ Y} {pV : W ⟶ ofOver V} {pX : W ⟶ X},
    Etale g → IsPullback pV pX g f → Q W

/-- A single Zariski covering of the target has `P` on every inverse-image
projection. Unlike `existsZariskiCover`, this imposes no source covering.
Stacks, Tag 03L3 (4), `tex/decent-spaces.tex:3956–3957`. -/
def existsZariskiCoverOnTarget {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ (𝒰 : ZariskiCover.{u, v} Y),
    ∀ i {W : AlgebraicSpace S} {pYi : W ⟶ 𝒰.X i} {pX : W ⟶ X},
      IsPullback pYi pX (𝒰.f i) f → P pYi

/-- A surjective scheme morphism to the target has `P` on every pullback
projection. No étaleness or representability hypothesis on `f` is required.
Stacks, Tag 03MX (4), `tex/spaces-morphisms.tex:3604–3605`. -/
def existsSchemeSurjectiveOnTarget {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ (Z : Over S) (ψ : ofOver Z ⟶ Y), Surjective ψ ∧
    ∀ {W : AlgebraicSpace S} {pZ : W ⟶ ofOver Z} {pX : W ⟶ X},
      IsPullback pZ pX ψ f → P pZ

/-- Some surjective étale scheme atlas of the target gives a base change with `P`.
Stacks, Tags 040Y (5), 03MM (5), `tex/spaces-morphisms.tex:4409–4410,5845–5846`. -/
def existsSurjectiveEtaleTarget {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ (V : Over S) (b : ofOver V ⟶ Y),
    (over (@AlgebraicGeometry.Etale)).presheaf b ∧
      Surjective b ∧ P (pullbackAlongScheme.snd f b)

/-- Some surjective étale scheme atlas of the source gives a composite with `P`.
Stacks, Tags 040Y (6), 03MM (6), `tex/spaces-morphisms.tex:4411–4413,5847–5849`. -/
def existsSurjectiveEtaleSource {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ (U : Over S) (φ : ofOver U ⟶ X),
    (over (@AlgebraicGeometry.Etale)).presheaf φ ∧ Surjective φ ∧ P (φ ≫ f)

/-- The universal étale scheme-square criterion is the existing canonical lift.
Stacks, Tag 03MJ (1), `tex/spaces-morphisms.tex:4097–4116`. -/
abbrev forallEtaleSquare {S : Scheme.{u}} (Q : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  etaleLocal Q f

/-- Some étale scheme square has surjective source leg and top arrow with `Q`.
Surjectivity of the target leg is not required.
Stacks, Tag 03MJ (2), `tex/spaces-morphisms.tex:4097–4118`. -/
def existsEtaleSquare {S : Scheme.{u}} (Q : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∃ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V),
    (over (@AlgebraicGeometry.Etale)).presheaf a ∧
      (over (@AlgebraicGeometry.Etale)).presheaf b ∧
        a ≫ f = ofOverMap h ≫ b ∧ Surjective a ∧ Q h.left

/-- Zariski coverings of the target and its full inverse images have pieces with `P`.
The range equality specifies the entire inverse image, including empty ones.
Stacks, Tags 040Y (9), 03MM (9), `tex/spaces-morphisms.tex:4432–4434,5868–5870`. -/
def existsZariskiCover {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∃ 𝒱 : ZariskiCover.{u, v} Y, ∀ i : 𝒱.I₀,
    ∃ (Xi : AlgebraicSpace S) (ι : Xi ⟶ X) (_ : IsOpenImmersion ι)
      (𝒰 : ZariskiCover.{u, v} Xi) (h : ∀ j, 𝒰.X j ⟶ 𝒱.X i),
      (∀ j, 𝒰.f j ≫ ι ≫ f = h j ≫ 𝒱.f i) ∧
        (∀ j, P (h j)) ∧
          Set.range (Points.map ι) =
            (Points.map f) ⁻¹' Set.range (Points.map (𝒱.f i))

/-- Some target cover for `K` has base-change projections with `P`.
Stacks, Tag 0CG1 (e), `additional-sources-1.md:194072–194073`, for smooth `K`;
the predicate itself makes sense for any precoverage. -/
def existsCoverOnTarget {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    (K : Precoverage (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ 𝒰 : K.ZeroHypercover.{u} Y, ∀ i : 𝒰.I₀, P (pullback.snd f (𝒰.f i))

/-- Some source cover for `K` has composites with `P`.
Stacks, Tag 0CG1 (f), `additional-sources-1.md:194074–194075`, for étale `K`;
the predicate itself makes sense for any precoverage. -/
def existsCoverOnSource {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    (K : Precoverage (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ 𝒰 : K.ZeroHypercover.{u} X, ∀ i : 𝒰.I₀, P (𝒰.f i ≫ f)

/-- A surjective étale scheme atlas of the target has `P` on every pullback
projection. This is the presentation-independent version of
`existsSurjectiveEtaleTarget`.
Stacks, Tag 03MM (5), `tex/spaces-morphisms.tex:5845–5846`. -/
def existsEtaleOnTarget {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∃ (V : Over S) (b : ofOver V ⟶ Y), Etale b ∧ Surjective b ∧
    ∀ {W : AlgebraicSpace S} {pV : W ⟶ ofOver V} {pX : W ⟶ X},
      IsPullback pV pX b f → P pV

/-- A surjective étale scheme atlas of the source has composite with `P`.
This uses algebraic-space étaleness, retaining the presentation-independent
interface rather than identifying it definitionally with represented étaleness.
Stacks, Tag 03MF (5), `tex/spaces-morphisms.tex:645–647`. -/
def existsEtaleOnSource {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∃ (U : Over S) (φ : ofOver U ⟶ X), Etale φ ∧ Surjective φ ∧ P (φ ≫ f)

/-- A commutative square with two surjective étale scheme atlases and top
algebraic-space arrow satisfying `P`. Both vertical arrows are surjective;
this differs from `existsEtaleSquare`, which tests a scheme property and does
not require the target leg to be surjective.
Stacks, Tag 03MF (6), `tex/spaces-morphisms.tex:648–656`. -/
def existsSurjectiveEtaleSquare {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ (U V : Over S) (φ : ofOver U ⟶ X) (ψ : ofOver V ⟶ Y)
    (h : ofOver U ⟶ ofOver V),
    CommSq h φ ψ f ∧ Etale φ ∧ Surjective φ ∧ Etale ψ ∧ Surjective ψ ∧ P h

/-- The chosen and arbitrary pullback formulations agree for an
isomorphism-invariant property. The right side uses the named generic owner
so that presentation-independent facades share this interface.
Stacks, Tags 040Y (3), 03MM (3), `tex/spaces-morphisms.tex:4405–4406,5841–5842`. -/
theorem forallScheme_iff_isPullback {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) [P.RespectsIso]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    forallScheme P f ↔ forallSchemeIsPullback P f := by
  constructor
  · intro h Z W g pZ pX sq
    let e := sq.isoIsPullback _ _ (pullbackAlongScheme.isPullback f g).flip
    have he : e.hom ≫ pullbackAlongScheme.snd f g = pZ :=
      sq.isoIsPullback_hom_fst _ _ (pullbackAlongScheme.isPullback f g).flip
    rw [← he]
    exact (P.cancel_left_of_respectsIso _ _).mpr (h g)
  · intro h Z g
    exact h (pullbackAlongScheme.isPullback f g).flip

/-- Chosen and arbitrary affine pullbacks agree for an isomorphism-invariant
property. No source or target locality is needed for this comparison. -/
theorem forallAffine_iff_isPullback {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) [P.RespectsIso]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    forallAffine P f ↔ forallAffineIsPullback P f := by
  constructor
  · intro h Z hZ W g pZ pX sq
    let e := sq.isoIsPullback _ _ (pullbackAlongScheme.isPullback f g).flip
    have he : e.hom ≫ pullbackAlongScheme.snd f g = pZ :=
      sq.isoIsPullback_hom_fst _ _ (pullbackAlongScheme.isPullback f g).flip
    rw [← he]
    exact (P.cancel_left_of_respectsIso _ _).mpr (h g hZ)
  · intro h Z g hZ
    letI := hZ
    exact h (pullbackAlongScheme.isPullback f g).flip

/-- The locality argument for relative object properties uses only Zariski
locality of objects and preservation under representable morphisms. In
particular it does not assume étale locality at the source.
Stacks, Tags 03KE, 03KF and 03L3 (1)–(4),
`tex/decent-spaces.tex:828–906,909–920,3945–3980`. -/
theorem relativeObject_tfae {S : Scheme.{u}} (Q : AlgebraicSpace S → Prop)
    (hlocal : ∀ (W : AlgebraicSpace S) (𝒰 : ZariskiCover.{u, u} W),
      (∀ i, Q (𝒰.X i)) → Q W)
    (hrepresentable : ∀ {W V : AlgebraicSpace S} (g : W ⟶ V),
      yoneda.relativelyRepresentable g → Q V → Q W)
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    List.TFAE
      [ forallSchemeObject Q f
      , forallAffineIsPullback (forallSchemeObject Q) f
      , forallAffineObject Q f
      , existsZariskiCoverOnTarget.{u, u} (forallSchemeObject Q) f ] :=
  sorry

/-- Target locality for a precoverage containing the displayed étale covers
implies target locality for the étale precoverage. This only transports descent;
stability under arbitrary base change is supplied separately. -/
theorem isLocalAtTarget_of_etaleCoverings {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) (K : Precoverage (AlgebraicSpace S))
    [P.IsLocalAtTarget K] [P.IsStableUnderBaseChange]
    (hcover : ∀ {Y : AlgebraicSpace S}
      (𝒰 : (@etalePrecoverage S).ZeroHypercover.{u + 1} Y),
      Presieve.ofArrows 𝒰.X 𝒰.f ∈ K Y) :
    P.IsLocalAtTarget (@etalePrecoverage S) := by
  apply IsLocalAtTarget.mk_of_isStableUnderBaseChange
  intro X Y f 𝒰 h
  apply IsLocalAtTarget.of_forall_pullbackSnd (hcover 𝒰)
  intro U g _ hg
  obtain ⟨i⟩ := hg
  exact h i

/-- A target-local property can be tested on a surjective étale scheme atlas.
Source locality is not needed.
Stacks, Tag 03L3 (5), `tex/decent-spaces.tex:3959–3964,3983–4010`. -/
theorem iff_existsEtaleOnTarget {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S))
    [P.IsLocalAtTarget (@etalePrecoverage S)] [P.IsStableUnderBaseChange]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    P f ↔ existsEtaleOnTarget P f :=
  sorry

/-- Target locality and arbitrary base-change stability give scheme, affine,
étale-atlas and single target-Zariski-cover tests. No source locality is assumed;
in particular this applies to affine morphisms.
Stacks, Tag 03WG (2), (4), (5), `tex/spaces-morphisms.tex:3698–3704,3728–3730`,
and Tags 040Y (3), (4), 03MM (3), (4). -/
theorem targetLocal_tfae {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S))
    [P.IsLocalAtTarget (@etalePrecoverage S)] [P.IsStableUnderBaseChange]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    List.TFAE
      [ P f, forallScheme P f, forallAffine P f
      , existsEtaleOnTarget P f, existsZariskiCoverOnTarget.{u, v} P f ] :=
  sorry

/-- Target-local criteria allowing an arbitrary surjective scheme target.
Descent along arbitrary surjections is separate from étale target locality;
no source-locality hypothesis is used.
Stacks, Tag 03MX, `tex/spaces-morphisms.tex:3594–3636`. -/
theorem targetLocal_surjectiveScheme_tfae {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S))
    [P.IsLocalAtTarget (@etalePrecoverage S)] [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective S)]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    List.TFAE [P f, forallScheme P f, forallAffine P f,
      existsSchemeSurjectiveOnTarget P f, existsZariskiCoverOnTarget.{u, v} P f] := by
  have h := targetLocal_tfae.{u, v} P f
  tfae_have 1 ↔ 2 := h.out 0 1
  tfae_have 1 ↔ 3 := h.out 0 2
  tfae_have 1 → 4 := by
    intro hf
    obtain ⟨Z, ψ, _, hψ, _⟩ := (h.out 0 3).mp hf
    exact ⟨Z, ψ, hψ, fun sq ↦ P.of_isPullback sq.flip hf⟩
  tfae_have 4 → 1 := by
    rintro ⟨Z, ψ, hψ, hp⟩
    exact P.of_isPullback_of_descendsAlong
      (pullbackAlongScheme.isPullback f ψ).flip hψ
      (hp (pullbackAlongScheme.isPullback f ψ).flip)
  tfae_have 1 ↔ 5 := h.out 0 4
  tfae_finish

/-- Retain a property-specific comparison (for example, a representable
scheme-morphism condition) in the source-facing target-local criteria.
Only the target atlas and a single target Zariski covering are used. -/
theorem targetLocal_withComparison_tfae {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S))
    [P.IsLocalAtTarget (@etalePrecoverage S)] [P.IsStableUnderBaseChange]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) (R : Prop) (hR : R ↔ P f) :
    List.TFAE [R, P f, existsEtaleOnTarget P f,
      existsZariskiCoverOnTarget.{u, v} P f] := by
  have h := targetLocal_tfae.{u, v} P f
  tfae_have 1 ↔ 2 := hR
  tfae_have 2 ↔ 3 := h.out 0 3
  tfae_have 2 ↔ 4 := h.out 0 4
  tfae_finish

/-- Target-local criteria with scheme and affine tests on arbitrary pullback
presentations. Only target locality and arbitrary base-change stability are used.
Stacks, Tag 03M4 (1)–(5), `tex/spaces-morphisms.tex:1990–2048`. -/
theorem targetLocal_isPullback_tfae {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S))
    [P.IsLocalAtTarget (@etalePrecoverage S)] [P.IsStableUnderBaseChange]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    List.TFAE
      [ P f, forallSchemeIsPullback P f, forallAffineIsPullback P f
      , existsEtaleOnTarget P f, existsZariskiCoverOnTarget.{u, v} P f ] := by
  have h := targetLocal_tfae.{u, v} P f
  rw [forallScheme_iff_isPullback P f, forallAffine_iff_isPullback P f] at h
  exact h

/-- Target-local criteria augmented by source atlases and squares whose two
vertical legs are surjective. In place of source locality, assume composition
stability, membership of surjective étale scheme atlases, and cancellation of
such an atlas on the source. Surjectivity satisfies these assumptions, although
it is not local at the source in the stronger sense used by `tfae`.
Stacks, Tag 03MF (1)–(7), `tex/spaces-morphisms.tex:633–664`. -/
theorem targetLocal_surjectiveEtale_tfae {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S))
    [P.IsLocalAtTarget (@etalePrecoverage S)] [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition]
    (hatlas : ∀ {U : Over S} {Z : AlgebraicSpace S} (a : ofOver U ⟶ Z),
      Etale a → Surjective a → P a)
    (hcancel : ∀ {U : Over S} {Z W : AlgebraicSpace S}
      (a : ofOver U ⟶ Z) (g : Z ⟶ W),
      Etale a → Surjective a → P (a ≫ g) → P g)
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    List.TFAE [P f, forallSchemeIsPullback P f, forallAffineIsPullback P f,
      existsEtaleOnTarget P f, existsEtaleOnSource P f,
      existsSurjectiveEtaleSquare P f, existsZariskiCoverOnTarget.{u, v} P f] := by
  have hbase := targetLocal_isPullback_tfae.{u, v} P f
  -- Only existential witnesses in Prop are used; no chosen atlas data is defined.
  have atlas : ∀ Z : AlgebraicSpace S,
      ∃ (U : Over S) (a : ofOver U ⟶ Z), Etale a ∧ Surjective a := by
    intro Z
    obtain ⟨U, a, ha, hs, _⟩ :=
      ((targetLocal_tfae.{u, u} (⊤ : MorphismProperty (AlgebraicSpace S))
        (𝟙 Z)).out 0 3).mp (by trivial)
    exact ⟨U, a, ha, hs⟩
  have hsource : P f ↔ existsEtaleOnSource P f := by
    constructor
    · intro hf
      obtain ⟨U, a, ha, hs⟩ := atlas X
      exact ⟨U, a, ha, hs, P.comp_mem a f (hatlas a ha hs) hf⟩
    · rintro ⟨U, a, ha, hs, haf⟩
      exact hcancel a f ha hs haf
  have hsquare : P f ↔ existsSurjectiveEtaleSquare P f := by
    constructor
    · intro hf
      obtain ⟨V, b, hb, hs⟩ := atlas Y
      let W := pullbackAlongScheme f b
      let p : W ⟶ X := pullbackAlongScheme.fst f b
      let q : W ⟶ ofOver V := pullbackAlongScheme.snd f b
      have hp : Etale p := MorphismProperty.of_isPullback
        (pullbackAlongScheme.isPullback f b).flip hb
      have hps : Surjective p := MorphismProperty.of_isPullback
        (pullbackAlongScheme.isPullback f b).flip hs
      have hq : P q := MorphismProperty.of_isPullback
        (pullbackAlongScheme.isPullback f b) hf
      obtain ⟨U, a, ha, has⟩ := atlas W
      haveI : Etale a := ha
      haveI : Etale p := hp
      haveI : Surjective a := has
      haveI : Surjective p := hps
      refine ⟨U, V, a ≫ p, b, a ≫ q, ⟨?_⟩, inferInstance, inferInstance,
        hb, hs, P.comp_mem a q (hatlas a ha has) hq⟩
      simpa only [Category.assoc] using
        congrArg (fun k ↦ a ≫ k) (pullbackAlongScheme.fst_comp f b).symm
    · rintro ⟨U, V, a, b, h, sq, ha, has, hb, hbs, hh⟩
      apply hcancel a f ha has
      rw [← sq.w]
      exact P.comp_mem h b hh (hatlas b hb hbs)
  tfae_have 1 ↔ 2 := hbase.out 0 1
  tfae_have 1 ↔ 3 := hbase.out 0 2
  tfae_have 1 ↔ 4 := hbase.out 0 3
  tfae_have 1 ↔ 5 := hsource
  tfae_have 1 ↔ 6 := hsquare
  tfae_have 1 ↔ 7 := hbase.out 0 4
  tfae_finish

/-- Insert an absolute object criterion into the target-local criteria when
the relative property over every affine chart is equivalent to that object
property. The comparison is an explicit hypothesis, so no source locality or
representability assumption is silently imposed. Stacks, Tag 03KM (3)–(4),
`tex/spaces-morphisms.tex:480–483,501–515`. -/
theorem targetLocal_withAffineObject_tfae {S : Scheme.{u}}
    (P : MorphismProperty (AlgebraicSpace S)) (Q : AlgebraicSpace S → Prop)
    [P.IsLocalAtTarget (@etalePrecoverage S)] [P.IsStableUnderBaseChange]
    (hobject : ∀ (Z : Over S) [AlgebraicGeometry.IsAffine Z.left]
      {W : AlgebraicSpace S} (g : W ⟶ ofOver Z), P g ↔ Q W)
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    List.TFAE
      [ P f, forallSchemeIsPullback P f, forallAffineIsPullback P f
      , forallAffineObject Q f, existsEtaleOnTarget P f
      , existsZariskiCoverOnTarget.{u, v} P f ] := by
  have h := targetLocal_isPullback_tfae.{u, v} P f
  have hobject' : forallAffineIsPullback P f ↔ forallAffineObject Q f := by
    constructor
    · intro hp Z hZ W g pZ pX sq
      exact (hobject Z pZ).mp (hp sq)
    · intro hq Z hZ W g pZ pX sq
      exact (hobject Z pZ).mpr (hq sq)
  tfae_have 1 ↔ 2 := h.out 0 1
  tfae_have 1 ↔ 3 := h.out 0 2
  tfae_have 3 ↔ 4 := hobject'
  tfae_have 1 ↔ 5 := h.out 0 3
  tfae_have 1 ↔ 6 := h.out 0 4
  tfae_finish

/-- Étale locality on the source and target, together with arbitrary base-change
stability, gives the base-change, atlas, cover, and Zariski criteria.
Stacks, Tags 040Y and 03MM, `tex/spaces-morphisms.tex:4398–4461,5834–5876`;
the covering argument is Tag 0CG1 (e),(f),
`additional-sources-1.md:194072–194075`, restricted to étale coverings. -/
theorem tfae {S : Scheme.{u}} (P : MorphismProperty (AlgebraicSpace S))
    [P.IsLocalAtSource (@etalePrecoverage S)]
    [P.IsLocalAtTarget (@etalePrecoverage S)] [P.IsStableUnderBaseChange]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    List.TFAE
      [ P f, forallScheme P f, forallAffine P f
      , existsSurjectiveEtaleTarget P f, existsSurjectiveEtaleSource P f
      , existsZariskiCover.{u, v} P f, existsEtaleOnTarget P f
      , existsCoverOnTarget P (@etalePrecoverage S) f
      , existsCoverOnSource P (@etalePrecoverage S) f ] :=
  sorry

/-- The lift of an étale-local scheme property has the eight generic criteria.
Arbitrary base-change stability is required only for the arbitrary scheme and
affine base-change tests. There is no smooth locality hypothesis.
Stacks, Tag 03MJ and Remark 67.22.4,
`tex/spaces-morphisms.tex:4097–4118,4213–4218`, and the generic argument of
Tags 040Y, 03MM, `tex/spaces-morphisms.tex:4398–4461,5834–5876`. -/
theorem etaleLocal_tfae {S : Scheme.{u}} (Q : MorphismProperty Scheme.{u})
    [IsEtaleLocalAtSourceAndTarget Q] [Q.IsStableUnderBaseChange]
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    List.TFAE
      [ etaleLocal Q f
      , forallScheme (etaleLocal Q) f
      , forallAffine (etaleLocal Q) f
      , existsSurjectiveEtaleTarget (etaleLocal Q) f
      , existsSurjectiveEtaleSource (etaleLocal Q) f
      , forallEtaleSquare Q f
      , existsEtaleSquare Q f
      , existsZariskiCover.{u, v} (etaleLocal Q) f ] :=
  sorry

end AlgebraicGeometry.AlgebraicSpace.Locality.Criteria
