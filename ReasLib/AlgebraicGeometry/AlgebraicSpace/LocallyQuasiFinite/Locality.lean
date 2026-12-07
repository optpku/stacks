module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiCover.Basic

/-!
# Locality of quasi-finiteness for algebraic spaces

Local finite type together with local quasi-finiteness can be tested pointwise,
on scheme-valued base changes, on étale atlases, and on Zariski coverings.
The pointwise predicate `QuasiFiniteAt` records only weak local quasi-finiteness,
without a local-finite-type requirement.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism is weakly quasi-finite at a point if its restriction to some
open subspace neighbourhood is locally quasi-finite, without requiring local
finite type. -/
def QuasiFiniteAt {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Points X) : Prop :=
  ∃ (X' : AlgebraicSpace S) (i : X' ⟶ X),
    IsOpenImmersion i ∧ x ∈ Set.range (Points.map i) ∧ LocallyQuasiFinite (i ≫ f)

/-- Weak quasi-finiteness at a point is equivalent to local quasi-finiteness
on an open subspace neighbourhood, without requiring local finite type. -/
theorem quasiFiniteAt_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) (x : Points X) :
    QuasiFiniteAt f x ↔
      ∃ (X' : AlgebraicSpace S) (i : X' ⟶ X),
        IsOpenImmersion i ∧ x ∈ Set.range (Points.map i) ∧
          LocallyQuasiFinite (i ≫ f) :=
  Iff.rfl

namespace LocallyQuasiFinite

/-- Weak local quasi-finiteness is preserved by precomposition with an
étale morphism. No local-finite-type assumption is needed. -/
theorem precomp_etale {S : Scheme.{u}} {U X Y : AlgebraicSpace S}
    {f : X ⟶ Y} (hf : LocallyQuasiFinite f) (a : U ⟶ X) [Etale a] :
    LocallyQuasiFinite (a ≫ f) := by
  constructor
  intro V W b c h hb hc hw
  exact hf.of_etale (b ≫ a) c h (Etale.of_etale b hb)
    hc (by
      ext T t
      exact congrArg (fun k => k.app T t) hw)

/-- Every base change along a morphism from a scheme is locally of finite
type and locally quasi-finite. -/
def baseChangeOnSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
    LocallyOfFiniteType (pullbackAlongScheme.snd f g) ∧
      LocallyQuasiFinite (pullbackAlongScheme.snd f g)

/-- Every base change along a morphism from an affine scheme is locally of
finite type and locally quasi-finite. -/
def baseChangeOnAffineSchemes {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∀ {Z : Over S} (g : ofOver Z ⟶ Y),
    IsAffine Z.left → LocallyOfFiniteType (pullbackAlongScheme.snd f g) ∧
      LocallyQuasiFinite (pullbackAlongScheme.snd f g)

/-- There is a surjective étale scheme atlas of the target along which the
base change is locally of finite type and locally quasi-finite. -/
def existsSurjectiveEtaleTarget {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ (V : Over S) (b : ofOver V ⟶ Y),
    (over (@AlgebraicGeometry.Etale)).presheaf b ∧
      Surjective b ∧ LocallyOfFiniteType (pullbackAlongScheme.snd f b) ∧
        LocallyQuasiFinite (pullbackAlongScheme.snd f b)

/-- There is a surjective étale scheme atlas of the source whose composite
with the morphism is locally of finite type and locally quasi-finite. -/
def existsSurjectiveEtaleSource {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop :=
  ∃ (U : Over S) (φ : ofOver U ⟶ X),
    (over (@AlgebraicGeometry.Etale)).presheaf φ ∧
      Surjective φ ∧ LocallyOfFiniteType (φ ≫ f) ∧ LocallyQuasiFinite (φ ≫ f)

/-- Every commutative scheme square with étale vertical arrows has locally
of finite type and locally quasi-finite top arrow. -/
def forallEtaleSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∀ {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
    (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V),
    (over (@AlgebraicGeometry.Etale)).presheaf a →
      (over (@AlgebraicGeometry.Etale)).presheaf b →
        a ≫ f = yoneda.map h ≫ b →
          AlgebraicGeometry.LocallyOfFiniteType h.left ∧
            AlgebraicGeometry.LocallyQuasiFinite h.left

/-- There is a commutative scheme square with étale vertical arrows,
surjective source vertical arrow, and locally of finite type and locally
quasi-finite top arrow. -/
def existsEtaleSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∃ (U V : Over S) (a : ofOver U ⟶ X) (b : ofOver V ⟶ Y) (h : U ⟶ V),
    (over (@AlgebraicGeometry.Etale)).presheaf a ∧
      (over (@AlgebraicGeometry.Etale)).presheaf b ∧
        a ≫ f = ofOverMap h ≫ b ∧
          Surjective a ∧ AlgebraicGeometry.LocallyOfFiniteType h.left ∧
            AlgebraicGeometry.LocallyQuasiFinite h.left

/-- There are Zariski coverings of the target and of each inverse image such
that every restricted morphism is locally of finite type and locally
quasi-finite. -/
def existsZariskiCover {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    Prop :=
  ∃ 𝒱 : ZariskiCover.{u, v} Y, ∀ i : 𝒱.I₀,
    ∃ 𝒰 : ZariskiCover.{u, v} (Limits.pullback f (𝒱.f i)), ∀ j : 𝒰.I₀,
      LocallyOfFiniteType (𝒰.f j ≫ Limits.pullback.snd f (𝒱.f i)) ∧
        LocallyQuasiFinite (𝒰.f j ≫ Limits.pullback.snd f (𝒱.f i))

end LocallyQuasiFinite

/-- For a morphism of algebraic spaces, being locally of finite type and
locally quasi-finite is equivalent to the corresponding condition on an open
neighbourhood of every point, on all scheme or affine scheme base changes,
on a target or source étale atlas, on all or some étale scheme squares, and
on Zariski coverings of the target and its inverse images. -/
theorem locallyQuasiFinite_tfae {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    List.TFAE
      [ LocallyOfFiniteType f ∧ LocallyQuasiFinite f
      , ∀ x : Points X, ∃ (X' : AlgebraicSpace S) (i : X' ⟶ X),
          IsOpenImmersion i ∧ x ∈ Set.range (Points.map i) ∧
            LocallyOfFiniteType (i ≫ f) ∧ LocallyQuasiFinite (i ≫ f)
      , LocallyQuasiFinite.baseChangeOnSchemes f
      , LocallyQuasiFinite.baseChangeOnAffineSchemes f
      , LocallyQuasiFinite.existsSurjectiveEtaleTarget f
      , LocallyQuasiFinite.existsSurjectiveEtaleSource f
      , LocallyQuasiFinite.forallEtaleSquare f
      , LocallyQuasiFinite.existsEtaleSquare f
      , LocallyQuasiFinite.existsZariskiCover.{u, v} f ] :=
  sorry

namespace QuasiFiniteAt

/-- Forward transport of weak pointwise quasi-finiteness through a cartesian
square, by pulling back its open-neighbourhood certificate. -/
theorem of_isPullback {S : Scheme.{u}} {P X Z Y : AlgebraicSpace S}
    {p : P ⟶ X} {q : P ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (sq : IsPullback p q f g) (w : Points P)
    (hf : QuasiFiniteAt f (Points.map p w)) : QuasiFiniteAt q w := by
  obtain ⟨X', i, hi, ⟨x', hx'⟩, hf'⟩ := hf
  let j := Limits.pullback.fst p i
  let a := Limits.pullback.snd p i
  have hs : IsPullback a j i p := (IsPullback.of_hasPullback p i).flip
  obtain ⟨w', hw', _⟩ := Points.exists_of_map_eq hs.flip w x' hx'.symm
  exact ⟨Limits.pullback p i, j,
    MorphismProperty.of_isPullback hs hi, ⟨w', hw'⟩,
    LocallyQuasiFinite.of_isPullback (hs.paste_vert sq) hf'⟩

/-- A weak pointwise certificate yields an étale scheme chart through the
specified point, on which the whole composite is weakly locally quasi-finite.
The chart factors through the certificate's open neighbourhood. -/
theorem exists_etaleChart {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    {f : X ⟶ Y} {x : Points X} (hf : QuasiFiniteAt f x) :
    ∃ (X' : AlgebraicSpace S) (i : X' ⟶ X) (U : Over S)
      (a : ofOver U ⟶ X') (u : Points (ofOver U)),
      IsOpenImmersion i ∧ (over (@AlgebraicGeometry.Etale)).presheaf a ∧
        (over (@AlgebraicGeometry.Etale)).presheaf (a ≫ i) ∧
          Points.map (a ≫ i) u = x ∧ LocallyQuasiFinite ((a ≫ i) ≫ f) := by
  obtain ⟨X', i, hi, ⟨x', hx'⟩, hf'⟩ := hf
  obtain ⟨U, a, u, ha, hu⟩ := Etale.exists_schemeChart_through X' x'
  letI : Etale a := Etale.of_presheaf ha
  refine ⟨X', i, U, a, u, hi, ha, Etale.chart_comp_openImmersion hi a ha, ?_, ?_⟩
  · rw [Points.map_comp, hu, hx']
  · simpa only [Category.assoc] using LocallyQuasiFinite.precomp_etale hf' a

/-- Over a scheme target, the chart certificate gives an actual morphism
of schemes with weakly locally quasi-finite top arrow. -/
theorem exists_etaleChart_over_scheme {S : Scheme.{u}} {X : AlgebraicSpace S}
    {V : Over S} {f : X ⟶ ofOver V} {x : Points X} (hf : QuasiFiniteAt f x) :
    ∃ (U : Over S) (a : ofOver U ⟶ X) (u : Points (ofOver U)) (h : U ⟶ V),
      (over (@AlgebraicGeometry.Etale)).presheaf a ∧ Points.map a u = x ∧
        a ≫ f = ofOverMap h ∧ AlgebraicGeometry.LocallyQuasiFinite h.left := by
  obtain ⟨X', i, U, a, u, _, _, hai, hu, hq⟩ := hf.exists_etaleChart
  let h : U ⟶ V := Yoneda.fullyFaithful.preimage ((a ≫ i) ≫ f)
  have hw : (a ≫ i) ≫ f = ofOverMap h := (Yoneda.fullyFaithful.map_preimage _).symm
  refine ⟨U, a ≫ i, u, h, hai, hu, hw, ?_⟩
  exact hq.of_etale (𝟙 _) (𝟙 _) h
    (ofOver_id_presheaf_etale U) (ofOver_id_presheaf_etale V)
    (by
      ext T t
      exact congrArg (fun k => k.app T t) hw)

end QuasiFiniteAt

end AlgebraicGeometry.AlgebraicSpace
