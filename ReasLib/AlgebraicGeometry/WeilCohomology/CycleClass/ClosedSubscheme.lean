module

public import ReasLib.AlgebraicGeometry.WeilCohomology.PreWeil
public import ReasLib.AlgebraicGeometry.ChowCohomology.Blowup
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.AssociatedSheaf

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v w x y z

namespace WeilCohomology


namespace CycleClass

/-- A smooth closed subscheme of pure codimension has geometric cycle class annihilating
classes restricting to zero when its conormal K₀-class extends from the ambient scheme
(Stacks, Tag 0FII).

The Chow comparison identifies the supplied operations with actual Chow operations.
The first Chern class is on the canonical Picard group, with Cartier normalization and
(A4) for actual divisors; (A7) concerns actual blowups. Clopen injectivity is the part
of geometric (A1) needed in codimension zero. These conditions cannot be inferred from
the freely supplied Cartier, blowup, or coproduct predicates of `T`.

The class `z` is characterized by its cap with `[X]` being the actual proper pushforward
of `[Z]`. No inverse to an unproved Chow duality is used to construct it. -/
theorem closedSubscheme_mul_eq_zero
    {k : Type u} [Field k] {F : Type v} [Field F] [CharZero F]
    {TateLine : Type x} [AddCommGroup TateLine] [Module F TateLine]
    {V : Type w} [Category.{z} V]
    {dimension : V → ℕ} {product : V → V → V}
    {fst : ∀ X Y, product X Y ⟶ X} {snd : ∀ X Y, product X Y ⟶ Y}
    {point : V} {CH : V → Type y} [∀ X, CommRing (CH X)]
    {CHgrade : ∀ X, ℤ → Submodule ℤ (CH X)} [∀ X, GradedAlgebra (CHgrade X)]
    {cyclePullback : ∀ {X Y : V}, (X ⟶ Y) → CHgrade Y →ₐᵍ[ℤ] CHgrade X}
    {cyclePushforward : ∀ {X Y : V}, (X ⟶ Y) → CH X →+ CH Y}
    {pointCycle : CHgrade point 0} {H Picard : V → Type x}
    [∀ X, Ring (H X)] [∀ X, Algebra F (H X)] [∀ X, AddCommGroup (Picard X)]
    (T : SchemePreWeilTheory k F TateLine V dimension product fst snd point CH CHgrade
      cyclePullback cyclePushforward pointCycle H Picard)
    (chowEquiv : ∀ X, letI := T.smooth X
      CH X ≃ₐ[ℤ] ChowCohomology.ring (fun _ ↦ 0) (T.scheme.obj X).hom)
    (chowGrade_eq : ∀ X (d : ℤ), letI := T.smooth X
      CHgrade X d = (LinearMap.range (DirectSum.lof ℤ ℤ
        (ChowCohomology.degree (fun _ ↦ 0) (T.scheme.obj X).hom) d)).comap
          (chowEquiv X).toLinearMap)
    (chowPullback_eq : ∀ {X Y : V} (f : X ⟶ Y) (c : CH Y),
      letI := T.smooth X
      letI := T.smooth Y
      chowEquiv X (cyclePullback f c) =
        ChowCohomology.restrict (fun _ ↦ 0) (T.scheme.map f) (chowEquiv Y c))
    (chowPushforward_eq : ∀ {X Y : V} (f : X ⟶ Y) (c : CH X),
      letI := T.smooth X
      letI := T.smooth Y
      letI := T.projective X
      letI := T.projective Y
      SmoothProjectiveChow.capFundamental (T.scheme.obj Y)
          (chowEquiv Y (cyclePushforward f c)) =
        SmoothProjectiveChow.pushforward (T.scheme.map f)
          (SmoothProjectiveChow.capFundamental (T.scheme.obj X) (chowEquiv X c)))
    (c1 : ∀ X, (T.scheme.obj X).left.PicardGroup →+ T.Hgrade X 2)
    (cartierFirstChern : ∀ {Y X : V} (j : Y ⟶ X)
      (hj : IsEffectiveCartierDivisor (T.scheme.map j).left) (c : CHgrade X 1),
      (c : CH X) = cyclePushforward j (1 : CHgrade Y 0) →
        T.cycleClass X c = c1 X
          (effectiveCartierDivisorPicardClass (T.scheme.map j).left hj))
    (cartierVanishing : ∀ {Y X : V} (j : Y ⟶ X)
      (hj : IsEffectiveCartierDivisor (T.scheme.map j).left) (a : H X),
      T.pullback j a = 0 →
        a * c1 X (effectiveCartierDivisorPicardClass (T.scheme.map j).left hj) = 0)
    (blowupInjectivity : ∀ {X' X : V} (b : X' ⟶ X)
      (I : (T.scheme.obj X).left.IdealSheafData),
      Smooth (I.subschemeι ≫ (T.scheme.obj X).hom) →
        IsBlowup (T.scheme.map b).left I → Function.Injective (T.pullback b))
    (clopenInjectivity : ∀ {U W X : V} (j : U ⟶ X) (j' : W ⟶ X),
      IsOpenImmersion (T.scheme.map j).left →
        IsOpenImmersion (T.scheme.map j').left →
        IsCompl (Set.range (T.scheme.map j).left.base)
          (Set.range (T.scheme.map j').left.base) →
        Function.Injective (fun a : H X ↦ (T.pullback j a, T.pullback j' a)))
    {X Z : V} (i : Z ⟶ X) (r : ℕ)
    [IsClosedImmersion (T.scheme.map i).left]
    (hcodim : TopologicalSpace.HasPureCodimension
      (Set.range (T.scheme.map i).left.base) r)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank r
      (Scheme.Hom.conormalSheaf (T.scheme.map i).left)]
    (hK₀ : ∃ alpha : Scheme.K0 (T.scheme.obj X).left,
      Scheme.K0.pullback (T.scheme.map i).left alpha =
        Scheme.VectorBundleK0.toK0 (T.scheme.obj Z).left
          (ObjectProperty.GrothendieckGroup.of
            (SheafOfModules.IsFiniteLocallyFree :
              ObjectProperty (T.scheme.obj Z).left.Modules)
            ⟨Scheme.Hom.conormalSheaf (T.scheme.map i).left,
              Scheme.Modules.isFiniteLocallyFree_of_isFiniteLocallyFreeOfRank r
                (Scheme.Hom.conormalSheaf (T.scheme.map i).left)⟩))
    (z : CHgrade X r)
    (hz : letI := T.smooth X
      letI := T.smooth Z
      letI := T.projective X
      letI := T.projective Z
      letI : CompactSpace (Spec (CommRingCat.of k)) := Scheme.compactSpace_of_isAffine _
      letI : CompactSpace (T.scheme.obj Z).left :=
        QuasiCompact.compactSpace_of_compactSpace (T.scheme.obj Z).hom
      SmoothProjectiveChow.capFundamental (T.scheme.obj X) (chowEquiv X z) =
        SmoothProjectiveChow.pushforward (T.scheme.map i)
          (ChowGroup.totalFundamentalClass (fun _ ↦ 0) (T.scheme.obj Z)))
    (a : H X) (ha : T.pullback i a = 0) :
    T.cycleClass X z * a = 0 := sorry

end CycleClass
end WeilCohomology
