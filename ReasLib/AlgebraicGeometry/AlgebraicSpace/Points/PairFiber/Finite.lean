module

public import Mathlib.Data.Finite.Defs
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Over
public import ReasLib.AlgebraicGeometry.Scheme.Pullback.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.Locus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.PairFiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.QuasiFinite

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Points

/-- In a cartesian square of algebraic spaces over a scheme, the pair-fibre
over compatible points is finite if the morphism from the first target to the
common target is of finite type and quasi-finite at the first point. -/
theorem fibre_finite_of_finiteType_quasiFiniteAt
    {S : Scheme.{u}} {W X Y Z : AlgebraicSpace S}
    {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (h : IsPullback p q f g) [FiniteType f] (x : Points X) (z : Points Z)
    (hx : QuasiFiniteAt f x) (hy : map f x = map g z) :
    (fibre p q x z).Finite := by
  letI : FiniteType q := FiniteType.of_isPullback h inferInstance
  apply (FiniteType.finiteQuasiFiniteAtPointsOver q z).subset
  intro w hw
  obtain ⟨hp, hq⟩ := hw
  refine ⟨hq, ?_⟩
  exact (quasiFiniteAt_iff_of_isPullback p q f g h w).mpr (hp.symm ▸ hx)

/-- The scheme pair-fibre maps onto the original algebraic-space pair-fibre.
The monomorphism from the field identifies the pullback over that field with
the pullback over the target. Two pointed base changes then lift every point
of the original pair-fibre, without choosing any scheme chart data. -/
theorem scheme_chart_lift_range
    {S : Scheme.{u}} {W X Y Z : AlgebraicSpace S}
    {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (h : IsPullback q p g f) (x : Points X) (z : Points Z)
    (η : FieldValuedPoint Y) [Mono η.hom]
    (hη : mk η = map f x) {UX UZ : Over S}
    (aX : ofOver UX ⟶ X) (aZ : ofOver UZ ⟶ Z)
    (uX : UX.left) (uZ : UZ.left)
    (α : UX ⟶ η.overObj) (β : UZ ⟶ η.overObj)
    (hX : aX ≫ f = ofOverMap α ≫ η.hom)
    (hZ : aZ ≫ g = ofOverMap β ≫ η.hom)
    (hx : map aX (ofOver.pointsEquiv UX uX) = x)
    (hz : map aZ (ofOver.pointsEquiv UZ uZ) = z)
    (hbase : α.left uX = β.left uZ) :
    ∃ e : (Scheme.Pullback.Triplet.mk' uX uZ hbase).fiber → Points W,
      Set.range e = fibre p q x z := by
  let T : Over S := Over.mk (pullback.fst α.left β.left ≫ UX.hom)
  let lX : T ⟶ UX := Over.homMk (pullback.fst α.left β.left) rfl
  let lZ : T ⟶ UZ := Over.homMk (pullback.snd α.left β.left) (by
    change pullback.snd α.left β.left ≫ UZ.hom =
      pullback.fst α.left β.left ≫ UX.hom
    rw [← Over.w β, ← Over.w α]
    simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ η.overObj.hom)
      (pullback.condition (f := α.left) (g := β.left)).symm)
  have sqOver : IsPullback lX lZ α β := by
    apply IsPullback.of_map (Over.forget S)
      (by apply Over.OverMorphism.ext; exact pullback.condition)
    exact IsPullback.of_hasPullback α.left β.left
  let F : AlgebraicSpace S ⥤ ((Over S)ᵒᵖ ⥤ Type u) :=
    { obj := fun A ↦ A.functorOfPoints, map := fun k ↦ k }
  letI : F.Full := ⟨fun k ↦ ⟨k, rfl⟩⟩
  letI : F.Faithful := ⟨fun hk ↦ hk⟩
  have sq : IsPullback (ofOverMap lX) (ofOverMap lZ)
      (ofOverMap α) (ofOverMap β) := by
    exact (sqOver.map yoneda).of_map F
      (by simpa only [← ofOverMap_comp] using congrArg ofOverMap sqOver.w)
  have sqY : IsPullback (ofOverMap lX) (ofOverMap lZ) (aX ≫ f) (aZ ≫ g) := by
    rw [hX, hZ]
    exact IsPullback.of_isLimit
      (PullbackCone.isLimitOfCompMono _ _ η.hom sq.cone sq.isLimit)
  let B := pullback q aZ
  let r : B ⟶ W := pullback.fst q aZ
  let b : B ⟶ ofOver UZ := pullback.snd q aZ
  have sqZ : IsPullback r b q aZ := IsPullback.of_hasPullback q aZ
  have sqB : IsPullback b (r ≫ p) (aZ ≫ g) f := sqZ.flip.paste_vert h
  let d : ofOver T ⟶ B :=
    sqB.lift (ofOverMap lZ) (ofOverMap lX ≫ aX)
      (by simpa only [Category.assoc] using sqY.w.symm)
  have sqX : IsPullback d (ofOverMap lX) (r ≫ p) aX :=
    sqY.flip.of_right' sqB
  have hdX : d ≫ r ≫ p = ofOverMap lX ≫ aX := sqB.lift_snd _ _ _
  have hdZ : d ≫ b = ofOverMap lZ := sqB.lift_fst _ _ _
  let c : ofOver T ⟶ W := d ≫ r
  have hcX : c ≫ p = ofOverMap lX ≫ aX := by
    simpa only [c, Category.assoc] using hdX
  have hcZ : c ≫ q = ofOverMap lZ ≫ aZ := by
    dsimp only [c]
    rw [Category.assoc, sqZ.w, ← Category.assoc, hdZ]
  refine ⟨fun t ↦ map c (ofOver.pointsEquiv T t.1), ?_⟩
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    have htX : map (ofOverMap lX) (ofOver.pointsEquiv T t.1) =
        ofOver.pointsEquiv UX uX := by
      rw [← ofOver.pointsEquiv_naturality]
      exact congrArg (ofOver.pointsEquiv UX) t.2.1
    have htZ : map (ofOverMap lZ) (ofOver.pointsEquiv T t.1) =
        ofOver.pointsEquiv UZ uZ := by
      rw [← ofOver.pointsEquiv_naturality]
      exact congrArg (ofOver.pointsEquiv UZ) t.2.2
    constructor
    · rw [← map_comp, hcX, map_comp, htX, hx]
    · rw [← map_comp, hcZ, map_comp, htZ, hz]
  · rintro ⟨hwX, hwZ⟩
    obtain ⟨v, hvr, hvb⟩ := exists_of_map_eq sqZ w (ofOver.pointsEquiv UZ uZ)
      (hwZ.trans hz.symm)
    have hvX : map (r ≫ p) v = map aX (ofOver.pointsEquiv UX uX) := by
      rw [map_comp, hvr, hwX, hx]
    obtain ⟨t, htd, htlX⟩ := exists_of_map_eq sqX v (ofOver.pointsEquiv UX uX) hvX
    have htlZ : map (ofOverMap lZ) t = ofOver.pointsEquiv UZ uZ := by
      rw [← hdZ, map_comp, htd, hvb]
    let t' : T.left := (ofOver.pointsEquiv T).symm t
    have ht' : ofOver.pointsEquiv T t' = t := by simp [t']
    have htX : lX.left t' = uX := by
      apply (ofOver.pointsEquiv UX).injective
      rw [ofOver.pointsEquiv_naturality, ht', htlX]
    have htZ : lZ.left t' = uZ := by
      apply (ofOver.pointsEquiv UZ).injective
      rw [ofOver.pointsEquiv_naturality, ht', htlZ]
    refine ⟨⟨t', htX, htZ⟩, ?_⟩
    change map c (ofOver.pointsEquiv T t') = w
    rw [ht', map_comp, htd, hvr]

/- The final descent from the scheme chart pair-fibre is a genuine finite-image
 proposition.  The explicit range hypothesis records the chart-lift map used
 by the descent, so the statement is not vacuous for an unrelated `T`. -/
theorem fibre_finite_of_scheme_chart_lift
    {S : Scheme.{u}} {W X Y Z : AlgebraicSpace S}
    {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (h : IsPullback q p g f) (x : Points X) (z : Points Z)
    (η : FieldValuedPoint Y) [Mono η.hom]
    (hη : mk η = map f x) {UX UZ : Over S}
    (aX : ofOver UX ⟶ X) (aZ : ofOver UZ ⟶ Z)
    (uX : UX.left) (uZ : UZ.left)
    (α : UX ⟶ η.overObj) (β : UZ ⟶ η.overObj)
    (hX : aX ≫ f = ofOverMap α ≫ η.hom)
    (hZ : aZ ≫ g = ofOverMap β ≫ η.hom)
    (hx : map aX (ofOver.pointsEquiv UX uX) = x)
    (hz : map aZ (ofOver.pointsEquiv UZ uZ) = z)
    (hbase : α.left uX = β.left uZ)
    (hT : (Scheme.Pullback.Triplet.mk' uX uZ hbase).fiber.Finite)
    (e : (Scheme.Pullback.Triplet.mk' uX uZ hbase).fiber → Points W)
    (he : Set.range e = fibre p q x z) :
    (fibre p q x z).Finite := by
  rw [← he]
  letI := hT.fintype
  have hrange : Set.range e = e ''
      (Set.univ : Set (Scheme.Pullback.Triplet.mk' uX uZ hbase).fiber) := by
    ext w
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, Set.mem_univ _, rfl⟩
    · rintro ⟨t, _, rfl⟩
      exact ⟨t, rfl⟩
  rw [hrange]
  exact Set.Finite.image e (Set.finite_univ :
    (Set.univ : Set (Scheme.Pullback.Triplet.mk' uX uZ hbase).fiber).Finite)

/-- In a cartesian square of algebraic spaces over a scheme, the pair-fibre
over compatible points is finite if their common image has a monomorphic
field-valued representative and the second morphism is quasi-finite at the
second point. -/
@[stacks 0AC7]
theorem fibre_finite_of_mono_quasiFiniteAt
    {S : Scheme.{u}} {W X Y Z : AlgebraicSpace S}
    {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (h : IsPullback q p g f) (x : Points X) (z : Points Z) (y : Points Y)
    (hx : map f x = y) (hz : map g z = y) (η : FieldValuedPoint Y)
    [Mono η.hom] (hη : mk η = y) (hg : QuasiFiniteAt g z) :
    (fibre p q x z).Finite :=
  by
    obtain ⟨xη, hxη, _⟩ := existsUnique_fieldFiber_point_of_mono f x η
      (hη.trans hx.symm)
    obtain ⟨zη, hzη, _⟩ := existsUnique_fieldFiber_point_of_mono g z η
      (hη.trans hz.symm)
    have hgη : QuasiFiniteAt (fieldFiberToSpec g η) zη := by
      apply _root_.AlgebraicGeometry.AlgebraicSpace.QuasiFiniteAt.of_isPullback
        (fieldFiber_isPullback g η) zη
      simpa [hzη] using hg
    obtain ⟨UZ, aZ, uZ, hZ, haZ, huZ, hZcomp, hZq⟩ :=
      _root_.AlgebraicGeometry.AlgebraicSpace.QuasiFiniteAt.exists_etaleChart_over_scheme hgη
    obtain ⟨UX, aX, uX, haX, huX⟩ :=
      Etale.exists_schemeChart_through (fieldFiber f η) xη
    let hX' : UX ⟶ η.overObj :=
      Yoneda.fullyFaithful.preimage (aX ≫ fieldFiberToSpec f η)
    have hXcomp : aX ≫ fieldFiberToSpec f η = ofOverMap hX' :=
      (Yoneda.fullyFaithful.map_preimage (aX ≫ fieldFiberToSpec f η)).symm
    let uX' : UX.left := (ofOver.pointsEquiv UX).symm uX
    let uZ' : UZ.left := (ofOver.pointsEquiv UZ).symm uZ
    have hx' : map (aX ≫ fieldFiberι f η)
        (ofOver.pointsEquiv UX uX') = x := by
      rw [Points.map_comp, show ofOver.pointsEquiv UX uX' = uX by simp [uX'],
        huX, hxη]
    have hz' : map (aZ ≫ fieldFiberι g η)
        (ofOver.pointsEquiv UZ uZ') = z := by
      rw [Points.map_comp, show ofOver.pointsEquiv UZ uZ' = uZ by simp [uZ'],
        huZ, hzη]
    have hX'comp : (aX ≫ fieldFiberι f η) ≫ f = ofOverMap hX' ≫ η.hom := by
      rw [Category.assoc, fieldFiberι_comp, ← Category.assoc, hXcomp]
    have hZ'comp : (aZ ≫ fieldFiberι g η) ≫ g = ofOverMap hZ ≫ η.hom := by
      rw [Category.assoc, fieldFiberι_comp, ← Category.assoc, hZcomp]
    letI : AlgebraicGeometry.LocallyQuasiFinite hZ.left := hZq
    letI : Subsingleton η.overObj.left :=
      inferInstanceAs (Subsingleton (Spec (@CommRingCat.of η.K η.field.toCommRing)))
    have hqZ : hZ.left.QuasiFiniteAt uZ' :=
      Scheme.Hom.quasiFiniteAt hZ.left uZ'
    have hbase : hX'.left uX' = hZ.left uZ' := by
      exact Subsingleton.elim _ _
    have hT : (Scheme.Pullback.Triplet.mk' uX' uZ' hbase).fiber.Finite :=
      Scheme.Pullback.Triplet.finite_fiber_of_quasiFiniteAt
        (Scheme.Pullback.Triplet.mk' uX' uZ' hbase) (by simpa using hqZ)
    obtain ⟨e, he⟩ := scheme_chart_lift_range h x z η (hη.trans hx.symm)
      (aX ≫ fieldFiberι f η) (aZ ≫ fieldFiberι g η) uX' uZ' hX' hZ
      hX'comp hZ'comp hx' hz' hbase
    exact fibre_finite_of_scheme_chart_lift h x z η (hη.trans hx.symm)
      (aX ≫ fieldFiberι f η) (aZ ≫ fieldFiberι g η) uX' uZ'
      hX' hZ hX'comp hZ'comp hx' hz' hbase hT e he

/- A decent target supplies the monomorphic field-valued representative needed
   by the preceding finite-fibre argument. -/
theorem fibre_finite_of_isDecent_quasiFiniteAt
    {S : Scheme.{u}} {W X Y Z : AlgebraicSpace S}
    {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (h : IsPullback q p g f) (x : Points X) (z : Points Z)
    (hy : map f x = map g z) [IsDecent Y] (hg : QuasiFiniteAt g z) :
    (fibre p q x z).Finite := by
  obtain ⟨η, _, hmono, hη⟩ := IsDecent.spec Y (map g z)
  letI : Mono η.hom := hmono
  exact fibre_finite_of_mono_quasiFiniteAt h x z (map g z) hy rfl η hη hg

/-- In a cartesian square of algebraic spaces over a scheme, the pair-fibre
over compatible points is finite if the common target is decent and the
second morphism is étale. -/
@[stacks 0AC7]
theorem fibre_finite_of_isDecent_etale
    {S : Scheme.{u}} {W X Y Z : AlgebraicSpace S}
    {p : W ⟶ X} {q : W ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    (h : IsPullback q p g f) (x : Points X) (z : Points Z)
    (hy : map f x = map g z) [IsDecent Y] [Etale g] :
    (fibre p q x z).Finite :=
  by
    have hg : QuasiFiniteAt g z := by
      refine ⟨Z, 𝟙 Z, inferInstance, ?_, ?_⟩
      · exact ⟨z, by simp⟩
      · simpa using (inferInstance : LocallyQuasiFinite g)
    exact fibre_finite_of_isDecent_quasiFiniteAt h x z hy hg

end AlgebraicGeometry.AlgebraicSpace.Points
