module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtalePrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Universally injective morphisms of algebraic spaces

Universal injectivity of a morphism of algebraic spaces is defined by
injectivity on points after every base change. Representable morphisms are
universally injective exactly when they are injective on field-valued points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

/-- The morphism property of inducing an injective map on the point spaces of
algebraic spaces over a scheme. -/
def pointsInjective {S : Scheme.{u}} : MorphismProperty (AlgebraicSpace S) :=
  fun {X Y} (f : X ⟶ Y) ↦ Function.Injective (Points.map f)

/-- A morphism has `pointsInjective` precisely when its map on points is
injective. -/
theorem pointsInjective_iff {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    pointsInjective f ↔ Function.Injective (Points.map f) :=
  Iff.rfl

/-- A morphism of algebraic spaces is universally injective when every base
change induces an injective map on points. -/
@[mk_iff]
class UniversallyInjective {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every base change of `f` induces an injective map on points. -/
  universally_injective : universally pointsInjective f

namespace UniversallyInjective

/-- The identity morphism of an algebraic space is universally injective. -/
instance id {S : Scheme.{u}} {X : AlgebraicSpace S} :
    UniversallyInjective (𝟙 X) := by
  constructor
  intro W T pX k pT sq a b h
  haveI : IsIso pT := sq.isIso_fst_of_isIso
  have h' := congrArg (Points.map (inv pT)) h
  simpa only [← Points.map_comp, IsIso.hom_inv_id, Points.map_id] using h'

/-- A universally injective morphism satisfies the universal point-injectivity
morphism property. -/
theorem spec {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    [UniversallyInjective f] : universally pointsInjective f :=
  UniversallyInjective.universally_injective

/-- A morphism is universally injective when it satisfies the universal
point-injectivity morphism property. -/
theorem of {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : universally pointsInjective f) : UniversallyInjective f :=
  ⟨hf⟩

/-- A universally injective morphism induces an injective map on points. -/
theorem map_injective {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    [UniversallyInjective f] : Function.Injective (Points.map f) :=
  (universally_le pointsInjective) _ (spec (f := f))

/-- Universal injectivity descends across an arbitrary cartesian square. -/
theorem of_isPullback {S : Scheme.{u}} {X Y Y' B : AlgebraicSpace S}
    {f : X ⟶ B} {g : Y ⟶ B} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) (hg : UniversallyInjective g) :
    UniversallyInjective g' :=
  ⟨MorphismProperty.of_isPullback (P := universally pointsInjective) sq
    hg.universally_injective⟩

/-- The second projection from a pullback of a universally injective morphism
is universally injective. -/
theorem pullback_snd {S : Scheme.{u}} {X Y Z : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : UniversallyInjective f) (g : Z ⟶ Y) [HasPullback f g] :
    UniversallyInjective (pullback.snd f g) :=
  ⟨MorphismProperty.pullback_snd _ _ hf.universally_injective⟩

end UniversallyInjective

/-- Universal injectivity is equivalent to injectivity on points in every
cartesian base-change square. -/
theorem universallyInjective_iff_injective_of_isPullback {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    UniversallyInjective f ↔
      ∀ {Z P : AlgebraicSpace S} {g : Z ⟶ Y} {pZ : P ⟶ Z} {pX : P ⟶ X},
        IsPullback pZ pX g f → Function.Injective (Points.map pZ) := by
  constructor
  · intro hf Z P g pZ pX sq
    exact hf.universally_injective pX g pZ sq
  · intro hf
    constructor
    intro P Z pX g pZ sq
    exact hf sq

/-- The pullback projection of a universally injective morphism is universally
injective whenever the pullback exists. -/
instance universallyInjective_pullback_snd {S : Scheme.{u}}
    {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Z ⟶ Y)
    [UniversallyInjective f] [HasPullback f g] :
    UniversallyInjective (pullback.snd f g) :=
  UniversallyInjective.pullback_snd inferInstance g

/-- Universal injectivity of algebraic-space morphisms is stable under base
change. -/
instance universallyInjective_isStableUnderBaseChange {S : Scheme.{u}} :
    MorphismProperty.IsStableUnderBaseChange
      (@UniversallyInjective S : MorphismProperty (AlgebraicSpace S)) where
  of_isPullback sq hf := UniversallyInjective.of_isPullback sq hf

namespace UniversallyInjective

/-- Universal injectivity descends from any jointly surjective target family.
The proof uses only pullback comparison surjectivity on points; no locality
at the source is required. Witnesses are eliminated inside this Prop proof.
Stacks, Tag 03MX, `tex/spaces-morphisms.tex:3618–3634`. -/
theorem of_jointlySurjective {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {I : Type v} (Yᵢ : I → AlgebraicSpace S)
    (g : ∀ i, Yᵢ i ⟶ Y)
    (hcover : ∀ y : Points Y, ∃ i, ∃ z : Points (Yᵢ i), Points.map (g i) z = y)
    (hlocal : ∀ i, UniversallyInjective (pullback.snd f (g i))) :
    UniversallyInjective f := by
  constructor
  intro W T pX k pT sq x₁ x₂ hx
  obtain ⟨i, z, hz⟩ := hcover (Points.map k (Points.map pT x₁))
  let rT : pullback k (g i) ⟶ T := pullback.fst _ _
  let rY : pullback k (g i) ⟶ Yᵢ i := pullback.snd _ _
  have hr : IsPullback rT rY k (g i) := IsPullback.of_hasPullback _ _
  obtain ⟨t, ht, _⟩ := Points.exists_of_map_eq hr (Points.map pT x₁) z hz.symm
  let a : pullback pT rT ⟶ W := pullback.fst _ _
  let b : pullback pT rT ⟶ pullback k (g i) := pullback.snd _ _
  have hab : IsPullback a b pT rT := IsPullback.of_hasPullback _ _
  let c : pullback pT rT ⟶ pullback f (g i) :=
    pullback.lift (a ≫ pX) (b ≫ rY) (by
      rw [Category.assoc, ← sq.w, ← Category.assoc, hab.w, Category.assoc, hr.w,
        ← Category.assoc])
  have hcX : c ≫ pullback.fst f (g i) = a ≫ pX := pullback.lift_fst _ _ _
  have hcY : c ≫ pullback.snd f (g i) = b ≫ rY := pullback.lift_snd _ _ _
  have hc : IsPullback c b (pullback.snd f (g i)) rY :=
    sq.flip.paste_twist_right (IsPullback.of_hasPullback f (g i))
      rT rY hr.w a b hab hcX hcY
  have hb : UniversallyInjective b := of_isPullback hc (hlocal i)
  obtain ⟨w₁, hw₁, hwt₁⟩ := Points.exists_of_map_eq hab x₁ t ht.symm
  obtain ⟨w₂, hw₂, hwt₂⟩ := Points.exists_of_map_eq hab x₂ t (hx.symm.trans ht.symm)
  have hw : w₁ = w₂ :=
    @map_injective _ _ _ b hb w₁ w₂ (hwt₁.trans hwt₂.symm)
  exact hw₁.symm.trans ((congrArg (Points.map a) hw).trans hw₂)

/-- Universal injectivity descends along arbitrary surjective morphisms of
algebraic spaces. This is stronger than descent along étale or fpqc maps. -/
instance descendsAlong_surjective {S : Scheme.{u}} :
    MorphismProperty.DescendsAlong
      (@UniversallyInjective S : MorphismProperty (AlgebraicSpace S)) (@Surjective S) where
  of_isPullback {A Z X Y pZ pX g f} sq hg hp := by
    apply of_jointlySurjective f (fun _ : Unit ↦ Z) (fun _ ↦ g)
    · intro y
      obtain ⟨z, hz⟩ := hg.map_surjective y
      exact ⟨(), z, hz⟩
    · intro i
      let e := sq.isoIsPullback _ _ (IsPullback.of_hasPullback f g).flip
      have he : e.hom ≫ pullback.snd f g = pZ :=
        sq.isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback f g).flip
      exact (MorphismProperty.cancel_left_of_respectsIso
        (@UniversallyInjective S) e.hom _).mp (he.symm ▸ hp)

/-- Universal injectivity is local at the target for the étale precoverage.
This instance makes no assertion of locality at the source. -/
instance isLocalAtTarget_etale {S : Scheme.{u}} :
    MorphismProperty.IsLocalAtTarget
      (@UniversallyInjective S : MorphismProperty (AlgebraicSpace S))
      (@etalePrecoverage S) := by
  apply MorphismProperty.IsLocalAtTarget.mk_of_isStableUnderBaseChange
  intro X Y f 𝒰 h
  apply of_jointlySurjective f 𝒰.X 𝒰.f
  · intro y
    have hcover := ((ofArrows_mem_etalePrecoverage_iff 𝒰.f).mp 𝒰.mem₀).2
    have hy : y ∈ ⋃ i, Set.range (Points.map (𝒰.f i)) := by rw [hcover]; trivial
    simpa only [Set.mem_iUnion, Set.mem_range] using hy
  · exact h

end UniversallyInjective

/-- The scheme field-point criterion restricted to morphisms over a fixed base. -/
private theorem universallyInjective_over_iff_fieldPoints {S : Scheme.{u}} {T U : Over S} (q : T ⟶ U) :
    AlgebraicGeometry.UniversallyInjective q.left ↔
      ∀ (K : Type u) [Field K] (σ : Spec (.of K) ⟶ S),
        Function.Injective (fun a : Over.mk σ ⟶ T ↦ a ≫ q) := by
  constructor
  · intro h K _ σ a b hab
    apply Over.OverMorphism.ext
    have hK : ∀ (K : Type u) [Field K],
        Function.Injective (fun a : Spec (.of K) ⟶ T.left ↦ a ≫ q.left) :=
      ((tfae_universallyInjective q.left).out 0 1).mp h
    exact hK K (congrArg (fun z => z.left) hab)
  · intro h
    apply ((tfae_universallyInjective q.left).out 0 1 (by rfl) (by rfl)).mpr
    intro K _ a b hab
    change a ≫ q.left = b ≫ q.left at hab
    have hb : b ≫ T.hom = a ≫ T.hom := by
      rw [← Over.w q, ← Category.assoc, ← Category.assoc, hab]
    have he : (CategoryTheory.Over.homMk a : Over.mk (a ≫ T.hom) ⟶ T) =
        CategoryTheory.Over.homMk b hb :=
      h K _ (by
        apply Over.OverMorphism.ext
        exact hab)
    exact congrArg (fun z => z.left) he

set_option backward.isDefEq.respectTransparency false in
/-- A representable morphism of algebraic spaces over a scheme is universally
injective, as tested on represented scheme pullbacks, if and only if it is
injective on points valued in every field over the base scheme. -/
theorem universallyInjective_iff_injectiveOnFieldPoints
    {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) :
    (over (@AlgebraicGeometry.UniversallyInjective : MorphismProperty Scheme.{u})).presheaf f ↔
      injectiveOnFieldPoints f := by
  constructor
  · intro h K _ σ
    change Function.Injective
      (fun x : yoneda.obj (CategoryTheory.Over.mk σ) ⟶ X.functorOfPoints ↦ x ≫ f)
    intro a b hab
    let y := a ≫ f
    let sq := h.rep.isPullback y
    let l₁ := sq.lift a (𝟙 _) (by exact (Category.id_comp _).symm)
    let l₂ := sq.lift b (𝟙 _) (by simpa [y] using hab.symm)
    have he : yoneda.preimage l₁ ≫ h.rep.snd y =
        yoneda.preimage l₂ ≫ h.rep.snd y := by
      apply yoneda.map_injective
      simp only [Functor.map_comp, Functor.map_preimage]
      exact (sq.lift_snd _ _ _).trans (sq.lift_snd _ _ _).symm
    have hl : l₁ = l₂ := by
      have he' := (universallyInjective_over_iff_fieldPoints _).mp (h.property_snd y) K σ he
      simpa only [Functor.map_preimage] using congrArg (fun z => yoneda.map z) he'
    calc
      a = l₁ ≫ h.rep.fst y := (sq.lift_fst _ _ _).symm
      _ = l₂ ≫ h.rep.fst y := congrArg (fun z => z ≫ h.rep.fst y) hl
      _ = b := sq.lift_fst _ _ _
  · intro h
    refine ⟨hf, ?_⟩
    intro T U y a q sq
    apply (universallyInjective_over_iff_fieldPoints q).mpr
    intro K _ σ l₁ l₂ he
    change l₁ ≫ q = l₂ ≫ q at he
    apply yoneda.map_injective
    apply sq.hom_ext
    · apply h K σ
      calc
        (yoneda.map l₁ ≫ a) ≫ f = (yoneda.map l₁ ≫ yoneda.map q) ≫ y := by
          rw [Category.assoc, sq.w, ← Category.assoc]
        _ = (yoneda.map l₂ ≫ yoneda.map q) ≫ y := by
          rw [← Functor.map_comp, ← Functor.map_comp, he]
        _ = (yoneda.map l₂ ≫ a) ≫ f := by
          symm
          rw [Category.assoc, sq.w, ← Category.assoc]
    · simpa only [Functor.map_comp] using congrArg (fun z => yoneda.map z) he

end AlgebraicGeometry.AlgebraicSpace
