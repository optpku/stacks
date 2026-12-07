module

public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Etale.Cancellation

/-!
# Pullback on the spaces-étale site

A morphism of algebraic spaces induces the base-change functor `V ↦ X ×_Y V` on the
étale sites of algebraic spaces, as `MorphismProperty.Over.pullback`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits CategoryTheory.MorphismProperty
noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Base change along `f` on the étale sites of algebraic spaces, sending `V` to `X ×_Y V`. -/
noncomputable abbrev spacesEtalePullback {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    spacesEtaleSite Y ⥤ spacesEtaleSite X :=
  MorphismProperty.Over.pullback (@Etale S) ⊤ f

/-- Base change along a composite is the composite of the base-change functors, up to the
canonical isomorphism of chosen fibre products. -/
noncomputable def spacesEtalePullbackComp {X Y Z : AlgebraicSpace S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    spacesEtalePullback (f ≫ g) ≅ spacesEtalePullback g ⋙ spacesEtalePullback f :=
  MorphismProperty.Over.pullbackComp f g

set_option backward.isDefEq.respectTransparency false

/-- The projection from base change is cartesian on every arrow. -/
theorem spacesEtalePullback.projection_isPullback {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {U V : spacesEtaleSite Y} (g : U ⟶ V) :
    IsPullback ((spacesEtalePullback f).map g).left (pullback.fst U.hom f)
      (pullback.fst V.hom f) g.left := by
  have hf : ((spacesEtalePullback f).map g).left ≫ pullback.fst V.hom f =
      pullback.fst U.hom f ≫ g.left := by
    simp only [spacesEtalePullback, MorphismProperty.Over.pullback_map_left, pullback.lift_fst]
  have hs : ((spacesEtalePullback f).map g).left ≫ pullback.snd V.hom f =
      pullback.snd U.hom f := by
    simp only [spacesEtalePullback, MorphismProperty.Over.pullback_map_left, pullback.lift_snd]
  apply IsPullback.of_right (h₁₂ := pullback.snd V.hom f)
    (h₂₂ := V.hom) ?_ hf (IsPullback.of_hasPullback V.hom f).flip
  have hw : g.left ≫ V.hom = U.hom := g.w
  rw [hs, hw]
  exact (IsPullback.of_hasPullback U.hom f).flip

namespace SpacesEtaleCover

/-- The actual fibre product of two arrows in the étale site. -/
def obj {Y : AlgebraicSpace S} {U V W : spacesEtaleSite Y} (g : U ⟶ W) (q : V ⟶ W) :
    spacesEtaleSite Y := by
  letI : Etale U.hom := U.prop
  letI : Etale V.hom := V.prop
  letI : Etale W.hom := W.prop
  letI : Etale g.left := Etale.of_comp_eq U.hom W.hom g.left g.w
  exact MorphismProperty.Over.mk ⊤ (pullback.snd g.left q.left ≫ V.hom) inferInstance

/-- Projection to the second member of the fibre product. -/
def snd {Y : AlgebraicSpace S} {U V W : spacesEtaleSite Y} (g : U ⟶ W) (q : V ⟶ W) :
    obj g q ⟶ V :=
  MorphismProperty.Over.homMk (pullback.snd g.left q.left) rfl

/-- Projection to the first member of the fibre product. -/
def fst {Y : AlgebraicSpace S} {U V W : spacesEtaleSite Y} (g : U ⟶ W) (q : V ⟶ W) :
    obj g q ⟶ U :=
  MorphismProperty.Over.homMk (pullback.fst g.left q.left) (by
    change pullback.fst g.left q.left ≫ U.hom = pullback.snd g.left q.left ≫ V.hom
    have hg : g.left ≫ W.hom = U.hom := g.w
    have hq : q.left ≫ W.hom = V.hom := q.w
    rw [← hg, ← hq, ← Category.assoc, pullback.condition, Category.assoc])

/-- The site projections satisfy the fibre-product equation. -/
theorem condition {Y : AlgebraicSpace S} {U V W : spacesEtaleSite Y}
    (g : U ⟶ W) (q : V ⟶ W) : fst g q ≫ g = snd g q ≫ q := by
  apply MorphismProperty.Over.Hom.ext
  exact pullback.condition

/-- Pulling a jointly surjective family back along a site arrow remains jointly surjective. -/
theorem cover {Y : AlgebraicSpace S} {U V : spacesEtaleSite Y}
    {I : Type u} (W : I → spacesEtaleSite Y) (g : ∀ i, W i ⟶ U)
    (h : ⋃ i, Set.range (Points.map (g i).left) = Set.univ) (q : V ⟶ U) :
    Presieve.ofArrows (fun i ↦ obj (g i) q) (fun i ↦ snd (g i) q) ∈
      spacesEtalePrecoverage Y V := by
  refine ⟨I, inferInstance, _, _, rfl, Set.eq_univ_of_forall fun p ↦ ?_⟩
  have hit : Points.map q.left p ∈ ⋃ i, Set.range (Points.map (g i).left) := by
    rw [h]; trivial
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hit
  obtain ⟨t, ht, hp⟩ := Points.exists_of_map_eq
    (IsPullback.of_hasPullback (g i).left q.left) z p hz
  exact Set.mem_iUnion.mpr ⟨i, t, hp⟩

end SpacesEtaleCover

/-- Actual jointly surjective families stay jointly surjective after base change. -/
theorem spacesEtalePullback.precoverage_cover {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {U : spacesEtaleSite Y} {R : Presieve U} (hR : R ∈ spacesEtalePrecoverage Y U) :
    (Sieve.generate R).functorPushforward (spacesEtalePullback f) ∈
      spacesEtaleTopology X ((spacesEtalePullback f).obj U) := by
  obtain ⟨I, hI, W, g, rfl, h⟩ := hR
  let F := spacesEtalePullback f
  have cover : Presieve.ofArrows (fun i ↦ F.obj (W i)) (fun i ↦ F.map (g i)) ∈
      spacesEtalePrecoverage X (F.obj U) := by
    refine ⟨I, hI, _, _, rfl, Set.eq_univ_of_forall fun p ↦ ?_⟩
    have hit : Points.map (pullback.fst U.hom f) p ∈
        ⋃ i, Set.range (Points.map (g i).left) := by rw [h]; trivial
    obtain ⟨i, z, hz⟩ := Set.mem_iUnion.mp hit
    obtain ⟨t, ht, hp⟩ := Points.exists_of_map_eq
      (spacesEtalePullback.projection_isPullback f (g i)).flip z p hz
    exact Set.mem_iUnion.mpr ⟨i, t, hp⟩
  apply (spacesEtaleTopology X).superset_covering _
    (Precoverage.generate_mem_toGrothendieck cover)
  apply (Sieve.generate_le_iff _ _).mpr
  rintro V g ⟨i⟩
  exact Sieve.image_mem_functorPushforward _ _ (Sieve.le_generate _ _ _ ⟨i⟩)

/-- The image of every pullback of a generating cover is covering. -/
theorem spacesEtalePullback.pullback_precoverage_cover {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    {U V : spacesEtaleSite Y} {R : Presieve U} (hR : R ∈ spacesEtalePrecoverage Y U)
    (q : V ⟶ U) :
    ((Sieve.generate R).pullback q).functorPushforward (spacesEtalePullback f) ∈
      spacesEtaleTopology X ((spacesEtalePullback f).obj V) := by
  obtain ⟨I, hI, W, g, rfl, h⟩ := hR
  have hc := spacesEtalePullback.precoverage_cover f (SpacesEtaleCover.cover W g h q)
  apply (spacesEtaleTopology X).superset_covering _ hc
  apply Sieve.functorPushforward_monotone
  apply (Sieve.generate_le_iff _ _).mpr
  rintro T a ⟨i⟩
  change Sieve.generate (Presieve.ofArrows W g) (SpacesEtaleCover.snd (g i) q ≫ q)
  rw [← SpacesEtaleCover.condition]
  exact (Sieve.generate (Presieve.ofArrows W g)).downward_closed
    (Sieve.le_generate _ _ _ ⟨i⟩) _

/-- Compatibility is preserved by the explicit fibre product of étale objects. -/
theorem spacesEtalePullback.compatiblePreserving {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    CompatiblePreserving.{u + 1} (spacesEtaleTopology X) (spacesEtalePullback f) := by
  constructor
  intro H Z T x hx U V W a b g q hg hq hab
  let F := spacesEtalePullback f
  let P := SpacesEtaleCover.obj g q
  let p := SpacesEtaleCover.fst g q
  let r := SpacesEtaleCover.snd g q
  have he : a.left ≫ pullback.fst U.hom f ≫ g.left =
      b.left ≫ pullback.fst V.hom f ≫ q.left := by
    have e := congrArg (fun k ↦ k.left ≫ pullback.fst Z.hom f) hab
    simpa only [MorphismProperty.Comma.comp_left, Category.assoc,
      spacesEtalePullback, MorphismProperty.Over.pullback_map_left, pullback.lift_fst] using e
  let l : W.left ⟶ P.left := pullback.lift
    (a.left ≫ pullback.fst U.hom f) (b.left ≫ pullback.fst V.hom f) he
  have aw : a.left ≫ pullback.snd U.hom f = W.hom := a.w
  have bw : b.left ≫ pullback.snd V.hom f = W.hom := b.w
  have hl : l ≫ P.hom = W.hom ≫ f := by
    change l ≫ (pullback.snd g.left q.left ≫ V.hom) = W.hom ≫ f
    dsimp only [l]
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, pullback.condition,
      ← Category.assoc, bw]
  let c : W ⟶ F.obj P := MorphismProperty.Over.homMk
    (pullback.lift l W.hom hl) (pullback.lift_snd _ _ _)
  have hc₁ : c ≫ F.map p = a := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext <;>
      simp [c, F, p, SpacesEtaleCover.fst, spacesEtalePullback,
        MorphismProperty.Over.pullback_map_left, l, aw]
  have hc₂ : c ≫ F.map r = b := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext <;>
      simp [c, F, r, SpacesEtaleCover.snd, spacesEtalePullback,
        MorphismProperty.Over.pullback_map_left, l, bw]
  have e := congrArg (H.obj.map c.op) (hx p r hg hq (SpacesEtaleCover.condition g q))
  change H.obj.map c.op (H.obj.map (F.map p).op (x g hg)) =
    H.obj.map c.op (H.obj.map (F.map r).op (x q hq)) at e
  rw [← hc₁, ← hc₂]
  simpa only [op_comp, Functor.map_comp, types_comp_apply] using! e

/-- Base change along `f` is continuous for the étale topologies of algebraic spaces. -/
instance spacesEtalePullback_isContinuous {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    (spacesEtalePullback f).IsContinuous (spacesEtaleTopology Y) (spacesEtaleTopology X) where
  op_comp_isSheaf_of_types H := by
    apply (Precoverage.isSheaf_toGrothendieck_iff _).mpr
    intro U V q R hR
    let F := spacesEtalePullback f
    let T := (Sieve.generate R).pullback q
    have hT := spacesEtalePullback.pullback_precoverage_cover f hR q
    have hF := spacesEtalePullback.compatiblePreserving f
    intro x hx
    apply existsUnique_of_exists_of_unique
    · have hh := (isSheaf_iff_isSheaf_of_type _ _).mp H.2 _ hT
      exact ⟨hh.amalgamate (x.functorPushforward F) (hx.functorPushforward hF),
        fun W g hg ↦ (hh.isAmalgamation (hx.functorPushforward hF) (F.map g) _).trans
          (hF.apply_map _ hx hg)⟩
    · intro y₁ y₂ hy₁ hy₂
      apply (((isSheaf_iff_isSheaf_of_type _ _).mp H.2).isSeparated _ hT).ext
      rintro W _ ⟨Z, g, h, hg, rfl⟩
      simpa using! congrArg _ ((hy₁ g hg).trans (hy₂ g hg).symm)

/-- Continuous base change preserves all covering sieves. -/
theorem spacesEtalePullback.coverPreserving {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    CoverPreserving (spacesEtaleTopology Y) (spacesEtaleTopology X) (spacesEtalePullback f) :=
  CoverPreserving.of_isContinuous _ _ _

end AlgebraicGeometry.AlgebraicSpace
