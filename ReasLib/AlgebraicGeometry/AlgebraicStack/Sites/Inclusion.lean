module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Morphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Sites
import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType.Cancellation
import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFiniteType.Smooth
import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Representable
import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Slice
import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ProjectionEquivalence.Left
import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Bilimit
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory

noncomputable section

universe u v w z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace SmallSectionCharts

open GroupoidsOver.Sheafification

section Restriction

variable {C : Type v} [Category.{u} C]
  {D : Type u} [Category.{u} D] (P : ObjectProperty C)
  (x : P.FullSubcategory) (F : D ⥤ Over x.obj)

/-- Keep precisely those local charts whose domains belong to the given
full subcategory. The chart index category remains in universe `u`. -/
abbrev Admissible :=
  ObjectProperty.FullSubcategory (fun d : D => P (F.obj d).left)

/-- An admissible chart retains its actual arrow to the fixed site object. -/
def toSlice : Admissible P x F ⥤ Over x where
  obj d := Over.mk
    (show (⟨(F.obj d.obj).left, d.property⟩ : P.FullSubcategory) ⟶ x from
      ObjectProperty.homMk (F.obj d.obj).hom)
  map f := Over.homMk (ObjectProperty.homMk (F.map f.hom).left) (by
    apply ObjectProperty.hom_ext
    exact Over.w (F.map f.hom))
  map_id d := by
    ext
    exact congrArg (fun f => f.left) (F.map_id d.obj)
  map_comp f g := by
    ext
    exact congrArg (fun f => f.left) (F.map_comp f.hom g.hom)

/-- Add the identity chart literally, rather than choosing an isomorphic
representative of the fixed object. -/
abbrev Pointed := PointedBasis (toSlice P x F) (Over.mk (𝟙 x))

/-- The pointed local chart category maps to the actual slice of the site. -/
def pointedToSlice : Pointed P x F ⥤ Over x :=
  pointedInclusion (toSlice P x F) (Over.mk (𝟙 x))

@[simp]
theorem pointedToSlice_none :
    (pointedToSlice P x F).obj (none : Pointed P x F) = Over.mk (𝟙 x) := rfl

end Restriction

/-- The literal site axioms give a selected refinement of every generated
 covering sieve. The proof follows cover generation, so the refinement
 interfaces below do not depend on an admitted cover-basis bridge. -/
theorem selectedCoverBasis {C : Type v} [Category.{w} C]
    (J : Precoverage C) [J.IsSite] {a : C} (R : Sieve a)
    (hR : R ∈ J.toGrothendieck a) : ∃ T ∈ J a, Sieve.generate T ≤ R := by
  classical
  induction hR with
  | of a T hT => exact ⟨T, hT, le_rfl⟩
  | top a =>
    exact ⟨Presieve.singleton (𝟙 a), Precoverage.mem_coverings_of_isIso _, le_top⟩
  | pullback a R hR b f ih =>
    obtain ⟨T, hT, hTR⟩ := ih
    letI : T.HasPullbacks f := Precoverage.hasPullbacks_of_mem f hT
    refine ⟨T.pullbackArrows f,
      Precoverage.IsStableUnderPullbackArrows.pullbackArrows_mem f hT, ?_⟩
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨c, g, hg⟩
    letI := T.hasPullback f hg
    change R (Limits.pullback.snd g f ≫ f)
    rw [← Limits.pullback.condition]
    exact R.downward_closed (hTR _ (Sieve.le_generate _ _ _ hg)) _
  | transitive a R T hR hT ihR ihT =>
    obtain ⟨U, hU, hUR⟩ := ihR
    have H : ∀ (b : C) (f : b ⟶ a) (hf : U f),
        ∃ V ∈ J b, Sieve.generate V ≤ T.pullback f := by
      intro b f hf
      exact ihT (hUR _ (Sieve.le_generate _ _ _ hf))
    choose V hV hVT using H
    refine ⟨U.bind (fun {b} {f} hf => V b f hf),
      Precoverage.IsStableUnderBind.bind_mem hU
        (fun {b} f hf => V b f hf) (fun {b} f hf => hV b f hf), ?_⟩
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨b, g, f, hf, hg, rfl⟩
    exact hVT b f hf _ (Sieve.le_generate _ _ _ hg)

section ActualRefinement

variable (Z : GroupoidsOver S) (Q : ObjectProperty Z.total)
  (x : Q.FullSubcategory) {P : MorphismProperty Scheme.{u}}
  [P.IsMultiplicative] [P.RespectsIso]
  (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @AlgebraicGeometry.LocallyOfFiniteType.{u})
  (hQ : ∀ {a b : Z.total} (f : a ⟶ b), P (Z.p.map f).left → Q b → Q a)

/-- The selected precoverage on a full subcategory, retaining the actual
 projected scheme covering families. -/
def subsitePrecoverage : Precoverage Q.FullSubcategory :=
  (Scheme.precoverage P).comap (Q.ι ⋙ Z.p ⋙ Over.forget S)

/-- A component of the actual affine refinement survives `Admissible`.
 The stability assumption is on covering arrows, not all arrows into `x`. -/
def affineAdmissibleIndex
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left)
    (k : (stackAffineCoverRefinement Z x.obj hOpen 𝒰).I₀) :
    Admissible Q x (stackLocalToSlice Z x.obj) :=
  ⟨stackAffineCoverRefinementIndex Z x.obj hP 𝒰 k.1 k.2,
    stackAffineCoverRefinement_property Z x.obj hOpen hP Q hQ x.property 𝒰 k.1 k.2⟩

/-- The index of the same component in the pointed chart category. -/
def affinePointedIndex
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left)
    (k : (stackAffineCoverRefinement Z x.obj hOpen 𝒰).I₀) :
    Pointed Q x (stackLocalToSlice Z x.obj) :=
  some (affineAdmissibleIndex Z Q x hOpen hP hQ 𝒰 k)

/-- A covering family in the actual full subcategory, represented by the
 surviving small chart indices and their specified arrows to `x`. -/
def affineAdmissibleCover
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left) :
    PreZeroHypercover.{u} x where
  I₀ := (stackAffineCoverRefinement Z x.obj hOpen 𝒰).I₀
  X k := ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj
    (affinePointedIndex Z Q x hOpen hP hQ 𝒰 k)).left
  f k := ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj
    (affinePointedIndex Z Q x hOpen hP hQ 𝒰 k)).hom

/-- Filtering changes only the property proof attached to the existing chart. -/
theorem affineAdmissibleCover_obj
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left)
    (k : (stackAffineCoverRefinement Z x.obj hOpen 𝒰).I₀) :
    ((affineAdmissibleCover Z Q x hOpen hP hQ 𝒰).X k).obj =
      ((stackLocalToSlice Z x.obj).obj
        (stackAffineCoverRefinementIndex Z x.obj hP 𝒰 k.1 k.2)).left := rfl

/-- The covering arrow is literally the existing chart's arrow to `x`. -/
theorem affineAdmissibleCover_hom
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left)
    (k : (stackAffineCoverRefinement Z x.obj hOpen 𝒰).I₀) :
    ((affineAdmissibleCover Z Q x hOpen hP hQ 𝒰).f k).hom =
      ((stackLocalToSlice Z x.obj).obj
        (stackAffineCoverRefinementIndex Z x.obj hP 𝒰 k.1 k.2)).hom := rfl

/-- The covering arrows already exist in the pointed admissible chart
 category, with target the literal identity chart. -/
def affinePointedCoverArrow
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left)
    (k : (stackAffineCoverRefinement Z x.obj hOpen 𝒰).I₀) :
    affinePointedIndex Z Q x hOpen hP hQ 𝒰 k ⟶
      (none : Pointed Q x (stackLocalToSlice Z x.obj)) :=
  ⟨Over.homMk ((affineAdmissibleCover Z Q x hOpen hP hQ 𝒰).f k)
    (Category.comp_id _)⟩

/-- The family in the actual small chart category whose image is the
 admissible cover on the original site. No source-topology assertion is
 built into this data. -/
def affinePointedCover
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left) :
    PreZeroHypercover.{u} (C := Pointed Q x (stackLocalToSlice Z x.obj)) none where
  I₀ := (stackAffineCoverRefinement Z x.obj hOpen 𝒰).I₀
  X := affinePointedIndex Z Q x hOpen hP hQ 𝒰
  f := affinePointedCoverArrow Z Q x hOpen hP hQ 𝒰

/-- The image family is exactly the specified admissible affine cover. -/
theorem affinePointedCover_map
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left) :
    (affinePointedCover Z Q x hOpen hP hQ 𝒰).map
      (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x) =
        affineAdmissibleCover Z Q x hOpen hP hQ 𝒰 := rfl

/-- Admissible filtering preserves this selected covering family, including
 joint surjectivity of its projected scheme arrows. -/
theorem affineAdmissibleCover_mem
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left) :
    (affineAdmissibleCover Z Q x hOpen hP hQ 𝒰).presieve₀ ∈
      subsitePrecoverage Z Q (P := P) x := by
  change Presieve.map (Q.ι ⋙ Z.p ⋙ Over.forget S)
    (Presieve.ofArrows _ _) ∈ Scheme.precoverage P (Z.p.obj x.obj).left
  rw [Presieve.map_ofArrows]
  exact (stackAffineCoverRefinementBaseCover Z x.obj hOpen hP 𝒰).mem₀

/-- The actual admissible affine cover refines the original full-subcategory
 sieve whenever the prescribed scheme cover lies in its projected sieve. -/
theorem affineAdmissibleCover_refines
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left) (R : Sieve x)
    (h𝒰 : ∀ i, (((R.functorPushforward Q.ι).functorPushforward Z.p).functorPushforward
      (Over.forget S)) (𝒰.f i)) :
    (affineAdmissibleCover Z Q x hOpen hP hQ 𝒰).sieve₀ ≤ R := by
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨k⟩
  have hk := stackAffineCoverRefinement_mem_sieve Z x.obj hOpen hP 𝒰
    (R.functorPushforward Q.ι) h𝒰 k.1 k.2
  rw [← Sieve.functorPullback_functorPushforward_eq Q.ι (S := R)]
  exact hk

/-- Every cover in the selected full-subcategory site has a genuine cover
 by admissible small affine representatives. This statement supplies the
 coverage needed for local calculations, rather than global cover density. -/
theorem exists_affineAdmissibleCover_refinement [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite] (R : Sieve x)
    (hR : R ∈ (subsitePrecoverage Z Q (P := P)).toGrothendieck x) :
    ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj x.obj).left,
      (affineAdmissibleCover Z Q x hOpen hP hQ 𝒰).sieve₀ ≤ R := by
  obtain ⟨R₀, hR₀, hle⟩ := selectedCoverBasis (subsitePrecoverage Z Q (P := P)) R hR
  have hScheme : R.functorPushforward (Q.ι ⋙ Z.p ⋙ Over.forget S) ∈
      Scheme.grothendieckTopology P (Z.p.obj x.obj).left := by
    apply (Scheme.grothendieckTopology P).superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck hR₀)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨hf⟩
    exact Presieve.image_mem_functorPushforward _ _ (hle _ (Sieve.le_generate _ _ _ hf))
  rw [Sieve.functorPushforward_comp, Sieve.functorPushforward_comp] at hScheme
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hScheme
  refine ⟨𝒰, affineAdmissibleCover_refines Z Q x hOpen hP hQ 𝒰 R ?_⟩
  intro i
  exact h𝒰 _ _ ⟨i⟩

/-- The admissible affine refinement at any slice object retains the
 composite arrow to the fixed target. -/
def affineAdmissibleOverCover (z : Over x)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj z.left.obj).left) :
    PreZeroHypercover.{u} z where
  I₀ := (affineAdmissibleCover Z Q z.left hOpen hP hQ 𝒰).I₀
  X k := Over.mk ((affineAdmissibleCover Z Q z.left hOpen hP hQ 𝒰).f k ≫ z.hom)
  f k := Over.homMk ((affineAdmissibleCover Z Q z.left hOpen hP hQ 𝒰).f k) rfl

/-- This is an actual covering family in the slice topology. -/
theorem affineAdmissibleOverCover_mem (z : Over x)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj z.left.obj).left) :
    (affineAdmissibleOverCover Z Q x hOpen hP hQ z 𝒰).sieve₀ ∈
      (subsitePrecoverage Z Q (P := P)).toGrothendieck.over x z := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact Precoverage.generate_mem_toGrothendieck
    (affineAdmissibleCover_mem Z Q z.left hOpen hP hQ 𝒰)

/-- Cover refinement after admissible filtering is available at every
 slice object, not just at the identity chart. -/
theorem exists_affineAdmissibleOverCover_refinement [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite] (z : Over x) (R : Sieve z)
    (hR : R ∈ (subsitePrecoverage Z Q (P := P)).toGrothendieck.over x z) :
    ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (Z.p.obj z.left.obj).left,
      (affineAdmissibleOverCover Z Q x hOpen hP hQ z 𝒰).sieve₀ ≤ R := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h𝒰⟩ := exists_affineAdmissibleCover_refinement Z Q z.left hOpen hP hQ _ hR
  refine ⟨𝒰, ?_⟩
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  apply (Sieve.overEquiv_iff R _).mp
  exact h𝒰 _ (Sieve.le_generate _ _ _ ⟨i⟩)

/-- The source precoverage of the fixed pointed chart category records the
actual projected scheme covering families. -/
def pointedPrecoverage : Precoverage (Pointed Q x (stackLocalToSlice Z x.obj)) :=
  (Scheme.precoverage P).comap
    (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x ⋙
      Q.ι ⋙ Z.p ⋙ Over.forget S)

/-- The projected source precoverage is the literal comap of the selected
subsite precoverage along the pointed chart functor. -/
theorem pointedPrecoverage_eq_comap :
    pointedPrecoverage Z Q x (P := P) =
      (subsitePrecoverage Z Q (P := P)).comap
        (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x) := by
  simpa only [pointedPrecoverage, subsitePrecoverage, Functor.assoc] using
    Precoverage.comap_comp
      (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x)
      (Q.ι ⋙ Z.p ⋙ Over.forget S) (Scheme.precoverage P)

/-- The unconditional comparison is with the restricted topology. Passing
from this bound to the induced topology additionally requires continuity. -/
theorem pointedPrecoverage_le_restrictedTopology :
    (pointedPrecoverage Z Q x (P := P)).toGrothendieck ≤
      (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x).restrictedTopology
        (subsitePrecoverage Z Q (P := P)).toGrothendieck := by
  rw [pointedPrecoverage_eq_comap]
  exact Precoverage.toGrothendieck_comap_le_restrictedTopology
    (F := pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x)
    (subsitePrecoverage Z Q (P := P))

/-- The same bound applies in each actual slice of the pointed chart category. -/
theorem pointedPrecoverage_over_le_restrictedTopology
    (d : Pointed Q x (stackLocalToSlice Z x.obj)) :
    (pointedPrecoverage Z Q x (P := P)).toGrothendieck.over d ≤
      ((pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x).restrictedTopology
        (subsitePrecoverage Z Q (P := P)).toGrothendieck).over d := by
  intro z R hR
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  apply pointedPrecoverage_le_restrictedTopology Z Q x
  exact hR

/-- At an admissible chart, refine its cover inside the same finite-type
chart category based at `x`. Source stability is applied to the constructed
covering arrows, so it does not assume that arbitrary arrows preserve `Q`. -/
def admissibleChartCover
    (d : Admissible Q x (stackLocalToSlice Z x.obj))
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((stackLocalToSlice Z x.obj).obj d.obj).left).left) :
    PreZeroHypercover.{u} (C := Pointed Q x (stackLocalToSlice Z x.obj))
      (some d) where
  I₀ := (stackLocalChartCover Z x.obj d.obj hP 𝒰).I₀
  X k := some ⟨(stackLocalChartCover Z x.obj d.obj hP 𝒰).X k,
    hQ ((stackLocalToSlice Z x.obj).map
      ((stackLocalChartCover Z x.obj d.obj hP 𝒰).f k)).left
      ((stackLocalChartBaseCover Z x.obj d.obj hOpen hP 𝒰).map_prop k) d.property⟩
  f k := ⟨Over.homMk (ObjectProperty.homMk
    ((stackLocalToSlice Z x.obj).map
      ((stackLocalChartCover Z x.obj d.obj hP 𝒰).f k)).left) (by
        apply ObjectProperty.hom_ext
        exact Over.w ((stackLocalToSlice Z x.obj).map
          ((stackLocalChartCover Z x.obj d.obj hP 𝒰).f k)))⟩

/-- The projected family is the specified Cartesian chart cover, including
its joint surjectivity. This is a source-cover proof, not cocontinuity assumed
as a hypothesis. -/
theorem admissibleChartCover_mem
    (d : Admissible Q x (stackLocalToSlice Z x.obj))
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((stackLocalToSlice Z x.obj).obj d.obj).left).left) :
    (admissibleChartCover Z Q x hOpen hP hQ d 𝒰).presieve₀ ∈
      pointedPrecoverage Z Q x (P := P) (some d) := by
  change Presieve.map _ (Presieve.ofArrows _ _) ∈ Scheme.precoverage P _
  rw [Presieve.map_ofArrows]
  exact (stackLocalChartBaseCover Z x.obj d.obj hOpen hP 𝒰).mem₀

/-- A cover lift at every object of one fixed pointed chart category. The
`none` case is the literal identity chart; the `some` case retains the
original base `x` throughout every further affine refinement. -/
def pointedChartCover (d : Pointed Q x (stackLocalToSlice Z x.obj))
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left.obj).left) :
    PreZeroHypercover.{u} d :=
  match d with
  | none => affinePointedCover Z Q x hOpen hP hQ 𝒰
  | some e => admissibleChartCover Z Q x hOpen hP hQ e 𝒰

/-- The lift covers in the original projected source precoverage. -/
theorem pointedChartCover_mem (d : Pointed Q x (stackLocalToSlice Z x.obj))
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left.obj).left) :
    (pointedChartCover Z Q x hOpen hP hQ d 𝒰).presieve₀ ∈
      pointedPrecoverage Z Q x (P := P) d := by
  cases d with
  | none =>
    change Presieve.map _ (Presieve.ofArrows _ _) ∈ Scheme.precoverage P _
    rw [Presieve.map_ofArrows]
    exact (stackAffineCoverRefinementBaseCover Z x.obj hOpen hP 𝒰).mem₀
  | some e => exact admissibleChartCover_mem Z Q x hOpen hP hQ e 𝒰

/-- In particular this is covering in the source topology, without any
assumption that charts at `x` cover other objects of the ambient site. -/
theorem pointedChartCover_mem_topology
    (d : Pointed Q x (stackLocalToSlice Z x.obj))
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left.obj).left) :
    (pointedChartCover Z Q x hOpen hP hQ d 𝒰).sieve₀ ∈
      (pointedPrecoverage Z Q x (P := P)).toGrothendieck d :=
  Precoverage.generate_mem_toGrothendieck
    (pointedChartCover_mem Z Q x hOpen hP hQ d 𝒰)

/-- The image of this explicit chart cover is a covering in the actual
subsite, as follows directly from its projected scheme family. -/
theorem pointedChartCover_image_mem
    (d : Pointed Q x (stackLocalToSlice Z x.obj))
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left.obj).left) :
    (pointedChartCover Z Q x hOpen hP hQ d 𝒰).sieve₀.functorPushforward
      (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x) ∈
        (subsitePrecoverage Z Q (P := P)).toGrothendieck _ := by
  rw [← Sieve.generate_map_eq_functorPushforward]
  apply Precoverage.generate_mem_toGrothendieck
  have h := pointedChartCover_mem Z Q x hOpen hP hQ d 𝒰
  rw [pointedPrecoverage_eq_comap] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Every image arrow lies in any target sieve containing the prescribed
scheme cover. This transports refinements at arbitrary charts, rather than
only at the literal identity chart. -/
theorem pointedChartCover_refines
    (d : Pointed Q x (stackLocalToSlice Z x.obj))
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left.obj).left)
    (R : Sieve ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left)
    (h𝒰 : ∀ i, (((R.functorPushforward Q.ι).functorPushforward Z.p).functorPushforward
      (Over.forget S)) (𝒰.f i)) :
    (pointedChartCover Z Q x hOpen hP hQ d 𝒰).sieve₀ ≤
      R.functorPullback (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x) := by
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨k⟩
  cases d with
  | none =>
    exact affineAdmissibleCover_refines Z Q x hOpen hP hQ 𝒰 R h𝒰 _
      (Sieve.le_generate _ _ _ ⟨k⟩)
  | some e =>
    rw [← Sieve.functorPullback_functorPushforward_eq Q.ι (S := R)]
    change (R.functorPushforward Q.ι)
      ((stackLocalToSlice Z x.obj).map
        ((stackLocalChartCover Z x.obj e.obj hP 𝒰).f k)).left
    rw [← sieve_pull_push Z.p (R.functorPushforward Q.ι)]
    change ((R.functorPushforward Q.ι).functorPushforward Z.p)
      (Z.p.map ((stackLocalToSlice Z x.obj).map
        ((stackLocalChartCover Z x.obj e.obj hP 𝒰).f k)).left)
    rw [← Sieve.functorPullback_functorPushforward_overForget
      ((R.functorPushforward Q.ι).functorPushforward Z.p)]
    change (((R.functorPushforward Q.ι).functorPushforward Z.p).functorPushforward
      (Over.forget S)) (Z.p.map ((stackLocalToSlice Z x.obj).map
        ((stackLocalChartCover Z x.obj e.obj hP 𝒰).f k)).left).left
    rw [stackLocalChartCover_map]
    rw [← Category.assoc, ← Category.assoc]
    exact Sieve.downward_closed _ (h𝒰 k.1) _

/-- The same source cover in any slice of the fixed pointed category. -/
def pointedChartOverCover {d : Pointed Q x (stackLocalToSlice Z x.obj)} (z : Over d)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj z.left).left.obj).left) :
    PreZeroHypercover.{u} z where
  I₀ := (pointedChartCover Z Q x hOpen hP hQ z.left 𝒰).I₀
  X k := Over.mk ((pointedChartCover Z Q x hOpen hP hQ z.left 𝒰).f k ≫ z.hom)
  f k := Over.homMk ((pointedChartCover Z Q x hOpen hP hQ z.left 𝒰).f k) rfl

theorem pointedChartOverCover_mem
    {d : Pointed Q x (stackLocalToSlice Z x.obj)} (z : Over d)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (Z.p.obj ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj z.left).left.obj).left) :
    (pointedChartOverCover Z Q x hOpen hP hQ z 𝒰).sieve₀ ∈
      (pointedPrecoverage Z Q x (P := P)).toGrothendieck.over d z := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact pointedChartCover_mem_topology Z Q x hOpen hP hQ z.left 𝒰

/-- Cover lifting from the actual subsite topology, proved using the
explicit internal affine families at every fixed chart. No global cover
density of the charts at `x` is asserted. -/
theorem pointedChart_isCocontinuous
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @AlgebraicGeometry.LocallyOfFiniteType.{u})
    (hQ : ∀ {a b : Z.total} (f : a ⟶ b), P (Z.p.map f).left → Q b → Q a)
    [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite] :
    (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x).IsCocontinuous
      (pointedPrecoverage Z Q x (P := P)).toGrothendieck
      (subsitePrecoverage Z Q (P := P)).toGrothendieck where
  cover_lift {d} R hR := by
    obtain ⟨R₀, hR₀, hle⟩ := selectedCoverBasis (subsitePrecoverage Z Q (P := P)) R hR
    have hScheme : R.functorPushforward (Q.ι ⋙ Z.p ⋙ Over.forget S) ∈
        Scheme.grothendieckTopology P _ := by
      apply (Scheme.grothendieckTopology P).superset_covering ?_
        (Precoverage.generate_mem_toGrothendieck hR₀)
      rw [Sieve.generate_le_iff]
      rintro _ _ ⟨hf⟩
      exact Presieve.image_mem_functorPushforward _ _
        (hle _ (Sieve.le_generate _ _ _ hf))
    rw [Sieve.functorPushforward_comp, Sieve.functorPushforward_comp] at hScheme
    obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hScheme
    apply (pointedPrecoverage Z Q x (P := P)).toGrothendieck.superset_covering
      (pointedChartCover_refines Z Q x hOpen hP hQ d 𝒰 R (fun i => h𝒰 _ _ ⟨i⟩))
      (pointedChartCover_mem_topology Z Q x hOpen hP hQ d 𝒰)

/-- Pulling a target cover back to the fixed chart family retains enough
actual chart arrows to cover the target object. This is weaker than
continuity and follows from the specified affine cover refinements. -/
theorem pointedChart_image_pullback_cover
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @AlgebraicGeometry.LocallyOfFiniteType.{u})
    (hQ : ∀ {a b : Z.total} (f : a ⟶ b), P (Z.p.map f).left → Q b → Q a)
    [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite]
    (d : Pointed Q x (stackLocalToSlice Z x.obj))
    (R : Sieve ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left)
    (hR : R ∈ (subsitePrecoverage Z Q (P := P)).toGrothendieck _) :
    (R.functorPullback
      (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x)).functorPushforward
      (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x) ∈
        (subsitePrecoverage Z Q (P := P)).toGrothendieck _ := by
  obtain ⟨R₀, hR₀, hle⟩ := selectedCoverBasis (subsitePrecoverage Z Q (P := P)) R hR
  have hScheme : R.functorPushforward (Q.ι ⋙ Z.p ⋙ Over.forget S) ∈
      Scheme.grothendieckTopology P _ := by
    apply (Scheme.grothendieckTopology P).superset_covering ?_
      (Precoverage.generate_mem_toGrothendieck hR₀)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨hf⟩
    exact Presieve.image_mem_functorPushforward _ _
      (hle _ (Sieve.le_generate _ _ _ hf))
  rw [Sieve.functorPushforward_comp, Sieve.functorPushforward_comp] at hScheme
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hScheme
  exact (subsitePrecoverage Z Q (P := P)).toGrothendieck.superset_covering
    (Sieve.functorPushforward_monotone _ _
      (pointedChartCover_refines Z Q x hOpen hP hQ d 𝒰 R (fun i => h𝒰 _ _ ⟨i⟩)))
    (pointedChartCover_image_mem Z Q x hOpen hP hQ d 𝒰)

/-- The representative-set bound for set-valued upper sheafification. -/
theorem typeSectionSmall_of_image_pullback_cover
    {D : Type u} [Category.{u} D] {C : Type (u + 1)} [Category.{u} C]
    (F : D ⥤ C) (K : GrothendieckTopology C) (d : D)
    (hcover : ∀ (R : Sieve (F.obj d)), R ∈ K (F.obj d) →
      (R.functorPullback F).functorPushforward F ∈ K (F.obj d))
    (A : Cᵒᵖ ⥤ Type u) :
    Small.{u} ((sheafify K (A ⋙ uliftFunctor.{u + 1, u})).obj (.op (F.obj d))) := by
  exact sectionSmall_of_representatives F K d hcover A
    ((presheafToSheaf K (Type (u + 1))).obj (A ⋙ uliftFunctor.{u + 1, u}))
    (toSheafify K (A ⋙ uliftFunctor.{u + 1, u}))

/-- The fixed pointed chart bounds set-valued sheafification sections. -/
theorem pointedChart_typeSectionSmall
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @AlgebraicGeometry.LocallyOfFiniteType.{u})
    (hQ : ∀ {a b : Z.total} (f : a ⟶ b), P (Z.p.map f).left → Q b → Q a)
    [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite]
    (A : Q.FullSubcategoryᵒᵖ ⥤ (Type u))
    (d : Pointed Q x (stackLocalToSlice Z x.obj)) :
    Small.{u} ((sheafify (subsitePrecoverage Z Q (P := P)).toGrothendieck
      (A ⋙ uliftFunctor.{u + 1, u})).obj
        (.op (((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left))) := by
  exact typeSectionSmall_of_image_pullback_cover
    (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x)
    (subsitePrecoverage Z Q (P := P)).toGrothendieck d
    (pointedChart_image_pullback_cover Z Q x hOpen hP hQ d) A

/-- The representative-set argument also bounds arbitrary slice presheaves,
retaining the given arrow to the slice target. -/
theorem pointedChartOver_typeSectionSmall
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @AlgebraicGeometry.LocallyOfFiniteType.{u})
    (hQ : ∀ {a b : Z.total} (f : a ⟶ b), P (Z.p.map f).left → Q b → Q a)
    [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite]
    {y : Q.FullSubcategory} (A : (Over y)ᵒᵖ ⥤ (Type u))
    (d : Pointed Q x (stackLocalToSlice Z x.obj))
    (f : ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left ⟶ y) :
    Small.{u} ((sheafify ((subsitePrecoverage Z Q (P := P)).toGrothendieck.over y)
      (A ⋙ uliftFunctor.{u + 1, u})).obj (.op (Over.mk f))) := by
  let F := pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x
  let K := (subsitePrecoverage Z Q (P := P)).toGrothendieck
  let L : Over d ⥤ Over y := Over.post F ⋙ Over.map f
  have h := typeSectionSmall_of_image_pullback_cover L (K.over y) (Over.mk (𝟙 d))
    (image_pullback_cover_over F K
      (pointedChart_image_pullback_cover Z Q x hOpen hP hQ) d f (Over.mk (𝟙 d))) A
  have he : L.obj (Over.mk (𝟙 d)) = Over.mk f := by
    change Over.mk (F.map (𝟙 d) ≫ f) = Over.mk f
    rw [F.map_id, Category.id_comp]
    rfl
  rw [he] at h
  exact h

/-- The explicit affine cover refinements certify section sizes without
using the continuity certificate of the pointed chart topology. -/
theorem pointedChart_sectionSmall
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @AlgebraicGeometry.LocallyOfFiniteType.{u})
    (hQ : ∀ {a b : Z.total} (f : a ⟶ b), P (Z.p.map f).left → Q b → Q a)
    [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite]
    (A : Q.FullSubcategoryᵒᵖ ⥤ AddCommGrpCat.{u})
    (d : Pointed Q x (stackLocalToSlice Z x.obj)) :
    Small.{u} ((sheafify (subsitePrecoverage Z Q (P := P)).toGrothendieck
      (A ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj
        (.op (((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left))) := by
  exact sectionSmall_of_image_pullback_cover
    (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x)
    (subsitePrecoverage Z Q (P := P)).toGrothendieck d
    (pointedChart_image_pullback_cover Z Q x hOpen hP hQ d) A

/-- The representative-set argument also bounds arbitrary slice presheaves,
retaining the given arrow to the slice target. -/
theorem pointedChartOver_sectionSmall
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @AlgebraicGeometry.LocallyOfFiniteType.{u})
    (hQ : ∀ {a b : Z.total} (f : a ⟶ b), P (Z.p.map f).left → Q b → Q a)
    [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite]
    {y : Q.FullSubcategory} (A : (Over y)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (d : Pointed Q x (stackLocalToSlice Z x.obj))
    (f : ((pointedToSlice Q x (stackLocalToSlice Z x.obj)).obj d).left ⟶ y) :
    Small.{u} ((sheafify ((subsitePrecoverage Z Q (P := P)).toGrothendieck.over y)
      (A ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj (.op (Over.mk f))) := by
  let F := pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x
  let K := (subsitePrecoverage Z Q (P := P)).toGrothendieck
  let L : Over d ⥤ Over y := Over.post F ⋙ Over.map f
  have h := sectionSmall_of_image_pullback_cover L (K.over y) (Over.mk (𝟙 d))
    (image_pullback_cover_over F K
      (pointedChart_image_pullback_cover Z Q x hOpen hP hQ) d f (Over.mk (𝟙 d))) A
  have he : L.obj (Over.mk (𝟙 d)) = Over.mk f := by
    change Over.mk (F.map (𝟙 d) ≫ f) = Over.mk f
    rw [F.map_id, Category.id_comp]
    rfl
  rw [he] at h
  exact h

/-- Continuity of the actual pointed chart functor for the projected
precoverage. Only covering arrows need preserve the source property.

This deliberately does not assert preservation of arbitrary 1-hypercovers:
for an arbitrary `Q`, finite-type admissible charts need not detect every
ambient overlap. Continuity uses pullbacks of covering arrows instead. -/
theorem pointedChart_isContinuous
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @AlgebraicGeometry.LocallyOfFiniteType.{u})
    (hQ : ∀ {a b : Z.total} (f : a ⟶ b), P (Z.p.map f).left → Q b → Q a)
    [P.IsStableUnderBaseChange]
    [(subsitePrecoverage Z Q (P := P)).IsSite] :
    (pointedToSlice Q x (stackLocalToSlice Z x.obj) ⋙ Over.forget x).IsContinuous
      (pointedPrecoverage Z Q x (P := P)).toGrothendieck
      (subsitePrecoverage Z Q (P := P)).toGrothendieck := by
  sorry

end ActualRefinement

variable (X : GroupoidsOver S)

/-- Finite-type charts over an arbitrary total object whose sources belong to
`Q`. Unlike `Admissible`, this does not require the target to belong to `Q`.
The objects and all their arrows are inherited from the existing small model. -/
abbrev rightExtensionCharts (Q : ObjectProperty X.total) (x : X.total) :=
  ObjectProperty.FullSubcategory
    (fun d : RelativeBasis (X.p.obj x).left =>
      Q ((stackLocalToSlice X x).obj d).left)

/-- Keep the actual arrow from each admissible chart to the arbitrary target. -/
def rightExtensionChartsToSlice (Q : ObjectProperty X.total) (x : X.total) :
    rightExtensionCharts X Q x ⥤ Over x :=
  (ObjectProperty.ι _) ⋙ stackLocalToSlice X x

/-- Forget only the arrow to the target, retaining its admissible source.
No representative of the source subsite is selected. -/
def rightExtensionChartsToSite (Q : ObjectProperty X.total) (x : X.total) :
    rightExtensionCharts X Q x ⥤ Q.FullSubcategory where
  obj d := ⟨((stackLocalToSlice X x).obj d.obj).left, d.property⟩
  map f := ObjectProperty.homMk ((stackLocalToSlice X x).map f.hom).left
  map_id d := by
    apply ObjectProperty.hom_ext
    exact congrArg (fun f => f.left) ((stackLocalToSlice X x).map_id d.obj)
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact congrArg (fun f => f.left) ((stackLocalToSlice X x).map_comp f.hom g.hom)

/-- The testing graph still carries its specified arrows to the target. -/
def rightExtensionChartsArrow (Q : ObjectProperty X.total) (x : X.total) :
    rightExtensionChartsToSite X Q x ⋙ Q.ι ⟶
      (Functor.const (rightExtensionCharts X Q x)).obj x where
  app d := ((stackLocalToSlice X x).obj d.obj).hom
  naturality := by
    intro d e f
    change ((stackLocalToSlice X x).map f.hom).left ≫
      ((stackLocalToSlice X x).obj e.obj).hom =
        ((stackLocalToSlice X x).obj d.obj).hom ≫ 𝟙 x
    rw [Category.comp_id]
    exact Over.w ((stackLocalToSlice X x).map f.hom)

@[simp]
theorem rightExtensionChartsToSite_obj (Q : ObjectProperty X.total) (x : X.total)
    (d : rightExtensionCharts X Q x) :
    ((rightExtensionChartsToSite X Q x).obj d).obj =
      ((rightExtensionChartsToSlice X Q x).obj d).left := rfl

/-- The small geometric testing category for the lisse-étale inclusion at an
arbitrary total object. The target is not assumed to be lisse. -/
abbrev lisseRightExtensionCharts [AlgebraicStack X] (x : X.total) :=
  rightExtensionCharts X (isLisse X) x

/-- The actual lisse sources of the specified finite-type testing graph. -/
def lisseRightExtensionChartsToSite [AlgebraicStack X] (x : X.total) :
    lisseRightExtensionCharts X x ⥤ lisseEtaleSite X :=
  rightExtensionChartsToSite X (isLisse X) x

/-- Étale covering arrows preserve lisse sources in the actual total category. -/
theorem lisseSourceStable {a b : X.total} (f : a ⟶ b)
    (hf : Etale (X.p.map f).left) (hb : isLisse X b) : isLisse X a := by
  letI := hf
  exact isLisse_of_etale X f hb

/-- Fppf covering arrows preserve flat sources in the actual total category. -/
theorem flatSourceStable {a b : X.total} (f : a ⟶ b)
    (hf : fppfProperty (X.p.map f).left) (hb : isFlat X b) : isFlat X a := by
  letI := hf.1
  exact isFlat_of_flat X f hb

variable [AlgebraicStack X]

section RightExtensionCoverage

open CategoryTheory.FiberedCategoryOver.Groupoids
open scoped Bicategory

private theorem rightExtension_overMap_identity_model {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) :
    Groupoids.Hom.RepresentsSchemeBaseChange (overMap f)
      (𝟙 (GroupoidsOver.slice V)) U f := by
  let P := TwoFibreProduct.cone.{u + 1, u, u + 1, u}
    (𝟙 (GroupoidsOver.slice V)) (overMap f)
  let h : Bicategory.Equivalence.OnHom (𝟙 (GroupoidsOver.slice V)) :=
    Bicategory.Equivalence.OnHom.id (GroupoidsOver.slice V)
  let e := (P.sndEquivalence h).toEquivalence
  refine ⟨e, ⟨?_⟩⟩
  change P.snd ≫ overMap f ≅ P.fst
  exact P.iso.symm ≪≫ ρ_ P.fst

/-- Every total-category arrow with lisse source projects to a locally finite-type
scheme morphism, with no condition on its target. -/
theorem lisseArrow_locallyOfFiniteType {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    {x y : X.total} (f : y ⟶ x) (hy : AlgebraicStack.isLisse X y) :
    AlgebraicGeometry.LocallyOfFiniteType (X.p.map f).left := by
  let F := overMap (X.p.map f)
  let G := yonedaHom X x
  letI : Groupoids.Hom.Smooth (F ≫ G) :=
    (Groupoids.Hom.Smooth.iff_of_iso (yonedaHomCompIso X f)).mp hy
  letI : AlgebraicStack.LocallyOfFiniteType (F ≫ G) :=
    AlgebraicStack.LocallyOfFiniteType.of_representable_smooth _
  letI : AlgebraicStack.LocallyOfFiniteType F :=
    AlgebraicStack.LocallyOfFiniteType.of_comp F G
  have hr : relativelyRepresentableByAlgebraicSpaces F :=
    Groupoids.Hom.relativelyRepresentable_toSpaces
      (relativelyRepresentable.overMap (X.p.map f))
  have hf : Groupoids.Hom.LocallyOfFiniteType F :=
    (AlgebraicStack.LocallyOfFiniteType.iff_groupoidsHom F hr).mp inferInstance
  exact (AlgebraicSpace.locallyOfFiniteType_ofOverMap_iff (X.p.map f)).mp
    (hf.of_represents (𝟙 (GroupoidsOver.slice (X.p.obj x))) _ _
      (rightExtension_overMap_identity_model (X.p.map f)).toSpace)

open AlgebraicGeometry.GroupoidsOver.Sheafification

private theorem rightExtension_affine_index {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    (z : Over x) [IsAffine (X.p.obj z.left).left]
    [AlgebraicGeometry.LocallyOfFiniteType (X.p.map z.hom).left] :
    ∃ d : RelativeBasis (X.p.obj x).left,
      Nonempty ((stackLocalToSlice X x).obj d ≅ z) := by
  let U := (X.p.obj z.left).left
  let B := (X.p.obj x).left
  let g := (X.p.map z.hom).left
  let A : AffineFiniteType B := Scheme.affineOverMk (U.isoSpec.inv ≫ g) inferInstance
  let d : RelativeBasis B :=
    some ((equivSmallModel (AffineFiniteType B)).functor.obj A)
  let i : (smallLocalToOver B).obj d ≅ Over.mk g :=
    (relativeInclusion B).mapIso ((affineFiniteInclusion B).mapIso
      (((equivSmallModel (AffineFiniteType B)).unitIso.app A).symm)) ≪≫
        Over.isoMk U.isoSpec.symm (by rfl)
  let j : (X.p.obj x).iteratedSliceBackward.obj (Over.mk g) ≅
      (stackSliceEquiv X x).functor.obj z :=
    Over.isoMk (Over.isoMk (Iso.refl U) (by
      change 𝟙 U ≫ (X.p.obj z.left).hom = g ≫ (X.p.obj x).hom
      rw [Category.id_comp]
      exact (X.p.map z.hom).w.symm)) (by
        ext
        change 𝟙 U ≫ g = g
        exact Category.id_comp g)
  refine ⟨d, ⟨?_⟩⟩
  exact (stackSliceEquiv X x).inverse.mapIso
    ((X.p.obj x).iteratedSliceBackward.mapIso i ≪≫ j) ≪≫
      ((stackSliceEquiv X x).unitIso.app z).symm

/-- The specified small lisse testing graph covers every lisse source mapping
to the arbitrary target. The proof uses its actual affine étale cover and
the canonical slice and finite-type small-model comparisons. -/
theorem lisseRightExtensionCharts_coverByImage {S : Scheme.{u}} (X : GroupoidsOver S) [AlgebraicStack X]
    (x : X.total) (Y : lisseEtaleSite X) (f : Y.obj ⟶ x) :
    Sieve.coverByImage (lisseRightExtensionChartsToSite X x) Y ∈
      lisseEtaleTopology X Y := by
  letI : AlgebraicGeometry.LocallyOfFiniteType (X.p.map f).left :=
    lisseArrow_locallyOfFiniteType X f Y.property
  let 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (X.p.obj Y.obj).left :=
    (X.p.obj Y.obj).left.affineCover.changeProp (fun i => inferInstance)
  let L (i : 𝒰.I₀) := stackCoverLiftObj X Y.obj 𝒰 i
  have hp (i : 𝒰.I₀) : Etale (X.p.map (L i).hom).left :=
    (stackCoverLiftBaseCover X Y.obj 𝒰).map_prop i
  let Z (i : 𝒰.I₀) : lisseEtaleSite X :=
    ⟨(L i).left, lisseSourceStable X (L i).hom (hp i) Y.property⟩
  let a (i : 𝒰.I₀) : Z i ⟶ Y := ObjectProperty.homMk (L i).hom
  have hc : Presieve.ofArrows Z a ∈ lisseEtalePrecoverage X Y := by
    change Presieve.map (lisseEtaleInclusion X ⋙ X.p ⋙ Over.forget S)
      (Presieve.ofArrows Z a) ∈ Scheme.etalePrecoverage (X.p.obj Y.obj).left
    rw [Presieve.map_ofArrows]
    exact (stackCoverLiftBaseCover X Y.obj 𝒰).mem₀
  apply (lisseEtaleTopology X).superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck hc)
  rw [Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  intro i
  let z : Over x := Over.mk ((L i).hom ≫ f)
  letI : IsAffine (X.p.obj z.left).left := by
    letI : IsAffine (𝒰.X i) := by
      dsimp [𝒰, Scheme.Cover.changeProp, Scheme.affineCover]
      infer_instance
    exact IsAffine.of_isIso (stackCoverLiftBaseIso X Y.obj 𝒰 i).hom
  letI : AlgebraicGeometry.LocallyOfFiniteType (X.p.map z.hom).left := by
    change AlgebraicGeometry.LocallyOfFiniteType (X.p.map ((L i).hom ≫ f)).left
    rw [X.p.map_comp, Over.comp_left]
    letI := hp i
    infer_instance
  obtain ⟨d, ⟨e⟩⟩ := rightExtension_affine_index X x z
  have hd : isLisse X ((stackLocalToSlice X x).obj d).left := by
    apply lisseSourceStable X e.hom.left _ (Z i).property
    infer_instance
  let d' : lisseRightExtensionCharts X x := ⟨d, hd⟩
  refine ⟨⟨d', ObjectProperty.homMk e.inv.left,
    ObjectProperty.homMk (e.hom.left ≫ (L i).hom), ?_⟩⟩
  apply ObjectProperty.hom_ext
  change e.inv.left ≫ (e.hom.left ≫ (L i).hom) = (L i).hom
  exact ((Over.forget x).mapIso e).inv_hom_id_assoc _

end RightExtensionCoverage

/-- Cover lifting for the fixed pointed lisse chart category, with geometric
source stability supplied by the étale source theorem. -/
theorem lissePointed_isCocontinuous (x : lisseEtaleSite X) :
    (pointedToSlice (isLisse X) x (stackLocalToSlice X x.obj) ⋙ Over.forget x).IsCocontinuous
      (pointedPrecoverage X (isLisse X) x (P := @Etale)).toGrothendieck
      (lisseEtaleTopology X) := by
  letI : (subsitePrecoverage X (isLisse X) (P := @Etale)).IsSite :=
    lisseEtalePrecoverage.instIsSite X
  exact pointedChart_isCocontinuous X (isLisse X) x
    (by intro U V f hf; letI := hf; infer_instance)
    (by intro U V f hf; letI := hf; infer_instance)
    (fun f hf hb => lisseSourceStable X f hf hb)

/-- Cover lifting for the fixed pointed flat chart category. No extra flat
source predicate or cocontinuity certificate is requested from the caller. -/
theorem flatPointed_isCocontinuous (x : flatFppfSite X) :
    (pointedToSlice (isFlat X) x (stackLocalToSlice X x.obj) ⋙ Over.forget x).IsCocontinuous
      (pointedPrecoverage X (isFlat X) x (P := fppfProperty)).toGrothendieck
      (flatFppfTopology X) := by
  letI : (subsitePrecoverage X (isFlat X) (P := fppfProperty)).IsSite :=
    flatFppfPrecoverage.instIsSite X
  exact pointedChart_isCocontinuous X (isFlat X) x
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
    (by intro U V f hf; letI := hf.2; infer_instance)
    (fun f hf hb => flatSourceStable X f hf hb)

/-- A selected admissible affine cover of a lisse object. Source stability
is supplied by the geometric Yoneda comparison, with no caller assumption. -/
def lisseAdmissibleCover (x : lisseEtaleSite X)
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (X.p.obj x.obj).left) :
    PreZeroHypercover.{u} x :=
  affineAdmissibleCover X (isLisse X) x (P := @Etale)
    (by intro U V f hf; letI := hf; infer_instance)
    (by intro U V f hf; letI := hf; infer_instance) (lisseSourceStable X) 𝒰

/-- A selected admissible affine cover of a flat object. -/
def flatAdmissibleCover (x : flatFppfSite X)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (X.p.obj x.obj).left) :
    PreZeroHypercover.{u} x :=
  affineAdmissibleCover X (isFlat X) x (P := fppfProperty)
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
    (by intro U V f hf; letI := hf.2; infer_instance) (flatSourceStable X) 𝒰

/-- Filtering retains a covering in the original lisse precoverage. -/
theorem lisseAdmissibleCover_mem (x : lisseEtaleSite X)
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (X.p.obj x.obj).left) :
    (lisseAdmissibleCover X x 𝒰).presieve₀ ∈ lisseEtalePrecoverage X x :=
  affineAdmissibleCover_mem X (isLisse X) x _ _ (lisseSourceStable X) 𝒰

/-- Filtering retains a covering in the original flat-fppf precoverage. -/
theorem flatAdmissibleCover_mem (x : flatFppfSite X)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (X.p.obj x.obj).left) :
    (flatAdmissibleCover X x 𝒰).presieve₀ ∈ flatFppfPrecoverage X x :=
  affineAdmissibleCover_mem X (isFlat X) x _ _ (flatSourceStable X) 𝒰

/-- Every lisse covering sieve has an actual admissible affine refinement. -/
theorem exists_lisseAdmissibleCover_refinement (x : lisseEtaleSite X)
    (R : Sieve x) (hR : R ∈ lisseEtaleTopology X x) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (X.p.obj x.obj).left,
      (lisseAdmissibleCover X x 𝒰).sieve₀ ≤ R := by
  letI : (subsitePrecoverage X (isLisse X) (P := @Etale)).IsSite :=
    lisseEtalePrecoverage.instIsSite X
  exact exists_affineAdmissibleCover_refinement X (isLisse X) x _ _ (lisseSourceStable X) R hR

/-- Every flat-fppf covering sieve has an actual admissible affine refinement. -/
theorem exists_flatAdmissibleCover_refinement (x : flatFppfSite X)
    (R : Sieve x) (hR : R ∈ flatFppfTopology X x) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (X.p.obj x.obj).left,
      (flatAdmissibleCover X x 𝒰).sieve₀ ≤ R := by
  letI : (subsitePrecoverage X (isFlat X) (P := fppfProperty)).IsSite :=
    flatFppfPrecoverage.instIsSite X
  exact exists_affineAdmissibleCover_refinement X (isFlat X) x _ _ (flatSourceStable X) R hR

/-- The actual admissible affine family at a lisse slice object. -/
def lisseAdmissibleOverCover (x : lisseEtaleSite X) (z : Over x)
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (X.p.obj z.left.obj).left) :
    PreZeroHypercover.{u} z :=
  affineAdmissibleOverCover X (isLisse X) x (P := @Etale)
    (by intro U V f hf; letI := hf; infer_instance)
    (by intro U V f hf; letI := hf; infer_instance) (lisseSourceStable X) z 𝒰

/-- The actual admissible affine family at a flat slice object. -/
def flatAdmissibleOverCover (x : flatFppfSite X) (z : Over x)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (X.p.obj z.left.obj).left) :
    PreZeroHypercover.{u} z :=
  affineAdmissibleOverCover X (isFlat X) x (P := fppfProperty)
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
    (by intro U V f hf; letI := hf.2; infer_instance) (flatSourceStable X) z 𝒰

/-- Admissible affine families cover in the actual lisse slice topology. -/
theorem lisseAdmissibleOverCover_mem (x : lisseEtaleSite X) (z : Over x)
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (X.p.obj z.left.obj).left) :
    (lisseAdmissibleOverCover X x z 𝒰).sieve₀ ∈ (lisseEtaleTopology X).over x z :=
  affineAdmissibleOverCover_mem X (isLisse X) x _ _ (lisseSourceStable X) z 𝒰

/-- Admissible affine families cover in the actual flat slice topology. -/
theorem flatAdmissibleOverCover_mem (x : flatFppfSite X) (z : Over x)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (X.p.obj z.left.obj).left) :
    (flatAdmissibleOverCover X x z 𝒰).sieve₀ ∈ (flatFppfTopology X).over x z :=
  affineAdmissibleOverCover_mem X (isFlat X) x _ _ (flatSourceStable X) z 𝒰

/-- The specified pointed small-chart functor to the actual lisse site. -/
abbrev lissePointedToSite (x : lisseEtaleSite X) :=
  pointedToSlice (isLisse X) x (stackLocalToSlice X x.obj) ⋙ Over.forget x

/-- The topology generated by the projected lisse chart precoverage. -/
abbrev lissePointedTopology (x : lisseEtaleSite X) :=
  (pointedPrecoverage X (isLisse X) x (P := @Etale)).toGrothendieck

/-- The specified pointed small-chart functor to the actual flat site. -/
abbrev flatPointedToSite (x : flatFppfSite X) :=
  pointedToSlice (isFlat X) x (stackLocalToSlice X x.obj) ⋙ Over.forget x

/-- The topology generated by the projected flat chart precoverage. -/
abbrev flatPointedTopology (x : flatFppfSite X) :=
  (pointedPrecoverage X (isFlat X) x (P := fppfProperty)).toGrothendieck

/-- Continuity for the projected topology on the actual lisse chart. -/
theorem lissePointed_isContinuous (x : lisseEtaleSite X) :
    (lissePointedToSite X x).IsContinuous
      (lissePointedTopology X x) (lisseEtaleTopology X) := by
  letI : (subsitePrecoverage X (isLisse X) (P := @Etale)).IsSite :=
    lisseEtalePrecoverage.instIsSite X
  exact pointedChart_isContinuous X (isLisse X) x
    (by intro U V f hf; letI := hf; infer_instance)
    (by intro U V f hf; letI := hf; infer_instance)
    (fun f hf hb => lisseSourceStable X f hf hb)

/-- Continuity on each actual slice of the same fixed lisse chart. -/
theorem lissePointedOver_isContinuous (x : lisseEtaleSite X)
    (a : Pointed (isLisse X) x (stackLocalToSlice X x.obj)) :
    (Over.post (X := a) (lissePointedToSite X x)).IsContinuous
      ((lissePointedTopology X x).over a)
      ((lisseEtaleTopology X).over ((lissePointedToSite X x).obj a)) := by
  letI := lissePointed_isContinuous X x
  infer_instance

/-- Original-coefficient section bounds at the literal distinguished object. -/
theorem lissePointed_sectionSmall (x : lisseEtaleSite X)
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Small.{u} ((CategoryTheory.sheafify (lisseEtaleTopology X)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj (Opposite.op x)) := by
  letI : (subsitePrecoverage X (isLisse X) (P := @Etale)).IsSite :=
    lisseEtalePrecoverage.instIsSite X
  exact pointedChart_sectionSmall X (isLisse X) x
    (by intro U V f hf; letI := hf; infer_instance)
    (by intro U V f hf; letI := hf; infer_instance)
    (fun f hf hb => lisseSourceStable X f hf hb) P none

/-- Slice section bounds retain the supplied arrow from the fixed object. -/
theorem lissePointedOver_sectionSmall (x y : lisseEtaleSite X)
    (P : (Over y)ᵒᵖ ⥤ AddCommGrpCat.{u}) (f : x ⟶ y) :
    Small.{u} ((CategoryTheory.sheafify ((lisseEtaleTopology X).over y)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj
        (Opposite.op (Over.mk f))) := by
  letI : (subsitePrecoverage X (isLisse X) (P := @Etale)).IsSite :=
    lisseEtalePrecoverage.instIsSite X
  exact pointedChartOver_sectionSmall X (isLisse X) x
    (by intro U V f hf; letI := hf; infer_instance)
    (by intro U V f hf; letI := hf; infer_instance)
    (fun f hf hb => lisseSourceStable X f hf hb) P none f

/-- Continuity for the projected topology on the actual flat chart. -/
theorem flatPointed_isContinuous (x : flatFppfSite X) :
    (flatPointedToSite X x).IsContinuous
      (flatPointedTopology X x) (flatFppfTopology X) := by
  letI : (subsitePrecoverage X (isFlat X) (P := fppfProperty)).IsSite :=
    flatFppfPrecoverage.instIsSite X
  exact pointedChart_isContinuous X (isFlat X) x
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
    (by intro U V f hf; letI := hf.2; infer_instance)
    (fun f hf hb => flatSourceStable X f hf hb)

/-- Continuity on each actual slice of the same fixed flat chart. -/
theorem flatPointedOver_isContinuous (x : flatFppfSite X)
    (a : Pointed (isFlat X) x (stackLocalToSlice X x.obj)) :
    (Over.post (X := a) (flatPointedToSite X x)).IsContinuous
      ((flatPointedTopology X x).over a)
      ((flatFppfTopology X).over ((flatPointedToSite X x).obj a)) := by
  letI := flatPointed_isContinuous X x
  infer_instance

/-- Original-coefficient section bounds at the literal distinguished object. -/
theorem flatPointed_sectionSmall (x : flatFppfSite X)
    (P : (flatFppfSite X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Small.{u} ((CategoryTheory.sheafify (flatFppfTopology X)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj (Opposite.op x)) := by
  letI : (subsitePrecoverage X (isFlat X) (P := fppfProperty)).IsSite :=
    flatFppfPrecoverage.instIsSite X
  exact pointedChart_sectionSmall X (isFlat X) x
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
    (by intro U V f hf; letI := hf.2; infer_instance)
    (fun f hf hb => flatSourceStable X f hf hb) P none

/-- Slice section bounds retain the supplied arrow from the fixed object. -/
theorem flatPointedOver_sectionSmall (x y : flatFppfSite X)
    (P : (Over y)ᵒᵖ ⥤ AddCommGrpCat.{u}) (f : x ⟶ y) :
    Small.{u} ((CategoryTheory.sheafify ((flatFppfTopology X).over y)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj
        (Opposite.op (Over.mk f))) := by
  letI : (subsitePrecoverage X (isFlat X) (P := fppfProperty)).IsSite :=
    flatFppfPrecoverage.instIsSite X
  exact pointedChartOver_sectionSmall X (isFlat X) x
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
    (by intro U V f hf; letI := hf.2; infer_instance)
    (fun f hf hb => flatSourceStable X f hf hb) P none f

open GroupoidsOver.Sheafification.FixedChartCovers Opposite

/-- Local representatives on the fixed lisse chart retain every
section and its equation in the actual cover index. -/
theorem lissePointed_localSectionCover_mem (x : lisseEtaleSite X)
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ Type (u + 1))
    (a : Pointed (isLisse X) x (stackLocalToSlice X x.obj))
    (s : ((lisseEtaleTopology X).sheafify P).obj (op ((lissePointedToSite X x).obj a))) :
    (localSectionCover (lissePointedToSite X x)
      (lisseEtaleTopology X) P a s).sieve₀ ∈ (lissePointedTopology X x) a := by
  letI := lissePointed_isCocontinuous X x
  exact localSectionCover_mem (lissePointedToSite X x)
    (lissePointedTopology X x) (lisseEtaleTopology X) P a s

/-- Equality in double plus gives an actual local equality cover; the
arrowwise equation is `FixedChartCovers.equalityCover_eq`. -/
theorem lissePointed_localEqualityCover_mem (x : lisseEtaleSite X)
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ Type (u + 1))
    (a : Pointed (isLisse X) x (stackLocalToSlice X x.obj)) (s t : P.obj (op ((lissePointedToSite X x).obj a)))
    (h : ((lisseEtaleTopology X).toSheafify P).app _ s =
      ((lisseEtaleTopology X).toSheafify P).app _ t) :
    (equalityCover (lissePointedToSite X x) a s t).sieve₀ ∈ (lissePointedTopology X x) a := by
  letI := lissePointed_isCocontinuous X x
  exact localEqualityCover_mem (lissePointedToSite X x)
    (lissePointedTopology X x) (lisseEtaleTopology X) P a s t h

/-- Local representatives on the fixed lisse chart slice retain every
section and its equation in the actual cover index. -/
theorem lissePointedOver_localSectionCover_mem (x : lisseEtaleSite X)
    (d : Pointed (isLisse X) x (stackLocalToSlice X x.obj))
    (P : (Over ((lissePointedToSite X x).obj d))ᵒᵖ ⥤ Type (u + 1))
    (a : Over d)
    (s : (((lisseEtaleTopology X).over ((lissePointedToSite X x).obj d)).sheafify P).obj (op ((Over.post (lissePointedToSite X x)).obj a))) :
    (localSectionCover (Over.post (lissePointedToSite X x))
      ((lisseEtaleTopology X).over ((lissePointedToSite X x).obj d)) P a s).sieve₀ ∈ ((lissePointedTopology X x).over d) a := by
  letI := lissePointed_isCocontinuous X x
  exact localSectionCover_mem (Over.post (lissePointedToSite X x))
    ((lissePointedTopology X x).over d) ((lisseEtaleTopology X).over ((lissePointedToSite X x).obj d)) P a s

/-- Equality in double plus gives an actual local equality cover; the
arrowwise equation is `FixedChartCovers.equalityCover_eq`. -/
theorem lissePointedOver_localEqualityCover_mem (x : lisseEtaleSite X)
    (d : Pointed (isLisse X) x (stackLocalToSlice X x.obj))
    (P : (Over ((lissePointedToSite X x).obj d))ᵒᵖ ⥤ Type (u + 1))
    (a : Over d) (s t : P.obj (op ((Over.post (lissePointedToSite X x)).obj a)))
    (h : (((lisseEtaleTopology X).over ((lissePointedToSite X x).obj d)).toSheafify P).app _ s =
      (((lisseEtaleTopology X).over ((lissePointedToSite X x).obj d)).toSheafify P).app _ t) :
    (equalityCover (Over.post (lissePointedToSite X x)) a s t).sieve₀ ∈ ((lissePointedTopology X x).over d) a := by
  letI := lissePointed_isCocontinuous X x
  exact localEqualityCover_mem (Over.post (lissePointedToSite X x))
    ((lissePointedTopology X x).over d) ((lisseEtaleTopology X).over ((lissePointedToSite X x).obj d)) P a s t h

/-- Local representatives on the fixed flat chart retain every
section and its equation in the actual cover index. -/
theorem flatPointed_localSectionCover_mem (x : flatFppfSite X)
    (P : (flatFppfSite X)ᵒᵖ ⥤ Type (u + 1))
    (a : Pointed (isFlat X) x (stackLocalToSlice X x.obj))
    (s : ((flatFppfTopology X).sheafify P).obj (op ((flatPointedToSite X x).obj a))) :
    (localSectionCover (flatPointedToSite X x)
      (flatFppfTopology X) P a s).sieve₀ ∈ (flatPointedTopology X x) a := by
  letI := flatPointed_isCocontinuous X x
  exact localSectionCover_mem (flatPointedToSite X x)
    (flatPointedTopology X x) (flatFppfTopology X) P a s

/-- Equality in double plus gives an actual local equality cover; the
arrowwise equation is `FixedChartCovers.equalityCover_eq`. -/
theorem flatPointed_localEqualityCover_mem (x : flatFppfSite X)
    (P : (flatFppfSite X)ᵒᵖ ⥤ Type (u + 1))
    (a : Pointed (isFlat X) x (stackLocalToSlice X x.obj)) (s t : P.obj (op ((flatPointedToSite X x).obj a)))
    (h : ((flatFppfTopology X).toSheafify P).app _ s =
      ((flatFppfTopology X).toSheafify P).app _ t) :
    (equalityCover (flatPointedToSite X x) a s t).sieve₀ ∈ (flatPointedTopology X x) a := by
  letI := flatPointed_isCocontinuous X x
  exact localEqualityCover_mem (flatPointedToSite X x)
    (flatPointedTopology X x) (flatFppfTopology X) P a s t h

/-- Local representatives on the fixed flat chart slice retain every
section and its equation in the actual cover index. -/
theorem flatPointedOver_localSectionCover_mem (x : flatFppfSite X)
    (d : Pointed (isFlat X) x (stackLocalToSlice X x.obj))
    (P : (Over ((flatPointedToSite X x).obj d))ᵒᵖ ⥤ Type (u + 1))
    (a : Over d)
    (s : (((flatFppfTopology X).over ((flatPointedToSite X x).obj d)).sheafify P).obj (op ((Over.post (flatPointedToSite X x)).obj a))) :
    (localSectionCover (Over.post (flatPointedToSite X x))
      ((flatFppfTopology X).over ((flatPointedToSite X x).obj d)) P a s).sieve₀ ∈ ((flatPointedTopology X x).over d) a := by
  letI := flatPointed_isCocontinuous X x
  exact localSectionCover_mem (Over.post (flatPointedToSite X x))
    ((flatPointedTopology X x).over d) ((flatFppfTopology X).over ((flatPointedToSite X x).obj d)) P a s

/-- Equality in double plus gives an actual local equality cover; the
arrowwise equation is `FixedChartCovers.equalityCover_eq`. -/
theorem flatPointedOver_localEqualityCover_mem (x : flatFppfSite X)
    (d : Pointed (isFlat X) x (stackLocalToSlice X x.obj))
    (P : (Over ((flatPointedToSite X x).obj d))ᵒᵖ ⥤ Type (u + 1))
    (a : Over d) (s t : P.obj (op ((Over.post (flatPointedToSite X x)).obj a)))
    (h : (((flatFppfTopology X).over ((flatPointedToSite X x).obj d)).toSheafify P).app _ s =
      (((flatFppfTopology X).over ((flatPointedToSite X x).obj d)).toSheafify P).app _ t) :
    (equalityCover (Over.post (flatPointedToSite X x)) a s t).sieve₀ ∈ ((flatPointedTopology X x).over d) a := by
  letI := flatPointed_isCocontinuous X x
  exact localEqualityCover_mem (Over.post (flatPointedToSite X x))
    ((flatPointedTopology X x).over d) ((flatFppfTopology X).over ((flatPointedToSite X x).obj d)) P a s t h

/-- Original-coefficient section bounds at the literal distinguished object. -/
theorem lissePointed_typeSectionSmall (x : lisseEtaleSite X)
    (P : (lisseEtaleSite X)ᵒᵖ ⥤ (Type u)) :
    Small.{u} ((CategoryTheory.sheafify (lisseEtaleTopology X)
      (P ⋙ uliftFunctor.{u + 1, u})).obj (Opposite.op x)) := by
  letI : (subsitePrecoverage X (isLisse X) (P := @Etale)).IsSite :=
    lisseEtalePrecoverage.instIsSite X
  exact pointedChart_typeSectionSmall X (isLisse X) x
    (by intro U V f hf; letI := hf; infer_instance)
    (by intro U V f hf; letI := hf; infer_instance)
    (fun f hf hb => lisseSourceStable X f hf hb) P none

/-- Slice section bounds retain the supplied arrow from the fixed object. -/
theorem lissePointedOver_typeSectionSmall (x y : lisseEtaleSite X)
    (P : (Over y)ᵒᵖ ⥤ (Type u)) (f : x ⟶ y) :
    Small.{u} ((CategoryTheory.sheafify ((lisseEtaleTopology X).over y)
      (P ⋙ uliftFunctor.{u + 1, u})).obj
        (Opposite.op (Over.mk f))) := by
  letI : (subsitePrecoverage X (isLisse X) (P := @Etale)).IsSite :=
    lisseEtalePrecoverage.instIsSite X
  exact pointedChartOver_typeSectionSmall X (isLisse X) x
    (by intro U V f hf; letI := hf; infer_instance)
    (by intro U V f hf; letI := hf; infer_instance)
    (fun f hf hb => lisseSourceStable X f hf hb) P none f

theorem flatPointed_typeSectionSmall (x : flatFppfSite X)
    (P : (flatFppfSite X)ᵒᵖ ⥤ (Type u)) :
    Small.{u} ((CategoryTheory.sheafify (flatFppfTopology X)
      (P ⋙ uliftFunctor.{u + 1, u})).obj (Opposite.op x)) := by
  letI : (subsitePrecoverage X (isFlat X) (P := fppfProperty)).IsSite :=
    flatFppfPrecoverage.instIsSite X
  exact pointedChart_typeSectionSmall X (isFlat X) x
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
    (by intro U V f hf; letI := hf.2; infer_instance)
    (fun f hf hb => flatSourceStable X f hf hb) P none

/-- Slice section bounds retain the supplied arrow from the fixed object. -/
theorem flatPointedOver_typeSectionSmall (x y : flatFppfSite X)
    (P : (Over y)ᵒᵖ ⥤ (Type u)) (f : x ⟶ y) :
    Small.{u} ((CategoryTheory.sheafify ((flatFppfTopology X).over y)
      (P ⋙ uliftFunctor.{u + 1, u})).obj
        (Opposite.op (Over.mk f))) := by
  letI : (subsitePrecoverage X (isFlat X) (P := fppfProperty)).IsSite :=
    flatFppfPrecoverage.instIsSite X
  exact pointedChartOver_typeSectionSmall X (isFlat X) x
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
    (by intro U V f hf; letI := hf.2; infer_instance)
    (fun f hf hb => flatSourceStable X f hf hb) P none f

end SmallSectionCharts

private theorem hasSheafify_addCommGrpCat_of_univLE
    {C : Type v} [Category.{w} C] (J : GrothendieckTopology C)
    [UnivLE.{max v w, z}] : HasSheafify J AddCommGrpCat.{z} := by
  have : Small.{z} C :=
    @Small.trans_univLE.{max v w, z, v} C (small_max.{w} C) inferInstance
  have : LocallySmall.{z} C :=
    ⟨fun U V => @Small.trans_univLE.{max v w, z, w} (U ⟶ V)
      (small_max.{v} (U ⟶ V)) inferInstance⟩
  let e : C ≌ SmallModel.{z} C := equivSmallModel C
  exact e.hasSheafify J (e.inverse.inducedTopology J) AddCommGrpCat.{z}

/-- The lisse-étale inclusion is continuous for the lisse-étale topology and the
associated étale topology. -/
instance lisseEtaleInclusion.instIsContinuous (X : GroupoidsOver S) [AlgebraicStack X] :
    (lisseEtaleInclusion X).IsContinuous (lisseEtaleTopology X) X.etaleTopology :=
  sorry

/-- The lisse-étale inclusion is cocontinuous for the lisse-étale topology and the
associated étale topology. -/
instance lisseEtaleInclusion.instIsCocontinuous (X : GroupoidsOver S) [AlgebraicStack X] :
    (lisseEtaleInclusion X).IsCocontinuous (lisseEtaleTopology X) X.etaleTopology where
  cover_lift {x} R hR := by
    obtain ⟨𝒰, h𝒰⟩ := GroupoidsOver.Sheafification.exists_stackAffineCoverRefinement X x.obj
      (P := @Etale)
      (by intro U V f hf; letI := hf; infer_instance)
      (by intro U V f hf; letI := hf; infer_instance) R hR
    apply (lisseEtaleTopology X).superset_covering _
      (Precoverage.generate_mem_toGrothendieck
        (SmallSectionCharts.lisseAdmissibleCover_mem X x 𝒰))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨k⟩
    exact h𝒰 k.1 k.2

/-- The flat-fppf inclusion is continuous into the inherited fppf topology. -/
instance flatFppfInclusion.instIsContinuous (X : GroupoidsOver S) [AlgebraicStack X] :
    (flatFppfInclusion X).IsContinuous (flatFppfTopology X) (inheritedFppfTopology X) :=
  sorry

/-- The flat-fppf inclusion is cocontinuous into the inherited fppf topology. -/
instance flatFppfInclusion.instIsCocontinuous (X : GroupoidsOver S) [AlgebraicStack X] :
    (flatFppfInclusion X).IsCocontinuous (flatFppfTopology X) (inheritedFppfTopology X) where
  cover_lift {x} R hR := by
    obtain ⟨𝒰, h𝒰⟩ := GroupoidsOver.Sheafification.exists_stackAffineCoverRefinement X x.obj
      (P := GroupoidsOver.Sheafification.fppfProperty)
      (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
      (by intro U V f hf; letI := hf.2; infer_instance) R hR
    apply (flatFppfTopology X).superset_covering _
      (Precoverage.generate_mem_toGrothendieck
        (SmallSectionCharts.flatAdmissibleCover_mem X x 𝒰))
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨k⟩
    exact h𝒰 k.1 k.2

/-- Sheafification of abelian sheaves on the associated étale site. -/
instance (priority := 1100) etaleTopology_hasSheafify (Z : GroupoidsOver S) [AlgebraicStack Z] [UnivLE.{u + 1, z}] :
    HasSheafify Z.etaleTopology AddCommGrpCat.{z} :=
  hasSheafify_addCommGrpCat_of_univLE _

/-- Sheafification of abelian sheaves on the lisse-étale site. -/
instance lisseEtaleTopology_hasSheafify (Z : GroupoidsOver S) [AlgebraicStack Z] [UnivLE.{u + 1, z}] :
    HasSheafify (lisseEtaleTopology Z) AddCommGrpCat.{z} :=
  hasSheafify_addCommGrpCat_of_univLE _

/-- Sheafification of abelian sheaves on the inherited fppf site. -/
instance inheritedFppfTopology_hasSheafify (Z : GroupoidsOver S) [UnivLE.{u + 1, z}] :
    HasSheafify (inheritedFppfTopology Z) AddCommGrpCat.{z} :=
  hasSheafify_addCommGrpCat_of_univLE _

/-- Sheafification of abelian sheaves on the flat-fppf site. -/
instance flatFppfTopology_hasSheafify (Z : GroupoidsOver S) [AlgebraicStack Z] [UnivLE.{u + 1, z}] :
    HasSheafify (flatFppfTopology Z) AddCommGrpCat.{z} :=
  hasSheafify_addCommGrpCat_of_univLE _

/-- The inclusion of abelian sheaves into presheaves on the associated étale
site admits a left adjoint at any coefficient universe bounding the site. -/
instance (priority := 1100) etaleTopology_hasWeakSheafify (Z : GroupoidsOver S)
    [AlgebraicStack Z] [UnivLE.{u + 1, z}] :
    HasWeakSheafify Z.etaleTopology AddCommGrpCat.{z} :=
  HasSheafify.isRightAdjoint

/-- The inclusion of abelian sheaves into presheaves on the lisse-étale
site admits a left adjoint at any coefficient universe bounding the site. -/
instance (priority := 1100) lisseEtaleTopology_hasWeakSheafify_of_univLE (Z : GroupoidsOver S)
    [AlgebraicStack Z] [UnivLE.{u + 1, z}] :
    HasWeakSheafify (lisseEtaleTopology Z) AddCommGrpCat.{z} :=
  HasSheafify.isRightAdjoint

/-- The inclusion of abelian sheaves into presheaves on the inherited fppf
site admits a left adjoint at any coefficient universe bounding the site. -/
instance (priority := 1100) inheritedFppfTopology_hasWeakSheafify (Z : GroupoidsOver S)
    [UnivLE.{u + 1, z}] :
    HasWeakSheafify (inheritedFppfTopology Z) AddCommGrpCat.{z} :=
  HasSheafify.isRightAdjoint

/-- The inclusion of abelian sheaves into presheaves on the flat-fppf
site admits a left adjoint at any coefficient universe bounding the site. -/
instance (priority := 1100) flatFppfTopology_hasWeakSheafify_of_univLE (Z : GroupoidsOver S)
    [AlgebraicStack Z] [UnivLE.{u + 1, z}] :
    HasWeakSheafify (flatFppfTopology Z) AddCommGrpCat.{z} :=
  HasSheafify.isRightAdjoint

/-- Left Kan extensions of abelian presheaves along the lisse-étale inclusion. -/
instance lisseEtaleInclusion.op_hasLeftKanExtension (Z : GroupoidsOver S)
    [AlgebraicStack Z] (P : (lisseEtaleSite Z)ᵒᵖ ⥤ AddCommGrpCat.{z})
    [UnivLE.{u + 1, z}] :
    (lisseEtaleInclusion Z).op.HasLeftKanExtension P := by
  letI : Limits.HasColimitsOfSize.{u + 1, u + 1} AddCommGrpCat.{z} :=
    Limits.hasColimitsOfSizeOfUnivLE _
  letI : Limits.HasColimitsOfSize.{u, u + 1} AddCommGrpCat.{z} :=
    Limits.hasColimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} _
  infer_instance

/-- Left Kan extensions of abelian presheaves along the flat-fppf inclusion. -/
instance flatFppfInclusion.op_hasLeftKanExtension (Z : GroupoidsOver S)
    [AlgebraicStack Z] (P : (flatFppfSite Z)ᵒᵖ ⥤ AddCommGrpCat.{z})
    [UnivLE.{u + 1, z}] :
    (flatFppfInclusion Z).op.HasLeftKanExtension P := by
  letI : Limits.HasColimitsOfSize.{u + 1, u + 1} AddCommGrpCat.{z} :=
    Limits.hasColimitsOfSizeOfUnivLE _
  letI : Limits.HasColimitsOfSize.{u, u + 1} AddCommGrpCat.{z} :=
    Limits.hasColimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} _
  infer_instance

end AlgebraicGeometry.AlgebraicStack
