module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.RingTheory.FreeRing
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.Algebra.Group.Shrink
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Whiskering
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Fibered.InGroupoids.SliceEquivalence
public import ReasLib.CategoryTheory.Sites.Descent.SmallModel

/-!
# Sheafification in a prescribed universe

Small local sites certify section sizes; explicit additive equivalences then transport
the sheafification adjunction to the original universe. Slice topology comparisons
use the Cartesian lifts of a given groupoid fibration.
-/

/-! ## DenseSiteComposition -/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.GroupoidsOver.Sheafification

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

/-- Cover density composes when the outer functor preserves covering sieves. -/
theorem coverDense_comp (G : A ⥤ B) (F : B ⥤ C)
    (J : GrothendieckTopology B) (K : GrothendieckTopology C)
    [G.IsCoverDense J] [F.IsCoverDense K] (hF : CoverPreserving J K F) :
    (G ⋙ F).IsCoverDense K where
  is_cover X := by
    apply K.transitive (F.is_cover_of_isCoverDense K X)
    rintro W k ⟨⟨Y, a, b, fac⟩⟩
    have hcover := hF.cover_preserve (G.is_cover_of_isCoverDense J Y)
    have hle : (Sieve.coverByImage G Y).functorPushforward F ≤
        (Sieve.coverByImage (G ⋙ F) X).pullback b := by
      rintro Z t ⟨Y', i, r, ⟨⟨d, p, q, hpq⟩⟩, ht⟩
      refine ⟨⟨d, r ≫ F.map p, F.map q ≫ b, ?_⟩⟩
      calc
        (r ≫ F.map p) ≫ (F.map q ≫ b) = (r ≫ F.map (p ≫ q)) ≫ b := by
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        _ = (r ≫ F.map i) ≫ b := by rw [hpq]
        _ = t ≫ b := by rw [ht]
    have hb := K.superset_covering hle hcover
    rw [← fac, Sieve.pullback_comp]
    exact K.pullback_stable a hb

/-- Replacing the source of a cover-dense functor by an equivalent category preserves density. -/
theorem coverDense_precomp_equivalence (e : A ≌ B) (F : B ⥤ C)
    (K : GrothendieckTopology C) [F.IsCoverDense K] :
    (e.functor ⋙ F).IsCoverDense K where
  is_cover X := by
    apply K.superset_covering _ (F.is_cover_of_isCoverDense K X)
    rintro Y f ⟨⟨Z, a, b, hab⟩⟩
    let iso := F.mapIso (e.counitIso.app Z)
    refine ⟨⟨e.inverse.obj Z, a ≫ iso.inv, iso.hom ≫ b, ?_⟩⟩
    calc
      (a ≫ iso.inv) ≫ (iso.hom ≫ b) = a ≫ (iso.inv ≫ iso.hom ≫ b) := Category.assoc _ _ _
      _ = a ≫ b := congrArg (fun k ↦ a ≫ k) (iso.inv_hom_id_assoc b)
      _ = f := hab

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## PointedBasis -/

@[expose] public noncomputable section
open CategoryTheory
universe u v
namespace AlgebraicGeometry.GroupoidsOver.Sheafification
variable {D : Type u} [Category.{u} D] {C : Type v} [Category.{u} C]
  (F : D ⥤ C) (x : C)

/-- Add one specified object to a small chart family, retaining actual ambient morphisms. -/
def pointedObjects : Option D → C
  | none => x
  | some d => F.obj d

abbrev PointedBasis := InducedCategory C (pointedObjects F x)

def pointedInclusion : PointedBasis F x ⥤ C := inducedFunctor (pointedObjects F x)

instance : (pointedInclusion F x).Full := (fullyFaithfulInducedFunctor _).full
instance : (pointedInclusion F x).Faithful := (fullyFaithfulInducedFunctor _).faithful

/-- Adding an object and all morphisms preserves the original chart family's cover density. -/
theorem pointedCoverDense (J : GrothendieckTopology C) [F.IsCoverDense J] :
    (pointedInclusion F x).IsCoverDense J where
  is_cover Y := by
    apply J.superset_covering _ (F.is_cover_of_isCoverDense J Y)
    rintro W f ⟨⟨d, a, b, hab⟩⟩
    exact ⟨⟨(some d : PointedBasis F x), a, b, hab⟩⟩

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## FiberSliceCertificate -/

@[expose] public noncomputable section
open CategoryTheory
universe u v

namespace AlgebraicGeometry.GroupoidsOver.Sheafification
variable {C : Type u} {E : Type v} [Category C] [Category E]
  (p : E ⥤ C) [Functor.IsFibered.InGroupoids p] (x : E)

/-- The slice projection's explicit fully-faithful data is packaged from the
canonical Cartesian-lift equivalence. -/
noncomputable def fiberSliceFullyFaithful :
    (Over.post p : Over x ⥤ Over (p.obj x)).FullyFaithful := by
  letI := CategoryTheory.FiberedSliceEquivalence.post_faithful p x
  exact
    { preimage := CategoryTheory.FiberedSliceEquivalence.lift p x
      map_preimage := CategoryTheory.FiberedSliceEquivalence.lift_map p x
      preimage_map := by
        intro A B f
        apply (CategoryTheory.FiberedSliceEquivalence.post_faithful p x).map_injective
        exact CategoryTheory.FiberedSliceEquivalence.lift_map p x _ }

/-- Every base slice arrow is represented by the Cartesian pullback already
supplied by fibredness, rather than an admitted essential-surjectivity witness. -/
theorem fiberSliceEssSurj : (Over.post p : Over x ⥤ Over (p.obj x)).EssSurj :=
  CategoryTheory.FiberedSliceEquivalence.post_essSurj p x

/-- Compatibility alias for the canonical equivalence of slices. -/
theorem fiberSliceIsEquivalence :
    (Over.post p : Over x ⥤ Over (p.obj x)).IsEquivalence :=
  CategoryTheory.FiberedSliceEquivalence.post_isEquivalence p x

include p in
/-- Pullbacks in a groupoid fibration are binary products in its slices.
The slice equivalence here is certified by the actual Cartesian factorizations. -/
theorem fiberProjection_hasPullback [Limits.HasPullbacks C]
    {a b c : E} (f : a ⟶ c) (g : b ⟶ c) : Limits.HasPullback f g := by
  letI := fiberSliceIsEquivalence p c
  letI : Limits.HasBinaryProducts (Over (p.obj c)) :=
    Over.ConstructProducts.over_binaryProduct_of_pullback
  letI : Limits.HasBinaryProducts (Over c) :=
    Adjunction.hasLimitsOfShape_of_equivalence (Over.post p)
  exact (Over.isPullback_of_binaryFan_isLimit
    (Limits.BinaryFan.mk
      (Limits.prod.fst : Over.mk f ⨯ Over.mk g ⟶ Over.mk f) Limits.prod.snd)
    (Limits.prodIsProd (Over.mk f) (Over.mk g))).hasPullback

/-- A groupoid projection maps every actual pullback square to a pullback
square, by preservation of the corresponding binary product in the slice. -/
theorem fiberProjection_map_isPullback
    {a b c d : E} {f : a ⟶ c} {g : b ⟶ c} {l : d ⟶ a} {r : d ⟶ b}
    (h : IsPullback l r f g) :
    IsPullback (p.map l) (p.map r) (p.map f) (p.map g) := by
  letI := fiberSliceIsEquivalence p c
  let cone : Limits.BinaryFan (Over.mk f) (Over.mk g) :=
    Limits.BinaryFan.mk (Over.homMk (U := Over.mk (l ≫ f)) l rfl)
      (Over.homMk r h.w.symm)
  have hc : Limits.IsLimit cone := h.isLimit.pullbackConeEquivBinaryFanFunctor
  exact Over.isPullback_of_binaryFan_isLimit _
    (Limits.mapIsLimitOfPreservesOfIsLimit (Over.post p) _ _ hc)

include p in
/-- All pullbacks exist in the total category when they exist in the base. -/
theorem fiberProjection_hasPullbacks [Limits.HasPullbacks C] : Limits.HasPullbacks E := by
  letI {a b c : E} {f : a ⟶ c} {g : b ⟶ c} : Limits.HasPullback f g :=
    fiberProjection_hasPullback p f g
  exact Limits.hasPullbacks_of_hasLimit_cospan E

/-- The projection preserves pullbacks, with no admitted invertibility
certificate used to construct a comparison inverse. -/
theorem fiberProjection_preservesPullbacks :
    Limits.PreservesLimitsOfShape Limits.WalkingCospan p := by
  apply Limits.preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro a b c f g _
  exact ⟨_, Limits.pullback.fst f g, Limits.pullback.snd f g,
    IsPullback.of_hasPullback f g,
    fiberProjection_map_isPullback p (IsPullback.of_hasPullback f g)⟩

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## InheritedCertificate -/

@[expose] public noncomputable section
open CategoryTheory
universe u v w
namespace AlgebraicGeometry.GroupoidsOver.Sheafification
variable {C : Type u} {E : Type v} [Category.{w} C] [Category.{w} E]
  (p : E ⥤ C) [Functor.IsFibered.InGroupoids p] (J : GrothendieckTopology C)

/-- Every arrow in the given groupoid fibration is strongly Cartesian by
Mathlib's proved fibredness theorem, so the inherited precoverage is the comap. -/
theorem inheritedLift_eq : J.toPrecoverage.stronglyCartesianLift p = J.toPrecoverage.comap p := by
  ext x R
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro y f hf
    exact Functor.IsFibered.isStronglyCartesian_of_isCartesian p (p.map f) f

/-- The inherited topology agrees with the ordinary restricted topology;
this is proved from its actual precoverage definition. -/
theorem inherited_eq_restricted : p.inheritedTopology J = p.restrictedTopology J := by
  change (J.toPrecoverage.stronglyCartesianLift p).toGrothendieck =
    (J.toPrecoverage.comap p).toGrothendieck
  rw [inheritedLift_eq]

/-- Slice full faithfulness makes sieve pushforward followed by pullback exact,
even though the projection need not be fully faithful on the whole category. -/
theorem sieve_pull_push {x : E} (R : Sieve x) :
    (R.functorPushforward p).functorPullback p = R := by
  apply le_antisymm
  · rintro y f ⟨z, g, h, hg, hcomp⟩
    let a : Over.mk f ⟶ Over.mk g :=
      (fiberSliceFullyFaithful p x).preimage (Over.homMk h hcomp.symm)
    have ha : a.left ≫ g = f := Over.w a
    rw [← ha]
    exact R.downward_closed hg a.left
  · exact Sieve.le_functorPushforward_pullback _ _

/-- Slice essential surjectivity supplies every base arrow, and hence every
base sieve, by an actual Cartesian lift. -/
theorem sieve_push_pull {x : E} (R : Sieve (p.obj x)) :
    (R.functorPullback p).functorPushforward p = R := by
  apply le_antisymm
  · rintro y f ⟨z, g, h, hg, rfl⟩
    exact R.downward_closed hg h
  · intro y f hf
    -- Local instance justification (instance diamond): the slice preimage used below comes from the given fibredness field and the proved essential-surjectivity certificate.
    letI := fiberSliceEssSurj p x
    let F : Over x ⥤ Over (p.obj x) := Over.post p
    let A := F.objPreimage (Over.mk f)
    let e := F.objObjPreimageIso (Over.mk f)
    refine ⟨A.left, A.hom, e.inv.left, ?_, ?_⟩
    · change R (p.map A.hom)
      have he : e.hom.left ≫ f = p.map A.hom := Over.w e.hom
      rw [← he]
      exact R.downward_closed hf e.hom.left
    · exact (Over.w e.inv).symm

theorem sieve_push_pullback {x y : E} (f : y ⟶ x) (R : Sieve x) :
    (R.pullback f).functorPushforward p = (R.functorPushforward p).pullback (p.map f) := by
  have hinj : Function.Injective (Sieve.functorPullback p : Sieve (p.obj y) → Sieve y) := by
    intro A B h
    simpa only [sieve_push_pull] using congrArg (Sieve.functorPushforward p) h
  apply hinj
  simp only [sieve_pull_push, Sieve.functorPullback_pullback]

/-- The inherited topology written directly on sieves using the proved
equivalence of slice categories. -/
def directInherited : GrothendieckTopology E where
  sieves x := {R | R.functorPushforward p ∈ J (p.obj x)}
  top_mem' x := by
    apply J.superset_covering _ (J.top_mem (p.obj x))
    intro y f hf
    exact ⟨x, 𝟙 x, f, trivial, by simp⟩
  pullback_stable' {x y} R f hR := by
    change (R.pullback f).functorPushforward p ∈ J (p.obj y)
    rw [sieve_push_pullback]
    exact J.pullback_stable (p.map f) hR
  transitive' {x} R hR T hT := by
    change T.functorPushforward p ∈ J (p.obj x)
    apply J.transitive hR
    rintro y f ⟨z, g, h, hg, rfl⟩
    rw [Sieve.pullback_comp, ← sieve_push_pullback]
    exact J.pullback_stable h (hT hg)

/-- Every inherited covering sieve is exactly one whose image covers. -/
theorem directInherited_eq : directInherited p J = p.inheritedTopology J := by
  rw [inherited_eq_restricted]
  apply le_antisymm
  · intro x R hR
    exact Functor.mem_restrictedTopology_of_functorPushforward_mem hR
  · change (J.toPrecoverage.comap p).toGrothendieck ≤ directInherited p J
    rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro x R hR
    rw [GrothendieckTopology.mem_toPrecoverage_iff]
    change (Sieve.generate R).functorPushforward p ∈ J (p.obj x)
    rw [← Sieve.generate_map_eq_functorPushforward]
    exact hR

/-- The actual slice projection identifies the original inherited slice
topology with the corresponding base slice topology. -/
theorem fiberSliceDense (x : E) : (Over.post p : Over x ⥤ Over (p.obj x)).IsDenseSubsite
    ((p.inheritedTopology J).over x) (J.over (p.obj x)) := by
  -- Local instance justification (instance diamond): select the proved slice equivalence instead of the imported admitted overPost instance.
  letI := fiberSliceIsEquivalence p x
  refine { functorPushforward_mem_iff := ?_ }
  ·
    intro y R
    rw [GrothendieckTopology.mem_over_iff, GrothendieckTopology.mem_over_iff,
      Sieve.overEquiv_functorPushforward_post, ← directInherited_eq]
    rfl

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## LocalSizeBridge -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u

namespace AlgebraicGeometry.GroupoidsOver.Sheafification

variable {D : Type u} [Category.{u} D] {C : Type (u + 1)} [Category.{u} C]
  (G : D ⥤ C) (J : GrothendieckTopology D) (K : GrothendieckTopology C)
  [G.IsContinuous J K] [G.IsCocontinuous J K]

/-- A coefficient universe containing the site admits the proved Mathlib
sheafification. Keep this generic certificate independent of geometric
instances for particular sites. -/
theorem coefficientUpperHasWeakSheafify : HasWeakSheafify K AddCommGrpCat.{u + 1} := by
  infer_instance

/-- The proved strong upper-universe certificate, independent of instances
attached to particular geometric sites. -/
theorem coefficientUpperHasSheafify : HasSheafify K AddCommGrpCat.{u + 1} := by
  infer_instance

include J in
/-- Restriction to a genuine small local site certifies the size of a section
of the upper-universe sheafification, at any object in that site's image. -/
theorem sectionSmall (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (d : D) :
    Small.{u} ((sheafify K (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj
      (op (G.obj d))) := by
  -- Local instance justification (defeq pin): explicitly restrict the forgetful functor from universe u+1 to u-sized filtered diagrams used by this local site.
  letI : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{u + 1}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u + 1, u + 1, u, u} _
  -- Local instance justification (defeq pin): this is the larger-coefficient sheafification on the specific u-small local topology J used by the comparison.
  letI : HasSheafify J AddCommGrpCat.{u + 1} := inferInstance
  -- Local instance justification (defeq pin): specialize filtered-colimit preservation to the covering-sieve category of this local object V.
  letI (V : D) : PreservesColimitsOfShape (J.Cover V)ᵒᵖ (forget AddCommGrpCat.{u + 1}) :=
    inferInstance
  -- Local instance justification (defeq pin): the comparison uses the universe lift on the local cover-indexed colimit, not colimits at arbitrary sizes.
  letI (V : D) : PreservesColimitsOfShape (J.Cover V)ᵒᵖ
      AddCommGrpCat.uliftFunctor.{u + 1, u} := inferInstance
  -- Local instance justification (defeq pin): fix the universe lift on this covering sieve multiequalizer before assembling the sheafification comparison.
  letI (V : D) (W : J.Cover V) (P : Dᵒᵖ ⥤ AddCommGrpCat.{u}) :
      PreservesLimit (W.index P).multicospan AddCommGrpCat.uliftFunctor.{u + 1, u} := inferInstance
  -- Local instance justification (defeq pin): the forgetful functor needs u-sized limits here while its native coefficient universe is u+1.
  letI : PreservesLimitsOfSize.{u, u} (forget AddCommGrpCat.{u + 1}) := inferInstance
  -- Local instance justification (search instability): select the concrete plus-construction comparison directly, avoiding recursive essentially-small-site instance search.
  letI : J.PreservesSheafification AddCommGrpCat.uliftFunctor.{u + 1, u} :=
    GrothendieckTopology.instPreservesSheafification J AddCommGrpCat.uliftFunctor.{u + 1, u}
  let e₁ := ((G.pushforwardContinuousSheafificationCompatibility
    AddCommGrpCat.{u + 1} J K).app (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}))
  let e₂ := sheafifyComposeIso J AddCommGrpCat.uliftFunctor.{u + 1, u} (G.op ⋙ P)
  let e := ((sheafToPresheaf J AddCommGrpCat.{u + 1}).mapIso e₁).symm ≪≫ e₂
  -- Local instance justification (defeq pin): expose that the compared section is literally a universe lift of a small abelian group.
  letI : Small.{u} ((sheafify J (G.op ⋙ P) ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}).obj (op d)) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} ((sheafify J (G.op ⋙ P)).obj (op d))))
  exact small_of_injective (ConcreteCategory.bijective_of_isIso (e.hom.app (op d))).1

include J in
/-- The same local site bounds sections on the actual slice. The arrow `f`
is retained by `Over.post` and `Over.map`; no slice object is selected. -/
theorem sectionSmallOver {x : C} (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (d : D) [(Over.post (X := d) G).IsContinuous (J.over d) (K.over (G.obj d))]
    (f : G.obj d ⟶ x) :
    Small.{u} ((sheafify (K.over x)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj (op (Over.mk f))) := by
  let L : Over d ⥤ Over x := Over.post G ⋙ Over.map f
  letI : L.IsContinuous (J.over d) (K.over x) :=
    Functor.isContinuous_comp _ _ _ (K.over (G.obj d)) _
  letI : L.IsCocontinuous (J.over d) (K.over x) :=
    isCocontinuous_comp _ _ _ (K.over (G.obj d))
  have h := sectionSmall L (J.over d) (K.over x) P (Over.mk (𝟙 d))
  have he : L.obj (Over.mk (𝟙 d)) = Over.mk f := by
    change Over.mk (G.map (𝟙 d) ≫ f) = Over.mk f
    rw [G.map_id, Category.id_comp]
  rw [he] at h
  exact h


include J in
/-- Set-valued sections are bounded by the same continuous and cocontinuous
small local site, using the specified sheafification comparisons. -/
theorem typeSectionSmall (P : Cᵒᵖ ⥤ Type u) (d : D) :
    Small.{u} ((sheafify K (P ⋙ uliftFunctor.{u + 1, u})).obj
      (op (G.obj d))) := by
  letI : J.PreservesSheafification uliftFunctor.{u + 1, u} :=
    GrothendieckTopology.instPreservesSheafification J uliftFunctor.{u + 1, u}
  let e₁ := ((G.pushforwardContinuousSheafificationCompatibility
    (Type (u + 1)) J K).app (P ⋙ uliftFunctor.{u + 1, u}))
  let e₂ := sheafifyComposeIso J uliftFunctor.{u + 1, u} (G.op ⋙ P)
  let e := ((sheafToPresheaf J (Type (u + 1))).mapIso e₁).symm ≪≫ e₂
  letI : Small.{u} ((sheafify J (G.op ⋙ P) ⋙ uliftFunctor.{u + 1, u}).obj (op d)) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} ((sheafify J (G.op ⋙ P)).obj (op d))))
  exact small_of_injective (ConcreteCategory.bijective_of_isIso (e.hom.app (op d))).1

include J in
/-- The same local site bounds sections on the actual slice. The arrow `f`
is retained by `Over.post` and `Over.map`; no slice object is selected. -/
theorem typeSectionSmallOver {x : C} (P : (Over x)ᵒᵖ ⥤ (Type u))
    (d : D) [(Over.post (X := d) G).IsContinuous (J.over d) (K.over (G.obj d))]
    (f : G.obj d ⟶ x) :
    Small.{u} ((sheafify (K.over x)
      (P ⋙ uliftFunctor.{u + 1, u})).obj (op (Over.mk f))) := by
  let L : Over d ⥤ Over x := Over.post G ⋙ Over.map f
  letI : L.IsContinuous (J.over d) (K.over x) :=
    Functor.isContinuous_comp _ _ _ (K.over (G.obj d)) _
  letI : L.IsCocontinuous (J.over d) (K.over x) :=
    isCocontinuous_comp _ _ _ (K.over (G.obj d))
  have h := typeSectionSmall L (J.over d) (K.over x) P (Over.mk (𝟙 d))
  have he : L.obj (Over.mk (𝟙 d)) = Over.mk f := by
    change Over.mk (G.map (𝟙 d) ≫ f) = Over.mk f
    rw [G.map_id, Category.id_comp]
  rw [he] at h
  exact h

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## LocalSiteFamilies -/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u

namespace AlgebraicGeometry.GroupoidsOver.Sheafification

variable {C : Type (u + 1)} [Category.{u} C] (K : GrothendieckTopology C)
  (D : C → Type u) [∀ x, Category.{u} (D x)]
  (G : ∀ x, D x ⥤ C) (J : ∀ x, GrothendieckTopology (D x))
  [∀ x, (G x).IsContinuous (J x) K] [∀ x, (G x).IsCocontinuous (J x) K]
  (d : ∀ x, D x) (hd : ∀ x, (G x).obj (d x) = x)

include J hd in
/-- A supplied family of genuine small local sites bounds every section.
The distinguished objects represent the actual ambient objects by the
specified equalities, rather than by selected comparison isomorphisms. -/
theorem upperSectionsSmall_of_localSites (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (V : Cᵒᵖ) :
    Small.{u} ((sheafify K (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  have h := sectionSmall (G V.unop) (J V.unop) K P (d V.unop)
  simpa only [hd V.unop, op_unop] using h

include J hd in
/-- Local-site families also bound arbitrary slice presheaves. Only the
specified equality of the distinguished object is used to transport the
given slice arrow. -/
theorem upperSectionsSmallOver_of_localSites (x : C)
    (hSlice : ∀ y, (Over.post (X := d y) (G y)).IsContinuous
      ((J y).over (d y)) (K.over ((G y).obj (d y))))
    (P : (Over x)ᵒᵖ ⥤ AddCommGrpCat.{u}) (V : (Over x)ᵒᵖ) :
    Small.{u} ((sheafify (K.over x)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  let f := eqToHom (hd V.unop.left) ≫ V.unop.hom
  letI := hSlice V.unop.left
  letI := sectionSmallOver (G V.unop.left) (J V.unop.left) K P (d V.unop.left) f
  let e : Over.mk f ≅ V.unop :=
    Over.isoMk (eqToIso (hd V.unop.left)) (by rfl)
  let i := (sheafify (K.over x)
    (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso e.op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso i.hom).1

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## ShrinkSheaf -/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v w

namespace AlgebraicGeometry.GroupoidsOver.Sheafification
variable {C : Type v} [Category.{w} C]

/-- Compatibility wrapper for the common additive-presheaf shrinking construction.
The double opposite lets it apply to an arbitrary source category. -/
abbrev shrinkAdd (F : C ⥤ AddCommGrpCat.{u + 1}) [∀ V, Small.{u} (F.obj V)] :
    C ⥤ AddCommGrpCat.{u} := by
  letI : ∀ V : Cᵒᵖᵒᵖ, Small.{u} ((unopUnop C ⋙ F).obj V) :=
    fun V => inferInstanceAs (Small.{u} (F.obj V.unop.unop))
  exact opOp C ⋙ Sheaf.shrinkAddCommGrpPresheaf (unopUnop C ⋙ F)

/-- The small carrier recovers the original group, with both directions
explicitly supplied by the proved-small equivalence. -/
def shrinkAddIso (F : C ⥤ AddCommGrpCat.{u + 1}) [∀ V, Small.{u} (F.obj V)] :
    shrinkAdd F ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ≅ F :=
  NatIso.ofComponents (fun V =>
    (show ULift.{u + 1} (Shrink.{u} (F.obj V)) ≃+ F.obj V from
      AddEquiv.ulift.trans Shrink.addEquiv).toAddCommGrpIso) (by
        intro V W f
        ext x
        change Shrink.addEquiv (Shrink.addEquiv.symm
            ((F.map f) (Shrink.addEquiv x.down))) = (F.map f) (Shrink.addEquiv x.down)
        exact AddEquiv.apply_symm_apply _ _)

/-- Compatibility wrapper for sheafness of the common additive small model. -/
theorem shrinkAdd_isSheaf (J : GrothendieckTopology C)
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) [∀ V, Small.{u} (F.obj V)]
    (hF : Presheaf.IsSheaf J F) : Presheaf.IsSheaf J (shrinkAdd F) := by
  exact Sheaf.shrinkAddCommGrpPresheaf_isSheaf (⟨F, hF⟩ : Sheaf J AddCommGrpCat.{u + 1})

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## LowerSheafification -/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v w

namespace AlgebraicGeometry.GroupoidsOver.Sheafification
variable {C : Type v} [Category.{w} C] (J : GrothendieckTopology C)
  [HasWeakSheafify J AddCommGrpCat.{u + 1}]
  (hs : ∀ (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (V : Cᵒᵖ),
    Small.{u} ((sheafify J (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V))

/-- The unlifted sheafification object is the certified-small upper object;
its carrier, operations and restrictions are transported by explicit equivalences. -/
def lowerSheafificationObj (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : Sheaf J AddCommGrpCat.{u} := by
  -- Local instance justification (proof-local temporary data): shrink this specific presheaf only with the section-size certificates supplied by the proved bound hs.
  letI := hs P
  exact ⟨shrinkAdd (sheafify J (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})),
    shrinkAdd_isSheaf J _ ((presheafToSheaf J AddCommGrpCat.{u + 1}).obj
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).property⟩

/-- Lifting the explicit small object recovers the given upper-universe sheafification. -/
def lowerLiftIso (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).obj (lowerSheafificationObj J hs P) ≅
      (presheafToSheaf J AddCommGrpCat.{u + 1}).obj (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  -- Local instance justification (proof-local temporary data): shrink this specific presheaf only with the section-size certificates supplied by the proved bound hs.
  letI := hs P
  exact (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{u + 1}).preimageIso (shrinkAddIso _)

/-- The actual adjunction hom equivalence is transported along the two fully
faithful universe lifts and the proved-small object comparison. -/
def lowerHomEquiv (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (Q : Sheaf J AddCommGrpCat.{u}) :
    (lowerSheafificationObj J hs P ⟶ Q) ≃ (P ⟶ Q.obj) :=
  ((fullyFaithfulSheafCompose J (Functor.FullyFaithful.ofFullyFaithful
      AddCommGrpCat.uliftFunctor.{u + 1, u})).homEquiv.trans
    ((lowerLiftIso J hs P).homCongr (Iso.refl _))).trans
    (((sheafificationAdjunction J AddCommGrpCat.{u + 1}).homEquiv _ _).trans
      ((Functor.FullyFaithful.ofFullyFaithful AddCommGrpCat.uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv.symm)

set_option backward.isDefEq.respectTransparency false in
theorem lowerHomEquiv_comp (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (Q Q' : Sheaf J AddCommGrpCat.{u}) (g : Q ⟶ Q') (f : lowerSheafificationObj J hs P ⟶ Q) :
    lowerHomEquiv J hs P Q' (f ≫ g) = lowerHomEquiv J hs P Q f ≫ g.hom := by
  apply ((Functor.FullyFaithful.ofFullyFaithful AddCommGrpCat.uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).map_injective
  change
    ((Functor.FullyFaithful.ofFullyFaithful AddCommGrpCat.uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv
      (((Functor.FullyFaithful.ofFullyFaithful AddCommGrpCat.uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv.symm _) =
      ((Functor.whiskeringRight Cᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u}).map
        (lowerHomEquiv J hs P Q f ≫ g.hom)
  rw [Equiv.apply_symm_apply, Functor.map_comp]
  change _ =
    ((Functor.FullyFaithful.ofFullyFaithful AddCommGrpCat.uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv
      (((Functor.FullyFaithful.ofFullyFaithful AddCommGrpCat.uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv.symm _) ≫ _
  rw [Equiv.apply_symm_apply]
  change
    (sheafificationAdjunction J AddCommGrpCat.{u + 1}).homEquiv _ _
      ((lowerLiftIso J hs P).inv ≫
        (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).map (f ≫ g) ≫ 𝟙 _) =
    (sheafificationAdjunction J AddCommGrpCat.{u + 1}).homEquiv _ _
      ((lowerLiftIso J hs P).inv ≫
        (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}).map f ≫ 𝟙 _) ≫ _
  simp only [Category.comp_id, Functor.map_comp, ← Category.assoc]
  exact (sheafificationAdjunction J AddCommGrpCat.{u + 1}).homEquiv_naturality_right _ _

/-- Functorial lowering, constructed from the explicit Hom equivalences. -/
def lowerSheafification : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ Sheaf J AddCommGrpCat.{u} :=
  Adjunction.leftAdjointOfEquiv (G := sheafToPresheaf J AddCommGrpCat.{u})
    (lowerHomEquiv J hs) (lowerHomEquiv_comp J hs)

/-- The explicit lowered adjunction. -/
def lowerSheafificationAdjunction :
    lowerSheafification J hs ⊣ sheafToPresheaf J AddCommGrpCat.{u} :=
  Adjunction.adjunctionOfEquivLeft (G := sheafToPresheaf J AddCommGrpCat.{u})
    (lowerHomEquiv J hs) (lowerHomEquiv_comp J hs)

/-- The canonical unit into the certified-small sheafification. -/
def lowerSheafificationUnit (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    P ⟶ (lowerSheafificationObj J hs P).obj :=
  lowerHomEquiv J hs P _ (𝟙 _)

@[simp]
theorem lowerSheafification_obj (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (lowerSheafification J hs).obj P = lowerSheafificationObj J hs P := rfl

@[simp]
theorem lowerSheafification_map {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q) :
    (lowerSheafification J hs).map f =
      (lowerHomEquiv J hs P _).symm (f ≫ lowerSheafificationUnit J hs Q) := rfl

@[simp]
theorem lowerSheafificationAdjunction_unit_app (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (lowerSheafificationAdjunction J hs).unit.app P = lowerSheafificationUnit J hs P := rfl

@[reassoc]
theorem lowerSheafificationUnit_naturality {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q) :
    f ≫ lowerSheafificationUnit J hs Q = lowerSheafificationUnit J hs P ≫
      ((lowerSheafification J hs).map f).hom :=
  (lowerSheafificationAdjunction J hs).unit.naturality f

/-- The Hom equivalence is composition with the specified unit. -/
theorem lowerHomEquiv_eq_unit_comp (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (Q : Sheaf J AddCommGrpCat.{u}) (f : lowerSheafificationObj J hs P ⟶ Q) :
    lowerHomEquiv J hs P Q f = lowerSheafificationUnit J hs P ≫ f.hom := by
  simpa only [Category.id_comp, lowerSheafificationUnit] using
    (lowerHomEquiv_comp J hs P (lowerSheafificationObj J hs P) Q f (𝟙 _))

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem lowerSheafificationAdjunction_homEquiv (P : Cᵒᵖ ⥤ AddCommGrpCat.{u})
    (Q : Sheaf J AddCommGrpCat.{u}) :
    (lowerSheafificationAdjunction J hs).homEquiv P Q = lowerHomEquiv J hs P Q := by
  apply Equiv.ext
  intro f
  rw [Adjunction.homEquiv_unit, lowerSheafificationAdjunction_unit_app]
  exact (lowerHomEquiv_eq_unit_comp J hs P Q f).symm

set_option backward.isDefEq.respectTransparency false in
/-- Computing the unit after lifting gives the original upper unit. -/
@[reassoc]
theorem lowerSheafificationUnit_lift (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Functor.whiskerRight (lowerSheafificationUnit J hs P)
      AddCommGrpCat.uliftFunctor.{u + 1, u} ≫ (lowerLiftIso J hs P).hom.hom =
        toSheafify J (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
  have he : Functor.whiskerRight (lowerSheafificationUnit J hs P)
      AddCommGrpCat.uliftFunctor.{u + 1, u} =
      (sheafificationAdjunction J AddCommGrpCat.{u + 1}).homEquiv _ _
        ((lowerLiftIso J hs P).inv) := by
    dsimp [lowerSheafificationUnit, lowerHomEquiv]
    simp only [Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
      Iso.refl_hom, Category.comp_id]
    change ((Functor.FullyFaithful.ofFullyFaithful
      AddCommGrpCat.uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv
      (((Functor.FullyFaithful.ofFullyFaithful
        AddCommGrpCat.uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv.symm _) = _
    exact Equiv.apply_symm_apply _ _
  rw [he, Adjunction.homEquiv_unit]
  change (_ ≫ (lowerLiftIso J hs P).inv.hom) ≫ (lowerLiftIso J hs P).hom.hom = _
  simp

include hs in
/-- A proved pointwise size bound lowers the sheafification adjunction itself;
the certificate is constructed from the explicit objects and hom equivalences. -/
theorem lowerHasWeakSheafify : HasWeakSheafify J AddCommGrpCat.{u} :=
  (lowerSheafificationAdjunction J hs).isRightAdjoint

/-- Comparison with any standard selected sheafification uses uniqueness of
left adjoints, rather than an arbitrary comparison isomorphism. -/
def lowerSheafificationIso [HasWeakSheafify J AddCommGrpCat.{u}] :
    lowerSheafification J hs ≅ presheafToSheaf J AddCommGrpCat.{u} :=
  (lowerSheafificationAdjunction J hs).leftAdjointUniq
    (sheafificationAdjunction J AddCommGrpCat.{u})

/-- The comparison identifies the two specified units. -/
@[reassoc]
theorem lowerSheafificationUnit_compare [HasWeakSheafify J AddCommGrpCat.{u}]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    lowerSheafificationUnit J hs P ≫ ((lowerSheafificationIso J hs).hom.app P).hom =
      toSheafify J P :=
  (lowerSheafificationAdjunction J hs).unit_leftAdjointUniq_hom_app
    (sheafificationAdjunction J AddCommGrpCat.{u}) P

omit [HasWeakSheafify J AddCommGrpCat.{u + 1}] in
/-- Universe lifting reflects local injectivity, with no size assumption on the site. -/
theorem isLocallyInjective_of_ulift {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q)
    [Presheaf.IsLocallyInjective J (Functor.whiskerRight f
      AddCommGrpCat.uliftFunctor.{u + 1, u})] : Presheaf.IsLocallyInjective J f where
  equalizerSieve_mem x y h := by
    have hh := Presheaf.equalizerSieve_mem J
      (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{u + 1, u})
      (ULift.up x) (ULift.up y) (congrArg ULift.up h)
    exact J.superset_covering (fun _ _ hg => ULift.up_injective hg) hh

omit [HasWeakSheafify J AddCommGrpCat.{u + 1}] in
/-- Universe lifting reflects local surjectivity, with explicit lowering of preimages. -/
theorem isLocallySurjective_of_ulift {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q)
    [Presheaf.IsLocallySurjective J (Functor.whiskerRight f
      AddCommGrpCat.uliftFunctor.{u + 1, u})] : Presheaf.IsLocallySurjective J f where
  imageSieve_mem s := by
    have hh := Presheaf.imageSieve_mem J
      (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{u + 1, u}) (ULift.up s)
    apply J.superset_covering _ hh
    rintro V g ⟨t, ht⟩
    exact ⟨t.down, congrArg ULift.down ht⟩

/-- The explicit lowered unit is locally injective whenever the upper unit is. -/
theorem lowerSheafificationUnit_isLocallyInjective
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective J (lowerSheafificationUnit J hs P) := by
  haveI := Presheaf.isLocallyInjective_of_isLocallyInjective_fac J
    (lowerSheafificationUnit_lift J hs P)
  exact isLocallyInjective_of_ulift J _

set_option backward.isDefEq.respectTransparency false in
/-- The explicit lowered unit is locally surjective whenever the upper unit is. -/
theorem lowerSheafificationUnit_isLocallySurjective
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective J (lowerSheafificationUnit J hs P) := by
  letI : IsIso (lowerLiftIso J hs P).hom.hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf J AddCommGrpCat.{u + 1}).map
      (lowerLiftIso J hs P).hom))
  haveI : Presheaf.IsLocallySurjective J
      (Functor.whiskerRight (lowerSheafificationUnit J hs P)
        AddCommGrpCat.uliftFunctor.{u + 1, u}) := by
    apply (Presheaf.isLocallySurjective_comp_iff J
      (Functor.whiskerRight (lowerSheafificationUnit J hs P)
        AddCommGrpCat.uliftFunctor.{u + 1, u}) (lowerLiftIso J hs P).hom.hom).mp
    rw [lowerSheafificationUnit_lift]
    infer_instance
  exact isLocallySurjective_of_ulift J _

set_option backward.isDefEq.respectTransparency false in
include hs in
/-- Local injectivity for the standard chosen unit, via the proved unit comparison. -/
theorem lowerToSheafify_isLocallyInjective [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : Presheaf.IsLocallyInjective J (toSheafify J P) := by
  letI : IsIso ((lowerSheafificationIso J hs).hom.app P).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf J AddCommGrpCat.{u}).map
      ((lowerSheafificationIso J hs).hom.app P)))
  rw [← lowerSheafificationUnit_compare J hs P]
  haveI := lowerSheafificationUnit_isLocallyInjective J hs P
  infer_instance

set_option backward.isDefEq.respectTransparency false in
include hs in
/-- Local surjectivity for the standard chosen unit, via the proved unit comparison. -/
theorem lowerToSheafify_isLocallySurjective [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : Presheaf.IsLocallySurjective J (toSheafify J P) := by
  letI : IsIso ((lowerSheafificationIso J hs).hom.app P).hom :=
    inferInstanceAs (IsIso ((sheafToPresheaf J AddCommGrpCat.{u}).map
      ((lowerSheafificationIso J hs).hom.app P)))
  rw [← lowerSheafificationUnit_compare J hs P]
  haveI := lowerSheafificationUnit_isLocallySurjective J hs P
  infer_instance

include hs in
/-- Local bijectivity is supplied for any chosen lower sheafification. -/
theorem lowerWEqualsLocallyBijective
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] :
    J.WEqualsLocallyBijective AddCommGrpCat.{u} := by
  letI := lowerHasWeakSheafify J hs
  letI := lowerToSheafify_isLocallyInjective J hs
  letI := lowerToSheafify_isLocallySurjective J hs
  exact GrothendieckTopology.WEqualsLocallyBijective.mk' J AddCommGrpCat.{u}

set_option backward.isDefEq.respectTransparency false in
/-- The objectwise lift comparison is natural for the explicit functor action. -/
def lowerSheafificationLiftIso :
    lowerSheafification J hs ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u} ≅
      (Functor.whiskeringRight Cᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
        presheafToSheaf J AddCommGrpCat.{u + 1} :=
  NatIso.ofComponents (lowerLiftIso J hs) (by
    intro P Q f
    apply (sheafToPresheaf J AddCommGrpCat.{u + 1}).map_injective
    apply (cancel_epi (lowerLiftIso J hs P).inv.hom).mp
    apply sheafify_hom_ext J _ _ ((presheafToSheaf J AddCommGrpCat.{u + 1}).obj
      (Q ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).property
    change toSheafify J _ ≫ ((lowerLiftIso J hs P).inv.hom ≫
      Functor.whiskerRight ((lowerSheafification J hs).map f).hom
        AddCommGrpCat.uliftFunctor.{u + 1, u} ≫ (lowerLiftIso J hs Q).hom.hom) =
      toSheafify J _ ≫ ((lowerLiftIso J hs P).inv.hom ≫
        (lowerLiftIso J hs P).hom.hom ≫ sheafifyMap J
          (Functor.whiskerRight f AddCommGrpCat.uliftFunctor.{u + 1, u}))
    rw [← lowerSheafificationUnit_lift J hs P]
    simp only [Category.assoc, ObjectProperty.isoHom_inv_id_hom_assoc]
    rw [← Category.assoc, ← Functor.whiskerRight_comp,
      ← lowerSheafificationUnit_naturality, Functor.whiskerRight_comp, Category.assoc,
      lowerSheafificationUnit_lift, ← Category.assoc, lowerSheafificationUnit_lift]
    exact toSheafify_naturality J (Functor.whiskerRight f
      AddCommGrpCat.uliftFunctor.{u + 1, u}))

open CategoryTheory.Limits in
/-- Finite limits descend through the fully faithful lift of sheaves. -/
theorem lowerSheafification_preservesFiniteLimits [HasSheafify J AddCommGrpCat.{u + 1}] :
    PreservesFiniteLimits (lowerSheafification J hs) := by
  haveI := comp_preservesFiniteLimits
    ((Functor.whiskeringRight Cᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u})
    (presheafToSheaf J AddCommGrpCat.{u + 1})
  haveI : PreservesFiniteLimits (lowerSheafification J hs ⋙
      sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
    preservesFiniteLimits_of_natIso (lowerSheafificationLiftIso J hs).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (lowerSheafification J hs)
    (sheafCompose J AddCommGrpCat.uliftFunctor.{u + 1, u})

include hs in
/-- Strong sheafification in the prescribed universe, under the pointwise size bound. -/
theorem lowerHasSheafify [HasSheafify J AddCommGrpCat.{u + 1}] :
    HasSheafify J AddCommGrpCat.{u} := by
  letI := lowerSheafification_preservesFiniteLimits J hs
  exact HasSheafify.mk' J AddCommGrpCat.{u} (lowerSheafificationAdjunction J hs)

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## CompatibleSections -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w

namespace AlgebraicGeometry.GroupoidsOver.Sheafification

/-- Evaluation at the generator of the free ring on one point explicitly
corepresents the underlying set of a ring. -/
def ringForgetCorepresentation :
    (forget RingCat.{u}).CorepresentableBy (RingCat.of (FreeRing PUnit.{u + 1})) where
  homEquiv :=
    { toFun := fun f => f (FreeRing.of PUnit.unit)
      invFun := fun r => RingCat.ofHom (FreeRing.lift (fun _ => r))
      left_inv := by
        intro f
        apply RingCat.hom_ext
        apply FreeRing.hom_ext
        intro a
        cases a
        simp
      right_inv := by intro r; simp }
  homEquiv_comp _ _ := rfl

/-- Forgetting multiplication preserves the sheaf condition on any site,
without a bound on its object universe. -/
theorem ringToAbelianHasSheafCompose {C : Type v} [Category.{w} C]
    (J : GrothendieckTopology C) :
    J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u}) where
  isSheaf P hP := by
    apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat.{u})
    have h := Presheaf.isSheaf_comp_of_isSheaf J P
      (coyoneda.obj (op (RingCat.of (FreeRing PUnit.{u + 1})))) hP
    exact (Presheaf.isSheaf_of_iso_iff
      (Functor.isoWhiskerLeft P ringForgetCorepresentation.toIso)).mp h

variable {D : Type u} [Category.{u} D] {C : Type v} [Category.{u} C]
  {E : Type w} [Category.{u} E]

/-- Compatible sections for the actual right Kan extension are determined
by their values on all arrows from a supplied small testing category.
Only objects admitting an arrow to `x` need to be covered, and only
separatedness of the presheaf is needed. -/
theorem structuredArrowSectionsSmall (F : C ⥤ E) (G : D ⥤ C)
    (J : GrothendieckTopology C) (x : E) (P : Cᵒᵖ ⥤ Type u)
    (hP : Presheaf.IsSeparated J P)
    (hcover : ∀ (Y : C) (_ : F.obj Y ⟶ x), Sieve.coverByImage G Y ∈ J Y) :
    Small.{u} (Functor.sections (StructuredArrow.proj (op x) F.op ⋙ P)) := by
  let r : (StructuredArrow.proj (op x) F.op ⋙ P).sections →
      ∀ j : StructuredArrow (op x) (G ⋙ F).op, P.obj (G.op.obj j.right) :=
    fun t j => t.val (StructuredArrow.mk j.hom)
  apply small_of_injective (f := r)
  intro s t h
  apply Subtype.ext
  funext j
  apply hP j.right.unop (Sieve.coverByImage G j.right.unop)
    (hcover _ j.hom.unop) (s.val j) (t.val j)
  rintro Z f ⟨⟨d, a, b, hab⟩⟩
  have hb : P.map b.op (s.val j) = P.map b.op (t.val j) := by
    let k : StructuredArrow (op x) F.op := StructuredArrow.mk (F.map b ≫ j.hom.unop).op
    let φ : j ⟶ k := StructuredArrow.homMk b.op
    have hs := s.property φ
    have ht := t.property φ
    exact hs.trans ((congrFun h (StructuredArrow.mk (F.map b ≫ j.hom.unop).op)).trans ht.symm)
  rw [← hab, op_comp, P.map_comp]
  exact congrArg (P.map a.op) hb

/-- The same size bound for abelian sheaves, applied to their actual
underlying compatible sections. -/
theorem abelianStructuredArrowSectionsSmall (F : C ⥤ E) (G : D ⥤ C)
    (J : GrothendieckTopology C) (x : E) (H : Sheaf J AddCommGrpCat.{u})
    (hcover : ∀ (Y : C) (_ : F.obj Y ⟶ x), Sieve.coverByImage G Y ∈ J Y) :
    Small.{u} (Functor.sections
      (StructuredArrow.proj (op x) F.op ⋙ H.obj ⋙ forget AddCommGrpCat.{u})) :=
  structuredArrowSectionsSmall F G J x (H.obj ⋙ forget AddCommGrpCat.{u})
    ((sheafCompose J (forget AddCommGrpCat.{u})).obj H).property.isSeparated hcover

/-- Small compatible sections supply the limit defining the pointwise
right extension of an abelian sheaf, even when its full index is large. -/
theorem abelianHasPointwiseRightKanExtensionAt (F : C ⥤ E) (G : D ⥤ C)
    (J : GrothendieckTopology C) (x : E) (H : Sheaf J AddCommGrpCat.{u})
    (hcover : ∀ (Y : C) (_ : F.obj Y ⟶ x), Sieve.coverByImage G Y ∈ J Y) :
    F.op.HasPointwiseRightKanExtensionAt H.obj (op x) := by
  exact (AddCommGrpCat.hasLimit_iff_small_sections _).mpr
    (abelianStructuredArrowSectionsSmall F G J x H hcover)

/-- Right extension of an actual abelian sheaf, using the proved size of
its compatible sections. The supplied local testing categories can depend
on the target object; no representatives of chart objects are selected. -/
def abelianSheafRightExtensionObj (F : C ⥤ E) (J : GrothendieckTopology C)
    (K : GrothendieckTopology E) [F.IsCocontinuous J K]
    (D : E → Type u) [∀ x, Category.{u} (D x)] (G : ∀ x, D x ⥤ C)
    (hcover : ∀ (x : E) (Y : C) (_ : F.obj Y ⟶ x),
      Sieve.coverByImage (G x) Y ∈ J Y) (H : Sheaf J AddCommGrpCat.{u}) :
    Sheaf K AddCommGrpCat.{u} := by
  letI : F.op.HasPointwiseRightKanExtension H.obj := fun x =>
    abelianHasPointwiseRightKanExtensionAt F (G x.unop) J x.unop H (hcover x.unop)
  refine ⟨F.op.pointwiseRightKanExtension H.obj, ?_⟩
  rw [Presheaf.isSheaf_iff_multifork]
  intro x R
  exact ⟨RanIsSheafOfIsCocontinuous.isLimitMultifork H.property
    (F.op.pointwiseRightKanExtensionIsPointwiseRightKanExtension H.obj) R⟩

section RightExtensionSpecification

variable (F : C ⥤ E) (J : GrothendieckTopology C) (K : GrothendieckTopology E)
  [F.IsCocontinuous J K] (D : E → Type u) [∀ x, Category.{u} (D x)]
  (G : ∀ x, D x ⥤ C)
  (hcover : ∀ (x : E) (Y : C) (_ : F.obj Y ⟶ x),
    Sieve.coverByImage (G x) Y ∈ J Y) (H : Sheaf J AddCommGrpCat.{u})

/-- Evaluation at the identity arrow is the counit of the constructed
right extension. -/
def abelianSheafRightExtensionCounit :
    F.op ⋙ (abelianSheafRightExtensionObj F J K D G hcover H).obj ⟶ H.obj := by
  letI : F.op.HasPointwiseRightKanExtension H.obj := fun x =>
    abelianHasPointwiseRightKanExtensionAt F (G x.unop) J x.unop H (hcover x.unop)
  exact F.op.pointwiseRightKanExtensionCounit H.obj

/-- The constructed object and its specified counit have the pointwise
right Kan extension universal property. -/
def abelianSheafRightExtensionIsPointwiseRightKanExtension :
    (Functor.RightExtension.mk _
      (abelianSheafRightExtensionCounit F J K D G hcover H)).IsPointwiseRightKanExtension := by
  letI : F.op.HasPointwiseRightKanExtension H.obj := fun x =>
    abelianHasPointwiseRightKanExtensionAt F (G x.unop) J x.unop H (hcover x.unop)
  exact F.op.pointwiseRightKanExtensionIsPointwiseRightKanExtension H.obj

end RightExtensionSpecification

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## Set-valued lowering

This is the set-valued counterpart of the additive lowering above. It requires
proved section bounds; no small carrier is selected from an admitted bound.
-/
@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v w
namespace AlgebraicGeometry.GroupoidsOver.Sheafification.Types
variable {C : Type v} [Category.{w} C]

/-- Transport restrictions along the equivalences of proved-small sets. -/
def shrink (F : C ⥤ Type (u + 1)) [∀ V, Small.{u} (F.obj V)] : C ⥤ Type u where
  obj V := Shrink.{u} (F.obj V)
  map {V W} f := ↾fun x => (equivShrink (F.obj W))
    (F.map f ((equivShrink (F.obj V)).symm x))
  map_id V := by ext x; simp
  map_comp f g := by ext x; simp

/-- Lifting recovers the original presheaf by the specified equivalences. -/
def shrinkIso (F : C ⥤ Type (u + 1)) [∀ V, Small.{u} (F.obj V)] :
    shrink F ⋙ uliftFunctor.{u + 1, u} ≅ F :=
  NatIso.ofComponents (fun V =>
    (show ULift.{u + 1} (Shrink.{u} (F.obj V)) ≃ F.obj V from
      Equiv.ulift.trans (equivShrink (F.obj V)).symm).toIso) (by
      intro V W f
      ext x
      exact Equiv.symm_apply_apply _ _)

theorem shrink_isSheaf (J : GrothendieckTopology C)
    (F : Cᵒᵖ ⥤ Type (u + 1)) [∀ V, Small.{u} (F.obj V)]
    (hF : Presheaf.IsSheaf J F) : Presheaf.IsSheaf J (shrink F) := by
  apply Presheaf.isSheaf_of_isSheaf_comp J _ uliftFunctor.{u + 1, u}
  exact (Presheaf.isSheaf_of_iso_iff (shrinkIso F)).mpr hF

variable (J : GrothendieckTopology C) [HasWeakSheafify J (Type (u + 1))]
  (hs : ∀ (P : Cᵒᵖ ⥤ Type u) (V : Cᵒᵖ),
    Small.{u} ((sheafify J (P ⋙ uliftFunctor.{u + 1, u})).obj V))

/-- The unlifted sheafification object is the certified-small upper object;
its carrier, operations and restrictions are transported by explicit equivalences. -/
def lowerSheafificationObj (P : Cᵒᵖ ⥤ (Type u)) : Sheaf J (Type u) := by
  -- Local instance justification (proof-local temporary data): shrink this specific presheaf only with the section-size certificates supplied by the proved bound hs.
  letI := hs P
  exact ⟨shrink (sheafify J (P ⋙ uliftFunctor.{u + 1, u})),
    shrink_isSheaf J _ ((presheafToSheaf J (Type (u + 1))).obj
      (P ⋙ uliftFunctor.{u + 1, u})).property⟩

/-- Lifting the explicit small object recovers the given upper-universe sheafification. -/
def lowerLiftIso (P : Cᵒᵖ ⥤ (Type u)) :
    (sheafCompose J uliftFunctor.{u + 1, u}).obj (lowerSheafificationObj J hs P) ≅
      (presheafToSheaf J (Type (u + 1))).obj (P ⋙ uliftFunctor.{u + 1, u}) := by
  -- Local instance justification (proof-local temporary data): shrink this specific presheaf only with the section-size certificates supplied by the proved bound hs.
  letI := hs P
  exact (fullyFaithfulSheafToPresheaf J (Type (u + 1))).preimageIso (shrinkIso _)

/-- The actual adjunction hom equivalence is transported along the two fully
faithful universe lifts and the proved-small object comparison. -/
def lowerHomEquiv (P : Cᵒᵖ ⥤ (Type u)) (Q : Sheaf J (Type u)) :
    (lowerSheafificationObj J hs P ⟶ Q) ≃ (P ⟶ Q.obj) :=
  ((fullyFaithfulSheafCompose J (Functor.FullyFaithful.ofFullyFaithful
      uliftFunctor.{u + 1, u})).homEquiv.trans
    ((lowerLiftIso J hs P).homCongr (Iso.refl _))).trans
    (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).trans
      ((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv.symm)

set_option backward.isDefEq.respectTransparency false in
theorem lowerHomEquiv_comp (P : Cᵒᵖ ⥤ (Type u))
    (Q Q' : Sheaf J (Type u)) (g : Q ⟶ Q') (f : lowerSheafificationObj J hs P ⟶ Q) :
    lowerHomEquiv J hs P Q' (f ≫ g) = lowerHomEquiv J hs P Q f ≫ g.hom := by
  apply ((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).map_injective
  change
    ((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv
      (((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv.symm _) =
      ((Functor.whiskeringRight Cᵒᵖ _ _).obj uliftFunctor.{u + 1, u}).map
        (lowerHomEquiv J hs P Q f ≫ g.hom)
  rw [Equiv.apply_symm_apply, Functor.map_comp]
  change _ =
    ((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv
      (((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv.symm _) ≫ _
  rw [Equiv.apply_symm_apply]
  change
    (sheafificationAdjunction J (Type (u + 1))).homEquiv _ _
      ((lowerLiftIso J hs P).inv ≫
        (sheafCompose J uliftFunctor.{u + 1, u}).map (f ≫ g) ≫ 𝟙 _) =
    (sheafificationAdjunction J (Type (u + 1))).homEquiv _ _
      ((lowerLiftIso J hs P).inv ≫
        (sheafCompose J uliftFunctor.{u + 1, u}).map f ≫ 𝟙 _) ≫ _
  simp only [Category.comp_id, Functor.map_comp, ← Category.assoc]
  exact (sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_right _ _

/-- Functorial lowering, constructed from the explicit Hom equivalences. -/
def lowerSheafification : (Cᵒᵖ ⥤ (Type u)) ⥤ Sheaf J (Type u) :=
  Adjunction.leftAdjointOfEquiv (G := sheafToPresheaf J (Type u))
    (lowerHomEquiv J hs) (lowerHomEquiv_comp J hs)

/-- The explicit lowered adjunction. -/
def lowerSheafificationAdjunction :
    lowerSheafification J hs ⊣ sheafToPresheaf J (Type u) :=
  Adjunction.adjunctionOfEquivLeft (G := sheafToPresheaf J (Type u))
    (lowerHomEquiv J hs) (lowerHomEquiv_comp J hs)

/-- The canonical unit into the certified-small sheafification. -/
def lowerSheafificationUnit (P : Cᵒᵖ ⥤ (Type u)) :
    P ⟶ (lowerSheafificationObj J hs P).obj :=
  lowerHomEquiv J hs P _ (𝟙 _)

@[simp]
theorem lowerSheafification_obj (P : Cᵒᵖ ⥤ (Type u)) :
    (lowerSheafification J hs).obj P = lowerSheafificationObj J hs P := rfl

@[simp]
theorem lowerSheafification_map {P Q : Cᵒᵖ ⥤ (Type u)} (f : P ⟶ Q) :
    (lowerSheafification J hs).map f =
      (lowerHomEquiv J hs P _).symm (f ≫ lowerSheafificationUnit J hs Q) := rfl

@[simp]
theorem lowerSheafificationAdjunction_unit_app (P : Cᵒᵖ ⥤ (Type u)) :
    (lowerSheafificationAdjunction J hs).unit.app P = lowerSheafificationUnit J hs P := rfl

@[reassoc]
theorem lowerSheafificationUnit_naturality {P Q : Cᵒᵖ ⥤ (Type u)} (f : P ⟶ Q) :
    f ≫ lowerSheafificationUnit J hs Q = lowerSheafificationUnit J hs P ≫
      ((lowerSheafification J hs).map f).hom :=
  (lowerSheafificationAdjunction J hs).unit.naturality f

/-- The Hom equivalence is composition with the specified unit. -/
theorem lowerHomEquiv_eq_unit_comp (P : Cᵒᵖ ⥤ (Type u))
    (Q : Sheaf J (Type u)) (f : lowerSheafificationObj J hs P ⟶ Q) :
    lowerHomEquiv J hs P Q f = lowerSheafificationUnit J hs P ≫ f.hom := by
  simpa only [Category.id_comp, lowerSheafificationUnit] using
    (lowerHomEquiv_comp J hs P (lowerSheafificationObj J hs P) Q f (𝟙 _))

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem lowerSheafificationAdjunction_homEquiv (P : Cᵒᵖ ⥤ (Type u))
    (Q : Sheaf J (Type u)) :
    (lowerSheafificationAdjunction J hs).homEquiv P Q = lowerHomEquiv J hs P Q := by
  apply Equiv.ext
  intro f
  rw [Adjunction.homEquiv_unit, lowerSheafificationAdjunction_unit_app]
  exact (lowerHomEquiv_eq_unit_comp J hs P Q f).symm

set_option backward.isDefEq.respectTransparency false in
/-- Computing the unit after lifting gives the original upper unit. -/
@[reassoc]
theorem lowerSheafificationUnit_lift (P : Cᵒᵖ ⥤ (Type u)) :
    Functor.whiskerRight (lowerSheafificationUnit J hs P)
      uliftFunctor.{u + 1, u} ≫ (lowerLiftIso J hs P).hom.hom =
        toSheafify J (P ⋙ uliftFunctor.{u + 1, u}) := by
  have he : Functor.whiskerRight (lowerSheafificationUnit J hs P)
      uliftFunctor.{u + 1, u} =
      (sheafificationAdjunction J (Type (u + 1))).homEquiv _ _
        ((lowerLiftIso J hs P).inv) := by
    dsimp [lowerSheafificationUnit, lowerHomEquiv]
    simp only [Functor.FullyFaithful.homEquiv_apply, Iso.homCongr_apply,
      Iso.refl_hom, Category.comp_id]
    change ((Functor.FullyFaithful.ofFullyFaithful
      uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv
      (((Functor.FullyFaithful.ofFullyFaithful
        uliftFunctor.{u + 1, u}).whiskeringRight Cᵒᵖ).homEquiv.symm _) = _
    exact Equiv.apply_symm_apply _ _
  rw [he, Adjunction.homEquiv_unit]
  change (_ ≫ (lowerLiftIso J hs P).inv.hom) ≫ (lowerLiftIso J hs P).hom.hom = _
  simp

include hs in
/-- A proved pointwise size bound lowers the sheafification adjunction itself;
the certificate is constructed from the explicit objects and hom equivalences. -/
theorem lowerHasWeakSheafify : HasWeakSheafify J (Type u) :=
  (lowerSheafificationAdjunction J hs).isRightAdjoint

/-- Comparison with any standard selected sheafification uses uniqueness of
left adjoints, rather than an arbitrary comparison isomorphism. -/
def lowerSheafificationIso [HasWeakSheafify J (Type u)] :
    lowerSheafification J hs ≅ presheafToSheaf J (Type u) :=
  (lowerSheafificationAdjunction J hs).leftAdjointUniq
    (sheafificationAdjunction J (Type u))

/-- The comparison identifies the two specified units. -/
@[reassoc]
theorem lowerSheafificationUnit_compare [HasWeakSheafify J (Type u)]
    (P : Cᵒᵖ ⥤ (Type u)) :
    lowerSheafificationUnit J hs P ≫ ((lowerSheafificationIso J hs).hom.app P).hom =
      toSheafify J P :=
  (lowerSheafificationAdjunction J hs).unit_leftAdjointUniq_hom_app
    (sheafificationAdjunction J (Type u)) P

set_option backward.isDefEq.respectTransparency false in
/-- The objectwise lift comparison is natural for the explicit functor action. -/
def lowerSheafificationLiftIso :
    lowerSheafification J hs ⋙ sheafCompose J uliftFunctor.{u + 1, u} ≅
      (Functor.whiskeringRight Cᵒᵖ _ _).obj uliftFunctor.{u + 1, u} ⋙
        presheafToSheaf J (Type (u + 1)) :=
  NatIso.ofComponents (lowerLiftIso J hs) (by
    intro P Q f
    apply (sheafToPresheaf J (Type (u + 1))).map_injective
    apply (cancel_epi (lowerLiftIso J hs P).inv.hom).mp
    apply sheafify_hom_ext J _ _ ((presheafToSheaf J (Type (u + 1))).obj
      (Q ⋙ uliftFunctor.{u + 1, u})).property
    change toSheafify J _ ≫ ((lowerLiftIso J hs P).inv.hom ≫
      Functor.whiskerRight ((lowerSheafification J hs).map f).hom
        uliftFunctor.{u + 1, u} ≫ (lowerLiftIso J hs Q).hom.hom) =
      toSheafify J _ ≫ ((lowerLiftIso J hs P).inv.hom ≫
        (lowerLiftIso J hs P).hom.hom ≫ sheafifyMap J
          (Functor.whiskerRight f uliftFunctor.{u + 1, u}))
    rw [← lowerSheafificationUnit_lift J hs P]
    simp only [Category.assoc, ObjectProperty.isoHom_inv_id_hom_assoc]
    rw [← Category.assoc, ← Functor.whiskerRight_comp,
      ← lowerSheafificationUnit_naturality, Functor.whiskerRight_comp, Category.assoc,
      lowerSheafificationUnit_lift, ← Category.assoc, lowerSheafificationUnit_lift]
    exact toSheafify_naturality J (Functor.whiskerRight f
      uliftFunctor.{u + 1, u}))

open CategoryTheory.Limits in
/-- Finite limits descend through the fully faithful lift of sheaves. -/
theorem lowerSheafification_preservesFiniteLimits [HasSheafify J (Type (u + 1))] :
    PreservesFiniteLimits (lowerSheafification J hs) := by
  haveI := comp_preservesFiniteLimits
    ((Functor.whiskeringRight Cᵒᵖ _ _).obj uliftFunctor.{u + 1, u})
    (presheafToSheaf J (Type (u + 1)))
  haveI : PreservesFiniteLimits (lowerSheafification J hs ⋙
      sheafCompose J uliftFunctor.{u + 1, u}) :=
    preservesFiniteLimits_of_natIso (lowerSheafificationLiftIso J hs).symm
  exact preservesFiniteLimits_of_reflects_of_preserves (lowerSheafification J hs)
    (sheafCompose J uliftFunctor.{u + 1, u})

include hs in
/-- Strong sheafification in the prescribed universe, under the pointwise size bound. -/
theorem lowerHasSheafify [HasSheafify J (Type (u + 1))] :
    HasSheafify J (Type u) := by
  letI := lowerSheafification_preservesFiniteLimits J hs
  exact HasSheafify.mk' J (Type u) (lowerSheafificationAdjunction J hs)

end AlgebraicGeometry.GroupoidsOver.Sheafification.Types
end
