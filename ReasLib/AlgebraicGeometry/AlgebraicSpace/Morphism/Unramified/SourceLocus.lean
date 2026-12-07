module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Unramified.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyOfFiniteType.Cancellation
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Unramified source loci and arbitrary base change

The points where a morphism of algebraic spaces is unramified form a canonical
open subspace. For locally finite-type morphisms, this locus commutes with
arbitrary base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Unramified

/-- The set of points at which `f` is unramified is open in `Points X`. -/
theorem isOpen_unramifiedAt {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : IsOpen (setOf (UnramifiedAt f)) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨U, i, hi, hx, hf⟩
  let W : OpenSubspace X := ⟨U, i, hi⟩
  exact ⟨W.pointsSet, fun y hy ↦ ⟨U, i, hi, hy, hf⟩,
    W.isOpen_pointsSet, hx⟩

/-- The open subspace of the source consisting of the points where the morphism
is unramified. -/
abbrev sourceLocus {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    OpenSubspace X :=
  let W : Opens (Points X) := ⟨{x | UnramifiedAt f x}, isOpen_unramifiedAt f⟩
  { X := OpenSubspace.Construction.space X W
    ι := OpenSubspace.Construction.ι X W
    isOpenImmersion := OpenSubspace.Construction.inclusion_isOpenImmersion X W }

/-- The restriction of `f` to its unramified source locus is unramified. -/
instance sourceLocus_unramified {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Unramified ((sourceLocus f).ι ≫ f) := by
  let W := sourceLocus f
  letI : IsOpenImmersion W.ι := W.isOpenImmersion
  apply (unramified_tfae.{u, u} (W.ι ≫ f)).out 1 0 |>.mp
  intro x
  have hx : UnramifiedAt f (Points.map W.ι x) := by
    have hmem : Points.map W.ι x ∈ W.pointsSet := ⟨x, rfl⟩
    rwa [show W.pointsSet = {y | UnramifiedAt f y} from
      OpenSubspace.fromOpens_pointsSet
        (⟨{y | UnramifiedAt f y}, isOpen_unramifiedAt f⟩ : Opens (Points X))] at hmem
  obtain ⟨U, i, hi, hx, hf⟩ := hx
  let V : OpenSubspace X := ⟨U, i, hi⟩
  letI : IsOpenImmersion V.ι := hi
  let T := V.inverseImage W.ι
  have hpb : IsPullback T.ι (restrictTo W.ι V) W.ι V.ι :=
    openInverseImage_isPullback W.ι V.ι
  letI : IsOpenImmersion (restrictTo W.ι V) :=
    IsOpenImmersion.of_isPullback hpb.flip
  letI : Unramified (V.ι ≫ f) := hf
  have hcomp : Unramified (T.ι ≫ (W.ι ≫ f)) := by
    rw [← Category.assoc, hpb.w, Category.assoc]
    exact unramified_comp (restrictTo W.ι V) (V.ι ≫ f)
  refine ⟨T.X, T.ι, T.isOpenImmersion, ?_, hcomp⟩
  change x ∈ T.pointsSet
  rw [OpenSubspace.inverseImage_pointsSet]
  exact hx

/-- The points of the unramified source locus of `f` are exactly the points at
which `f` is unramified. -/
theorem sourceLocus_pointsSet_eq {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) :
    (sourceLocus f).pointsSet = {x | UnramifiedAt f x} :=
  OpenSubspace.fromOpens_pointsSet
    (⟨{x | UnramifiedAt f x}, isOpen_unramifiedAt f⟩ : Opens (Points X))

/-- A point of `X` lies in the unramified source locus of `f` if and only if `f`
is unramified at that point. -/
theorem mem_sourceLocus {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (x : Points X) :
    x ∈ (sourceLocus f).pointsSet ↔ UnramifiedAt f x :=
  by rw [sourceLocus_pointsSet_eq]; rfl

/-- Any open immersion along which `f` is unramified factors through the
unramified source locus on points. -/
theorem sourceLocus_maximal {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) {U : AlgebraicSpace S} (i : U ⟶ X) [IsOpenImmersion i]
    (hf : Unramified (i ≫ f)) :
    Set.range (Points.map i) ⊆ (sourceLocus f).pointsSet := by
  intro x hx
  rw [mem_sourceLocus]
  rcases hx with ⟨u, rfl⟩
  exact ⟨U, i, inferInstance, ⟨u, rfl⟩, hf⟩

/-- The base change of `f : X ⟶ Y` over `Z` along `g : Z' ⟶ Z`, as the
comparison `X ×_Z Z' ⟶ Y ×_Z Z'`. -/
def overBaseChange {S : Scheme.{u}} {X Y Z Z' : AlgebraicSpace S}
    (f : X ⟶ Y) (q : Y ⟶ Z) (g : Z' ⟶ Z) :
    pullback (f ≫ q) g ⟶ pullback q g :=
  pullback.map (f ≫ q) g q g f (𝟙 Z') (𝟙 Z)
    (Category.comp_id (f ≫ q)) (by simp only [Category.comp_id, Category.id_comp])

/-- The first projection identity for `overBaseChange`. -/
theorem overBaseChange_fst {S : Scheme.{u}} {X Y Z Z' : AlgebraicSpace S}
    (f : X ⟶ Y) (q : Y ⟶ Z) (g : Z' ⟶ Z) :
    overBaseChange f q g ≫ pullback.fst q g =
      pullback.fst (f ≫ q) g ≫ f := by
  exact pullback.lift_fst _ _ _

/-- The second projection identity for `overBaseChange`. -/
theorem overBaseChange_snd {S : Scheme.{u}} {X Y Z Z' : AlgebraicSpace S}
    (f : X ⟶ Y) (q : Y ⟶ Z) (g : Z' ⟶ Z) :
    overBaseChange f q g ≫ pullback.snd q g =
      pullback.snd (f ≫ q) g := by
  exact pullback.lift_snd _ _ _

/-- In a cartesian square of algebraic spaces, pointwise unramifiedness is
preserved and reflected when the original morphism is locally of finite type. -/
theorem unramifiedAt_iff_of_isPullback {S : Scheme.{u}}
    {X Y X' Y' : AlgebraicSpace S} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
    (g : Y' ⟶ Y) (hpb : IsPullback g' f' f g) [LocallyOfFiniteType f]
    (x' : Points X') :
    UnramifiedAt f' x' ↔ UnramifiedAt f (Points.map g' x') :=
  sorry

/-- In a cartesian square of algebraic spaces, the unramified source locus of the
base-changed morphism is the preimage of the original unramified source locus. -/
theorem sourceLocus_eq_preimage_of_isPullback {S : Scheme.{u}}
    {X Y X' Y' : AlgebraicSpace S} (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y)
    (g : Y' ⟶ Y) (hpb : IsPullback g' f' f g) [LocallyOfFiniteType f] :
    (sourceLocus f').pointsSet = Points.map g' ⁻¹' (sourceLocus f).pointsSet := by
  apply Set.ext
  intro x'
  rw [mem_sourceLocus, Set.mem_preimage, mem_sourceLocus]
  exact unramifiedAt_iff_of_isPullback g' f' f g hpb x'

/-- The unramified source locus of a canonical pullback projection is the
preimage of the unramified source locus along the other projection. -/
theorem sourceLocus_pullback_snd {S : Scheme.{u}} {X Y Y' : AlgebraicSpace S}
    (f : X ⟶ Y) [LocallyOfFiniteType f] (g : Y' ⟶ Y) :
    (sourceLocus (pullback.snd f g)).pointsSet =
      Points.map (pullback.fst f g) ⁻¹' (sourceLocus f).pointsSet := by
  exact sourceLocus_eq_preimage_of_isPullback
    (pullback.fst f g) (pullback.snd f g) f g (IsPullback.of_hasPullback f g)

end Unramified

/-- For a triangle with locally finite-type composite, the unramified source
locus commutes with arbitrary base change of the base. -/
theorem unramified_sourceLocus_eq_preimage_of_over_baseChange
    {S : Scheme.{u}} {X Y Z Z' : AlgebraicSpace S}
    (f : X ⟶ Y) (q : Y ⟶ Z) (g : Z' ⟶ Z)
    [LocallyOfFiniteType (f ≫ q)] :
    (Unramified.sourceLocus (Unramified.overBaseChange f q g)).pointsSet =
      Points.map (pullback.fst (f ≫ q) g) ⁻¹'
        (Unramified.sourceLocus f).pointsSet := by
  letI : LocallyOfFiniteType f := LocallyOfFiniteType.of_comp f q
  apply Unramified.sourceLocus_eq_preimage_of_isPullback
  apply IsPullback.of_bot _ (Unramified.overBaseChange_fst f q g).symm
    (IsPullback.of_hasPullback q g)
  simpa only [Unramified.overBaseChange_snd] using
    (IsPullback.of_hasPullback (f ≫ q) g)

/-- The unramified source locus is a largest open source subspace on which `f`
is unramified. -/
theorem isLargestSourceOpen_unramified_sourceLocus {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] :
    (Unramified ((Unramified.sourceLocus f).ι ≫ f) ∧
      ∀ U : OpenSubspace X, Unramified (U.ι ≫ f) →
        U.pointsSet ⊆ (Unramified.sourceLocus f).pointsSet) :=
  ⟨inferInstance, fun U hU ↦ by
    letI : IsOpenImmersion U.ι := U.isOpenImmersion
    rw [OpenSubspace.pointsSet_eq]
    exact Unramified.sourceLocus_maximal f (i := U.ι) hU⟩

/-- A locally finite-type morphism of algebraic spaces has a largest open source
subspace on which its restriction is unramified. -/
theorem exists_isLargestSourceOpen_unramified {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f] :
    ∃ W : OpenSubspace X, (Unramified (W.ι ≫ f) ∧
      ∀ U : OpenSubspace X, Unramified (U.ι ≫ f) →
        U.pointsSet ⊆ W.pointsSet) :=
  ⟨Unramified.sourceLocus f, inferInstance, fun U hU ↦ by
    letI : IsOpenImmersion U.ι := U.isOpenImmersion
    rw [OpenSubspace.pointsSet_eq]
    exact Unramified.sourceLocus_maximal f (i := U.ι) hU⟩

/-- The largest open source subspace on which `f` is unramified is stable under
arbitrary base change. -/
theorem isLargestSourceOpen_unramified_pullback {S : Scheme.{u}}
    {X Y Y' : AlgebraicSpace S} (f : X ⟶ Y) (g : Y' ⟶ Y)
    [LocallyOfFiniteType f] (W : OpenSubspace X)
    (hW : (Unramified (W.ι ≫ f) ∧
      ∀ U : OpenSubspace X, Unramified (U.ι ≫ f) →
        U.pointsSet ⊆ W.pointsSet)) :
    (Unramified ((W.inverseImage (pullback.fst f g)).ι ≫ (pullback.snd f g)) ∧
      ∀ U : OpenSubspace (pullback f g), Unramified (U.ι ≫ (pullback.snd f g)) →
        U.pointsSet ⊆ (W.inverseImage (pullback.fst f g)).pointsSet) := by
  letI : IsOpenImmersion W.ι := W.isOpenImmersion
  have hinv : IsPullback (W.inverseImage (pullback.fst f g)).ι
      (restrictTo (pullback.fst f g) W) (pullback.fst f g) W.ι :=
    openInverseImage_isPullback (pullback.fst f g) W.ι
  have hpb := hinv.paste_horiz (IsPullback.of_hasPullback f g).flip
  refine ⟨Unramified.of_isPullback hpb.flip hW.1, ?_⟩
  intro U hU
  have hsets : W.pointsSet = (Unramified.sourceLocus f).pointsSet := by
    apply Set.Subset.antisymm
    · rw [OpenSubspace.pointsSet_eq]
      exact Unramified.sourceLocus_maximal f W.ι hW.1
    · exact hW.2 (Unramified.sourceLocus f) inferInstance
  rw [OpenSubspace.inverseImage_pointsSet, hsets,
    ← Unramified.sourceLocus_pullback_snd f g]
  letI : IsOpenImmersion U.ι := U.isOpenImmersion
  rw [OpenSubspace.pointsSet_eq]
  exact Unramified.sourceLocus_maximal (pullback.snd f g) U.ι hU

/-- If `W` is a largest open source subspace on which `f` is unramified, then
the points of `W` are exactly the points at which `f` is unramified. -/
theorem isLargestSourceOpen_unramified_pointsSet {S : Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (W : OpenSubspace X) (hW : (Unramified (W.ι ≫ f) ∧
      ∀ U : OpenSubspace X, Unramified (U.ι ≫ f) →
        U.pointsSet ⊆ W.pointsSet)) :
    W.pointsSet = {x | UnramifiedAt f x} := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases (OpenSubspace.mem_pointsSet W).mp hx with ⟨y, hy⟩
    exact ⟨W.X, W.ι, W.isOpenImmersion, ⟨y, hy⟩, hW.1⟩
  · intro x hx
    apply hW.2 (Unramified.sourceLocus f) inferInstance
    exact (Unramified.mem_sourceLocus f x).mpr hx

end AlgebraicGeometry.AlgebraicSpace
