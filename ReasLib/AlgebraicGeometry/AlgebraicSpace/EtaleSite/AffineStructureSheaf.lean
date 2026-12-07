module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine

/-!
# Structure sheaf on the affine étale site

The affine structure sheaf is the restriction of the small étale structure sheaf.
Its sections on an affine chart are the global sections of that chart.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace AffineAtlas

open PullbackFactory

/-- The existing small atlas, with the same objects and arrows, in the affine site. -/
def inclusion {S : Scheme.{u}} {X : AlgebraicSpace S} (U : Over S)
    (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a] :
    SmallAtlas.Site U a ⥤ affineEtaleSite X :=
  (affineEtaleObjects X).lift (SmallAtlas.inclusion U a) (fun i ↦ by
    change IsAffine (SmallAtlas.object U a i).left.left
    change IsAffine (((Scheme.AffineEtale.Spec U.left).obj
      ((equivSmallModel U.left.AffineEtale).inverse.obj i)).left)
    change IsAffine (Scheme.Spec.obj
      ((equivSmallModel U.left.AffineEtale).inverse.obj i).left)
    infer_instance)

@[simp]
theorem inclusion_obj_obj {S : Scheme.{u}} {X : AlgebraicSpace S} (U : Over S)
    (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a] (i : SmallAtlas.Site U a) :
    ((inclusion U a).obj i).obj = SmallAtlas.object U a i := rfl

@[simp]
theorem inclusion_map_hom {S : Scheme.{u}} {X : AlgebraicSpace S} (U : Over S)
    (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a]
    {i j : SmallAtlas.Site U a} (f : i ⟶ j) :
    ((inclusion U a).map f).hom = (SmallAtlas.inclusion U a).map f := rfl

/-- Forgetting affineness gives back the same supplied small atlas functor. -/
theorem inclusion_comp_affineEtaleInclusion {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : Over S) (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a] :
    inclusion U a ⋙ affineEtaleInclusion X = SmallAtlas.inclusion U a := rfl

instance inclusion_full {S : Scheme.{u}} {X : AlgebraicSpace S} (U : Over S)
    (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a] : (inclusion U a).Full := by
  unfold inclusion
  infer_instance

instance inclusion_faithful {S : Scheme.{u}} {X : AlgebraicSpace S} (U : Over S)
    (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a] : (inclusion U a).Faithful := by
  unfold inclusion
  infer_instance

/-- Cover density uses the supplied atlas cover and affine cover lifting. -/
theorem inclusion_coverDense {S : Scheme.{u}} {X : AlgebraicSpace S} (U : Over S)
    (a : ofOver U ⟶ X) [AlgebraicSpace.Etale a]
    (ha : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) a) :
    (inclusion U a).IsCoverDense (affineEtaleTopology X) := by
  letI := SmallAtlas.inclusion_coverDense U a ha
  constructor
  intro V
  apply (affineEtaleTopology X).superset_covering _
    ((affineEtaleInclusion X).cover_lift (affineEtaleTopology X) (smallEtaleTopology X)
      ((SmallAtlas.inclusion U a).is_cover_of_isCoverDense (smallEtaleTopology X) V.obj))
  rintro W f ⟨⟨i, b, c, hbc⟩⟩
  exact ⟨⟨i, ObjectProperty.homMk b, ObjectProperty.homMk c, by
    apply ObjectProperty.hom_ext
    exact hbc⟩⟩

end AffineAtlas

/-- The structure sheaf `𝒪_X` on the affine étale site of an algebraic space, obtained by
restricting the small étale structure sheaf along `affineEtaleInclusion`. -/
def affineStructureSheaf {S : Scheme.{u}} (X : AlgebraicSpace S) :
    Sheaf (affineEtaleTopology X) RingCat.{u} :=
  ((affineEtaleInclusion X).sheafPushforwardContinuous RingCat.{u}
      (affineEtaleTopology X) (smallEtaleTopology X)).obj (structureSheaf X)

/-- On an affine scheme étale over `X`, the affine structure sheaf agrees with `𝒪_X`. -/
theorem affineStructureSheaf_obj_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : affineEtaleSite X) :
    (affineStructureSheaf X).obj.obj (op U) = (structureSheaf X).obj.obj (op U.obj) :=
  rfl

/-- On an affine scheme étale over `X`, the affine structure sheaf has value `Γ(U, 𝒪_U)`. -/
theorem affineStructureSheaf_obj {S : Scheme.{u}} {X : AlgebraicSpace S}
    (U : affineEtaleSite X) :
    (affineStructureSheaf X).obj.obj (op U) = RingCat.of Γ(U.obj.left.left, ⊤) :=
  rfl

/-- Abelian-group-valued sheaf composition exists on the affine étale topology of an algebraic
space. -/
instance affineEtaleTopology_hasSheafCompose {S : Scheme.{u}} (X : AlgebraicSpace S) :
    (affineEtaleTopology X).HasSheafCompose
      (forget₂ RingCat.{u} AddCommGrpCat.{u}) :=
  by infer_instance

/-- Abelian-group-valued weak sheafification exists on the affine étale topology of an algebraic
space. -/
instance affineEtaleTopology_hasWeakSheafify {S : Scheme.{u}} (X : AlgebraicSpace S) :
    HasWeakSheafify (affineEtaleTopology X) AddCommGrpCat.{u} :=
  by
    let U := AtlasInput.scheme X
    let a := AtlasInput.map X
    letI : AlgebraicSpace.Etale a := AtlasInput.etale X
    let G := AffineAtlas.inclusion U a
    letI : G.IsCoverDense (affineEtaleTopology X) :=
      AffineAtlas.inclusion_coverDense U a (AtlasInput.locallySurjective X)
    exact (CategoryTheory.additiveSheafification_of_small_coverDense G
      (affineEtaleTopology X)).1.isRightAdjoint

/-- On the affine étale topology of an algebraic space, sheafification equivalences are the
locally bijective morphisms. -/
instance affineEtaleTopology_wEqualsLocallyBijective {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    (affineEtaleTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  by
    let U := AtlasInput.scheme X
    let a := AtlasInput.map X
    letI : AlgebraicSpace.Etale a := AtlasInput.etale X
    let G := AffineAtlas.inclusion U a
    letI : G.IsCoverDense (affineEtaleTopology X) :=
      AffineAtlas.inclusion_coverDense U a (AtlasInput.locallySurjective X)
    exact (CategoryTheory.additiveSheafification_of_small_coverDense G
      (affineEtaleTopology X)).2

/-- Abelian-group-valued sheaf composition exists on every slice of the affine étale topology of
an algebraic space. -/
instance affineEtaleTopology_over_hasSheafCompose {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    ∀ U : affineEtaleSite X,
      ((affineEtaleTopology X).over U).HasSheafCompose
        (forget₂ RingCat.{u} AddCommGrpCat.{u}) :=
  fun _ ↦ by infer_instance

/-- Abelian-group-valued weak sheafification exists on every slice of the affine étale topology of
an algebraic space. -/
instance affineEtaleTopology_over_hasWeakSheafify {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    ∀ U : affineEtaleSite X,
      HasWeakSheafify ((affineEtaleTopology X).over U) AddCommGrpCat.{u} :=
  fun V ↦ by
    let U := AtlasInput.scheme X
    let a := AtlasInput.map X
    letI : AlgebraicSpace.Etale a := AtlasInput.etale X
    let G := AffineAtlas.inclusion U a
    letI : G.IsCoverDense (affineEtaleTopology X) :=
      AffineAtlas.inclusion_coverDense U a (AtlasInput.locallySurjective X)
    let H := CostructuredArrow.toOver G V
    let K := (affineEtaleTopology X).over V
    letI : H.IsCoverDense K :=
      CategoryTheory.Functor.IsCoverDense.toOver_slice G (affineEtaleTopology X) V
    exact (CategoryTheory.additiveSheafification_of_small_coverDense H K).1.isRightAdjoint

/-- On every slice of the affine étale topology of an algebraic space, sheafification equivalences
are the locally bijective morphisms. -/
instance affineEtaleTopology_over_wEqualsLocallyBijective {S : Scheme.{u}}
    (X : AlgebraicSpace S) :
    ∀ U : affineEtaleSite X,
      ((affineEtaleTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  fun V ↦ by
    let U := AtlasInput.scheme X
    let a := AtlasInput.map X
    letI : AlgebraicSpace.Etale a := AtlasInput.etale X
    let G := AffineAtlas.inclusion U a
    letI : G.IsCoverDense (affineEtaleTopology X) :=
      AffineAtlas.inclusion_coverDense U a (AtlasInput.locallySurjective X)
    let H := CostructuredArrow.toOver G V
    let K := (affineEtaleTopology X).over V
    letI : H.IsCoverDense K :=
      CategoryTheory.Functor.IsCoverDense.toOver_slice G (affineEtaleTopology X) V
    exact (CategoryTheory.additiveSheafification_of_small_coverDense H K).2

/-- Left exact additive sheafification on the actual affine slices. -/
instance affineEtaleTopology_over_hasSheafify_addCommGrp {S : Scheme.{u}}
    (X : AlgebraicSpace S) (V : affineEtaleSite X) :
    HasSheafify ((affineEtaleTopology X).over V) AddCommGrpCat.{u} := by
  let U := AtlasInput.scheme X
  let a := AtlasInput.map X
  letI : AlgebraicSpace.Etale a := AtlasInput.etale X
  let G := AffineAtlas.inclusion U a
  letI : G.IsCoverDense (affineEtaleTopology X) :=
    AffineAtlas.inclusion_coverDense U a (AtlasInput.locallySurjective X)
  let H := CostructuredArrow.toOver G V
  let K := (affineEtaleTopology X).over V
  letI : H.IsCoverDense K :=
    CategoryTheory.Functor.IsCoverDense.toOver_slice G (affineEtaleTopology X) V
  exact (CategoryTheory.additiveSheafification_of_small_coverDense H K).1

end AlgebraicGeometry.AlgebraicSpace
