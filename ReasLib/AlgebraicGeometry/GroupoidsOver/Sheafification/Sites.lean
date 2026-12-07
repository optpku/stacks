module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Sheafification.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import ReasLib.CategoryTheory.Sites.Over.Continuity

/-!
# Fppf and étale sheafification for categories fibred in groupoids

The finite-type affine charts form a small local basis containing the identity
object. Both topology comparisons and the resulting original-universe
sheafification certificates are proved, without additional size assumptions.
-/

/-! ## FiniteTypeAffineCharts -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MorphismProperty
universe u

namespace AlgebraicGeometry.GroupoidsOver.Sheafification

/-- A section is determined by the set of all its representatives on a fixed
small family of test objects. Only the images of pulled-back target covers
must cover; no sheaf-gluing assertion on the test category is needed. -/
theorem sectionSmall_of_representatives
    {D : Type u} [Category.{u} D] {C : Type (u + 1)} [Category.{u} C]
    (F : D ⥤ C) (K : GrothendieckTopology C) (d : D)
    (hcover : ∀ (R : Sieve (F.obj d)), R ∈ K (F.obj d) →
      (R.functorPullback F).functorPushforward F ∈ K (F.obj d))
    (P : Cᵒᵖ ⥤ Type u) (H : Sheaf K (Type (u + 1)))
    (η : P ⋙ uliftFunctor.{u + 1, u} ⟶ H.obj)
    [Presheaf.IsLocallySurjective K η] : Small.{u} (H.obj.obj (.op (F.obj d))) := by
  let encode (s : H.obj.obj (.op (F.obj d))) :
      Set (Σ b : D, (b ⟶ d) × P.obj (.op (F.obj b))) :=
    {k | η.app _ (ULift.up k.2.2) = H.obj.map (F.map k.2.1).op s}
  apply small_of_injective (f := encode)
  intro s t hst
  apply (H.property.isSheafFor _
    (hcover (Presheaf.imageSieve η s) (Presheaf.imageSieve_mem K η s))).isSeparatedFor.ext
  rintro Y f ⟨b, g, k, hg, rfl⟩
  obtain ⟨p, hp⟩ := hg
  have ht : η.app _ (ULift.up p.down) = H.obj.map (F.map g).op t :=
    (Set.ext_iff.mp hst ⟨b, g, p.down⟩).mp hp
  simpa using congrArg (H.obj.map k.op) (hp.symm.trans ht)

/-- The representative-set bound applied to the underlying sheaf of an
upper-universe additive sheafification. -/
theorem sectionSmall_of_image_pullback_cover
    {D : Type u} [Category.{u} D] {C : Type (u + 1)} [Category.{u} C]
    (F : D ⥤ C) (K : GrothendieckTopology C) (d : D)
    (hcover : ∀ (R : Sieve (F.obj d)), R ∈ K (F.obj d) →
      (R.functorPullback F).functorPushforward F ∈ K (F.obj d))
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Small.{u} ((sheafify K (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj
      (.op (F.obj d))) := by
  letI (V : C) : Limits.PreservesColimitsOfShape (K.Cover V)ᵒᵖ
      (forget AddCommGrpCat.{u + 1}) := inferInstance
  letI : K.PreservesSheafification (forget AddCommGrpCat.{u + 1}) :=
    GrothendieckTopology.instPreservesSheafification K (forget AddCommGrpCat.{u + 1})
  let A := P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}
  letI : Presheaf.IsLocallySurjective K (toSheafify K A) :=
    Presheaf.isLocallySurjective_toSheafify' K A
  let H := (sheafCompose K (forget AddCommGrpCat.{u + 1})).obj
    ((presheafToSheaf K AddCommGrpCat.{u + 1}).obj A)
  let η := Functor.whiskerRight (toSheafify K A) (forget AddCommGrpCat.{u + 1})
  exact @sectionSmall_of_representatives D _ C _ F K d hcover
    (P ⋙ forget AddCommGrpCat.{u}) H η
    ((Presheaf.isLocallySurjective_iff_whisker_forget K (toSheafify K A)).mp inferInstance)

/-- The image-of-pulled-back-cover criterion passes to an actual slice,
including a specified arrow from the distinguished image to its target. -/
theorem image_pullback_cover_over
    {D : Type u} [Category.{u} D] {C : Type (u + 1)} [Category.{u} C]
    (F : D ⥤ C) (K : GrothendieckTopology C)
    (hcover : ∀ d (R : Sieve (F.obj d)), R ∈ K (F.obj d) →
      (R.functorPullback F).functorPushforward F ∈ K (F.obj d))
    (d : D) {y : C} (f : F.obj d ⟶ y) (z : Over d)
    (R : Sieve ((Over.post F ⋙ Over.map f).obj z))
    (hR : R ∈ K.over y _) :
    (R.functorPullback (Over.post F ⋙ Over.map f)).functorPushforward
      (Over.post F ⋙ Over.map f) ∈ K.over y _ := by
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  have he : Sieve.overEquiv z (R.functorPullback (Over.post F ⋙ Over.map f)) =
      (Sieve.overEquiv _ R).functorPullback F := by
    rw [Sieve.functorPullback_comp, Sieve.overEquiv_functorPullback_post,
      Sieve.overEquiv_functorPullback_map]
    rfl
  change ((R.functorPullback (Over.post F ⋙ Over.map f)).functorPushforward
    (Over.post F ⋙ Over.map f)).functorPushforward (Over.forget y) ∈ K _
  rw [← Sieve.functorPushforward_comp]
  change (R.functorPullback (Over.post F ⋙ Over.map f)).functorPushforward
    (Over.forget d ⋙ F) ∈ K _
  rw [Sieve.functorPushforward_comp]
  change (Sieve.overEquiv z (R.functorPullback (Over.post F ⋙ Over.map f))).functorPushforward
    F ∈ K _
  rw [he]
  exact hcover z.left _ hR

abbrev fppfProperty : MorphismProperty Scheme.{u} :=
  @Flat ⊓ @LocallyOfFinitePresentation

instance : fppfProperty.{u}.IsMultiplicative where
  id_mem X := ⟨inferInstance, inferInstance⟩
  comp_mem f g hf hg := by
    -- Local instance justification (proof-local temporary data): use the given morphism-property hypothesis to derive its finite-type or composite property.
    letI := hf.1
    -- Local instance justification (proof-local temporary data): use the given morphism-property hypothesis to derive its finite-type or composite property.
    letI := hf.2
    -- Local instance justification (proof-local temporary data): use the given morphism-property hypothesis to derive its finite-type or composite property.
    letI := hg.1
    -- Local instance justification (proof-local temporary data): use the given morphism-property hypothesis to derive its finite-type or composite property.
    letI := hg.2
    exact ⟨inferInstance, inferInstance⟩

/-- The actual affine schemes locally of finite type over a fixed scheme. -/
abbrev AffineFiniteType (S : Scheme.{u}) :=
  MorphismProperty.CostructuredArrow @LocallyOfFiniteType.{u} ⊤ Scheme.Spec.{u} S

/-- Finite-type algebra presentations give a genuine small model for this local site. -/
instance (S : Scheme.{u}) : EssentiallySmall.{u} (AffineFiniteType S) :=
  essentiallySmall_costructuredArrow_Spec _ le_rfl


end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## RelativeFppfBasis -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MorphismProperty CategoryTheory.Limits
universe u

namespace AlgebraicGeometry.GroupoidsOver.Sheafification

instance : MorphismProperty.HasOfPostcompProperty @LocallyOfFiniteType.{u} @LocallyOfFiniteType.{u} where
  of_postcomp f g hg hfg := by
    -- Local instance justification (proof-local temporary data): use the given morphism-property hypothesis to derive its finite-type or composite property.
    letI := hfg
    exact locallyOfFiniteType_of_comp f g

/-- Locally finite-type test schemes over a fixed object, with the fppf topology. -/
abbrev RelativeFiniteType (S : Scheme.{u}) := MorphismProperty.Over @LocallyOfFiniteType.{u} ⊤ S

def relativeInclusion (S : Scheme.{u}) : RelativeFiniteType S ⥤ Over S :=
  MorphismProperty.Over.forget @LocallyOfFiniteType ⊤ S

abbrev relativeTopology (S : Scheme.{u}) : GrothendieckTopology (RelativeFiniteType S) :=
  (relativeInclusion S).restrictedTopology (Scheme.fppfTopology.over S)

instance (S : Scheme.{u}) : (relativeInclusion S).Full :=
  inferInstanceAs (MorphismProperty.Over.forget @LocallyOfFiniteType ⊤ S).Full
instance (S : Scheme.{u}) : (relativeInclusion S).Faithful :=
  inferInstanceAs (MorphismProperty.Over.forget @LocallyOfFiniteType ⊤ S).Faithful

/-- Fppf covers of a finite-type test object remain finite-type over its base. -/
instance (S : Scheme.{u}) : (relativeInclusion S).LocallyCoverDense (Scheme.fppfTopology.over S) :=
  Scheme.locallyCoverDense_of_le S (by
    intro U V f hf
    -- Local instance justification (proof-local temporary data): use the given morphism-property hypothesis to derive its finite-type or composite property.
    letI := hf.2
    infer_instance)

/-- The inclusion retains the same covering sieves, so it is cocontinuous. -/
instance (S : Scheme.{u}) : (relativeInclusion S).IsCocontinuous
    (relativeTopology S) (Scheme.fppfTopology.over S) := by
  dsimp only [relativeTopology]
  infer_instance

/-- The finite-type inclusion preserves finite limits and covering sieves. -/
instance (S : Scheme.{u}) : (relativeInclusion S).IsContinuous
    (relativeTopology S) (Scheme.fppfTopology.over S) := by
  -- Local instance justification (defeq pin): expose this inclusion as the standard finite-type forgetful functor for finite-limit inference.
  letI : PreservesFiniteLimits (relativeInclusion S) := by
    dsimp only [relativeInclusion]
    infer_instance
  -- Local instance justification (proof-local temporary data): use the finite limits just constructed to certify this exact inclusion as flat.
  letI := flat_of_preservesFiniteLimits (relativeInclusion S)
  apply Functor.isContinuous_iff_coverPreserving.mpr
  exact (relativeInclusion S).coverPreserving_restrictedTopology _

def affineFiniteInclusion (S : Scheme.{u}) : AffineFiniteType S ⥤ RelativeFiniteType S :=
  MorphismProperty.CostructuredArrow.toOver _ _ _

instance (S : Scheme.{u}) : (affineFiniteInclusion S).Full :=
  inferInstanceAs (MorphismProperty.CostructuredArrow.toOver _ _ _).Full
instance (S : Scheme.{u}) : (affineFiniteInclusion S).Faithful :=
  inferInstanceAs (MorphismProperty.CostructuredArrow.toOver _ _ _).Faithful

set_option backward.isDefEq.respectTransparency false in
/-- Affine open charts are fppf covers inside the finite-type relative site. -/
instance (S : Scheme.{u}) : (affineFiniteInclusion S).IsCoverDense (relativeTopology S) where
  is_cover U := by
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    apply (Scheme.mem_overGrothendieckTopology fppfProperty _ _).mpr
    let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage fppfProperty) U.left :=
      U.left.affineCover.changeProp (fun f => ⟨inferInstance, inferInstance⟩)
    -- Local instance justification (defeq pin): equip each affine chart with its literal composite structure morphism to S.
    letI (i : 𝒰.I₀) : (𝒰.X i).Over S := ⟨𝒰.f i ≫ U.hom⟩
    let hOver : 𝒰.Over S := { over := fun i => inferInstance, isOver_map := fun i => ⟨rfl⟩ }
    refine ⟨𝒰, hOver, ?_⟩
    rintro V f ⟨i⟩
    -- Local instance justification (proof-local temporary data): these are the actual structure and cover arrows, with properties supplied by the chosen chart.
    letI : LocallyOfFiniteType U.hom := U.prop
    -- Local instance justification (proof-local temporary data): these are the actual structure and cover arrows, with properties supplied by the chosen chart.
    letI : LocallyOfFinitePresentation (𝒰.f i) := (𝒰.map_prop i).2
    let A : AffineFiniteType S := Scheme.affineOverMk (𝒰.f i ≫ U.hom) inferInstance
    let g : (affineFiniteInclusion S).obj A ⟶ U :=
      MorphismProperty.Over.homMk (𝒰.f i) rfl trivial
    refine ⟨(affineFiniteInclusion S).obj A, g, 𝟙 _, ?_, ?_⟩
    · exact ⟨⟨A, 𝟙 _, g, Category.id_comp g⟩⟩
    · ext
      exact (Category.id_comp _).symm

def smallAffineFiniteInclusion (S : Scheme.{u}) :
    SmallModel.{u} (AffineFiniteType S) ⥤ RelativeFiniteType S :=
  (equivSmallModel (AffineFiniteType S)).inverse ⋙ affineFiniteInclusion S

instance (S : Scheme.{u}) : (smallAffineFiniteInclusion S).IsCoverDense (relativeTopology S) :=
  coverDense_precomp_equivalence (equivSmallModel (AffineFiniteType S)).symm
    (affineFiniteInclusion S) (relativeTopology S)

def relativeIdentity (S : Scheme.{u}) : RelativeFiniteType S :=
  ⟨Over.mk (𝟙 S), (inferInstance : LocallyOfFiniteType (𝟙 S))⟩

abbrev RelativeBasis (S : Scheme.{u}) :=
  PointedBasis (smallAffineFiniteInclusion S) (relativeIdentity S)

def relativeBasisInclusion (S : Scheme.{u}) : RelativeBasis S ⥤ RelativeFiniteType S :=
  pointedInclusion (smallAffineFiniteInclusion S) (relativeIdentity S)

instance (S : Scheme.{u}) : (relativeBasisInclusion S).Full := (fullyFaithfulInducedFunctor _).full
instance (S : Scheme.{u}) : (relativeBasisInclusion S).Faithful := (fullyFaithfulInducedFunctor _).faithful
instance (S : Scheme.{u}) : (relativeBasisInclusion S).IsCoverDense (relativeTopology S) :=
  pointedCoverDense _ _ _

def relativeBasisTopology (S : Scheme.{u}) :=
  (relativeBasisInclusion S).inducedTopology (relativeTopology S)

instance (S : Scheme.{u}) : (relativeBasisInclusion S).IsDenseSubsite
    (relativeBasisTopology S) (relativeTopology S) := by
  dsimp only [relativeBasisTopology]
  infer_instance

/-- A u-small local site whose inclusion reaches the identity object of `Over S`
literally, so the local size theorem applies at that exact object. -/
def smallLocalToOver (S : Scheme.{u}) : RelativeBasis S ⥤ Over S :=
  relativeBasisInclusion S ⋙ relativeInclusion S

instance (S : Scheme.{u}) : (smallLocalToOver S).IsContinuous
    (relativeBasisTopology S) (Scheme.fppfTopology.over S) :=
  Functor.isContinuous_comp _ _ _ (relativeTopology S) _

instance (S : Scheme.{u}) : (smallLocalToOver S).IsCocontinuous
    (relativeBasisTopology S) (Scheme.fppfTopology.over S) := by
  dsimp only [smallLocalToOver]
  exact isCocontinuous_comp (relativeBasisInclusion S) (relativeInclusion S)
    (relativeBasisTopology S) (relativeTopology S)

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## RelativeEtaleBasis -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MorphismProperty CategoryTheory.Limits
universe u

namespace AlgebraicGeometry.GroupoidsOver.Sheafification.Etale

instance : MorphismProperty.HasOfPostcompProperty @LocallyOfFiniteType.{u} @LocallyOfFiniteType.{u} where
  of_postcomp f g hg hfg := by
    -- Local instance justification (proof-local temporary data): use the given morphism-property hypothesis to derive its finite-type or composite property.
    letI := hfg
    exact locallyOfFiniteType_of_comp f g

/-- Locally finite-type test schemes over a fixed object, with the étale topology. -/
abbrev RelativeFiniteType (S : Scheme.{u}) := MorphismProperty.Over @LocallyOfFiniteType.{u} ⊤ S

def relativeInclusion (S : Scheme.{u}) : RelativeFiniteType S ⥤ Over S :=
  MorphismProperty.Over.forget @LocallyOfFiniteType ⊤ S

abbrev relativeTopology (S : Scheme.{u}) : GrothendieckTopology (RelativeFiniteType S) :=
  (relativeInclusion S).restrictedTopology (Scheme.etaleTopology.over S)

instance (S : Scheme.{u}) : (relativeInclusion S).Full :=
  inferInstanceAs (MorphismProperty.Over.forget @LocallyOfFiniteType ⊤ S).Full
instance (S : Scheme.{u}) : (relativeInclusion S).Faithful :=
  inferInstanceAs (MorphismProperty.Over.forget @LocallyOfFiniteType ⊤ S).Faithful

/-- Étale covers of a finite-type test object remain finite-type over its base. -/
instance (S : Scheme.{u}) : (relativeInclusion S).LocallyCoverDense (Scheme.etaleTopology.over S) :=
  Scheme.locallyCoverDense_of_le S (by
    intro U V f hf
    -- Local instance justification (proof-local temporary data): use the given morphism-property hypothesis to derive its finite-type or composite property.
    letI := hf
    infer_instance)

/-- The inclusion retains the same covering sieves, so it is cocontinuous. -/
instance (S : Scheme.{u}) : (relativeInclusion S).IsCocontinuous
    (relativeTopology S) (Scheme.etaleTopology.over S) := by
  dsimp only [relativeTopology]
  infer_instance

/-- The finite-type inclusion preserves finite limits and covering sieves. -/
instance (S : Scheme.{u}) : (relativeInclusion S).IsContinuous
    (relativeTopology S) (Scheme.etaleTopology.over S) := by
  -- Local instance justification (defeq pin): expose this inclusion as the standard finite-type forgetful functor for finite-limit inference.
  letI : PreservesFiniteLimits (relativeInclusion S) := by
    dsimp only [relativeInclusion]
    infer_instance
  -- Local instance justification (proof-local temporary data): use the finite limits just constructed to certify this exact inclusion as flat.
  letI := flat_of_preservesFiniteLimits (relativeInclusion S)
  apply Functor.isContinuous_iff_coverPreserving.mpr
  exact (relativeInclusion S).coverPreserving_restrictedTopology _

def affineFiniteInclusion (S : Scheme.{u}) : AffineFiniteType S ⥤ RelativeFiniteType S :=
  MorphismProperty.CostructuredArrow.toOver _ _ _

instance (S : Scheme.{u}) : (affineFiniteInclusion S).Full :=
  inferInstanceAs (MorphismProperty.CostructuredArrow.toOver _ _ _).Full
instance (S : Scheme.{u}) : (affineFiniteInclusion S).Faithful :=
  inferInstanceAs (MorphismProperty.CostructuredArrow.toOver _ _ _).Faithful

set_option backward.isDefEq.respectTransparency false in
/-- Affine open charts are étale covers inside the finite-type relative site. -/
instance (S : Scheme.{u}) : (affineFiniteInclusion S).IsCoverDense (relativeTopology S) where
  is_cover U := by
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    apply (Scheme.mem_overGrothendieckTopology (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) _ _).mpr
    let 𝒰 : Scheme.Cover.{u} (Scheme.precoverage (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})) U.left :=
      U.left.affineCover.changeProp (fun f => inferInstance)
    -- Local instance justification (defeq pin): equip each affine chart with its literal composite structure morphism to S.
    letI (i : 𝒰.I₀) : (𝒰.X i).Over S := ⟨𝒰.f i ≫ U.hom⟩
    let hOver : 𝒰.Over S := { over := fun i => inferInstance, isOver_map := fun i => ⟨rfl⟩ }
    refine ⟨𝒰, hOver, ?_⟩
    rintro V f ⟨i⟩
    -- Local instance justification (proof-local temporary data): these are the actual structure and cover arrows, with properties supplied by the chosen chart.
    letI : LocallyOfFiniteType U.hom := U.prop
    -- Local instance justification (proof-local temporary data): these are the actual structure and cover arrows, with properties supplied by the chosen chart.
    letI : AlgebraicGeometry.Etale (𝒰.f i) := 𝒰.map_prop i
    let A : AffineFiniteType S := Scheme.affineOverMk (𝒰.f i ≫ U.hom) inferInstance
    let g : (affineFiniteInclusion S).obj A ⟶ U :=
      MorphismProperty.Over.homMk (𝒰.f i) rfl trivial
    refine ⟨(affineFiniteInclusion S).obj A, g, 𝟙 _, ?_, ?_⟩
    · exact ⟨⟨A, 𝟙 _, g, Category.id_comp g⟩⟩
    · ext
      exact (Category.id_comp _).symm

def smallAffineFiniteInclusion (S : Scheme.{u}) :
    SmallModel.{u} (AffineFiniteType S) ⥤ RelativeFiniteType S :=
  (equivSmallModel (AffineFiniteType S)).inverse ⋙ affineFiniteInclusion S

instance (S : Scheme.{u}) : (smallAffineFiniteInclusion S).IsCoverDense (relativeTopology S) :=
  coverDense_precomp_equivalence (equivSmallModel (AffineFiniteType S)).symm
    (affineFiniteInclusion S) (relativeTopology S)

def relativeIdentity (S : Scheme.{u}) : RelativeFiniteType S :=
  ⟨Over.mk (𝟙 S), (inferInstance : LocallyOfFiniteType (𝟙 S))⟩

abbrev RelativeBasis (S : Scheme.{u}) :=
  PointedBasis (smallAffineFiniteInclusion S) (relativeIdentity S)

def relativeBasisInclusion (S : Scheme.{u}) : RelativeBasis S ⥤ RelativeFiniteType S :=
  pointedInclusion (smallAffineFiniteInclusion S) (relativeIdentity S)

instance (S : Scheme.{u}) : (relativeBasisInclusion S).Full := (fullyFaithfulInducedFunctor _).full
instance (S : Scheme.{u}) : (relativeBasisInclusion S).Faithful := (fullyFaithfulInducedFunctor _).faithful
instance (S : Scheme.{u}) : (relativeBasisInclusion S).IsCoverDense (relativeTopology S) :=
  pointedCoverDense _ _ _

def relativeBasisTopology (S : Scheme.{u}) :=
  (relativeBasisInclusion S).inducedTopology (relativeTopology S)

instance (S : Scheme.{u}) : (relativeBasisInclusion S).IsDenseSubsite
    (relativeBasisTopology S) (relativeTopology S) := by
  dsimp only [relativeBasisTopology]
  infer_instance

/-- A u-small local site whose inclusion reaches the identity object of `Over S`
literally, so the local size theorem applies at that exact object. -/
def smallLocalToOver (S : Scheme.{u}) : RelativeBasis S ⥤ Over S :=
  relativeBasisInclusion S ⋙ relativeInclusion S

instance (S : Scheme.{u}) : (smallLocalToOver S).IsContinuous
    (relativeBasisTopology S) (Scheme.etaleTopology.over S) :=
  Functor.isContinuous_comp _ _ _ (relativeTopology S) _

instance (S : Scheme.{u}) : (smallLocalToOver S).IsCocontinuous
    (relativeBasisTopology S) (Scheme.etaleTopology.over S) := by
  dsimp only [smallLocalToOver]
  exact isCocontinuous_comp (relativeBasisInclusion S) (relativeInclusion S)
    (relativeBasisTopology S) (relativeTopology S)

end AlgebraicGeometry.GroupoidsOver.Sheafification.Etale

end

/-! ## UpperCertificate -/

@[expose] public section
open AlgebraicGeometry CategoryTheory AlgebraicGeometry.GroupoidsOver
universe u

/-- Mathlib's plus construction provides a proved certificate in the size of
the total category. This does not assert the needed universe-u certificate. -/
theorem AlgebraicGeometry.GroupoidsOver.Sheafification.certifiedUpperFppf {S : Scheme.{u}} (X : GroupoidsOver S) :
    HasSheafify (X.fppfTopology) AddCommGrpCat.{u + 1} := by
  infer_instance

end

/-! ## StackFppfCertificate -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupoidsOver Opposite
universe u
namespace AlgebraicGeometry.GroupoidsOver.Sheafification
variable {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)

-- Local instance justification (instance diamond): pin the proved upper-universe plus-construction certificate instead of the imported admitted witness.
local instance certifiedWeakUpper : HasWeakSheafify (X.fppfTopology) AddCommGrpCat.{u + 1} :=
  (certifiedUpperFppf X).isRightAdjoint

def stackSliceEquiv : Over x ≌ Over (X.p.obj x) := by
  -- Local instance justification (instance diamond): select the proved slice equivalence instead of the imported admitted overPost instance.
  letI := fiberSliceIsEquivalence X.p x
  exact (Over.post X.p).asEquivalence

instance : (stackSliceEquiv X x).functor.IsDenseSubsite
    ((X.fppfTopology).over x) ((Scheme.fppfTopology.over S).over (X.p.obj x)) :=
  fiberSliceDense X.p (Scheme.fppfTopology.over S) x

instance : (stackSliceEquiv X x).inverse.IsDenseSubsite
    ((Scheme.fppfTopology.over S).over (X.p.obj x)) ((X.fppfTopology).over x) := by
  let e := stackSliceEquiv X x
  -- Local instance justification (defeq pin): expose the proved forward dense-subsite instance as the inverse of the symmetric slice equivalence.
  letI : e.symm.inverse.IsDenseSubsite ((X.fppfTopology).over x)
      ((Scheme.fppfTopology.over S).over (X.p.obj x)) :=
    fiberSliceDense X.p (Scheme.fppfTopology.over S) x
  have h := e.symm.eq_inducedTopology_of_isDenseSubsite
    ((Scheme.fppfTopology.over S).over (X.p.obj x)) ((X.fppfTopology).over x)
  rw [h]
  change e.symm.functor.IsDenseSubsite _ (e.symm.inverse.inducedTopology _)
  infer_instance

/-- Scheme-local test objects, transported through the actual slice equivalence,
give a small local site on the total groupoid category. -/
def stackLocalToTotal : RelativeBasis (X.p.obj x).left ⥤ X.total :=
  smallLocalToOver (X.p.obj x).left ⋙
    (X.p.obj x).iteratedSliceBackward ⋙
    (stackSliceEquiv X x).inverse ⋙ Over.forget x

instance : (stackLocalToTotal X x).IsContinuous
    (relativeBasisTopology (X.p.obj x).left) (X.fppfTopology) := by
  -- Local instance justification (defeq pin): specify the intermediate slice topology for this exact composition of continuous site functors.
  letI : ((stackSliceEquiv X x).inverse ⋙ Over.forget x).IsContinuous
      ((Scheme.fppfTopology.over S).over (X.p.obj x)) (X.fppfTopology) :=
    Functor.isContinuous_comp _ _ _ ((X.fppfTopology).over x) _
  -- Local instance justification (defeq pin): specify the intermediate slice topology for this exact composition of continuous site functors.
  letI : ((X.p.obj x).iteratedSliceBackward ⋙
      (stackSliceEquiv X x).inverse ⋙ Over.forget x).IsContinuous
      (Scheme.fppfTopology.over (X.p.obj x).left) (X.fppfTopology) :=
    Functor.isContinuous_comp _ _ _ ((Scheme.fppfTopology.over S).over (X.p.obj x)) _
  exact Functor.isContinuous_comp _ _ _ (Scheme.fppfTopology.over (X.p.obj x).left) _

instance : (stackLocalToTotal X x).IsCocontinuous
    (relativeBasisTopology (X.p.obj x).left) (X.fppfTopology) := by
  -- Local instance justification (defeq pin): specify the intermediate slice topology for this exact composition of cover-lifting functors.
  letI : ((stackSliceEquiv X x).inverse ⋙ Over.forget x).IsCocontinuous
      ((Scheme.fppfTopology.over S).over (X.p.obj x)) (X.fppfTopology) :=
    isCocontinuous_comp _ _ _ ((X.fppfTopology).over x)
  -- Local instance justification (defeq pin): specify the intermediate slice topology for this exact composition of cover-lifting functors.
  letI : ((X.p.obj x).iteratedSliceBackward ⋙
      (stackSliceEquiv X x).inverse ⋙ Over.forget x).IsCocontinuous
      (Scheme.fppfTopology.over (X.p.obj x).left) (X.fppfTopology) :=
    isCocontinuous_comp _ _ _ ((Scheme.fppfTopology.over S).over (X.p.obj x))
  exact isCocontinuous_comp _ _ _ (Scheme.fppfTopology.over (X.p.obj x).left)

/-- The distinguished local chart represents the original total-category object. -/
def stackLocalPointIso :
    (stackLocalToTotal X x).obj (none : RelativeBasis (X.p.obj x).left) ≅ x := by
  let e := stackSliceEquiv X x
  let i : ((X.p.obj x).iteratedSliceBackward).obj (Over.mk (𝟙 (X.p.obj x).left)) ≅
      e.functor.obj (Over.mk (𝟙 x)) :=
    Over.isoMk (Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (X.p.obj x).hom = 𝟙 _ ≫ (X.p.obj x).hom
      rfl)) (by
        change (Over.homMk (𝟙 _) (Category.id_comp _)) ≫ X.p.map (𝟙 x) =
          Over.homMk (𝟙 _) (Category.id_comp _)
        rw [X.p.map_id]
        ext
        simp)
  exact (Over.forget x).mapIso (e.inverse.mapIso i ≪≫ (e.unitIso.app (Over.mk (𝟙 x))).symm)

/-- The upper sheafification has genuinely small sections at every object,
using local finite-type charts and proved topological comparisons. -/
theorem stackUpperSectionsSmall (P : X.totalᵒᵖ ⥤ AddCommGrpCat.{u})
    (V : X.totalᵒᵖ) :
    Small.{u} ((sheafify (X.fppfTopology)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  -- Local instance justification (proof-local temporary data): use the proved size of the distinguished local section before transport to this total object.
  letI := sectionSmall (stackLocalToTotal X V.unop)
    (relativeBasisTopology (X.p.obj V.unop).left) (X.fppfTopology)
    P (none : RelativeBasis (X.p.obj V.unop).left)
  let i := (sheafify (X.fppfTopology)
    (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso (stackLocalPointIso X V.unop).op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso i.hom).1

/-- A proved unlifted sheafification certificate for the actual inherited
fppf site. No smallness, sheafification, or geometric assumption is added. -/
theorem stackHasWeakSheafify : HasWeakSheafify (X.fppfTopology) AddCommGrpCat.{u} := by
  -- Local instance justification (instance diamond): lower the proved plus-construction adjunction instead of the old admitted upper certificate.
  letI := certifiedUpperFppf X
  exact lowerHasWeakSheafify (X.fppfTopology) (stackUpperSectionsSmall X)

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## StackEtaleCertificate -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupoidsOver Opposite
universe u
namespace AlgebraicGeometry.GroupoidsOver.Sheafification.Etale
variable {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)

-- Local instance justification (instance diamond): pin the proved upper-universe plus-construction certificate instead of the imported admitted witness.
local instance certifiedWeakUpper : HasWeakSheafify (X.etaleTopology) AddCommGrpCat.{u + 1} :=
  ((show HasSheafify X.etaleTopology AddCommGrpCat.{u + 1} from inferInstance)).isRightAdjoint

def stackSliceEquiv : Over x ≌ Over (X.p.obj x) := by
  -- Local instance justification (instance diamond): select the proved slice equivalence instead of the imported admitted overPost instance.
  letI := fiberSliceIsEquivalence X.p x
  exact (Over.post X.p).asEquivalence

instance : (stackSliceEquiv X x).functor.IsDenseSubsite
    ((X.etaleTopology).over x) ((Scheme.etaleTopology.over S).over (X.p.obj x)) :=
  fiberSliceDense X.p (Scheme.etaleTopology.over S) x

instance : (stackSliceEquiv X x).inverse.IsDenseSubsite
    ((Scheme.etaleTopology.over S).over (X.p.obj x)) ((X.etaleTopology).over x) := by
  let e := stackSliceEquiv X x
  -- Local instance justification (defeq pin): expose the proved forward dense-subsite instance as the inverse of the symmetric slice equivalence.
  letI : e.symm.inverse.IsDenseSubsite ((X.etaleTopology).over x)
      ((Scheme.etaleTopology.over S).over (X.p.obj x)) :=
    fiberSliceDense X.p (Scheme.etaleTopology.over S) x
  have h := e.symm.eq_inducedTopology_of_isDenseSubsite
    ((Scheme.etaleTopology.over S).over (X.p.obj x)) ((X.etaleTopology).over x)
  rw [h]
  change e.symm.functor.IsDenseSubsite _ (e.symm.inverse.inducedTopology _)
  infer_instance

/-- Scheme-local test objects, transported through the actual slice equivalence,
give a small local site on the total groupoid category. -/
def stackLocalToTotal : RelativeBasis (X.p.obj x).left ⥤ X.total :=
  smallLocalToOver (X.p.obj x).left ⋙
    (X.p.obj x).iteratedSliceBackward ⋙
    (stackSliceEquiv X x).inverse ⋙ Over.forget x

instance : (stackLocalToTotal X x).IsContinuous
    (relativeBasisTopology (X.p.obj x).left) (X.etaleTopology) := by
  -- Local instance justification (defeq pin): specify the intermediate slice topology for this exact composition of continuous site functors.
  letI : ((stackSliceEquiv X x).inverse ⋙ Over.forget x).IsContinuous
      ((Scheme.etaleTopology.over S).over (X.p.obj x)) (X.etaleTopology) :=
    Functor.isContinuous_comp _ _ _ ((X.etaleTopology).over x) _
  -- Local instance justification (defeq pin): specify the intermediate slice topology for this exact composition of continuous site functors.
  letI : ((X.p.obj x).iteratedSliceBackward ⋙
      (stackSliceEquiv X x).inverse ⋙ Over.forget x).IsContinuous
      (Scheme.etaleTopology.over (X.p.obj x).left) (X.etaleTopology) :=
    Functor.isContinuous_comp _ _ _ ((Scheme.etaleTopology.over S).over (X.p.obj x)) _
  exact Functor.isContinuous_comp _ _ _ (Scheme.etaleTopology.over (X.p.obj x).left) _

instance : (stackLocalToTotal X x).IsCocontinuous
    (relativeBasisTopology (X.p.obj x).left) (X.etaleTopology) := by
  -- Local instance justification (defeq pin): specify the intermediate slice topology for this exact composition of cover-lifting functors.
  letI : ((stackSliceEquiv X x).inverse ⋙ Over.forget x).IsCocontinuous
      ((Scheme.etaleTopology.over S).over (X.p.obj x)) (X.etaleTopology) :=
    isCocontinuous_comp _ _ _ ((X.etaleTopology).over x)
  -- Local instance justification (defeq pin): specify the intermediate slice topology for this exact composition of cover-lifting functors.
  letI : ((X.p.obj x).iteratedSliceBackward ⋙
      (stackSliceEquiv X x).inverse ⋙ Over.forget x).IsCocontinuous
      (Scheme.etaleTopology.over (X.p.obj x).left) (X.etaleTopology) :=
    isCocontinuous_comp _ _ _ ((Scheme.etaleTopology.over S).over (X.p.obj x))
  exact isCocontinuous_comp _ _ _ (Scheme.etaleTopology.over (X.p.obj x).left)

/-- The distinguished local chart represents the original total-category object. -/
def stackLocalPointIso :
    (stackLocalToTotal X x).obj (none : RelativeBasis (X.p.obj x).left) ≅ x := by
  let e := stackSliceEquiv X x
  let i : ((X.p.obj x).iteratedSliceBackward).obj (Over.mk (𝟙 (X.p.obj x).left)) ≅
      e.functor.obj (Over.mk (𝟙 x)) :=
    Over.isoMk (Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (X.p.obj x).hom = 𝟙 _ ≫ (X.p.obj x).hom
      rfl)) (by
        change (Over.homMk (𝟙 _) (Category.id_comp _)) ≫ X.p.map (𝟙 x) =
          Over.homMk (𝟙 _) (Category.id_comp _)
        rw [X.p.map_id]
        ext
        simp)
  exact (Over.forget x).mapIso (e.inverse.mapIso i ≪≫ (e.unitIso.app (Over.mk (𝟙 x))).symm)

/-- The upper sheafification has genuinely small sections at every object,
using local finite-type charts and proved topological comparisons. -/
theorem stackUpperSectionsSmall (P : X.totalᵒᵖ ⥤ AddCommGrpCat.{u})
    (V : X.totalᵒᵖ) :
    Small.{u} ((sheafify (X.etaleTopology)
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).obj V) := by
  -- Local instance justification (proof-local temporary data): use the proved size of the distinguished local section before transport to this total object.
  letI := sectionSmall (stackLocalToTotal X V.unop)
    (relativeBasisTopology (X.p.obj V.unop).left) (X.etaleTopology)
    P (none : RelativeBasis (X.p.obj V.unop).left)
  let i := (sheafify (X.etaleTopology)
    (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).mapIso (stackLocalPointIso X V.unop).op
  exact small_of_injective (ConcreteCategory.bijective_of_isIso i.hom).1

/-- A proved unlifted sheafification certificate for the actual inherited
étale site. No smallness, sheafification, or geometric assumption is added. -/
theorem stackHasWeakSheafify : HasWeakSheafify (X.etaleTopology) AddCommGrpCat.{u} := by
  -- Local instance justification (instance diamond): lower the proved plus-construction adjunction instead of the old admitted upper certificate.
  letI := (show HasSheafify X.etaleTopology AddCommGrpCat.{u + 1} from inferInstance)
  exact lowerHasWeakSheafify (X.etaleTopology) (stackUpperSectionsSmall X)

end AlgebraicGeometry.GroupoidsOver.Sheafification.Etale

end

/-! ## Cartesian lifting of actual scheme covers -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupoidsOver.Sheafification

set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
  {P : MorphismProperty Scheme.{u}}

/-- Lift a specified scheme covering arrow through the proved Cartesian slice
 equivalence. The arrow to `x` is part of the resulting object of `Over x`. -/
def stackCoverLiftObj
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) (i : 𝒰.I₀) :
    Over x :=
  (stackSliceEquiv X x).inverse.obj
    ((X.p.obj x).iteratedSliceBackward.obj (Over.mk (𝒰.f i)))

/-- The base of a lifted covering object is canonically the original chart. -/
def stackCoverLiftBaseIso
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) (i : 𝒰.I₀) :
    (X.p.obj (stackCoverLiftObj X x 𝒰 i).left).left ≅ 𝒰.X i :=
  (Over.forget S).mapIso ((Over.forget (X.p.obj x)).mapIso
    ((stackSliceEquiv X x).counitIso.app
      ((X.p.obj x).iteratedSliceBackward.obj (Over.mk (𝒰.f i)))))

/-- The lifted arrow projects to the specified covering arrow, up to the
 canonical base isomorphism; this also controls all subsequent refinements. -/
theorem stackCoverLift_map
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) (i : 𝒰.I₀) :
    (X.p.map (stackCoverLiftObj X x 𝒰 i).hom).left =
      (stackCoverLiftBaseIso X x 𝒰 i).hom ≫ 𝒰.f i := by
  exact (congrArg (fun f => f.left) (Over.w
    (((stackSliceEquiv X x).counitIso.app
      ((X.p.obj x).iteratedSliceBackward.obj (Over.mk (𝒰.f i)))).hom))).symm

/-- An actual cover on the projected lifted objects. No existence certificate
 is used to choose a new cover or its arrows. -/
def stackCoverLiftBaseCover [P.RespectsIso]
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) :
    Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left :=
  𝒰.copy 𝒰.I₀ (fun i => (X.p.obj (stackCoverLiftObj X x 𝒰 i).left).left)
    (fun i => (X.p.map (stackCoverLiftObj X x 𝒰 i).hom).left)
    (Equiv.refl _) (stackCoverLiftBaseIso X x 𝒰) (stackCoverLift_map X x 𝒰)

/-- A lifted cover refines any total-category sieve containing its scheme
 arrows. This is the sieve-level refinement statement, not a density claim
 about all objects of the total category. -/
theorem stackCoverLift_mem_sieve
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left)
    (R : Sieve x)
    (h𝒰 : ∀ i, ((R.functorPushforward X.p).functorPushforward (Over.forget S)) (𝒰.f i))
    (i : 𝒰.I₀) : R (stackCoverLiftObj X x 𝒰 i).hom := by
  rw [← sieve_pull_push X.p R]
  change (R.functorPushforward X.p) (X.p.map (stackCoverLiftObj X x 𝒰 i).hom)
  rw [← Sieve.functorPullback_functorPushforward_overForget (R.functorPushforward X.p)]
  change ((R.functorPushforward X.p).functorPushforward (Over.forget S))
    (X.p.map (stackCoverLiftObj X x 𝒰 i).hom).left
  rw [stackCoverLift_map]
  exact Sieve.downward_closed _ (h𝒰 i) _

/-- Lift a specified refinement arrow. It is obtained by applying the same
 slice inverse to its actual commuting triangle of schemes. -/
def stackCoverLiftHom
    {𝒰 𝒱 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left}
    {i : 𝒰.I₀} {j : 𝒱.I₀} (f : 𝒰.X i ⟶ 𝒱.X j)
    (hf : f ≫ 𝒱.f j = 𝒰.f i) :
    stackCoverLiftObj X x 𝒰 i ⟶ stackCoverLiftObj X x 𝒱 j :=
  (stackSliceEquiv X x).inverse.map
    ((X.p.obj x).iteratedSliceBackward.map (Over.homMk f hf : Over.mk (𝒰.f i) ⟶ Over.mk (𝒱.f j)))

/-- The comparison with the specified base charts is natural on refinements. -/
theorem stackCoverLiftHom_base
    {𝒰 𝒱 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left}
    {i : 𝒰.I₀} {j : 𝒱.I₀} (f : 𝒰.X i ⟶ 𝒱.X j)
    (hf : f ≫ 𝒱.f j = 𝒰.f i) :
    (X.p.map (stackCoverLiftHom X x f hf).left).left ≫
        (stackCoverLiftBaseIso X x 𝒱 j).hom =
      (stackCoverLiftBaseIso X x 𝒰 i).hom ≫ f := by
  exact congrArg (fun a => a.left.left)
    ((stackSliceEquiv X x).counitIso.hom.naturality
      ((X.p.obj x).iteratedSliceBackward.map (Over.homMk f hf : Over.mk (𝒰.f i) ⟶ Over.mk (𝒱.f j))))

@[simp]
theorem stackCoverLiftHom_id
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) (i : 𝒰.I₀) :
    stackCoverLiftHom X x (𝟙 (𝒰.X i)) (Category.id_comp (𝒰.f i)) =
      𝟙 (stackCoverLiftObj X x 𝒰 i) := by
  change (stackSliceEquiv X x).inverse.map
    ((X.p.obj x).iteratedSliceBackward.map (𝟙 (Over.mk (𝒰.f i)))) = _
  exact ((X.p.obj x).iteratedSliceBackward ⋙ (stackSliceEquiv X x).inverse).map_id _

/-- Further refinements compose strictly. In particular, equal triangles
 on an overlap give equal lifted composites. -/
theorem stackCoverLiftHom_comp
    {𝒰 𝒱 𝒲 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left}
    {i : 𝒰.I₀} {j : 𝒱.I₀} {k : 𝒲.I₀}
    (f : 𝒰.X i ⟶ 𝒱.X j) (hf : f ≫ 𝒱.f j = 𝒰.f i)
    (g : 𝒱.X j ⟶ 𝒲.X k) (hg : g ≫ 𝒲.f k = 𝒱.f j) :
    stackCoverLiftHom X x f hf ≫ stackCoverLiftHom X x g hg =
      stackCoverLiftHom X x (f ≫ g) (by rw [Category.assoc, hg, hf]) := by
  dsimp only [stackCoverLiftHom]
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The same cover data works at any slice object, retaining its displayed
 map to the original object. -/
def stackCoverLiftOverObj (z : Over x)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj z.left).left) (i : 𝒰.I₀) :
    Over x :=
  (Over.map z.hom).obj (stackCoverLiftObj X z.left 𝒰 i)

/-- The lifted covering arrow in the slice has its literal cartesian lift
 as underlying arrow. -/
def stackCoverLiftOverHom (z : Over x)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj z.left).left) (i : 𝒰.I₀) :
    stackCoverLiftOverObj X x z 𝒰 i ⟶ z :=
  Over.homMk (stackCoverLiftObj X z.left 𝒰 i).hom rfl

/-- The existing finite-type small chart family, with its arrows to the fixed
 total object retained instead of forgotten. -/
def stackLocalToSlice : RelativeBasis (X.p.obj x).left ⥤ Over x :=
  smallLocalToOver (X.p.obj x).left ⋙ (X.p.obj x).iteratedSliceBackward ⋙
    (stackSliceEquiv X x).inverse

/-- A specified affine finite-type arrow determines an index in the existing
 small model. Essential smallness here has a proved finite-presentation source. -/
def stackAffineChartIndex {R : CommRingCat.{u}}
    (f : Scheme.Spec.obj (.op R) ⟶ (X.p.obj x).left) (hf : LocallyOfFiniteType f) :
    RelativeBasis (X.p.obj x).left :=
  some ((equivSmallModel (AffineFiniteType (X.p.obj x).left)).functor.obj
    (Scheme.affineOverMk f hf))

/-- The small-model chart represents exactly the specified affine arrow in
 the Cartesian slice. This is the inverse unit of the existing small model followed
 by the actual slice functors, with no choice of a comparison isomorphism. -/
def stackAffineChartSliceIso {R : CommRingCat.{u}}
    (f : Scheme.Spec.obj (.op R) ⟶ (X.p.obj x).left) (hf : LocallyOfFiniteType f) :
    (stackLocalToSlice X x).obj (stackAffineChartIndex X x f hf) ≅
      (stackSliceEquiv X x).inverse.obj
        ((X.p.obj x).iteratedSliceBackward.obj (Over.mk f)) :=
  ((X.p.obj x).iteratedSliceBackward ⋙ (stackSliceEquiv X x).inverse).mapIso
    ((relativeInclusion (X.p.obj x).left).mapIso
      ((affineFiniteInclusion (X.p.obj x).left).mapIso
        (((equivSmallModel (AffineFiniteType (X.p.obj x).left)).unitIso.app
          (Scheme.affineOverMk f hf)).symm)))

/-- The small chart's structure arrow factors through the specified affine
 arrow by its canonical comparison, so it preserves containment in sieves. -/
theorem stackAffineChartSliceIso_w {R : CommRingCat.{u}}
    (f : Scheme.Spec.obj (.op R) ⟶ (X.p.obj x).left) (hf : LocallyOfFiniteType f) :
    (stackAffineChartSliceIso X x f hf).hom.left ≫
        ((stackSliceEquiv X x).inverse.obj
          ((X.p.obj x).iteratedSliceBackward.obj (Over.mk f))).hom =
      ((stackLocalToSlice X x).obj (stackAffineChartIndex X x f hf)).hom :=
  Over.w _

/-- The lifted arrows themselves cover in the inherited topology. The proof
 uses the transported scheme cover, including its joint surjectivity. -/
theorem stackCoverLift_mem_topology [P.RespectsIso]
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) :
    Sieve.ofArrows (fun i => (stackCoverLiftObj X x 𝒰 i).left)
      (fun i => (stackCoverLiftObj X x 𝒰 i).hom) ∈
        X.p.inheritedTopology ((Scheme.grothendieckTopology P).over S) x := by
  let R : Sieve x := Sieve.ofArrows (fun i => (stackCoverLiftObj X x 𝒰 i).left)
    (fun i => (stackCoverLiftObj X x 𝒰 i).hom)
  change R ∈ _
  rw [← directInherited_eq X.p ((Scheme.grothendieckTopology P).over S)]
  change R.functorPushforward X.p ∈ (Scheme.grothendieckTopology P).over S _
  rw [GrothendieckTopology.mem_over_iff]
  apply (Scheme.grothendieckTopology P).superset_covering ?_
    (stackCoverLiftBaseCover X x 𝒰).mem_grothendieckTopology
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  change ((R.functorPushforward X.p).functorPushforward (Over.forget S))
    (X.p.map (stackCoverLiftObj X x 𝒰 i).hom).left
  refine ⟨X.p.obj (stackCoverLiftObj X x 𝒰 i).left,
    X.p.map (stackCoverLiftObj X x 𝒰 i).hom, 𝟙 _, ?_, (Category.id_comp _).symm⟩
  refine ⟨(stackCoverLiftObj X x 𝒰 i).left,
    (stackCoverLiftObj X x 𝒰 i).hom, 𝟙 _, ?_, (Category.id_comp _).symm⟩
  exact Sieve.le_generate
    (Presieve.ofArrows (fun i => (stackCoverLiftObj X x 𝒰 i).left)
      (fun i => (stackCoverLiftObj X x 𝒰 i).hom)) _ _ ⟨i⟩

/-- Any covering sieve at the fixed object admits an actual lifted scheme
 cover contained in it. The quantifier is local at `x`; no cover density on
 unrelated total-category objects is asserted. -/
theorem exists_stackCoverLift_refinement
    [P.IsStableUnderBaseChange] [P.IsMultiplicative] (R : Sieve x)
    (hR : R ∈ X.p.inheritedTopology ((Scheme.grothendieckTopology P).over S) x) :
    ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left,
      ∀ i, R (stackCoverLiftObj X x 𝒰 i).hom := by
  rw [← directInherited_eq X.p ((Scheme.grothendieckTopology P).over S)] at hR
  change R.functorPushforward X.p ∈ (Scheme.grothendieckTopology P).over S _ at hR
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hR
  refine ⟨𝒰, stackCoverLift_mem_sieve X x 𝒰 R ?_⟩
  intro i
  exact h𝒰 _ _ ⟨i⟩

/-- Equal refinements on an overlap have equal lifts. This is strict
 compatibility of the constructed arrows, not an additional coherence input. -/
theorem stackCoverLiftHom_overlap
    {𝒰 𝒱 𝒲 𝒯 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left}
    {i : 𝒰.I₀} {j : 𝒱.I₀} {k : 𝒲.I₀} {l : 𝒯.I₀}
    (f : 𝒰.X i ⟶ 𝒱.X j) (hf : f ≫ 𝒱.f j = 𝒰.f i)
    (g : 𝒱.X j ⟶ 𝒯.X l) (hg : g ≫ 𝒯.f l = 𝒱.f j)
    (a : 𝒰.X i ⟶ 𝒲.X k) (ha : a ≫ 𝒲.f k = 𝒰.f i)
    (b : 𝒲.X k ⟶ 𝒯.X l) (hb : b ≫ 𝒯.f l = 𝒲.f k)
    (h : f ≫ g = a ≫ b) :
    stackCoverLiftHom X x f hf ≫ stackCoverLiftHom X x g hg =
      stackCoverLiftHom X x a ha ≫ stackCoverLiftHom X x b hb := by
  rw [stackCoverLiftHom_comp, stackCoverLiftHom_comp]
  dsimp only [stackCoverLiftHom]
  apply congrArg ((stackSliceEquiv X x).inverse.map)
  apply congrArg ((X.p.obj x).iteratedSliceBackward.map)
  ext
  exact h

/-- Refine a specified scheme cover by its actual affine open charts. -/
def stackAffineCoverRefinement [P.IsStableUnderComposition]
    (hOpen : @IsOpenImmersion.{u} ≤ P)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) :
    Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left :=
  𝒰.bind (fun i => (𝒰.X i).affineCover.changeProp (fun j => hOpen ((𝒰.X i).affineCover.f j) inferInstance))

/-- Each component of the affine refinement has an index in the existing
 finite-type small model; it is the actual composite affine arrow. -/
def stackAffineCoverRefinementIndex
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left)
    (i : 𝒰.I₀) (j : (𝒰.X i).affineCover.I₀) : RelativeBasis (X.p.obj x).left :=
  stackAffineChartIndex X x ((𝒰.X i).affineCover.f j ≫ 𝒰.f i) (by
    letI : LocallyOfFiniteType (𝒰.f i) := hP _ (𝒰.map_prop i)
    infer_instance)

/-- The small-model component is canonically isomorphic over `x` to the
 Cartesian lift of that component of the affine refinement. -/
def stackAffineCoverRefinementIso [P.IsStableUnderComposition]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left)
    (i : 𝒰.I₀) (j : (𝒰.X i).affineCover.I₀) :
    (stackLocalToSlice X x).obj (stackAffineCoverRefinementIndex X x hP 𝒰 i j) ≅
      stackCoverLiftObj X x (stackAffineCoverRefinement X x hOpen 𝒰) ⟨i, j⟩ :=
  stackAffineChartSliceIso X x _ _

/-- The small affine refinement stays inside the original covering sieve. -/
theorem stackAffineCoverRefinement_mem_sieve [P.IsStableUnderComposition]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left)
    (R : Sieve x)
    (h𝒰 : ∀ i, ((R.functorPushforward X.p).functorPushforward (Over.forget S)) (𝒰.f i))
    (i : 𝒰.I₀) (j : (𝒰.X i).affineCover.I₀) :
    R ((stackLocalToSlice X x).obj (stackAffineCoverRefinementIndex X x hP 𝒰 i j)).hom := by
  let e := stackAffineCoverRefinementIso X x hOpen hP 𝒰 i j
  have hmem : R (stackCoverLiftObj X x (stackAffineCoverRefinement X x hOpen 𝒰) ⟨i, j⟩).hom := by
    apply stackCoverLift_mem_sieve
    intro k
    exact Sieve.downward_closed _ (h𝒰 k.1) ((𝒰.X k.1).affineCover.f k.2)
  exact (Over.w e.hom) ▸ R.downward_closed hmem e.hom.left

/-- Cover lifting and containment also hold at every object of an arbitrary
 slice of the inherited site. -/
theorem exists_stackCoverLiftOver_refinement
    [P.IsStableUnderBaseChange] [P.IsMultiplicative] (z : Over x) (R : Sieve z)
    (hR : R ∈ (X.p.inheritedTopology ((Scheme.grothendieckTopology P).over S)).over x z) :
    ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj z.left).left,
      ∀ i, R (stackCoverLiftOverHom X x z 𝒰 i) := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h𝒰⟩ := exists_stackCoverLift_refinement X z.left _ hR
  refine ⟨𝒰, fun i => ?_⟩
  exact (Sieve.overEquiv_iff R _).mp (h𝒰 i)

/-- Every covering sieve at the fixed object contains the structure arrows
 of the actual small affine refinement. This applies in particular to each
 further covering sieve used when imposing compatibility on overlaps. -/
theorem exists_stackAffineCoverRefinement
    [P.IsStableUnderBaseChange] [P.IsMultiplicative]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (R : Sieve x)
    (hR : R ∈ X.p.inheritedTopology ((Scheme.grothendieckTopology P).over S) x) :
    ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left,
      ∀ (i : 𝒰.I₀) (j : (𝒰.X i).affineCover.I₀),
        R ((stackLocalToSlice X x).obj (stackAffineCoverRefinementIndex X x hP 𝒰 i j)).hom := by
  rw [← directInherited_eq X.p ((Scheme.grothendieckTopology P).over S)] at hR
  change R.functorPushforward X.p ∈ (Scheme.grothendieckTopology P).over S _ at hR
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hR
  refine ⟨𝒰, stackAffineCoverRefinement_mem_sieve X x hOpen hP 𝒰 R ?_⟩
  intro i
  exact h𝒰 _ _ ⟨i⟩

/-- Replacing every lifted affine cover component by its representative in
 the existing small model preserves the entire covering sieve. -/
theorem stackAffineCoverRefinement_sieve_eq [P.IsStableUnderComposition]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) :
    Sieve.ofArrows
      (fun k : (stackAffineCoverRefinement X x hOpen 𝒰).I₀ =>
        ((stackLocalToSlice X x).obj (stackAffineCoverRefinementIndex X x hP 𝒰 k.1 k.2)).left)
      (fun k => ((stackLocalToSlice X x).obj
        (stackAffineCoverRefinementIndex X x hP 𝒰 k.1 k.2)).hom) =
      Sieve.ofArrows
        (fun k => (stackCoverLiftObj X x (stackAffineCoverRefinement X x hOpen 𝒰) k).left)
        (fun k => (stackCoverLiftObj X x (stackAffineCoverRefinement X x hOpen 𝒰) k).hom) := by
  apply le_antisymm
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨k⟩
    let e := stackAffineCoverRefinementIso X x hOpen hP 𝒰 k.1 k.2
    exact ⟨_, e.hom.left, _, ⟨k⟩, Over.w e.hom⟩
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨k⟩
    let e := stackAffineCoverRefinementIso X x hOpen hP 𝒰 k.1 k.2
    exact ⟨_, e.inv.left, _, ⟨k⟩, Over.w e.inv⟩

/-- Source stability under covering arrows survives the replacement by the
 small model. The geometric stability hypothesis is explicit. -/
theorem stackAffineCoverRefinement_property [P.IsMultiplicative] [P.RespectsIso]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (Q : ObjectProperty X.total)
    (hQ : ∀ {a b : X.total} (f : a ⟶ b), P (X.p.map f).left → Q b → Q a)
    (hx : Q x)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left)
    (i : 𝒰.I₀) (j : (𝒰.X i).affineCover.I₀) :
    Q ((stackLocalToSlice X x).obj (stackAffineCoverRefinementIndex X x hP 𝒰 i j)).left := by
  let e := stackAffineCoverRefinementIso X x hOpen hP 𝒰 i j
  let z := stackCoverLiftObj X x (stackAffineCoverRefinement X x hOpen 𝒰) ⟨i, j⟩
  have hz : P (X.p.map z.hom).left :=
    (stackCoverLiftBaseCover X x (stackAffineCoverRefinement X x hOpen 𝒰)).map_prop ⟨i, j⟩
  apply hQ ((stackLocalToSlice X x).obj
    (stackAffineCoverRefinementIndex X x hP 𝒰 i j)).hom ?_ hx
  have hw := congrArg (fun f => (X.p.map f).left) (Over.w e.hom)
  rw [Functor.map_comp, Over.comp_left] at hw
  rw [← hw]
  exact P.comp_mem _ _ (P.of_isIso _) hz

/-- The small affine representatives themselves form an actual inherited
 cover, independently of containment in any chosen sieve. -/
theorem stackAffineCoverRefinement_mem_topology [P.IsMultiplicative] [P.RespectsIso]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) :
    Sieve.ofArrows
      (fun k : (stackAffineCoverRefinement X x hOpen 𝒰).I₀ =>
        ((stackLocalToSlice X x).obj (stackAffineCoverRefinementIndex X x hP 𝒰 k.1 k.2)).left)
      (fun k => ((stackLocalToSlice X x).obj
        (stackAffineCoverRefinementIndex X x hP 𝒰 k.1 k.2)).hom) ∈
      X.p.inheritedTopology ((Scheme.grothendieckTopology P).over S) x := by
  rw [stackAffineCoverRefinement_sieve_eq X x hOpen hP 𝒰]
  exact stackCoverLift_mem_topology X x _

/-- The projection of each small affine representative is canonically the
 actual affine component of the refined scheme cover. -/
def stackAffineCoverRefinementBaseIso [P.IsStableUnderComposition]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left)
    (k : (stackAffineCoverRefinement X x hOpen 𝒰).I₀) :
    (X.p.obj ((stackLocalToSlice X x).obj
      (stackAffineCoverRefinementIndex X x hP 𝒰 k.1 k.2)).left).left ≅
        (stackAffineCoverRefinement X x hOpen 𝒰).X k :=
  (X.p ⋙ Over.forget S).mapIso ((Over.forget x).mapIso
    (stackAffineCoverRefinementIso X x hOpen hP 𝒰 k.1 k.2)) ≪≫
      stackCoverLiftBaseIso X x (stackAffineCoverRefinement X x hOpen 𝒰) k

/-- The projection of a small affine covering arrow is the prescribed
 refined scheme arrow, through the canonical comparison of its domain. -/
theorem stackAffineCoverRefinementBaseIso_map [P.IsStableUnderComposition]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left)
    (k : (stackAffineCoverRefinement X x hOpen 𝒰).I₀) :
    (X.p.map ((stackLocalToSlice X x).obj
      (stackAffineCoverRefinementIndex X x hP 𝒰 k.1 k.2)).hom).left =
      (stackAffineCoverRefinementBaseIso X x hOpen hP 𝒰 k).hom ≫
        (stackAffineCoverRefinement X x hOpen 𝒰).f k := by
  rcases k with ⟨i, j⟩
  have hw := congrArg (fun f => (X.p.map f).left)
    (Over.w (stackAffineCoverRefinementIso X x hOpen hP 𝒰 i j).hom)
  rw [Functor.map_comp, Over.comp_left] at hw
  rw [← hw, stackCoverLift_map]
  simp [stackAffineCoverRefinementBaseIso, Category.assoc]

/-- The projected small affine family is a selected scheme cover, with
 explicit components and arrows, rather than only a covering sieve. -/
def stackAffineCoverRefinementBaseCover [P.IsStableUnderComposition] [P.RespectsIso]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left) :
    Scheme.Cover.{u} (Scheme.precoverage P) (X.p.obj x).left :=
  (stackAffineCoverRefinement X x hOpen 𝒰).copy
    (stackAffineCoverRefinement X x hOpen 𝒰).I₀
    (fun k => (X.p.obj ((stackLocalToSlice X x).obj
      (stackAffineCoverRefinementIndex X x hP 𝒰 k.1 k.2)).left).left)
    (fun k => (X.p.map ((stackLocalToSlice X x).obj
      (stackAffineCoverRefinementIndex X x hP 𝒰 k.1 k.2)).hom).left)
    (Equiv.refl _) (stackAffineCoverRefinementBaseIso X x hOpen hP 𝒰)
    (stackAffineCoverRefinementBaseIso_map X x hOpen hP 𝒰)

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## Covers inside a fixed small chart category -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupoidsOver.Sheafification

set_option backward.isDefEq.respectTransparency false

variable (B : Scheme.{u}) (d : RelativeBasis B)
  {P : MorphismProperty Scheme.{u}}

/-- The scheme of a chart in the fixed small category. -/
abbrev relativeChartScheme : Scheme.{u} :=
  ((relativeBasisInclusion B).obj d).left

/-- Refine a cover of any chart by affine opens, keeping the fixed base `B`. -/
def relativeChartRefinement [P.IsStableUnderComposition]
    (hOpen : @IsOpenImmersion.{u} ≤ P)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d)) :
    Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d) :=
  𝒰.bind (fun i => (𝒰.X i).affineCover.changeProp
    (fun _ => hOpen _ inferInstance))

/-- The composite to `B`, rather than a chart category based at a new object,
 determines each small index. Thus repeated refinements stay in one category. -/
def relativeChartRefinementIndex
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d))
    (i : 𝒰.I₀) (j : (𝒰.X i).affineCover.I₀) : RelativeBasis B :=
  some ((equivSmallModel (AffineFiniteType B)).functor.obj
    (Scheme.affineOverMk
      (((𝒰.X i).affineCover.f j ≫ 𝒰.f i) ≫ ((relativeBasisInclusion B).obj d).hom)
      (by
        letI : LocallyOfFiniteType (𝒰.f i) := hP _ (𝒰.map_prop i)
        letI : LocallyOfFiniteType ((relativeBasisInclusion B).obj d).hom :=
          ((relativeBasisInclusion B).obj d).prop
        infer_instance)))

/-- The comparison is the specified small-model unit over the original base. -/
def relativeChartRefinementIso
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d))
    (i : 𝒰.I₀) (j : (𝒰.X i).affineCover.I₀) :
    (smallLocalToOver B).obj (relativeChartRefinementIndex B d hP 𝒰 i j) ≅
      Over.mk (((𝒰.X i).affineCover.f j ≫ 𝒰.f i) ≫
        ((relativeBasisInclusion B).obj d).hom) :=
  (relativeInclusion B).mapIso ((affineFiniteInclusion B).mapIso
    (((equivSmallModel (AffineFiniteType B)).unitIso.app
      (Scheme.affineOverMk _ _)).symm))

/-- The inverse on chart morphisms is obtained by retaining the displayed
 scheme arrow in the two induced categories. No surjectivity choice is used. -/
def smallLocalChartFullyFaithful : (smallLocalToOver B).FullyFaithful :=
  (fullyFaithfulInducedFunctor _).comp
    (MorphismProperty.Comma.forgetFullyFaithful (𝟭 Scheme.{u})
      (Functor.fromPUnit B) (@LocallyOfFiniteType.{u}))

@[simp]
theorem smallLocalChart_hom :
    ((smallLocalToOver B).obj d).hom = ((relativeBasisInclusion B).obj d).hom := rfl

/-- A covering arrow with arbitrary target `d` in the same small category.
 Its underlying arrow is explicit; no fullness or existence choice is used. -/
def relativeChartCoverArrow
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d))
    (i : 𝒰.I₀) (j : (𝒰.X i).affineCover.I₀) :
    relativeChartRefinementIndex B d hP 𝒰 i j ⟶ d :=
  (smallLocalChartFullyFaithful B).preimage (Over.homMk
    ((relativeChartRefinementIso B d hP 𝒰 i j).hom.left ≫
      (𝒰.X i).affineCover.f j ≫ 𝒰.f i)
    (by
      rw [smallLocalChart_hom]
      simpa only [Over.mk_hom, Category.assoc] using
        (Over.w (relativeChartRefinementIso B d hP 𝒰 i j).hom)))

/-- An actual covering family internal to the fixed small category, at every
 chart object, including the distinguished chart. -/
def relativeChartCover
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d)) :
    PreZeroHypercover.{u} d where
  I₀ := (i : 𝒰.I₀) × (𝒰.X i).affineCover.I₀
  X k := relativeChartRefinementIndex B d hP 𝒰 k.1 k.2
  f k := relativeChartCoverArrow B d hP 𝒰 k.1 k.2

/-- Projecting this family gives a selected scheme cover, with exactly its
 domains and arrows. Joint surjectivity comes from the original affine refinement. -/
def relativeChartBaseCover [P.IsStableUnderComposition] [P.RespectsIso]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d)) :
    Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d) :=
  (relativeChartRefinement B d hOpen 𝒰).copy
    (relativeChartCover B d hP 𝒰).I₀
    (fun k => relativeChartScheme B ((relativeChartCover B d hP 𝒰).X k))
    (fun k => (smallLocalToOver B ⋙ Over.forget B).map
      ((relativeChartCover B d hP 𝒰).f k))
    (Equiv.refl _)
    (fun k => (Over.forget B).mapIso (relativeChartRefinementIso B d hP 𝒰 k.1 k.2))
    (fun k => by rfl)

/-- The source precoverage records the actual projected scheme families. -/
def relativeChartPrecoverage (P : MorphismProperty Scheme.{u}) :
    Precoverage (RelativeBasis B) :=
  (Scheme.precoverage P).comap (smallLocalToOver B ⋙ Over.forget B)

/-- Covering in the source is proved from the constructed projected cover. -/
theorem relativeChartCover_mem [P.IsStableUnderComposition] [P.RespectsIso]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d)) :
    (relativeChartCover B d hP 𝒰).presieve₀ ∈ relativeChartPrecoverage B P d := by
  change Presieve.map (smallLocalToOver B ⋙ Over.forget B)
    (Presieve.ofArrows _ _) ∈ Scheme.precoverage P _
  rw [Presieve.map_ofArrows]
  exact (relativeChartBaseCover B d hOpen hP 𝒰).mem₀

/-- The same family is a cover in the generated source topology. -/
theorem relativeChartCover_mem_topology [P.IsStableUnderComposition] [P.RespectsIso]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d)) :
    (relativeChartCover B d hP 𝒰).sieve₀ ∈
      (relativeChartPrecoverage B P).toGrothendieck d :=
  Precoverage.generate_mem_toGrothendieck (relativeChartCover_mem B d hOpen hP 𝒰)

/-- These same arrows cover in the scheme slice topology. -/
theorem relativeChartCover_image_mem [P.IsStableUnderComposition] [P.RespectsIso]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d)) :
    (relativeChartCover B d hP 𝒰).sieve₀.functorPushforward (smallLocalToOver B) ∈
      (Scheme.grothendieckTopology P).over B ((smallLocalToOver B).obj d) := by
  rw [GrothendieckTopology.mem_over_iff]
  change ((relativeChartCover B d hP 𝒰).sieve₀.functorPushforward
    (smallLocalToOver B)).functorPushforward (Over.forget B) ∈ _
  rw [← Sieve.functorPushforward_comp, Sieve.functorPushforward_ofArrows]
  exact (relativeChartBaseCover B d hOpen hP 𝒰).mem_grothendieckTopology

/-- In particular the family covers in the existing fppf source topology. -/
theorem relativeChartCover_mem_fppf
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (relativeChartScheme B d)) :
    (relativeChartCover B d
      (P := fppfProperty) (by intro U V f hf; letI := hf.2; infer_instance) 𝒰).sieve₀ ∈
      relativeBasisTopology B d := by
  apply (Functor.functorPushforward_mem_iff
    (relativeBasisTopology B) (relativeTopology B) (relativeBasisInclusion B)).mp
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  rw [← Sieve.functorPushforward_comp]
  exact relativeChartCover_image_mem B d
    (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩) _ 𝒰

/-- The underlying pointed finite-type category is also the existing étale
 chart category; only its topology changes. -/
theorem relativeChartCover_mem_etale
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (relativeChartScheme B d)) :
    (relativeChartCover B d
      (P := @AlgebraicGeometry.Etale)
      (by intro U V f hf; letI := hf; infer_instance) 𝒰).sieve₀ ∈
      Etale.relativeBasisTopology B d := by
  apply (Functor.functorPushforward_mem_iff
    (Etale.relativeBasisTopology B) (Etale.relativeTopology B)
    (Etale.relativeBasisInclusion B)).mp
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  rw [← Sieve.functorPushforward_comp]
  exact relativeChartCover_image_mem B d
    (by intro U V f hf; letI := hf; infer_instance) _ 𝒰

/-- The constructed cover refines any sieve containing the prescribed
 scheme covering arrows, including a further cover at any chosen chart. -/
theorem relativeChartCover_refines
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B d))
    (R : Sieve d)
    (h𝒰 : ∀ i, ((R.functorPushforward (smallLocalToOver B)).functorPushforward
      (Over.forget B)) (𝒰.f i)) :
    (relativeChartCover B d hP 𝒰).sieve₀ ≤ R := by
  letI : (smallLocalToOver B).Full := by dsimp [smallLocalToOver]; infer_instance
  letI : (smallLocalToOver B).Faithful := by dsimp [smallLocalToOver]; infer_instance
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟨i, j⟩⟩
  rw [← Sieve.functorPullback_functorPushforward_eq (smallLocalToOver B) (S := R)]
  change (R.functorPushforward (smallLocalToOver B))
    ((smallLocalToOver B).map (relativeChartCoverArrow B d hP 𝒰 i j))
  rw [← Sieve.functorPullback_functorPushforward_overForget
    (R.functorPushforward (smallLocalToOver B))]
  exact Sieve.downward_closed _
    (Sieve.downward_closed _ (h𝒰 i) ((𝒰.X i).affineCover.f j))
    (relativeChartRefinementIso B d hP 𝒰 i j).hom.left

/-- Every fppf covering sieve at any chart has one of the explicit
 internal affine refinements. Applying this at a component gives further
 refinements without changing the original chart category. -/
theorem exists_relativeChartCover_refinement_fppf (R : Sieve d)
    (hR : R ∈ relativeBasisTopology B d) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (relativeChartScheme B d),
      (relativeChartCover B d (P := fppfProperty)
        (by intro U V f hf; letI := hf.2; infer_instance) 𝒰).sieve₀ ≤ R := by
  have h := (CoverPreserving.of_isContinuous (smallLocalToOver B)
    (relativeBasisTopology B) (Scheme.fppfTopology.over B)).cover_preserve hR
  rw [GrothendieckTopology.mem_over_iff] at h
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology h
  refine ⟨𝒰, relativeChartCover_refines B d _ 𝒰 R ?_⟩
  intro i
  exact h𝒰 _ _ ⟨i⟩

/-- The corresponding further-refinement statement for the étale source
 topology. The indexing category is still the fixed category over `B`. -/
theorem exists_relativeChartCover_refinement_etale (R : Sieve d)
    (hR : R ∈ Etale.relativeBasisTopology B d) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (relativeChartScheme B d),
      (relativeChartCover B d (P := @AlgebraicGeometry.Etale)
        (by intro U V f hf; letI := hf; infer_instance) 𝒰).sieve₀ ≤ R := by
  have h := (CoverPreserving.of_isContinuous (Etale.smallLocalToOver B)
    (Etale.relativeBasisTopology B) (Scheme.etaleTopology.over B)).cover_preserve hR
  rw [GrothendieckTopology.mem_over_iff] at h
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology h
  refine ⟨𝒰, relativeChartCover_refines B d _ 𝒰 R ?_⟩
  intro i
  exact h𝒰 _ _ ⟨i⟩

/-- The projected fppf precoverage generates exactly the topology already
used on the small chart category, rather than a second unrelated topology. -/
theorem relativeChartPrecoverage_fppf_eq :
    (relativeChartPrecoverage B fppfProperty).toGrothendieck =
      relativeBasisTopology B := by
  apply le_antisymm
  · rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro a R hR
    change Sieve.generate R ∈ relativeBasisTopology B a
    apply (Functor.functorPushforward_mem_iff
      (relativeBasisTopology B) (relativeTopology B) (relativeBasisInclusion B)).mp
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    rw [← Sieve.functorPushforward_comp, GrothendieckTopology.mem_over_iff]
    change ((Sieve.generate R).functorPushforward
      (relativeBasisInclusion B ⋙ relativeInclusion B)).functorPushforward
        (Over.forget B) ∈ Scheme.fppfTopology _
    rw [← Sieve.functorPushforward_comp, ← Sieve.generate_map_eq_functorPushforward]
    exact Precoverage.generate_mem_toGrothendieck hR
  · intro a R hR
    obtain ⟨𝒰, h𝒰⟩ := exists_relativeChartCover_refinement_fppf B a R hR
    exact (relativeChartPrecoverage B fppfProperty).toGrothendieck.superset_covering h𝒰
      (relativeChartCover_mem_topology B a
        (by intro U V f hf; letI := hf; exact ⟨inferInstance, inferInstance⟩)
        (by intro U V f hf; letI := hf.2; infer_instance) 𝒰)

/-- The analogous equality with the existing induced étale chart topology. -/
theorem relativeChartPrecoverage_etale_eq :
    (relativeChartPrecoverage B (@AlgebraicGeometry.Etale)).toGrothendieck =
      Etale.relativeBasisTopology B := by
  apply le_antisymm
  · rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro a R hR
    change Sieve.generate R ∈ Etale.relativeBasisTopology B a
    apply (Functor.functorPushforward_mem_iff
      (Etale.relativeBasisTopology B) (Etale.relativeTopology B)
      (Etale.relativeBasisInclusion B)).mp
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    rw [← Sieve.functorPushforward_comp, GrothendieckTopology.mem_over_iff]
    change ((Sieve.generate R).functorPushforward
      (Etale.relativeBasisInclusion B ⋙ Etale.relativeInclusion B)).functorPushforward
        (Over.forget B) ∈ Scheme.etaleTopology _
    rw [← Sieve.functorPushforward_comp, ← Sieve.generate_map_eq_functorPushforward]
    exact Precoverage.generate_mem_toGrothendieck hR
  · intro a R hR
    obtain ⟨𝒰, h𝒰⟩ := exists_relativeChartCover_refinement_etale B a R hR
    exact (relativeChartPrecoverage B (@AlgebraicGeometry.Etale)).toGrothendieck.superset_covering h𝒰
      (relativeChartCover_mem_topology B a
        (by intro U V f hf; letI := hf; infer_instance)
        (by intro U V f hf; letI := hf; infer_instance) 𝒰)

/-- The topology comparison transports without change to every slice. -/
theorem relativeChartPrecoverage_fppf_over_eq (a : RelativeBasis B) :
    (relativeChartPrecoverage B fppfProperty).toGrothendieck.over a =
      (relativeBasisTopology B).over a := by
  rw [relativeChartPrecoverage_fppf_eq]

theorem relativeChartPrecoverage_etale_over_eq (a : Etale.RelativeBasis B) :
    (relativeChartPrecoverage B (@AlgebraicGeometry.Etale)).toGrothendieck.over a =
      (Etale.relativeBasisTopology B).over a := by
  rw [relativeChartPrecoverage_etale_eq]

/-- Cover the domain of any arrow in a slice of the fixed small category.
 All objects remain charts over the same original base `B`. -/
def relativeChartOverCover (z : Over d)
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B z.left)) :
    PreZeroHypercover.{u} z where
  I₀ := (relativeChartCover B z.left hP 𝒰).I₀
  X k := Over.mk ((relativeChartCover B z.left hP 𝒰).f k ≫ z.hom)
  f k := Over.homMk ((relativeChartCover B z.left hP 𝒰).f k) rfl

/-- Slice covering is a consequence of the source covering just proved. -/
theorem relativeChartOverCover_mem [P.IsStableUnderComposition] [P.RespectsIso]
    (z : Over d) (hOpen : @IsOpenImmersion.{u} ≤ P)
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme B z.left)) :
    (relativeChartOverCover B d z hP 𝒰).sieve₀ ∈
      (relativeChartPrecoverage B P).toGrothendieck.over d z := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact relativeChartCover_mem_topology B z.left hOpen hP 𝒰

/-- Further affine refinement of an arbitrary covering sieve in a slice
 of the fixed fppf chart category. -/
theorem exists_relativeChartOverCover_refinement_fppf (z : Over d) (R : Sieve z)
    (hR : R ∈ (relativeBasisTopology B).over d z) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage (relativeChartScheme B z.left),
      (relativeChartOverCover B d z (P := fppfProperty)
        (by intro U V f hf; letI := hf.2; infer_instance) 𝒰).sieve₀ ≤ R := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h𝒰⟩ := exists_relativeChartCover_refinement_fppf B z.left _ hR
  refine ⟨𝒰, ?_⟩
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  apply (Sieve.overEquiv_iff R _).mp
  exact h𝒰 _ (Sieve.le_generate _ _ _ ⟨i⟩)

/-- Further refinement in a slice of the fixed étale chart category. -/
theorem exists_relativeChartOverCover_refinement_etale (z : Over d) (R : Sieve z)
    (hR : R ∈ (Etale.relativeBasisTopology B).over d z) :
    ∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage (relativeChartScheme B z.left),
      (relativeChartOverCover B d z (P := @AlgebraicGeometry.Etale)
        (by intro U V f hf; letI := hf; infer_instance) 𝒰).sieve₀ ≤ R := by
  rw [GrothendieckTopology.mem_over_iff] at hR
  obtain ⟨𝒰, h𝒰⟩ := exists_relativeChartCover_refinement_etale B z.left _ hR
  refine ⟨𝒰, ?_⟩
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  apply (Sieve.overEquiv_iff R _).mp
  exact h𝒰 _ (Sieve.le_generate _ _ _ ⟨i⟩)

/-- The scheme of a chart in the Cartesian slice is canonically its
 original finite-type scheme chart. This is the slice counit, not an input iso. -/
def stackLocalChartBaseIso {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    (d : RelativeBasis (X.p.obj x).left) :
    (X.p.obj ((stackLocalToSlice X x).obj d).left).left ≅
      relativeChartScheme (X.p.obj x).left d :=
  (Over.forget S).mapIso ((Over.forget (X.p.obj x)).mapIso
    ((stackSliceEquiv X x).counitIso.app
      ((X.p.obj x).iteratedSliceBackward.obj
        ((smallLocalToOver (X.p.obj x).left).obj d))))

/-- The canonical base comparison commutes with every internal chart arrow. -/
theorem stackLocalChartBaseIso_naturality {S : Scheme.{u}} (X : GroupoidsOver S)
    (x : X.total) {c d : RelativeBasis (X.p.obj x).left} (f : c ⟶ d) :
    (X.p.map ((stackLocalToSlice X x).map f).left).left ≫
        (stackLocalChartBaseIso X x d).hom =
      (stackLocalChartBaseIso X x c).hom ≫
        (smallLocalToOver (X.p.obj x).left ⋙ Over.forget _).map f := by
  exact congrArg (fun a => a.left.left)
    ((stackSliceEquiv X x).counitIso.hom.naturality
      ((X.p.obj x).iteratedSliceBackward.map
        ((smallLocalToOver (X.p.obj x).left).map f)))

/-- Transport a specified cover of the actual Cartesian chart to its
 canonical scheme chart. Only a specified, already constructed iso is used. -/
def stackLocalChartSchemeCover {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    (d : RelativeBasis (X.p.obj x).left) [P.IsMultiplicative] [P.RespectsIso]
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (X.p.obj ((stackLocalToSlice X x).obj d).left).left) :
    Scheme.Cover.{u} (Scheme.precoverage P) (relativeChartScheme (X.p.obj x).left d) :=
  𝒰.pushforward (stackLocalChartBaseIso X x d).hom
    (Precoverage.mem_coverings_of_isIso _)

/-- Lift an actual cover of any Cartesian chart internally to the fixed
 small category at `x`. It is not a chart category newly based at that chart. -/
def stackLocalChartCover {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    (d : RelativeBasis (X.p.obj x).left) [P.IsMultiplicative] [P.RespectsIso]
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (X.p.obj ((stackLocalToSlice X x).obj d).left).left) :
    PreZeroHypercover.{u} d :=
  relativeChartCover (X.p.obj x).left d hP (stackLocalChartSchemeCover X x d 𝒰)

/-- The internal lift of an actual fppf cover covers in the existing source
 topology, at every object of the fixed chart category. -/
theorem stackLocalChartCover_mem_fppf {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    (d : RelativeBasis (X.p.obj x).left)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage
      (X.p.obj ((stackLocalToSlice X x).obj d).left).left) :
    (stackLocalChartCover X x d (P := fppfProperty)
      (by intro U V f hf; letI := hf.2; infer_instance) 𝒰).sieve₀ ∈
      relativeBasisTopology (X.p.obj x).left d :=
  relativeChartCover_mem_fppf _ _ _

/-- The same construction for étale covers, using the existing étale source
 topology on the same fixed small category. -/
theorem stackLocalChartCover_mem_etale {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    (d : RelativeBasis (X.p.obj x).left)
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage
      (X.p.obj ((stackLocalToSlice X x).obj d).left).left) :
    (stackLocalChartCover X x d (P := @AlgebraicGeometry.Etale)
      (by intro U V f hf; letI := hf; infer_instance) 𝒰).sieve₀ ∈
      Etale.relativeBasisTopology (X.p.obj x).left d :=
  relativeChartCover_mem_etale _ _ _

/-- The projection of each internal lift factors through the specified
 original covering arrow, not just through an unspecified covering sieve. -/
theorem stackLocalChartCover_map {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    (d : RelativeBasis (X.p.obj x).left) [P.IsMultiplicative] [P.RespectsIso]
    (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (X.p.obj ((stackLocalToSlice X x).obj d).left).left)
    (k : (stackLocalChartCover X x d hP 𝒰).I₀) :
    (X.p.map ((stackLocalToSlice X x).map
      ((stackLocalChartCover X x d hP 𝒰).f k)).left).left =
      (stackLocalChartBaseIso X x ((stackLocalChartCover X x d hP 𝒰).X k)).hom ≫
        (relativeChartRefinementIso (X.p.obj x).left d hP
          (stackLocalChartSchemeCover X x d 𝒰) k.1 k.2).hom.left ≫
        (𝒰.X k.1).affineCover.f k.2 ≫ 𝒰.f k.1 := by
  apply (cancel_mono (stackLocalChartBaseIso X x d).hom).mp
  rw [stackLocalChartBaseIso_naturality]
  rfl

/-- The projected internal cover, with its actual Cartesian chart domains.
The source isomorphisms are the slice counit and the small-model unit. -/
def stackLocalChartBaseCover {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    (d : RelativeBasis (X.p.obj x).left) [P.IsMultiplicative] [P.RespectsIso]
    (hOpen : @IsOpenImmersion.{u} ≤ P) (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (X.p.obj ((stackLocalToSlice X x).obj d).left).left) :
    Scheme.Cover.{u} (Scheme.precoverage P)
      (X.p.obj ((stackLocalToSlice X x).obj d).left).left :=
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage P)
      (X.p.obj ((stackLocalToSlice X x).obj d).left).left :=
    𝒰.bind (fun i => (𝒰.X i).affineCover.changeProp
      (fun _ => hOpen _ inferInstance))
  𝒱.copy (stackLocalChartCover X x d hP 𝒰).I₀
    (fun k => (X.p.obj ((stackLocalToSlice X x).obj
      ((stackLocalChartCover X x d hP 𝒰).X k)).left).left)
    (fun k => (X.p.map ((stackLocalToSlice X x).map
      ((stackLocalChartCover X x d hP 𝒰).f k)).left).left)
    (Equiv.refl _)
    (fun k => stackLocalChartBaseIso X x _ ≪≫
      (Over.forget _).mapIso (relativeChartRefinementIso (X.p.obj x).left d hP
        (stackLocalChartSchemeCover X x d 𝒰) k.1 k.2))
    (stackLocalChartCover_map X x d hP 𝒰)

/-- The internal cover at the domain of an arbitrary arrow, in a slice of
 the fixed chart category. -/
def stackLocalChartOverCover {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)
    {d : RelativeBasis (X.p.obj x).left} (z : Over d)
    [P.IsMultiplicative] [P.RespectsIso] (hP : P ≤ @LocallyOfFiniteType.{u})
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage P)
      (X.p.obj ((stackLocalToSlice X x).obj z.left).left).left) :
    PreZeroHypercover.{u} z where
  I₀ := (stackLocalChartCover X x z.left hP 𝒰).I₀
  X k := Over.mk ((stackLocalChartCover X x z.left hP 𝒰).f k ≫ z.hom)
  f k := Over.homMk ((stackLocalChartCover X x z.left hP 𝒰).f k) rfl

/-- Fppf covering in every slice of the existing fixed small site. -/
theorem stackLocalChartOverCover_mem_fppf {S : Scheme.{u}} (X : GroupoidsOver S)
    (x : X.total) {d : RelativeBasis (X.p.obj x).left} (z : Over d)
    (𝒰 : Scheme.Cover.{u} Scheme.fppfPrecoverage
      (X.p.obj ((stackLocalToSlice X x).obj z.left).left).left) :
    (stackLocalChartOverCover X x z (P := fppfProperty)
      (by intro U V f hf; letI := hf.2; infer_instance) 𝒰).sieve₀ ∈
      (relativeBasisTopology (X.p.obj x).left).over d z := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact stackLocalChartCover_mem_fppf X x z.left 𝒰

/-- Étale covering in every slice of the existing fixed small site. -/
theorem stackLocalChartOverCover_mem_etale {S : Scheme.{u}} (X : GroupoidsOver S)
    (x : X.total) {d : RelativeBasis (X.p.obj x).left} (z : Over d)
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage
      (X.p.obj ((stackLocalToSlice X x).obj z.left).left).left) :
    (stackLocalChartOverCover X x z (P := @AlgebraicGeometry.Etale)
      (by intro U V f hf; letI := hf; infer_instance) 𝒰).sieve₀ ∈
      (Etale.relativeBasisTopology (X.p.obj x).left).over d z := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  exact stackLocalChartCover_mem_etale X x z.left 𝒰

end AlgebraicGeometry.GroupoidsOver.Sheafification

end

/-! ## Cover calculations inside a fixed small chart category -/

@[expose] public section

open CategoryTheory Opposite

universe u v w t

namespace AlgebraicGeometry.GroupoidsOver.Sheafification.FixedChartCovers

variable {C : Type u} [Category.{u} C] {D : Type v} [Category.{w} D]

/-- All arrows of a sieve, indexed by their actual domains and arrows.
This also works for the empty sieve and uses no selection of representatives. -/
def sieveFamily {a : C} (R : Sieve a) : PreZeroHypercover.{u} a where
  I₀ := Σ b : C, {f : b ⟶ a // R f}
  X k := k.1
  f k := k.2.val

@[simp]
theorem sieveFamily_presieve {a : C} (R : Sieve a) :
    (sieveFamily R).presieve₀ = (R : Presieve a) := by
  funext b f
  apply propext
  constructor
  · rintro ⟨k⟩
    exact k.2.property
  · intro hf
    exact Presieve.ofArrows.mk (ι := (sieveFamily R).I₀) ⟨b, f, hf⟩

@[simp]
theorem sieveFamily_sieve {a : C} (R : Sieve a) :
    (sieveFamily R).sieve₀ = R := by
  change Sieve.generate (sieveFamily R).presieve₀ = R
  rw [sieveFamily_presieve, Sieve.generate_sieve]

/-- A cover in the fixed source category at any of its objects. Its indices
contain actual source arrows, rather than arrows merely into the identity chart. -/
def lift (F : C ⥤ D) (a : C) (R : Sieve (F.obj a)) : PreZeroHypercover.{u} a :=
  sieveFamily (R.functorPullback F)

theorem lift_mem (F : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K]
    (a : C) (R : Sieve (F.obj a)) (hR : R ∈ K (F.obj a)) :
    (lift F a R).sieve₀ ∈ J a := by
  rw [lift, sieveFamily_sieve]
  exact F.cover_lift J K hR

/-- Every displayed image arrow belongs to the prescribed target sieve. -/
theorem lift_arrow (F : C ⥤ D) (a : C) (R : Sieve (F.obj a))
    (k : (lift F a R).I₀) : R (F.map ((lift F a R).f k)) :=
  k.2.property

/-- Further refinement stays in the same fixed category. -/
def refinementIndex (F : C ⥤ D) {a b : C} (f : b ⟶ a)
    (R : Sieve (F.obj a)) (k : (lift F b (R.pullback (F.map f))).I₀) :
    (lift F a R).I₀ :=
  ⟨k.1, k.2.val ≫ f, by
    change R (F.map (k.2.val ≫ f))
    rw [F.map_comp]
    exact k.2.property⟩

@[simp]
theorem refinementIndex_arrow (F : C ⥤ D) {a b : C} (f : b ⟶ a)
    (R : Sieve (F.obj a)) (k : (lift F b (R.pullback (F.map f))).I₀) :
    (lift F a R).f (refinementIndex F f R k) =
      (lift F b (R.pullback (F.map f))).f k ≫ f := rfl

/-- The further refinement is covering before composing its arrows to `a`. -/
theorem refinement_mem (F : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K]
    {a b : C} (f : b ⟶ a) (R : Sieve (F.obj a)) (hR : R ∈ K (F.obj a)) :
    (lift F b (R.pullback (F.map f))).sieve₀ ∈ J b :=
  lift_mem F J K b _ (K.pullback_stable (F.map f) hR)

/-- Simultaneous refinement of a lifted target cover and any further source
cover, without requiring pullback objects in the small chart category. -/
theorem common_refinement_mem (F : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K]
    (a : C) (R : Sieve (F.obj a)) (hR : R ∈ K (F.obj a))
    (T : Sieve a) (hT : T ∈ J a) :
    (sieveFamily (R.functorPullback F ⊓ T)).sieve₀ ∈ J a := by
  rw [sieveFamily_sieve]
  exact J.intersection_covering (F.cover_lift J K hR) hT

/-- Matching families are restricted along actual chart morphisms. -/
def matchingFamily (F : C ⥤ D) {a : C} {R : Sieve (F.obj a)}
    {P : Dᵒᵖ ⥤ Type t} (s : Presieve.FamilyOfElements P R.arrows) :
    Presieve.FamilyOfElements (F.op ⋙ P) (R.functorPullback F).arrows :=
  s.functorPullback F

theorem matchingFamily_compatible (F : C ⥤ D) {a : C}
    {R : Sieve (F.obj a)} {P : Dᵒᵖ ⥤ Type t}
    (s : Presieve.FamilyOfElements P R.arrows) (hs : s.Compatible) :
    (matchingFamily F s).Compatible :=
  hs.functorPullback F

noncomputable section LocalMatching

set_option backward.isDefEq.respectTransparency false

/-! A single plus need not commute with restriction for an arbitrary presheaf:
compatibility on chart overlaps can be weaker than compatibility on all target
overlaps. We therefore compare the *double* plus constructions. Their elements
are local matching representatives modulo common refinement, at two successive
levels. No inverse on raw matching families is asserted.

The coefficient universe accommodates both sites; this comparison makes no
claim about lowering the universe of the target sheafification. -/

variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [F.IsCocontinuous J K]

/-- The unit of the explicit double-plus adjunction is the displayed map
from original sections, rather than an additional choice of unit. -/
theorem doublePlusAdjunction_unit {E : Type u} [Category.{v} E]
    (L : GrothendieckTopology E) (A : Eᵒᵖ ⥤ Type w)
    [∀ a : E, CategoryTheory.Limits.HasColimitsOfShape (L.Cover a)ᵒᵖ (Type w)]
    [∀ (B : Eᵒᵖ ⥤ Type w) (a : E) (R : L.Cover a),
      CategoryTheory.Limits.HasMultiequalizer (R.index B)] :
    (plusPlusAdjunction L (Type w)).unit.app A = L.toSheafify A := by
  change L.toSheafify A ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The canonical comparison of local matching classes. Both objects are the
explicit double-plus construction. The isomorphism comes from the two proved
adjunctions with the same right adjoint, not an assumed reverse recovery map. -/
def localMatchingIso (P : Dᵒᵖ ⥤ Type (max u v w)) :
    J.sheafify (F.op ⋙ P) ≅ F.op ⋙ K.sheafify P :=
  (sheafToPresheaf J _).mapIso
    ((((F.op.ranAdjunction _).comp (plusPlusAdjunction J _)).leftAdjointUniq
      ((plusPlusAdjunction K _).comp (F.sheafAdjunctionCocontinuous _ J K))).app P)

/-- Actual forward transport on the local representative quotients. -/
def localMatchingForward (P : Dᵒᵖ ⥤ Type (max u v w)) :
    J.sheafify (F.op ⋙ P) ⟶ F.op ⋙ K.sheafify P :=
  (localMatchingIso F J K P).hom

/-- Actual reverse transport, uniquely determined by the canonical comparison. -/
def localMatchingBackward (P : Dᵒᵖ ⥤ Type (max u v w)) :
    F.op ⋙ K.sheafify P ⟶ J.sheafify (F.op ⋙ P) :=
  (localMatchingIso F J K P).inv

@[simp]
theorem localMatching_forward_backward (P : Dᵒᵖ ⥤ Type (max u v w)) :
    localMatchingForward F J K P ≫ localMatchingBackward F J K P = 𝟙 _ :=
  (localMatchingIso F J K P).hom_inv_id

@[simp]
theorem localMatching_backward_forward (P : Dᵒᵖ ⥤ Type (max u v w)) :
    localMatchingBackward F J K P ≫ localMatchingForward F J K P = 𝟙 _ :=
  (localMatchingIso F J K P).inv_hom_id

/-- Compatibility of the units for any two specified sheafification
adjunctions. Keeping the adjunctions abstract avoids expanding the plus limits. -/
theorem localMatchingAdjunction_unit
    {LJ : (Cᵒᵖ ⥤ Type (max u v w)) ⥤ Sheaf J (Type (max u v w))}
    {LK : (Dᵒᵖ ⥤ Type (max u v w)) ⥤ Sheaf K (Type (max u v w))}
    (adjJ : LJ ⊣ sheafToPresheaf J (Type (max u v w)))
    (adjK : LK ⊣ sheafToPresheaf K (Type (max u v w)))
    (P : Dᵒᵖ ⥤ Type (max u v w)) :
    adjJ.unit.app (((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type (max u v w))).obj F.op).obj P) ≫ (sheafToPresheaf J (Type (max u v w))).map
      ((((F.op.ranAdjunction (Type (max u v w))).comp adjJ).leftAdjointUniq
        (adjK.comp (F.sheafAdjunctionCocontinuous (Type (max u v w)) J K))).hom.app P) =
      ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type (max u v w))).obj F.op).map (adjK.unit.app P) := by
  let adj₁ := F.op.ranAdjunction (Type (max u v w))
  let adj₄ := F.sheafAdjunctionCocontinuous (Type (max u v w)) J K
  apply (adj₁.homEquiv _ _).injective
  have eq := (adj₁.comp adjJ).unit_leftAdjointUniq_hom_app (adjK.comp adj₄) P
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app, Functor.comp_map,
    Category.assoc] at eq
  rw [adj₁.homEquiv_unit, Functor.map_comp]
  erw [eq]
  apply (adj₁.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.homEquiv_unit, Adjunction.unit_naturality]
  congr 3
  exact F.sheafAdjunctionCocontinuous_unit_app_hom _ J K (LK.obj P)

/-- The comparison sends each original local section to the same section
in the target double plus. -/
theorem localMatching_unit (P : Dᵒᵖ ⥤ Type (max u v w)) :
    J.toSheafify (F.op ⋙ P) ≫ localMatchingForward F J K P =
      Functor.whiskerLeft F.op (K.toSheafify P) := by
  have h := localMatchingAdjunction_unit F J K
    (plusPlusAdjunction J (Type (max u v w)))
    (plusPlusAdjunction K (Type (max u v w))) P
  simp only [doublePlusAdjunction_unit] at h
  change J.toSheafify (F.op ⋙ P) ≫ localMatchingForward F J K P =
    Functor.whiskerLeft F.op (K.toSheafify P) at h
  exact h

theorem localMatching_unit_backward (P : Dᵒᵖ ⥤ Type (max u v w)) :
    Functor.whiskerLeft F.op (K.toSheafify P) ≫ localMatchingBackward F J K P =
      J.toSheafify (F.op ⋙ P) := by
  rw [← localMatching_unit F J K P, Category.assoc,
    localMatching_forward_backward, Category.comp_id]

/-- Restriction is computed at every arrow of the same fixed chart category. -/
theorem localMatchingForward_restrict (P : Dᵒᵖ ⥤ Type (max u v w))
    {a b : C} (f : b ⟶ a) (s : (J.sheafify (F.op ⋙ P)).obj (op a)) :
    (localMatchingForward F J K P).app (op b)
        ((J.sheafify (F.op ⋙ P)).map f.op s) =
      (K.sheafify P).map (F.map f).op
        ((localMatchingForward F J K P).app (op a) s) :=
  by simpa only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] using
    NatTrans.naturality_apply (localMatchingForward F J K P) f.op s

theorem localMatchingBackward_restrict (P : Dᵒᵖ ⥤ Type (max u v w))
    {a b : C} (f : b ⟶ a) (s : (K.sheafify P).obj (op (F.obj a))) :
    (localMatchingBackward F J K P).app (op b)
        ((K.sheafify P).map (F.map f).op s) =
      (J.sheafify (F.op ⋙ P)).map f.op
        ((localMatchingBackward F J K P).app (op a) s) :=
  by simpa only [Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op] using
    NatTrans.naturality_apply (localMatchingBackward F J K P) f.op s

end LocalMatching

noncomputable section MatchingRepresentatives

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits

variable {E : Type u} [Category.{v} E]
  {J : GrothendieckTopology E} {A : Eᵒᵖ ⥤ Type w}
  [∀ a : E, HasColimitsOfShape (J.Cover a)ᵒᵖ (Type w)]
  [∀ (B : Eᵒᵖ ⥤ Type w) (a : E) (R : J.Cover a), HasMultiequalizer (R.index B)]

/-- Retain every value of a compatible sieve family as a multiequalizer
representative. Only the compatibility proof is added. -/
def matchingRepresentative {a : E} (R : J.Cover a)
    (s : Presieve.FamilyOfElements A R.1.arrows) (hs : s.Compatible) : Meq A R :=
  ⟨fun i => s i.f i.hf, fun i => hs i.r.g₁ i.r.g₂ i.fst.hf i.snd.hf i.r.w⟩

/-- A matching representative viewed in the double-plus quotient. -/
def matchingClass {a : E} {R : J.Cover a} (s : Meq A R) :
    (J.sheafify A).obj (op a) :=
  (J.toPlus (J.plusObj A)).app (op a) (GrothendieckTopology.Plus.mk s)

/-- The first plus is exactly the quotient by common covering refinement.
This rule applies at each of the two levels of `matchingClass`. -/
theorem matching_common_refinement_iff {a : E} {R T : J.Cover a}
    (s : Meq A R) (t : Meq A T) :
    GrothendieckTopology.Plus.mk s = GrothendieckTopology.Plus.mk t ↔
      ∃ (W : J.Cover a) (hR : W ⟶ R) (hT : W ⟶ T), s.refine hR = t.refine hT :=
  GrothendieckTopology.Plus.eq_mk_iff_exists s t

theorem matchingClass_common_refinement {a : E} {R T : J.Cover a}
    (s : Meq A R) (t : Meq A T) (W : J.Cover a)
    (hR : W ⟶ R) (hT : W ⟶ T) (h : s.refine hR = t.refine hT) :
    matchingClass s = matchingClass t := by
  exact congrArg (fun x => (J.toPlus (J.plusObj A)).app (op a) x)
    ((matching_common_refinement_iff s t).mpr ⟨W, hR, hT, h⟩)

set_option backward.isDefEq.respectTransparency false in
theorem matchingClass_restrict {a b : E} {R : J.Cover a}
    (s : Meq A R) (f : b ⟶ a) :
    (J.sheafify A).map f.op (matchingClass s) = matchingClass (s.pullback f) := by
  unfold matchingClass
  change (J.plusObj (J.plusObj A)).map _ _ = _
  rw [← NatTrans.naturality_apply (J.toPlus (J.plusObj A)),
    GrothendieckTopology.Plus.res_mk_eq_mk_pullback]

set_option backward.isDefEq.respectTransparency false in
/-- Local evaluation on a covering arrow, including the empty-cover case. -/
theorem matchingClass_local {a : E} {R : J.Cover a}
    (s : Meq A R) (i : R.Arrow) :
    (J.sheafify A).map i.f.op (matchingClass s) =
      (J.toSheafify A).app (op i.Y) (s i) := by
  unfold matchingClass
  change (J.plusObj (J.plusObj A)).map _ _ = _
  rw [← NatTrans.naturality_apply (J.toPlus (J.plusObj A)),
    ← GrothendieckTopology.Plus.toPlus_apply R s i]
  change _ = ((J.toPlus A) ≫ J.plusMap (J.toPlus A)).app _ (s i)
  rw [J.plusMap_toPlus]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]

/-- Overlap compatibility uses spans, without requiring chart pullbacks. -/
theorem matchingClass_overlap {a : E} {R : J.Cover a}
    (s : Meq A R) (i j : R.Arrow) {b : E} (g : b ⟶ i.Y) (h : b ⟶ j.Y)
    (e : g ≫ i.f = h ≫ j.f) :
    (J.sheafify A).map g.op ((J.toSheafify A).app _ (s i)) =
      (J.sheafify A).map h.op ((J.toSheafify A).app _ (s j)) := by
  rw [← matchingClass_local s i, ← matchingClass_local s j]
  change ((J.sheafify A).map i.f.op ≫ (J.sheafify A).map g.op) _ =
    ((J.sheafify A).map j.f.op ≫ (J.sheafify A).map h.op) _
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, e]

end MatchingRepresentatives

noncomputable section LiftedMatchingRepresentatives

set_option backward.isDefEq.respectTransparency false

variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [F.IsCocontinuous J K]
  {P : Dᵒᵖ ⥤ Type (max u v w)}

omit [F.IsContinuous J K] in
/-- Restriction of a matching representative to the actual lifted cover. -/
def liftedMatchingRepresentative {a : C} (R : K.Cover (F.obj a)) (s : Meq P R) :
    Meq (F.op ⋙ P) ⟨R.1.functorPullback F, F.cover_lift J K R.2⟩ :=
  ⟨fun i => s ⟨F.obj i.Y, F.map i.f, i.hf⟩, fun i => by
    exact s.condition (GrothendieckTopology.Cover.Relation.mk'
      (fst := ⟨F.obj i.fst.Y, F.map i.fst.f, i.fst.hf⟩)
      (snd := ⟨F.obj i.snd.Y, F.map i.snd.f, i.snd.hf⟩)
      { Z := F.obj i.r.Z
        g₁ := F.map i.r.g₁
        g₂ := F.map i.r.g₂
        w := by simp only [← F.map_comp, i.r.w] })⟩

omit [F.IsContinuous J K] in
/-- The new representative transport is the existing `matchingFamily` map
on its values, with the existing compatibility proof. -/
theorem liftedMatchingRepresentative_matchingFamily {a : C}
    (R : K.Cover (F.obj a)) (s : Presieve.FamilyOfElements P R.1.arrows)
    (hs : s.Compatible) :
    liftedMatchingRepresentative F J K R (matchingRepresentative R s hs) =
      matchingRepresentative ⟨R.1.functorPullback F, F.cover_lift J K R.2⟩
        (matchingFamily F s) (matchingFamily_compatible F s hs) := rfl

/-- The canonical comparison agrees with restriction of a raw matching
representative, after passing to local classes. -/
theorem localMatchingForward_matchingClass {a : C}
    (R : K.Cover (F.obj a)) (s : Meq P R) :
    (localMatchingForward F J K P).app (op a)
        (matchingClass (J := J) (A := F.op ⋙ P) (liftedMatchingRepresentative F J K R s)) =
      matchingClass (J := K) (A := P) s := by
  apply ((isSheaf_iff_isSheaf_of_type J _).mp
    (((F.sheafPushforwardContinuous _ J K).obj
      ⟨K.sheafify P, K.sheafify_isSheaf P⟩).property))
      (R.1.functorPullback F) (F.cover_lift J K R.2) |>.isSeparatedFor.ext
  intro b f hf
  change (K.sheafify P).map (F.map f).op _ = (K.sheafify P).map (F.map f).op _
  rw [← localMatchingForward_restrict, matchingClass_local
    (liftedMatchingRepresentative F J K R s) ⟨b, f, hf⟩,
    matchingClass_local s ⟨F.obj b, F.map f, hf⟩]
  exact ConcreteCategory.congr_hom
    (congrArg (fun η => η.app (op b)) (localMatching_unit F J K P)) _

/-- Reverse recovery is a theorem about the constructed map, not an input. -/
theorem localMatchingBackward_matchingClass {a : C}
    (R : K.Cover (F.obj a)) (s : Meq P R) :
    (localMatchingBackward F J K P).app (op a) (matchingClass (J := K) (A := P) s) =
      matchingClass (J := J) (A := F.op ⋙ P) (liftedMatchingRepresentative F J K R s) := by
  rw [← localMatchingForward_matchingClass F J K R s]
  exact ConcreteCategory.congr_hom
    (congrArg (fun η => η.app (op a)) (localMatching_forward_backward F J K P)) _

end LiftedMatchingRepresentatives

/-- Index by *all* local representatives, retaining each section and its
image equation. In particular this does not choose from local surjectivity. -/
def representativeCover (F : C ⥤ D) {P Q : Dᵒᵖ ⥤ Type t} (α : P ⟶ Q)
    (a : C) (t : Q.obj (op (F.obj a))) : PreZeroHypercover.{max u t} a where
  I₀ := Σ b : C, Σ f : b ⟶ a,
    {s : P.obj (op (F.obj b)) // α.app _ s = Q.map (F.map f).op t}
  X k := k.1
  f k := k.2.1

/-- The representative is a projection of the index, with no choice. -/
def representative (F : C ⥤ D) {P Q : Dᵒᵖ ⥤ Type t} (α : P ⟶ Q)
    (a : C) (t : Q.obj (op (F.obj a))) (k : (representativeCover F α a t).I₀) :
    P.obj (op (F.obj ((representativeCover F α a t).X k))) :=
  k.2.2.val

theorem representative_spec (F : C ⥤ D) {P Q : Dᵒᵖ ⥤ Type t} (α : P ⟶ Q)
    (a : C) (t : Q.obj (op (F.obj a))) (k : (representativeCover F α a t).I₀) :
    α.app _ (representative F α a t k) =
      Q.map (F.map ((representativeCover F α a t).f k)).op t :=
  k.2.2.property

theorem representativeCover_sieve (F : C ⥤ D) {P Q : Dᵒᵖ ⥤ Type t} (α : P ⟶ Q)
    (a : C) (t : Q.obj (op (F.obj a))) :
    (representativeCover F α a t).sieve₀ = (Presheaf.imageSieve α t).functorPullback F := by
  apply le_antisymm
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨k⟩
    exact ⟨k.2.2.val, k.2.2.property⟩
  · intro b f hf
    obtain ⟨s, hs⟩ := hf
    exact (representativeCover F α a t).sieve₀_f ⟨b, f, s, hs⟩

/-- Local surjectivity produces a covering of the source by actual local
representatives, at every object of the fixed chart category. -/
theorem representativeCover_mem (F : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K]
    {P Q : Dᵒᵖ ⥤ Type t} (α : P ⟶ Q) [Presheaf.IsLocallySurjective K α]
    (a : C) (t : Q.obj (op (F.obj a))) :
    (representativeCover F α a t).sieve₀ ∈ J a := by
  rw [representativeCover_sieve]
  exact F.cover_lift J K (Presheaf.imageSieve_mem K α t)

/-- Actual arrows of a local equality cover; its covering proof below is
obtained from local injectivity, rather than an assumed local equation. -/
def equalityCover (F : C ⥤ D) {P : Dᵒᵖ ⥤ Type t} (a : C)
    (s t : P.obj (op (F.obj a))) : PreZeroHypercover.{u} a :=
  lift F a (Presheaf.equalizerSieve (F := P) s t)

theorem equalityCover_mem (F : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K]
    {P Q : Dᵒᵖ ⥤ Type t} (α : P ⟶ Q) [Presheaf.IsLocallyInjective K α]
    (a : C) (s t : P.obj (op (F.obj a))) (h : α.app _ s = α.app _ t) :
    (equalityCover F a s t).sieve₀ ∈ J a :=
  lift_mem F J K a _ (Presheaf.equalizerSieve_mem K α s t h)

theorem equalityCover_eq (F : C ⥤ D) {P : Dᵒᵖ ⥤ Type t} (a : C)
    (s t : P.obj (op (F.obj a))) (k : (equalityCover F a s t).I₀) :
    P.map (F.map ((equalityCover F a s t).f k)).op s =
      P.map (F.map ((equalityCover F a s t).f k)).op t :=
  k.2.property

/-- Representatives agree locally on every overlap span of chart objects.
No pullback object in the small category, or pre-existing local equality,
is required. The same statement applies to slice chart categories. -/
theorem representatives_overlap_mem (F : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K]
    {P Q : Dᵒᵖ ⥤ Type t} (α : P ⟶ Q) [Presheaf.IsLocallyInjective K α]
    (a : C) (t : Q.obj (op (F.obj a)))
    (i j : (representativeCover F α a t).I₀) {b : C}
    (g : b ⟶ (representativeCover F α a t).X i)
    (h : b ⟶ (representativeCover F α a t).X j)
    (w : g ≫ (representativeCover F α a t).f i =
      h ≫ (representativeCover F α a t).f j) :
    (equalityCover F b
      (P.map (F.map g).op (representative F α a t i))
      (P.map (F.map h).op (representative F α a t j))).sieve₀ ∈ J b := by
  apply equalityCover_mem F J K α
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply,
    representative_spec, representative_spec]
  change (Q.map _ ≫ Q.map _) t = (Q.map _ ≫ Q.map _) t
  rw [← Q.map_comp, ← Q.map_comp, ← op_comp, ← op_comp,
    ← F.map_comp, ← F.map_comp, w]

set_option backward.isDefEq.respectTransparency false in
/-- The explicit double-plus unit has local representatives, also when the
coefficient universe is larger than that of the chart category. -/
theorem doublePlusUnit_locallySurjective (K : GrothendieckTopology D)
    [UnivLE.{max v w, t}] (P : Dᵒᵖ ⥤ Type t) :
    Presheaf.IsLocallySurjective K (K.toSheafify P) := by
  letI : Presheaf.IsLocallySurjective K (K.toPlus P) :=
    Over.SheafFiber.plusUnit_locallySurjective.{v, w, t} K P
  letI : Presheaf.IsLocallySurjective K (K.toPlus (K.plusObj P)) :=
    Over.SheafFiber.plusUnit_locallySurjective.{v, w, t} K (K.plusObj P)
  dsimp only [GrothendieckTopology.toSheafify]
  rw [GrothendieckTopology.plusMap_toPlus]
  exact Presheaf.isLocallySurjective_comp K (K.toPlus P) (K.toPlus (K.plusObj P))

set_option backward.isDefEq.respectTransparency false in
/-- Equality of double-plus images is detected on a genuine covering sieve. -/
theorem doublePlusUnit_locallyInjective (K : GrothendieckTopology D)
    [UnivLE.{max v w, t}] (P : Dᵒᵖ ⥤ Type t) :
    Presheaf.IsLocallyInjective K (K.toSheafify P) := by
  letI : Presheaf.IsLocallyInjective K (K.toPlus P) :=
    Over.SheafFiber.plusUnit_locallyInjective.{v, w, t} K P
  letI : Presheaf.IsLocallyInjective K (K.toPlus (K.plusObj P)) :=
    Over.SheafFiber.plusUnit_locallyInjective.{v, w, t} K (K.plusObj P)
  dsimp only [GrothendieckTopology.toSheafify]
  rw [GrothendieckTopology.plusMap_toPlus]
  exact Presheaf.isLocallyInjective_comp K (K.toPlus P) (K.toPlus (K.plusObj P))

/-- The actual cover by representatives of a double-plus section. Its index
retains every local section and its image equation; no representative is chosen. -/
noncomputable def localSectionCover (F : C ⥤ D) (K : GrothendieckTopology D)
    (P : Dᵒᵖ ⥤ Type (max u v w)) (a : C)
    (s : (K.sheafify P).obj (op (F.obj a))) :
    PreZeroHypercover.{max u v w} a :=
  representativeCover F (K.toSheafify P) a s

theorem localSectionCover_mem (F : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K]
    (P : Dᵒᵖ ⥤ Type (max u v w)) (a : C)
    (s : (K.sheafify P).obj (op (F.obj a))) :
    (localSectionCover F K P a s).sieve₀ ∈ J a := by
  letI := doublePlusUnit_locallySurjective K P
  exact representativeCover_mem F J K (K.toSheafify P) a s

/-- The displayed representative computes the restriction of the original
section on each component of `localSectionCover`. -/
theorem localSectionCover_spec (F : C ⥤ D) (K : GrothendieckTopology D)
    (P : Dᵒᵖ ⥤ Type (max u v w)) (a : C)
    (s : (K.sheafify P).obj (op (F.obj a)))
    (i : (localSectionCover F K P a s).I₀) :
    (K.toSheafify P).app _ (representative F (K.toSheafify P) a s i) =
      (K.sheafify P).map (F.map ((localSectionCover F K P a s).f i)).op s :=
  representative_spec F (K.toSheafify P) a s i

/-- Equality in double plus yields a covering by actual equality arrows.
Together with `equalityCover_eq` this is the local equality computation. -/
theorem localEqualityCover_mem (F : C ⥤ D) (J : GrothendieckTopology C)
    (K : GrothendieckTopology D) [F.IsCocontinuous J K]
    (P : Dᵒᵖ ⥤ Type (max u v w)) (a : C) (s t : P.obj (op (F.obj a)))
    (h : (K.toSheafify P).app _ s = (K.toSheafify P).app _ t) :
    (equalityCover F a s t).sieve₀ ∈ J a := by
  letI := doublePlusUnit_locallyInjective K P
  exact equalityCover_mem F J K (K.toSheafify P) a s t h

noncomputable section StackCharts

open AlgebraicGeometry

variable {S : Scheme.{u}} (X : GroupoidsOver S) (x : X.total)

/-- Lift at an arbitrary object of the fixed fppf small chart category. -/
def fppfCover (a : RelativeBasis (X.p.obj x).left)
    (R : Sieve ((stackLocalToTotal X x).obj a)) : PreZeroHypercover.{u} a :=
  lift (stackLocalToTotal X x) a R

theorem fppfCover_mem (a : RelativeBasis (X.p.obj x).left)
    (R : Sieve ((stackLocalToTotal X x).obj a))
    (hR : R ∈ X.fppfTopology ((stackLocalToTotal X x).obj a)) :
    (fppfCover X x a R).sieve₀ ∈ relativeBasisTopology (X.p.obj x).left a :=
  lift_mem _ _ X.fppfTopology a R hR

/-- Local matching comparison throughout the fixed fppf chart category,
with its existing induced topology. -/
noncomputable def fppfLocalMatchingIso (P : X.totalᵒᵖ ⥤ Type (u + 1)) :
    (relativeBasisTopology (X.p.obj x).left).sheafify
        ((stackLocalToTotal X x).op ⋙ P) ≅
      (stackLocalToTotal X x).op ⋙ X.fppfTopology.sheafify P :=
  localMatchingIso _ _ _ P

/-- Covers in slices of the same fixed fppf chart category. -/
def fppfOverCover (a : RelativeBasis (X.p.obj x).left) (b : Over a)
    (R : Sieve ((Over.post (stackLocalToTotal X x)).obj b)) :
    PreZeroHypercover.{u} b :=
  lift (Over.post (stackLocalToTotal X x)) b R

theorem fppfOverCover_mem (a : RelativeBasis (X.p.obj x).left) (b : Over a)
    (R : Sieve ((Over.post (stackLocalToTotal X x)).obj b))
    (hR : R ∈ X.fppfTopology.over ((stackLocalToTotal X x).obj a)
      ((Over.post (stackLocalToTotal X x)).obj b)) :
    (fppfOverCover X x a b R).sieve₀ ∈
      (relativeBasisTopology (X.p.obj x).left).over a b :=
  lift_mem _ _ _ b R hR

/-- Double-plus comparison on the actual slice sites of a fixed fppf chart.
Slice continuity is supplied by `Functor.IsContinuous.overPost`; the source
topology is the slice of the existing induced topology. -/
noncomputable def fppfOverLocalMatchingIso (a : RelativeBasis (X.p.obj x).left)
    (P : (Over ((stackLocalToTotal X x).obj a))ᵒᵖ ⥤ Type (u + 1)) :
    ((relativeBasisTopology (X.p.obj x).left).over a).sheafify
        ((Over.post (stackLocalToTotal X x)).op ⋙ P) ≅
      (Over.post (stackLocalToTotal X x)).op ⋙
        (X.fppfTopology.over ((stackLocalToTotal X x).obj a)).sheafify P :=
  localMatchingIso _ _ _ P


/-- Original sections are transported by the actual sheafification unit. -/
theorem fppfOverLocalMatchingIso_unit (a : RelativeBasis (X.p.obj x).left)
    (P : (Over ((stackLocalToTotal X x).obj a))ᵒᵖ ⥤ Type (u + 1)) :
    ((relativeBasisTopology (X.p.obj x).left).over a).toSheafify ((Over.post (stackLocalToTotal X x)).op ⋙ P) ≫
        (fppfOverLocalMatchingIso X x a P).hom =
      Functor.whiskerLeft (Over.post (stackLocalToTotal X x)).op ((X.fppfTopology.over ((stackLocalToTotal X x).obj a)).toSheafify P) :=
  localMatching_unit _ _ _ P

/-- Forward transport on representatives in the actual slice topology. -/
theorem fppfOverLocalMatchingIso_hom_matchingClass
    (a : RelativeBasis (X.p.obj x).left)
    (P : (Over ((stackLocalToTotal X x).obj a))ᵒᵖ ⥤ Type (u + 1))
    {b : Over a} (R : (X.fppfTopology.over ((stackLocalToTotal X x).obj a)).Cover ((Over.post (stackLocalToTotal X x)).obj b)) (s : Meq P R) :
    (fppfOverLocalMatchingIso X x a P).hom.app (op b)
        (matchingClass (J := (relativeBasisTopology (X.p.obj x).left).over a) (A := (Over.post (stackLocalToTotal X x)).op ⋙ P) (liftedMatchingRepresentative (Over.post (stackLocalToTotal X x)) ((relativeBasisTopology (X.p.obj x).left).over a) (X.fppfTopology.over ((stackLocalToTotal X x).obj a)) R s)) =
      matchingClass (J := X.fppfTopology.over ((stackLocalToTotal X x).obj a)) (A := P) s :=
  localMatchingForward_matchingClass _ _ _ R s

/-- Reverse transport recovers the lifted representative class. -/
theorem fppfOverLocalMatchingIso_inv_matchingClass
    (a : RelativeBasis (X.p.obj x).left)
    (P : (Over ((stackLocalToTotal X x).obj a))ᵒᵖ ⥤ Type (u + 1))
    {b : Over a} (R : (X.fppfTopology.over ((stackLocalToTotal X x).obj a)).Cover ((Over.post (stackLocalToTotal X x)).obj b)) (s : Meq P R) :
    (fppfOverLocalMatchingIso X x a P).inv.app (op b) (matchingClass (J := X.fppfTopology.over ((stackLocalToTotal X x).obj a)) (A := P) s) =
      matchingClass (J := (relativeBasisTopology (X.p.obj x).left).over a) (A := (Over.post (stackLocalToTotal X x)).op ⋙ P) (liftedMatchingRepresentative (Over.post (stackLocalToTotal X x)) ((relativeBasisTopology (X.p.obj x).left).over a) (X.fppfTopology.over ((stackLocalToTotal X x).obj a)) R s) :=
  localMatchingBackward_matchingClass _ _ _ R s

/-- Lift at an arbitrary object of the fixed étale small chart category. -/
def etaleCover (a : Etale.RelativeBasis (X.p.obj x).left)
    (R : Sieve ((Etale.stackLocalToTotal X x).obj a)) : PreZeroHypercover.{u} a :=
  lift (Etale.stackLocalToTotal X x) a R

theorem etaleCover_mem (a : Etale.RelativeBasis (X.p.obj x).left)
    (R : Sieve ((Etale.stackLocalToTotal X x).obj a))
    (hR : R ∈ X.etaleTopology ((Etale.stackLocalToTotal X x).obj a)) :
    (etaleCover X x a R).sieve₀ ∈ Etale.relativeBasisTopology (X.p.obj x).left a :=
  lift_mem _ _ X.etaleTopology a R hR

/-- Local matching comparison throughout the same fixed étale chart category,
using the existing étale induced topology. -/
noncomputable def etaleLocalMatchingIso (P : X.totalᵒᵖ ⥤ Type (u + 1)) :
    (Etale.relativeBasisTopology (X.p.obj x).left).sheafify
        ((Etale.stackLocalToTotal X x).op ⋙ P) ≅
      (Etale.stackLocalToTotal X x).op ⋙ X.etaleTopology.sheafify P :=
  localMatchingIso _ _ _ P

/-- Covers in slices of the same fixed étale chart category. -/
def etaleOverCover (a : Etale.RelativeBasis (X.p.obj x).left) (b : Over a)
    (R : Sieve ((Over.post (Etale.stackLocalToTotal X x)).obj b)) :
    PreZeroHypercover.{u} b :=
  lift (Over.post (Etale.stackLocalToTotal X x)) b R

theorem etaleOverCover_mem (a : Etale.RelativeBasis (X.p.obj x).left) (b : Over a)
    (R : Sieve ((Over.post (Etale.stackLocalToTotal X x)).obj b))
    (hR : R ∈ X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)
      ((Over.post (Etale.stackLocalToTotal X x)).obj b)) :
    (etaleOverCover X x a b R).sieve₀ ∈
      (Etale.relativeBasisTopology (X.p.obj x).left).over a b :=
  lift_mem _ _ _ b R hR

/-- The same double-plus comparison on the actual étale slice sites. -/
noncomputable def etaleOverLocalMatchingIso (a : Etale.RelativeBasis (X.p.obj x).left)
    (P : (Over ((Etale.stackLocalToTotal X x).obj a))ᵒᵖ ⥤ Type (u + 1)) :
    ((Etale.relativeBasisTopology (X.p.obj x).left).over a).sheafify
        ((Over.post (Etale.stackLocalToTotal X x)).op ⋙ P) ≅
      (Over.post (Etale.stackLocalToTotal X x)).op ⋙
        (X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)).sheafify P :=
  localMatchingIso _ _ _ P


/-- Original sections are transported by the actual sheafification unit. -/
theorem etaleOverLocalMatchingIso_unit (a : Etale.RelativeBasis (X.p.obj x).left)
    (P : (Over ((Etale.stackLocalToTotal X x).obj a))ᵒᵖ ⥤ Type (u + 1)) :
    ((Etale.relativeBasisTopology (X.p.obj x).left).over a).toSheafify ((Over.post (Etale.stackLocalToTotal X x)).op ⋙ P) ≫
        (etaleOverLocalMatchingIso X x a P).hom =
      Functor.whiskerLeft (Over.post (Etale.stackLocalToTotal X x)).op ((X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)).toSheafify P) :=
  localMatching_unit _ _ _ P

/-- Forward transport on representatives in the actual slice topology. -/
theorem etaleOverLocalMatchingIso_hom_matchingClass
    (a : Etale.RelativeBasis (X.p.obj x).left)
    (P : (Over ((Etale.stackLocalToTotal X x).obj a))ᵒᵖ ⥤ Type (u + 1))
    {b : Over a} (R : (X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)).Cover ((Over.post (Etale.stackLocalToTotal X x)).obj b)) (s : Meq P R) :
    (etaleOverLocalMatchingIso X x a P).hom.app (op b)
        (matchingClass (J := (Etale.relativeBasisTopology (X.p.obj x).left).over a) (A := (Over.post (Etale.stackLocalToTotal X x)).op ⋙ P) (liftedMatchingRepresentative (Over.post (Etale.stackLocalToTotal X x)) ((Etale.relativeBasisTopology (X.p.obj x).left).over a) (X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)) R s)) =
      matchingClass (J := X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)) (A := P) s :=
  localMatchingForward_matchingClass _ _ _ R s

/-- Reverse transport recovers the lifted representative class. -/
theorem etaleOverLocalMatchingIso_inv_matchingClass
    (a : Etale.RelativeBasis (X.p.obj x).left)
    (P : (Over ((Etale.stackLocalToTotal X x).obj a))ᵒᵖ ⥤ Type (u + 1))
    {b : Over a} (R : (X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)).Cover ((Over.post (Etale.stackLocalToTotal X x)).obj b)) (s : Meq P R) :
    (etaleOverLocalMatchingIso X x a P).inv.app (op b) (matchingClass (J := X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)) (A := P) s) =
      matchingClass (J := (Etale.relativeBasisTopology (X.p.obj x).left).over a) (A := (Over.post (Etale.stackLocalToTotal X x)).op ⋙ P) (liftedMatchingRepresentative (Over.post (Etale.stackLocalToTotal X x)) ((Etale.relativeBasisTopology (X.p.obj x).left).over a) (X.etaleTopology.over ((Etale.stackLocalToTotal X x).obj a)) R s) :=
  localMatchingBackward_matchingClass _ _ _ R s

end StackCharts

end AlgebraicGeometry.GroupoidsOver.Sheafification.FixedChartCovers

end
