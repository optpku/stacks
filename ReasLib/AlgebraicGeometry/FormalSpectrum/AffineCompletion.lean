module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Sets.Closeds
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineTypes
public import ReasLib.AlgebraicGeometry.FormalSpectrum.Colimit
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages
public import ReasLib.RingTheory.AdicCompletion.Topology

/-!
# Affine formal completions along a closed subset

The functor-of-points completion of an affine scheme along a closed subset,
its quotient-power comparison, and the resulting formal-completion properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Opposite TopologicalSpace TypeCat
open AlgebraicGeometry.FormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The closed subset `V(I) ⊆ Spec(A)`. -/
def zeroLocusCloseds {A : Type u} [CommRing A] (I : Ideal A) :
    Closeds (Spec (.of A)) where
  carrier := PrimeSpectrum.zeroLocus (I : Set A)
  isClosed' := PrimeSpectrum.isClosed_zeroLocus (I : Set A)

/-- The carrier of `zeroLocusCloseds I` is `PrimeSpectrum.zeroLocus I`. -/
theorem zeroLocusCloseds_carrier {A : Type u} [CommRing A] (I : Ideal A) :
    (zeroLocusCloseds I : Set (Spec (.of A))) =
      PrimeSpectrum.zeroLocus (I : Set A) :=
  rfl

/-- Membership in `zeroLocusCloseds I` is membership in `V(I)`. -/
theorem mem_zeroLocusCloseds {A : Type u} [CommRing A] (I : Ideal A)
    (x : Spec (.of A)) :
    x ∈ zeroLocusCloseds I ↔ x ∈ PrimeSpectrum.zeroLocus (I : Set A) :=
  Iff.rfl

/-- For a closed subset of an affine scheme, compactness of its complement is
equivalent to constructibility. -/
theorem isCompact_compl_iff_isConstructible {A : Type u} [CommRing A]
    (T : Closeds (Spec (.of A))) :
    IsCompact (T : Set (Spec (.of A)))ᶜ ↔
      Topology.IsConstructible (T : Set (Spec (.of A))) :=
  by
  constructor
  · intro h
    exact (h.isConstructible T.isClosed.isOpen_compl).of_compl
  · intro h
    exact Topology.IsConstructible.induction_of_isTopologicalBasis
      (P := fun s _ ↦ IsCompact s)
      (fun f : A ↦ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)))
      PrimeSpectrum.isTopologicalBasis_basic_opens PrimeSpectrum.isCompact_basicOpen
      (fun i s _ ↦ (PrimeSpectrum.isCompact_basicOpen i).diff
        (isOpen_biUnion fun j _ ↦ (PrimeSpectrum.basicOpen j).isOpen))
      (fun _ _ _ _ hs ht ↦ hs.union ht) _ h.compl

/-- A compact-open complement of a closed subset of `Spec(A)` is cut out by a
finitely generated ideal. -/
theorem exists_fgIdeal_eq_zeroLocus_of_isCompact_compl {A : Type u}
    [CommRing A] (T : Closeds (Spec (.of A)))
    (hT : IsCompact (T : Set (Spec (.of A)))ᶜ) :
    ∃ (I : Ideal A), I.FG ∧ T = zeroLocusCloseds I :=
  by
  obtain ⟨I, hI, heq⟩ := PrimeSpectrum.isCompact_isOpen_iff_ideal.mp
    ⟨hT, T.isClosed.isOpen_compl⟩
  exact ⟨I, hI, SetLike.coe_injective (compl_injective heq).symm⟩

/-- A Yoneda section maps into a specified subset of `Spec(A)`. -/
def mapsInto {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Set (Spec (.of A)))
    {U : (Over S)ᵒᵖ} (x : (yoneda.obj (Over.mk structureHom)).obj U) : Prop :=
  Set.range (x : unop U ⟶ Over.mk structureHom).left ⊆ T

/-- The landing condition `mapsInto structureHom T x` unfolds to range
containment in `T`. -/
theorem mapsInto_iff {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Set (Spec (.of A)))
    {U : (Over S)ᵒᵖ} (x : (yoneda.obj (Over.mk structureHom)).obj U) :
    mapsInto structureHom T x ↔
      Set.range (x : unop U ⟶ Over.mk structureHom).left ⊆ T :=
  Iff.rfl

/-- The landing condition is stable under precomposition over `S`. -/
theorem mapsInto_map {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) {T : Set (Spec (.of A))}
    {U V : (Over S)ᵒᵖ} (φ : U ⟶ V)
    {x : (yoneda.obj (Over.mk structureHom)).obj U}
    (hx : mapsInto structureHom T x) :
    mapsInto structureHom T ((yoneda.obj (Over.mk structureHom)).map φ x) :=
  by
  rintro _ ⟨p, rfl⟩
  exact hx ⟨φ.unop.left p, rfl⟩

/-- A Yoneda section whose image lands in a closed subset. -/
abbrev affineCompletionAlongObj {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A)))
    (U : (Over S)ᵒᵖ) :=
  { x : (yoneda.obj (Over.mk structureHom)).obj U // mapsInto structureHom T x }

/-- Precomposition sends landing sections to landing sections. -/
def affineCompletionAlongMap {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A)))
    {U V : (Over S)ᵒᵖ} (testHom : U ⟶ V) :
    affineCompletionAlongObj structureHom T U ⟶ affineCompletionAlongObj structureHom T V :=
  TypeCat.ofHom fun sectionPoint ↦
    ⟨(yoneda.obj (Over.mk structureHom)).map testHom sectionPoint.1,
      mapsInto_map structureHom testHom sectionPoint.2⟩

/-- Precomposition by an identity fixes each landing section. -/
theorem affineCompletionAlongMap_id {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A))) (U : (Over S)ᵒᵖ) :
    affineCompletionAlongMap structureHom T (𝟙 U) =
      𝟙 (affineCompletionAlongObj structureHom T U) := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f ↦ f x.1) ((yoneda.obj (Over.mk structureHom)).map_id U)

/-- Precomposition of landing sections preserves composition. -/
theorem affineCompletionAlongMap_comp {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A)))
    {U V W : (Over S)ᵒᵖ} (first : U ⟶ V) (second : V ⟶ W) :
    affineCompletionAlongMap structureHom T (first ≫ second) =
      affineCompletionAlongMap structureHom T first ≫
        affineCompletionAlongMap structureHom T second := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f ↦ f x.1)
    ((yoneda.obj (Over.mk structureHom)).map_comp first second)

/-- The functor-of-points completion along a closed subset of `Spec(A)`. -/
def affineCompletionAlong {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A))) :
    (Over S)ᵒᵖ ⥤ Type u where
  obj U := affineCompletionAlongObj structureHom T U
  map testHom := affineCompletionAlongMap structureHom T testHom
  map_id U := affineCompletionAlongMap_id structureHom T U
  map_comp first second := affineCompletionAlongMap_comp structureHom T first second

/-- Objects of the completion functor are the corresponding landing sections. -/
theorem affineCompletionAlong_obj {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A)))
    (U : (Over S)ᵒᵖ) :
    (affineCompletionAlong structureHom T).obj U =
      affineCompletionAlongObj structureHom T U :=
  rfl

/-- Subtype projection from landing sections is natural under precomposition. -/
theorem affineCompletionAlong.ι_naturality {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A)))
    {U V : (Over S)ᵒᵖ} (testHom : U ⟶ V) :
    (affineCompletionAlong structureHom T).map testHom ≫
        (TypeCat.ofHom fun (sectionPoint : affineCompletionAlongObj structureHom T V) ↦
          sectionPoint.1) =
      (TypeCat.ofHom fun (sectionPoint : affineCompletionAlongObj structureHom T U) ↦
        sectionPoint.1) ≫ (yoneda.obj (Over.mk structureHom)).map testHom := by
  rfl

/-- The canonical inclusion of the completion along `T` into the Yoneda functor. -/
def affineCompletionAlong.ι {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A))) :
    affineCompletionAlong structureHom T ⟶ yoneda.obj (Over.mk structureHom) where
  app U := TypeCat.ofHom fun (x : affineCompletionAlongObj structureHom T U) ↦ x.1
  naturality _ _ testHom := affineCompletionAlong.ι_naturality structureHom T testHom

/-- Components of `affineCompletionAlong.ι` are subtype projections. -/
theorem affineCompletionAlong.ι_app {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A)))
    (U : (Over S)ᵒᵖ) :
    (affineCompletionAlong.ι structureHom T).app U =
      TypeCat.ofHom fun (x : affineCompletionAlongObj structureHom T U) ↦ x.1 :=
  rfl

/-- A Yoneda section lands in `T` exactly when it lifts through the completion. -/
theorem affineCompletionAlong.exists_lift {S : Scheme.{u}} {A : Type u}
    [CommRing A] (structureHom : Spec (.of A) ⟶ S)
    (T : Closeds (Spec (.of A))) {U : (Over S)ᵒᵖ}
    (x : (yoneda.obj (Over.mk structureHom)).obj U) :
    mapsInto structureHom T x ↔
      ∃ y, (affineCompletionAlong.ι structureHom T).app U y = x :=
  by
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact y.2

/-- Completion along a closed subset of an affine scheme is an fppf sheaf. -/
theorem affineCompletionAlong_isSheaf {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A))) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (affineCompletionAlong structureHom T) := by
  letI : Scheme.fppfPrecoverage.HasIsos :=
    { mem_coverings_of_isIso := fun f ↦ Scheme.Hom.singleton_mem_fppfPrecoverage f }
  let F : Subfunctor (yoneda.obj (Over.mk structureHom)) :=
    { obj := fun U ↦ {x | mapsInto structureHom T x}
      map := fun f _ hx ↦ mapsInto_map structureHom f hx }
  change Presheaf.IsSheaf (Scheme.fppfTopology.over S) F.toFunctor
  rw [isSheaf_iff_isSheaf_of_type]
  apply (F.isSheaf_iff (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)).mpr
  intro U x hx
  rw [GrothendieckTopology.mem_over_iff] at hx
  obtain ⟨R, hR, hRle⟩ :=
    Scheme.fppfPrecoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.mp hx
  rintro _ ⟨p, rfl⟩
  have hsurj := hR.1
  rw [Scheme.jointlySurjectivePrecoverage,
    Presieve.mem_comap_jointlySurjectivePrecoverage_iff] at hsurj
  obtain ⟨Z, k, hk, q, hq⟩ := hsurj p
  obtain ⟨W, f, g, hf, heq⟩ := hRle _ _ hk
  have hfx : mapsInto structureHom T ((yoneda.obj (Over.mk structureHom)).map f.op x) := hf
  apply hfx
  refine ⟨g q, ?_⟩
  change x.left (f.left (g q)) = x.left p
  exact congrArg x.left
    ((congrArg (fun h : Z ⟶ (unop U).left ↦ h q) heq.symm).trans hq)

/-- Every section of a quotient-power stage maps into the zero locus of the ideal. -/
theorem powerStage_mapsInto {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ)
    (U : (Over S)ᵒᵖ) (sectionPoint : (yoneda.obj (powerStage structureHom I n)).obj U) :
    mapsInto structureHom (zeroLocusCloseds I)
      ((yoneda.map (powerStageToSpec structureHom I n)).app U sectionPoint) := by
  rintro _ ⟨p, rfl⟩
  change I ≤ (PrimeSpectrum.comap (Ideal.Quotient.mk (I ^ (n + 1)))
    (sectionPoint.left p)).asIdeal
  intro a ha
  change Ideal.Quotient.mk (I ^ (n + 1)) a ∈ (sectionPoint.left p).asIdeal
  apply (sectionPoint.left p).isPrime.mem_of_pow_mem (n + 1)
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha (n + 1))]
  exact Ideal.zero_mem _

/-- A quotient-power section gives a section of the completion along the zero locus. -/
def powerStageιApp {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ) (U : (Over S)ᵒᵖ) :
    (yoneda.obj (powerStage structureHom I n)).obj U ⟶
      affineCompletionAlongObj structureHom (zeroLocusCloseds I) U :=
  TypeCat.ofHom fun sectionPoint ↦
    ⟨(yoneda.map (powerStageToSpec structureHom I n)).app U sectionPoint,
      powerStage_mapsInto structureHom I n U sectionPoint⟩

/-- The quotient-power section maps commute with precomposition. -/
theorem powerStageιApp_naturality {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ)
    {U V : (Over S)ᵒᵖ} (testHom : U ⟶ V) :
    (yoneda.obj (powerStage structureHom I n)).map testHom ≫
        powerStageιApp structureHom I n V =
      powerStageιApp structureHom I n U ≫
        (affineCompletionAlong structureHom (zeroLocusCloseds I)).map testHom := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change (testHom.unop ≫ x) ≫ powerStageToSpec structureHom I n =
    testHom.unop ≫ (x ≫ powerStageToSpec structureHom I n)
  exact Category.assoc _ _ _

/-- The map from a quotient power stage to the completion along its zero locus. -/
def powerStageι {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ) :
    yoneda.obj (powerStage structureHom I n) ⟶
      affineCompletionAlong structureHom (zeroLocusCloseds I) where
  app U := powerStageιApp structureHom I n U
  naturality _ _ testHom := powerStageιApp_naturality structureHom I n testHom

/-- The underlying section of `powerStageι` is the Yoneda image of the stage map. -/
theorem powerStageι_app {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ)
    (U : (Over S)ᵒᵖ) (f : (yoneda.obj (powerStage structureHom I n)).obj U) :
    (affineCompletionAlong.ι structureHom (zeroLocusCloseds I)).app U
        ((powerStageι structureHom I n).app U f) =
      (yoneda.map (powerStageToSpec structureHom I n)).app U f :=
  rfl

/-- The quotient-power maps into the completion commute with stage transitions. -/
theorem powerCocone_naturality {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) {m n : ℕ} (transitionHom : m ⟶ n) :
    (powerThickenings structureHom I ⋙ yoneda).map transitionHom ≫
        powerStageι structureHom I n = powerStageι structureHom I m := by
  ext U x
  apply Subtype.ext
  change (x ≫ (powerThickenings structureHom I).map transitionHom) ≫
      powerStageToSpec structureHom I n = x ≫ powerStageToSpec structureHom I m
  rw [Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (Nat.succ_le_succ (leOfHom transitionHom))))) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))) = _
  rw [← Spec.map_comp]
  rfl

/-- The cocone of quotient power stages valued in the completion along `V(I)`. -/
def powerCocone {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) :
    Cocone (powerThickenings structureHom I ⋙ yoneda) where
  pt := affineCompletionAlong structureHom (zeroLocusCloseds I)
  ι := { app n := powerStageι structureHom I n
         naturality := fun _ _ transitionHom ↦ powerCocone_naturality structureHom I transitionHom }

/-- Components of `powerCocone` are the maps `powerStageι`. -/
theorem powerCocone_ι {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ) :
    (powerCocone structureHom I).ι.app n = powerStageι structureHom I n :=
  rfl

/-- The presheaf comparison from the power-stage colimit to the completion. -/
def toCompletionAlong {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) :
    spfAdicCompletion structureHom I ⟶
      affineCompletionAlong structureHom (zeroLocusCloseds I) :=
  colimit.desc (powerThickenings structureHom I ⋙ yoneda)
    (powerCocone structureHom I)

/-- The comparison restricts to `powerStageι` on every stage. -/
theorem toCompletionAlong_ι {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (n : ℕ) :
    spfAdicCompletionι structureHom I n ≫ toCompletionAlong structureHom I =
      powerStageι structureHom I n :=
  by
  exact colimit.ι_desc (powerCocone structureHom I) n

/-- The presheaf comparison is bijective on quasi-compact test schemes. -/
def toCompletionAlong.BijectiveOnQuasiCompact {S : Scheme.{u}} {A : Type u}
    [CommRing A] (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) : Prop :=
  ∀ (U : Over S) [CompactSpace U.left],
    Function.Bijective ((toCompletionAlong structureHom I).app (op U))

/-- The quasi-compact bijectivity predicate unfolds to componentwise bijectivity. -/
theorem toCompletionAlong.bijectiveOnQuasiCompact_iff {S : Scheme.{u}}
    {A : Type u} [CommRing A] (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) :
    toCompletionAlong.BijectiveOnQuasiCompact structureHom I ↔
      ∀ (U : Over S) [CompactSpace U.left],
        Function.Bijective ((toCompletionAlong structureHom I).app (op U)) :=
  Iff.rfl

/-- The comparison is bijective on affine test schemes under finite generation. -/
theorem toCompletionAlong.bijective_app_of_isAffine {S : Scheme.{u}}
    {A : Type u} [CommRing A] (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    (hI : I.FG) {U : Over S} [IsAffine U.left] :
    Function.Bijective ((toCompletionAlong structureHom I).app (op U)) :=
  sorry

/-- The fppf sheafification of the quotient-power presheaf colimit. -/
def spfAdicCompletionSheaf {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type u)).obj
    (spfAdicCompletion structureHom I)

/-- The fppf sheafification of the completion along `V(I)`. -/
def affineCompletionAlongSheaf {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (T : Closeds (Spec (.of A)))
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    Sheaf (Scheme.fppfTopology.over S) (Type u) :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type u)).obj
    (affineCompletionAlong structureHom T)

/-- The sheafified comparison between the power-stage spectrum and completion. -/
def sheafifiedToCompletionAlong {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    spfAdicCompletionSheaf structureHom I ⟶
      affineCompletionAlongSheaf structureHom (zeroLocusCloseds I) :=
  (presheafToSheaf (Scheme.fppfTopology.over S) (Type u)).map
    (toCompletionAlong structureHom I)

/-- Finite generation identifies the sheafified power-stage spectrum with the
formal completion along `V(I)`. -/
theorem isIso_sheafifiedToCompletionAlong_of_fg {S : Scheme.{u}} {A : Type u}
    [CommRing A] (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (hI : I.FG)
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    IsIso (sheafifiedToCompletionAlong structureHom I) :=
  sorry

/-- The canonical structure morphism of the spectrum of the completed ring. -/
def completionStructureHom {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) :
    Spec (.of (AdicCompletion.WithLimitTopology I)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap A (AdicCompletion.WithLimitTopology I))) ≫
    structureHom

/-- A weak-ideal quotient of the completed ring maps to the original affine scheme
via the completion algebra map followed by the quotient map. -/
def completedStageToSpec {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    (J : WeakIdealOfDefinition (AdicCompletion.WithLimitTopology I)) :
    stage (AdicCompletion.WithLimitTopology I) (completionStructureHom structureHom I) J ⟶
      Over.mk structureHom :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    ((Ideal.Quotient.mk J.ideal).comp (algebraMap A (AdicCompletion.WithLimitTopology I)))))
    ((congrArg (fun affineHom ↦ affineHom ≫ structureHom)
      (Spec.map_comp (CommRingCat.ofHom (algebraMap A (AdicCompletion.WithLimitTopology I)))
        (CommRingCat.ofHom (Ideal.Quotient.mk J.ideal)))).trans
      (Category.assoc _ _ structureHom))

/-- Each element of the original ideal tends to zero under powers in the
inverse-limit completion, since it does so in every discrete quotient. -/
theorem completion_algebraMap_isTopologicallyNilpotent {A : Type u} [CommRing A]
    (I : Ideal A) {a : A} (ha : a ∈ I) :
    IsTopologicallyNilpotent (algebraMap A (AdicCompletion.WithLimitTopology I) a) := by
  letI (n : ℕ) : TopologicalSpace (A ⧸ (I ^ n • ⊤ : Submodule A A)) := ⊥
  change Filter.Tendsto _ _ (@nhds _ (TopologicalSpace.induced
    (fun (x : AdicCompletion.WithLimitTopology I) ↦ x.val) inferInstance) 0)
  rw [nhds_induced, Filter.tendsto_comap_iff]
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_atTop_of_eventually_const (i₀ := n)
  intro m hm
  change Ideal.Quotient.mk (I ^ n • ⊤ : Ideal A) (a ^ m) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa only [smul_eq_mul, Ideal.mul_top] using
    (Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow ha m))

/-- Sections of a weak-ideal quotient of the completion land in the original zero locus. -/
theorem completedStage_mapsInto {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    (J : WeakIdealOfDefinition (AdicCompletion.WithLimitTopology I)) (U : (Over S)ᵒᵖ)
    (sectionPoint : (yoneda.obj (stage (AdicCompletion.WithLimitTopology I)
      (completionStructureHom structureHom I) J)).obj U) :
    mapsInto structureHom (zeroLocusCloseds I)
      ((yoneda.map (completedStageToSpec structureHom I J)).app U sectionPoint) := by
  rintro _ ⟨p, rfl⟩
  change I ≤ (PrimeSpectrum.comap
    ((Ideal.Quotient.mk J.ideal).comp (algebraMap A (AdicCompletion.WithLimitTopology I)))
    (sectionPoint.left p)).asIdeal
  intro a ha
  obtain ⟨n, hn⟩ := (completion_algebraMap_isTopologicallyNilpotent I ha).exists_pow_mem_of_mem_nhds (J.property.1.mem_nhds J.ideal.zero_mem)
  change Ideal.Quotient.mk J.ideal (algebraMap A (AdicCompletion.WithLimitTopology I) a) ∈
    (sectionPoint.left p).asIdeal
  apply (sectionPoint.left p).isPrime.mem_of_pow_mem n
  rw [← map_pow]
  have hz : Ideal.Quotient.mk J.ideal
      ((algebraMap A (AdicCompletion.WithLimitTopology I)) a ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hn
  exact hz.symm ▸ (sectionPoint.left p).asIdeal.zero_mem

/-- A section of a completed-ring quotient yields a landing section of the completion. -/
def completedStageιApp {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    (J : WeakIdealOfDefinition (AdicCompletion.WithLimitTopology I)) (U : (Over S)ᵒᵖ) :
    (yoneda.obj (stage (AdicCompletion.WithLimitTopology I)
      (completionStructureHom structureHom I) J)).obj U ⟶
        affineCompletionAlongObj structureHom (zeroLocusCloseds I) U :=
  TypeCat.ofHom fun sectionPoint ↦
    ⟨(yoneda.map (completedStageToSpec structureHom I J)).app U sectionPoint,
      completedStage_mapsInto structureHom I J U sectionPoint⟩

/-- The completed-ring landing sections commute with precomposition. -/
theorem completedStageιApp_naturality {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    (J : WeakIdealOfDefinition (AdicCompletion.WithLimitTopology I))
    {U V : (Over S)ᵒᵖ} (testHom : U ⟶ V) :
    (yoneda.obj (stage (AdicCompletion.WithLimitTopology I)
      (completionStructureHom structureHom I) J)).map testHom ≫
        completedStageιApp structureHom I J V =
      completedStageιApp structureHom I J U ≫
        (affineCompletionAlong structureHom (zeroLocusCloseds I)).map testHom := by
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change (testHom.unop ≫ x) ≫ completedStageToSpec structureHom I J =
    testHom.unop ≫ (x ≫ completedStageToSpec structureHom I J)
  exact Category.assoc _ _ _

/-- The natural landing map from a completed-ring quotient stage to the completion. -/
def completedStageι {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    (J : WeakIdealOfDefinition (AdicCompletion.WithLimitTopology I)) :
    yoneda.obj (stage (AdicCompletion.WithLimitTopology I)
      (completionStructureHom structureHom I) J) ⟶
        affineCompletionAlong structureHom (zeroLocusCloseds I) where
  app U := completedStageιApp structureHom I J U
  naturality _ _ testHom := completedStageιApp_naturality structureHom I J testHom

/-- The completed-ring landing maps commute with weak-ideal quotient transitions. -/
theorem completedCocone_naturality {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    {J K : WeakIdealOfDefinition (AdicCompletion.WithLimitTopology I)} (transitionHom : J ⟶ K) :
    (thickenings (AdicCompletion.WithLimitTopology I)
      (completionStructureHom structureHom I) ⋙ yoneda).map transitionHom ≫
        completedStageι structureHom I K = completedStageι structureHom I J := by
  ext U x
  apply Subtype.ext
  change (x ≫ (thickenings (AdicCompletion.WithLimitTopology I)
      (completionStructureHom structureHom I)).map transitionHom) ≫
      completedStageToSpec structureHom I K = x ≫ completedStageToSpec structureHom I J
  rw [Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
      (leOfHom transitionHom : K.ideal ≤ J.ideal))) ≫
      Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk K.ideal).comp
        (algebraMap A (AdicCompletion.WithLimitTopology I)))) = _
  rw [← Spec.map_comp]
  rfl

/-- The canonical cocone of completed-ring quotient spectra in the completion along `V(I)`. -/
def completedCocone {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) :
    Cocone (thickenings (AdicCompletion.WithLimitTopology I)
      (completionStructureHom structureHom I) ⋙ yoneda) where
  pt := affineCompletionAlong structureHom (zeroLocusCloseds I)
  ι := { app J := completedStageι structureHom I J
         naturality := fun _ _ transitionHom ↦
           completedCocone_naturality structureHom I transitionHom }

/-- The canonical comparison from the formal spectrum of the completed ring to
the completion along the original ideal's zero locus. -/
def completionSpfToCompletionAlong {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    spf (AdicCompletion.WithLimitTopology I) (completionStructureHom structureHom I) ⟶
      affineCompletionAlongSheaf structureHom (zeroLocusCloseds I) :=
  (spf_iso_sheafify_presheafColimit (AdicCompletion.WithLimitTopology I)
    (completionStructureHom structureHom I)).hom ≫
      (presheafToSheaf (Scheme.fppfTopology.over S) (Type u)).map
        (colimit.desc _ (completedCocone structureHom I))

/-- The completed-ring comparison restricts to the sheafified landing map on each stage. -/
theorem completionSpfToCompletionAlong_ι {S : Scheme.{u}} {A : Type u} [CommRing A]
    (structureHom : Spec (.of A) ⟶ S) (I : Ideal A)
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)]
    (J : WeakIdealOfDefinition (AdicCompletion.WithLimitTopology I)) :
    spfι (AdicCompletion.WithLimitTopology I) (completionStructureHom structureHom I) J ≫
        completionSpfToCompletionAlong structureHom I =
      (presheafToSheaf (Scheme.fppfTopology.over S) (Type u)).map
        (completedStageι structureHom I J) := by
  let F := thickenings (AdicCompletion.WithLimitTopology I)
    (completionStructureHom structureHom I) ⋙ yoneda
  let G := presheafToSheaf (Scheme.fppfTopology.over S) (Type u)
  change colimit.ι (F ⋙ G) J ≫ ((preservesColimitIso G F).inv ≫
      G.map (colimit.desc F (completedCocone structureHom I))) = _
  rw [ι_preservesColimitIso_inv_assoc]
  exact (G.map_comp (colimit.ι F J)
    (colimit.desc F (completedCocone structureHom I))).symm.trans
      (congrArg G.map (colimit.ι_desc (completedCocone structureHom I) J))

/-- For a finitely generated ideal, the formal spectrum of the completed ring is
canonically isomorphic to completion along the ideal's zero locus. -/
theorem isIso_completionSpfToCompletionAlong_of_fg {S : Scheme.{u}} {A : Type u}
    [CommRing A] (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (hI : I.FG)
    [HasWeakSheafify (Scheme.fppfTopology.over S) (Type u)] :
    IsIso (completionSpfToCompletionAlong structureHom I) := sorry

/-- The completion along a closed subset with compact-open complement is adic*. -/
theorem isAdicStar_completionAlong_of_isCompact_compl {S : Scheme.{u}}
    {A : Type u} [CommRing A] (structureHom : Spec (.of A) ⟶ S)
    (T : Closeds (Spec (.of A)))
    (hT : IsCompact (T : Set (Spec (.of A)))ᶜ) :
    FormalAlgebraicSpace.IsAdicStarAffine (affineCompletionAlong structureHom T) :=
  sorry

/-- For a finitely generated ideal, the power-stage comparison is bijective on
quasi-compact test schemes. -/
theorem bijective_toCompletionAlong_app {S : Scheme.{u}} {A : Type u}
    [CommRing A] (structureHom : Spec (.of A) ⟶ S) (I : Ideal A) (hI : I.FG) :
    toCompletionAlong.BijectiveOnQuasiCompact structureHom I := sorry

/-- The completion along a closed subset of a Noetherian affine scheme is
Noetherian. -/
theorem isNoetherian_completionAlong {S : Scheme.{u}} {A : Type u} [CommRing A]
    [IsNoetherian (Spec (.of A))] (structureHom : Spec (.of A) ⟶ S)
    (T : Closeds (Spec (.of A))) :
    FormalAlgebraicSpace.IsNoetherianAffine (affineCompletionAlong structureHom T) :=
  sorry

end AlgebraicGeometry.AffineFormalAlgebraicSpace
