module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Basic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Types
public import ReasLib.AlgebraicGeometry.FormalSpectrum.PowerStages

/-!
# Formal spectra of complete discrete valuation rings

The formal spectrum of a complete discrete valuation ring `R` over a scheme `S`
is the fppf sheaf associated to the Yoneda colimit of the affine thickenings
`Spec(R ⧸ m_R^{n+1})`: a `T`-point is a morphism `T ⟶ Spec(R)` over `S` that
fppf-locally factors through some infinitesimal neighbourhood of the closed
point. An extension of complete discrete valuation rings induces a morphism of
these sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits IsLocalRing
open AlgebraicGeometry.AffineFormalAlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

/-- A morphism `T ⟶ Spec(R)` over `S` fppf-locally factors through some
infinitesimal neighbourhood `Spec(R ⧸ m_R^{n+1})`. -/
def fppfLocallyFactorsThroughDvrStage (R : Type u) [CommRing R] [IsLocalRing R]
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) {T : Over S}
    (f : T ⟶ Over.mk structureHom) : Prop :=
  ∃ (ι : Type u) (cover : ι → Over S) (π : (i : ι) → cover i ⟶ T),
    Sieve.ofArrows cover π ∈ Scheme.fppfTopology.over S T ∧
      ∀ i, ∃ n, ∃ g : cover i ⟶ powerStage structureHom (maximalIdeal R) n,
        g ≫ powerStageToSpec structureHom (maximalIdeal R) n = π i ≫ f

/-- A morphism locally factors through a maximal-ideal power stage precisely when it
admits an fppf covering on which such factorizations exist. -/
theorem fppfLocallyFactorsThroughDvrStage_iff (R : Type u) [CommRing R] [IsLocalRing R]
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) {T : Over S}
    (f : T ⟶ Over.mk structureHom) :
    fppfLocallyFactorsThroughDvrStage R structureHom f ↔
      ∃ (ι : Type u) (cover : ι → Over S) (π : (i : ι) → cover i ⟶ T),
        Sieve.ofArrows cover π ∈ Scheme.fppfTopology.over S T ∧
          ∀ i, ∃ n, ∃ g : cover i ⟶ powerStage structureHom (maximalIdeal R) n,
            g ≫ powerStageToSpec structureHom (maximalIdeal R) n = π i ≫ f :=
  Iff.rfl

/-- A morphism that factors through some maximal-ideal power stage fppf-locally factors through
a discrete valuation ring thickening. -/
theorem fppfLocallyFactorsThroughDvrStage.of_stage (R : Type u) [CommRing R]
    [IsLocalRing R] {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) {T : Over S}
    (n : ℕ) (g : T ⟶ powerStage structureHom (maximalIdeal R) n) :
    fppfLocallyFactorsThroughDvrStage R structureHom
      (g ≫ powerStageToSpec structureHom (maximalIdeal R) n) := by
  refine ⟨PUnit.{u + 1}, fun _ ↦ T, fun _ ↦ 𝟙 T, ?_, ?_⟩
  · have htop : Sieve.ofArrows (fun _ : PUnit.{u + 1} ↦ T) (fun _ ↦ 𝟙 T) = ⊤ :=
      Sieve.id_mem_iff_eq_top.mp (Sieve.ofArrows_mk _ _ PUnit.unit)
    rw [htop]
    exact (Scheme.fppfTopology.over S).top_mem T
  · intro i
    exact ⟨n, g, (Category.id_comp _).symm⟩

/-- Fppf-local factoring through a discrete valuation ring thickening is stable
under precomposition in `Over S`. -/
theorem fppfLocallyFactorsThroughDvrStage_map (R : Type u) [CommRing R]
    [IsLocalRing R] {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S)
    {T₁ T₂ : (Over S)ᵒᵖ} (h : T₁ ⟶ T₂) {f : T₁.unop ⟶ Over.mk structureHom}
    (hf : fppfLocallyFactorsThroughDvrStage R structureHom f) :
    fppfLocallyFactorsThroughDvrStage R structureHom (h.unop ≫ f) := by
  rcases hf with ⟨ι, cover, π, hcover, hf⟩
  refine ⟨ι, (fun i ↦ pullback h.unop (π i)),
    (fun i ↦ pullback.fst _ _), ?_, ?_⟩
  · rw [Sieve.ofArrows_eq_pullback_of_isPullback π
      (fun i ↦ IsPullback.of_hasPullback h.unop (π i))]
    exact (Scheme.fppfTopology.over S).pullback_stable h.unop hcover
  · intro i
    rcases hf i with ⟨n, g, hg⟩
    refine ⟨n, pullback.snd h.unop (π i) ≫ g, ?_⟩
    rw [Category.assoc, hg, ← Category.assoc, ← pullback.condition, Category.assoc]

/-- Local factorizations on an fppf covering compose to a local factorization. -/
theorem fppfLocallyFactorsThroughDvrStage.of_cover (R : Type u) [CommRing R]
    [IsLocalRing R] {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S)
    {T : Over S} (f : T ⟶ Over.mk structureHom) {ι : Type u} (cover : ι → Over S)
    (π : (i : ι) → cover i ⟶ T)
    (hcover : Sieve.ofArrows cover π ∈ Scheme.fppfTopology.over S T)
    (hf : ∀ i, fppfLocallyFactorsThroughDvrStage R structureHom (π i ≫ f)) :
    fppfLocallyFactorsThroughDvrStage R structureHom f := by
  choose κ V ρ hV hg using hf
  refine ⟨Σ i, κ i, (fun p ↦ V p.1 p.2), (fun p ↦ ρ p.1 p.2 ≫ π p.1), ?_, ?_⟩
  · have h := (Scheme.fppfTopology.over S).bindOfArrows hcover hV
    rwa [Presieve.bindOfArrows_ofArrows] at h
  · rintro ⟨i, j⟩
    obtain ⟨n, g, h⟩ := hg i j
    exact ⟨n, g, h.trans (Category.assoc _ _ _).symm⟩

/-- The formal spectrum of a complete discrete valuation ring over `S`, as the
fppf sheaf of morphisms to `Spec(R)` that locally factor through some
`Spec(R ⧸ m_R^{n+1})`. -/
def spf (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsCompleteLocalRing R] {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    (Over S)ᵒᵖ ⥤ Type u where
  obj T :=
    { f : T.unop ⟶ Over.mk structureHom //
      fppfLocallyFactorsThroughDvrStage R structureHom f }
  map {T₁ T₂} h :=
    TypeCat.ofHom fun f ↦
      ⟨h.unop ≫ f.val, fppfLocallyFactorsThroughDvrStage_map R structureHom h f.property⟩
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    exact Category.id_comp f.val
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    exact Category.assoc k.unop h.unop f.val

/-- Sections of `spf R structureHom` over `T` are morphisms `T ⟶ Spec(R)` over
`S` that fppf-locally factor through some infinitesimal neighbourhood. -/
theorem spf_obj (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsCompleteLocalRing R] {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S)
    (T : (Over S)ᵒᵖ) :
    (spf R structureHom).obj T =
      { f : T.unop ⟶ Over.mk structureHom //
        fppfLocallyFactorsThroughDvrStage R structureHom f } :=
  rfl

/-- The comparison from the `n`-th Yoneda thickening into the sheafy formal
spectrum. -/
def dvrStageι (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsCompleteLocalRing R] (n : ℕ) {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    yoneda.obj (powerStage structureHom (maximalIdeal R) n) ⟶ spf R structureHom where
  app T :=
    TypeCat.ofHom fun (g : T.unop ⟶ powerStage structureHom (maximalIdeal R) n) ↦
      ⟨g ≫ powerStageToSpec structureHom (maximalIdeal R) n,
        fppfLocallyFactorsThroughDvrStage.of_stage R structureHom n g⟩
  naturality := by
    intro T₁ T₂ h
    ext g
    apply Subtype.ext
    exact Category.assoc _ _ _

/-- The comparison `dvrStageι` composes a map into the `n`-th thickening with
the quotient-induced morphism to `Spec(R)`. -/
theorem dvrStageι_app (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] (n : ℕ) {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) (T : (Over S)ᵒᵖ)
    (g : T.unop ⟶ powerStage structureHom (maximalIdeal R) n) :
    ((dvrStageι R n structureHom).app T g).val = g ≫ powerStageToSpec structureHom (maximalIdeal R) n :=
  rfl

/-- The sheafification unit from the Yoneda colimit of thickenings to `spf`. -/
def spfPresheafToSpf (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    spfAdicCompletion structureHom (maximalIdeal R) ⟶ spf R structureHom :=
  colimit.desc (powerThickenings structureHom (maximalIdeal R) ⋙ yoneda)
    { pt := spf R structureHom
      ι := { app := fun n ↦ dvrStageι R n structureHom
             naturality := by
               intro m n f
               ext T g
               apply Subtype.ext
               have htrans : (powerThickenings structureHom (maximalIdeal R)).map f ≫
                   powerStageToSpec structureHom (maximalIdeal R) n =
                   powerStageToSpec structureHom (maximalIdeal R) m := by
                 apply Over.OverMorphism.ext
                 change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor _)) ≫
                     Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) = _
                 rw [← Spec.map_comp]
                 rfl
               exact (Category.assoc _ _ _).trans
                 (congrArg (fun k ↦ g ≫ k) htrans) } }

/-- The sheafification unit restricts to `dvrStageι` on each thickening. -/
theorem spfPresheafToSpf_fac (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] (n : ℕ) {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    colimit.ι (powerThickenings structureHom (maximalIdeal R) ⋙ yoneda) n ≫
        spfPresheafToSpf R structureHom =
      dvrStageι R n structureHom := by
  exact colimit.ι_desc _ n

/-- The sheafification unit `spfPresheafToSpf` is fppf-locally surjective. -/
instance spfPresheafToSpf_isLocallySurjective (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S)
      (spfPresheafToSpf R structureHom) := by
  constructor
  intro T f
  rcases f.property with ⟨ι, cover, π, hcover, hf⟩
  apply (Scheme.fppfTopology.over S).superset_covering _ hcover
  rw [Sieve.generate_le_iff]
  rintro V k ⟨i⟩
  rcases hf i with ⟨n, g, hg⟩
  refine ⟨(colimit.ι (powerThickenings structureHom (maximalIdeal R) ⋙ yoneda) n).app _ g, ?_⟩
  have hfac := congrArg (fun α ↦ α.app (Opposite.op (cover i)) g)
    (spfPresheafToSpf_fac R n structureHom)
  apply Subtype.ext
  exact (congrArg Subtype.val hfac).trans hg

/-- The quotient transitions commute with the maps to the original spectrum. -/
private theorem powerStageToSpec_naturality {A : Type u} [CommRing A]
    {S : Scheme.{u}} (a : Spec (.of A) ⟶ S) (I : Ideal A)
    {m n : ℕ} (f : m ⟶ n) :
    (powerThickenings a I).map f ≫ powerStageToSpec a I n =
      powerStageToSpec a I m := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor _)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) = _
  rw [← Spec.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The sheafification unit `spfPresheafToSpf` is fppf-locally injective. -/
instance spfPresheafToSpf_isLocallyInjective (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S)
      (spfPresheafToSpf R structureHom) := by
  apply Presheaf.isLocallyInjective_of_injective
  intro T x y h
  let D := powerThickenings structureHom (maximalIdeal R) ⋙ yoneda
  have hc := isColimitOfPreserves ((evaluation _ _).obj T) (colimit.isColimit D)
  rcases Types.jointly_surjective_of_isColimit hc x with ⟨n, g, rfl⟩
  rcases Types.jointly_surjective_of_isColimit hc y with ⟨m, k, rfl⟩
  have hfac (i : ℕ) (z : T.unop ⟶ powerStage structureHom (maximalIdeal R) i) :
      (spfPresheafToSpf R structureHom).app T ((colimit.ι D i).app T z) =
        (dvrStageι R i structureHom).app T z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (spfPresheafToSpf_fac R i structureHom) T) z
  change (spfPresheafToSpf R structureHom).app T ((colimit.ι D n).app T g) =
    (spfPresheafToSpf R structureHom).app T ((colimit.ι D m).app T k) at h
  rw [hfac, hfac] at h
  have hval := congrArg Subtype.val h
  let a : n ⟶ max n m := homOfLE (Nat.le_max_left n m)
  let b : m ⟶ max n m := homOfLE (Nat.le_max_right n m)
  haveI : IsClosedImmersion
      (powerStageToSpec structureHom (maximalIdeal R) (max n m)).left := by
    change IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (max n m + 1)))))
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  haveI : Mono (powerStageToSpec structureHom (maximalIdeal R) (max n m)) :=
    Over.mono_of_mono_left _
  have hcommon : g ≫ (powerThickenings structureHom (maximalIdeal R)).map a =
      k ≫ (powerThickenings structureHom (maximalIdeal R)).map b := by
    apply (cancel_mono (powerStageToSpec structureHom (maximalIdeal R) (max n m))).mp
    change g ≫ powerStageToSpec structureHom (maximalIdeal R) n =
      k ≫ powerStageToSpec structureHom (maximalIdeal R) m at hval
    rw [Category.assoc, Category.assoc, powerStageToSpec_naturality,
      powerStageToSpec_naturality]
    exact hval
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w D a) T) g
  have hb := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w D b) T) k
  exact ha.symm.trans ((congrArg (fun z ↦ (colimit.ι D (max n m)).app T z) hcommon).trans hb)

/-- `spf R structureHom` is a sheaf for the big fppf topology on `Over S`. -/
theorem spf_isSheaf (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsCompleteLocalRing R] {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) (spf R structureHom) := by
  let G : Subfunctor (yoneda.obj (Over.mk structureHom)) :=
    { obj := fun T ↦ { f | fppfLocallyFactorsThroughDvrStage R structureHom f }
      map := fun h _ hf ↦ fppfLocallyFactorsThroughDvrStage_map R structureHom h hf }
  change Presheaf.IsSheaf (Scheme.fppfTopology.over S) G.toFunctor
  rw [isSheaf_iff_isSheaf_of_type]
  apply (G.isSheaf_iff ((isSheaf_iff_isSheaf_of_type _ _).mp
    (AlgebraicSpace.ofOver_isSheaf (Over.mk structureHom)))).mpr
  intro T f hf
  letI : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsMultiplicative :=
    { toContainsIdentities := ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩⟩
      toIsStableUnderComposition := inferInstance }
  obtain ⟨𝒰, h𝒰, hle⟩ := (Scheme.mem_overGrothendieckTopology
    (P := @Flat ⊓ @LocallyOfFinitePresentation) T.unop (G.sieveOfSection f)).mp hf
  letI := h𝒰
  apply fppfLocallyFactorsThroughDvrStage.of_cover R structureHom f
    (fun i ↦ (𝒰.X i).asOver S) (fun i ↦ (𝒰.f i).asOver S)
  · apply (Scheme.mem_overGrothendieckTopology
      (P := @Flat ⊓ @LocallyOfFinitePresentation) T.unop _).mpr
    exact ⟨𝒰, h𝒰, Sieve.le_generate _⟩
  · intro i
    exact hle _ _ ⟨i⟩

/-- The thickening diagram of a complete discrete valuation ring is a directed
affine thickening colimit of its formal spectrum. -/
instance instIsDirectedAffineThickeningColimit_spf (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    IsDirectedAffineThickeningColimit (powerThickenings structureHom (maximalIdeal R)) (spf R structureHom) := by
  refine ⟨?_, ?_, spf_isSheaf R structureHom, ?_⟩
  · intro n
    change AlgebraicGeometry.IsAffine (Spec (.of (R ⧸ maximalIdeal R ^ (n + 1))))
    infer_instance
  · intro m n f
    exact powerThickenings_map_isThickening structureHom (maximalIdeal R) f
  · exact ⟨colimit.cocone (powerThickenings structureHom (maximalIdeal R) ⋙ yoneda),
      spfPresheafToSpf R structureHom, ⟨colimit.isColimit _⟩,
      spfPresheafToSpf_isLocallySurjective R structureHom,
      spfPresheafToSpf_isLocallyInjective R structureHom⟩

set_option backward.isDefEq.respectTransparency false in
/-- The disjoint union of the power stages covers `spf`, with a representable relation
given by its fibre product over `Spec(R)`. -/
theorem spf_exists_presentation (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    ∃ (U V : Over S) (π : yoneda.obj U ⟶ spf R structureHom)
      (σ : yoneda.obj V ⟶ pullback π π),
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) π ∧
        Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) σ := by
  let X := fun n : ULift.{u} ℕ ↦ (powerStage structureHom (maximalIdeal R) n.down).left
  let a : (∐ X) ⟶ Spec (.of R) :=
    Sigma.desc fun n ↦ (powerStageToSpec structureHom (maximalIdeal R) n.down).left
  let U : Over S := Over.mk (a ≫ structureHom)
  let b : U ⟶ Over.mk structureHom := Over.homMk a rfl
  have hι (n : ULift.{u} ℕ) : Sigma.ι X n ≫ a =
      (powerStageToSpec structureHom (maximalIdeal R) n.down).left := by
    exact Sigma.ι_desc _ _
  let ιU (n : ULift.{u} ℕ) : powerStage structureHom (maximalIdeal R) n.down ⟶ U :=
    Over.homMk (Sigma.ι X n) (by
      dsimp [U]
      rw [← Category.assoc, hι]
      exact (powerStageToSpec structureHom (maximalIdeal R) n.down).w)
  have hιb (n : ULift.{u} ℕ) : ιU n ≫ b = powerStageToSpec structureHom (maximalIdeal R) n.down := by
    apply Over.OverMorphism.ext
    exact hι n
  have hcover : Sieve.ofArrows _ ιU ∈ Scheme.fppfTopology.over S U := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage)
      _ (AlgebraicGeometry.sigmaOpenCover X).mem_grothendieckTopology
  have hb : fppfLocallyFactorsThroughDvrStage R structureHom b :=
    ⟨ULift.{u} ℕ, _, ιU, hcover, fun n ↦ ⟨n.down, 𝟙 _, by simpa using (hιb n).symm⟩⟩
  let π : yoneda.obj U ⟶ spf R structureHom := yonedaEquiv.symm ⟨b, hb⟩
  have hπ (T : (Over S)ᵒᵖ) (g : T.unop ⟶ U) : (π.app T g).val = g ≫ b := rfl
  have hsurj : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) π := by
    constructor
    intro T f
    obtain ⟨κ, W, ρ, hW, hg⟩ := f.property
    apply (Scheme.fppfTopology.over S).superset_covering _ hW
    rw [Sieve.generate_le_iff]
    rintro V k ⟨i⟩
    obtain ⟨n, g, h⟩ := hg i
    refine ⟨g ≫ ιU ⟨n⟩, ?_⟩
    apply Subtype.ext
    rw [hπ, Category.assoc, hιb]
    exact h
  let V := pullback b b
  have hrel : yoneda.map (pullback.fst b b) ≫ π =
      yoneda.map (pullback.snd b b) ≫ π := by
    ext T g
    apply Subtype.ext
    change (g ≫ pullback.fst b b) ≫ b = (g ≫ pullback.snd b b) ≫ b
    rw [Category.assoc, Category.assoc, pullback.condition]
  let σ : yoneda.obj V ⟶ pullback π π :=
    pullback.lift (yoneda.map (pullback.fst b b)) (yoneda.map (pullback.snd b b)) hrel
  refine ⟨U, V, π, σ, hsurj, ?_⟩
  apply Presheaf.isLocallySurjective_of_surjective
  intro T y
  let l := (pullback.fst π π).app T y
  let r := (pullback.snd π π).app T y
  have he : l ≫ b = r ≫ b := by
    exact congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := π) (g := π)) T) y)
  refine ⟨pullback.lift l r he, ?_⟩
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (σ ≫ pullback.fst π π).app T (pullback.lift l r he) = l
    simp [σ, yoneda_map_app]
  · apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (σ ≫ pullback.snd π π).app T (pullback.lift l r he) = r
    simp [σ, yoneda_map_app]

/-- The formal spectrum of a complete discrete valuation ring is a formal
algebraic space. -/
instance instSpf (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsCompleteLocalRing R] {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    IsFormalAlgebraicSpace (spf R structureHom) := by
  letI : IsDirected (ULift.{u} ℕ) (· ≤ ·) :=
    ⟨fun i j ↦ ⟨⟨max i.down j.down⟩, Nat.le_max_left _ _, Nat.le_max_right _ _⟩⟩
  let e := (ULift.orderIso : ULift.{u} ℕ ≃o ℕ).equivalence
  let D := e.functor ⋙ powerThickenings structureHom (maximalIdeal R)
  have hD : IsDirectedAffineThickeningColimit D (spf R structureHom) := by
    let h := instIsDirectedAffineThickeningColimit_spf R structureHom
    refine ⟨fun i ↦ h.isAffine_obj i.down,
      fun f ↦ h.isThickening_map (e.functor.map f), h.isSheaf, ?_⟩
    obtain ⟨c, η, ⟨hc⟩, hs, hi⟩ := h.exists_colimit
    exact ⟨c.whisker e.functor, η, ⟨hc.whiskerEquivalence e⟩, hs, hi⟩
  letI : AffineFormalAlgebraicSpace.IsAffine (spf R structureHom) :=
    ⟨⟨ULift.{u} ℕ, inferInstance, inferInstance, D, hD⟩,
      spf_exists_presentation R structureHom⟩
  exact AffineFormalAlgebraicSpace.IsAffine.instIsFormalAlgebraicSpace _

/-- The formal spectrum of a complete discrete valuation ring is a Noetherian
affine formal algebraic space. -/
instance instSpf_isNoetherianAffine (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    IsNoetherianAffine (spf R structureHom) := by
  letI : TopologicalSpace R := (maximalIdeal R).adicTopology
  letI : NonarchimedeanRing R := (maximalIdeal R).nonarchimedean
  letI : TopologicalRing.IsAdicRing R :=
    { exists_ideal_isAdicComplete := ⟨maximalIdeal R, rfl, inferInstance⟩ }
  have hdef : TopologicalRing.Ideal.IsIdealOfDefinition (maximalIdeal R) := by
    have h := (isAdic_iff (J := maximalIdeal R)).mp rfl
    exact ⟨by simpa using h.1 1, h.2, inferInstance, inferInstance⟩
  exact ⟨⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    maximalIdeal R, hdef, structureHom, inferInstance⟩⟩

/-- The formal spectrum of a complete discrete valuation ring is locally
Noetherian. -/
instance instSpf_isLocallyNoetherian (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    IsLocallyNoetherian (spf R structureHom) := by
  exact IsNoetherianAffine.instIsLocallyNoetherian _

/-- The morphism `Spec(R') ⟶ Spec(R)` over `S` induced by an algebra map. -/
def specOverMap (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom) ⟶
      Over.mk structureHom :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R R'))) rfl

/-- The underlying scheme morphism of `specOverMap` is `Spec.map` of the algebra
map. -/
theorem specOverMap_left (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    (specOverMap R R' structureHom).left =
      Spec.map (CommRingCat.ofHom (algebraMap R R')) :=
  rfl

/-- Fppf-local factoring through thickenings of `R'` implies the same after
composition with `specOverMap`. -/
theorem fppfLocallyFactorsThroughDvrStage_comp_specOverMap (R R' : Type u)
    [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) {T : Over S}
    {f : T ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom)}
    (hf : fppfLocallyFactorsThroughDvrStage R'
      (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom) f) :
    fppfLocallyFactorsThroughDvrStage R structureHom (f ≫ specOverMap R R' structureHom) := by
  rcases hf with ⟨ι, cover, π, hcover, hf⟩
  refine ⟨ι, cover, π, hcover, ?_⟩
  intro i
  rcases hf i with ⟨n, g, hg⟩
  have hpow : (maximalIdeal R ^ (n + 1)).map (algebraMap R R') ≤
      maximalIdeal R' ^ (n + 1) := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' (map_maximalIdeal_le (algebraMap R R')) _
  let q : R ⧸ maximalIdeal R ^ (n + 1) →+* R' ⧸ maximalIdeal R' ^ (n + 1) :=
    Ideal.quotientMap _ (algebraMap R R') (Ideal.map_le_iff_le_comap.mp hpow)
  have hq : Spec.map (CommRingCat.ofHom q) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R ^ (n + 1)))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (maximalIdeal R' ^ (n + 1)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  let k : powerStage (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom)
      (maximalIdeal R') n ⟶ powerStage structureHom (maximalIdeal R) n :=
    Over.homMk (Spec.map (CommRingCat.ofHom q)) (by
      change Spec.map (CommRingCat.ofHom q) ≫
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) ≫ structureHom) = _
      rw [← Category.assoc, hq, Category.assoc]
      rfl)
  have hk : k ≫ powerStageToSpec structureHom (maximalIdeal R) n =
      powerStageToSpec (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom)
        (maximalIdeal R') n ≫ specOverMap R R' structureHom := by
    apply Over.OverMorphism.ext
    exact hq
  exact ⟨n, g ≫ k, by rw [Category.assoc, hk, ← Category.assoc, hg, Category.assoc]⟩

/-- The morphism `Spf(R') ⟶ Spf(R)` induced by an extension of complete discrete
valuation rings, over the structure morphism of `Spec(R)`. -/
def spfMap (R R' : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsCompleteLocalRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [IsCompleteLocalRing R'] [Algebra R R'] [IsExtensionOfDiscreteValuationRings R R']
    {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    spf R' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom) ⟶
      spf R structureHom where
  app T :=
    TypeCat.ofHom fun f ↦
      ⟨f.val ≫ specOverMap R R' structureHom,
        fppfLocallyFactorsThroughDvrStage_comp_specOverMap R R' structureHom f.property⟩
  naturality := by
    intro T₁ T₂ h
    ext f
    apply Subtype.ext
    exact Category.assoc _ _ _

/-- `spfMap` is induced on sections by postcomposition with `specOverMap`. -/
theorem spfMap_app (R R' : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] [CommRing R'] [IsDomain R']
    [IsDiscreteValuationRing R'] [IsCompleteLocalRing R'] [Algebra R R']
    [IsExtensionOfDiscreteValuationRings R R'] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) (T : (Over S)ᵒᵖ)
    (f : (spf R' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom)).obj T) :
    ((spfMap R R' structureHom).app T f).val = f.val ≫ specOverMap R R' structureHom :=
  rfl

/-- The spectrum map of the identity algebra preserves each structure morphism. -/
theorem specMap_algebraMap_id (R : Type u) [CommRing R] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    Spec.map (CommRingCat.ofHom (algebraMap R R)) ≫ structureHom = structureHom := by
  change Spec.map (𝟙 (CommRingCat.of R)) ≫ structureHom = structureHom
  simp

/-- Changing only a structure morphism leaves the underlying scheme map unchanged. -/
private theorem eqToHom_overMk_left {S X : Scheme.{u}} {a b : X ⟶ S} (h : a = b) :
    (eqToHom (congrArg Over.mk h)).left = 𝟙 X := by
  cases h
  rfl

/-- Transport between formal spectra over equal structure morphisms transports the
underlying morphism in the over category. -/
private theorem spf_eqToHom_val (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsCompleteLocalRing R] {S : Scheme.{u}}
    {a b : Spec (.of R) ⟶ S} (h : a = b) (T : (Over S)ᵒᵖ)
    (x : (spf R a).obj T) :
    (((eqToHom (congrArg (spf R) h)).app T) x).val =
      x.val ≫ eqToHom (congrArg Over.mk h) := by
  cases h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The identity extension of a complete discrete valuation ring induces the
identity on formal spectra, after identifying the structure morphisms. -/
theorem spfMap_id (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsCompleteLocalRing R] {S : Scheme.{u}} (structureHom : Spec (.of R) ⟶ S) :
    spfMap R R structureHom =
      eqToHom (congrArg (spf R) (specMap_algebraMap_id R structureHom)) := by
  ext T f
  apply Subtype.ext
  change f.val ≫ specOverMap R R structureHom =
    (((eqToHom (congrArg (spf R) (specMap_algebraMap_id R structureHom))).app T) f).val
  rw [spf_eqToHom_val R (specMap_algebraMap_id R structureHom) T f]
  apply congrArg (fun k ↦ f.val ≫ k)
  apply Over.OverMorphism.ext
  rw [eqToHom_overMk_left (specMap_algebraMap_id R structureHom)]
  change Spec.map (𝟙 (CommRingCat.of R)) = 𝟙 _
  exact Spec.map_id _

/-- Spectrum maps of a tower of algebras compose compatibly with the base morphism. -/
theorem specMap_algebraMap_comp (R R' R'' : Type u) [CommRing R] [CommRing R'] [CommRing R'']
    [Algebra R R'] [Algebra R' R''] [Algebra R R''] [IsScalarTower R R' R''] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    Spec.map (CommRingCat.ofHom (algebraMap R R'')) ≫ structureHom =
      Spec.map (CommRingCat.ofHom (algebraMap R' R'')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom := by
  rw [← Category.assoc, ← Spec.map_comp]
  congr 2
  exact congrArg CommRingCat.ofHom (IsScalarTower.algebraMap_eq R R' R'')

set_option backward.isDefEq.respectTransparency false in
/-- Formal-spectrum maps induced by a tower of complete discrete valuation ring
extensions compose, after identifying the structure morphisms. -/
theorem spfMap_comp (R R' R'' : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsCompleteLocalRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [IsCompleteLocalRing R'] [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R'']
    [IsCompleteLocalRing R''] [Algebra R R'] [Algebra R' R''] [Algebra R R'']
    [IsScalarTower R R' R''] [IsExtensionOfDiscreteValuationRings R R']
    [IsExtensionOfDiscreteValuationRings R' R'']
    [IsExtensionOfDiscreteValuationRings R R''] {S : Scheme.{u}}
    (structureHom : Spec (.of R) ⟶ S) :
    spfMap R R'' structureHom =
      eqToHom (congrArg (spf R'') (specMap_algebraMap_comp R R' R'' structureHom)) ≫
        spfMap R' R'' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom) ≫
          spfMap R R' structureHom := by
  ext T f
  apply Subtype.ext
  change f.val ≫ specOverMap R R'' structureHom =
    ((((eqToHom (congrArg (spf R'')
      (specMap_algebraMap_comp R R' R'' structureHom))).app T) f).val ≫
      specOverMap R' R'' (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ structureHom)) ≫
        specOverMap R R' structureHom
  rw [spf_eqToHom_val R'' (specMap_algebraMap_comp R R' R'' structureHom) T f]
  simp only [Category.assoc]
  apply congrArg (fun k ↦ f.val ≫ k)
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (algebraMap R R'')) =
    (eqToHom (congrArg Over.mk (specMap_algebraMap_comp R R' R'' structureHom))).left ≫
      Spec.map (CommRingCat.ofHom (algebraMap R' R'')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R'))
  rw [eqToHom_overMk_left (specMap_algebraMap_comp R R' R'' structureHom)]
  change Spec.map (CommRingCat.ofHom (algebraMap R R'')) =
    𝟙 (Spec (.of R'')) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R' R'')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R R')))
  rw [Category.id_comp, ← Spec.map_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f))
    (IsScalarTower.algebraMap_eq R R' R'')

end AlgebraicGeometry.FormalAlgebraicSpace
