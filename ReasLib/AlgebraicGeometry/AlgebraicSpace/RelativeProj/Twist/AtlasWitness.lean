module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Twist.EtaleSectionRing
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Sections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The scalar-unit homomorphism into degree zero of an affine section model. -/
def atlasDegreeZeroStructureMap
    (𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X))
    (U : smallEtaleSite X) {A : Type u} [CommRing A]
    (grading : ℕ → Submodule ℤ A) [GradedAlgebra grading]
    (model : ∀ d : ℕ,
      (𝒜 (Int.ofNat d)).val.obj (op U) ≃+ ULift.{u + 1} (grading d))
    (isModel : IsEtaleSectionModel 𝒜 U grading model) :
    Γ(U.left.left, ⊤) →+* grading 0 where
  toFun r := (model 0 (@SMul.smul ((commStructureSheafLift X).obj.obj (op U))
      ((𝒜.obj 0).val.obj (op U)) ((𝒜.obj 0).val.obj (op U)).isModule.toSMul
      (ULift.up.{u + 1} r) (𝒜.one (op U)))).down
  map_one' := sorry
  map_mul' := sorry
  map_zero' := sorry
  map_add' := sorry

/-- The structural morphism of an affine projective-spectrum model is induced by its
scalar-unit map to degree zero. -/
def atlasToAffineOpen
    (𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X))
    (atlas : smallEtaleSite X) (V : atlas.left.left.affineOpens)
    {A : Type u} [CommRing A] (grading : ℕ → Submodule ℤ A) [GradedAlgebra grading]
    (model : ∀ d : ℕ,
      (𝒜 (Int.ofNat d)).val.obj
        (op (openImmersionSite atlas (V : atlas.left.left.Opens))) ≃+
          ULift.{u + 1} (grading d))
    (isModel : IsEtaleSectionModel 𝒜
      (openImmersionSite atlas (V : atlas.left.left.Opens)) grading model) :
    Proj grading ⟶ (V : atlas.left.left.Opens).toScheme :=
  Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom (atlasDegreeZeroStructureMap 𝒜
      (openImmersionSite atlas (V : atlas.left.left.Opens)) grading model isModel)) ≫
        (Scheme.isoSpec (V : atlas.left.left.Opens).toScheme).inv

/-- An explicitly supplied affine-Proj chart witness. Its geometric isomorphism is input,
not the conclusion of a relative-Proj construction. `IsEtaleSectionModel` identifies the
model with the actual section ring via `sectionRingEquiv`. No quasi-coherence is needed to
describe an individual supplied witness; the source-facing atlas witness requires it. -/
structure AtlasAffineProjWitness
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X))
    (atlas : smallEtaleSite X) (localScheme : Scheme.{u})
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) where
  /-- A small model of the affine section ring. -/
  A : Type u
  /-- Commutative ring structure on the affine section ring. -/
  instCommRing : CommRing A
  /-- The nonnegative grading by submodules. -/
  grading : (ℕ → (@Submodule ℤ A inferInstance instCommRing.toAddCommMonoid (@AddCommGroup.toIntModule A instCommRing.toAddCommGroup)))
  /-- The grading is a graded algebra. -/
  instGradedAlgebra : @GradedAlgebra ℕ ℤ A inferInstance inferInstance inferInstance instCommRing.toSemiring (@Ring.toIntAlgebra A instCommRing.toRing) grading
  /-- Additive identification of sheaf sections with universe-lifted graded pieces. -/
  model : ∀ d : ℕ,
    (𝒜 (Int.ofNat d)).val.obj
        (op (openImmersionSite atlas (V : atlas.left.left.Opens))) ≃+
      ULift.{u + 1} (grading d)
  /-- The identification preserves the degree-zero unit and homogeneous multiplication. -/
  isModel :
    @IsEtaleSectionModel S X 𝒜
      (openImmersionSite atlas (V : atlas.left.left.Opens))
      A instCommRing grading instGradedAlgebra model
  /-- The fibre of the local relative Proj over this affine open is the projective spectrum
  of the section model. -/
  projIso :
    CategoryTheory.Limits.pullback localπ (V : atlas.left.left.Opens).ι ≅
      @Proj A _ instCommRing inferInstance inferInstance grading instGradedAlgebra
  /-- The chart identification commutes with the canonical structural morphism. -/
  projIso_over :
    projIso.hom ≫
      @atlasToAffineOpen S X 𝒜 atlas V A instCommRing grading instGradedAlgebra model isModel =
        CategoryTheory.Limits.pullback.snd localπ (V : atlas.left.left.Opens).ι

/-- Compatibility name for the explicitly supplied witness interface. This abbreviation
does not assert that such charts exist for an arbitrary scheme over the atlas. -/
abbrev AtlasAffineProjData
    {S : Scheme.{u}} {X : AlgebraicSpace S}
    (𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X))
    (atlas : smallEtaleSite X) (localScheme : Scheme.{u})
    (localπ : localScheme ⟶ atlas.left.left) (V : atlas.left.left.affineOpens) :=
  AtlasAffineProjWitness 𝒜 atlas localScheme localπ V

namespace AtlasAffineProjWitness

variable {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left} {V : atlas.left.left.affineOpens}

/-- Assemble the degreewise model into a ring equivalence with the actual section ring.
Both directions are explicit finite homogeneous decompositions. -/
def sectionRingEquiv (data : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V) :
    letI := data.instCommRing
    EtaleSectionRing.ring 𝒜 (openImmersionSite atlas (V : atlas.left.left.Opens)) ≃+* data.A := by
  letI := data.instCommRing
  letI := data.instGradedAlgebra
  exact
    { ((DirectSum.congrAddEquiv (fun d ↦ (data.model d).trans AddEquiv.ulift)).trans
        (DirectSum.decomposeRingEquiv data.grading).symm.toAddEquiv) with
      map_mul' := sorry }

/-- The assembled ring equivalence is the given model on each homogeneous section. -/
@[simp] theorem sectionRingEquiv_of
    (data : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V) (d : ℕ)
    (x : EtaleSectionRing.degree 𝒜
      (openImmersionSite atlas (V : atlas.left.left.Opens)) d) :
    data.sectionRingEquiv (DirectSum.of
      (EtaleSectionRing.degree 𝒜 (openImmersionSite atlas (V : atlas.left.left.Opens))) d x) =
        ((data.model d x).down : data.A) := sorry

/-- The elementary affine model supplies a genuine witness: restrict its structure map
back to the same affine open. The isomorphism uses the pullback projection and lift. -/
def ofSectionModel
    (𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X))
    (atlas : smallEtaleSite X) (V : atlas.left.left.affineOpens)
    {A : Type u} [CommRing A] (grading : ℕ → Submodule ℤ A) [GradedAlgebra grading]
    (model : ∀ d : ℕ, (𝒜 (Int.ofNat d)).val.obj
      (op (openImmersionSite atlas (V : atlas.left.left.Opens))) ≃+
        ULift.{u + 1} (grading d))
    (isModel : IsEtaleSectionModel 𝒜
      (openImmersionSite atlas (V : atlas.left.left.Opens)) grading model) :
    AtlasAffineProjWitness 𝒜 atlas (Proj grading)
      (atlasToAffineOpen 𝒜 atlas V grading model isModel ≫ (V : atlas.left.left.Opens).ι) V where
  A := A
  instCommRing := inferInstance
  grading := grading
  instGradedAlgebra := inferInstance
  model := model
  isModel := isModel
  projIso :=
    { hom := pullback.fst _ _
      inv := pullback.lift (𝟙 _) (atlasToAffineOpen 𝒜 atlas V grading model isModel)
        (Category.id_comp _)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
          apply (cancel_mono (V : atlas.left.left.Opens).ι).1
          simpa only [Category.assoc] using
            (pullback.condition (f := atlasToAffineOpen 𝒜 atlas V grading model isModel ≫
              (V : atlas.left.left.Opens).ι) (g := (V : atlas.left.left.Opens).ι))
      inv_hom_id := pullback.lift_fst _ _ _ }
  projIso_over := by
    apply (cancel_mono (V : atlas.left.left.Opens).ι).1
    simpa only [Category.assoc] using
      (pullback.condition (f := atlasToAffineOpen 𝒜 atlas V grading model isModel ≫
        (V : atlas.left.left.Opens).ι) (g := (V : atlas.left.left.Opens).ι))

/-- Record the laws of a supplied witness. This is not an existence or chart theorem. -/
theorem conditions_spec
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left} {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :
    @IsEtaleSectionModel S X 𝒜
      (openImmersionSite atlas (V : atlas.left.left.Opens))
      data.A data.instCommRing data.grading data.instGradedAlgebra data.model ∧
    data.projIso.hom ≫
      @atlasToAffineOpen S X 𝒜 atlas V data.A data.instCommRing data.grading
        data.instGradedAlgebra data.model data.isModel =
      CategoryTheory.Limits.pullback.snd localπ (V : atlas.left.left.Opens).ι :=
  ⟨data.isModel, data.projIso_over⟩

/-- Serre's twisting sheaf of index `n` on the affine projective spectrum of this chart. -/
def serreTwist {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left}
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) (n : ℤ) :
    (@Proj data.A _ data.instCommRing inferInstance inferInstance data.grading data.instGradedAlgebra).Modules :=
  @Proj.AssociatedModule.twistingSheaf ℤ data.A inferInstance data.instCommRing
      (@Ring.toIntAlgebra data.A data.instCommRing.toRing) data.grading data.instGradedAlgebra n

end AtlasAffineProjWitness

namespace AtlasAffineProjData

variable {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left} {V : atlas.left.left.affineOpens}

abbrev A (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :=
  AtlasAffineProjWitness.A data
abbrev instCommRing (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :=
  AtlasAffineProjWitness.instCommRing data
abbrev grading (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :=
  AtlasAffineProjWitness.grading data
abbrev instGradedAlgebra (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :=
  AtlasAffineProjWitness.instGradedAlgebra data
abbrev model (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :=
  AtlasAffineProjWitness.model data
abbrev isModel (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :=
  AtlasAffineProjWitness.isModel data
abbrev projIso (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :=
  AtlasAffineProjWitness.projIso data
abbrev projIso_over (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V) :=
  AtlasAffineProjWitness.projIso_over data

export AtlasAffineProjWitness
  (mk ofSectionModel sectionRingEquiv serreTwist conditions_spec)

end AtlasAffineProjData

/-- The restriction arrow in `X_étale` associated to nested Zariski opens of an atlas chart. -/
def atlasOpenLe {S : Scheme.{u}} {X : AlgebraicSpace S}
    (atlas : smallEtaleSite X) {V V' : atlas.left.left.Opens} (h : V ≤ V') :
    openImmersionSite atlas V ⟶ openImmersionSite atlas V' :=
  MorphismProperty.CostructuredArrow.homMk
    (Over.homMk (Scheme.homOfLE atlas.left.left h) sorry) trivial sorry

/-- The fibre restriction of the local relative Proj over nested affine opens. -/
def atlasFibreRestrict {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {V V' : atlas.left.left.affineOpens}
    (h : (V : atlas.left.left.Opens) ≤ (V' : atlas.left.left.Opens)) :
    CategoryTheory.Limits.pullback localπ (V : atlas.left.left.Opens).ι ⟶
      CategoryTheory.Limits.pullback localπ (V' : atlas.left.left.Opens).ι :=
  CategoryTheory.Limits.pullback.lift
    (CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι)
    (CategoryTheory.Limits.pullback.snd localπ (V : atlas.left.left.Opens).ι ≫
      Scheme.homOfLE atlas.left.left h) sorry

namespace AtlasAffineProjWitness

variable {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left} {V V' : atlas.left.left.affineOpens}

/-- The graded model restriction is transported from the actual section-ring restriction,
using the assembled ring equivalences. It is not additional witness data. -/
def sectionRestrict (data : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V)
    (data' : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V')
    (h : (V : atlas.left.left.Opens) ≤ (V' : atlas.left.left.Opens)) :
    @GradedRingHom ℕ data'.A data.A _ _ data'.instCommRing.toSemiring
      data.instCommRing.toSemiring inferInstance inferInstance data'.grading data.grading := by
  letI := data.instCommRing
  letI := data'.instCommRing
  exact
    { toRingHom := (data.sectionRingEquiv.toRingHom.comp
        (EtaleSectionRing.restrict 𝒜 (atlasOpenLe atlas h))).comp
          data'.sectionRingEquiv.symm.toRingHom
      map_mem := sorry }

/-- The model restriction agrees with sheaf restriction in every nonnegative degree. -/
theorem sectionRestrict_spec (data : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V)
    (data' : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V')
    (h : (V : atlas.left.left.Opens) ≤ (V' : atlas.left.left.Opens))
    (d : ℕ) (x : data'.grading d) :
    letI := data.instCommRing
    letI := data'.instCommRing
    ((data.model d (((𝒜 (Int.ofNat d)).val.map (atlasOpenLe atlas h).op).hom
      ((data'.model d).symm (ULift.up x)))).down : data.A) =
        (sectionRestrict data data' h).toRingHom x := sorry

/-- Quasi-coherence identifies restriction with scalar extension (Stacks 01NO), so its
projective domain is all of the smaller chart. -/
theorem sectionRestrict_domain (hqc : 𝒜.IsQuasicoherent)
    (data : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V)
    (data' : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V')
    (h : (V : atlas.left.left.Opens) ≤ (V' : atlas.left.left.Opens)) :
    letI := data.instCommRing
    letI := data'.instCommRing
    letI := data.instGradedAlgebra
    letI := data'.instGradedAlgebra
    projMapDomain (sectionRestrict data data' h) = ⊤ := sorry

/-- The actual Proj map of the section restriction, extended from its full natural domain.
Only the proof that the domain is full uses quasi-coherence. -/
def chartRestrict (hqc : 𝒜.IsQuasicoherent)
    (data : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V)
    (data' : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V')
    (h : (V : atlas.left.left.Opens) ≤ (V' : atlas.left.left.Opens)) :
    @Proj data.A _ data.instCommRing inferInstance inferInstance data.grading data.instGradedAlgebra ⟶
      @Proj data'.A _ data'.instCommRing inferInstance inferInstance data'.grading data'.instGradedAlgebra := by
  letI := data.instCommRing
  letI := data'.instCommRing
  letI := data.instGradedAlgebra
  letI := data'.instGradedAlgebra
  exact Proj.AssociatedModule.GradedMap.fullMap.{u, 0, 0}
    (sectionRestrict data data' h) (sectionRestrict_domain hqc data data' h)

/-- The restriction-induced chart map lies over inclusion of the affine base opens. -/
theorem chartRestrict_over (hqc : 𝒜.IsQuasicoherent)
    (data : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V)
    (data' : AtlasAffineProjWitness 𝒜 atlas localScheme localπ V')
    (h : (V : atlas.left.left.Opens) ≤ (V' : atlas.left.left.Opens)) :
    @atlasToAffineOpen S X 𝒜 atlas V data.A data.instCommRing data.grading
        data.instGradedAlgebra data.model data.isModel ≫ Scheme.homOfLE atlas.left.left h =
      chartRestrict hqc data data' h ≫
        @atlasToAffineOpen S X 𝒜 atlas V' data'.A data'.instCommRing data'.grading
          data'.instGradedAlgebra data'.model data'.isModel := sorry

/-- Compatibility of supplied geometric identifications with the actual restriction maps
(Stacks 01NQ). This property belongs to the chart family, independently of twists. -/
def IsCoherent (hqc : 𝒜.IsQuasicoherent)
    (chart : ∀ V, AtlasAffineProjWitness 𝒜 atlas localScheme localπ V) : Prop :=
  ∀ (V V' : atlas.left.left.affineOpens)
    (h : (V : atlas.left.left.Opens) ≤ (V' : atlas.left.left.Opens)),
    (chart V).projIso.hom ≫ chartRestrict hqc (chart V) (chart V') h =
      atlasFibreRestrict localπ h ≫ (chart V').projIso.hom

end AtlasAffineProjWitness

/-- An explicitly supplied coherent family of affine-Proj chart witnesses for a
quasi-coherent algebra. This records the output of gluing; it does not construct it. -/
structure AtlasAffineProjAtlasWitness
    (𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X))
    (hqc : 𝒜.IsQuasicoherent) (atlas : smallEtaleSite X) (localScheme : Scheme.{u})
    (localπ : localScheme ⟶ atlas.left.left) where
  /-- The supplied affine chart identifications. -/
  chart : ∀ V, AtlasAffineProjWitness 𝒜 atlas localScheme localπ V
  /-- The identifications commute with the restriction-induced Proj maps. -/
  coherent : AtlasAffineProjWitness.IsCoherent hqc chart

namespace AtlasAffineProjAtlasWitness

variable {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {hqc : 𝒜.IsQuasicoherent} {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left}

/-- Triple-open compatibility is a property of the chart family (Stacks 01NP). -/
theorem chartRestrict_comp (data : AtlasAffineProjAtlasWitness 𝒜 hqc atlas localScheme localπ)
    (V V' V'' : atlas.left.left.affineOpens)
    (h : (V : atlas.left.left.Opens) ≤ (V' : atlas.left.left.Opens))
    (h' : (V' : atlas.left.left.Opens) ≤ (V'' : atlas.left.left.Opens)) :
    AtlasAffineProjWitness.chartRestrict hqc (data.chart V) (data.chart V') h ≫
      AtlasAffineProjWitness.chartRestrict hqc (data.chart V') (data.chart V'') h' =
        AtlasAffineProjWitness.chartRestrict hqc (data.chart V) (data.chart V'') (h.trans h') := sorry

end AtlasAffineProjAtlasWitness

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
