module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.Twist.AtlasWitness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PresentationComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open CategoryTheory.Limits
open SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj
variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The scheme underlying the étale cover of a twist presentation. -/
abbrev localCoverOver {S : Scheme.{u}} {X : AlgebraicSpace S}
    (atlas : smallEtaleSite X) (localScheme : Scheme.{u})
    (localπ : localScheme ⟶ atlas.left.left) : Over S :=
  Over.mk (localπ ≫ atlas.left.hom)
/-- The fibre of the local relative Proj over an affine open of the atlas, as a scheme over
`S`. -/
def chartFibreOver {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) : Over S :=
  Over.mk
    (CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι ≫
      localπ ≫ atlas.left.hom)
/-- `chartFibreOver` is the pullback of `localπ` along the affine open, viewed over `S`. -/
theorem chartFibreOver_hom {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) :
    (chartFibreOver localπ V).hom =
      CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι ≫
        localπ ≫ atlas.left.hom :=
  rfl
/-- The open immersion of the affine-chart fibre into the local relative Proj, as a morphism
of schemes over `S`. -/
def chartFibreOverHom {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) :
    chartFibreOver localπ V ⟶ localCoverOver atlas localScheme localπ :=
  Over.homMk
    (CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι)
/-- The underlying scheme morphism of `chartFibreOverHom` is the pullback projection. -/
theorem chartFibreOverHom_left {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (V : atlas.left.left.affineOpens) :
    (chartFibreOverHom localπ V).left =
      CategoryTheory.Limits.pullback.fst localπ (V : atlas.left.left.Opens).ι :=
  rfl
/-- The covering morphism of an affine-chart fibre into the twist space. -/
def chartFibreCoverHom {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (V : atlas.left.left.affineOpens) :
    ofOver (chartFibreOver localπ V) ⟶ space :=
  ofOverMap (chartFibreOverHom localπ V) ≫ localCoverHom
/-- `chartFibreCoverHom` is `ofOverMap` of the fibre inclusion followed by the local covering
morphism. -/
theorem chartFibreCoverHom_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (V : atlas.left.left.affineOpens) :
    chartFibreCoverHom localπ localCoverHom V =
      ofOverMap (chartFibreOverHom localπ V) ≫ localCoverHom :=
  rfl
/-- Homogeneous elements of an affine chart model in any nonnegative degree, as
universe-unlifted sections of `deg.obj n` on the corresponding étale open. -/
def degreeUnliftedChartSection {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    (deg : DegreePieces 𝒜)
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left}
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    {n : ℕ} (f : data.grading n) :
    (deg.obj n).val.obj
      (op (openImmersionSite atlas (V : atlas.left.left.Opens))) :=
  (((deg.iso n).inv.val.app
      (op (openImmersionSite atlas (V : atlas.left.left.Opens)))).hom
    ((data.model n).symm (ULift.up f))).down
/-- `degreeUnliftedChartSection` is the universe-down of the inverse chart model. -/
theorem degreeUnliftedChartSection_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    (deg : DegreePieces 𝒜)
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left}
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    {n : ℕ} (f : data.grading n) :
    degreeUnliftedChartSection deg data f =
      (((deg.iso n).inv.val.app
          (op (openImmersionSite atlas (V : atlas.left.left.Opens)))).hom
        ((data.model n).symm (ULift.up f))).down :=
  rfl
/-- Homogeneous degree-one elements of an affine chart model, as universe-unlifted sections of
`deg.obj 1` on the corresponding étale open. -/
def degreeOneUnliftedChartSection {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    (deg : DegreePieces 𝒜)
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left}
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    (f : data.grading 1) :
    (deg.obj 1).val.obj
      (op (openImmersionSite atlas (V : atlas.left.left.Opens))) :=
  degreeUnliftedChartSection deg data f
/-- `degreeOneUnliftedChartSection` is the universe-down of the inverse chart model. -/
theorem degreeOneUnliftedChartSection_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    (deg : DegreePieces 𝒜)
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    {localπ : localScheme ⟶ atlas.left.left}
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    (f : data.grading 1) :
    degreeOneUnliftedChartSection deg data f =
      (((deg.iso 1).inv.val.app
          (op (openImmersionSite atlas (V : atlas.left.left.Opens)))).hom
        ((data.model 1).symm (ULift.up f))).down :=
  rfl
/-- Fibre restriction of a module on the twist space to an affine-chart fibre. -/
abbrev chartFibreRestrictModule {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (V : atlas.left.left.affineOpens)
    (M : space.Modules) :
    (chartFibreOver localπ V).left.Modules :=
  (Modules.restrictToScheme (chartFibreOver localπ V)).obj
    ((Modules.pullback (chartFibreCoverHom localπ localCoverHom V)).obj M)
/-- `chartFibreRestrictModule` is restriction of the pulled-back module to the fibre scheme. -/
theorem chartFibreRestrictModule_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (V : atlas.left.left.affineOpens)
    (M : space.Modules) :
    chartFibreRestrictModule localπ localCoverHom V M =
      (Modules.restrictToScheme (chartFibreOver localπ V)).obj
        ((Modules.pullback (chartFibreCoverHom localπ localCoverHom V)).obj M) :=
  rfl
/-- The fibre morphism `chartFibreCoverHom` is étale. -/
instance etale_chartFibreCoverHom {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    [Etale localCoverHom]
    (V : atlas.left.left.affineOpens) :
    Etale (chartFibreCoverHom localπ localCoverHom V) :=
  sorry
/-- The affine-chart fibre as an object of the small étale site of the twist space. -/
def chartFibreSite {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    [Etale localCoverHom]
    (V : atlas.left.left.affineOpens) : smallEtaleSite space :=
  smallEtaleSite.mk (chartFibreCoverHom localπ localCoverHom V)
/-- `chartFibreSite` is `smallEtaleSite.mk` of the fibre covering morphism. -/
theorem chartFibreSite_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    [Etale localCoverHom]
    (V : atlas.left.left.affineOpens) :
    chartFibreSite localπ localCoverHom V =
      smallEtaleSite.mk (chartFibreCoverHom localπ localCoverHom V) :=
  rfl
/-- Transport of a homogeneous chart-model section along the chart fibre of `π`, as the
adjunction-unit section of `π_* π^* 𝒜_n` on the affine chart open. -/
def chartFibreDegreeUnliftedSection {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    (deg : DegreePieces 𝒜)
    {space : AlgebraicSpace S} (π : space ⟶ X)
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    {n : ℕ} (f : data.grading n) :
    ((Modules.pushforward π).obj ((Modules.pullback π).obj (deg.obj n))).val.obj
      (op (openImmersionSite atlas (V : atlas.left.left.Opens))) :=
  (((Modules.pullbackPushforwardAdjunction π).unit.app (deg.obj n)).val.app
      (op (openImmersionSite atlas (V : atlas.left.left.Opens)))).hom
    (degreeUnliftedChartSection deg data f)
/-- `chartFibreDegreeUnliftedSection` is the adjunction-unit image of the unlifted
chart-model section. -/
theorem chartFibreDegreeUnliftedSection_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    (deg : DegreePieces 𝒜)
    {space : AlgebraicSpace S} (π : space ⟶ X)
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    {n : ℕ} (f : data.grading n) :
    chartFibreDegreeUnliftedSection deg π localπ localCoverHom data f =
      (((Modules.pullbackPushforwardAdjunction π).unit.app (deg.obj n)).val.app
          (op (openImmersionSite atlas (V : atlas.left.left.Opens)))).hom
        (degreeUnliftedChartSection deg data f) :=
  rfl
/-- Transport of a degree-one chart-model section along the chart fibre of `π`, as the
adjunction-unit section of `π_* π^* 𝒜_1` on the affine chart open. -/
def chartFibreDegreeOneUnliftedSection {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    (deg : DegreePieces 𝒜)
    {space : AlgebraicSpace S} (π : space ⟶ X)
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    (f : data.grading 1) :
    ((Modules.pushforward π).obj ((Modules.pullback π).obj (deg.obj 1))).val.obj
      (op (openImmersionSite atlas (V : atlas.left.left.Opens))) :=
  chartFibreDegreeUnliftedSection deg π localπ localCoverHom data f
/-- `chartFibreDegreeOneUnliftedSection` is the adjunction-unit image of the unlifted
chart-model section. -/
theorem chartFibreDegreeOneUnliftedSection_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    (deg : DegreePieces 𝒜)
    {space : AlgebraicSpace S} (π : space ⟶ X)
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    {V : atlas.left.left.affineOpens}
    (data : AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    (f : data.grading 1) :
    chartFibreDegreeOneUnliftedSection deg π localπ localCoverHom data f =
      (((Modules.pullbackPushforwardAdjunction π).unit.app (deg.obj 1)).val.app
          (op (openImmersionSite atlas (V : atlas.left.left.Opens)))).hom
        (degreeOneUnliftedChartSection deg data f) :=
  rfl
/-- Serre's `twistSection` of a homogeneous chart-model element, transported along `projIso`
and `serreTwistIso` to a global section of the fibre restriction of `𝒪_P(n)`. -/
def chartFibreTransportedTwistSection {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (twistModule : ℤ → space.Modules)
    (localSectionData :
      ∀ V : atlas.left.left.affineOpens,
        AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    (serreTwistIso :
      ∀ (V : atlas.left.left.affineOpens) (n : ℤ),
        (Scheme.Modules.pullback (localSectionData V).projIso.hom).obj
            (AtlasAffineProjData.serreTwist (localSectionData V) n) ≅
          chartFibreRestrictModule localπ localCoverHom V (twistModule n))
    (V : atlas.left.left.affineOpens) {n : ℕ}
    (f : (localSectionData V).grading n) :
    (chartFibreRestrictModule localπ localCoverHom V
      (twistModule (Int.ofNat n))).val.obj (op ⊤) :=
  ((serreTwistIso V (Int.ofNat n)).hom.val.app (op ⊤)).hom
    ((Scheme.Modules.globalSectionsPullback
        (localSectionData V).projIso.hom
        (AtlasAffineProjData.serreTwist (localSectionData V) (Int.ofNat n))).hom
      (@Proj.AssociatedModule.twistSection (localSectionData V).A
        (localSectionData V).instCommRing
        (localSectionData V).grading (localSectionData V).instGradedAlgebra
        (n := n) f))
/-- `chartFibreTransportedTwistSection` is `twistSection` after `projIso` and
`serreTwistIso`. -/
theorem chartFibreTransportedTwistSection_eq {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left)
    {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (twistModule : ℤ → space.Modules)
    (localSectionData :
      ∀ V : atlas.left.left.affineOpens,
        AtlasAffineProjData 𝒜 atlas localScheme localπ V)
    (serreTwistIso :
      ∀ (V : atlas.left.left.affineOpens) (n : ℤ),
        (Scheme.Modules.pullback (localSectionData V).projIso.hom).obj
            (AtlasAffineProjData.serreTwist (localSectionData V) n) ≅
          chartFibreRestrictModule localπ localCoverHom V (twistModule n))
    (V : atlas.left.left.affineOpens) {n : ℕ}
    (f : (localSectionData V).grading n) :
    chartFibreTransportedTwistSection localπ localCoverHom twistModule
        localSectionData serreTwistIso V f =
      ((serreTwistIso V (Int.ofNat n)).hom.val.app (op ⊤)).hom
        ((Scheme.Modules.globalSectionsPullback
            (localSectionData V).projIso.hom
            (AtlasAffineProjData.serreTwist (localSectionData V)
              (Int.ofNat n))).hom
          (@Proj.AssociatedModule.twistSection (localSectionData V).A
            (localSectionData V).instCommRing
            (localSectionData V).grading (localSectionData V).instGradedAlgebra
            (n := n) f)) :=
  rfl
/-- Étaleness of a local cover follows from its base-change realization. -/
protected theorem localCoverEtale {space : AlgebraicSpace S} (π : space ⟶ X)
    (atlas : smallEtaleSite X) (localScheme : Scheme.{u})
    (localπ : localScheme ⟶ atlas.left.left)
    (e : etaleBaseChangeSpace π atlas ≅ ofOver (localCoverOver atlas localScheme localπ))
    (h : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (he : h = e.inv ≫ etaleBaseChangeHom π atlas) : Etale h := by
  rw [he]
  infer_instance
/-- The projection of an affine-chart fibre to its affine base open, over the ground scheme. -/
protected def fibreBaseHom {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left) (V : atlas.left.left.affineOpens) :
    chartFibreOver localπ V ⟶ openImmersionOver atlas (V : atlas.left.left.Opens) :=
  Over.homMk (pullback.snd localπ (V : atlas.left.left.Opens).ι) (by
    change pullback.snd localπ (V : atlas.left.left.Opens).ι ≫
        ((V : atlas.left.left.Opens).ι ≫ atlas.left.hom) =
      pullback.fst localπ (V : atlas.left.left.Opens).ι ≫ localπ ≫ atlas.left.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ atlas.left.hom)
        (pullback.condition (f := localπ) (g := (V : atlas.left.left.Opens).ι)).symm).trans
          (Category.assoc _ _ _)))
/-- The fibre inclusion and base projection commute with the local structure morphism. -/
protected theorem fibreBaseHom_comm {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left) (V : atlas.left.left.affineOpens) :
    chartFibreOverHom localπ V ≫ (Over.homMk localπ rfl :
      localCoverOver atlas localScheme localπ ⟶ atlas.left) =
      RelativeProj.fibreBaseHom localπ V ≫ openImmersionMap atlas (V : atlas.left.left.Opens) := by
  apply Over.OverMorphism.ext
  exact pullback.condition
/-- A locally realized cover has the expected morphism to the base algebraic space. -/
protected theorem fibreCover_over {space : AlgebraicSpace S} (π : space ⟶ X)
    (atlas : smallEtaleSite X) (localScheme : Scheme.{u})
    (localπ : localScheme ⟶ atlas.left.left)
    (e : etaleBaseChangeSpace π atlas ≅ ofOver (localCoverOver atlas localScheme localπ))
    (he : e.hom ≫ ofOverMap (Over.homMk localπ rfl) = etaleBaseChangeSnd π atlas)
    (h : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (hh : h = e.inv ≫ etaleBaseChangeHom π atlas) (V : atlas.left.left.affineOpens) :
    chartFibreCoverHom localπ h V ≫ π =
      ofOverMap (RelativeProj.fibreBaseHom localπ V) ≫ (openImmersionSite atlas (V : atlas.left.left.Opens)).hom := by
  have hc : etaleBaseChangeHom π atlas ≫ π = etaleBaseChangeSnd π atlas ≫ atlas.hom :=
    (show pullback.fst (homFunctor π) (homFunctor atlas.hom) ≫ homFunctor π =
      pullback.snd (homFunctor π) (homFunctor atlas.hom) ≫ homFunctor atlas.hom from
        pullback.condition)
  have hlocal : h ≫ π = ofOverMap (Over.homMk localπ rfl) ≫ atlas.hom := by
    calc
      h ≫ π = (e.inv ≫ etaleBaseChangeHom π atlas) ≫ π := congrArg (fun k ↦ k ≫ π) hh
      _ = e.inv ≫ (etaleBaseChangeHom π atlas ≫ π) := Category.assoc _ _ _
      _ = e.inv ≫ (etaleBaseChangeSnd π atlas ≫ atlas.hom) := congrArg (fun k ↦ e.inv ≫ k) hc
      _ = e.inv ≫ ((e.hom ≫ ofOverMap (Over.homMk localπ rfl)) ≫ atlas.hom) :=
        congrArg (fun k ↦ e.inv ≫ (k ≫ atlas.hom)) he.symm
      _ = ofOverMap (Over.homMk localπ rfl) ≫ atlas.hom := by
        simp only [← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hmap : ofOverMap (chartFibreOverHom localπ V) ≫ ofOverMap (Over.homMk localπ rfl) =
      ofOverMap (RelativeProj.fibreBaseHom localπ V) ≫ ofOverMap (openImmersionMap atlas (V : atlas.left.left.Opens)) :=
    ((ofOverFunctor S).map_comp _ _).symm.trans
      ((congrArg (ofOverFunctor S).map (RelativeProj.fibreBaseHom_comm localπ V)).trans
        ((ofOverFunctor S).map_comp _ _))
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k ↦ ofOverMap (chartFibreOverHom localπ V) ≫ k) hlocal).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun k ↦ k ≫ atlas.hom) hmap).trans (Category.assoc _ _ _))))
/-- The actual fibre chart gives a structured arrow into the base-change chart. -/
protected def fibreEvaluationChart {space : AlgebraicSpace S} (π : space ⟶ X)
    (atlas : smallEtaleSite X) (localScheme : Scheme.{u})
    (localπ : localScheme ⟶ atlas.left.left)
    (e : etaleBaseChangeSpace π atlas ≅ ofOver (localCoverOver atlas localScheme localπ))
    (he : e.hom ≫ ofOverMap (Over.homMk localπ rfl) = etaleBaseChangeSnd π atlas)
    (h : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    (hh : h = e.inv ≫ etaleBaseChangeHom π atlas)
    (V : atlas.left.left.affineOpens) :
    let hf := RelativeProj.localCoverEtale π atlas localScheme localπ e h hh
    let f := chartFibreCoverHom localπ h V
    let U := @Modules.restrictPostcompose S _ _ f
      (@etale_chartFibreCoverHom S X atlas localScheme localπ space h hf V) |>.obj
        (Modules.RestrictToScheme.siteObject (chartFibreOver localπ V) ⊤)
    StructuredArrow (op ((etaleBaseChange π).obj
      (openImmersionSite atlas (V : atlas.left.left.Opens)))) ((smallEtaleToSpaces space).op)
      := by
  let hf := RelativeProj.localCoverEtale π atlas localScheme localπ e h hh
  let f := chartFibreCoverHom localπ h V
  let hf' := @etale_chartFibreCoverHom S X atlas localScheme localπ space h hf V
  let W := Modules.RestrictToScheme.siteObject (chartFibreOver localπ V) ⊤
  let U := (@Modules.restrictPostcompose S _ _ f hf').obj W
  let b := W.hom ≫ ofOverMap (RelativeProj.fibreBaseHom localπ V)
  have hw : U.hom ≫ π = b ≫ (openImmersionSite atlas (V : atlas.left.left.Opens)).hom := by
    change (W.hom ≫ f) ≫ π = _
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun k ↦ W.hom ≫ k)
        (RelativeProj.fibreCover_over π atlas localScheme localπ e he h hh V)).trans
          (Category.assoc _ _ _).symm)
  let q : (smallEtaleToSpaces space).obj U ⟶
      (etaleBaseChange π).obj (openImmersionSite atlas (V : atlas.left.left.Opens)) :=
    MorphismProperty.Over.homMk
      (pullback.lift (homFunctor U.hom) (homFunctor b) hw) (by
        exact pullback.lift_fst (homFunctor U.hom) (homFunctor b) hw)
  exact StructuredArrow.mk q.op
/-- Étale restriction and scheme restriction give concrete sections at an open chart. -/
protected def fibreSectionToEtale {Z : Over S} {Y : AlgebraicSpace S}
    (f : ofOver Z ⟶ Y) [Etale f] (M : Y.Modules) (W : Z.left.Opens)
    (s : ((Modules.restrictToScheme Z).obj ((Modules.pullback f).obj M)).val.obj (op W)) :
    M.val.obj (op ((Modules.restrictPostcompose f).obj
      (Modules.RestrictToScheme.siteObject Z W))) :=
  (((Modules.restrictIsoPullback M f).inv.val.app
      (op (Modules.RestrictToScheme.siteObject Z W))).hom)
    (Modules.RestrictToScheme.sectionEquiv Z ((Modules.pullback f).obj M) W s)
/-- A section on the postcomposed open chart determines the corresponding fibre section. -/
protected def fibreSectionFromEtale {Z : Over S} {Y : AlgebraicSpace S}
    (f : ofOver Z ⟶ Y) [Etale f] (M : Y.Modules) (W : Z.left.Opens)
    (s : M.val.obj (op ((Modules.restrictPostcompose f).obj
      (Modules.RestrictToScheme.siteObject Z W)))) :
    ((Modules.restrictToScheme Z).obj ((Modules.pullback f).obj M)).val.obj (op W) :=
  (Modules.RestrictToScheme.sectionEquiv Z ((Modules.pullback f).obj M) W).symm
    ((((Modules.restrictIsoPullback M f).hom.val.app
      (op (Modules.RestrictToScheme.siteObject Z W))).hom) s)
/-- Multiplication of integral twist sections on any open of an affine-chart fibre,
using the actual graded algebra multiplication and the restriction comparisons. -/
def chartFibreAlgebraMul {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left) {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    [Etale localCoverHom]
    (twistAlgebra : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift space))
    (twistModule : ℤ → space.Modules)
    (twistModuleIso : ∀ n : ℤ, Modules.liftModule (twistModule n) ≅ twistAlgebra n)
    (V : atlas.left.left.affineOpens) (W : (chartFibreOver localπ V).left.Opens)
    (n m : ℤ)
    (s : (chartFibreRestrictModule localπ localCoverHom V (twistModule n)).val.obj (op W))
    (t : (chartFibreRestrictModule localπ localCoverHom V (twistModule m)).val.obj (op W)) :
    (chartFibreRestrictModule localπ localCoverHom V (twistModule (n + m))).val.obj (op W) :=
  let f := chartFibreCoverHom localπ localCoverHom V
  let U := op ((Modules.restrictPostcompose f).obj
    (Modules.RestrictToScheme.siteObject (chartFibreOver localπ V) W))
  let toLift := fun (k : ℤ) (x : (twistModule k).val.obj U) ↦
    ofLiftedSection (twistModule k) U
      (upLiftedCommSection ((Modules.toCommModules space).obj (twistModule k)) U
        (asCommSection (twistModule k) x))
  let a := ((twistModuleIso n).hom.val.app U).hom
    (toLift n (RelativeProj.fibreSectionToEtale f (twistModule n) W s))
  let b := ((twistModuleIso m).hom.val.app U).hom
    (toLift m (RelativeProj.fibreSectionToEtale f (twistModule m) W t))
  let result := ((twistModuleIso (n + m)).inv.val.app U).hom
    (twistAlgebra.mul U n m a b)
  RelativeProj.fibreSectionFromEtale f (twistModule (n + m)) W
    (ofCommSection (twistModule (n + m))
      (asLiftedSection (twistModule (n + m)) U result).down)
/-- The displayed fibre multiplication is defined by the actual graded multiplication. -/
theorem chartFibreAlgebraMul_eq {atlas : smallEtaleSite X} {localScheme : Scheme.{u}}
    (localπ : localScheme ⟶ atlas.left.left) {space : AlgebraicSpace S}
    (localCoverHom : ofOver (localCoverOver atlas localScheme localπ) ⟶ space)
    [Etale localCoverHom]
    (twistAlgebra : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift space))
    (twistModule : ℤ → space.Modules)
    (twistModuleIso : ∀ n : ℤ, Modules.liftModule (twistModule n) ≅ twistAlgebra n)
    (V : atlas.left.left.affineOpens) (W : (chartFibreOver localπ V).left.Opens)
    (n m : ℤ)
    (s : (chartFibreRestrictModule localπ localCoverHom V (twistModule n)).val.obj (op W))
    (t : (chartFibreRestrictModule localπ localCoverHom V (twistModule m)).val.obj (op W)) :
    chartFibreAlgebraMul localπ localCoverHom twistAlgebra twistModule twistModuleIso V W n m s t =
      (let f := chartFibreCoverHom localπ localCoverHom V
       let U := op ((Modules.restrictPostcompose f).obj
         (Modules.RestrictToScheme.siteObject (chartFibreOver localπ V) W))
       let toLift := fun (k : ℤ) (x : (twistModule k).val.obj U) ↦
         ofLiftedSection (twistModule k) U
           (upLiftedCommSection ((Modules.toCommModules space).obj (twistModule k)) U
             (asCommSection (twistModule k) x))
       let a := ((twistModuleIso n).hom.val.app U).hom
         (toLift n (RelativeProj.fibreSectionToEtale f (twistModule n) W s))
       let b := ((twistModuleIso m).hom.val.app U).hom
         (toLift m (RelativeProj.fibreSectionToEtale f (twistModule m) W t))
       let result := ((twistModuleIso (n + m)).inv.val.app U).hom
         (twistAlgebra.mul U n m a b)
       RelativeProj.fibreSectionFromEtale f (twistModule (n + m)) W
         (ofCommSection (twistModule (n + m))
           (asLiftedSection (twistModule (n + m)) U result).down)) := rfl

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
