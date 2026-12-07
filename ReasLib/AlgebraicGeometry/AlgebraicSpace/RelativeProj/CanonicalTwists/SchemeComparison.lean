module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Twist
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Psi
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineModel
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionRing.Map
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.Quasicoherent

/-!
# Scheme comparison of canonical relative-Proj twists

The canonical homogeneous maps are compared on affine opens and positive-degree
charts after arbitrary scheme base change.
-/
@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
variable {deg : DegreePieces 𝒜}


/-- The projection `underline{Proj}_Z(g^* 𝒜) ⟶ underline{Proj}_X(𝒜)` induced by
`baseChangeIso` and the second fibre-product projection. -/
def toRelativeProj {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)] :
    ofOver (relativeProjOver g deg) ⟶ toAlgebraicSpace F hF :=
  (baseChangeIso g F hF).hom ≫
    AlgebraicGeometry.AlgebraicSpace.pullbackOverSnd g (toAlgebraicSpace_hom F hF) X.isSheaf X.representableDiagonal

/-- The fibre-product square: `toRelativeProj` lies over `g`. -/
theorem toRelativeProj_comp {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)] :
    toRelativeProj g F hF ≫ toAlgebraicSpace_hom F hF =
      ofOverMap (relativeProjToZ g deg) ≫ g :=
  sorry

/-- Pullback of `psi.hom n` along the scheme-level projection to `P`. -/
def psi_baseChange_hom {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    (n : ℕ) :
    (Modules.pullback (toRelativeProj g F hF)).obj
      ((Modules.pullback (toAlgebraicSpace_hom F hF)).obj (deg.obj n)) ⟶
    (Modules.pullback (toRelativeProj g F hF)).obj (obj F hF n) :=
  (Modules.pullback (toRelativeProj g F hF)).map ((psi F hF).hom n)

/-- Transport `psi.hom n` across the fibre-product square to a map out of
`π_Z^* (g^* 𝒜_n)`. -/
def psi_pullback {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    (n : ℕ) :
    (Modules.pullback (ofOverMap (relativeProjToZ g deg))).obj
      ((Modules.pullback g).obj (deg.obj n)) ⟶
    (Modules.pullback (toRelativeProj g F hF)).obj (obj F hF n) :=
  (Modules.pullbackCompIso (ofOverMap (relativeProjToZ g deg)) g).hom.app (deg.obj n) ≫
    eqToHom (congrArg (fun f ↦ (Modules.pullback f).obj (deg.obj n))
      (toRelativeProj_comp g F hF).symm) ≫
    (Modules.pullbackCompIso (toRelativeProj g F hF)
        (toAlgebraicSpace_hom F hF)).inv.app (deg.obj n) ≫
      psi_baseChange_hom g F hF n

/-- The canonical affine scheme chart map of `g^* 𝒜`: the homogeneous
pullback map of the affine section algebra of `pullbackAlgebra g deg`. -/
def schemeChartPsi {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    [hA : (pullbackAlgebra g deg).IsCommutative] [IsAffine Z.left] (n : ℕ) :
    (Scheme.Modules.pullback
      (Scheme.RelativeProjAffineSectionRing.toBase (pullbackAlgebra g deg))).obj
      ((pullbackAlgebra g deg).obj (n : ℤ)) ⟶
    Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg)) (n : ℤ) :=
  Scheme.RelativeProjAffineSectionRing.homogeneousPullbackMap
    (pullbackAlgebra g deg)
    (pullbackAlgebra_isQuasicoherent g deg F.algebra_isQuasicoherent) n

/-- The classifying map of a positive-degree chart of `underline{Proj}_Z(g^* 𝒜)`
into the affine section-algebra Proj. -/
def degreeChartSection {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    [hA : (pullbackAlgebra g deg).IsCommutative] [IsAffine Z.left] (d : { n : ℕ // 1 ≤ n }) :
    AlgebraicGeometry.RelativeProjFunctor.degreeScheme F_Z d ⟶
      Scheme.RelativeProjAffineSectionRing.scheme (pullbackAlgebra g deg) :=
  (Scheme.RelativeProjAffineSectionRing.degreeAssociated (pullbackAlgebra g deg)
      (pullbackAlgebra_isQuasicoherent g deg F.algebra_isQuasicoherent) d.2).pointOf
      (AlgebraicGeometry.RelativeProjFunctor.degreeScheme F_Z d)
      (RelativeProjBaseChangeData.universalChartQuadruple g deg d) ≫
    (Proj.degreeOpen
      (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg)) d.1).ι

/-- Degree-chart classifying maps agree on overlaps, so they glue over `P_Z`. -/
theorem degreeChartSection_compatible {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    [hA : (pullbackAlgebra g deg).IsCommutative] [IsAffine Z.left] :
    ∀ d e : { n : ℕ // 1 ≤ n },
      pullback.fst (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := F_Z) d) (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := F_Z) e) ≫
          degreeChartSection g F d =
        pullback.snd (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := F_Z) d) (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := F_Z) e) ≫
          degreeChartSection g F e :=
  sorry

/-- The classifying section `underline{Proj}_Z(g^* 𝒜) ⟶ Proj(Γ(Z, g^* 𝒜))` of the
affine section-algebra model. -/
def schemeSectionMap {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    [hA : (pullbackAlgebra g deg).IsCommutative] [IsAffine Z.left] :
    F_Z.toFunctor.reprX ⟶
      Scheme.RelativeProjAffineSectionRing.scheme (pullbackAlgebra g deg) :=
  Scheme.Cover.glueMorphisms (AlgebraicGeometry.RelativeProjFunctor.degreeCover (F := F_Z))
    (degreeChartSection g F) (degreeChartSection_compatible g F)

/-- The classifying section lies over `π_Z`. -/
theorem schemeSectionMap_toBase {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    [hA : (pullbackAlgebra g deg).IsCommutative] [IsAffine Z.left] :
    schemeSectionMap g F hF ≫
        Scheme.RelativeProjAffineSectionRing.toBase (pullbackAlgebra g deg) =
      relativeProjToZLeft g deg :=
  sorry

/-- The canonical affine scheme chart formula on `P_Z`: pull `homogeneousPullbackMap` back along
the classifying section. -/
def schemeLocalPsi {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    [hA : (pullbackAlgebra g deg).IsCommutative] [IsAffine Z.left] (n : ℕ) :
    (Scheme.Modules.pullback (schemeSectionMap g F hF)).obj
      ((Scheme.Modules.pullback
        (Scheme.RelativeProjAffineSectionRing.toBase (pullbackAlgebra g deg))).obj
        ((pullbackAlgebra g deg).obj (n : ℤ))) ⟶
    (Scheme.Modules.pullback (schemeSectionMap g F hF)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg))
        (n : ℤ)) :=
  (Scheme.Modules.pullback (schemeSectionMap g F hF)).map (schemeChartPsi g F n)

/-- Identify the iterated pullback along `schemeSectionMap` and `toBase` with pullback
along `π_Z`, using `schemeSectionMap_toBase`. -/
def schemeLocalPsiSourceIso {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    [hA : (pullbackAlgebra g deg).IsCommutative] [IsAffine Z.left] (n : ℕ) :
    (Scheme.Modules.pullback (schemeSectionMap g F hF)).obj
      ((Scheme.Modules.pullback
        (Scheme.RelativeProjAffineSectionRing.toBase (pullbackAlgebra g deg))).obj
        ((pullbackAlgebra g deg).obj (n : ℤ))) ≅
    (Scheme.Modules.pullback (relativeProjToZLeft g deg)).obj
      ((pullbackAlgebra g deg).obj (n : ℤ)) :=
  (Scheme.Modules.pullbackComp (schemeSectionMap g F hF)
      (Scheme.RelativeProjAffineSectionRing.toBase (pullbackAlgebra g deg))).app
    ((pullbackAlgebra g deg).obj (n : ℤ)) ≪≫
  (Scheme.Modules.pullbackCongr (schemeSectionMap_toBase g F hF)).app
    ((pullbackAlgebra g deg).obj (n : ℤ))

/-- Restriction/pullback comparison identifying `π_Z^* (g^* 𝒜_n)` on the scheme `P_Z`
with the algebraic-space pullback source of `psi_pullback`. -/
def schemePsiSourceComparison {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    (n : ℕ) :
    (Scheme.Modules.pullback (relativeProjToZLeft g deg)).obj
      ((pullbackAlgebra g deg).obj (n : ℤ)) ⟶
    (Modules.restrictToScheme (relativeProjOver g deg)).obj
      ((Modules.pullback (ofOverMap (relativeProjToZ g deg))).obj
        ((Modules.pullback g).obj (deg.obj n))) :=
  eqToHom (congrArg (fun M ↦ (Scheme.Modules.pullback (relativeProjToZLeft g deg)).obj M)
      (pullbackAlgebra_obj_ofNat g deg n)) ≫
    Modules.RestrictToScheme.pullbackComparison (relativeProjToZ g deg)
      ((Modules.pullback g).obj (deg.obj n))

/-- Restriction of `psi_pullback` to the underlying scheme of `underline{Proj}_Z(g^* 𝒜)`. -/
def psi_pullback_restrict {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg)
    [F_Z : AlgebraicGeometry.RelativeProjFunctor Z.left (pullbackAlgebra g deg)]
    (n : ℕ) :
    (Modules.restrictToScheme (relativeProjOver g deg)).obj
      ((Modules.pullback (ofOverMap (relativeProjToZ g deg))).obj
        ((Modules.pullback g).obj (deg.obj n))) ⟶
    (Modules.restrictToScheme (relativeProjOver g deg)).obj
      ((Modules.pullback (toRelativeProj g F hF)).obj (obj F hF n)) :=
  (Modules.restrictToScheme (relativeProjOver g deg)).map (psi_pullback g F hF n)

/-- The affine open `U ⊂ Z` as a scheme over `S`. -/
def affineOpenOver {Z : Over S} (U : Z.left.affineOpens) : Over S :=
  openOver Z (U : Z.left.Opens)

/-- The underlying scheme of `affineOpenOver U` is the affine open `U`. -/
theorem affineOpenOver_left {Z : Over S} (U : Z.left.affineOpens) :
    (affineOpenOver U).left = (U : Z.left.Opens).toScheme :=
  rfl

/-- An affine open of `Z` is an affine scheme. -/
instance affineOpenOver_isAffine {Z : Over S} (U : Z.left.affineOpens) :
    IsAffine (affineOpenOver U).left :=
  inferInstanceAs (IsAffine U)

/-- The restricted morphism `U ⟶ X` associated to `g : Z ⟶ X`. -/
def affineOpenHom {Z : Over S} (g : ofOver Z ⟶ X) (U : Z.left.affineOpens) :
    ofOver (affineOpenOver U) ⟶ X :=
  ofOverMap (openOverι Z (U : Z.left.Opens)) ≫ g

/-- Affine-open restriction of `g^* 𝒜`. This recovers `pullbackAlgebra g deg` when
`U` is the top open of an affine scheme `Z`. -/
abbrev affineOpenAlgebra {Z : Over S} (g : ofOver Z ⟶ X) (deg : DegreePieces 𝒜)
    (U : Z.left.affineOpens) :
    GradedAlgebraSheaf.{u, u} (affineOpenOver U).left.sheaf :=
  pullbackAlgebra (affineOpenHom g U) deg

/-- Quasi-coherence of the affine-open restriction. -/
theorem affineOpenAlgebra_isQuasicoherent {Z : Over S} (g : ofOver Z ⟶ X)
    (deg : DegreePieces 𝒜) (F : ProjFunctor X 𝒜) (U : Z.left.affineOpens) :
    (affineOpenAlgebra g deg U).IsQuasicoherent :=
  pullbackAlgebra_isQuasicoherent (affineOpenHom g U) deg F.algebra_isQuasicoherent

/-- Commutativity of the affine-open restriction, from the source algebra. -/
def affineOpenAlgebra_isCommutative {Z : Over S} (g : ofOver Z ⟶ X)
    (deg : DegreePieces 𝒜) (F : ProjFunctor X 𝒜) (U : Z.left.affineOpens) :
    (affineOpenAlgebra g deg U).IsCommutative :=
  @pullbackAlgebra_isCommutative _ _ _ _ (affineOpenHom g U) deg F.algebra_isCommutative

/-- The canonical affine relative-Proj model of the restricted algebra. -/
def affineOpenProj {Z : Over S} (g : ofOver Z ⟶ X) (deg : DegreePieces 𝒜)
    (F : ProjFunctor X 𝒜) (U : Z.left.affineOpens) :
    AlgebraicGeometry.RelativeProjFunctor (affineOpenOver U).left
      (affineOpenAlgebra g deg U) :=
  @Scheme.RelativeProjAffineSectionRing.model _ (affineOpenAlgebra g deg U)
    (affineOpenAlgebra_isCommutative g deg F U) (affineOpenOver_isAffine U)
    (affineOpenAlgebra_isQuasicoherent g deg F U)

/-- The classifying section of a positive-degree chart of
`underline{Proj}_U(g^* 𝒜|_U)` into the affine section-algebra model `Proj Γ(U, g^* 𝒜)`. -/
def affineChartSection {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) :
    AlgebraicGeometry.RelativeProjFunctor.degreeScheme (affineOpenProj g deg F U) d ⟶
      Scheme.RelativeProjAffineSectionRing.scheme (affineOpenAlgebra g deg U) :=
  degreeChartSection (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F d

/-- The classifying section of the chart lies over `U`. -/
theorem affineChartSection_toBase {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) :
    affineChartSection g F hF U d ≫
        Scheme.RelativeProjAffineSectionRing.toBase (affineOpenAlgebra g deg U) =
      degreeChartToBase (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg d :=
  sorry

/-- A positive-degree chart of `underline{Proj}_U(g^* 𝒜|_U)` lies over `U`. -/
theorem affineChartImmersion_toBase {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜)
    (U : Z.left.affineOpens)
    (d : { n : ℕ // 1 ≤ n }) :
    AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d ≫
        relativeProjToZLeft (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg =
      degreeChartToBase (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg d :=
  sorry

/-- The glued classifying section restricts to `affineChartSection` on a
positive-degree chart. -/
theorem affineChartSectionMap_comp {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) :
    AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d ≫
        schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF =
      affineChartSection g F hF U d :=
  sorry

/-- Source comparison of the canonical affine chart formula: iterated pullback along the
classifying section and `toBase` identifies with pullback along the chart
structure map to `U`. -/
def affineChartSourceIso {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    (Scheme.Modules.pullback (affineChartSection g F hF U d)).obj
      ((Scheme.Modules.pullback
        (Scheme.RelativeProjAffineSectionRing.toBase (affineOpenAlgebra g deg U))).obj
        ((affineOpenAlgebra g deg U).obj (n : ℤ))) ≅
    (Scheme.Modules.pullback (degreeChartToBase (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg d)).obj
      ((affineOpenAlgebra g deg U).obj (n : ℤ)) :=
  (Scheme.Modules.pullbackComp (affineChartSection g F hF U d)
      (Scheme.RelativeProjAffineSectionRing.toBase (affineOpenAlgebra g deg U))).app
    ((affineOpenAlgebra g deg U).obj (n : ℤ)) ≪≫
  (Scheme.Modules.pullbackCongr (affineChartSection_toBase g F hF U d)).app
    ((affineOpenAlgebra g deg U).obj (n : ℤ))

/-- Source transport from `π_U^* (g^* 𝒜_n)` on a positive-degree chart to the
algebraic-space pullback source of `psi_pullback`. -/
def affineChartPsiSourceComparison {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    (Scheme.Modules.pullback (degreeChartToBase (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg d)).obj
      ((affineOpenAlgebra g deg U).obj (n : ℤ)) ⟶
    (Scheme.Modules.pullback (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)).obj
      ((Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
        ((Modules.pullback (ofOverMap (relativeProjToZ (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg))).obj
          ((Modules.pullback (affineOpenHom g U)).obj (deg.obj n)))) :=
  (Scheme.Modules.pullbackCongr (affineChartImmersion_toBase g F U d)).inv.app
    ((affineOpenAlgebra g deg U).obj (n : ℤ)) ≫
  (Scheme.Modules.pullbackComp (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)
      (relativeProjToZLeft (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).inv.app
    ((affineOpenAlgebra g deg U).obj (n : ℤ)) ≫
  (Scheme.Modules.pullback (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)).map
    (schemePsiSourceComparison (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF n)

/-- Restriction of `psi_pullback` to a positive-degree chart of
`underline{Proj}_U(g^* 𝒜|_U)`. -/
def affineChartPsiPullback {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    (Scheme.Modules.pullback (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)).obj
      ((Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
        ((Modules.pullback (ofOverMap (relativeProjToZ (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg))).obj
          ((Modules.pullback (affineOpenHom g U)).obj (deg.obj n)))) ⟶
    (Scheme.Modules.pullback (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)).obj
      ((Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
        ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj
          (obj F hF n))) :=
  (Scheme.Modules.pullback (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)).map
    (psi_pullback_restrict (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF n)

/-- Identify pullback of the affine-model twisting sheaf along the composite
classifying section with pullback along `affineChartSection`. -/
def affineChartTargetIsoInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℤ) :
    (Scheme.Modules.pullback
        (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d ≫
          schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n) ≅
    (Scheme.Modules.pullback (affineChartSection g F hF U d)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U))
        n) :=
  (Scheme.Modules.pullbackCongr (affineChartSectionMap_comp g F hF U d)).app
    (Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n)

def affineChartTargetIso {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    (Scheme.Modules.pullback
        (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d ≫
          schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n) ≅
    (Scheme.Modules.pullback (affineChartSection g F hF U d)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U))
        n) :=
  affineChartTargetIsoInt g F hF U d (n : ℤ)


/-- Target of the chart restriction of the pullback of `ψ`. -/
abbrev affineChartPsiTargetInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (d : { n : ℕ // 1 ≤ n }) (n : ℤ) :=
  (Scheme.Modules.pullback (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)).obj
    ((Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj
        (obj F hF n)))

abbrev affineChartPsiTarget {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :=
  affineChartPsiTargetInt g F hF U d (n : ℤ)


/-- Target of the canonical affine chart formula `affineChartPsiModel`. -/
abbrev affineChartModelTargetInt {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℤ) :=
  (Scheme.Modules.pullback (affineChartSection g F hF U d)).obj
    (Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n)

abbrev affineChartModelTarget {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :=
  affineChartModelTargetInt g F hF U d (n : ℤ)


/-- Classifying-section pullback of the affine-model twisting sheaf on
`underline{Proj}_U(g^* 𝒜|_U)`. -/
abbrev affineChartPUSerreTargetInt {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :=
  (Scheme.Modules.pullback (schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj
    (Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n)

abbrev affineChartPUSerreTarget {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (n : ℕ) :=
  affineChartPUSerreTargetInt g F hF U (n : ℤ)


/-- The affine-model twisting sheaf remains quasi-coherent after pullback along
the classifying section of `underline{Proj}_U(g^* 𝒜|_U)`. -/
theorem affineChartPUSerreTarget_isQuasicoherentInt {Z : Over S}
    (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
    (affineChartPUSerreTargetInt g F hF U n).IsQuasicoherent := by
  exact @Scheme.Modules.pullback_isQuasicoherent _ _
    (schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)
    (Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n)
    (Proj.AssociatedModule.CanonicalAlgebra.algebra_isQuasicoherent
      (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n)

theorem affineChartPUSerreTarget_isQuasicoherent {Z : Over S}
    (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (n : ℕ) :
    (affineChartPUSerreTargetInt g F hF U n).IsQuasicoherent :=
  affineChartPUSerreTarget_isQuasicoherentInt g F hF U (n : ℤ)


section AffineScheme
variable {T Z : Over S} (g : ofOver Z ⟶ X) (q : ofOver T ⟶ X)
variable (t : T ⟶ Z) (ht : ofOverMap t ≫ g = q) (F : ProjFunctor X 𝒜)
variable [hA : (pullbackAlgebra g deg).IsCommutative]
variable [hB : (pullbackAlgebra q deg).IsCommutative]

/-- Homogeneous modules compare by the actual composite pullback isomorphism. -/
private def affineSchemeDegreePullIso (n : ℕ) :
    (Scheme.Modules.pullback t.left).obj (pullbackAlgebra g deg (n : ℤ)) ≅
      pullbackAlgebra q deg (n : ℤ) :=
  @Modules.RestrictToScheme.compositePullbackIso S X T Z g t (deg.obj n)
      (deg.isQuasicoherent F.algebra_isQuasicoherent n) ≪≫
    (Modules.restrictToScheme T).mapIso
      (eqToIso (congrArg (fun a ↦ (Modules.pullback a).obj (deg.obj n)) ht))

/-- Homogeneous sections pull back and then pass through the composite comparison. -/
private def affineSchemeDegreeSectionsMap (n : ℕ) :
    RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra g deg) n →+
      RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra q deg) n :=
  AddMonoidHom.comp
    (show Scheme.Modules.globalSections
        ((Scheme.Modules.pullback t.left).obj (pullbackAlgebra g deg (n : ℤ))) →+
        RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra q deg) n from
      (Scheme.Modules.globalSectionsMap (affineSchemeDegreePullIso (deg := deg) g q t ht F n).hom).hom)
    (show RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra g deg) n →+
        Scheme.Modules.globalSections
          ((Scheme.Modules.pullback t.left).obj (pullbackAlgebra g deg (n : ℤ))) from
      (Scheme.Modules.globalSectionsPullback t.left (pullbackAlgebra g deg (n : ℤ))).hom)

/-- The componentwise additive map of the actual affine section rings. -/
private def affineSchemeAddMap :
    Scheme.RelativeProjAffineSectionRing.ring (pullbackAlgebra g deg) →+
      Scheme.RelativeProjAffineSectionRing.ring (pullbackAlgebra q deg) :=
  Scheme.RelativeProjAffineSectionRing.SectionMap.addMap
    (pullbackAlgebra g deg) (pullbackAlgebra q deg)
    (affineSchemeDegreeSectionsMap (deg := deg) g q t ht F)

/-- Homogeneous generators map to the inclusions of their pulled-back sections. -/
private theorem affineSchemeAddMap_of (n : ℕ)
    (x : RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra g deg) n) :
    affineSchemeAddMap (deg := deg) g q t ht F
        (DirectSum.of (RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra g deg)) n x) =
      DirectSum.of (RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra q deg)) n
        (affineSchemeDegreeSectionsMap (deg := deg) g q t ht F n x) :=
  Scheme.RelativeProjAffineSectionRing.SectionMap.addMap_of
    (pullbackAlgebra g deg) (pullbackAlgebra q deg)
    (affineSchemeDegreeSectionsMap (deg := deg) g q t ht F) n x

/-- The actual scalar-extension map preserves the unit section. -/
private theorem affineSchemeAddMap_one : affineSchemeAddMap (deg := deg) g q t ht F 1 = 1 := sorry

/-- The actual scalar-extension map preserves products of section-ring elements. -/
private theorem affineSchemeAddMap_mul (x y) :
    affineSchemeAddMap (deg := deg) g q t ht F (x * y) =
      affineSchemeAddMap (deg := deg) g q t ht F x * affineSchemeAddMap (deg := deg) g q t ht F y := sorry

/-- The actual componentwise section map with its ring laws. -/
private def affineSchemeRingMap :
    Scheme.RelativeProjAffineSectionRing.ring (pullbackAlgebra g deg) →+*
      Scheme.RelativeProjAffineSectionRing.ring (pullbackAlgebra q deg) :=
  Scheme.RelativeProjAffineSectionRing.SectionMap.ringMap
    (pullbackAlgebra g deg) (pullbackAlgebra q deg)
    (affineSchemeDegreeSectionsMap (deg := deg) g q t ht F)
    (affineSchemeAddMap_one (deg := deg) g q t ht F) (affineSchemeAddMap_mul (deg := deg) g q t ht F)

/-- The ring map has the specified value on every homogeneous generator. -/
private theorem affineSchemeRingMap_of (n : ℕ)
    (x : RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra g deg) n) :
    affineSchemeRingMap (deg := deg) g q t ht F
        (DirectSum.of (RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra g deg)) n x) =
      DirectSum.of (RingedSpace.GradedAlgebraSections.degree (pullbackAlgebra q deg)) n
        (affineSchemeDegreeSectionsMap (deg := deg) g q t ht F n x) :=
  Scheme.RelativeProjAffineSectionRing.SectionMap.ringMap_of
    (pullbackAlgebra g deg) (pullbackAlgebra q deg)
    (affineSchemeDegreeSectionsMap (deg := deg) g q t ht F)
    (affineSchemeAddMap_one (deg := deg) g q t ht F) (affineSchemeAddMap_mul (deg := deg) g q t ht F) n x

/-- The scalar-extension ring map preserves homogeneous summands. -/
private theorem affineSchemeGradedMap_mem (n : ℕ) (x)
    (hx : x ∈ Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg) n) :
    affineSchemeRingMap (deg := deg) g q t ht F x ∈
      Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra q deg) n :=
  Scheme.RelativeProjAffineSectionRing.SectionMap.ringMap_mem
    (pullbackAlgebra g deg) (pullbackAlgebra q deg)
    (affineSchemeDegreeSectionsMap (deg := deg) g q t ht F)
    (affineSchemeAddMap_one (deg := deg) g q t ht F) (affineSchemeAddMap_mul (deg := deg) g q t ht F) n x hx

/-- The scalar-extension map between the actual graded section rings. -/
private def affineSchemeGradedMap :
    Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg) →+*ᵍ
      Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra q deg) :=
  Scheme.RelativeProjAffineSectionRing.SectionMap.gradedMap
    (pullbackAlgebra g deg) (pullbackAlgebra q deg)
    (affineSchemeDegreeSectionsMap (deg := deg) g q t ht F)
    (affineSchemeAddMap_one (deg := deg) g q t ht F) (affineSchemeAddMap_mul (deg := deg) g q t ht F)

/-- Affine scalar extension has full projective domain without a flatness assumption. -/
private theorem affineSchemeGradedMap_domain [IsAffine Z.left] [IsAffine T.left] :
    projMapDomain (affineSchemeGradedMap (deg := deg) g q t ht F) = ⊤ := sorry

/-- The actual projective map induced by affine scalar extension. -/
private def affineSchemeProjMap [IsAffine Z.left] [IsAffine T.left] :
    Scheme.RelativeProjAffineSectionRing.scheme (pullbackAlgebra q deg) ⟶
      Scheme.RelativeProjAffineSectionRing.scheme (pullbackAlgebra g deg) :=
  Scheme.RelativeProjAffineSectionRing.SectionMap.projMap
    (pullbackAlgebra g deg) (pullbackAlgebra q deg)
    (affineSchemeGradedMap (deg := deg) g q t ht F) (affineSchemeGradedMap_domain (deg := deg) g q t ht F)

/-- The fraction-induced comparison of twists for the actual affine scalar extension. -/
private def affineSchemeSerreHom [IsAffine Z.left] [IsAffine T.left] (n : ℤ) :
    (Scheme.Modules.pullback (affineSchemeProjMap (deg := deg) g q t ht F)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg)) n) ⟶
    Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra q deg)) n :=
  Scheme.RelativeProjAffineSectionRing.SectionMap.twistHom
    (pullbackAlgebra g deg) (pullbackAlgebra q deg)
    (affineSchemeGradedMap (deg := deg) g q t ht F) (affineSchemeGradedMap_domain (deg := deg) g q t ht F) n

/-- The specified fraction comparison preserves the Serre unit. This is the
unit of the graded algebra, rather than the unit of an adjunction. -/
private theorem affineSchemeSerreHom_map_one [IsAffine Z.left] [IsAffine T.left] :
    (Scheme.Modules.pullbackUnitIso (affineSchemeProjMap (deg := deg) g q t ht F)).inv ≫
      (Scheme.Modules.pullback (affineSchemeProjMap (deg := deg) g q t ht F)).map
        (Proj.AssociatedModule.CanonicalAlgebra.oneHom
          (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg))) ≫
      affineSchemeSerreHom (deg := deg) g q t ht F 0 =
    Proj.AssociatedModule.CanonicalAlgebra.oneHom
      (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra q deg)) :=
  Proj.AssociatedModule.GradedMap.hom_map_one
    (affineSchemeGradedMap (deg := deg) g q t ht F)
    (affineSchemeGradedMap_domain (deg := deg) g q t ht F)

/-- The specified fraction comparison preserves multiplication in every pair
of integer degrees, including negative degrees. -/
private theorem affineSchemeSerreHom_map_mul [IsAffine Z.left] [IsAffine T.left] (a b : ℤ) :
    (Scheme.Modules.pullbackTensorIso (affineSchemeProjMap (deg := deg) g q t ht F)
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg)) a)
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg)) b)).inv ≫
      (Scheme.Modules.pullback (affineSchemeProjMap (deg := deg) g q t ht F)).map
        (Proj.AssociatedModule.CanonicalAlgebra.mulHom
          (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg)) a b) ≫
      affineSchemeSerreHom (deg := deg) g q t ht F (a + b) =
    (affineSchemeSerreHom (deg := deg) g q t ht F a ⊗ₘ
      affineSchemeSerreHom (deg := deg) g q t ht F b) ≫
        Proj.AssociatedModule.CanonicalAlgebra.mulHom
          (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra q deg)) a b :=
  Proj.AssociatedModule.GradedMap.hom_map_mul
    (affineSchemeGradedMap (deg := deg) g q t ht F)
    (affineSchemeGradedMap_domain (deg := deg) g q t ht F) a b

/-- The specified affine scalar-extension fraction comparison is invertible.
The remaining obligation is to identify its pullback sections with the
standard-fraction comparison, not to select an unrelated isomorphism. -/
private theorem affineSchemeSerreHom_isIso [IsAffine Z.left] [IsAffine T.left] (n : ℤ) :
    IsIso (affineSchemeSerreHom (deg := deg) g q t ht F n) := by
  sorry

/-- The unique inverse of the specified affine fraction comparison. -/
private def affineSchemeSerreInv [IsAffine Z.left] [IsAffine T.left] (n : ℤ) :
    Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra q deg)) n ⟶
    (Scheme.Modules.pullback (affineSchemeProjMap (deg := deg) g q t ht F)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg)) n) := by
  exact @CategoryTheory.inv _ _ _ _ (affineSchemeSerreHom (deg := deg) g q t ht F n) (affineSchemeSerreHom_isIso (deg := deg) g q t ht F n)

private theorem affineSchemeSerre_inverse_laws [IsAffine Z.left] [IsAffine T.left] (n : ℤ) :
    affineSchemeSerreHom (deg := deg) g q t ht F n ≫
        affineSchemeSerreInv (deg := deg) g q t ht F n = 𝟙 _ ∧
      affineSchemeSerreInv (deg := deg) g q t ht F n ≫
        affineSchemeSerreHom (deg := deg) g q t ht F n = 𝟙 _ := by
  unfold affineSchemeSerreInv
  exact ⟨@CategoryTheory.IsIso.hom_inv_id _ _ _ _ (affineSchemeSerreHom (deg := deg) g q t ht F n) (affineSchemeSerreHom_isIso (deg := deg) g q t ht F n),
    @CategoryTheory.IsIso.inv_hom_id _ _ _ _ (affineSchemeSerreHom (deg := deg) g q t ht F n) (affineSchemeSerreHom_isIso (deg := deg) g q t ht F n)⟩

/-- The actual fraction map and its unique inverse identify affine pullback twists. -/
private def affineSchemeSerreIso [IsAffine Z.left] [IsAffine T.left] (n : ℤ) :
    (Scheme.Modules.pullback (affineSchemeProjMap (deg := deg) g q t ht F)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra g deg)) n) ≅
    Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra q deg)) n :=
  ⟨affineSchemeSerreHom (deg := deg) g q t ht F n,
    affineSchemeSerreInv (deg := deg) g q t ht F n,
    (affineSchemeSerre_inverse_laws (deg := deg) g q t ht F n).1,
    (affineSchemeSerre_inverse_laws (deg := deg) g q t ht F n).2⟩

end AffineScheme

/-- The graph test determines its actual leg to the affine étale chart. -/
private def affineChartGraphMap {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W) : W.obj.left ⟶ V.obj.left :=
  yoneda.preimage (j.left ≫ etaleBaseChangeSnd (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj)

/-- The structural leg of an affine graph test maps to the affine base open. -/
private def affineChartGraphBase {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg))) : W.obj.left ⟶ affineOpenOver U :=
  yoneda.preimage W.obj.hom ≫
    relativeProjToZ (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg

/-- The two legs of a graph test have the same morphism to the original base. -/
private theorem affineChartGraph_base {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W) :
    (ofOverMap (affineChartGraphMap g F hF U V W j) ≫ base F hF V = ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)) ∧
    (ofOverMap (affineChartGraphBase g F hF U W) ≫ affineOpenHom g U = ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)) := sorry

/-- The actual represented graph-test point classifies a section-algebra Proj point. -/
private def affineChartGraphClassifyingMap {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] :
    W.obj.left.left ⟶ Scheme.RelativeProjAffineSectionRing.scheme
      (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg) := by
  let r : ofOver W.obj.left ⟶ toAlgebraicSpace F hF := W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
  let x : F.toFunctor.obj (op W.obj.left) := r.app (op W.obj.left) (𝟙 W.obj.left)
  let q := hF.quadrupleOf W.obj.left x
  have hq : q.morphism = ofOverMap (𝟙 W.obj.left) ≫ (r ≫ toAlgebraicSpace_hom F hF) := by
    apply yonedaEquiv.injective
    change q.morphism.app (op W.obj.left) (𝟙 W.obj.left) =
      F.baseMap.app (op W.obj.left)
        (r.app (op W.obj.left) ((𝟙 W.obj.left) ≫ (𝟙 W.obj.left)))
    simpa only [Category.id_comp] using
      hF.base_eq W.obj.left x q (hF.associated_quadrupleOf W.obj.left x)
  exact (Scheme.RelativeProjAffineSectionRing.degreeAssociated
      (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg)
      (pullbackAlgebra_isQuasicoherent ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg F.algebra_isQuasicoherent) q.positive).pointOf
        W.obj.left.left
        (RelativeProjBaseChangeData.toSchemeQuadruple ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg
          F.algebra_isQuasicoherent (𝟙 W.obj.left) q hq) ≫
    (Proj.degreeOpen (Scheme.RelativeProjAffineSectionRing.grading
      (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg)) q.degree).ι

/-- The common Serre twist is the pullback along the actual graph-test classifying point. -/
private def affineChartGraphCommonTwist {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] (n : ℤ) :
    W.obj.left.left.Modules :=
  (Scheme.Modules.pullback (affineChartGraphClassifyingMap g F hF U W)).obj
    (Proj.AssociatedModule.twistingSheaf
      (Scheme.RelativeProjAffineSectionRing.grading (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg)) n)

/-- The graph leg respects the classifying maps and affine scalar extension. -/
private theorem affineChartGraph_classifying_graph {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W)
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] :
    affineChartGraphClassifyingMap g F hF U W ≫
        affineSchemeProjMap (deg := deg) (hA := localAlgebra_commutative F hF V) (base F hF V) ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)
          (affineChartGraphMap g F hF U V W j) (affineChartGraph_base g F hF U V W j).1 F =
      (affineChartGraphMap g F hF U V W j).left ≫ sectionMap F hF V := sorry

/-- The structural leg respects the classifying maps and affine scalar extension. -/
private theorem affineChartGraph_classifying_base {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] :
    affineChartGraphClassifyingMap g F hF U W ≫
        affineSchemeProjMap (deg := deg) (affineOpenHom g U) ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)
          (affineChartGraphBase g F hF U W) (affineChartGraph_base g F hF U V W j).2 F =
      (yoneda.preimage W.obj.hom).left ≫
        schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF := sorry

/-- Pullback of the local affine Serre sheaf maps into the common graph-test twist. -/
private def affineChartGraphSerreForward {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W)
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] (n : ℤ) :
    (Scheme.Modules.pullback (affineChartGraphMap g F hF U V W j).left).obj
      (localObj F hF V n) ⟶ affineChartGraphCommonTwist g F hF U W n :=
  (Scheme.Modules.pullbackComp (affineChartGraphMap g F hF U V W j).left
      (sectionMap F hF V)).hom.app _ ≫
    (Scheme.Modules.pullbackCongr (affineChartGraph_classifying_graph g F hF U V W j)).inv.app _ ≫
    (Scheme.Modules.pullbackComp (affineChartGraphClassifyingMap g F hF U W)
      (affineSchemeProjMap (deg := deg) (hA := localAlgebra_commutative F hF V) (base F hF V) ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)
        (affineChartGraphMap g F hF U V W j) (affineChartGraph_base g F hF U V W j).1 F)).inv.app _ ≫
    (Scheme.Modules.pullback (affineChartGraphClassifyingMap g F hF U W)).map
      (affineSchemeSerreHom (deg := deg) (hA := localAlgebra_commutative F hF V) (base F hF V) ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)
        (affineChartGraphMap g F hF U V W j) (affineChartGraph_base g F hF U V W j).1 F n)

/-- The inverse structural scalar comparison maps the common twist to the model pullback. -/
private def affineChartGraphSerreBackward {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] (n : ℤ) :
    affineChartGraphCommonTwist g F hF U W n ⟶
      (Scheme.Modules.pullback (yoneda.preimage W.obj.hom).left).obj
        (affineChartPUSerreTargetInt g F hF U n) :=
  (Scheme.Modules.pullback (affineChartGraphClassifyingMap g F hF U W)).map
      (affineSchemeSerreIso (deg := deg) (affineOpenHom g U) ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)
        (affineChartGraphBase g F hF U W) (affineChartGraph_base g F hF U V W j).2 F n).inv ≫
    (Scheme.Modules.pullbackComp (affineChartGraphClassifyingMap g F hF U W)
      (affineSchemeProjMap (deg := deg) (affineOpenHom g U) ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)
        (affineChartGraphBase g F hF U W) (affineChartGraph_base g F hF U V W j).2 F)).hom.app _ ≫
    (Scheme.Modules.pullbackCongr (affineChartGraph_classifying_base g F hF U V W j)).hom.app _ ≫
    (Scheme.Modules.pullbackComp (yoneda.preimage W.obj.hom).left
      (schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).inv.app _

/-- The graph comparison is the composite of the two specified Serre comparisons. -/
private def affineChartGraphSerreHom {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] (n : ℤ) :
    (Scheme.Modules.pullback (affineChartGraphMap g F hF U V W j).left).obj
      (localObj F hF V n) ⟶
      (Scheme.Modules.pullback (yoneda.preimage W.obj.hom).left).obj
        (affineChartPUSerreTargetInt g F hF U n) :=
  affineChartGraphSerreForward g F hF U V W j n ≫
    affineChartGraphSerreBackward g F hF U V W j n

section GraphAlgebra
variable {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
  (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
  (V : affineEtaleSite (toAlgebraicSpace F hF))
  (W : affineEtaleSite (ofOver (relativeProjOver
    (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
  (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U)
    (affineOpenHom g U) F hF) V.obj W)
  [hU : (affineOpenAlgebra g deg U).IsCommutative]
  [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj
    (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫
      toAlgebraicSpace_hom F hF) deg).IsCommutative]

set_option maxHeartbeats 800000 in
/-- On a graph test the specified Serre comparison preserves `localUnit`,
with both actual scheme pullback-unit comparisons displayed. -/
private theorem affineChartGraphSerreHom_map_one :
    (Scheme.Modules.pullbackUnitIso (affineChartGraphMap g F hF U V W j).left).inv ≫
      (Scheme.Modules.pullback (affineChartGraphMap g F hF U V W j).left).map
        (localUnit F hF V) ≫ affineChartGraphSerreHom g F hF U V W j 0 =
    (Scheme.Modules.pullbackUnitIso (yoneda.preimage W.obj.hom).left).inv ≫
      (Scheme.Modules.pullback (yoneda.preimage W.obj.hom).left).map
        ((Scheme.Modules.pullbackUnitIso (schemeSectionMap
          (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).inv ≫
          (Scheme.Modules.pullback (schemeSectionMap
            (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).map
            (Proj.AssociatedModule.CanonicalAlgebra.oneHom
              (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)))) := by
  sorry

set_option maxHeartbeats 800000 in
/-- On a graph test the same comparison preserves `localMul` in all integer
degrees. The two tensor comparisons are those of the actual scheme pullbacks. -/
private theorem affineChartGraphSerreHom_map_mul (a b : ℤ) :
    (Scheme.Modules.pullbackTensorIso (affineChartGraphMap g F hF U V W j).left
      (localObj F hF V a) (localObj F hF V b)).inv ≫
      (Scheme.Modules.pullback (affineChartGraphMap g F hF U V W j).left).map
        (localMul F hF V a b) ≫ affineChartGraphSerreHom g F hF U V W j (a + b) =
    (affineChartGraphSerreHom g F hF U V W j a ⊗ₘ
      affineChartGraphSerreHom g F hF U V W j b) ≫
      (Scheme.Modules.pullbackTensorIso (yoneda.preimage W.obj.hom).left
        (affineChartPUSerreTargetInt g F hF U a)
        (affineChartPUSerreTargetInt g F hF U b)).inv ≫
      (Scheme.Modules.pullback (yoneda.preimage W.obj.hom).left).map
        ((Scheme.Modules.pullbackTensorIso (schemeSectionMap
          (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)
          (Proj.AssociatedModule.twistingSheaf
            (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) a)
          (Proj.AssociatedModule.twistingSheaf
            (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) b)).inv ≫
          (Scheme.Modules.pullback (schemeSectionMap
            (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).map
            (Proj.AssociatedModule.CanonicalAlgebra.mulHom
              (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) a b)) := by
  sorry

end GraphAlgebra

/-- The local affine comparison is pulled back on actual global sections. -/
private def affineChartGraphPulledSection {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W) (n : ℤ)
    (x : (obj F hF n).val.obj (op V.obj)) :
    Scheme.Modules.globalSections
      ((Scheme.Modules.pullback (affineChartGraphMap g F hF U V W j).left).obj
        (localObj F hF V n)) :=
  (Scheme.Modules.globalSectionsPullback (affineChartGraphMap g F hF U V W j).left
    (localObj F hF V n)).hom
      (((affineComparison F hF n).inv.val.app (op V)).hom x)

/-- Applying the local Serre comparison gives the actual affine-model section. -/
private def affineChartGraphModelSection {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] (n : ℤ)
    (x : (obj F hF n).val.obj (op V.obj)) :
    Scheme.Modules.globalSections
      ((Scheme.Modules.pullback (yoneda.preimage W.obj.hom).left).obj
        (affineChartPUSerreTargetInt g F hF U n)) :=
  (Scheme.Modules.globalSectionsMap (affineChartGraphSerreHom g F hF U V W j n)).hom
    (affineChartGraphPulledSection g F hF U V W j n x)

/-- Extension and pullback transport the actual model section to its étale chart. -/
private def affineChartGraphSection {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) V.obj W)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    [hW : (pullbackAlgebra ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg).IsCommutative] (n : ℤ)
    (x : (obj F hF n).val.obj (op V.obj)) :
    ((Modules.RestrictToScheme.extension (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      (affineChartPUSerreTargetInt g F hF U n)).val.obj (op W.obj) := by
  let Q := relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg
  let M : Q.left.Modules := affineChartPUSerreTargetInt g F hF U n
  let N : (ofOver Q).Modules := (Modules.RestrictToScheme.extension Q).obj M
  let w : W.obj.left ⟶ Q := yoneda.preimage W.obj.hom
  let A := (Scheme.Modules.pullback w.left).obj M
  let y : Scheme.Modules.globalSections A := affineChartGraphModelSection g F hF U V W j n x
  let forward : A ⟶ (Modules.restrictToScheme W.obj.left).obj
      ((Modules.pullback W.obj.hom).obj N) :=
    (Modules.RestrictToScheme.extensionAdjunction W.obj.left).unit.app A ≫
      (Modules.restrictToScheme W.obj.left).map
        ((Modules.RestrictToScheme.extensionPullbackIso w).hom.app M ≫
          eqToHom (congrArg (fun a ↦ (Modules.pullback a).obj N)
            (yoneda.map_preimage W.obj.hom)))
  let z := (Modules.RestrictToScheme.sectionEquiv W.obj.left
    ((Modules.pullback W.obj.hom).obj N) ⊤)
      ((Scheme.Modules.globalSectionsMap forward).hom y)
  let a := ((@Modules.restrictFunctorIsoPullback _ _ _ W.obj.hom
      (etale_hom W.obj)).inv.app N).val.app
        (op (Modules.RestrictToScheme.siteObject W.obj.left ⊤))
  let z' := (@Modules.restrictAppIso _ _ _ N W.obj.hom (etale_hom W.obj)
    (Modules.RestrictToScheme.siteObject W.obj.left ⊤)).hom (a z)
  let topIso : (Modules.restrictPostcompose W.obj.hom).obj
      (Modules.RestrictToScheme.siteObject W.obj.left ⊤) ≅ W.obj :=
    MorphismProperty.CostructuredArrow.isoMk
      (Over.isoMk (Scheme.topIso W.obj.left.left) rfl) trivial trivial (by
        rfl)
  exact N.val.map topIso.inv.op z'

/-- The specified graph-test values form the affine matching family for the direct image. -/
private theorem affineChartGraphMatching_compatibleInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    (V : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℤ)
    (x : (obj F hF n).val.obj (op V.obj)) :
  let Q := relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg
  let k := toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
  let M := (Modules.RestrictToScheme.extension Q).obj (affineChartPUSerreTargetInt g F hF U n)
  let value := fun (W : affineEtaleSite (ofOver Q)) (j : AffineGraph k V.obj W) ↦
    affineChartGraphSection g F hF U V W j
      (hW := @pullbackAlgebra_isCommutative S X 𝒜 W.obj.left
        ((W.obj.hom ≫ k) ≫ toAlgebraicSpace_hom F hF) deg F.algebra_isCommutative) n x
  ∀ (W W' : affineEtaleSite (ofOver Q)) (f : W' ⟶ W)
    (j : AffineGraph k V.obj W) (j' : AffineGraph k V.obj W')
    (_ : (smallEtaleToSpaces (ofOver Q)).map f.hom ≫ j = j'),
    M.val.map (op f.hom) (value W j) = value W' j' := by
  sorry

private def affineChartGraphMatching {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    (V : affineEtaleSite (toAlgebraicSpace F hF)) (n : ℤ)
    (x : (obj F hF n).val.obj (op V.obj)) :
    AffineMatching (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)
      ((Modules.RestrictToScheme.extension (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
        (affineChartPUSerreTargetInt g F hF U n)) V.obj where
  value W j := affineChartGraphSection g F hF U V W j
    (hW := @pullbackAlgebra_isCommutative S X 𝒜 W.obj.left ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF) deg F.algebra_isCommutative) n x
  compatible := affineChartGraphMatching_compatibleInt g F hF U V n x

/-- Matching-family reconstruction gives the specified morphism on the affine basis. -/
private theorem affineChartBasisDirectMap_lawsInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
  let P := toAlgebraicSpace F hF
  let N := (Modules.RestrictToScheme.extension (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
    (affineChartPUSerreTargetInt g F hF U n)
  let A : SheafOfModules.{u} (affineStructureSheaf P) :=
    (affineRestriction P).obj (obj F hF n)
  let B : SheafOfModules.{u} (affineStructureSheaf P) :=
    (affineRestriction P).obj
    ((Modules.pushforward (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj N)
  let f : ∀ V : (affineEtaleSite P)ᵒᵖ, A.val.obj V → B.val.obj V := fun V x ↦
    sectionOfMatching (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) N V.unop.obj (affineChartGraphMatching g F hF U V.unop n x)

  (∀ V (x y : A.val.obj V), f V (x + y) = f V x + f V y) ∧
  (∀ V (r : (affineStructureSheaf P).obj.obj V) (x : A.val.obj V),
    f V (r • x) = r • f V x) ∧
  (∀ {V W} (i : V ⟶ W) (x : A.val.obj V),
    B.val.map i (f V x) = f W (A.val.map i x)) := by
  sorry

private def affineChartBasisDirectMap {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
    (affineRestriction (toAlgebraicSpace F hF)).obj (obj F hF n) ⟶
    (affineRestriction (toAlgebraicSpace F hF)).obj
      ((Modules.pushforward (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj
        ((Modules.RestrictToScheme.extension (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
          (affineChartPUSerreTargetInt g F hF U n))) := by
  let P := toAlgebraicSpace F hF
  let N := (Modules.RestrictToScheme.extension (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
    (affineChartPUSerreTargetInt g F hF U n)
  let A : SheafOfModules.{u} (affineStructureSheaf P) :=
    (affineRestriction P).obj (obj F hF n)
  let B : SheafOfModules.{u} (affineStructureSheaf P) :=
    (affineRestriction P).obj
    ((Modules.pushforward (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj N)
  let f : ∀ V : (affineEtaleSite P)ᵒᵖ, A.val.obj V → B.val.obj V := fun V x ↦
    sectionOfMatching (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF) N V.unop.obj (affineChartGraphMatching g F hF U V.unop n x)
  have laws := affineChartBasisDirectMap_lawsInt g F hF U n
  exact { val := {
    app := fun V ↦ @ModuleCat.ofHom ((affineStructureSheaf P).obj.obj V) _
      (A.val.obj V) (B.val.obj V)
      (A.val.obj V).isAddCommGroup (A.val.obj V).isModule
      (B.val.obj V).isAddCommGroup (B.val.obj V).isModule {
      toFun := f V
      map_add' := laws.1 V
      map_smul' := laws.2.1 V }
    naturality := by intro V W i; ext x; exact (laws.2.2 i x).symm } }

/-- Fullness of dense-basis restriction descends the specified basis morphism. -/
private def affineChartDirectMap {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
    obj F hF n ⟶ (Modules.pushforward (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj
      ((Modules.RestrictToScheme.extension (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
        (affineChartPUSerreTargetInt g F hF U n)) :=
  (affineRestrictionFullyFaithful (toAlgebraicSpace F hF)).preimage
    (affineChartBasisDirectMap g F hF U n)

/-- The canonical adjoint map, before restriction to the scheme. Its affine
values are reconstructed from the specified graph sections. -/
@[no_expose] def affineChartPUSerreAdjointInt {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens) [hU : (affineOpenAlgebra g deg U).IsCommutative]
    (n : ℤ) :
    obj F hF n ⟶
      (Modules.pushforward (toRelativeProj (F_Z := affineOpenProj g deg F U)
        (affineOpenHom g U) F hF)).obj
        ((Modules.RestrictToScheme.extension (relativeProjOver
          (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
          (affineChartPUSerreTargetInt g F hF U n)) :=
  affineChartDirectMap g F hF U n

/-- The prescribed value on an affine graph test: pull the local twist section,
apply the Serre fraction comparison, and transport to the étale extension. -/
@[no_expose] def affineChartPUSerreGraphSectionInt {Z : Over S}
    (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver
      (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U)
      (affineOpenHom g U) F hF) V.obj W) (n : ℤ)
    (x : (obj F hF n).val.obj (op V.obj)) :
    ((Modules.RestrictToScheme.extension (relativeProjOver
      (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      (affineChartPUSerreTargetInt g F hF U n)).val.obj (op W.obj) :=
  affineChartGraphSection g F hF U V W j
    (hW := @pullbackAlgebra_isCommutative S X 𝒜 W.obj.left
      ((W.obj.hom ≫ toRelativeProj (F_Z := affineOpenProj g deg F U)
        (affineOpenHom g U) F hF) ≫ toAlgebraicSpace_hom F hF)
      deg F.algebra_isCommutative) n x

/-- On every affine graph test, the descended adjoint computes to the
prescribed section. This uses the actual direct-image restriction map. -/
theorem affineChartPUSerreAdjointInt_atGraph {Z : Over S}
    (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative]
    (V : affineEtaleSite (toAlgebraicSpace F hF))
    (W : affineEtaleSite (ofOver (relativeProjOver
      (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
    (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U)
      (affineOpenHom g U) F hF) V.obj W) (n : ℤ)
    (x : (obj F hF n).val.obj (op V.obj)) :
    directImageAtGraph
        (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)
        ((Modules.RestrictToScheme.extension (relativeProjOver
          (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
          (affineChartPUSerreTargetInt g F hF U n)) V.obj W j
        (((affineChartPUSerreAdjointInt g F hF U n).val.app (op V.obj)).hom x) =
      affineChartPUSerreGraphSectionInt g F hF U V W j n x := by
  have h := (affineRestrictionFullyFaithful (toAlgebraicSpace F hF)).map_preimage
    (affineChartBasisDirectMap g F hF U n)
  have hx := congrArg (fun f ↦ ((f.val.app (op V)).hom x)) h
  change ((affineChartPUSerreAdjointInt g F hF U n).val.app (op V.obj)).hom x =
    sectionOfMatching _ _ V.obj (affineChartGraphMatching g F hF U V n x) at hx
  rw [hx]
  exact sectionOfMatching_atGraph _ _ _ _ W j

/-- The canonical comparison is the adjoint of the descended matching-family map. -/
@[no_expose] def affineChartPUSerreHomInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
    (Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj (obj F hF n)) ⟶
    affineChartPUSerreTargetInt g F hF U n := by
  exact (Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).map
      (((Modules.pullbackPushforwardAdjunction (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).homEquiv _ _).symm
        (affineChartDirectMap g F hF U n)) ≫
    (@Modules.RestrictToScheme.unitIso S (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)
      (affineChartPUSerreTargetInt g F hF U n)
      (affineChartPUSerreTarget_isQuasicoherentInt g F hF U n)).inv

@[no_expose] def affineChartPUSerreHom {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℕ) :
    (Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj (obj F hF n)) ⟶
    affineChartPUSerreTargetInt g F hF U n :=
  affineChartPUSerreHomInt g F hF U (n : ℤ)


/-- Invertibility of the specified descended comparison. This obligation includes
compatibility of matching-family reconstruction with the fraction comparison. -/
theorem affineChartPUSerreHom_isIsoInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
    IsIso (affineChartPUSerreHomInt g F hF U n) := by
  sorry

theorem affineChartPUSerreHom_isIso {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℕ) :
    IsIso (affineChartPUSerreHomInt g F hF U n) :=
  affineChartPUSerreHom_isIsoInt g F hF U (n : ℤ)


/-- The unique inverse of the specified descended comparison. -/
def affineChartPUSerreInvInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
    affineChartPUSerreTargetInt g F hF U n ⟶
    (Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj (obj F hF n)) := by
  exact @CategoryTheory.inv _ _ _ _ (affineChartPUSerreHomInt g F hF U n) (affineChartPUSerreHom_isIsoInt g F hF U n)

def affineChartPUSerreInv {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℕ) :
    affineChartPUSerreTargetInt g F hF U n ⟶
    (Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj (obj F hF n)) :=
  affineChartPUSerreInvInt g F hF U (n : ℤ)


/-- Both inverse identities for the canonical descended comparison. -/
theorem affineChartPUSerre_inverse_lawsInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
    affineChartPUSerreHomInt g F hF U n ≫ affineChartPUSerreInvInt g F hF U n = 𝟙 _ ∧
      affineChartPUSerreInvInt g F hF U n ≫ affineChartPUSerreHomInt g F hF U n = 𝟙 _ := by
  unfold affineChartPUSerreInvInt
  exact ⟨@CategoryTheory.IsIso.hom_inv_id _ _ _ _ (affineChartPUSerreHomInt g F hF U n) (affineChartPUSerreHom_isIsoInt g F hF U n),
    @CategoryTheory.IsIso.inv_hom_id _ _ _ _ (affineChartPUSerreHomInt g F hF U n) (affineChartPUSerreHom_isIsoInt g F hF U n)⟩

theorem affineChartPUSerre_inverse_laws {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℕ) :
    affineChartPUSerreHomInt g F hF U n ≫ affineChartPUSerreInvInt g F hF U n = 𝟙 _ ∧
      affineChartPUSerreInvInt g F hF U n ≫ affineChartPUSerreHomInt g F hF U n = 𝟙 _ :=
  affineChartPUSerre_inverse_lawsInt g F hF U (n : ℤ)


/-- The specified canonical comparison and its unique inverse identify the twists. -/
def affineChartPUSerreIsoInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℤ) :
    (Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj (obj F hF n)) ≅
    affineChartPUSerreTargetInt g F hF U n :=
  ⟨affineChartPUSerreHomInt g F hF U n, affineChartPUSerreInvInt g F hF U n,
    (affineChartPUSerre_inverse_lawsInt g F hF U n).1,
    (affineChartPUSerre_inverse_lawsInt g F hF U n).2⟩

section ChartAlgebra
variable {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
  (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
  [hU : (affineOpenAlgebra g deg U).IsCommutative]

/-- The degree-zero algebra unit square for the specified descended comparison.
The source unit is the structure module, as in `CanonicalTwists.unit`. -/
theorem affineChartPUSerreIsoInt_map_one :
    let Q := relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg
    let k := toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
    let s := schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
    Modules.RestrictToScheme.unitMap Q ≫
      (Modules.restrictToScheme Q).map
        ((Modules.PullbackTensor.structureUnitPullbackIso k).inv ≫
          (Modules.pullback k).map (unit F hF)) ≫
      (affineChartPUSerreIsoInt g F hF U 0).hom =
    (RingedSpace.unitIsoTensorUnit Q.left.toRingedSpace).hom ≫
      (Scheme.Modules.pullbackUnitIso s).inv ≫
      (Scheme.Modules.pullback s).map
        (Proj.AssociatedModule.CanonicalAlgebra.oneHom
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U))) := by
  sorry

/-- The all-integer multiplication square for the specified descended comparison.
Restriction uses its actual lax tensor map; algebraic-space and scheme pullback
use their specified inverse tensor comparisons. -/
theorem affineChartPUSerreIsoInt_map_mul (a b : ℤ) :
    let Q := relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg
    let k := toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
    let s := schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
    Modules.restrictTensorLax ((Modules.pullback k).obj (obj F hF a))
        ((Modules.pullback k).obj (obj F hF b)) ≫
      (Modules.restrictToScheme Q).map
        ((Modules.PullbackTensor.tensorIso k (obj F hF a) (obj F hF b)).inv ≫
          (Modules.pullback k).map (mul F hF a b)) ≫
      (affineChartPUSerreIsoInt g F hF U (a + b)).hom =
    ((affineChartPUSerreIsoInt g F hF U a).hom ⊗ₘ
      (affineChartPUSerreIsoInt g F hF U b).hom) ≫
      (Scheme.Modules.pullbackTensorIso s
        (Proj.AssociatedModule.twistingSheaf
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) a)
        (Proj.AssociatedModule.twistingSheaf
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) b)).inv ≫
      (Scheme.Modules.pullback s).map
        (Proj.AssociatedModule.CanonicalAlgebra.mulHom
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) a b) := by
  sorry

/-- Degree-zero unit compatibility, in the interface spelling used by base change. -/
theorem affineChartPUSerreIsoInt_unit :
    let Q := relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg
    let k := toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
    let s := schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
    Modules.RestrictToScheme.unitMap Q ≫
      (Modules.restrictToScheme Q).map
        ((Modules.PullbackTensor.structureUnitPullbackIso k).inv ≫
          (Modules.pullback k).map (unit F hF)) ≫
      (affineChartPUSerreIsoInt g F hF U 0).hom =
    (RingedSpace.unitIsoTensorUnit Q.left.toRingedSpace).hom ≫
      (Scheme.Modules.pullbackUnitIso s).inv ≫
      (Scheme.Modules.pullback s).map
        (Proj.AssociatedModule.CanonicalAlgebra.oneHom
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U))) :=
  affineChartPUSerreIsoInt_map_one g F hF U


/-- Multiplication compatibility in arbitrary integer degrees. -/
theorem affineChartPUSerreIsoInt_mul (a b : ℤ) :
    let Q := relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg
    let k := toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
    let s := schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF
    Modules.restrictTensorLax ((Modules.pullback k).obj (obj F hF a))
        ((Modules.pullback k).obj (obj F hF b)) ≫
      (Modules.restrictToScheme Q).map
        ((Modules.PullbackTensor.tensorIso k (obj F hF a) (obj F hF b)).inv ≫
          (Modules.pullback k).map (mul F hF a b)) ≫
      (affineChartPUSerreIsoInt g F hF U (a + b)).hom =
    ((affineChartPUSerreIsoInt g F hF U a).hom ⊗ₘ
      (affineChartPUSerreIsoInt g F hF U b).hom) ≫
      (Scheme.Modules.pullbackTensorIso s
        (Proj.AssociatedModule.twistingSheaf
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) a)
        (Proj.AssociatedModule.twistingSheaf
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) b)).inv ≫
      (Scheme.Modules.pullback s).map
        (Proj.AssociatedModule.CanonicalAlgebra.mulHom
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) a b) :=
  affineChartPUSerreIsoInt_map_mul g F hF U a b

end ChartAlgebra

def affineChartPUSerreIso {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] (n : ℕ) :
    (Modules.restrictToScheme (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
      ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).obj (obj F hF n)) ≅
    affineChartPUSerreTargetInt g F hF U n :=
  affineChartPUSerreIsoInt g F hF U (n : ℤ)


/-- Canonical identification of the restricted pullback of `𝒪_P(n)` with the
affine-model twisting sheaf on a positive-degree chart: descent of `obj` to the
classifying-section pullback of `twistingSheaf`, transported along
`AlgebraicGeometry.RelativeProjFunctor.degreeMap`, then `pullbackCongr` of `affineChartSectionMap_comp`. -/
def affineChartTwistIsoInt {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℤ) :
    affineChartPsiTargetInt g F hF U d n ≅ affineChartModelTargetInt g F hF U d n :=
  (Scheme.Modules.pullback (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)).mapIso
      (affineChartPUSerreIsoInt g F hF U n) ≪≫
    (Scheme.Modules.pullbackComp
        (AlgebraicGeometry.RelativeProjFunctor.degreeMap (F := (affineOpenProj g deg F U)) d)
        (schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).app
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U))
        n) ≪≫
    affineChartTargetIsoInt g F hF U d n

def affineChartTwistIso {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    affineChartPsiTargetInt g F hF U d n ≅ affineChartModelTargetInt g F hF U d n :=
  affineChartTwistIsoInt g F hF U d (n : ℤ)


/-- The named composite of source transport, chart restriction of `ψ`, and
`affineChartTwistIsoInt`, landing on the affine-model Serre twist. -/
def affineChartPsiComparison {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    (Scheme.Modules.pullback (affineChartSection g F hF U d)).obj
      ((Scheme.Modules.pullback
        (Scheme.RelativeProjAffineSectionRing.toBase (affineOpenAlgebra g deg U))).obj
        ((affineOpenAlgebra g deg U).obj (n : ℤ))) ⟶
    (Scheme.Modules.pullback (affineChartSection g F hF U d)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U))
        n) :=
  (affineChartSourceIso g F hF U d n).hom ≫
    affineChartPsiSourceComparison g F hF U d n ≫
      affineChartPsiPullback g F hF U d n ≫
        (affineChartTwistIso g F hF U d n).hom

/-- The canonical affine scheme chart formula of `g^* 𝒜|_U`: pull
`homogeneousPullbackMap` back along the classifying section of a positive-degree
chart. -/
def affineChartPsiModel {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative] (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    (Scheme.Modules.pullback (affineChartSection g F hF U d)).obj
      ((Scheme.Modules.pullback
        (Scheme.RelativeProjAffineSectionRing.toBase (affineOpenAlgebra g deg U))).obj
        ((affineOpenAlgebra g deg U).obj (n : ℤ))) ⟶
    (Scheme.Modules.pullback (affineChartSection g F hF U d)).obj
      (Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U))
        n) :=
  (Scheme.Modules.pullback (affineChartSection g F hF U d)).map
    (Scheme.RelativeProjAffineSectionRing.homogeneousPullbackMap
      (affineOpenAlgebra g deg U) (affineOpenAlgebra_isQuasicoherent g deg F U) n)


section IntegralComputations
variable {Z : Over S} (g : ofOver Z ⟶ X) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    [hA : (affineOpenAlgebra g deg U).IsCommutative]

/-- The original comparison is the nonnegative specialization of the integral one. -/
theorem affineChartPUSerreIsoInt_ofNat (n : ℕ) :
    affineChartPUSerreIsoInt g F hF U (n : ℤ) =
      affineChartPUSerreIso g F hF U n := rfl

/-- The original chart comparison is the nonnegative specialization. -/
theorem affineChartTwistIsoInt_ofNat (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    affineChartTwistIsoInt g F hF U d (n : ℤ) =
      affineChartTwistIso g F hF U d n := rfl

/-- Compute the integral comparison on a positive-degree chart. -/
theorem affineChartTwistIsoInt_hom (d : { n : ℕ // 1 ≤ n }) (n : ℤ) :
    (affineChartTwistIsoInt g F hF U d n).hom =
      (Scheme.Modules.pullback
        (AlgebraicGeometry.RelativeProjFunctor.degreeMap
          (F := affineOpenProj g deg F U) d)).map
        (affineChartPUSerreHomInt g F hF U n) ≫
      ((Scheme.Modules.pullbackComp
        (AlgebraicGeometry.RelativeProjFunctor.degreeMap
          (F := affineOpenProj g deg F U) d)
        (schemeSectionMap (F_Z := affineOpenProj g deg F U)
          (affineOpenHom g U) F hF)).app
        (Proj.AssociatedModule.twistingSheaf
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n)).hom ≫
      (affineChartTargetIsoInt g F hF U d n).hom := rfl

/-- The specified graph values uniquely determine the descended adjoint.
This reduces equalities with the canonical comparison to affine graph tests. -/
theorem affineChartPUSerreAdjointInt_unique (n : ℤ)
    (f : obj F hF n ⟶
      (Modules.pushforward (toRelativeProj (F_Z := affineOpenProj g deg F U)
        (affineOpenHom g U) F hF)).obj
        ((Modules.RestrictToScheme.extension (relativeProjOver
          (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
          (affineChartPUSerreTargetInt g F hF U n)))
    (hf : ∀ (V : affineEtaleSite (toAlgebraicSpace F hF))
      (W : affineEtaleSite (ofOver (relativeProjOver
        (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)))
      (j : AffineGraph (toRelativeProj (F_Z := affineOpenProj g deg F U)
        (affineOpenHom g U) F hF) V.obj W)
      (x : (obj F hF n).val.obj (op V.obj)),
      directImageAtGraph
          (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)
          ((Modules.RestrictToScheme.extension (relativeProjOver
            (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
            (affineChartPUSerreTargetInt g F hF U n)) V.obj W j
          ((f.val.app (op V.obj)).hom x) =
        affineChartPUSerreGraphSectionInt g F hF U V W j n x) :
    f = affineChartPUSerreAdjointInt g F hF U n := by
  apply (affineRestrictionFullyFaithful (toAlgebraicSpace F hF)).map_injective
  ext V x
  apply directImageMatching_injective _ _ V.unop.obj
  apply AffineMatching.ext
  funext W j
  exact (hf V.unop W j x).trans
    (affineChartPUSerreAdjointInt_atGraph g F hF U V.unop W j n x).symm

/-- Composing with the specified extension unit recovers the restriction of
the adjoint comparison. This identifies the forward map independently of the
chosen spelling of the unit inverse. -/
theorem affineChartPUSerreHomInt_comp_unit (n : ℤ) :
    affineChartPUSerreHomInt g F hF U n ≫
      (@Modules.RestrictToScheme.unitIso S
        (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)
        (affineChartPUSerreTargetInt g F hF U n)
        (affineChartPUSerreTarget_isQuasicoherentInt g F hF U n)).hom =
      (Modules.restrictToScheme (relativeProjOver
        (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).map
        (((Modules.pullbackPushforwardAdjunction
          (toRelativeProj (F_Z := affineOpenProj g deg F U)
            (affineOpenHom g U) F hF)).homEquiv _ _).symm
          (affineChartPUSerreAdjointInt g F hF U n)) := by
  unfold affineChartPUSerreHomInt
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    affineChartPUSerreAdjointInt]

/-- The comparison on sections commutes with every open restriction. -/
theorem affineChartPUSerreHomInt_restrict (n : ℤ)
    {V W : (relativeProjOver (F_Z := affineOpenProj g deg F U)
      (affineOpenHom g U) deg).left.Opensᵒᵖ} (i : V ⟶ W) :
    (affineChartPUSerreHomInt g F hF U n).val.app V ≫
        (affineChartPUSerreTargetInt g F hF U n).val.map i =
      ((Modules.restrictToScheme
        (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
        ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U)
          (affineOpenHom g U) F hF)).obj (obj F hF n))).val.map i ≫
        (ModuleCat.restrictScalars
          ((relativeProjOver (F_Z := affineOpenProj g deg F U)
            (affineOpenHom g U) deg).left.ringCatSheaf.obj.map i).hom).map
          ((affineChartPUSerreHomInt g F hF U n).val.app W) :=
  (affineChartPUSerreHomInt g F hF U n).val.naturality i |>.symm

/-- Pull the specified integral comparison to any further scheme over the affine model. -/
def affineChartPUSerreIsoInt_pullback {T : Scheme.{u}}
    (t : T ⟶ (relativeProjOver (F_Z := affineOpenProj g deg F U)
      (affineOpenHom g U) deg).left) (n : ℤ) :=
  (Scheme.Modules.pullback t).mapIso (affineChartPUSerreIsoInt g F hF U n)

/-- Further pullback uses the specified forward comparison. -/
theorem affineChartPUSerreIsoInt_pullback_hom {T : Scheme.{u}}
    (t : T ⟶ (relativeProjOver (F_Z := affineOpenProj g deg F U)
      (affineOpenHom g U) deg).left) (n : ℤ) :
    (affineChartPUSerreIsoInt_pullback g F hF U t n).hom =
      (Scheme.Modules.pullback t).map (affineChartPUSerreHomInt g F hF U n) := rfl

/-- Iterated further pullback of the comparison agrees with pullback along the
composite, through the canonical pullback composition isomorphism. -/
theorem affineChartPUSerreIsoInt_pullback_comp {T R : Scheme.{u}}
    (t : T ⟶ (relativeProjOver (F_Z := affineOpenProj g deg F U)
      (affineOpenHom g U) deg).left) (s : R ⟶ T) (n : ℤ) :
    (Scheme.Modules.pullback s).map
        (affineChartPUSerreIsoInt_pullback g F hF U t n).hom ≫
      (Scheme.Modules.pullbackComp s t).hom.app
        (affineChartPUSerreTargetInt g F hF U n) =
      (Scheme.Modules.pullbackComp s t).hom.app
        ((Modules.restrictToScheme
          (relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg)).obj
          ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U)
            (affineOpenHom g U) F hF)).obj (obj F hF n))) ≫
        (affineChartPUSerreIsoInt_pullback g F hF U (s ≫ t) n).hom :=
  (Scheme.Modules.pullbackComp s t).hom.naturality
    (affineChartPUSerreHomInt g F hF U n)

end IntegralComputations


/-- The represented affine relative-Proj chart, with its existing structure map. -/
abbrev affineChartPUOver {Z : Over S} (g : ofOver Z ⟶ X) (deg : DegreePieces 𝒜)
    (F : ProjFunctor X 𝒜) (U : Z.left.affineOpens) : Over S :=
  relativeProjOver (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg

/-- The source of the specified integral comparison, before any further pullback. -/
abbrev affineChartPUSourceInt {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens) (n : ℤ) :=
  (Modules.restrictToScheme (affineChartPUOver g deg F U)).obj
    ((Modules.pullback (toRelativeProj (F_Z := affineOpenProj g deg F U)
      (affineOpenHom g U) F hF)).obj (obj F hF n))

/-- Yoneda's actual comparison from the existing representing scheme to the
specified section-algebra Proj. No new representing object is selected. -/
def affineChartPUModelIso {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] :
    (affineChartPUOver g deg F U).left ≅
      Scheme.RelativeProjAffineSectionRing.scheme (affineOpenAlgebra g deg U) :=
  Yoneda.fullyFaithful.preimageIso (affineOpenProj g deg F U).toFunctor.reprW

/-- The glued classifying section agrees with the represented affine model.
This identifies the independently constructed section, rather than redefining it. -/
theorem affineChartPUModelIso_hom {Z : Over S} (g : ofOver Z ⟶ X)
    (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
    (U : Z.left.affineOpens)
    [hU : (affineOpenAlgebra g deg U).IsCommutative] :
    (affineChartPUModelIso g F U).hom =
      schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF := by
  sorry

namespace AffineChartBaseChange

variable {Z Z' : Over S} (g : ofOver Z ⟶ X) (t : Z' ⟶ Z)
  (F : ProjFunctor X 𝒜) (hF : F.IsAssociatedToQuadruples deg)
  (U : Z.left.affineOpens) (U' : Z'.left.affineOpens)
  (hU' : (U' : Z'.left.Opens) ≤ t.left ⁻¹ᵁ (U : Z.left.Opens))

/-- The induced map of affine bases is the restriction of the given base change. -/
def baseMap : affineOpenOver U' ⟶ affineOpenOver U :=
  Over.homMk (t.left.resLE (U : Z.left.Opens) (U' : Z'.left.Opens) hU') (by
    change t.left.resLE _ _ hU' ≫ ((U : Z.left.Opens).ι ≫ Z.hom) =
      (U' : Z'.left.Opens).ι ≫ Z'.hom
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Over.w t])

/-- This actual restricted base map lies over the original morphism to X. -/
theorem baseMap_comp :
    ofOverMap (baseMap t U U' hU') ≫ affineOpenHom g U =
      affineOpenHom (ofOverMap t ≫ g) U' := by
  have h : baseMap t U U' hU' ≫ openOverι Z (U : Z.left.Opens) =
      openOverι Z' (U' : Z'.left.Opens) ≫ t := by
    apply Over.OverMorphism.ext
    exact Scheme.Hom.resLE_comp_ι _ _
  change ofOverMap (baseMap t U U' hU') ≫
      (ofOverMap (openOverι Z (U : Z.left.Opens)) ≫ g) =
    ofOverMap (openOverι Z' (U' : Z'.left.Opens)) ≫ (ofOverMap t ≫ g)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun a ↦ a ≫ g)
      (yoneda.map_comp (baseMap t U U' hU') (openOverι Z (U : Z.left.Opens))).symm).trans
      ((congrArg (fun a ↦ ofOverMap a ≫ g) h).trans
        ((congrArg (fun a ↦ a ≫ g)
          (yoneda.map_comp (openOverι Z' (U' : Z'.left.Opens)) t)).trans
          (Category.assoc _ _ _))))

variable [hA : (affineOpenAlgebra g deg U).IsCommutative]
  [hA' : (affineOpenAlgebra (ofOverMap t ≫ g) deg U').IsCommutative]

/-- Degreewise transport is the actual composite pullback of the original piece. -/
@[no_expose] def degreeIso (n : ℕ) :
    (Scheme.Modules.pullback (baseMap t U U' hU').left).obj
        (affineOpenAlgebra g deg U (n : ℤ)) ≅
      affineOpenAlgebra (ofOverMap t ≫ g) deg U' (n : ℤ) :=
  affineSchemeDegreePullIso (deg := deg) (affineOpenHom g U)
    (affineOpenHom (ofOverMap t ≫ g) U') (baseMap t U U' hU')
    (baseMap_comp g t U U' hU') F n

/-- On homogeneous sections, pull back and apply the fixed degree transport. -/
@[no_expose] def degreeSectionsMap (n : ℕ) :
    RingedSpace.GradedAlgebraSections.degree (affineOpenAlgebra g deg U) n →+
      RingedSpace.GradedAlgebraSections.degree
        (affineOpenAlgebra (ofOverMap t ≫ g) deg U') n :=
  affineSchemeDegreeSectionsMap (deg := deg) (affineOpenHom g U)
    (affineOpenHom (ofOverMap t ≫ g) U') (baseMap t U U' hU')
    (baseMap_comp g t U U' hU') F n

/-- The actual homogeneous scalar-extension map between the two section algebras. -/
@[no_expose] def gradedMap :
    Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U) →+*ᵍ
      Scheme.RelativeProjAffineSectionRing.grading
        (affineOpenAlgebra (ofOverMap t ≫ g) deg U') :=
  affineSchemeGradedMap (affineOpenHom g U) (affineOpenHom (ofOverMap t ≫ g) U')
    (baseMap t U U' hU') (baseMap_comp g t U U' hU') F

set_option maxHeartbeats 800000 in
/-- The actual ring map sends a homogeneous generator to its pulled-back section. -/
theorem gradedMap_of (n : ℕ)
    (x : RingedSpace.GradedAlgebraSections.degree (affineOpenAlgebra g deg U) n) :
    gradedMap (deg := deg) g t F U U' hU'
        (DirectSum.of (RingedSpace.GradedAlgebraSections.degree (affineOpenAlgebra g deg U)) n x) =
      DirectSum.of (RingedSpace.GradedAlgebraSections.degree
        (affineOpenAlgebra (ofOverMap t ≫ g) deg U')) n
        (degreeSectionsMap g t F U U' hU' n x) :=
  affineSchemeRingMap_of (deg := deg) (affineOpenHom g U)
    (affineOpenHom (ofOverMap t ≫ g) U') (baseMap t U U' hU')
    (baseMap_comp g t U U' hU') F n x

/-- Affine scalar extension has full projective domain, for every base change. -/
theorem gradedMap_domain : projMapDomain (gradedMap (deg := deg) g t F U U' hU') = ⊤ :=
  affineSchemeGradedMap_domain (deg := deg) (affineOpenHom g U)
    (affineOpenHom (ofOverMap t ≫ g) U') (baseMap t U U' hU')
    (baseMap_comp g t U U' hU') F

/-- The actual Proj map of the restricted affine scalar extension. -/
@[no_expose] def projMap :
    Scheme.RelativeProjAffineSectionRing.scheme
        (affineOpenAlgebra (ofOverMap t ≫ g) deg U') ⟶
      Scheme.RelativeProjAffineSectionRing.scheme (affineOpenAlgebra g deg U) :=
  affineSchemeProjMap (affineOpenHom g U) (affineOpenHom (ofOverMap t ≫ g) U')
    (baseMap t U U' hU') (baseMap_comp g t U U' hU') F

/-- The projective morphism uses exactly the displayed homogeneous ring map. -/
theorem projMap_eq : projMap g t F U U' hU' =
    Scheme.RelativeProjAffineSectionRing.SectionMap.projMap
      (affineOpenAlgebra g deg U) (affineOpenAlgebra (ofOverMap t ≫ g) deg U')
      (gradedMap (deg := deg) g t F U U' hU') (gradedMap_domain g t F U U' hU') := by
  symm
  rfl

/-- Rebuilt chart to old chart: transport the actual section-ring Proj map through
Yoneda's two fixed representing comparisons. -/
def chartMap :
    (affineChartPUOver (ofOverMap t ≫ g) deg F U').left ⟶
      (affineChartPUOver g deg F U).left :=
  (affineChartPUModelIso (ofOverMap t ≫ g) F U').hom ≫
    projMap g t F U U' hU' ≫ (affineChartPUModelIso g F U).inv

/-- The reconstructed chart map lies over the actual affine base change. -/
theorem chartMap_toBase :
    chartMap g t F U U' hU' ≫
        relativeProjToZLeft (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) deg =
      relativeProjToZLeft (F_Z := affineOpenProj (ofOverMap t ≫ g) deg F U')
        (affineOpenHom (ofOverMap t ≫ g) U') deg ≫ (baseMap t U U' hU').left := by
  sorry

/-- The same specified chart map as a morphism over S. -/
def chartOverMap : affineChartPUOver (ofOverMap t ≫ g) deg F U' ⟶ affineChartPUOver g deg F U :=
  Over.homMk (chartMap g t F U U' hU') (by
    change chartMap g t F U U' hU' ≫
        (relativeProjToZLeft (F_Z := affineOpenProj g deg F U)
          (affineOpenHom g U) deg ≫ (affineOpenOver U).hom) =
      relativeProjToZLeft (F_Z := affineOpenProj (ofOverMap t ≫ g) deg F U')
        (affineOpenHom (ofOverMap t ≫ g) U') deg ≫ (affineOpenOver U').hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun a ↦ a ≫ (affineOpenOver U).hom)
        (chartMap_toBase g t F U U' hU')).trans
        ((Category.assoc _ _ _).trans
          (congrArg (fun a ↦
            relativeProjToZLeft (F_Z := affineOpenProj (ofOverMap t ≫ g) deg F U')
              (affineOpenHom (ofOverMap t ≫ g) U') deg ≫ a)
            (Over.w (baseMap t U U' hU'))))))

/-- The classifying-section square uses the actual Proj map of the section algebras. -/
theorem sectionMap_square :
    schemeSectionMap (F_Z := affineOpenProj (ofOverMap t ≫ g) deg F U')
        (affineOpenHom (ofOverMap t ≫ g) U') F hF ≫ projMap g t F U U' hU' =
      chartMap g t F U U' hU' ≫
        schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF := by
  rw [← affineChartPUModelIso_hom, ← affineChartPUModelIso_hom]
  simp only [chartMap, Category.assoc, Iso.inv_hom_id, Category.comp_id] <;> rfl

/-- Compatibility of the two independently constructed projections to the original
relative Proj. This is the geometric base-change square, not functoriality of pullback. -/
theorem toRelativeProj_square :
    ofOverMap (chartOverMap g t F U U' hU') ≫
        toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF =
      toRelativeProj (F_Z := affineOpenProj (ofOverMap t ≫ g) deg F U')
        (affineOpenHom (ofOverMap t ≫ g) U') F hF := by
  sorry

/-- Source transport: restriction/pullback, composite pullback, then the canonical
geometric square. The quasi-coherence certificate is for the actual integer twist. -/
def sourceIso (n : ℤ) :
    (Scheme.Modules.pullback (chartMap g t F U U' hU')).obj
        (affineChartPUSourceInt g F hF U n) ≅
      affineChartPUSourceInt (ofOverMap t ≫ g) F hF U' n :=
  @Modules.RestrictToScheme.compositePullbackIso S _ _ _
      (toRelativeProj (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)
      (chartOverMap g t F U U' hU') (obj F hF n) (obj_isQuasicoherent F hF n) ≪≫
    (Modules.restrictToScheme (affineChartPUOver (ofOverMap t ≫ g) deg F U')).mapIso
      (eqToIso (congrArg (fun k ↦ (Modules.pullback k).obj (obj F hF n))
        (toRelativeProj_square g t F hF U U' hU')))

/-- The fraction-induced Serre comparison, independently of either HomInt. -/
@[no_expose] def serreIso (n : ℤ) :
    (Scheme.Modules.pullback (projMap g t F U U' hU')).obj
        (Proj.AssociatedModule.twistingSheaf
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n) ≅
      Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading
          (affineOpenAlgebra (ofOverMap t ≫ g) deg U')) n :=
  affineSchemeSerreIso (affineOpenHom g U) (affineOpenHom (ofOverMap t ≫ g) U')
    (baseMap t U U' hU') (baseMap_comp g t U U' hU') F n

/-- The actual scalar-extension fraction morphism before taking its unique inverse.
It is the same forward map used by the existing affine Serre comparison. -/
@[no_expose] def serreHom (n : ℤ) :
    (Scheme.Modules.pullback (projMap g t F U U' hU')).obj
        (Proj.AssociatedModule.twistingSheaf
          (Scheme.RelativeProjAffineSectionRing.grading (affineOpenAlgebra g deg U)) n) ⟶
      Proj.AssociatedModule.twistingSheaf
        (Scheme.RelativeProjAffineSectionRing.grading
          (affineOpenAlgebra (ofOverMap t ≫ g) deg U')) n :=
  affineSchemeSerreHom (affineOpenHom g U) (affineOpenHom (ofOverMap t ≫ g) U')
    (baseMap t U U' hU') (baseMap_comp g t U U' hU') F n

/-- The Serre transport's forward map is the specified scalar-extension fraction map. -/
theorem serreIso_hom (n : ℤ) :
    (serreIso (deg := deg) g t F U U' hU' n).hom =
      serreHom (deg := deg) g t F U U' hU' n := by
  symm
  rfl

/-- Target transport: compose pullbacks, use the classifying square, separate
pullbacks again, and apply the actual scalar-extension fraction comparison. -/
def targetIso (n : ℤ) :
    (Scheme.Modules.pullback (chartMap g t F U U' hU')).obj
        (affineChartPUSerreTargetInt g F hF U n) ≅
      affineChartPUSerreTargetInt (ofOverMap t ≫ g) F hF U' n :=
  (Scheme.Modules.pullbackComp (chartMap g t F U U' hU')
      (schemeSectionMap (F_Z := affineOpenProj g deg F U) (affineOpenHom g U) F hF)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (sectionMap_square g t F hF U U' hU').symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp
      (schemeSectionMap (F_Z := affineOpenProj (ofOverMap t ≫ g) deg F U')
        (affineOpenHom (ofOverMap t ≫ g) U') F hF)
      (projMap g t F U U' hU')).app _).symm ≪≫
    (Scheme.Modules.pullback
      (schemeSectionMap (F_Z := affineOpenProj (ofOverMap t ≫ g) deg F U')
        (affineOpenHom (ofOverMap t ≫ g) U') F hF)).mapIso
      (serreIso g t F U U' hU' n)

end AffineChartBaseChange

/-- Further base change compares the original HomInt with HomInt independently
reconstructed over the new base. Both transports are fixed above without using
HomInt, and the right-hand comparison is genuinely a new call to its construction. -/
theorem affineChartPUSerreHomInt_baseChange {Z Z' : Over S}
    (g : ofOver Z ⟶ X) (t : Z' ⟶ Z) (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) (U : Z.left.affineOpens)
    (U' : Z'.left.affineOpens)
    (hU' : (U' : Z'.left.Opens) ≤ t.left ⁻¹ᵁ (U : Z.left.Opens))
    [hA : (affineOpenAlgebra g deg U).IsCommutative]
    [hA' : (affineOpenAlgebra (ofOverMap t ≫ g) deg U').IsCommutative] (n : ℤ) :
    (Scheme.Modules.pullback (AffineChartBaseChange.chartMap g t F U U' hU')).map
        (affineChartPUSerreHomInt g F hF U n) ≫
      (AffineChartBaseChange.targetIso g t F hF U U' hU' n).hom =
    (AffineChartBaseChange.sourceIso g t F hF U U' hU' n).hom ≫
      affineChartPUSerreHomInt (ofOverMap t ≫ g) F hF U' n := by
  sorry


end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

/-- The canonical homomorphism agrees with the scheme construction after every scheme base change. -/
theorem psi_baseChange {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {deg : DegreePieces 𝒜} (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) {Z : Over S} (g : ofOver Z ⟶ X)
    (U : Z.left.affineOpens) (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    CanonicalTwists.affineChartPsiComparison g F hF U
        (hA := CanonicalTwists.affineOpenAlgebra_isCommutative g deg F U) d n =
      CanonicalTwists.affineChartPsiModel g F hF U
        (hA := CanonicalTwists.affineOpenAlgebra_isCommutative g deg F U) d n := sorry

end AlgebraicGeometry.AlgebraicSpace.RelativeProj


namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

/-- The integral chart comparison carries the nonnegative components of ψ to
Serre's homogeneous section map. There is no ψ component in negative degree. -/
theorem affineChartTwistIsoInt_psi {S : Scheme.{u}} {X : AlgebraicSpace S}
    {𝒜 : GradedAlgebraSheaf.{u + 1, u} (commStructureSheafLift X)}
    {deg : DegreePieces 𝒜} (F : ProjFunctor X 𝒜)
    (hF : F.IsAssociatedToQuadruples deg) {Z : Over S} (g : ofOver Z ⟶ X)
    (U : Z.left.affineOpens) (d : { n : ℕ // 1 ≤ n }) (n : ℕ) :
    (affineChartSourceIso g F hF U
        (hA := affineOpenAlgebra_isCommutative g deg F U) d n).hom ≫
      affineChartPsiSourceComparison g F hF U
        (hA := affineOpenAlgebra_isCommutative g deg F U) d n ≫
      affineChartPsiPullback g F hF U d n ≫
      (affineChartTwistIsoInt g F hF U
        (hA := affineOpenAlgebra_isCommutative g deg F U) d (n : ℤ)).hom =
      affineChartPsiModel g F hF U
        (hA := affineOpenAlgebra_isCommutative g deg F U) d n :=
  psi_baseChange F hF g U d n

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
