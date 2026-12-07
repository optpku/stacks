module

public import Mathlib.Algebra.Category.Ring.Colimits
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Cofiltered
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Sections
public import ReasLib.RingTheory.RingHom.IndEtale.Colimit
public import ReasLib.RingTheory.Henselian.Henselization.Presentation.PointedEtale

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} [IsAffine S] {s : S}
variable {Rh : Type u} [CommRing Rh]
variable [Algebra (Localization.AtPrime (affineBasePoint S s).asIdeal) Rh]
variable [IsHenselizationOf (Localization.AtPrime (affineBasePoint S s).asIdeal) Rh]

/-- The scheme stage map in the canonical global-section coordinates. It is
built from henselian lifting and prime localization, without a supplied cocone. -/
def affineStage (U : Elementary S s) [IsAffine U.obj.toEtale.left] :
    Γ(U.obj.toEtale.left, ⊤) →+* Rh :=
  (IsHenselizationOf.PointedEtale.Presentation.sourceMap
    (p := (affineBasePoint S s).asIdeal) (Rh := Rh)
    IsHenselizationOf.PointedEtale.presentation (affinePrimePointedObject U)).hom.toRingHom

/-! The canonical affine localization-to-stalk transport. -/

noncomputable abbrev affineLocalizationAlgebra
    (S : Scheme.{u}) [IsAffine S] (s : S) (Rh : Type u)
    [CommRing Rh] [Algebra (S.presheaf.stalk s) Rh] :
    Algebra (Localization.AtPrime (affineBasePoint S s).asIdeal) Rh :=
  ((algebraMap (S.presheaf.stalk s) Rh).comp
    (affineLocalizationToStalk S s).hom).toAlgebra

theorem affineLocalization_isHenselization
    (S : Scheme.{u}) [IsAffine S] (s : S) (Rh : Type u)
    [CommRing Rh] [Algebra (S.presheaf.stalk s) Rh]
    [IsHenselizationOf (S.presheaf.stalk s) Rh] :
    letI := affineLocalizationAlgebra S s Rh
    IsHenselizationOf (Localization.AtPrime (affineBasePoint S s).asIdeal) Rh := by
  letI := affineLocalizationAlgebra S s Rh
  let e : Localization.AtPrime (affineBasePoint S s).asIdeal ≃+* S.presheaf.stalk s :=
    (affineLocalizationStalkIso S s).commRingCatIsoToRingEquiv
  apply IsHenselizationOf.of_baseRingEquiv (S := Rh) e
  rfl

include S s Rh in
noncomputable def affineStageFromStalk
    (U : Elementary S s) [IsAffine U.obj.toEtale.left]
    [Algebra (S.presheaf.stalk s) Rh]
    [IsHenselizationOf (S.presheaf.stalk s) Rh] :
    Γ(U.obj.toEtale.left, ⊤) →+* Rh := by
  letI := affineLocalizationAlgebra S s Rh
  letI := affineLocalization_isHenselization S s Rh
  exact affineStage (S := S) (s := s) (Rh := Rh) U

/-- The constructed scheme stages commute with actual pullbacks. -/
theorem affineStage_naturality {U V : Elementary S s}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V)
    (a : Γ(V.obj.toEtale.left, ⊤)) :
    affineStage (Rh := Rh) U ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) = affineStage (Rh := Rh) V a := by
  have h := IsHenselizationOf.PointedEtale.Presentation.sourceMap_naturality
    (p := (affineBasePoint S s).asIdeal) (Rh := Rh)
    IsHenselizationOf.PointedEtale.presentation (affinePrimePointedMap f)
  exact congrArg (fun g => g.hom a) h

/-- Structural sections map to the prescribed base-localization algebra map. -/
theorem affineStage_structure (U : Elementary S s) [IsAffine U.obj.toEtale.left]
    (r : Γ(S, ⊤)) :
    affineStage (Rh := Rh) U (U.obj.toEtale.hom.appTop r) =
      algebraMap (Localization.AtPrime (affineBasePoint S s).asIdeal) Rh
        (algebraMap Γ(S, ⊤) (Localization.AtPrime (affineBasePoint S s).asIdeal) r) :=
  IsHenselizationOf.PointedEtale.Presentation.sourceMap_commutes
    IsHenselizationOf.PointedEtale.presentation (affinePrimePointedObject U) r

/-- The scheme stage has the prescribed residue point in canonical coordinates. -/
theorem affineStage_residue (U : Elementary S s) [IsAffine U.obj.toEtale.left]
    (a : Γ(U.obj.toEtale.left, ⊤)) :
    IsLocalRing.residue Rh (affineStage (Rh := Rh) U a) =
      IsHenselizationOf.residueFieldEquiv
        (R := Localization.AtPrime (affineBasePoint S s).asIdeal) (S := Rh)
        ((affineResidueIso S s).hom (residuePoint U a)) :=
  IsHenselizationOf.PointedEtale.IsLift.residue_eq
    (IsHenselizationOf.PointedEtale.liftOfHenselization
      (p := (affineBasePoint S s).asIdeal) (Rh := Rh) (affinePrimePointedObject U)).spec a

/-! ### Stages over actual affine open neighbourhoods -/

/-- A stage over an affine open of an arbitrary ambient scheme. Only the
chosen open, and the elementary neighbourhood, are required to be affine. -/
def affineOpenStage {X : Scheme.{u}} {x : X} (O : X.affineOpens) (hx : x ∈ O.1)
    (T : Type u) [CommRing T]
    [Algebra (Localization.AtPrime (affineBasePoint O.1.toScheme ⟨x, hx⟩).asIdeal) T]
    [IsHenselizationOf
      (Localization.AtPrime (affineBasePoint O.1.toScheme ⟨x, hx⟩).asIdeal) T]
    (U : Elementary O.1.toScheme ⟨x, hx⟩) [IsAffine U.obj.toEtale.left] :
    Γ(U.obj.toEtale.left, ⊤) →+* T :=
  affineStage (Rh := T) U

/-- These stages commute with shrinking the elementary neighbourhood and
with coordinate isomorphisms over the fixed actual affine open base. -/
theorem affineOpenStage_naturality {X : Scheme.{u}} {x : X}
    (O : X.affineOpens) (hx : x ∈ O.1) (T : Type u) [CommRing T]
    [Algebra (Localization.AtPrime (affineBasePoint O.1.toScheme ⟨x, hx⟩).asIdeal) T]
    [IsHenselizationOf
      (Localization.AtPrime (affineBasePoint O.1.toScheme ⟨x, hx⟩).asIdeal) T]
    {U V : Elementary O.1.toScheme ⟨x, hx⟩}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V)
    (a : Γ(V.obj.toEtale.left, ⊤)) :
    affineOpenStage O hx T U ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) =
      affineOpenStage O hx T V a :=
  affineStage_naturality f a

/-- Stage compatibility for a transition whose source is over a smaller affine
base. Here `j` can be an actual open inclusion or a coordinate isomorphism;
the square `w` fixes its relation to the elementary neighbourhoods. Both
stages use the coefficients of the larger open, via the actual composite. -/
theorem affineOpenStage_acrossBase {X : Scheme.{u}} {x : X}
    (O P : X.affineOpens) (hx : x ∈ O.1) (hxP : x ∈ P.1)
    (j : P.1.toScheme ⟶ O.1.toScheme) [IsOpenImmersion j]
    (h : j ⟨x, hxP⟩ = ⟨x, hx⟩)
    (T : Type u) [CommRing T]
    [Algebra (Localization.AtPrime (affineBasePoint O.1.toScheme ⟨x, hx⟩).asIdeal) T]
    [IsHenselizationOf
      (Localization.AtPrime (affineBasePoint O.1.toScheme ⟨x, hx⟩).asIdeal) T]
    (U : Elementary P.1.toScheme ⟨x, hxP⟩)
    (V : Elementary O.1.toScheme ⟨x, hx⟩)
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left]
    (f : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (w : f ≫ V.obj.toEtale.hom = U.obj.toEtale.hom ≫ j)
    (hp : f U.obj.point = V.obj.point) (a : Γ(V.obj.toEtale.left, ⊤)) :
    affineOpenStage O hx T (alongOpenImmersion j h U) (f.appTop a) =
      affineOpenStage O hx T V a :=
  affineStage_naturality (alongOpenImmersionTransition j h U V f w hp) a

/-- The same stage from a henselization of the actual open-subscheme stalk.
The scalar transport uses the fixed affine localization comparison. -/
def affineOpenStageFromStalk {X : Scheme.{u}} {x : X}
    (O : X.affineOpens) (hx : x ∈ O.1) (T : Type u) [CommRing T]
    [Algebra (O.1.toScheme.presheaf.stalk ⟨x, hx⟩) T]
    [IsHenselizationOf (O.1.toScheme.presheaf.stalk ⟨x, hx⟩) T]
    (U : Elementary O.1.toScheme ⟨x, hx⟩) [IsAffine U.obj.toEtale.left] :
    Γ(U.obj.toEtale.left, ⊤) →+* T :=
  affineStageFromStalk (Rh := T) U

/-! ### A stage family with one ambient henselian target

All pointed affine open charts are retained as indices. The target is an
algebra over the ambient stalk, so changing the chart does not change its
scalar data. Henselian root lifting constructs each map directly; no colimit
isomorphism or externally supplied cocone is used.
-/

section AmbientStages

variable {X : Scheme.{u}} {x : X} {T : Type u} [CommRing T]
variable [Algebra (X.presheaf.stalk x) T]
variable [IsHenselizationOf (X.presheaf.stalk x) T]

/-- The actual residue map of the prescribed ambient stalk algebra. -/
abbrev ambientTargetResidue : X.residueField x →+* IsLocalRing.ResidueField T :=
  IsLocalRing.ResidueField.map (algebraMap (X.presheaf.stalk x) T)

/-- Chart scalars on the common target, induced by the actual chart germ. -/
abbrev chartTargetAlgebra (B : Elementary X x) [IsOpenImmersion B.obj.toEtale.hom] :
    Algebra Γ(B.obj.toEtale.left, ⊤) T :=
  ((algebraMap (X.presheaf.stalk x) T).comp (chartGerm B).hom).toAlgebra

/-- The residue point to be lifted, with scalars fixed by the ambient germ. -/
def chartStageResidue (B : Elementary X x) [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) :
    letI := chartTargetAlgebra (T := T) B
    letI := sectionsAlgebra U
    Γ(U.obj.toEtale.left, ⊤) →ₐ[Γ(B.obj.toEtale.left, ⊤)] IsLocalRing.ResidueField T := by
  letI := chartTargetAlgebra (T := T) B
  letI := sectionsAlgebra U
  refine
    { toRingHom := (ambientTargetResidue (X := X) (x := x) (T := T)).comp
        ((residueIso B).inv.hom.comp (residuePoint U).hom)
      commutes' := ?_ }
  intro r
  change ambientTargetResidue (X := X) (x := x) (T := T)
      ((residueIso B).inv (residuePoint U (U.obj.toEtale.hom.appTop r))) =
    IsLocalRing.residue T (algebraMap (X.presheaf.stalk x) T (chartGerm B r))
  have hU : residuePoint U (U.obj.toEtale.hom.appTop r) =
      B.obj.toEtale.left.Γevaluation B.obj.point r :=
    congrArg (fun g => g r) (residuePoint_structure U)
  rw [hU]
  have h := congrArg (fun g => g r) (chartGerm_residue B)
  change X.residue x (chartGerm B r) = residuePoint B r at h
  change ambientTargetResidue (X := X) (x := x) (T := T) (residuePoint B r) =
    ambientTargetResidue (X := X) (x := x) (T := T) (X.residue x (chartGerm B r))
  exact congrArg (ambientTargetResidue (X := X) (x := x) (T := T)) h.symm

/-- A stage over an affine open chart of an arbitrary scheme, in the fixed
henselization of the ambient stalk. Only proved henselian root lifting is used. -/
def chartStage (B : Elementary X x) [IsAffine B.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left] :
    Γ(U.obj.toEtale.left, ⊤) →+* T := by
  letI := chartTargetAlgebra (T := T) B
  letI := sectionsAlgebra U
  letI := affineSections_etale U
  exact (IsHenselizationOf.LiftConstruction.etaleLift (chartStageResidue (T := T) B U)).toRingHom

/-- Every stage extends the actual chart germ into the common target. -/
theorem chartStage_structure (B : Elementary X x) [IsAffine B.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left]
    (r : Γ(B.obj.toEtale.left, ⊤)) :
    chartStage (T := T) B U (U.obj.toEtale.hom.appTop r) =
      algebraMap (X.presheaf.stalk x) T (chartGerm B r) := by
  letI := chartTargetAlgebra (T := T) B
  letI := sectionsAlgebra U
  letI := affineSections_etale U
  exact (IsHenselizationOf.LiftConstruction.etaleLift (chartStageResidue (T := T) B U)).commutes r

/-- Every stage induces the actual ambient residue point. -/
theorem chartStage_residue (B : Elementary X x) [IsAffine B.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left]
    (a : Γ(U.obj.toEtale.left, ⊤)) :
    IsLocalRing.residue T (chartStage (T := T) B U a) =
      ambientTargetResidue (X := X) (x := x) (T := T)
        (residuePoint (alongOpenImmersion B.obj.toEtale.hom B.obj.map_point U) a) := by
  letI := chartTargetAlgebra (T := T) B
  letI := sectionsAlgebra U
  letI := affineSections_etale U
  calc
    _ = IsLocalRing.residue T
        ((IsHenselizationOf.LiftConstruction.etaleLift (chartStageResidue (T := T) B U)) a) := by
      simp only [chartStage, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    _ = chartStageResidue (T := T) B U a :=
      IsHenselizationOf.LiftConstruction.etaleLift_residue (chartStageResidue (T := T) B U) a
    _ = _ := by
      rw [chartResiduePoint]
      rfl

/-- Germ and residue compatibility characterize the stage uniquely. This is
the independence interface for the proved choices internal to root lifting. -/
theorem chartStage_unique (B : Elementary X x) [IsAffine B.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left]
    (g : Γ(U.obj.toEtale.left, ⊤) →+* T)
    (hg : ∀ r, g (U.obj.toEtale.hom.appTop r) =
      algebraMap (X.presheaf.stalk x) T (chartGerm B r))
    (hres : ∀ a, IsLocalRing.residue T (g a) =
      ambientTargetResidue (X := X) (x := x) (T := T)
        (residuePoint (alongOpenImmersion B.obj.toEtale.hom B.obj.map_point U) a)) :
    g = chartStage (T := T) B U := by
  letI := chartTargetAlgebra (T := T) B
  letI := sectionsAlgebra U
  letI := affineSections_etale U
  let g' : Γ(U.obj.toEtale.left, ⊤) →ₐ[Γ(B.obj.toEtale.left, ⊤)] T :=
    { toRingHom := g, commutes' := hg }
  have he := IsHenselizationOf.LiftConstruction.etale_hom_ext g'
    (IsHenselizationOf.LiftConstruction.etaleLift (chartStageResidue (T := T) B U))
    (fun a => (hres a).trans (chartStage_residue B U a).symm)
  exact congrArg AlgHom.toRingHom he

/-- Actual affine opens give stages with no global affineness assumption and
no choice of affine coordinates or of an entire cocone. -/
abbrev ambientAffineOpenStage (O : X.affineOpens) (hx : x ∈ O.1)
    (U : Elementary O.1.toScheme ⟨x, hx⟩) [IsAffine U.obj.toEtale.left] :
    Γ(U.obj.toEtale.left, ⊤) →+* T :=
  chartStage (T := T) (affineOpenChart O hx) U

/-- Stages constructed separately over different affine charts agree along
an actual pointed square. This includes affine shrinking and coordinate
isomorphisms; both sides retain their own chart construction. -/
theorem chartStage_acrossBase {B C : Elementary X x}
    [IsAffine B.obj.toEtale.left] [IsAffine C.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom] [IsOpenImmersion C.obj.toEtale.hom]
    (f : B ⟶ C)
    (U : Elementary B.obj.toEtale.left B.obj.point)
    (V : Elementary C.obj.toEtale.left C.obj.point)
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left]
    (g : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (w : g ≫ V.obj.toEtale.hom =
      U.obj.toEtale.hom ≫ (EtaleNeighborhood.Hom.toEtaleHom f.hom).left)
    (hp : g U.obj.point = V.obj.point) (a : Γ(V.obj.toEtale.left, ⊤)) :
    chartStage (T := T) B U (g.appTop a) = chartStage (T := T) C V a := by
  have he : (chartStage (T := T) B U).comp g.appTop.hom = chartStage (T := T) C V := by
    apply chartStage_unique
    · intro r
      change chartStage (T := T) B U (g.appTop (V.obj.toEtale.hom.appTop r)) = _
      have hw := congrArg (fun k : U.obj.toEtale.left ⟶ C.obj.toEtale.left => k.appTop r) w
      change g.appTop (V.obj.toEtale.hom.appTop r) =
        U.obj.toEtale.hom.appTop ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop r) at hw
      rw [hw, chartStage_structure]
      exact congrArg (algebraMap (X.presheaf.stalk x) T)
        (congrArg (fun k => k r) (chartGerm_naturality f))
    · intro b
      change IsLocalRing.residue T (chartStage (T := T) B U (g.appTop b)) = _
      rw [chartStage_residue]
      exact congrArg (fun k => ambientTargetResidue (X := X) (x := x) (T := T) (k b))
        (residuePoint_naturality (chartNeighborhoodTransition f U V g w hp))
  exact RingHom.congr_fun he a

/-- Naturality over a fixed chart is the same actual pullback rule. -/
theorem chartStage_naturality (B : Elementary X x) [IsAffine B.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom]
    {U V : Elementary B.obj.toEtale.left B.obj.point}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V)
    (a : Γ(V.obj.toEtale.left, ⊤)) :
    chartStage (T := T) B U ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) =
      chartStage (T := T) B V a :=
  chartStage_acrossBase (𝟙 B) U V (EtaleNeighborhood.Hom.toEtaleHom f.hom).left
    (by
      change (EtaleNeighborhood.Hom.toEtaleHom f.hom).left ≫ V.obj.toEtale.hom =
        U.obj.toEtale.hom ≫ 𝟙 B.obj.toEtale.left
      exact (EtaleNeighborhood.Hom.toEtaleHom f.hom).w.trans
        (Category.comp_id U.obj.toEtale.hom).symm)
    (EtaleNeighborhood.Hom.map_point f.hom) a

/-- Affine shrinking compares the independently constructed stages over the
two actual opens, with the same ambient target and scalar structure. -/
theorem ambientAffineOpenStage_shrink (O P : X.affineOpens) (e : P.1 ≤ O.1)
    (hx : x ∈ P.1)
    (U : Elementary P.1.toScheme ⟨x, hx⟩)
    (V : Elementary O.1.toScheme ⟨x, e hx⟩)
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left]
    (g : U.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (w : g ≫ V.obj.toEtale.hom = U.obj.toEtale.hom ≫ X.homOfLE e)
    (hp : g U.obj.point = V.obj.point) (a : Γ(V.obj.toEtale.left, ⊤)) :
    ambientAffineOpenStage (T := T) P hx U (g.appTop a) =
      ambientAffineOpenStage (T := T) O (e hx) V a :=
  chartStage_acrossBase (affineOpenChartRestriction O P e hx) U V g w hp a

/-- Ambient structural sections map to their prescribed germs. -/
theorem chartStage_ambientStructure (B : Elementary X x) [IsAffine B.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left]
    (r : Γ(X, ⊤)) :
    chartStage (T := T) B U
      (U.obj.toEtale.hom.appTop (B.obj.toEtale.hom.appTop r)) =
      algebraMap (X.presheaf.stalk x) T (X.presheaf.germ ⊤ x trivial r) := by
  rw [chartStage_structure]
  exact congrArg (algebraMap (X.presheaf.stalk x) T)
    (congrArg (fun k => k r) (chartGerm_structure B))

/-- Restricting a stage to an actual affine open in its source computes by
pullback along the specified inclusion. The same rule covers coordinates
replaced by an isomorphism, via `restrictSourceMap`. -/
theorem chartStage_sourceShrink (B : Elementary X x) [IsAffine B.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left]
    (O : U.obj.toEtale.left.affineOpens) (hu : U.obj.point ∈ O.1)
    (a : Γ(U.obj.toEtale.left, ⊤)) :
    chartStage (T := T) B (affineSourceShrink U O hu) (O.1.ι.appTop a) =
      chartStage (T := T) B U a :=
  chartStage_naturality B (restrictSourceMap U O.1.ι ⟨U.obj.point, hu⟩ rfl) a

/-- Representatives with equal pullback on a common refinement have the same
image in the ambient target. Thus chart indices and section representatives
can be changed without selecting an affine representative in the definition. -/
theorem chartStage_eq_of_commonRefinement {B C D : Elementary X x}
    [IsAffine B.obj.toEtale.left] [IsAffine C.obj.toEtale.left] [IsAffine D.obj.toEtale.left]
    [IsOpenImmersion B.obj.toEtale.hom] [IsOpenImmersion C.obj.toEtale.hom]
    [IsOpenImmersion D.obj.toEtale.hom]
    (i : D ⟶ B) (j : D ⟶ C)
    (U : Elementary B.obj.toEtale.left B.obj.point)
    (V : Elementary C.obj.toEtale.left C.obj.point)
    (W : Elementary D.obj.toEtale.left D.obj.point)
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] [IsAffine W.obj.toEtale.left]
    (f : W.obj.toEtale.left ⟶ U.obj.toEtale.left)
    (g : W.obj.toEtale.left ⟶ V.obj.toEtale.left)
    (wf : f ≫ U.obj.toEtale.hom =
      W.obj.toEtale.hom ≫ (EtaleNeighborhood.Hom.toEtaleHom i.hom).left)
    (wg : g ≫ V.obj.toEtale.hom =
      W.obj.toEtale.hom ≫ (EtaleNeighborhood.Hom.toEtaleHom j.hom).left)
    (hf : f W.obj.point = U.obj.point) (hg : g W.obj.point = V.obj.point)
    (a : Γ(U.obj.toEtale.left, ⊤)) (b : Γ(V.obj.toEtale.left, ⊤))
    (hab : f.appTop a = g.appTop b) :
    chartStage (T := T) B U a = chartStage (T := T) C V b := by
  rw [← chartStage_acrossBase i W U f wf hf a,
    ← chartStage_acrossBase j W V g wg hg b, hab]

end AmbientStages

/-! ### `S.Opens` wrappers

These names expose the same constructions for callers that carry an arbitrary
open `W : S.Opens` with an `IsAffine W` instance, in addition to the
`affineOpens` chart interface above.
-/

namespace AffineOpen

variable {S : Scheme.{u}} {s : S} (W : S.Opens) [IsAffine W] (hs : s ∈ W)
variable {Rh : Type u} [CommRing Rh]

/-- The coordinate algebra over the ambient stalk, transported through the
fixed localization-to-stalk comparison. -/
abbrev localizationAlgebra [Algebra (S.presheaf.stalk s) Rh] :
    Algebra (Localization.AtPrime (affineBasePoint W (point W hs)).asIdeal) Rh :=
  ((algebraMap (S.presheaf.stalk s) Rh).comp
    (localizationToStalk W hs).hom).toAlgebra

/-- The stage over an actual affine open of an arbitrary ambient scheme. -/
def stage
    [Algebra (Localization.AtPrime (affineBasePoint W (point W hs)).asIdeal) Rh]
    [IsHenselizationOf (Localization.AtPrime (affineBasePoint W (point W hs)).asIdeal) Rh]
    (U : Elementary W (point W hs)) [IsAffine U.obj.toEtale.left] :
    Γ(U.obj.toEtale.left, ⊤) →+* Rh := affineStage U

/-- Stages commute with actual transitions within the chosen base open. -/
theorem stage_naturality
    [Algebra (Localization.AtPrime (affineBasePoint W (point W hs)).asIdeal) Rh]
    [IsHenselizationOf (Localization.AtPrime (affineBasePoint W (point W hs)).asIdeal) Rh]
    {U V : Elementary W (point W hs)}
    [IsAffine U.obj.toEtale.left] [IsAffine V.obj.toEtale.left] (f : U ⟶ V)
    (a : Γ(V.obj.toEtale.left, ⊤)) :
    stage W hs (Rh := Rh) U ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) =
      stage W hs (Rh := Rh) V a := affineStage_naturality f a

/-- Stalk-based stages when the stalk algebra is supplied on the actual open
subscheme. The ambient scheme need not be affine. -/
def stageFromOpenStalk [Algebra (W.toScheme.presheaf.stalk (point W hs)) Rh]
    [IsHenselizationOf (W.toScheme.presheaf.stalk (point W hs)) Rh]
    (U : Elementary W (point W hs)) [IsAffine U.obj.toEtale.left] :
    Γ(U.obj.toEtale.left, ⊤) →+* Rh := affineStageFromStalk U

end AffineOpen

/-! ### The algebra diagram of affine refinements -/

section AffineRefinementComparison

variable {S : Scheme.{u}} {s : S}

/-- The affine refinement obtained from the specified pointed algebra by
taking its spectrum over the actual affine base open. -/
noncomputable def affineRefinementFromPointed (B : AffineRefinementBase S s)
    (A : IsHenselizationOf.PointedEtale.category
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal) : AffineRefinement B := by
  refine ⟨affineOpenNeighborhood B.1 B.2 (primePointedSpec A), ?_, ?_⟩
  · infer_instance
  · intro x
    exact (primePointedSpecHom A x).property

/-- The reverse comparison uses the actual contravariant spectrum arrow. -/
noncomputable def affineRefinementFromPointedMap (B : AffineRefinementBase S s)
    {A C : IsHenselizationOf.PointedEtale.category
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal} (f : A ⟶ C) :
    affineRefinementFromPointed B C ⟶ affineRefinementFromPointed B A :=
  ObjectProperty.homMk (alongOpenImmersionMap B.1.1.ι rfl
    (primePointedSpecNeighborhoodMap f))

/-- An ambient refinement transition is also a transition over its fixed
actual affine base open. The factorization is determined by the open immersion. -/
noncomputable def affineRefinementOverBaseMap (B : AffineRefinementBase S s)
    {U V : AffineRefinement B} (f : U ⟶ V) :
    affineRefinementOverBase B U ⟶ affineRefinementOverBase B V := by
  refine ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk (EtaleNeighborhood.Hom.toEtaleHom f.hom.hom).left ?_) ?_)
  · change (EtaleNeighborhood.Hom.toEtaleHom f.hom.hom).left ≫
      affineRefinementToBase B V = affineRefinementToBase B U
    apply (cancel_mono B.1.1.ι).1
    rw [Category.assoc, affineRefinementToBase_fac, affineRefinementToBase_fac]
    exact (EtaleNeighborhood.Hom.toEtaleHom f.hom.hom).w
  · exact EtaleNeighborhood.Hom.map_point f.hom.hom

/-- The same affine-refinement index used by the cofinal sections functor,
now expressed in the canonical pointed-etale algebra category. -/
noncomputable def affineRefinementPointedIndex (B : AffineRefinementBase S s) :
    (AffineRefinement B)ᵒᵖ ⥤
      IsHenselizationOf.PointedEtale.category
        (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal where
  obj U := affinePrimePointedObject (affineRefinementOverBase B U.unop)
  map f := affinePrimePointedMap (affineRefinementOverBaseMap B f.unop)
  map_id U := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    change (𝟙 U.unop.obj.obj.toEtale.left :
      U.unop.obj.obj.toEtale.left ⟶ U.unop.obj.obj.toEtale.left).appTop a = a
    simp
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro a
    change ((EtaleNeighborhood.Hom.toEtaleHom g.unop.hom.hom).left ≫
      (EtaleNeighborhood.Hom.toEtaleHom f.unop.hom.hom).left).appTop a =
      (EtaleNeighborhood.Hom.toEtaleHom g.unop.hom.hom).left.appTop
        ((EtaleNeighborhood.Hom.toEtaleHom f.unop.hom.hom).left.appTop a)
    simp

/-- The pointed index acts on elements by the actual scheme pullback. -/
theorem affineRefinementPointedIndex_map_apply (B : AffineRefinementBase S s)
    {U V : (AffineRefinement B)ᵒᵖ} (f : U ⟶ V)
    (a : Γ(U.unop.obj.obj.toEtale.left, ⊤)) :
    ((affineRefinementPointedIndex B).map f).hom.left.hom a =
      (EtaleNeighborhood.Hom.toEtaleHom f.unop.hom.hom).left.appTop a := rfl

/-- The specified spectrum refinement, viewed over its base open, compares
with its original spectrum neighbourhood by the identity scheme map. -/
def affineRefinementFromPointedOverBaseMap (B : AffineRefinementBase S s)
    (A : IsHenselizationOf.PointedEtale.category
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal) :
    affineRefinementOverBase B (affineRefinementFromPointed B A) ⟶ primePointedSpec A := by
  refine ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk (𝟙 (Spec (CommRingCat.of A.obj.left))) ?_) rfl)
  change 𝟙 _ ≫ primePointedSpecHom A =
    affineRefinementToBase B (affineRefinementFromPointed B A)
  rw [Category.id_comp]
  apply (cancel_mono B.1.1.ι).1
  rw [affineRefinementToBase_fac]
  rfl

/-- The canonical arrow from a pointed algebra to the sections of its actual spectrum refinement. -/
def affineRefinementPointedUnit (B : AffineRefinementBase S s)
    (A : IsHenselizationOf.PointedEtale.category
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal) :
    A ⟶ (affineRefinementPointedIndex B).obj
      (Opposite.op (affineRefinementFromPointed B A)) :=
  primePointedSpecSectionsMap A ≫
    affinePrimePointedMap (affineRefinementFromPointedOverBaseMap B A)

@[simp]
theorem affineRefinementPointedUnit_apply (B : AffineRefinementBase S s)
    (A : IsHenselizationOf.PointedEtale.category
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal) (a : A.obj.left) :
    (affineRefinementPointedUnit B A).hom.left.hom a =
      (Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv a := by
  change (𝟙 (Spec (CommRingCat.of A.obj.left)) :
    Spec (CommRingCat.of A.obj.left) ⟶ Spec (CommRingCat.of A.obj.left)).appTop
    ((Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv a) = _
  simp

/-- A specified algebra arrow transposes to the actual pointed spectrum arrow
from the refinement to the spectrum refinement. -/
def affineRefinementPointedLift (B : AffineRefinementBase S s)
    {A : IsHenselizationOf.PointedEtale.category
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal}
    {U : (AffineRefinement B)ᵒᵖ} (f : A ⟶ (affineRefinementPointedIndex B).obj U) :
    U.unop ⟶ affineRefinementFromPointed B A := by
  refine ObjectProperty.homMk (ObjectProperty.homMk (EtaleNeighborhood.Hom.of
    (MorphismProperty.Over.homMk
      (primePointedSpecLiftHom (affineRefinementOverBase B U.unop) f) ?_) ?_))
  · change primePointedSpecLiftHom (affineRefinementOverBase B U.unop) f ≫
      (primePointedSpecHom A ≫ B.1.1.ι) = U.unop.obj.obj.toEtale.hom
    rw [← Category.assoc, primePointedSpecLiftHom_over]
    exact affineRefinementToBase_fac B U.unop
  · exact primePointedSpecLiftHom_point (affineRefinementOverBase B U.unop) f

/-- The specified spectrum-section arrow and transpose form a commuting comma triangle. -/
theorem affineRefinementPointedUnit_lift (B : AffineRefinementBase S s)
    {A : IsHenselizationOf.PointedEtale.category
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal}
    {U : (AffineRefinement B)ᵒᵖ} (f : A ⟶ (affineRefinementPointedIndex B).obj U) :
    affineRefinementPointedUnit B A ≫
      (affineRefinementPointedIndex B).map
        (X := Opposite.op (affineRefinementFromPointed B A)) (Y := U)
        (affineRefinementPointedLift B (A := A) (U := U) f).op = f := by
  apply CommAlgCat.Over.Etale.pointedHom_ext
    (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩)
  intro a
  change ((affineRefinementPointedIndex B).map
      (affineRefinementPointedLift B (A := A) (U := U) f).op).hom.left.hom
        ((affineRefinementPointedUnit B A).hom.left.hom a) = f.hom.left.hom a
  calc
    _ = (primePointedSpecLiftHom (affineRefinementOverBase B U.unop) f).appTop
        ((affineRefinementPointedUnit B A).hom.left.hom a) :=
      affineRefinementPointedIndex_map_apply B
        (U := Opposite.op (affineRefinementFromPointed B A)) (V := U)
        (affineRefinementPointedLift B (A := A) (U := U) f).op
        ((affineRefinementPointedUnit B A).hom.left.hom a)
    _ = (primePointedSpecLiftHom (affineRefinementOverBase B U.unop) f).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of A.obj.left)).inv a) :=
      congrArg (fun z => (primePointedSpecLiftHom (affineRefinementOverBase B U.unop) f).appTop z)
        (affineRefinementPointedUnit_apply B A a)
    _ = _ := congrArg (fun k => k a)
      (primePointedSpecLiftHom_triangle (affineRefinementOverBase B U.unop) f)

/-- Each comma category has the specified spectrum-section object mapping to
every object, so the actual pointed-etale index is final. -/
instance affineRefinementPointedIndex_final (B : AffineRefinementBase S s) :
    (affineRefinementPointedIndex B).Final where
  out A := by
    let Z : StructuredArrow A (affineRefinementPointedIndex B) :=
      StructuredArrow.mk (affineRefinementPointedUnit B A)
    letI : Nonempty (StructuredArrow A (affineRefinementPointedIndex B)) := ⟨Z⟩
    apply zigzag_isConnected
    intro U V
    let hU : Z ⟶ U := StructuredArrow.homMk (affineRefinementPointedLift B (A := A) (U := U.right) U.hom).op
      (affineRefinementPointedUnit_lift B (A := A) (U := U.right) U.hom)
    let hV : Z ⟶ V := StructuredArrow.homMk (affineRefinementPointedLift B (A := A) (U := V.right) V.hom).op
      (affineRefinementPointedUnit_lift B (A := A) (U := V.right) V.hom)
    exact Zigzag.of_inv_hom hU hV

/-- The algebra diagram computes exactly the global sections on the cofinal
refinement index. The comparison is the identity on every section ring. -/
noncomputable def affineRefinementPointedSectionsIso (B : AffineRefinementBase S s) :
    affineRefinementPointedIndex B ⋙
        IsHenselizationOf.PointedEtale.sourceDiagram
          (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal ⋙
        forget₂ (CommAlgCat Γ(B.1.1.toScheme, ⊤)) CommRingCat ⋙
        CommRingCat.universeLift.{u, u + 1} ≅
      affineRefinementSectionsIndex B ⋙ sections S s :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro U V f
    ext a
    rfl)

/-- Colimit existence for the pointed-algebra diagram restricted to actual
affine refinements, transported from the complete sections diagram through
the identity on each section ring. -/
instance affineRefinementPointedSourceDiagram_hasColimit
    (B : AffineRefinementBase S s) [HasColimit (sections S s)] :
    HasColimit
      (affineRefinementPointedIndex B ⋙
        IsHenselizationOf.PointedEtale.sourceDiagram
          (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal ⋙
        forget₂ (CommAlgCat Γ(B.1.1.toScheme, ⊤)) CommRingCat ⋙
        CommRingCat.universeLift.{u, u + 1}) := by
  letI : HasColimit (affineRefinementSectionsIndex B ⋙ sections S s) := inferInstance
  exact hasColimit_of_iso (affineRefinementPointedSectionsIso B)

end AffineRefinementComparison

/-! ### Canonical stages for arbitrary elementary neighbourhoods

The affine refinement system supplies an explicit affine source for every
elementary neighbourhood.  The selected witness is used only to define a
map; the characterization below proves that its value is independent of that
witness and therefore makes the choice an implementation detail. -/

section GeneralStages

variable {S : Scheme.{u}} {s : S} {Rh : Type u} [CommRing Rh]
variable [Algebra (S.presheaf.stalk s) Rh]
variable [IsHenselizationOf (S.presheaf.stalk s) Rh]

/-- The old affine stage extends the actual stalk algebra on sections. -/
theorem affineStageFromStalk_structure [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left] (r : Γ(S, ⊤)) :
    affineStageFromStalk (Rh := Rh) U (U.obj.toEtale.hom.appTop r) =
      algebraMap (S.presheaf.stalk s) Rh (S.presheaf.germ ⊤ s trivial r) := by
  letI := affineLocalizationAlgebra S s Rh
  letI := affineLocalization_isHenselization S s Rh
  change affineStage (Rh := Rh) U (U.obj.toEtale.hom.appTop r) = _
  rw [affineStage_structure]
  change algebraMap (S.presheaf.stalk s) Rh
    (affineLocalizationToStalk S s (algebraMap Γ(S, ⊤) _ r)) = _
  rw [affineLocalizationToStalk_algebraMap]

/-- The old affine stage induces the intrinsic ambient residue point. -/
theorem affineStageFromStalk_residue [IsAffine S] (U : Elementary S s)
    [IsAffine U.obj.toEtale.left] (a : Γ(U.obj.toEtale.left, ⊤)) :
    IsLocalRing.residue Rh (affineStageFromStalk (Rh := Rh) U a) =
      ambientTargetResidue (X := S) (x := s) (T := Rh) (residuePoint U a) := by
  letI := affineLocalizationAlgebra S s Rh
  letI := affineLocalization_isHenselization S s Rh
  change IsLocalRing.residue Rh (affineStage (Rh := Rh) U a) = _
  rw [affineStage_residue]
  change IsLocalRing.ResidueField.map
    ((algebraMap (S.presheaf.stalk s) Rh).comp (affineLocalizationToStalk S s).hom)
      ((affineResidueIso S s).hom (residuePoint U a)) = _
  rw [IsLocalRing.ResidueField.map_comp]
  change ambientTargetResidue (X := S) (x := s) (T := Rh)
    (IsLocalRing.ResidueField.map (affineLocalizationToStalk S s).hom
      ((affineResidueIso S s).hom (residuePoint U a))) = _
  rw [affineResidueIso_toStalk]

/-- The target as an algebra over the actual stalk of an open chart. This
scalar structure is named and is not installed globally. -/
abbrev openChartStalkAlgebra (B : Elementary S s) [IsOpenImmersion B.obj.toEtale.hom] :
    Algebra (B.obj.toEtale.left.presheaf.stalk B.obj.point) Rh :=
  ((algebraMap (S.presheaf.stalk s) Rh).comp (inv (chartStalkMap B)).hom).toAlgebra

/-- Henselization transports along the fixed open-chart stalk isomorphism. -/
theorem openChartStalk_isHenselization (B : Elementary S s)
    [IsOpenImmersion B.obj.toEtale.hom] :
    letI := openChartStalkAlgebra (Rh := Rh) B
    IsHenselizationOf (B.obj.toEtale.left.presheaf.stalk B.obj.point) Rh := by
  letI := openChartStalkAlgebra (Rh := Rh) B
  exact IsHenselizationOf.of_baseRingEquiv
    (R := S.presheaf.stalk s) (S := Rh)
    (asIso (chartStalkMap B)).symm.commRingCatIsoToRingEquiv rfl

/-- Applying the old stalk-based affine producer in an open chart gives the
same intrinsic henselian lift as `chartStage`. -/
theorem openChart_affineStageFromStalk (B : Elementary S s)
    [IsAffine B.obj.toEtale.left] [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left] :
    letI := openChartStalkAlgebra (Rh := Rh) B
    letI := openChartStalk_isHenselization (Rh := Rh) B
    affineStageFromStalk (Rh := Rh) U = chartStage (T := Rh) B U := by
  letI := openChartStalkAlgebra (Rh := Rh) B
  letI := openChartStalk_isHenselization (Rh := Rh) B
  apply chartStage_unique
  · intro r
    exact affineStageFromStalk_structure U r
  · intro a
    rw [affineStageFromStalk_residue, chartResiduePoint]
    change IsLocalRing.ResidueField.map
      ((algebraMap (S.presheaf.stalk s) Rh).comp (inv (chartStalkMap B)).hom)
        (residuePoint U a) = _
    rw [IsLocalRing.ResidueField.map_comp]
    change ambientTargetResidue (X := S) (x := s) (T := Rh)
      (IsLocalRing.ResidueField.map (inv (chartStalkMap B)).hom (residuePoint U a)) = _
    rw [chartStalkMap_inv_residue]
    rfl

/-- The existing affine stalk producer, with scalars transported through
the specified open-chart stalk isomorphism. -/
noncomputable def openChartStageFromStalk (B : Elementary S s)
    [IsAffine B.obj.toEtale.left] [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left] :
    Γ(U.obj.toEtale.left, ⊤) →+* Rh := by
  letI := openChartStalkAlgebra (Rh := Rh) B
  letI := openChartStalk_isHenselization (Rh := Rh) B
  exact affineStageFromStalk (Rh := Rh) U

theorem openChartStageFromStalk_eq (B : Elementary S s)
    [IsAffine B.obj.toEtale.left] [IsOpenImmersion B.obj.toEtale.hom]
    (U : Elementary B.obj.toEtale.left B.obj.point) [IsAffine U.obj.toEtale.left] :
    openChartStageFromStalk (Rh := Rh) B U = chartStage (T := Rh) B U :=
  openChart_affineStageFromStalk B U

/-- The canonical stage of an affine refinement, with the ambient stalk
algebra fixing the target in every base chart. -/
noncomputable def affineRefinementStage (B : AffineRefinementBase S s)
    (U : AffineRefinement B) : Γ(U.obj.obj.toEtale.left, ⊤) →+* Rh :=
  openChartStageFromStalk (Rh := Rh) (affineOpenChart B.1 B.2) (affineRefinementOverBase B U)

/-- The stalk-based affine construction has the existing ambient chart
calculation rules. -/
theorem affineRefinementStage_eq_chartStage (B : AffineRefinementBase S s)
    (U : AffineRefinement B) :
    affineRefinementStage (Rh := Rh) B U =
      chartStage (T := Rh) (affineOpenChart B.1 B.2) (affineRefinementOverBase B U) :=
  openChartStageFromStalk_eq (affineOpenChart B.1 B.2) (affineRefinementOverBase B U)

/-- Affine stages are compatible with every ambient transition over an
inclusion of affine base opens. -/
theorem affineRefinementStage_acrossBase (B C : AffineRefinementBase S s)
    (e : B.1.1 ≤ C.1.1) (U : AffineRefinement B) (V : AffineRefinement C)
    (f : U.obj ⟶ V.obj) (a : Γ(V.obj.obj.toEtale.left, ⊤)) :
    affineRefinementStage (Rh := Rh) B U
        ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) =
      affineRefinementStage (Rh := Rh) C V a := by
  rw [affineRefinementStage_eq_chartStage, affineRefinementStage_eq_chartStage]
  apply ambientAffineOpenStage_shrink C.1 B.1 e B.2
    (affineRefinementOverBase B U) (affineRefinementOverBase C V)
    (EtaleNeighborhood.Hom.toEtaleHom f.hom).left
  · change (EtaleNeighborhood.Hom.toEtaleHom f.hom).left ≫ affineRefinementToBase C V =
      affineRefinementToBase B U ≫ S.homOfLE e
    apply (cancel_mono C.1.1.ι).1
    rw [Category.assoc, affineRefinementToBase_fac, Category.assoc,
      Scheme.homOfLE_ι, affineRefinementToBase_fac]
    exact (EtaleNeighborhood.Hom.toEtaleHom f.hom).w
  · exact EtaleNeighborhood.Hom.map_point f.hom

/-- A concrete stage obtained by the affine cover inside the inverse image
of `B`. Its definition uses an actual open inclusion. -/
noncomputable def stageUsingBase (B : AffineRefinementBase S s) (U : Elementary S s) :
    Γ(U.obj.toEtale.left, ⊤) →+* Rh :=
  (affineRefinementStage (Rh := Rh) B (affineRefinementAt B U)).comp
    (EtaleNeighborhood.Hom.toEtaleHom (affineRefinementAtMap B U).hom).left.appTop.hom

/-- Every affine refinement computes the same stage, regardless of its base
chart or the affine open used by `stageUsingBase`. -/
theorem stageUsingBase_eq (B : AffineRefinementBase S s) (U : Elementary S s)
    (C : AffineRefinementBase S s) (V : AffineRefinement C) (f : V.obj ⟶ U)
    (a : Γ(U.obj.toEtale.left, ⊤)) :
    stageUsingBase (Rh := Rh) B U a = affineRefinementStage (Rh := Rh) C V
      ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) := by
  obtain ⟨D, hDB, hDC, W, g, h, hw⟩ := exists_affineRefinement_open_square B C U V.obj
    (affineRefinementAtOpen B U).1 (affineRefinementAtOpen_mem B U) f
  have hcomp := congrArg (fun q => q.appTop a) hw
  change (EtaleNeighborhood.Hom.toEtaleHom g.hom).left.appTop
      ((affineRefinementAtOpen B U).1.ι.appTop a) =
    (EtaleNeighborhood.Hom.toEtaleHom h.hom).left.appTop
      ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) at hcomp
  have hB := affineRefinementStage_acrossBase (Rh := Rh) D B hDB W
    (affineRefinementAt B U) g ((affineRefinementAtOpen B U).1.ι.appTop a)
  have hC := affineRefinementStage_acrossBase (Rh := Rh) D C hDC W V h
    ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a)
  calc
    stageUsingBase (Rh := Rh) B U a =
        affineRefinementStage (Rh := Rh) B (affineRefinementAt B U)
          ((affineRefinementAtOpen B U).1.ι.appTop a) := rfl
    _ = affineRefinementStage (Rh := Rh) D W
          ((EtaleNeighborhood.Hom.toEtaleHom g.hom).left.appTop
            ((affineRefinementAtOpen B U).1.ι.appTop a)) := hB.symm
    _ = affineRefinementStage (Rh := Rh) D W
          ((EtaleNeighborhood.Hom.toEtaleHom h.hom).left.appTop
            ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a)) :=
      congrArg (affineRefinementStage (Rh := Rh) D W) hcomp
    _ = affineRefinementStage (Rh := Rh) C V
          ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) := hC

/-- The stage on every elementary neighbourhood of an arbitrary scheme.
The affine cover is only an implementation witness; `canonicalStage_spec`
characterizes the result on all affine refinements. -/
noncomputable def canonicalStage (U : Elementary S s) :
    Γ(U.obj.toEtale.left, ⊤) →+* Rh :=
  stageUsingBase (Rh := Rh) (affineBaseAt S s) U

/-- Computation on every affine refinement. This fixes the stage by the
canonical henselian lift, rather than merely by existence of a ring map. -/
theorem canonicalStage_spec (U : Elementary S s) (B : AffineRefinementBase S s)
    (V : AffineRefinement B) (f : V.obj ⟶ U) (a : Γ(U.obj.toEtale.left, ⊤)) :
    canonicalStage (Rh := Rh) U a = affineRefinementStage (Rh := Rh) B V
      ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) :=
  stageUsingBase_eq (affineBaseAt S s) U B V f a

/-- On the cofinal affine index, the general stage is the specified affine
stage itself. -/
theorem canonicalStage_affineRefinement (B : AffineRefinementBase S s)
    (U : AffineRefinement B) :
    canonicalStage (Rh := Rh) U.obj = affineRefinementStage (Rh := Rh) B U := by
  ext a
  have h := canonicalStage_spec (Rh := Rh) U.obj B U (𝟙 U.obj) a
  change canonicalStage (Rh := Rh) U.obj a = affineRefinementStage (Rh := Rh) B U
    ((𝟙 U.obj.obj.toEtale.left : U.obj.obj.toEtale.left ⟶ U.obj.obj.toEtale.left).appTop a) at h
  simpa using h

/-- The coordinate localization acts on the fixed target through the actual
stalk of the specified open chart. This scalar structure is not global. -/
abbrev affineRefinementTargetAlgebra (B : AffineRefinementBase S s) :
    Algebra (Localization.AtPrime
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal) Rh :=
  letI : Algebra (B.1.1.toScheme.presheaf.stalk ⟨s, B.2⟩) Rh :=
    openChartStalkAlgebra (Rh := Rh) (affineOpenChart B.1 B.2)
  affineLocalizationAlgebra B.1.1.toScheme ⟨s, B.2⟩ Rh

/-- Transport the henselization property through the two specified stalk
comparisons, without choosing an algebra structure or an isomorphism. -/
theorem affineRefinementTarget_isHenselization (B : AffineRefinementBase S s) :
    letI := affineRefinementTargetAlgebra (Rh := Rh) B
    IsHenselizationOf (Localization.AtPrime
      (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal) Rh := by
  letI : Algebra (B.1.1.toScheme.presheaf.stalk ⟨s, B.2⟩) Rh :=
    openChartStalkAlgebra (Rh := Rh) (affineOpenChart B.1 B.2)
  letI : IsHenselizationOf (B.1.1.toScheme.presheaf.stalk ⟨s, B.2⟩) Rh :=
    openChartStalk_isHenselization (Rh := Rh) (affineOpenChart B.1 B.2)
  exact affineLocalization_isHenselization B.1.1.toScheme ⟨s, B.2⟩ Rh

/-- The actual general cocone uses `PointedEtale.presentation` on every
object of the cofinal affine-refinement diagram. -/
theorem canonicalStage_affineRefinement_sourceMap (B : AffineRefinementBase S s)
    (U : AffineRefinement B) :
    letI := affineRefinementTargetAlgebra (Rh := Rh) B
    letI := affineRefinementTarget_isHenselization (Rh := Rh) B
    canonicalStage (Rh := Rh) U.obj =
      (IsHenselizationOf.PointedEtale.Presentation.sourceMap
        (p := (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal) (Rh := Rh)
        IsHenselizationOf.PointedEtale.presentation
        ((affineRefinementPointedIndex B).obj (Opposite.op U))).hom.toRingHom := by
  rw [canonicalStage_affineRefinement]
  rfl

/-- No affine base is part of the resulting stage map. -/
theorem stageUsingBase_independent (B C : AffineRefinementBase S s) (U : Elementary S s) :
    stageUsingBase (Rh := Rh) B U = stageUsingBase (Rh := Rh) C U := by
  ext a
  exact stageUsingBase_eq B U C (affineRefinementAt C U) (affineRefinementAtMap C U) a

/-- Every geometric transition acts by pullback, with no affineness
assumption on either neighbourhood. -/
theorem canonicalStage_naturality {U V : Elementary S s} (f : U ⟶ V)
    (a : Γ(V.obj.toEtale.left, ⊤)) :
    canonicalStage (Rh := Rh) U ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) =
      canonicalStage (Rh := Rh) V a := by
  let B := affineBaseAt S s
  rw [canonicalStage_spec U B (affineRefinementAt B U) (affineRefinementAtMap B U),
    canonicalStage_spec V B (affineRefinementAt B U) (affineRefinementAtMap B U ≫ f)]
  rfl

/-- The affine-refinement calculation rules characterize the stage uniquely. -/
theorem canonicalStage_unique (U : Elementary S s)
    (g : Γ(U.obj.toEtale.left, ⊤) →+* Rh)
    (hg : ∀ (B : AffineRefinementBase S s) (V : AffineRefinement B) (f : V.obj ⟶ U)
      (a : Γ(U.obj.toEtale.left, ⊤)), g a = affineRefinementStage (Rh := Rh) B V
        ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a)) :
    g = canonicalStage (Rh := Rh) U := by
  ext a
  exact hg (affineBaseAt S s) (affineRefinementAt (affineBaseAt S s) U)
    (affineRefinementAtMap (affineBaseAt S s) U) a

/-- Existence and uniqueness with all affine refinement calculation rules. -/
theorem existsUnique_canonicalStage (U : Elementary S s) :
    ∃! g : Γ(U.obj.toEtale.left, ⊤) →+* Rh,
      ∀ (B : AffineRefinementBase S s) (V : AffineRefinement B) (f : V.obj ⟶ U)
        (a : Γ(U.obj.toEtale.left, ⊤)), g a = affineRefinementStage (Rh := Rh) B V
          ((EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop a) :=
  ⟨canonicalStage (Rh := Rh) U, canonicalStage_spec U,
    fun g hg => canonicalStage_unique U g hg⟩

/-- Structural sections on an affine refinement have their actual ambient
germs. -/
theorem affineRefinementStage_structure (B : AffineRefinementBase S s)
    (V : AffineRefinement B) (r : Γ(S, ⊤)) :
    affineRefinementStage (Rh := Rh) B V (V.obj.obj.toEtale.hom.appTop r) =
      algebraMap (S.presheaf.stalk s) Rh (S.presheaf.germ ⊤ s trivial r) := by
  have h := chartStage_ambientStructure (T := Rh) (affineOpenChart B.1 B.2)
    (affineRefinementOverBase B V) r
  change chartStage (T := Rh) (affineOpenChart B.1 B.2)
    (affineRefinementOverBase B V) ((affineRefinementToBase B V ≫ B.1.1.ι).appTop r) = _ at h
  rw [affineRefinementToBase_fac] at h
  exact (congrArg (fun q => q (V.obj.obj.toEtale.hom.appTop r))
    (affineRefinementStage_eq_chartStage (Rh := Rh) B V)).trans h

/-- Structural sections on every neighbourhood map to their prescribed germ. -/
theorem canonicalStage_structure (U : Elementary S s) (r : Γ(S, ⊤)) :
    canonicalStage (Rh := Rh) U (U.obj.toEtale.hom.appTop r) =
      algebraMap (S.presheaf.stalk s) Rh (S.presheaf.germ ⊤ s trivial r) := by
  let B := affineBaseAt S s
  let V := affineRefinementAt B U
  let f := affineRefinementAtMap B U
  rw [canonicalStage_spec U B V f]
  have hw := congrArg (fun q : V.obj.obj.toEtale.left ⟶ S => q.appTop r)
    (EtaleNeighborhood.Hom.toEtaleHom f.hom).w
  change (EtaleNeighborhood.Hom.toEtaleHom f.hom).left.appTop
    (U.obj.toEtale.hom.appTop r) = V.obj.obj.toEtale.hom.appTop r at hw
  rw [hw]
  exact affineRefinementStage_structure B V r

/-- At the identity neighbourhood the component is the actual germ followed
by the prescribed stalk algebra map. -/
theorem canonicalStage_identity :
    canonicalStage (Rh := Rh) (identityNeighborhood S s) =
      (algebraMap (S.presheaf.stalk s) Rh).comp (S.presheaf.germ ⊤ s trivial).hom := by
  ext r
  exact canonicalStage_structure (identityNeighborhood S s) r

/-- The complete, universe-lifted sections cocone. Its component at each
neighbourhood is the constructed canonical stage. -/
noncomputable def sectionsCocone : Cocone (sections S s) where
  pt := (CommRingCat.universeLift.{u, u + 1}).obj (CommRingCat.of Rh)
  ι :=
    { app := fun U => CommRingCat.ofHom (canonicalStage (Rh := Rh) U.unop).ulift
      naturality := by
        intro U V f
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        change ULift.up (canonicalStage (Rh := Rh) V.unop
          ((EtaleNeighborhood.Hom.toEtaleHom f.down.unop.hom).left.appTop a.down)) =
            ULift.up (canonicalStage (Rh := Rh) U.unop a.down)
        exact congrArg ULift.up (canonicalStage_naturality f.down.unop a.down) }

theorem sectionsCocone_pt : (sectionsCocone (S := S) (s := s) (Rh := Rh)).pt =
    (CommRingCat.universeLift.{u, u + 1}).obj (CommRingCat.of Rh) := rfl

theorem sectionsCocone_app (U : Elementary S s) (a : Γ(U.obj.toEtale.left, ⊤)) :
    (sectionsCocone (S := S) (s := s) (Rh := Rh)).ι.app
      (ULiftHom.objUp (Opposite.op U)) (ULift.up a) =
        ULift.up (canonicalStage (Rh := Rh) U a) := rfl

/-- Coverage and relations certify the underlying pointed source cocone after
universe lift, without a small-universe colimit-preservation assumption. -/
noncomputable def liftedPointedSourceIsColimit {R : Type u} [CommRing R]
    (p : Ideal R) [p.IsPrime] (T : Type u) [CommRing T]
    [Algebra (Localization.AtPrime p) T]
    [IsHenselizationOf (Localization.AtPrime p) T]
    (P : IsHenselizationOf.PointedEtale.Presentation (p := p) (Rh := T)) :
    IsColimit ((CommRingCat.universeLift.{u, u + 1}).mapCocone
      ((forget₂ (CommAlgCat R) CommRingCat).mapCocone
        (IsHenselizationOf.PointedEtale.Presentation.sourceCocone P))) := by
  letI : Small.{u} R := Small.mk' (Equiv.ulift : ULift.{u} R ≃ R).symm
  letI : IsFiltered (IsHenselizationOf.PointedEtale.category p) :=
    CommAlgCat.Over.Etale.instIsFiltered
  apply CommRingCat.IndEtaleColimit.isColimitOfCoverage
  · intro z
    change ULift.{u + 1} T at z
    obtain ⟨A, a, ha⟩ :=
      IsHenselizationOf.PointedEtale.Presentation.sourceMap_surjective
        (p := p) (Rh := T) P z.down
    exact ⟨A, ULift.up a, congrArg ULift.up ha⟩
  · intro A C a b hab
    obtain ⟨D, f, g, hfg⟩ :=
      IsHenselizationOf.PointedEtale.Presentation.sourceMap_exists_common_stage
        (p := p) (Rh := T) P a.down b.down (congrArg ULift.down hab)
    exact ⟨D, f, g, congrArg ULift.up hfg⟩

/-- The actual sections cocone is colimiting, independently of the comparison
with the standard colimit. Coverage and relations certify the lifted underlying
ring cocone, so no preservation of a large colimit in small rings is needed. -/
noncomputable def sectionsCoconeIsColimitOfAffineRefinement
    (B : AffineRefinementBase S s) :
    IsColimit (sectionsCocone (S := S) (s := s) (Rh := Rh)) := by
  let p := (affineBasePoint B.1.1.toScheme ⟨s, B.2⟩).asIdeal
  letI := affineRefinementTargetAlgebra (Rh := Rh) B
  letI := affineRefinementTarget_isHenselization (Rh := Rh) B
  let P : IsHenselizationOf.PointedEtale.Presentation (p := p) (Rh := Rh) :=
    IsHenselizationOf.PointedEtale.presentation
  let c : Cocone (IsHenselizationOf.PointedEtale.sourceDiagram p ⋙
      forget₂ (CommAlgCat Γ(B.1.1.toScheme, ⊤)) CommRingCat ⋙
      CommRingCat.universeLift.{u, u + 1}) :=
    (CommRingCat.universeLift.{u, u + 1}).mapCocone
      ((forget₂ (CommAlgCat Γ(B.1.1.toScheme, ⊤)) CommRingCat).mapCocone
      (IsHenselizationOf.PointedEtale.Presentation.sourceCocone P))
  have hc : IsColimit c := liftedPointedSourceIsColimit p Rh P
  let d := (sectionsCocone (S := S) (s := s) (Rh := Rh)).whisker
    (affineRefinementSectionsIndex B)
  apply (Functor.Final.isColimitWhiskerEquiv (affineRefinementSectionsIndex B)
    (sectionsCocone (S := S) (s := s) (Rh := Rh))).toFun
  apply (IsColimit.precomposeHomEquiv (affineRefinementPointedSectionsIso B) d).toFun
  apply IsColimit.ofIsoColimit
    ((Functor.Final.isColimitWhiskerEquiv (affineRefinementPointedIndex B) c).symm hc)
  refine Cocone.ext (Iso.refl _) ?_
  intro U
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change ULift.up ((IsHenselizationOf.PointedEtale.Presentation.sourceMap
    P ((affineRefinementPointedIndex B).obj U)).hom a.down) =
      ULift.up (canonicalStage (Rh := Rh) U.unop.obj a.down)
  exact congrArg ULift.up (congrArg (fun f => f a.down)
    (canonicalStage_affineRefinement_sourceMap (Rh := Rh) B U.unop).symm)

/-- The independent universal property, specialized to the actual affine base
at the given point of an arbitrary scheme. -/
noncomputable def sectionsCoconeIsColimit :
    IsColimit (sectionsCocone (S := S) (s := s) (Rh := Rh)) :=
  sectionsCoconeIsColimitOfAffineRefinement (affineBaseAt S s)

/-! The comparison from the prescribed stage cocone to the ambient categorical
colimit is explicit. Its invertibility is certified independently below. -/

noncomputable def sectionsComparison :
    colimit (sections S s) ⟶
      (sectionsCocone (S := S) (s := s) (Rh := Rh)).pt :=
  colimit.desc (sections S s) (sectionsCocone (S := S) (s := s) (Rh := Rh))

@[simp]
theorem sectionsComparison_ι (U : ULiftHom.{u + 1} ((Elementary S s)ᵒᵖ)) :
    colimit.ι (sections S s) U ≫ sectionsComparison (S := S) (s := s) (Rh := Rh) =
      (sectionsCocone (S := S) (s := s) (Rh := Rh)).ι.app U :=
  colimit.ι_desc (sectionsCocone (S := S) (s := s) (Rh := Rh)) U

theorem sectionsComparison_isIso :
    IsIso (sectionsComparison (S := S) (s := s) (Rh := Rh)) := by
  let e := (colimit.isColimit (sections S s)).coconePointUniqueUpToIso
    (sectionsCoconeIsColimit (S := S) (s := s) (Rh := Rh))
  have he : e.hom = sectionsComparison (S := S) (s := s) (Rh := Rh) := rfl
  rw [← he]
  infer_instance

noncomputable def sectionsIsColimit :
    IsColimit (sectionsCocone (S := S) (s := s) (Rh := Rh)) :=
  sectionsCoconeIsColimit

/-- The specified comparison with the sections colimit. Its inverse is the
canonical descent map `sectionsComparison`; invertibility is recorded separately
by `sectionsComparison_isIso`. -/
noncomputable def henselizationIsoColimit :
    (CommRingCat.universeLift.{u, u + 1}).obj (CommRingCat.of Rh) ≅
      colimit (sections S s) := by
  letI := sectionsComparison_isIso (S := S) (s := s) (Rh := Rh)
  exact (asIso (sectionsComparison (S := S) (s := s) (Rh := Rh))).symm

@[simp]
theorem henselizationIsoColimit_inv :
    (henselizationIsoColimit (S := S) (s := s) (Rh := Rh)).inv =
      sectionsComparison (S := S) (s := s) (Rh := Rh) := rfl

/-- The specified isomorphism identifies each constructed stage with its
actual colimit injection. -/
@[reassoc (attr := simp)]
theorem sectionsCocone_app_henselizationIsoColimit_hom
    (U : ULiftHom.{u + 1} ((Elementary S s)ᵒᵖ)) :
    (sectionsCocone (S := S) (s := s) (Rh := Rh)).ι.app U ≫
        (henselizationIsoColimit (S := S) (s := s) (Rh := Rh)).hom =
      colimit.ι (sections S s) U := by
  apply (cancel_mono (henselizationIsoColimit (S := S) (s := s) (Rh := Rh)).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    henselizationIsoColimit_inv, sectionsComparison_ι]

/-- Calculation of the forward comparison on each canonical stage. -/
theorem henselizationIsoColimit_hom_stage (U : Elementary S s)
    (a : Γ(U.obj.toEtale.left, ⊤)) :
    (henselizationIsoColimit (S := S) (s := s) (Rh := Rh)).hom
        (ULift.up (canonicalStage (Rh := Rh) U a)) =
      colimit.ι (sections S s) (ULiftHom.objUp (Opposite.op U)) (ULift.up a) :=
  congrArg (fun f => f (ULift.up a))
    (sectionsCocone_app_henselizationIsoColimit_hom
      (S := S) (s := s) (Rh := Rh) (ULiftHom.objUp (Opposite.op U)))

/-- Calculation of the inverse comparison on every colimit stage. -/
theorem henselizationIsoColimit_inv_ι (U : Elementary S s)
    (a : Γ(U.obj.toEtale.left, ⊤)) :
    (henselizationIsoColimit (S := S) (s := s) (Rh := Rh)).inv
        (colimit.ι (sections S s) (ULiftHom.objUp (Opposite.op U)) (ULift.up a)) =
      ULift.up (canonicalStage (Rh := Rh) U a) :=
  congrArg (fun f => f (ULift.up a))
    (sectionsComparison_ι (S := S) (s := s) (Rh := Rh)
      (ULiftHom.objUp (Opposite.op U)))

/-- A henselization of the stalk at a point is isomorphic to the filtered colimit of the
 global-section rings of the elementary étale neighborhoods of that point. -/
theorem nonempty_henselizationIsoColimit (S : Scheme.{u}) (s : S) (Rh : Type u)
    [CommRing Rh] [Algebra (S.presheaf.stalk s) Rh]
    [IsHenselizationOf (S.presheaf.stalk s) Rh] :
    Nonempty
      ((CommRingCat.universeLift.{u, u + 1}).obj (CommRingCat.of Rh) ≅
        colimit (sections S s)) := by
  exact ⟨henselizationIsoColimit (S := S) (s := s) (Rh := Rh)⟩

end GeneralStages


end

end AlgebraicGeometry.Scheme.EtaleNeighborhood.Elementary
