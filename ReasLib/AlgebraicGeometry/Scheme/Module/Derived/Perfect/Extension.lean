module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Extension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.CohomologyDetection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Tensor.Right
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Characterization
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.FlatCokernel
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.TFAE
import ReasLib.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import ReasLib.CategoryTheory.Pretriangulated.Triangle.Split
import ReasLib.CategoryTheory.Pretriangulated.Triangle.Biproduct
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Triangulated
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Cohomology
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Pullback
import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RightAdjoint
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Finiteness
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.InternalHom
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Tensor
import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpace.Hom.IsFlat
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace FiniteFreeStabilization

open ModuleDerived.PseudoCoherent.ExtensionStep

/-- Stupid truncation commutes with an additive functor. The retained components
are the two specified term comparisons; the other components are maps between
zero objects. -/
def tailMapIso {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    (H : A ⥤ B) [H.Additive] (K : CochainComplex A ℤ) (r : ℤ) :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj (finiteFreeTail K r) ≅
      finiteFreeTail ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) r := by
  classical
  let G := H.mapHomologicalComplex (ComplexShape.up ℤ)
  let τ := tailInclusion (G.obj K) r
  let φ := G.map (tailInclusion K r)
  let e (i : ℤ) : (G.obj (finiteFreeTail K r)).X i ≅
      (finiteFreeTail (G.obj K) r).X i :=
    if hi : r ≤ i then
      H.mapIso (finiteFreeTail_termIso K r i hi) ≪≫
        (finiteFreeTail_termIso (G.obj K) r i hi).symm
    else
      (H.map_isZero (finiteFreeTail_isZero K r i (by omega))).iso
        (finiteFreeTail_isZero (G.obj K) r i (by omega))
  have he (i : ℤ) : (e i).hom ≫ τ.f i = φ.f i := by
    by_cases hi : r ≤ i
    · simp [e, τ, φ, G, tailInclusion, hi]
    · exact (H.map_isZero (finiteFreeTail_isZero K r i (by omega))).eq_of_src _ _
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro i j hij
  by_cases hi : r ≤ i
  · have hj : r ≤ j := by change i + 1 = j at hij; omega
    letI := tailInclusion_f_isIso (G.obj K) r j hj
    apply (cancel_mono (τ.f j)).mp
    calc
      ((e i).hom ≫ (finiteFreeTail (G.obj K) r).d i j) ≫ τ.f j =
          ((e i).hom ≫ τ.f i) ≫ (G.obj K).d i j := by
        rw [Category.assoc, ← τ.comm i j, Category.assoc]
      _ = φ.f i ≫ (G.obj K).d i j := by rw [he]
      _ = (G.obj (finiteFreeTail K r)).d i j ≫ φ.f j := φ.comm i j
      _ = ((G.obj (finiteFreeTail K r)).d i j ≫ (e j).hom) ≫ τ.f j := by
        rw [Category.assoc, he]
  · exact (H.map_isZero (finiteFreeTail_isZero K r i (by omega))).eq_of_src _ _

/-- The actual upper tail of a bounded-above finite free complex is bounded
finite free. A term above the original upper bound also supplies a finite free
zero object for the discarded degrees. -/
theorem tail_boundedFiniteFree {X : RingedSpace.{u}}
    (K : CochainComplex X.Modules ℤ) (r : ℤ)
    (hbound : CochainComplex.minus X.Modules K)
    (hfree : ∀ i, SheafOfModules.IsFiniteFree (K.X i)) :
    SheafOfModules.CochainComplex.IsBoundedFiniteFree (finiteFreeTail K r) := by
  obtain ⟨b, hb⟩ := hbound
  letI := hb
  have hge : (finiteFreeTail K r).IsStrictlyGE r := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi => finiteFreeTail_isZero K r i hi
  have hle := finiteFreeTail_isStrictlyLE K r b
  apply (SheafOfModules.CochainComplex.isBoundedFiniteFree_iff _).2
  refine ⟨⟨r, b, hge, hle⟩, ?_⟩
  intro i
  by_cases hi : r ≤ i
  · letI := hfree i
    exact SheafOfModules.IsFiniteFree.of_iso (finiteFreeTail_termIso K r i hi).symm
  · letI := hfree (b + 1)
    exact SheafOfModules.IsFiniteFree.of_iso
      ((K.isZero_of_isStrictlyLE b (b + 1)).iso (finiteFreeTail_isZero K r i (by omega)))

/-- The explicit cone-to-boundary comparison and a vanishing Hom group split
the actual upper tail. A kernel in degree `r` contributes `single 0 [-r]`.
Only the fixed comparison map is inverted. -/
theorem nonempty_tail_biprod {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (K : CochainComplex A ℤ) (r : ℤ)
    (hbelow : ∀ i : ℤ, i ≤ r → K.ExactAt i)
    (hvan : Subsingleton (DerivedCategory.Q.obj K ⟶
      ((DerivedCategory.singleFunctor A 0).obj (K.cycles r))⟦1-r⟧)) :
    Nonempty (DerivedCategory.Q.obj (finiteFreeTail K r) ≅
      ((DerivedCategory.singleFunctor A 0).obj (K.cycles r))⟦-r⟧ ⊞
        DerivedCategory.Q.obj K) := by
  letI := tailBoundaryComparison_quasiIso K r hbelow
  let q := asIso (DerivedCategory.Q.map (tailBoundaryComparison K r))
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (tailInclusion K r))
  have hzero : T.mor₂ = 0 := by
    apply (cancel_mono q.hom).mp
    apply (cancel_mono
      (((DerivedCategory.singleFunctors A).shiftIso (1-r) (r-1) 0 (by omega)).inv.app
        (K.cycles r))).mp
    exact @Subsingleton.elim _ hvan _ _
  obtain ⟨e, _, _⟩ := CategoryTheory.Pretriangulated.exists_iso_binaryBiproduct_of_distTriang
    T.invRotate
    (CategoryTheory.Pretriangulated.inv_rot_of_distTriang _
      (DerivedCategory.mappingCone_triangle_distinguished (tailInclusion K r)))
    (by simp [CategoryTheory.Pretriangulated.Triangle.invRotate, hzero])
  let eb : T.obj₃⟦(-1 : ℤ)⟧ ≅
      ((DerivedCategory.singleFunctor A 0).obj (K.cycles r))⟦-r⟧ :=
    (shiftFunctor (DerivedCategory A) (-1)).mapIso q ≪≫
      ((DerivedCategory.singleFunctors A).shiftIso (-1) r (r-1) (by omega)).app (K.cycles r) ≪≫
      (((DerivedCategory.singleFunctors A).shiftIso (-r) r 0 (by omega)).app (K.cycles r)).symm
  exact ⟨e ≪≫ biprod.mapIso eb (Iso.refl _)⟩

end FiniteFreeStabilization

/-- The adjacent opcycles object is flat below the Tor bound; exactness in
both degrees identifies it with the degree-`r` kernel.  Finite presentation uses
the finite locally free terms in degrees `r-2` and `r-1`. -/
theorem restricted_boundary_isFiniteLocallyFree
    {U : Scheme.{u}} (F : CochainComplex U.Modules ℤ) (r : ℤ)
    (hF : ∀ i, SheafOfModules.IsFiniteLocallyFree (F.X i))
    (hexact : ∀ i : ℤ, i ≤ r → F.ExactAt i)
    (hflat : SheafOfModules.IsFlat (F.opcycles (r - 1))) :
    SheafOfModules.IsFiniteLocallyFree (F.cycles r) := by
  letI := hF (r-2)
  letI := hF (r-1)
  let d := F.d (r-2) (r-1)
  let e : cokernel d ≅ F.opcycles (r-1) :=
    (cokernelIsCokernel d).coconePointUniqueUpToIso
      (F.opcyclesIsCokernel (r-2) (r-1) (by simp; omega))
  letI : SheafOfModules.IsFinitePresentation (cokernel d) :=
    SheafOfModules.IsFinitePresentation.cokernel d
  letI : SheafOfModules.IsFinitePresentation (F.opcycles (r-1)) :=
    SheafOfModules.IsFinitePresentation.of_iso e
  letI := hflat
  have hlf : SheafOfModules.IsFiniteLocallyFree (F.opcycles (r-1)) :=
    (Scheme.Modules.finitePresentationFlat_iff_isFiniteLocallyFree _).1 inferInstance
  letI := hlf
  exact SheafOfModules.IsFiniteLocallyFree.of_iso
    (ModuleDerived.PseudoCoherent.ExtensionStep.boundaryOpcyclesIso F r
      (hexact (r-1) (by omega)) (hexact r le_rfl))

/-- Apply the flat-cokernel API at the adjacent degree `r-1`, not at `r`.
This form accepts a bounded-above representative and its explicit exactness range. -/
theorem restricted_boundary_isFiniteLocallyFree_of_torAmplitude
    {U : Scheme.{u}}
    [DerivedCategory.DerivedTensor.Right.Has (C := U.Modules)]
    (F : CochainComplex U.Modules ℤ) (r a : ℤ) (hra : r < a)
    (hbounded : CochainComplex.minus U.Modules F)
    (hterms : ∀ i, SheafOfModules.IsFiniteLocallyFree (F.X i))
    (hFlat : HomologicalComplex.IsTermwiseFlat F)
    (hexact : ∀ i : ℤ, i ≤ r → F.ExactAt i)
    (hTor : RingedSpace.HasTorAmplitudeGE (DerivedCategory.Q.obj F) a) :
    SheafOfModules.IsFiniteLocallyFree (F.cycles r) := by
  apply restricted_boundary_isFiniteLocallyFree F r hterms hexact
  apply (SheafOfModules.isFlat_iff_ringedSite_isFlat _).2
  exact RingedSpace.FlatCokernel.ofTorAmplitudeGE F (r - 1) hbounded hFlat
    (DerivedCategory.DerivedTensor.HasTorAmplitudeGE.mono hTor (by omega))

/-- A cohomological lower bound on the actual representative supplies all the
exactness hypotheses at once. Thus the same bound works for every `r < a`.
The input can be transported from an identified derived representative using
`DerivedCategory.isGE_Q_obj_iff`. -/
theorem restricted_boundaries_isFiniteLocallyFree
    {U : Scheme.{u}}
    [DerivedCategory.DerivedTensor.Right.Has (C := U.Modules)]
    (F : CochainComplex U.Modules ℤ) (a : ℤ) [F.IsGE a]
    (hbounded : CochainComplex.minus U.Modules F)
    (hterms : ∀ i, SheafOfModules.IsFiniteLocallyFree (F.X i))
    (hFlat : HomologicalComplex.IsTermwiseFlat F)
    (hTor : RingedSpace.HasTorAmplitudeGE (DerivedCategory.Q.obj F) a) :
    ∀ r : ℤ, r < a → SheafOfModules.IsFiniteLocallyFree (F.cycles r) := by
  intro r hr
  exact restricted_boundary_isFiniteLocallyFree_of_torAmplitude F r a hr
    hbounded hterms hFlat
    (fun i hi => F.exactAt_of_isGE a i (by omega)) hTor

/-- The boundary used in the finite tail has the same finite local freeness.
This uses the canonical kernel comparison induced by `tailInclusion`. -/
theorem finiteFreeTail_boundary_isFiniteLocallyFree
    {U : Scheme.{u}}
    [DerivedCategory.DerivedTensor.Right.Has (C := U.Modules)]
    (F : CochainComplex U.Modules ℤ) (a r : ℤ) [F.IsGE a] (hr : r < a)
    (hbounded : CochainComplex.minus U.Modules F)
    (hterms : ∀ i, SheafOfModules.IsFiniteLocallyFree (F.X i))
    (hFlat : HomologicalComplex.IsTermwiseFlat F)
    (hTor : RingedSpace.HasTorAmplitudeGE (DerivedCategory.Q.obj F) a) :
    SheafOfModules.IsFiniteLocallyFree
      ((ModuleDerived.PseudoCoherent.ExtensionStep.finiteFreeTail F r).cycles r) := by
  letI := restricted_boundaries_isFiniteLocallyFree F a hbounded hterms hFlat hTor r hr
  exact SheafOfModules.IsFiniteLocallyFree.of_iso
    (ModuleDerived.PseudoCoherent.ExtensionStep.finiteFreeTail_boundaryIso F r).symm

set_option maxHeartbeats 800000 in
/-- Stabilization at a supplied cutoff, with its two mathematical bounds explicit.
The ambient object is the actual finite upper tail of the finite free extension.
The vanishing hypothesis is uniform in the finite locally free coefficient, since
that coefficient is the kernel constructed only after the extension is obtained. -/
theorem exists_finiteFreeTail_biprod_extension_of_bounds {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    [DerivedCategory.DerivedTensor.Right.Has (C := U.Modules)]
    (E : RingedSpace.ModuleDerived U.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPerfect E)
    (a r : ℤ) (hr : r < a) (hTorE : RingedSpace.HasTorAmplitudeGE E a)
    (hvanE : ∀ (L : U.Modules), L.IsFiniteLocallyFree →
      Subsingleton (E ⟶ ((DerivedCategory.singleFunctor U.Modules 0).obj L)⟦1-r⟧)) :
    ∃ (F : CochainComplex X.Modules ℤ) (L : U.Modules) (hL : L.IsFiniteLocallyFree)
      (e : (exactPullback j.toShHom).mapDerivedCategory.obj
          (DerivedCategory.Q.obj (ModuleDerived.PseudoCoherent.ExtensionStep.finiteFreeTail F r)) ≅
        ((DerivedCategory.singleFunctor U.Modules 0).obj L)⟦-r⟧ ⊞ E),
      CochainComplex.minus X.Modules F ∧ (∀ i, SheafOfModules.IsFiniteFree (F.X i)) ∧
        RingedSpace.ModuleDerived.IsPerfect (X := X.toRingedSpace)
          (DerivedCategory.Q.obj (ModuleDerived.PseudoCoherent.ExtensionStep.finiteFreeTail F r)) := by
  letI : E.IsGE a := RingedSpace.ModuleDerived.Cohomology.isGE_of_hasTorAmplitudeGE hTorE
  obtain ⟨F, eF, hbound, hfree⟩ :=
    ModuleDerived.PseudoCoherent.exists_finiteFree_extension j E
      (RingedSpace.ModuleDerived.IsPerfect.isPseudoCoherent hE)
  let H := exactPullback j.toShHom
  let G := H.obj.mapHomologicalComplex (ComplexShape.up ℤ)
  let FU : CochainComplex U.Modules ℤ := G.obj F
  let eFU : DerivedCategory.Q.obj FU ≅ E := (H.obj.mapDerivedCategoryFactors.app F).symm ≪≫ eF
  have hboundU : CochainComplex.minus U.Modules FU := by
    obtain ⟨b, hb⟩ := hbound
    letI := hb
    exact ⟨b, inferInstance⟩
  have hfreeU (i : ℤ) : SheafOfModules.IsFiniteFree (FU.X i) := by
    letI := hfree i
    let g := RingedSpace.opensRingedSiteHom j.toShHom
    letI : g.base.Final := CategoryTheory.final_of_representablyFlat g.base
    change SheafOfModules.IsFiniteFree (g.modulePullback.obj (F.X i))
    infer_instance
  have htermsU (i : ℤ) : SheafOfModules.IsFiniteLocallyFree (FU.X i) := by
    letI := hfreeU i
    infer_instance
  have hFlatU : HomologicalComplex.IsTermwiseFlat FU :=
    (RingedSpace.CochainComplex.isTermwiseFlat_iff FU).2 (fun i => by
      letI := htermsU i
      infer_instance)
  have hTorU : RingedSpace.HasTorAmplitudeGE (DerivedCategory.Q.obj FU) a :=
    (RingedSpace.torAmplitudeGE a).prop_of_iso eFU.symm hTorE
  letI : (DerivedCategory.Q.obj FU).IsGE a := DerivedCategory.TStructure.t.isGE_of_iso eFU.symm a
  letI : FU.IsGE a := (DerivedCategory.isGE_Q_obj_iff FU a).1 inferInstance
  let L := FU.cycles r
  have hL : L.IsFiniteLocallyFree :=
    restricted_boundaries_isFiniteLocallyFree (U := U) FU a hboundU htermsU hFlatU hTorU r hr
  have hvan : Subsingleton (DerivedCategory.Q.obj FU ⟶
      ((DerivedCategory.singleFunctor U.Modules 0).obj L)⟦1-r⟧) := by
    refine ⟨fun f g => ?_⟩
    apply (cancel_epi eFU.inv).mp
    exact @Subsingleton.elim _ (hvanE L hL) _ _
  obtain ⟨e⟩ := FiniteFreeStabilization.nonempty_tail_biprod FU r
    (fun i hi => FU.exactAt_of_isGE a i (by omega)) hvan
  let T := ModuleDerived.PseudoCoherent.ExtensionStep.finiteFreeTail F r
  refine ⟨F, L, hL,
    H.obj.mapDerivedCategoryFactors.app T ≪≫
      DerivedCategory.Q.mapIso (FiniteFreeStabilization.tailMapIso H.obj F r) ≪≫
      e ≪≫ biprod.mapIso (Iso.refl _) eFU, hbound, hfree, ?_⟩
  exact RingedSpace.ModuleDerived.isPerfect_Q_obj_of_boundedFiniteFree T
    (FiniteFreeStabilization.tail_boundedFiniteFree F r hbound hfree)

/-- A perfect derived module on a quasi-compact open subscheme of an affine scheme becomes the
restriction of a perfect derived module after adjoining a shifted finite locally free module. -/
theorem exists_finiteLocallyFree_biprod_extension {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E : RingedSpace.ModuleDerived U.toRingedSpace)
    (hE : RingedSpace.ModuleDerived.IsPerfect E) :
    ∃ (r : ℤ) (F : U.Modules) (hF : F.IsFiniteLocallyFree)
      (P : RingedSpace.ModuleDerived X.toRingedSpace)
      (e : (exactPullback j.toShHom).mapDerivedCategory.obj P ≅
        ((DerivedCategory.singleFunctor U.toRingedSpace.Modules 0).obj F)⟦-r⟧ ⊞ E),
      RingedSpace.ModuleDerived.IsPerfect P := by
  letI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace j
  letI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated j
  letI : DerivedCategory.DerivedTensor.Right.Has (C := U.Modules) :=
    Scheme.Modules.hasDerivedTensorRight U
  letI : U.IsSeparated := ⟨by
    rw [← terminal.comp_from j]
    infer_instance⟩
  obtain ⟨M, eM, hM⟩ := hE
  obtain ⟨a, ha⟩ := RingedSpace.ModuleDerived.exists_uniform_strictlyPerfectLowerBound M hM
  obtain ⟨s, hs⟩ := exists_finite_affineOpen_cover U
  -- This cutoff is computed from the supplied models and the finite affine cover,
  -- before the finite free extension or its boundary coefficient is constructed.
  let r : ℤ := a - (s.card : ℤ) - 1
  have hr : r < a := by dsimp [r]; omega
  have hn : (s.card : ℤ) - a < 1 - r := by dsimp [r]; omega
  have hTor : RingedSpace.HasTorAmplitudeGE E a :=
    (RingedSpace.torAmplitudeGE a).prop_of_iso eM.symm
      (RingedSpace.ModuleDerived.hasTorAmplitudeGE_of_strictlyPerfectLowerBound M a ha)
  obtain ⟨K, F, hF, e, hbound, hfree, hP⟩ :=
    exists_finiteFreeTail_biprod_extension_of_bounds j E ⟨M, eM, hM⟩ a r hr hTor (fun F hF => by
      letI := hF
      have hv := hom_shiftedSingle_subsingleton_of_strictlyPerfectLowerBound
        M a ha s hs F (1 - r) hn
      exact ⟨fun f g => (cancel_epi eM.inv).mp
        (@Subsingleton.elim _ hv (eM.inv ≫ f) (eM.inv ≫ g))⟩)
  exact ⟨r, F, hF,
    DerivedCategory.Q.obj (ModuleDerived.PseudoCoherent.ExtensionStep.finiteFreeTail K r), e, hP⟩

namespace TensorFactorization

open RingedSpace

open RingedSpace.ModuleDerived RingedSpace.ModuleDerived.Koszul
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed

attribute [local instance] RingedSpace.modulePullbackDerived.opensSiteMonoidal

local instance actualClosed (X : RingedSpace.{u}) : MonoidalClosed (ModuleDerived X) :=
  InternalHom.monoidalClosed X

/-- Transport the specified powered ideal tower along the canonical affine chart.
No representative or inverse equivalence is chosen from an existence assertion. -/
abbrev idealSystem (X : Scheme.{u}) [IsAffine X] {r : ℕ} (f : Fin r → Γ(X, ⊤)) :=
  KoszulComplex.PowerTower.derivedIdealSystem f ⋙ affineDerivedTilde Γ(X, ⊤) ⋙
    RingedSpace.modulePullbackDerived X.isoSpec.hom.toShHom

/-- The transported ideal-to-unit map, normalized by the actual tilde/unit
comparison and the monoidal unit of pullback. -/
def idealToUnit (X : Scheme.{u}) [IsAffine X] {r : ℕ}
    (f : Fin r → Γ(X, ⊤)) (n : ℕ) :
    (idealSystem X f).obj (Opposite.op n) ⟶ 𝟙_ (ModuleDerived X.toRingedSpace) :=
  let F := RingedSpace.modulePullbackDerived X.isoSpec.hom.toShHom
  F.map (poweredIdealToUnit f n) ≫
    (F.mapIso (affineUnitDerivedStructureSheafIso _ ≪≫ structureSheafUnitIso _)).hom ≫
      (Functor.Monoidal.εIso F).inv

/-- Arbitrary tower transitions commute with the specified augmentation. -/
theorem idealToUnit_transition (X : Scheme.{u}) [IsAffine X] {r : ℕ}
    (f : Fin r → Γ(X, ⊤)) {i j : ℕᵒᵖ} (g : i ⟶ j) :
    (idealSystem X f).map g ≫ idealToUnit X f j.unop = idealToUnit X f i.unop := by
  let a : KoszulComplex.PowerTower.derivedIdealSystem f ⋙ affineDerivedTilde Γ(X, ⊤) ⟶
      (Functor.const ℕᵒᵖ).obj (affineUnitDerived Γ(X, ⊤)) :=
    NatTrans.ofOpSequence (poweredIdealToUnit f) (fun n => by
      change (affineDerivedTilde Γ(X, ⊤)).map
          ((KoszulComplex.PowerTower.derivedIdealSystem f).map
            (homOfLE (Nat.le_add_right n 1)).op) ≫
          poweredIdealToUnit f n = poweredIdealToUnit f (n + 1) ≫ 𝟙 _
      simpa only [KoszulComplex.PowerTower.derivedIdealSystem,
        Functor.ofOpSequence_map_homOfLE_succ, Category.comp_id] using
        poweredIdealToUnit_naturality f n)
  have h := a.naturality g
  change (affineDerivedTilde Γ(X, ⊤)).map
      ((KoszulComplex.PowerTower.derivedIdealSystem f).map g) ≫
        poweredIdealToUnit f j.unop = poweredIdealToUnit f i.unop ≫ 𝟙 _ at h
  rw [Category.comp_id] at h
  dsimp only [idealSystem, Functor.comp_map, idealToUnit]
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, h, Category.assoc]

/-- Finite powered ideal stages are bounded finite projective complexes after
sheafification and transport along the canonical affine chart. -/
theorem idealStage_isPerfect (X : Scheme.{u}) [IsAffine X] {r : ℕ}
    (f : Fin r → Γ(X, ⊤)) (n : ℕ) :
    IsPerfect ((idealSystem X f).obj (Opposite.op n)) := by
  exact RingedSpace.modulePullbackDerived_isPerfect X.isoSpec.hom.toShHom _
    (poweredIdealStage_isPerfect f n)

/-- Local Koszul contraction makes this particular augmentation invertible on
any open with the stated principal-open image; the empty family is allowed. -/
theorem idealToUnit_restrict_isIso {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] {r : ℕ} (f : Fin r → Γ(X, ⊤))
    (hcover : Set.range j = ⋃ i, (X.basicOpen (f i) : Set X)) (n : ℕ) :
    IsIso ((RingedSpace.modulePullbackDerived j.toShHom).map (idealToUnit X f n)) := sorry

/-- The exact model supplies additivity for total pullback along an open immersion. -/
local instance pullbackAdditive {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (RingedSpace.modulePullbackDerived j.toShHom).Additive := by
  letI : PreservesFiniteLimits (RingedSpace.Hom.pullback j.toShHom) :=
    (OpenImmersion.exactPullback j).property.1
  letI : PreservesFiniteColimits (RingedSpace.Hom.pullback j.toShHom) :=
    (OpenImmersion.exactPullback j).property.2
  exact Functor.additive_of_iso (RingedSpace.modulePullbackDerivedExactIso j.toShHom)

/-- Restriction of a stage morphism, using the unique inverse of its specified
augmentation. This is the affine-chart transport of the 08DD stage comparison. -/
def stageComparison {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] {r : ℕ} (f : Fin r → Γ(X, ⊤))
    (hcover : Set.range j = ⋃ i, (X.basicOpen (f i) : Set X))
    (M : ModuleDerived X.toRingedSpace) (n : ℕ) :
    AddCommGrpCat.of ((idealSystem X f).obj (Opposite.op n) ⟶ M) ⟶
      AddCommGrpCat.of
        ((RingedSpace.modulePullbackDerived j.toShHom).obj (𝟙_ _) ⟶
          (RingedSpace.modulePullbackDerived j.toShHom).obj M) := by
  let R := RingedSpace.modulePullbackDerived j.toShHom
  letI := idealToUnit_restrict_isIso j f hcover n
  exact AddCommGrpCat.ofHom R.mapAddHom ≫
    AddCommGrpCat.ofHom (Preadditive.leftComp _ (inv (R.map (idealToUnit X f n))))

/-- The general affine-stage comparisons retain all transition compatibility. -/
theorem stageComparison_naturality {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] {r : ℕ} (f : Fin r → Γ(X, ⊤))
    (hcover : Set.range j = ⋃ i, (X.basicOpen (f i) : Set X))
    (M : ModuleDerived X.toRingedSpace) {e e' : (ℕᵒᵖ)ᵒᵖ} (g : e ⟶ e') :
    (homDiagram (idealSystem X f) M).map g ≫ stageComparison j f hcover M e'.unop.unop =
      stageComparison j f hcover M e.unop.unop := by
  let R := RingedSpace.modulePullbackDerived j.toShHom
  letI := idealToUnit_restrict_isIso j f hcover e.unop.unop
  letI := idealToUnit_restrict_isIso j f hcover e'.unop.unop
  have ht : R.map ((idealSystem X f).map g.unop) ≫
      R.map (idealToUnit X f e.unop.unop) = R.map (idealToUnit X f e'.unop.unop) := by
    rw [← R.map_comp, idealToUnit_transition]
  have hi : inv (R.map (idealToUnit X f e'.unop.unop)) ≫
      R.map ((idealSystem X f).map g.unop) =
        inv (R.map (idealToUnit X f e.unop.unop)) := by
    apply (cancel_mono (R.map (idealToUnit X f e.unop.unop))).mp
    simp only [Category.assoc, ht, IsIso.inv_hom_id]
  ext x
  change inv (R.map (idealToUnit X f e'.unop.unop)) ≫
    R.map ((idealSystem X f).map g.unop ≫ x) =
      inv (R.map (idealToUnit X f e.unop.unop)) ≫ R.map x
  rw [R.map_comp, ← Category.assoc, hi]

/-- The colimit comparison is specified by restriction on every powered stage. -/
def homColimitComparison {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] {r : ℕ} (f : Fin r → Γ(X, ⊤))
    (hcover : Set.range j = ⋃ i, (X.basicOpen (f i) : Set X))
    (M : ModuleDerived X.toRingedSpace) :
    colimit (homDiagram (idealSystem X f) M) ⟶
      AddCommGrpCat.of
        ((RingedSpace.modulePullbackDerived j.toShHom).obj (𝟙_ _) ⟶
          (RingedSpace.modulePullbackDerived j.toShHom).obj M) :=
  colimit.desc _ (Cocone.mk _
    { app e := stageComparison j f hcover M e.unop.unop
      naturality _ _ g := by
        simpa using stageComparison_naturality j f hcover M g })

/-- Stacks 08DD, transported along `X.isoSpec` and the native isomorphism of
an open immersion with its image. The comparison itself is fixed above. -/
theorem homColimitComparison_isIso {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] {r : ℕ} (f : Fin r → Γ(X, ⊤))
    (hcover : Set.range j = ⋃ i, (X.basicOpen (f i) : Set X))
    (M : DerivedCategory.CohomologyIn (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace)) :
    IsIso (homColimitComparison j f hcover M.obj) := sorry

/-- A given local unit morphism has a stage representative with its actual
restriction square. The stage witness is eliminated only inside this proposition. -/
theorem exists_stage_lift {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] {r : ℕ} (f : Fin r → Γ(X, ⊤))
    (hcover : Set.range j = ⋃ i, (X.basicOpen (f i) : Set X))
    (M : DerivedCategory.CohomologyIn (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (s : (RingedSpace.modulePullbackDerived j.toShHom).obj (𝟙_ _) ⟶
      (RingedSpace.modulePullbackDerived j.toShHom).obj M.obj) :
    ∃ (n : ℕ) (ξ : (idealSystem X f).obj (Opposite.op n) ⟶ M.obj),
      (RingedSpace.modulePullbackDerived j.toShHom).map (idealToUnit X f n) ≫ s =
        (RingedSpace.modulePullbackDerived j.toShHom).map ξ := by
  let R := RingedSpace.modulePullbackDerived j.toShHom
  letI : PreservesFilteredColimitsOfSize.{0, 0} (CategoryTheory.forget AddCommGrpCat.{u + 1}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  let c := homColimitComparison j f hcover M.obj
  letI := homColimitComparison_isIso j f hcover M
  obtain ⟨e, ξ, hξ⟩ := Concrete.colimit_exists_rep (homDiagram (idealSystem X f) M.obj)
    ((inv c) s)
  have hc : colimit.ι (homDiagram (idealSystem X f) M.obj) e ≫ c =
      stageComparison j f hcover M.obj e.unop.unop := colimit.ι_desc _ _
  have h : stageComparison j f hcover M.obj e.unop.unop ξ = s := by
    calc
      _ = c ((colimit.ι (homDiagram (idealSystem X f) M.obj) e) ξ) :=
        (congrArg (fun t => t ξ) hc).symm
      _ = c ((inv c) s) := congrArg (fun x => c x) hξ
      _ = s := by
        change (inv c ≫ c) s = s
        rw [IsIso.inv_hom_id]
        rfl
  letI := idealToUnit_restrict_isIso j f hcover e.unop.unop
  change inv (R.map (idealToUnit X f e.unop.unop)) ≫ R.map ξ = s at h
  refine ⟨e.unop.unop, ξ, ?_⟩
  change R.map (idealToUnit X f e.unop.unop) ≫ s = R.map ξ
  rw [← h]
  simp

/-- The local section associated to a morphism uses the canonical RHom pullback
comparison, not an arbitrary comparison isomorphism. -/
def localSection {X U : Scheme.{u}} (j : U ⟶ X)
    (E E' : ModuleDerived X.toRingedSpace) (hE : IsPerfect E)
    (α : (RingedSpace.modulePullbackDerived j.toShHom).obj E ⟶
      (RingedSpace.modulePullbackDerived j.toShHom).obj E') :
    (RingedSpace.modulePullbackDerived j.toShHom).obj (𝟙_ _) ⟶
      (RingedSpace.modulePullbackDerived j.toShHom).obj ((InternalHom.targetFunctor _ E).obj E') := by
  let R := RingedSpace.modulePullbackDerived j.toShHom
  letI := RingedSpace.modulePullbackDerived.InternalHom.isIso_of_isPerfect j.toShHom hE
    (M := E')
  exact (Functor.Monoidal.εIso R).inv ≫
    curry ((ρ_ (R.obj E)).hom ≫ α) ≫
      inv (RingedSpace.modulePullbackDerived.InternalHom.comparison j.toShHom E E')

/-- Naturality of tensor evaluation turns the representative's unit square into
its tensor square. This statement has no existential objects or factorization hypothesis. -/
theorem evaluation_square {X U : Scheme.{u}} (j : U ⟶ X)
    (E E' I : ModuleDerived X.toRingedSpace) (hE : IsPerfect E)
    (ε : I ⟶ 𝟙_ _) (ξ : I ⟶ (InternalHom.targetFunctor _ E).obj E')
    (α : (RingedSpace.modulePullbackDerived j.toShHom).obj E ⟶
      (RingedSpace.modulePullbackDerived j.toShHom).obj E')
    (hξ : (RingedSpace.modulePullbackDerived j.toShHom).map ε ≫
      localSection j E E' hE α = (RingedSpace.modulePullbackDerived j.toShHom).map ξ) :
    (RingedSpace.modulePullbackDerived j.toShHom).map (E ◁ ε ≫ (ρ_ E).hom) ≫ α =
      (RingedSpace.modulePullbackDerived j.toShHom).map
        (E ◁ ξ ≫ InternalHom.tensorEvaluation _ E E') := by
  let R := RingedSpace.modulePullbackDerived j.toShHom
  let H := (InternalHom.targetFunctor X.toRingedSpace E).obj E'
  let c := RingedSpace.modulePullbackDerived.InternalHom.comparison j.toShHom E E'
  letI := RingedSpace.modulePullbackDerived.InternalHom.isIso_of_isPerfect j.toShHom hE
    (M := E')
  have hs : localSection j E E' hE α ≫ c =
      (Functor.Monoidal.εIso R).inv ≫ curry ((ρ_ (R.obj E)).hom ≫ α) := by
    simp [localSection, c, R, Category.assoc]
  have hu : R.obj E ◁ (Functor.Monoidal.εIso R).inv ≫ (ρ_ (R.obj E)).hom =
      Functor.LaxMonoidal.μ R E (𝟙_ _) ≫ R.map (ρ_ E).hom := by
    rw [Functor.LaxMonoidal.right_unitality R E]
    simp only [← Functor.Monoidal.εIso_hom, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have heval : (ihom.ev E).app E' = InternalHom.tensorEvaluation X.toRingedSpace E E' :=
    InternalHom.tensorAdjunction_counit X.toRingedSpace E E'
  have hev : R.obj E ◁ localSection j E E' hE α ≫
      Functor.LaxMonoidal.μ R E H ≫ R.map (InternalHom.tensorEvaluation _ E E') =
        Functor.LaxMonoidal.μ R E (𝟙_ _) ≫ R.map (ρ_ E).hom ≫ α := by
    rw [← heval]
    change R.obj E ◁ localSection j E E' hE α ≫
      Functor.LaxMonoidal.InternalHom.evaluation R E E' = _
    rw [← Functor.LaxMonoidal.InternalHom.comparison_ev]
    rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hs]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← uncurry_eq, uncurry_curry, ← Category.assoc, hu, Category.assoc]
  apply (cancel_epi (Functor.Monoidal.μIso R E I).hom).mp
  simp only [Functor.map_comp, Category.assoc]
  change Functor.LaxMonoidal.μ R E I ≫ R.map (E ◁ ε) ≫ R.map (ρ_ E).hom ≫ α =
    Functor.LaxMonoidal.μ R E I ≫ R.map (E ◁ ξ) ≫
      R.map (InternalHom.tensorEvaluation _ E E')
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, ← hev]
  simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  exact congrArg (fun t => (R.obj E ◁ t ≫ Functor.LaxMonoidal.μ R E H) ≫
    R.map (InternalHom.tensorEvaluation _ E E')) hξ

/-- A strong monoidal functor sends tensoring with a locally invertible unit
map to an invertible map. -/
theorem tensorToUnit_isIso {X U : Scheme.{u}} (j : U ⟶ X)
    (E I : ModuleDerived X.toRingedSpace) (ε : I ⟶ 𝟙_ _)
    (hε : IsIso ((RingedSpace.modulePullbackDerived j.toShHom).map ε)) :
    IsIso ((RingedSpace.modulePullbackDerived j.toShHom).map (E ◁ ε ≫ (ρ_ E).hom)) := by
  let R := RingedSpace.modulePullbackDerived j.toShHom
  letI := hε
  have heq : R.map (E ◁ ε ≫ (ρ_ E).hom) =
      (Functor.Monoidal.μIso R E I).inv ≫ R.obj E ◁ R.map ε ≫
        (Functor.Monoidal.μIso R E (𝟙_ _)).hom ≫ R.map (ρ_ E).hom := by
    rw [R.map_comp]
    rw [Iso.eq_inv_comp]
    simpa using congrArg (fun t => t ≫ R.map (ρ_ E).hom)
      (Functor.LaxMonoidal.μ_natural_right R E ε).symm
  rw [heq]
  infer_instance

end TensorFactorization

/-- A morphism from the restriction of a perfect derived module to the restriction of an
arbitrary derived module over a quasi-compact open of an affine scheme factors through a
perfect tensor product whose map to the source becomes an isomorphism after restriction. -/
theorem exists_tensorFactorization_of_isPerfect {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (E E' : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
    (hE : RingedSpace.ModuleDerived.IsPerfect E.obj)
    (α : (OpenImmersion.pullback j).obj E ⟶ (OpenImmersion.pullback j).obj E') :
    ∃ (I : DerivedCategory.CohomologyIn
        (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace))
      (hI : RingedSpace.ModuleDerived.IsPerfect I.obj)
      (hEI : RingedSpace.ModuleDerived.IsPerfect (tensorObj E I).obj)
      (β : tensorObj E I ⟶ E) (γ : tensorObj E I ⟶ E'),
      IsIso ((OpenImmersion.pullback j).map β) ∧
        (OpenImmersion.pullback j).map β ≫ α =
          (OpenImmersion.pullback j).map γ := by
  classical
  let R := RingedSpace.modulePullbackDerived j.toShHom
  letI : PreservesFiniteLimits (RingedSpace.Hom.pullback j.toShHom) :=
    (OpenImmersion.exactPullback j).property.1
  letI : PreservesFiniteColimits (RingedSpace.Hom.pullback j.toShHom) :=
    (OpenImmersion.exactPullback j).property.2
  let e := RingedSpace.modulePullbackDerivedExactIso j.toShHom
  let α' : R.obj E.obj ⟶ R.obj E'.obj :=
    (e.app E.obj).inv ≫ α.hom ≫ (e.app E'.obj).hom
  obtain ⟨s, hs, hcover⟩ :=
    ModuleDerived.PseudoCoherent.FiniteFreeStep.exists_finite_basicOpen_cover j
  letI := hs.fintype
  let f : Fin (Fintype.card s) → Γ(X, ⊤) := fun i => ((Fintype.equivFin s).symm i).val
  have hf : Set.range j = ⋃ i, (X.basicOpen (f i) : Set X) := by
    rw [hcover]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨a, ha, hx⟩
      refine ⟨(Fintype.equivFin s) ⟨a, ha⟩, ?_⟩
      simpa [f] using hx
    · rintro ⟨i, hx⟩
      exact ⟨f i, ((Fintype.equivFin s).symm i).property, hx⟩
  let M : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨(RingedSpace.ModuleDerived.InternalHom.targetFunctor _ E.obj).obj E'.obj,
      ModuleDerived.InternalHom.derivedQCoh_of_perfect
        (RingedSpace.ModuleDerived.InternalHom.monoidalClosed _) E.obj E' hE⟩
  obtain ⟨n, ξ, hξ⟩ := TensorFactorization.exists_stage_lift j f hf M
    (TensorFactorization.localSection j E.obj E'.obj hE α')
  let I : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨(TensorFactorization.idealSystem X f).obj (Opposite.op n),
      ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty
        (TensorFactorization.idealStage_isPerfect X f n).isPseudoCoherent⟩
  let ε := TensorFactorization.idealToUnit X f n
  let β : tensorObj E I ⟶ E :=
    ⟨(tensorObjIsoTensor E I).hom ≫ E.obj ◁ ε ≫ (ρ_ E.obj).hom⟩
  let γ : tensorObj E I ⟶ E' :=
    ⟨(tensorObjIsoTensor E I).hom ≫ E.obj ◁ ξ ≫
      RingedSpace.ModuleDerived.InternalHom.tensorEvaluation _ E.obj E'.obj⟩
  refine ⟨I, TensorFactorization.idealStage_isPerfect X f n,
    (hE.kFlatTensor (TensorFactorization.idealStage_isPerfect X f n)).of_iso
      (tensorObjIsoTensor E I).symm, β, γ, ?_, ?_⟩
  · have hε := TensorFactorization.idealToUnit_restrict_isIso j f hf n
    letI := TensorFactorization.tensorToUnit_isIso j E.obj I.obj ε hε
    haveI : IsIso (R.map β.hom) := by
      dsimp only [β]
      rw [Functor.map_comp]
      infer_instance
    have heq : (OpenImmersion.exactPullback j).mapDerivedCategory.map β.hom =
        (e.app (tensorObj E I).obj).hom ≫ R.map β.hom ≫ (e.app E.obj).inv := by
      calc
        _ = ((OpenImmersion.exactPullback j).mapDerivedCategory.map β.hom ≫
            (e.app E.obj).hom) ≫ (e.app E.obj).inv := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = ((e.app (tensorObj E I).obj).hom ≫ R.map β.hom) ≫
            (e.app E.obj).inv := congrArg (fun t => t ≫ (e.app E.obj).inv)
          (e.hom.naturality β.hom)
        _ = _ := Category.assoc _ _ _
    apply (isIso_iff_of_reflects_iso ((OpenImmersion.pullback j).map β)
      (DerivedCategory.cohomologyIn
        (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).ι).mp
    change IsIso ((OpenImmersion.exactPullback j).mapDerivedCategory.map β.hom)
    rw [heq]
    infer_instance
  · apply (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).ι.map_injective
    change (OpenImmersion.exactPullback j).mapDerivedCategory.map β.hom ≫ α.hom =
      (OpenImmersion.exactPullback j).mapDerivedCategory.map γ.hom
    apply (cancel_mono (e.app E'.obj).hom).mp
    have hw := TensorFactorization.evaluation_square j E.obj E'.obj I.obj hE ε ξ α' hξ
    have hw' : R.map β.hom ≫ α' = R.map γ.hom := by
      dsimp only [β, γ]
      simp only [Functor.map_comp, Category.assoc] at hw ⊢
      exact congrArg (fun t => R.map (tensorObjIsoTensor E I).hom ≫ t) hw
    have he : (e.app E.obj).hom ≫ α' = α.hom ≫ (e.app E'.obj).hom := by
      simp [α']
    calc
      ((OpenImmersion.exactPullback j).mapDerivedCategory.map β.hom ≫ α.hom) ≫
          (e.app E'.obj).hom =
        (OpenImmersion.exactPullback j).mapDerivedCategory.map β.hom ≫
          ((e.app E.obj).hom ≫ α') := by rw [Category.assoc, he]
      _ = ((OpenImmersion.exactPullback j).mapDerivedCategory.map β.hom ≫
          (e.app E.obj).hom) ≫ α' := (Category.assoc _ _ _).symm
      _ = ((e.app (tensorObj E I).obj).hom ≫ R.map β.hom) ≫ α' :=
        congrArg (fun t => t ≫ α') (e.hom.naturality β.hom)
      _ = (e.app (tensorObj E I).obj).hom ≫ R.map γ.hom := by
        rw [Category.assoc, hw']
      _ = (OpenImmersion.exactPullback j).mapDerivedCategory.map γ.hom ≫
          (e.app E'.obj).hom := (e.hom.naturality γ.hom).symm

/-- The cone of the endomorphism which is zero on one summand and the identity
on the complement retains exactly the first summand and its shift.
This proposition accepts an actual distinguished triangle and its specified arrow square. -/
theorem cone_of_complement_projector
    {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (A B : D) (T : CategoryTheory.Pretriangulated.Triangle D)
    (hT : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles)
    (e₁ : T.obj₁ ≅ A ⊞ B) (e₂ : T.obj₂ ≅ A ⊞ B)
    (hmap : T.mor₁ ≫ e₂.hom = e₁.hom ≫ biprod.map (0 : A ⟶ A) (𝟙 B)) :
    Nonempty (T.obj₃ ≅ A ⊞ A⟦(1 : ℤ)⟧) := by
  classical
  letI : Zero D := CategoryTheory.Limits.HasZeroObject.zero' D
  obtain ⟨C, i, p, h₀⟩ :=
    CategoryTheory.Pretriangulated.distinguished_cocone_triangle (0 : A ⟶ A)
  let T₀ := CategoryTheory.Pretriangulated.Triangle.mk (0 : A ⟶ A) i p
  obtain ⟨e₀, _, _⟩ := CategoryTheory.Pretriangulated.exists_iso_binaryBiproduct_of_distTriang
    T₀.rotate (CategoryTheory.Pretriangulated.rot_of_distTriang _ h₀) (by simp [T₀])
  let S := CategoryTheory.Pretriangulated.biproductTriangle T₀
    (CategoryTheory.Pretriangulated.contractibleTriangle B)
  have hS : S ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    CategoryTheory.Pretriangulated.biproductTriangle.distinguished h₀
      (CategoryTheory.Pretriangulated.contractible_distinguished B)
  obtain ⟨e, _, _⟩ := CategoryTheory.Pretriangulated.exists_iso_of_arrow_iso T S hT hS
    (Arrow.isoMk e₁ e₂ hmap.symm)
  exact ⟨(CategoryTheory.Pretriangulated.Triangle.π₃.mapIso e) ≪≫
    (isoBiprodZero (X := C) (isZero_zero D)).symm ≪≫ e₀⟩

/-- If `F` is a perfect derived module on a quasi-compact open subscheme of an affine scheme,
then `F ⊞ F⟦1⟧` extends to a perfect derived module on the ambient scheme. -/
theorem exists_biprod_shift_extension_of_isPerfect {X U : Scheme.{u}} [IsAffine X]
    (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (F : RingedSpace.ModuleDerived U.toRingedSpace)
    (hF : RingedSpace.ModuleDerived.IsPerfect F) :
    ∃ (P : RingedSpace.ModuleDerived X.toRingedSpace)
      (e : (exactPullback j.toShHom).mapDerivedCategory.obj P ≅ F ⊞ F⟦(1 : ℤ)⟧),
      RingedSpace.ModuleDerived.IsPerfect P := by
  obtain ⟨r, L, hL, P, eP, hP⟩ := exists_finiteLocallyFree_biprod_extension j F hF
  let B := ((DerivedCategory.singleFunctor U.toRingedSpace.Modules 0).obj L)⟦-r⟧
  let H := (exactPullback j.toShHom).mapDerivedCategory
  let e : H.obj P ≅ F ⊞ B := eP ≪≫ biprod.braiding _ _
  let Pq : DerivedCategory.CohomologyIn
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) :=
    ⟨P, Scheme.ModuleDerived.PseudoCoherent.derivedQuasiCoherentModuleProperty
      hP.isPseudoCoherent⟩
  let α : (OpenImmersion.pullback j).obj Pq ⟶ (OpenImmersion.pullback j).obj Pq :=
    ⟨e.hom ≫ biprod.map (0 : F ⟶ F) (𝟙 B) ≫ e.inv⟩
  obtain ⟨I, hI, hPI, β, γ, hβ, hw⟩ :=
    exists_tensorFactorization_of_isPerfect j Pq Pq hP α
  have hβ' : IsIso (H.map β.hom) := by
    letI := hβ
    change IsIso ((DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty U.toRingedSpace)).ι.map
        ((OpenImmersion.pullback j).map β))
    infer_instance
  letI := hβ'
  have hw' : H.map β.hom ≫
      (e.hom ≫ biprod.map (0 : F ⟶ F) (𝟙 B) ≫ e.inv) = H.map γ.hom :=
    congrArg (fun f => f.hom) hw
  obtain ⟨C, i, p, hC⟩ :=
    CategoryTheory.Pretriangulated.distinguished_cocone_triangle γ.hom
  let T := CategoryTheory.Pretriangulated.Triangle.mk γ.hom i p
  have hCP : RingedSpace.ModuleDerived.IsPerfect C :=
    RingedSpace.ModuleDerived.isPerfect_obj₃_of_distinguished_triangle T hC hPI hP
  obtain ⟨eC⟩ := cone_of_complement_projector F B (H.mapTriangle.obj T)
    (H.map_distinguished T hC) (asIso (H.map β.hom) ≪≫ e) e (by
      change H.map γ.hom ≫ e.hom =
        (H.map β.hom ≫ e.hom) ≫ biprod.map (0 : F ⟶ F) (𝟙 B)
      rw [← hw']
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact ⟨C, eC, hCP⟩

end AlgebraicGeometry.Scheme.DerivedQCoh
