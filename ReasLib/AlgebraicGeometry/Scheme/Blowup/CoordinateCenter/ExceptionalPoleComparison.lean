module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CoordinateCenter.GeneralLocalForms
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalTwist
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Blowup.CoordinateCenter

namespace PoleGluing

set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

open GeneralLocalForms Opposite TopologicalSpace

/-- Extend a specified morphism on an open basis by the sheaf condition.
Use `extendFromBasis_app` to compute, without reducing the sheaf-limit implementation. -/
@[irreducible]
def extendFromBasis {X : TopCat.{u}} {ι : Type u} {B : ι → Opens X}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hB : Opens.IsBasis (Set.range B))
    (α : (inducedFunctor B).op ⋙ F ⟶ (inducedFunctor B).op ⋙ G.1) : F ⟶ G.1 :=
  TopCat.Sheaf.restrictHomEquivHom F G hB α

/-- Basis extension has exactly the prescribed components. -/
theorem extendFromBasis_app {X : TopCat.{u}} {ι : Type u} {B : ι → Opens X}
    (F : TopCat.Presheaf AddCommGrpCat.{u} X) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hB : Opens.IsBasis (Set.range B))
    (α : (inducedFunctor B).op ⋙ F ⟶ (inducedFunctor B).op ⋙ G.1) (i : ι) :
    (extendFromBasis F G hB α).app (op (B i)) = α.app (op i) := by
  unfold extendFromBasis
  exact TopCat.Sheaf.extend_hom_app F G hB α i

private theorem pullback_ringedSpace_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RingedSpace.Hom.pullback f.toShHom = Scheme.Modules.pullback f := rfl

private theorem restrict_map_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M N : Y.Modules} (φ : M ⟶ N) (U : X.Opens) :
    ((Scheme.Modules.restrictFunctor f).map φ).app U = φ.app (f ''ᵁ U) := rfl

private theorem pullback_map_eq_of_restrict {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules} (φ : M ⟶ N)
    (ψ : (Scheme.Modules.pullback f).obj M ⟶ (Scheme.Modules.pullback f).obj N)
    (h : (Scheme.Modules.restrictFunctor f).map φ =
      (Scheme.Modules.restrictFunctorIsoPullback f).hom.app M ≫ ψ ≫
        (Scheme.Modules.restrictFunctorIsoPullback f).inv.app N) :
    (Scheme.Modules.pullback f).map φ = ψ := by
  let e := Scheme.Modules.restrictFunctorIsoPullback f
  apply (cancel_epi (e.hom.app M)).mp
  calc
    e.hom.app M ≫ (Scheme.Modules.pullback f).map φ =
        (Scheme.Modules.restrictFunctor f).map φ ≫ e.hom.app N :=
      (e.hom.naturality φ).symm
    _ = (e.hom.app M ≫ ψ ≫ e.inv.app N) ≫ e.hom.app N :=
      congrArg (fun k ↦ k ≫ e.hom.app N) h
    _ = e.hom.app M ≫ ψ := by
      simp only [Category.assoc, e.inv_hom_id_app, Category.comp_id]

/-- A compatible family on the basis, keeping its components as the specified maps. -/
@[irreducible]
def basisTransformation {X : TopCat.{u}} {ι : Type u} (B : ι → Opens X)
    (F G : TopCat.Presheaf AddCommGrpCat.{u} X)
    (c : ∀ p, F.obj (op (B p)) ⟶ G.obj (op (B p)))
    (h : ∀ (p q : (InducedCategory (Opens X) B)ᵒᵖ) (f : p ⟶ q),
      ((inducedFunctor B).op ⋙ F).map f ≫ c q.unop =
        c p.unop ≫ ((inducedFunctor B).op ⋙ G).map f) :
    (inducedFunctor B).op ⋙ F ⟶ (inducedFunctor B).op ⋙ G where
  app p := c p.unop
  naturality p q f := h p q f

/-- Taking a component of the basis transformation recovers the supplied component. -/
theorem basisTransformation_app {X : TopCat.{u}} {ι : Type u} (B : ι → Opens X)
    (F G : TopCat.Presheaf AddCommGrpCat.{u} X)
    (c : ∀ p, F.obj (op (B p)) ⟶ G.obj (op (B p)))
    (h : ∀ (p q : (InducedCategory (Opens X) B)ᵒᵖ) (f : p ⟶ q),
      ((inducedFunctor B).op ⋙ F).map f ≫ c q.unop =
        c p.unop ≫ ((inducedFunctor B).op ⋙ G).map f) (p : ι) :
    (basisTransformation B F G c h).app (op p) = c p := by
  unfold basisTransformation
  rfl

variable (R : Type u) [CommRing R] (m n : ℕ)
variable (π : Blowup (ambient R m n) (center R m n)) (a : ℕ)

abbrev Source : π.scheme.Modules :=
  Λ[a] Ω[(π.hom ≫ ambientStructure R m n).toShHom]

abbrev Target : π.scheme.Modules :=
  (Scheme.Modules.pullback π.hom).obj (Λ[a] Ω[(ambientStructure R m n).toShHom]) ⊗
    π.exceptionalTwist (n - 1)

/-- Images of opens in the specified polynomial charts, with no chosen chart inverses. -/
abbrev ChartIndex := Σ i : Fin n, (Spec (.of (Model R m n i))).Opens

def basisOpen (p : ChartIndex R m n) : π.scheme.Opens :=
  chartι R m n p.1 π ''ᵁ p.2

theorem iSup_chartRanges : (⨆ i : Fin n, (chartι R m n i π).opensRange) = ⊤ := by
  simpa only [GeneralLocalForms.chartι, Scheme.Hom.opensRange_comp,
    Scheme.Hom.opensRange_of_isIso, Scheme.Hom.image_top_eq_opensRange,
    Charts.chartOpen] using Charts.iSup_chartOpen (Coeff R m) n π

theorem cover_preimage (U : π.scheme.Opens) :
    U ≤ ⨆ i : Fin n, chartι R m n i π ''ᵁ (chartι R m n i π ⁻¹ᵁ U) := by
  intro x hx
  have ht : x ∈ ⨆ i : Fin n, (chartι R m n i π).opensRange := by
    rw [iSup_chartRanges]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ht
  exact Opens.mem_iSup.mpr ⟨i, by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact ⟨hi, hx⟩⟩

theorem isBasis : Opens.IsBasis (Set.range (basisOpen R m n π)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cover_preimage R m n π U hx)
  exact ⟨basisOpen R m n π ⟨i, chartι R m n i π ⁻¹ᵁ U⟩, ⟨_, rfl⟩, hi,
    Scheme.Hom.image_preimage_le _ U⟩

/-- The explicit numerator-and-twist map, expressed using restriction rather than pullback. -/
def localMap (i : Fin n) :
    (Source R m n π a).restrict (chartι R m n i π) ⟶
      (Target R m n π a).restrict (chartι R m n i π) :=
  (Scheme.Modules.restrictFunctorIsoPullback (chartι R m n i π)).hom.app _ ≫
    chartActualPoleMapToTwistedPullback R m n i π a ≫
      (Scheme.Modules.restrictFunctorIsoPullback (chartι R m n i π)).inv.app _

def basisComponent (p : ChartIndex R m n) :
    Γ(Source R m n π a, basisOpen R m n π p) ⟶
      Γ(Target R m n π a, basisOpen R m n π p) :=
  (localMap R m n π a p.1).app p.2

/-- Within a fixed chart, the specified pole map commutes with restriction to every open.
The remaining compatibility is the comparison between distinct charts. -/
theorem basisComponent_restrict (i : Fin n)
    {U V : (Spec (.of (Model R m n i))).Opens} (f : U ⟶ V) :
    (Source R m n π a).presheaf.map ((chartι R m n i π).opensFunctor.map f).op ≫
        basisComponent R m n π a ⟨i, U⟩ =
      basisComponent R m n π a ⟨i, V⟩ ≫
        (Target R m n π a).presheaf.map ((chartι R m n i π).opensFunctor.map f).op := by
  have h (M N : π.scheme.Modules)
      (φ : M.restrict (chartι R m n i π) ⟶ N.restrict (chartι R m n i π)) :
      M.presheaf.map ((chartι R m n i π).opensFunctor.map f).op ≫ φ.app U =
        φ.app V ≫ N.presheaf.map ((chartι R m n i π).opensFunctor.map f).op := by
    exact φ.mapPresheaf.naturality f.op
  exact h (Source R m n π a) (Target R m n π a) (localMap R m n π a i)

/-- Overlap compatibility of the specified pole maps, including restrictions inside each chart.
On the overlap, substitute y_j = y_i t_j and t'_k = t_k/t_j; the exceptional dual
generator changes by t_j^(-(n-1)), canceling the change in the cleared wedge numerator. -/
theorem basisComponent_naturality
    (p q : (InducedCategory π.scheme.Opens (basisOpen R m n π))ᵒᵖ) (f : p ⟶ q) :
    ((inducedFunctor (basisOpen R m n π)).op ⋙ (Source R m n π a).presheaf).map f ≫
        basisComponent R m n π a q.unop =
      basisComponent R m n π a p.unop ≫
        ((inducedFunctor (basisOpen R m n π)).op ⋙ (Target R m n π a).presheaf).map f :=
  sorry

/-- The actual local maps form a morphism on the chart-open basis. -/
def basisHom :
    (inducedFunctor (basisOpen R m n π)).op ⋙ (Source R m n π a).presheaf ⟶
      (inducedFunctor (basisOpen R m n π)).op ⋙ (Target R m n π a).presheaf :=
  basisTransformation (basisOpen R m n π)
    (Source R m n π a).presheaf (Target R m n π a).presheaf
    (basisComponent R m n π a) (basisComponent_naturality R m n π a)

/-- Sheaf gluing of the specified local morphisms, via mathlib's basis restriction equivalence. -/
def presheafMap : (Source R m n π a).presheaf ⟶ (Target R m n π a).presheaf :=
  extendFromBasis (Source R m n π a).presheaf
    ⟨(Target R m n π a).presheaf, (Target R m n π a).isSheaf⟩
    (isBasis R m n π) (basisHom R m n π a)

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency true in
theorem presheafMap_app (p : ChartIndex R m n) :
    (presheafMap R m n π a).app (op (basisOpen R m n π p)) =
      basisComponent R m n π a p := by
  unfold presheafMap
  calc
    _ = (basisHom R m n π a).app (op p) :=
      extendFromBasis_app (Source R m n π a).presheaf
        ⟨(Target R m n π a).presheaf, (Target R m n π a).isSheaf⟩
        (isBasis R m n π) (basisHom R m n π a) p
    _ = basisComponent R m n π a p := by
      unfold basisHom
      exact basisTransformation_app (basisOpen R m n π)
        (Source R m n π a).presheaf (Target R m n π a).presheaf
        (basisComponent R m n π a) (basisComponent_naturality R m n π a) p

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem basisComponent_smul (p : ChartIndex R m n)
    (r : Γ(π.scheme, basisOpen R m n π p))
    (x : Γ(Source R m n π a, basisOpen R m n π p)) :
    basisComponent R m n π a p (r • x) = r • basisComponent R m n π a p x := by
  change ((Target R m n π a).restrictAppIso (chartι R m n p.1 π) p.2).hom
      ((localMap R m n π a p.1).app p.2
        (((Source R m n π a).restrictAppIso (chartι R m n p.1 π) p.2).inv (r • x))) = _
  rw [Scheme.Modules.smul_restrictAppIso_inv_apply, Scheme.Modules.Hom.app_smul,
    Scheme.Modules.smul_restrictAppIso_hom_apply, Iso.hom_inv_id_apply]
  rfl

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem presheafMap_smul (U : π.scheme.Opens) (r : Γ(π.scheme, U))
    (x : Γ(Source R m n π a, U)) :
    (presheafMap R m n π a).app (op U) (r • x) =
      r • (presheafMap R m n π a).app (op U) x := by
  apply (show TopCat.Sheaf AddCommGrpCat π.scheme.toTopCat from
    ⟨(Target R m n π a).presheaf, (Target R m n π a).isSheaf⟩).eq_of_locally_eq'
      (fun i : Fin n ↦ chartι R m n i π ''ᵁ (chartι R m n i π ⁻¹ᵁ U)) U
      (fun i ↦ homOfLE (Scheme.Hom.image_preimage_le _ U)) (cover_preimage R m n π U)
  intro i
  rw [Scheme.Modules.map_smul, ← NatTrans.naturality_apply,
    ← NatTrans.naturality_apply, Scheme.Modules.map_smul]
  rw [show (presheafMap R m n π a).app
      (op (chartι R m n i π ''ᵁ (chartι R m n i π ⁻¹ᵁ U))) =
        basisComponent R m n π a ⟨i, chartι R m n i π ⁻¹ᵁ U⟩ from
      presheafMap_app R m n π a ⟨i, chartι R m n i π ⁻¹ᵁ U⟩]
  exact basisComponent_smul R m n π a _ _ _

/-- The global O-linear map obtained by sheaf gluing, with its data fixed chart by chart. -/
def map : Source R m n π a ⟶ Target R m n π a :=
  ⟨PresheafOfModules.homMk (presheafMap R m n π a)
    (fun U r x ↦ presheafMap_smul R m n π a U.unop r x)⟩

set_option maxHeartbeats 1600000 in
theorem map_app (p : ChartIndex R m n) :
    (map R m n π a).app (basisOpen R m n π p) = basisComponent R m n π a p := by
  ext x
  exact ConcreteCategory.congr_hom (presheafMap_app R m n π a p) x

set_option maxHeartbeats 1600000 in
/-- Pulling the glued map back to an actual chart recovers its specified local pole map. -/
theorem map_pullback (i : Fin n) :
    (Scheme.Modules.pullback (chartι R m n i π)).map (map R m n π a) =
      chartActualPoleMapToTwistedPullback R m n i π a := by
  refine pullback_map_eq_of_restrict (chartι R m n i π)
    (M := Source R m n π a) (N := Target R m n π a) (map R m n π a)
    (chartActualPoleMapToTwistedPullback R m n i π a) ?_
  change (Scheme.Modules.restrictFunctor (chartι R m n i π)).map (map R m n π a) =
    localMap R m n π a i
  apply Scheme.Modules.hom_ext
  intro U
  rw [restrict_map_app (chartι R m n i π)
    (M := Source R m n π a) (N := Target R m n π a) (map R m n π a) U]
  exact map_app R m n π a ⟨i, U⟩

set_option maxHeartbeats 1600000 in
/-- The actual coordinate-chart pullbacks jointly detect equality of module morphisms. -/
theorem hom_ext {M N : π.scheme.Modules} {f g : M ⟶ N}
    (h : ∀ i : Fin n,
      (Scheme.Modules.pullback (chartι R m n i π)).map f =
        (Scheme.Modules.pullback (chartι R m n i π)).map g) : f = g := by
  apply (Scheme.Modules.toPresheaf π.scheme).map_injective
  apply TopCat.Sheaf.hom_ext M.presheaf ⟨N.presheaf, N.isSheaf⟩ (isBasis R m n π)
  intro p
  let e := Scheme.Modules.restrictFunctorIsoPullback (chartι R m n p.1 π)
  have hr : (Scheme.Modules.restrictFunctor (chartι R m n p.1 π)).map f =
      (Scheme.Modules.restrictFunctor (chartι R m n p.1 π)).map g := by
    apply (cancel_mono (e.hom.app N)).mp
    rw [e.hom.naturality, e.hom.naturality, h p.1]
  exact congrArg (fun k ↦ k.app p.2) hr

end PoleGluing

/-- The canonical comparison from differential forms on a coordinate-center blowup to pulled-back
forms twisted by the exceptional divisor. It glues the explicit local cleared-wedge maps. -/
noncomputable def exceptionalPoleComparison
    (R : Type u) [CommRing R] (m n : ℕ) [NeZero n]
    (π : Blowup
      (Spec (.of (MvPolynomial (Fin n) (MvPolynomial (Fin m) R))))
      (Scheme.idealSheafDataOfIdealOnSpec
        (MvPolynomial.idealOfVars (Fin n) (MvPolynomial (Fin m) R))))
    (a : ℕ) :
    (Λ[a] Ω[(π.hom ≫ Spec.map
      (CommRingCat.ofHom
        (algebraMap R (MvPolynomial (Fin n) (MvPolynomial (Fin m) R))))).toShHom]) ⟶
      (Scheme.Modules.pullback π.hom).obj
          (Λ[a] Ω[(Spec.map
            (CommRingCat.ofHom
              (algebraMap R
                (MvPolynomial (Fin n) (MvPolynomial (Fin m) R))))).toShHom]) ⊗
        π.exceptionalTwist (n - 1) :=
  PoleGluing.map R m n π a

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2048 in
set_option backward.isDefEq.respectTransparency false in
/-- The differential-form comparison followed by the exceptional-pole comparison is induced by
the canonical inclusion into the exceptional twist. -/
theorem formComparison_exceptionalPoleComparison
    (R : Type u) [CommRing R] (m n : ℕ) [NeZero n]
    (π : Blowup
      (Spec (.of (MvPolynomial (Fin n) (MvPolynomial (Fin m) R))))
      (Scheme.idealSheafDataOfIdealOnSpec
        (MvPolynomial.idealOfVars (Fin n) (MvPolynomial (Fin m) R))))
    (a : ℕ) :
    Scheme.RelativeDifferentials.formComparison
          (CommSq.mk (Category.comp_id _).symm) a ≫
        exceptionalPoleComparison R m n π a =
      ((ρ_ ((Scheme.Modules.pullback π.hom).obj
        (Λ[a] Ω[(Spec.map
            (CommRingCat.ofHom
              (algebraMap R
                (MvPolynomial (Fin n) (MvPolynomial (Fin m) R))))).toShHom]))).inv ≫
        tensorHom (𝟙 _)
          ((RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
            π.exceptionalTwistSectionHom (n - 1))) := by
  apply PoleGluing.hom_ext R m n π
  intro i
  rw [Functor.map_comp]
  change (Scheme.Modules.pullback (GeneralLocalForms.chartι R m n i π)).map
      (Scheme.RelativeDifferentials.formComparison
        (CommSq.mk (Category.comp_id _).symm) a) ≫
    (Scheme.Modules.pullback (GeneralLocalForms.chartι R m n i π)).map
      (PoleGluing.map R m n π a) = _
  rw [PoleGluing.map_pullback]
  dsimp only [GeneralLocalForms.chartActualPoleMapToTwistedPullback]
  rw [← Category.assoc, GeneralLocalForms.formComparison_chartActualPoleMap]
  let f := GeneralLocalForms.chartι R m n i π
  let F := Scheme.Modules.pullback f
  let M := (Scheme.Modules.pullback π.hom).obj
    (Λ[a] Ω[(GeneralLocalForms.ambientStructure R m n).toShHom])
  let s : (𝟙_ π.scheme.Modules) ⟶ π.exceptionalTwist (n - 1) :=
    (RingedSpace.unitIsoTensorUnit π.scheme.toRingedSpace).inv ≫
      π.exceptionalTwistSectionHom (n - 1)
  have ht : (ρ_ (F.obj M)).inv ≫
        tensorHom (𝟙 _) ((Scheme.Modules.pullbackUnitIso f).inv ≫ F.map s) ≫
          (Scheme.Modules.pullbackTensorIso f M (π.exceptionalTwist (n - 1))).inv =
      F.map ((ρ_ M).inv ≫ tensorHom (𝟙 _) s) := by
    change (ρ_ (F.obj M)).inv ≫
        tensorHom (𝟙 _) (Functor.LaxMonoidal.ε F ≫ F.map s) ≫
          Functor.LaxMonoidal.μ F M (π.exceptionalTwist (n - 1)) = _
    simp only [id_tensorHom, whiskerLeft_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural_right,
      Functor.LaxMonoidal.right_unitality_inv_assoc, Functor.map_comp]
  simpa only [s, F, M, f, GeneralLocalForms.ambientStructure, PoleGluing.Target,
    PoleGluing.pullback_ringedSpace_eq,
    Functor.map_comp, Category.assoc] using ht

end AlgebraicGeometry.Blowup.CoordinateCenter
