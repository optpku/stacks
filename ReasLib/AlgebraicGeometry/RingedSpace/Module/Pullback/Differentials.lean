module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback comparison for relative differentials on ringed spaces

A commutative square of ringed spaces makes the pulled universal differential on the upper-left
structure sheaf into a relative derivation.  Its universal pullback descent is the comparison
morphism on relative differentials.  This specialization keeps the ringed-space notation visible
while reusing the site-generic derivation and adjunction infrastructure.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.Differentials

variable {X X' S S' : RingedSpace.{u}}
variable {f : X' ⟶ X} {g : S' ⟶ S} {h : X ⟶ S} {h' : X' ⟶ S'}

/-- The section map obtained by applying the upper structure-sheaf map and then the universal
differential at the upper-left corner. -/
@[stacks 08RU "section formula"]
noncomputable def comparisonSection
    (f : X' ⟶ X) (h' : X' ⟶ S') {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    ((RingedSpace.Hom.pushforward f).obj Ω[h']).val.obj U :=
  (d[h']).d ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U t)

/-- Additivity of the section map underlying the pullback comparison derivation. -/
theorem comparisonSection_add {U : (Opens X)ᵒᵖ} (a b : X.presheaf.obj U) :
    comparisonSection f h' (a + b) =
      comparisonSection f h' a + comparisonSection f h' b := by
  unfold comparisonSection
  rw [show ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U) (a + b) =
      ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U) a +
        ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U) b by
    exact map_add _ _ _]
  exact map_add _ _ _

/-- The Leibniz rule for the section map underlying the pullback comparison derivation. -/
theorem comparisonSection_mul {U : (Opens X)ᵒᵖ} (a b : X.presheaf.obj U) :
    comparisonSection f h' (a * b) =
      a • comparisonSection f h' b + b • comparisonSection f h' a := by
  unfold comparisonSection
  rw [show ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U) (a * b) =
      ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U) a *
        ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U) b by
    exact map_mul _ _ _]
  exact (d[h']).d_mul _ _

/-- Naturality of the section map underlying the pullback comparison derivation. -/
theorem comparisonSection_naturality
    {U V : (Opens X)ᵒᵖ} (rho : U ⟶ V) (t : X.presheaf.obj U) :
    comparisonSection f h' (X.presheaf.map rho t) =
      (((RingedSpace.Hom.pushforward f).obj Ω[h']).val.map rho)
        (comparisonSection f h' t) := by
  change (d[h']).d ((RingedSpace.Hom.toRingCatSheafHom f).hom.app V
      (X.presheaf.map rho t)) =
    (Ω[h']).val.map (((Opens.map f.hom.base).op).map rho)
      ((d[h']).d ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U t))
  have hn := (RingedSpace.Hom.toRingCatSheafHom f).hom.naturality rho
  have hnt := congrArg (fun q ↦ q t) hn
  have hstructure :
      ((RingedSpace.Hom.toRingCatSheafHom f).hom.app V)
          (X.presheaf.map rho t) =
        ((TopCat.Sheaf.pushforward RingCat f.hom.base).obj X'.ringCatSheaf).val.map rho
          ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U t) := hnt
  rw [hstructure]
  exact (d[h']).d_map (((Opens.map f.hom.base).op).map rho) _

/-- Commutativity of the square makes the pulled differential vanish on the base structure
sheaf. -/
theorem comparisonSection_base
    (sq : CommSq f h' h g) {U : (Opens X)ᵒᵖ}
    (a : ((TopCat.Sheaf.pullback CommRingCat.{u} h.hom.base).obj S.sheaf).obj.obj U) :
    comparisonSection f h'
      ((RingedSpace.Hom.inverseImageStructureSheafHomComm h).hom.app U a) = 0 := by
  change (d[h']).d ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U
      ((RingedSpace.Hom.inverseImageStructureSheafHomComm h).hom.app U a)) = 0
  let b := (AlgebraicGeometry.RingedSpace.DeRham.baseChangeMap sq).hom.app U a
  have hs := congrArg (fun k ↦ (k.hom.app U).hom a)
    (AlgebraicGeometry.RingedSpace.DeRham.structureSquare sq).w
  have hs' :
      ((RingedSpace.Hom.commRingSheafPushforwardMap f).hom.app U)
          ((RingedSpace.Hom.inverseImageStructureSheafHomComm h).hom.app U a) =
        (((TopCat.Sheaf.pushforward CommRingCat f.hom.base).map
            (AlgebraicGeometry.RingedSpace.DeRham.structureMap h')).hom.app U) b := by
    exact hs.symm
  have hbase :
      ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U
          ((RingedSpace.Hom.inverseImageStructureSheafHomComm h).hom.app U a)) =
        ((RingedSpace.Hom.inverseImageStructureSheafHomComm h').hom.app
          (Opposite.op ((Opens.map f.hom.base).obj U.unop))) b := by
    change
      ((RingedSpace.Hom.toRingCatSheafHom f).hom.app U)
          ((RingedSpace.Hom.inverseImageStructureSheafHomComm h).hom.app U a) =
        ((RingedSpace.Hom.inverseImageStructureSheafHomComm h').hom.app
          (Opposite.op ((Opens.map f.hom.base).obj U.unop))) b at hs'
    exact hs'
  rw [hbase]
  exact PresheafOfModules.Derivation'.d_app (d[h']) b

/-- The relative derivation obtained by applying the upper structure-sheaf map and then the
universal differential on the upper-left corner. -/
@[stacks 08RU "comparison derivation"]
noncomputable def comparisonDerivation
    (sq : CommSq f h' h g) :
    RingedSpace.Hom.derivations h
      ((RingedSpace.Hom.pushforward f).obj Ω[h']) where
  d {_} := AddMonoidHom.mk'
    (comparisonSection f h')
    (comparisonSection_add (f := f) (h' := h'))
  d_mul := comparisonSection_mul (f := f) (h' := h')
  d_map := comparisonSection_naturality (f := f) (h' := h')
  d_app := comparisonSection_base sq

/-- Evaluation formula for the derivation underlying the comparison morphism. -/
theorem comparisonDerivation_d
    (sq : CommSq f h' h g) {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    (comparisonDerivation sq).d t =
      comparisonSection f h' t := by
  rfl

/-- The pullback-descent morphism of any pushed-forward relative derivation satisfies its
sectionwise generator formula.  This is the transport bridge used by pullback comparisons. -/
theorem pullbackDesc_d {M : X'.Modules}
    (D : RingedSpace.Hom.derivations h ((RingedSpace.Hom.pushforward f).obj M))
    {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _
        D.pullbackDesc).val.app U ((d[h]).d t) = D.d t := by
  have hp := SheafOfModules.RelativeDerivation.pullbackDesc_homEquiv D
  change ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _
      D.pullbackDesc).val.app U ((d[h]).d t) = _
  rw [hp]
  exact RingedSpace.Hom.differentialDesc_app h D t

/-- Adjoint universal differentials determine a morphism from pulled differentials. -/
theorem pullbackDesc_hom_ext {M : X'.Modules}
    (a b : (RingedSpace.Hom.pullback f).obj Ω[h] ⟶ M)
    (he : ∀ (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U),
      ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _ a).val.app U
        ((d[h]).d t) =
      ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _ b).val.app U
        ((d[h]).d t)) : a = b := by
  apply ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  exact (RingedSpace.Hom.differentials_hom_ext_iff h _ _).mpr he

/-- A sectionwise square of pushed-forward derivations is equivalent to the
postcomposition square of their pullback descents. -/
theorem pullbackDesc_comp_eq_iff {M N : X'.Modules}
    (D : RingedSpace.Hom.derivations h ((RingedSpace.Hom.pushforward f).obj M))
    (E : RingedSpace.Hom.derivations h ((RingedSpace.Hom.pushforward f).obj N))
    (q : M ⟶ N) :
    D.pullbackDesc ≫ q = E.pullbackDesc ↔
      ∀ (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U),
        ((RingedSpace.Hom.pushforward f).map q).val.app U (D.d t) = E.d t := by
  let adj := RingedSpace.Hom.pullbackPushforwardAdjunction f
  have hn := adj.homEquiv_naturality_right D.pullbackDesc q
  have hd : adj.homEquiv _ _ D.pullbackDesc = RingedSpace.Hom.differentialDesc h D :=
    SheafOfModules.RelativeDerivation.pullbackDesc_homEquiv D
  have hE : adj.homEquiv _ _ E.pullbackDesc = RingedSpace.Hom.differentialDesc h E :=
    SheafOfModules.RelativeDerivation.pullbackDesc_homEquiv E
  have he : (D.pullbackDesc ≫ q = E.pullbackDesc) ↔
      (RingedSpace.Hom.differentialDesc h D ≫ (RingedSpace.Hom.pushforward f).map q =
        RingedSpace.Hom.differentialDesc h E) := by
    constructor
    · intro hh
      have ht := congrArg (adj.homEquiv _ _) hh
      rw [hn, hd, hE] at ht
      exact ht
    · intro hh
      apply (adj.homEquiv _ _).injective
      rw [hn, hd, hE]
      exact hh
  exact he.trans (RingedSpace.Hom.differentialDesc_comp_eq_iff h D E _)

/-- Sectionwise postcomposition transports through pullback descent. -/
theorem pullbackDesc_postcomp_of_app {M N : X'.Modules}
    (D : RingedSpace.Hom.derivations h ((RingedSpace.Hom.pushforward f).obj M))
    (E : RingedSpace.Hom.derivations h ((RingedSpace.Hom.pushforward f).obj N))
    (q : M ⟶ N)
    (he : ∀ (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U),
      ((RingedSpace.Hom.pushforward f).map q).val.app U (D.d t) = E.d t) :
    D.pullbackDesc ≫ q = E.pullbackDesc :=
  (pullbackDesc_comp_eq_iff D E q).mpr he

/-- The adjoint morphism from relative differentials to the pushed-forward target
differentials. -/
@[stacks 08RU "adjoint comparison morphism"]
noncomputable def comparisonAdjoint
    (sq : CommSq f h' h g) :
    Ω[h] ⟶ (RingedSpace.Hom.pushforward f).obj Ω[h'] :=
  RingedSpace.Hom.differentialDesc h (comparisonDerivation sq)

/-- The adjoint comparison is given on every universal differential by the defining section
formula. -/
@[simp]
theorem comparisonAdjoint_d
    (sq : CommSq f h' h g) {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    (comparisonAdjoint sq).val.app U ((d[h]).d t) =
      comparisonSection f h' t := by
  change (RingedSpace.Hom.differentialDesc h (comparisonDerivation sq)).val.app U
      ((d[h]).d t) = _
  rw [RingedSpace.Hom.differentialDesc_fac_app]
  rfl

/-- The canonical pullback comparison morphism on relative differentials associated to a
commutative square of ringed spaces. -/
@[stacks 08RU "comparison morphism"]
noncomputable def comparison
    (sq : CommSq f h' h g) :
    (RingedSpace.Hom.pullback f).obj Ω[h] ⟶ Ω[h'] :=
  (comparisonDerivation sq).pullbackDesc

/-- A morphism is the differential comparison when its adjoint carries every universal
differential to the differential of the corresponding pulled section. -/
def IsComparison
    (tau : (RingedSpace.Hom.pullback f).obj Ω[h] ⟶ Ω[h']) : Prop :=
  ∀ {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U),
    ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _ tau).val.app U
        ((d[h]).d t) =
      comparisonSection f h' t

/-- The sectionwise comparison property is equivalent to the generic universal pullback descent
property. -/
theorem isComparison_iff_isPullbackDesc
    (sq : CommSq f h' h g)
    (tau : (RingedSpace.Hom.pullback f).obj Ω[h] ⟶ Ω[h']) :
    IsComparison tau ↔
      (comparisonDerivation sq).IsPullbackDesc tau := by
  constructor
  · intro ht
    ext U t
    exact ht t
  · intro ht U t
    exact congrArg (fun E => E.d t) ht

/-- The transpose of the canonical pullback comparison is its descended adjoint. -/
theorem comparison_homEquiv (sq : CommSq f h' h g) :
    (RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _
        (comparison sq) = comparisonAdjoint sq := by
  simpa [comparison, comparisonAdjoint] using
    (SheafOfModules.RelativeDerivation.pullbackDesc_homEquiv
      (comparisonDerivation sq))

/-- The canonical comparison satisfies its sectionwise characterization. -/
theorem comparison_isComparison
    (sq : CommSq f h' h g) :
    IsComparison (comparison sq) := by
  intro U t
  exact pullbackDesc_d (comparisonDerivation sq) t

/-- The adjoint of the comparison carries a universal differential to the differential of the
corresponding pulled section. -/
@[simp]
theorem comparison_d
    (sq : CommSq f h' h g) {U : (Opens X)ᵒᵖ} (t : X.presheaf.obj U) :
    ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _
        (comparison sq)).val.app U ((d[h]).d t) =
      comparisonSection f h' t := by
  change ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _
      (comparisonDerivation sq).pullbackDesc).val.app U ((d[h]).d t) = _
  rw [pullbackDesc_d]
  rfl

/-- A morphism satisfying the sectionwise characterization is the canonical comparison. -/
theorem eq_comparison
    (sq : CommSq f h' h g)
    {tau : (RingedSpace.Hom.pullback f).obj Ω[h] ⟶ Ω[h']}
    (h_tau : IsComparison tau) :
    tau = comparison sq := by
  apply pullbackDesc_hom_ext
  intro U t
  exact (h_tau t).trans (comparison_d sq t).symm

/-- A commutative square of ringed spaces determines a unique pullback comparison morphism on
relative differentials. -/
@[stacks 08RU]
theorem existsUnique_comparison
    (sq : CommSq f h' h g) :
    ∃! tau : (RingedSpace.Hom.pullback f).obj Ω[h] ⟶ Ω[h'],
      IsComparison tau := by
  refine ⟨comparison sq, comparison_isComparison sq, ?_⟩
  intro tau ht
  exact eq_comparison sq ht

/-- A square between relative derivations commutes on every section exactly when
the descended morphisms commute with the canonical pullback comparison. The coefficient
morphism is supplied as a morphism, with no invertibility assumption. -/
theorem comparison_differentialDesc_iff
    (sq : CommSq f h' h g) {M : X.Modules} {N : X'.Modules}
    (D : RingedSpace.Hom.derivations h M) (E : RingedSpace.Hom.derivations h' N)
    (tau : (RingedSpace.Hom.pullback f).obj M ⟶ N) :
    (RingedSpace.Hom.pullback f).map (RingedSpace.Hom.differentialDesc h D) ≫ tau =
        comparison sq ≫ RingedSpace.Hom.differentialDesc h' E ↔
      ∀ (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U),
        ((RingedSpace.Hom.pullbackPushforwardAdjunction f).homEquiv _ _ tau).val.app U
            (D.d t) = E.d (f.hom.c.app U t) := by
  let adj := RingedSpace.Hom.pullbackPushforwardAdjunction f
  have hl := adj.homEquiv_naturality_left (RingedSpace.Hom.differentialDesc h D) tau
  have hr := adj.homEquiv_naturality_right (comparison sq)
    (RingedSpace.Hom.differentialDesc h' E)
  have he :
      ((RingedSpace.Hom.pullback f).map (RingedSpace.Hom.differentialDesc h D) ≫ tau =
        comparison sq ≫ RingedSpace.Hom.differentialDesc h' E) ↔
      (RingedSpace.Hom.differentialDesc h D ≫ adj.homEquiv _ _ tau =
        comparisonAdjoint sq ≫ (RingedSpace.Hom.pushforward f).map
          (RingedSpace.Hom.differentialDesc h' E)) := by
    rw [← hl, ← comparison_homEquiv sq, ← hr]
    exact (adj.homEquiv _ _).injective.eq_iff.symm
  have hl_d (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U) :
      (RingedSpace.Hom.differentialDesc h D ≫ adj.homEquiv _ _ tau).val.app U
          ((d[h]).d t) = (adj.homEquiv _ _ tau).val.app U (D.d t) :=
    congrArg (fun t => (adj.homEquiv _ _ tau).val.app U t)
      (RingedSpace.Hom.differentialDesc_fac_app h D t)
  have hr_d (U : (Opens X)ᵒᵖ) (t : X.presheaf.obj U) :
      (comparisonAdjoint sq ≫ (RingedSpace.Hom.pushforward f).map
          (RingedSpace.Hom.differentialDesc h' E)).val.app U ((d[h]).d t) =
        E.d (f.hom.c.app U t) := by
    change (RingedSpace.Hom.differentialDesc h' E).val.app _
      ((comparisonAdjoint sq).val.app U ((d[h]).d t)) = _
    exact (congrArg (fun t => (RingedSpace.Hom.differentialDesc h' E).val.app _ t)
      (comparisonAdjoint_d sq t)).trans
        (RingedSpace.Hom.differentialDesc_fac_app h' E (f.hom.c.app U t))
  rw [he, RingedSpace.Hom.differentials_hom_ext_iff h]
  constructor
  · intro H U t
    exact (hl_d U t).symm.trans ((H U t).trans (hr_d U t))
  · intro H U t
    exact (hl_d U t).trans ((H U t).trans (hr_d U t).symm)

/-- Package an explicitly supplied inverse of the comparison morphism.

This constructor keeps the inverse as data supplied by a concrete geometric construction;
the two inverse laws are propositions.  In particular, it does not manufacture an inverse
from an `IsIso` proof or from choice. -/
def comparisonIsoOfInverse
    (sq : CommSq f h' h g)
    (inv : Ω[h'] ⟶ (RingedSpace.Hom.pullback f).obj Ω[h])
    (hom_inv_id : comparison sq ≫ inv = 𝟙 _) 
    (inv_hom_id : inv ≫ comparison sq = 𝟙 _) :
    (RingedSpace.Hom.pullback f).obj Ω[h] ≅ Ω[h'] :=
  { hom := comparison sq
    inv := inv
    hom_inv_id := hom_inv_id
    inv_hom_id := inv_hom_id }

end AlgebraicGeometry.RingedSpace.Hom.Differentials
