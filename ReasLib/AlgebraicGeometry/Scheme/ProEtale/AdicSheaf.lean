module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.Topology.Connected.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.ConstructibleModule
public import ReasLib.CategoryTheory.Sites.LocallyIsomorphic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.IdealPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Constant.AdicCompletion

/-!
# Constructible and adic sheaves of Λ-modules on the pro-étale site
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology TopologicalSpace

noncomputable section

universe u w

namespace AlgebraicGeometry.Scheme.ProEt

/-- Completion preserves each ideal-power quotient: the map is the one induced by the
canonical completion map, not an arbitrary equivalence of the quotient modules. -/
theorem adicCompletion_quotientMap_bijective
    {Λ : Type w} [CommRing Λ] (I : Ideal Λ) (hI : I.FG)
    (M : ModuleCat.{w} Λ) (n : ℕ) :
    Function.Bijective ((AdicCompletion.of I M).quotientMapByIdeal (I ^ n)) := by
  let reduction := (I ^ n • (⊤ : Submodule Λ (AdicCompletion I M))).liftQ
    (AdicCompletion.eval I M n) (AdicCompletion.pow_smul_top_le_ker_eval (M := M) I n)
  have hleft : Function.LeftInverse reduction
      ((AdicCompletion.of I M).quotientMapByIdeal (I ^ n)) := by
    rintro ⟨x⟩
    rfl
  refine ⟨hleft.injective, ?_⟩
  rintro ⟨x⟩
  obtain ⟨y, hy⟩ := (I ^ n • (⊤ : Submodule Λ M)).mkQ_surjective
    (AdicCompletion.eval I M n x)
  refine ⟨Submodule.Quotient.mk y, ?_⟩
  change Submodule.Quotient.mk (AdicCompletion.of I M y) = Submodule.Quotient.mk x
  apply (Submodule.Quotient.eq _).mpr
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (M := M) hI,
    LinearMap.mem_ker, map_sub, AdicCompletion.eval_of, hy, sub_self]

variable {X : Scheme.{u}} {Λ : Type w} [CommRing Λ] [IsNoetherianRing Λ]
variable [HasWeakSheafify (topology X) (ModuleCat.{w} Λ)]
variable [∀ U : X.ProEt, HasWeakSheafify ((topology X).over U) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{w} Λ),
  (baseChange f).op.HasLeftKanExtension P]
variable [∀ {Y : Scheme.{u}}, HasWeakSheafify (topology Y) (ModuleCat.{w} Λ)]
variable [∀ {Y : Scheme.{u}} (U : Y.ProEt),
  HasWeakSheafify ((topology Y).over U) (ModuleCat.{w} Λ)]

variable (I : Ideal Λ) (F : Sheaf (topology X) (ModuleCat.{w} Λ))

/-- A sheaf of `Λ`-modules on `X_proétale` is a constructible `Λ`-sheaf
when `F ≅ lim_n F / I^n F` and each `F / I^n F` is a constructible sheaf of `Λ / I^n`-modules,
equivalently a constructible sheaf of `Λ`-modules via the canonical action. -/
class IsConstructibleLambdaSheaf [IsNoetherianRing Λ]
    (I : Ideal Λ) (F : Sheaf (topology X) (ModuleCat.{w} Λ)) : Prop where
  /-- Completeness: the comparison `F ⟶ lim_n F / I^n F` is an isomorphism. -/
  isComplete : IsIso (Sheaf.IdealPower.toLimit I F)
  /-- Each stage `F / I^n F` is a constructible sheaf of modules. -/
  isConstructibleStage : ∀ n : ℕ, IsConstructibleModule (Sheaf.IdealPower.quotient I F n)

/-- Completeness together with stagewise constructibility characterises constructible
`Λ`-sheaves. -/
theorem isConstructibleLambdaSheaf_iff :
    IsConstructibleLambdaSheaf I F ↔
      IsIso (Sheaf.IdealPower.toLimit I F) ∧
        ∀ n : ℕ, IsConstructibleModule (Sheaf.IdealPower.quotient I F n) := by
  constructor
  · intro h
    exact ⟨h.isComplete, h.isConstructibleStage⟩
  · rintro ⟨hComplete, hStage⟩
    exact ⟨hComplete, hStage⟩

/-- The defining conditions of a constructible `Λ`-sheaf. -/
theorem IsConstructibleLambdaSheaf.spec [IsConstructibleLambdaSheaf I F] :
    IsIso (Sheaf.IdealPower.toLimit I F) ∧
      ∀ n : ℕ, IsConstructibleModule (Sheaf.IdealPower.quotient I F n) := by
  exact ⟨IsConstructibleLambdaSheaf.isComplete, IsConstructibleLambdaSheaf.isConstructibleStage⟩

/-- A constructible `Λ`-sheaf is lisse when each stage `F / I^n F` is
locally constant. -/
class IsLisse [IsNoetherianRing Λ]
    (I : Ideal Λ) (F : Sheaf (topology X) (ModuleCat.{w} Λ)) : Prop
    extends IsConstructibleLambdaSheaf I F where
  /-- Each stage `F / I^n F` is locally constant. -/
  isLocallyConstantStage : ∀ n : ℕ, Sheaf.IsLocallyConstant (Sheaf.IdealPower.quotient I F n)

/-- A sheaf is lisse iff it is a constructible `Λ`-sheaf with locally constant stages. -/
theorem isLisse_iff :
    IsLisse I F ↔
      IsConstructibleLambdaSheaf I F ∧
      ∀ n : ℕ, Sheaf.IsLocallyConstant (Sheaf.IdealPower.quotient I F n) := by
  constructor
  · intro h
    exact ⟨h.toIsConstructibleLambdaSheaf, h.isLocallyConstantStage⟩
  · rintro ⟨hConstructible, hLocal⟩
    letI : IsConstructibleLambdaSheaf I F := hConstructible
    exact IsLisse.mk hLocal

/-- The defining conditions of a lisse constructible `Λ`-sheaf. -/
theorem IsLisse.spec [IsLisse I F] :
    IsConstructibleLambdaSheaf I F ∧
      ∀ n : ℕ, Sheaf.IsLocallyConstant (Sheaf.IdealPower.quotient I F n) := by
  exact ⟨IsLisse.toIsConstructibleLambdaSheaf, IsLisse.isLocallyConstantStage⟩

/-- A sheaf of `Λ`-modules on `X_proétale` is adic lisse when it is
locally isomorphic to `underline{M}^∧ = lim_n underline{M / I^n M}` for some `I`-adically
complete `Λ`-module `M` with `M / I M` finite. -/
class IsAdicLisse [IsNoetherianRing Λ]
    (I : Ideal Λ) (F : Sheaf (topology X) (ModuleCat.{w} Λ)) : Prop where
  /-- There exists a complete finite-reduction model whose completed constant sheaf is locally
  isomorphic to `F`. -/
  existsModel :
    ∃ (M : ModuleCat.{w} Λ),
      IsAdicComplete I M ∧
        Module.Finite Λ (M ⧸ (I • (⊤ : Submodule Λ M))) ∧
          Sheaf.IsLocallyIsomorphic F (ConstantSheaf.AdicCompletion.ofModule (topology X) I M)

/-- Adic lisseness is existence of a complete finite-reduction model with a local isomorphism
to the completed constant sheaf. -/
theorem isAdicLisse_iff :
    IsAdicLisse I F ↔
      ∃ (M : ModuleCat.{w} Λ),
        IsAdicComplete I M ∧
          Module.Finite Λ (M ⧸ (I • (⊤ : Submodule Λ M))) ∧
            Sheaf.IsLocallyIsomorphic F (ConstantSheaf.AdicCompletion.ofModule (topology X) I M) := by
  constructor
  · intro h
    exact h.existsModel
  · intro h
    exact ⟨h⟩

/-- The defining conditions of an adic lisse sheaf. -/
theorem IsAdicLisse.spec [IsAdicLisse I F] :
    ∃ (M : ModuleCat.{w} Λ),
      IsAdicComplete I M ∧
        Module.Finite Λ (M ⧸ (I • (⊤ : Submodule Λ M))) ∧
          Sheaf.IsLocallyIsomorphic F (ConstantSheaf.AdicCompletion.ofModule (topology X) I M) := by
  exact IsAdicLisse.existsModel

/-- On a connected scheme, every lisse constructible sheaf of modules over a Noetherian
ring is adic lisse. -/
instance instIsAdicLisse_of_isLisse [ConnectedSpace X] [IsLisse I F] :
    IsAdicLisse I F :=
  sorry

/-- The completed constant sheaf of an `I`-adically complete finite-reduction module is adic
lisse. -/
instance instIsAdicLisse_constantAdicCompletion (M : ModuleCat.{w} Λ)
    [IsAdicComplete I M] [Module.Finite Λ (M ⧸ (I • (⊤ : Submodule Λ M)))] :
    IsAdicLisse I (ConstantSheaf.AdicCompletion.ofModule (topology X) I M) := by
  refine ⟨⟨M, inferInstance, inferInstance, inferInstance⟩⟩

/-- The canonical completion map induces an isomorphism of completed constant sheaves. -/
def constantAdicCompletionIsoCompletion (M : ModuleCat.{w} Λ) :
    ConstantSheaf.AdicCompletion.ofModule (topology X) I M ≅
      ConstantSheaf.AdicCompletion.ofModule (topology X) I
        (ModuleCat.of Λ (AdicCompletion I M)) := by
  let f : M ⟶ ModuleCat.of Λ (AdicCompletion I M) :=
    ModuleCat.ofHom (AdicCompletion.of I M)
  let comparison := ConstantSheaf.AdicCompletion.moduleSystemMap I f
  haveI : ∀ n, IsIso (comparison.app n) := fun n => by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact adicCompletion_quotientMap_bijective I I.fg_of_isNoetherianRing M n.unop
  haveI : IsIso comparison := NatIso.isIso_of_isIso_app comparison
  exact HasLimit.isoOfNatIso
    (Functor.isoWhiskerRight (asIso comparison) (constantSheaf (topology X) (ModuleCat Λ)))

omit [HasWeakSheafify (topology X) (ModuleCat.{w} Λ)]
    [∀ U : X.ProEt, HasWeakSheafify ((topology X).over U) (ModuleCat.{w} Λ)]
    [∀ {Y : Scheme.{u}} (f : Y ⟶ X) (P : X.ProEtᵒᵖ ⥤ ModuleCat.{w} Λ),
      (baseChange f).op.HasLeftKanExtension P]
    [∀ {Y : Scheme.{u}} (U : Y.ProEt),
      HasWeakSheafify ((topology Y).over U) (ModuleCat.{w} Λ)] in
/-- The completion comparison is induced at every stage by the canonical completion map. -/
@[reassoc]
theorem constantAdicCompletionIsoCompletion_hom_π (M : ModuleCat.{w} Λ) (n : ℕ) :
    (constantAdicCompletionIsoCompletion (X := X) I M).hom ≫
        ConstantSheaf.AdicCompletion.ofModule_π (topology X) I
          (ModuleCat.of Λ (AdicCompletion I M)) n =
      ConstantSheaf.AdicCompletion.ofModule_π (topology X) I M n ≫
        (constantSheaf (topology X) (ModuleCat Λ)).map
          (ModuleCat.ofHom ((AdicCompletion.of I M).quotientMapByIdeal (I ^ n))) :=
  HasLimit.isoOfNatIso_hom_π _ (Opposite.op n)

/-- The completed constant sheaf `underline{Λ}^∧` is adic lisse. -/
instance instIsAdicLisse_lambdaHat :
    IsAdicLisse I
      (ConstantSheaf.AdicCompletion.ofModule (topology X) I (ModuleCat.of Λ Λ)) := by
  let M : ModuleCat.{w} Λ := ModuleCat.of Λ (AdicCompletion I Λ)
  have hComplete : IsAdicComplete I M :=
    AdicCompletion.isAdicComplete (M := Λ) I.fg_of_isNoetherianRing
  have hFinite : Module.Finite Λ (M ⧸ (I • (⊤ : Submodule Λ M))) := by
    have h := adicCompletion_quotientMap_bijective I I.fg_of_isNoetherianRing (ModuleCat.of Λ Λ) 1
    rw [pow_one] at h
    exact Module.Finite.of_surjective _ h.surjective
  refine ⟨⟨M, hComplete, hFinite, ?_⟩⟩
  let e := constantAdicCompletionIsoCompletion (X := X) I (ModuleCat.of Λ Λ)
  constructor
  intro U
  refine ⟨PUnit, fun _ => Over.mk (𝟙 U), ?_, fun _ =>
    ⟨((topology X).overPullback (ModuleCat Λ) U).mapIso e⟩⟩
  intro V
  apply ((topology X).over U).superset_covering ?_ (((topology X).over U).top_mem V)
  intro W f _
  exact ⟨PUnit.unit, ⟨Over.homMk W.hom (Category.comp_id _)⟩⟩

/-- A sheaf of `Λ`-modules on `X_proétale` is adic constructible when
every affine open admits a decomposition into constructible locally closed subschemes on which
the restriction is adic lisse. -/
class IsAdicConstructible [IsNoetherianRing Λ]
    (I : Ideal Λ) (F : Sheaf (topology X) (ModuleCat.{w} Λ)) : Prop where
  /-- Affine opens admit finite constructible locally closed strata with adic lisse
  restrictions. -/
  existsAffineStrata :
    ∀ (U : X.Opens), IsAffineOpen U →
      ∃ (Q : LocallyClosedPartition U.toScheme), Q.toSet.Finite ∧
        ∀ (s : Q.toSet),
          Topology.IsConstructible (s : Set U.toScheme) ∧
            let T : LocallyCloseds U.toScheme :=
              ⟨(s : Set U.toScheme), Q.locallyClosed_of_mem s.property⟩
            IsAdicLisse I (moduleRestrict (LocallyClosedReduction.ι T ≫ U.ι) F)

/-- Unfolding `IsAdicConstructible` recovers the affine stratification criterion. -/
theorem isAdicConstructible_iff :
    IsAdicConstructible I F ↔
      ∀ (U : X.Opens), IsAffineOpen U →
        ∃ (Q : LocallyClosedPartition U.toScheme), Q.toSet.Finite ∧
          ∀ (s : Q.toSet),
            Topology.IsConstructible (s : Set U.toScheme) ∧
              let T : LocallyCloseds U.toScheme :=
                ⟨(s : Set U.toScheme), Q.locallyClosed_of_mem s.property⟩
              IsAdicLisse I (moduleRestrict (LocallyClosedReduction.ι T ≫ U.ι) F) := by
  constructor
  · intro h
    exact h.existsAffineStrata
  · intro h
    exact ⟨h⟩

/-- The defining conditions of an adic constructible sheaf. -/
theorem IsAdicConstructible.spec [IsAdicConstructible I F] :
    ∀ (U : X.Opens), IsAffineOpen U →
      ∃ (Q : LocallyClosedPartition U.toScheme), Q.toSet.Finite ∧
        ∀ (s : Q.toSet),
          Topology.IsConstructible (s : Set U.toScheme) ∧
            let T : LocallyCloseds U.toScheme :=
              ⟨(s : Set U.toScheme), Q.locallyClosed_of_mem s.property⟩
            IsAdicLisse I (moduleRestrict (LocallyClosedReduction.ι T ≫ U.ι) F) := by
  exact IsAdicConstructible.existsAffineStrata

/-- An adic lisse sheaf is adic constructible. -/
instance instIsAdicConstructible_of_isAdicLisse [IsAdicLisse I F] :
    IsAdicConstructible I F := sorry

/-- On a Noetherian scheme, every constructible sheaf of modules over a Noetherian ring
is adic constructible. -/
instance instIsAdicConstructible_of_isConstructibleLambdaSheaf
    [IsNoetherian X] [IsConstructibleLambdaSheaf I F] :
    IsAdicConstructible I F :=
  sorry

/-- The completed constant sheaf `underline{Λ}^∧` is a constructible `Λ`-sheaf. -/
instance instIsConstructibleLambdaSheaf_lambdaHat :
    IsConstructibleLambdaSheaf I
      (ConstantSheaf.AdicCompletion.ofModule (topology X) I (ModuleCat.of Λ Λ)) := sorry

/-- The completed constant sheaf `underline{Λ}^∧` is lisse. -/
instance instIsLisse_lambdaHat :
    IsLisse I
      (ConstantSheaf.AdicCompletion.ofModule (topology X) I (ModuleCat.of Λ Λ)) := sorry

end AlgebraicGeometry.Scheme.ProEt
