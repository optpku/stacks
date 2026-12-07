module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactResolution

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

namespace CompactResidualHomology
variable (Λ G Γ Q : Type u) [CommRing Λ] [Finite Λ]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)

/-- Actual restriction of a compact arithmetic action along the geometric group map. -/
def restrict (M : CompactRepresentation.Cat Λ Γ) : CompactRepresentation.Cat Λ G :=
  ⟨(Action.res (CompactModule Λ) φ.toMonoidHom).obj M.obj, by
    exact M.property.comp (φ.continuous.prodMap continuous_id)⟩

/-- Restriction keeps the actual continuous linear coefficient map. -/
def restrictFunctor : CompactRepresentation.Cat Λ Γ ⥤ CompactRepresentation.Cat Λ G where
  obj := restrict Λ G Γ φ
  map a := ObjectProperty.homMk ((Action.res (CompactModule Λ) φ.toMonoidHom).map a.hom)
  map_id := by
    intro M
    rfl
  map_comp := by
    intro M N P f g
    rfl

/-- The underlying residual module is the genuine quotient by CLOSED geometric relations. -/
def quotient (M : CompactRepresentation.Cat Λ Γ) : CompactModule Λ :=
  CompactRepresentation.coinvariants Λ G (restrict Λ G Γ φ M)

variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)

include hexact

/-- Arithmetic translates preserve the closed geometric relation module by normality of ker ψ. -/
theorem relations_stable (M : CompactRepresentation.Cat Λ Γ) (γ : Γ) :
    CompactRepresentation.relations Λ G (restrict Λ G Γ φ M) ≤
      (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).comap
        (CompactModule.linear Λ (M.obj.ρ γ)) := by
  let S := Submodule.span Λ (Set.range (fun gx : G × M.obj.V.toModule ↦
    CompactModule.linear Λ (M.obj.ρ (φ gx.1)) gx.2 - gx.2))
  change S.topologicalClosure ≤ S.topologicalClosure.comap (CompactModule.linear Λ (M.obj.ρ γ))
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.2
    rintro _ ⟨⟨g, x⟩, rfl⟩
    have hg : ψ (φ g) = 1 := by
      have hmem : φ g ∈ MonoidHom.range φ.toMonoidHom := ⟨g, rfl⟩
      rw [hexact] at hmem
      exact hmem
    have hconj : γ * φ g * γ⁻¹ ∈ MonoidHom.range φ.toMonoidHom := by
      rw [hexact]
      change ψ (γ * φ g * γ⁻¹) = 1
      simp only [map_mul, map_inv, hg, mul_one, mul_inv_cancel]
    obtain ⟨h, hh⟩ := hconj
    change φ h = γ * φ g * γ⁻¹ at hh
    have heq : φ h * γ = γ * φ g := by
      rw [hh]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    change CompactModule.linear Λ (M.obj.ρ γ)
      (CompactModule.linear Λ (M.obj.ρ (φ g)) x - x) ∈
        S.topologicalClosure
    rw [map_sub]
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(h, CompactModule.linear Λ (M.obj.ρ γ) x), ?_⟩
    have hact : M.obj.ρ (φ h) * M.obj.ρ γ = M.obj.ρ γ * M.obj.ρ (φ g) := by
      rw [← map_mul, ← map_mul, heq]
    exact congrArg (fun f : End M.obj.V ↦
      CompactModule.linear Λ f x - CompactModule.linear Λ (M.obj.ρ γ) x) hact
  · change IsClosed ((CompactModule.linear Λ (M.obj.ρ γ)) ⁻¹'
      (S.topologicalClosure : Set M.obj.V.toModule))
    exact (Submodule.isClosed_topologicalClosure S).preimage (M.obj.ρ γ).continuous

/-- The arithmetic action descends by applying the actual continuous linear map to quotient representatives. -/
def arithmeticEnd (M : CompactRepresentation.Cat Λ Γ) (γ : Γ) :
    quotient Λ G Γ φ M ⟶ quotient Λ G Γ φ M :=
  { toLinearMap := (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mapQ
      (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M))
      (CompactModule.linear Λ (M.obj.ρ γ)) (relations_stable Λ G Γ Q φ ψ hexact M γ)
    cont := continuous_quot_lift _
      ((CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQL.continuous.comp
        (M.obj.ρ γ).continuous) }

/-- Arithmetic elements with the same quotient image induce the same actual quotient map. -/
theorem arithmeticEnd_independent (M : CompactRepresentation.Cat Λ Γ)
    (γ δ : Γ) (h : ψ γ = ψ δ) :
    arithmeticEnd Λ G Γ Q φ ψ hexact M γ = arithmeticEnd Λ G Γ Q φ ψ hexact M δ := by
  have hmem : γ * δ⁻¹ ∈ MonoidHom.range φ.toMonoidHom := by
    rw [hexact]
    change ψ (γ * δ⁻¹) = 1
    simp only [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨g, hg⟩ := hmem
  change φ g = γ * δ⁻¹ at hg
  have heq : φ g * δ = γ := by
    rw [hg]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  apply ContinuousLinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on
    (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)) x ?_
  intro y
  change (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQ
      (CompactModule.linear Λ (M.obj.ρ γ) y) =
    (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQ
      (CompactModule.linear Λ (M.obj.ρ δ) y)
  have hmul := congrArg (fun f : End M.obj.V ↦ CompactModule.linear Λ f y)
    (M.obj.ρ.map_mul (φ g) δ)
  change CompactModule.linear Λ (M.obj.ρ (φ g * δ)) y =
    CompactModule.linear Λ (M.obj.ρ (φ g)) (CompactModule.linear Λ (M.obj.ρ δ) y) at hmul
  rw [heq] at hmul
  rw [hmul]
  exact congrArg (fun f ↦ CompactModule.linear Λ f (CompactModule.linear Λ (M.obj.ρ δ) y))
    (CompactRepresentation.action_comp_quotientMap Λ G (restrict Λ G Γ φ M) g)

variable (hsurj : Function.Surjective ψ)

/-- A representative of a quotient element chosen through the given surjective homomorphism. -/
def lift (q : Q) : Γ := Function.surjInv hsurj q

/-- The selected representative has precisely the prescribed quotient image. -/
theorem lift_spec (q : Q) : ψ (lift Γ Q ψ hsurj q) = q :=
  Function.surjInv_eq hsurj q

/-- The quotient-group action is built from arithmetic translates of representatives,
not by transporting through any group/geometric cohomology comparison. -/
def action (M : CompactRepresentation.Cat Λ Γ) : Action (CompactModule Λ) Q where
  V := quotient Λ G Γ φ M
  ρ := { toFun := fun q ↦ arithmeticEnd Λ G Γ Q φ ψ hexact M (lift Γ Q ψ hsurj q)
         map_one' := by
           rw [arithmeticEnd_independent Λ G Γ Q φ ψ hexact M
             (lift Γ Q ψ hsurj 1) 1
             (by rw [lift_spec G Γ Q φ ψ hexact hsurj, map_one])]
           apply ContinuousLinearMap.ext
           intro x
           refine Submodule.Quotient.induction_on
             (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)) x ?_
           intro y
           change (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQ
             (CompactModule.linear Λ (M.obj.ρ 1) y) =
               (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQ y
           rw [M.obj.ρ.map_one]
           rfl
         map_mul' := by
           intro q r
           rw [arithmeticEnd_independent Λ G Γ Q φ ψ hexact M
             (lift Γ Q ψ hsurj (q * r))
             (lift Γ Q ψ hsurj q * lift Γ Q ψ hsurj r)
             (by simp only [map_mul, lift_spec G Γ Q φ ψ hexact hsurj])]
           apply ContinuousLinearMap.ext
           intro x
           refine Submodule.Quotient.induction_on
             (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)) x ?_
           intro y
           exact congrArg (fun f : End M.obj.V ↦
             (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQ
               (CompactModule.linear Λ f y))
             (M.obj.ρ.map_mul (lift Γ Q ψ hsurj q) (lift Γ Q ψ hsurj r)) }

/-- The actual residual action is jointly continuous by the compact quotient topology. -/
theorem action_continuous (M : CompactRepresentation.Cat Λ Γ) :
    CompactRepresentation.continuousAction Λ Q (action Λ G Γ Q φ ψ hexact hsurj M) := by
  let R := CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)
  let p : Γ × M.obj.V.toModule → Q × (quotient Λ G Γ φ M).toModule :=
    fun gx ↦ (ψ gx.1, R.mkQ gx.2)
  have hp : Topology.IsQuotientMap p :=
    Topology.IsQuotientMap.of_surjective_continuous (by
      rintro ⟨q, x⟩
      obtain ⟨γ, rfl⟩ := hsurj q
      obtain ⟨y, rfl⟩ := R.mkQ_surjective x
      exact ⟨(γ, y), rfl⟩)
      ((ψ.continuous.comp continuous_fst).prodMk (R.mkQL.continuous.comp continuous_snd))
  apply hp.continuous_iff.mpr
  apply (R.mkQL.continuous.comp M.property).congr
  rintro ⟨γ, x⟩
  change R.mkQ (CompactModule.linear Λ (M.obj.ρ γ) x) =
    CompactModule.linear Λ
      (arithmeticEnd Λ G Γ Q φ ψ hexact M (lift Γ Q ψ hsurj (ψ γ))) (R.mkQ x)
  rw [arithmeticEnd_independent Λ G Γ Q φ ψ hexact M
    (lift Γ Q ψ hsurj (ψ γ)) γ (lift_spec G Γ Q φ ψ hexact hsurj (ψ γ))]
  rfl

/-- The genuine compact residual representation of geometric coinvariants. -/
def obj (M : CompactRepresentation.Cat Λ Γ) : CompactRepresentation.Cat Λ Q :=
  ⟨action Λ G Γ Q φ ψ hexact hsurj M, action_continuous Λ G Γ Q φ ψ hexact hsurj M⟩

/-- Residual coinvariants are functorial through the actual closed-quotient map. -/
def functor : CompactRepresentation.Cat Λ Γ ⥤ CompactRepresentation.Cat Λ Q where
  obj := obj Λ G Γ Q φ ψ hexact hsurj
  map a := ObjectProperty.homMk
    { hom := CompactRepresentation.coinvariantsMap Λ G ((restrictFunctor Λ G Γ φ).map a)
      comm := by
        intro q
        apply ContinuousLinearMap.ext
        intro x
        refine Submodule.Quotient.induction_on
          (CompactRepresentation.relations Λ G (restrict Λ G Γ φ _)) x ?_
        intro y
        exact congrArg (fun f ↦
          (CompactRepresentation.relations Λ G (restrict Λ G Γ φ _)).mkQ
            (CompactModule.linear Λ f y)) (a.hom.comm (lift Γ Q ψ hsurj q)) }
  map_id := by
    intro M
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ContinuousLinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on
      (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)) x ?_
    intro y
    rfl
  map_comp := by
    intro M N P f g
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ContinuousLinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on
      (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)) x ?_
    intro y
    rfl

/-- Residual closed coinvariants are additive. -/
instance functor_additive : (functor Λ G Γ Q φ ψ hexact hsurj).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ContinuousLinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on
      (CompactRepresentation.relations Λ G (restrict Λ G Γ φ X)) x ?_
    intro y
    rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [IsTopologicalGroup Q] [T2Space Q] in
/-- A map to an action restricted along ψ kills the closed geometric relations. -/
theorem relations_le_restricted_kernel {M : CompactRepresentation.Cat Λ Γ}
    {N : CompactRepresentation.Cat Λ Q}
    (f : M ⟶ (restrictFunctor Λ Γ Q ψ).obj N) :
    CompactRepresentation.relations Λ G (restrict Λ G Γ φ M) ≤
      (CompactModule.linear Λ f.hom.hom).ker := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.2
    rintro _ ⟨⟨g, x⟩, rfl⟩
    change M.obj.V.toModule at x
    change CompactModule.linear Λ f.hom.hom
      (CompactModule.linear Λ (M.obj.ρ (φ g)) x - x) = 0
    rw [map_sub, sub_eq_zero]
    have hg : ψ (φ g) = 1 := by
      have hmem : φ g ∈ MonoidHom.range φ.toMonoidHom := ⟨g, rfl⟩
      rw [hexact] at hmem
      exact hmem
    have hcomm := congrArg (fun a ↦ CompactModule.linear Λ a x) (f.hom.comm (φ g))
    change CompactModule.linear Λ f.hom.hom (CompactModule.linear Λ (M.obj.ρ (φ g)) x) =
      CompactModule.linear Λ (N.obj.ρ (ψ (φ g))) (CompactModule.linear Λ f.hom.hom x) at hcomm
    rw [hg, N.obj.ρ.map_one] at hcomm
    exact hcomm
  · change IsClosed ((CompactModule.linear Λ f.hom.hom) ⁻¹' ({0} : Set N.obj.V.toModule))
    exact isClosed_singleton.preimage f.hom.hom.continuous

/-- Residual coinvariants satisfy the quotient universal property, with explicit
precomposition by the quotient and continuous linear descent as the two maps. -/
def functorHomEquiv (M : CompactRepresentation.Cat Λ Γ) (N : CompactRepresentation.Cat Λ Q) :
    ((functor Λ G Γ Q φ ψ hexact hsurj).obj M ⟶ N) ≃
      (M ⟶ (restrictFunctor Λ Γ Q ψ).obj N) where
  toFun f := ObjectProperty.homMk
    { hom := CompactRepresentation.quotientMap Λ G (restrict Λ G Γ φ M) ≫ f.hom.hom
      comm := by
        intro γ
        apply ContinuousLinearMap.ext
        intro x
        have hcomm := congrArg (fun a ↦ CompactModule.linear Λ a
          ((CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQ x))
          (f.hom.comm (ψ γ))
        change CompactModule.linear Λ f.hom.hom
            (CompactModule.linear Λ
              (arithmeticEnd Λ G Γ Q φ ψ hexact M (lift Γ Q ψ hsurj (ψ γ)))
              ((CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQ x)) =
          CompactModule.linear Λ (N.obj.ρ (ψ γ))
            (CompactModule.linear Λ f.hom.hom
              ((CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).mkQ x)) at hcomm
        rw [arithmeticEnd_independent Λ G Γ Q φ ψ hexact M
          (lift Γ Q ψ hsurj (ψ γ)) γ
          (lift_spec G Γ Q φ ψ hexact hsurj (ψ γ))] at hcomm
        exact hcomm }
  invFun f := ObjectProperty.homMk
    { hom := (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)).liftQL f.hom.hom
        (relations_le_restricted_kernel Λ G Γ Q φ ψ hexact f)
      comm := by
        intro q
        apply ContinuousLinearMap.ext
        intro x
        refine Submodule.Quotient.induction_on
          (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)) x ?_
        intro y
        have hcomm := congrArg (fun a ↦ CompactModule.linear Λ a y)
          (f.hom.comm (lift Γ Q ψ hsurj q))
        change CompactModule.linear Λ f.hom.hom
            (CompactModule.linear Λ (M.obj.ρ (lift Γ Q ψ hsurj q)) y) =
          CompactModule.linear Λ (N.obj.ρ (ψ (lift Γ Q ψ hsurj q)))
            (CompactModule.linear Λ f.hom.hom y) at hcomm
        rw [lift_spec G Γ Q φ ψ hexact hsurj] at hcomm
        exact hcomm }
  left_inv f := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ContinuousLinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on
      (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M)) x ?_
    intro y
    rfl
  right_inv f := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ContinuousLinearMap.ext
    intro x
    rfl

/-- Residual coinvariants are left adjoint to restricting a quotient-group action along ψ. -/
def functorAdjunction :
    functor Λ G Γ Q φ ψ hexact hsurj ⊣ restrictFunctor Λ Γ Q ψ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := functorHomEquiv Λ G Γ Q φ ψ hexact hsurj
      homEquiv_naturality_left_symm := by
        intro M' M N f g
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ContinuousLinearMap.ext
        intro x
        refine Submodule.Quotient.induction_on
          (CompactRepresentation.relations Λ G (restrict Λ G Γ φ M')) x ?_
        intro y
        rfl
      homEquiv_naturality_right := by
        intro M N N' f g
        apply ObjectProperty.hom_ext
        apply Action.Hom.ext
        apply ContinuousLinearMap.ext
        intro x
        rfl }

/-- Residual closed coinvariants preserve finite colimits. -/
instance functor_preservesFiniteColimits :
    PreservesFiniteColimits (functor Λ G Γ Q φ ψ hexact hsurj) := by
  have := (functorAdjunction Λ G Γ Q φ ψ hexact hsurj).leftAdjoint_preservesColimits
  infer_instance

/-- Higher residual homology is derived in compact arithmetic representations,
so its quotient-group action is already part of the actual derived-functor output. -/
def homology (n : ℕ) : CompactRepresentation.Cat Λ Γ ⥤ CompactRepresentation.Cat Λ Q :=
  (functor Λ G Γ Q φ ψ hexact hsurj).leftDerived n

/-- The canonical degree-zero derived comparison preserves the actual residual quotient action. -/
def zeroIso : homology Λ G Γ Q φ ψ hexact hsurj 0 ≅ functor Λ G Γ Q φ ψ hexact hsurj :=
  (functor Λ G Γ Q φ ψ hexact hsurj).leftDerivedZeroIsoSelf

/-- Any specified compact projective resolution computes the actual residual homology functor. -/
def resolutionIso (M : CompactRepresentation.Cat Λ Γ) (P : ProjectiveResolution M) (n : ℕ) :
    (homology Λ G Γ Q φ ψ hexact hsurj n).obj M ≅
      (HomologicalComplex.homologyFunctor (CompactRepresentation.Cat Λ Q) (ComplexShape.down ℕ) n).obj
        (((functor Λ G Γ Q φ ψ hexact hsurj).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex) :=
  P.isoLeftDerivedObj (functor Λ G Γ Q φ ψ hexact hsurj) n

end CompactResidualHomology
