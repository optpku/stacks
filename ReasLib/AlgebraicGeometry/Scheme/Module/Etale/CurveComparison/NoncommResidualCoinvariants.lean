module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactTensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommDualResolution

@[expose] public section
open CategoryTheory
noncomputable section
universe u

namespace NoncommResidualCoinvariants
variable (R G Γ Q : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)

/-- Actual restriction along the continuous geometric group map. -/
def restrict (M : NoncommCompactRepresentation.Cat R Γ) : NoncommCompactRepresentation.Cat R G :=
  ⟨(Action.res (NoncommCompactModule R) φ.toMonoidHom).obj M.obj, by
    exact M.property.comp (φ.continuous.prodMap continuous_id)⟩

/-- Restriction keeps the compact carrier and coefficient morphisms. No
injectivity assumption on the group map is needed for this functor. -/
def restriction : NoncommCompactRepresentation.Cat R Γ ⥤
    NoncommCompactRepresentation.Cat R G where
  obj := restrict R G Γ φ
  map f := ObjectProperty.homMk
    { hom := f.hom.hom
      comm := fun g ↦ f.hom.comm (φ g) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance restriction_additive : (restriction R G Γ φ).Additive where
  map_add := by intros; rfl

omit [Finite R] [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ] in
@[simp] theorem restriction_obj (M : NoncommCompactRepresentation.Cat R Γ) :
    (restriction R G Γ φ).obj M = restrict R G Γ φ M := rfl

omit [Finite R] [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ] in
@[simp] theorem restriction_map {M N : NoncommCompactRepresentation.Cat R Γ} (f : M ⟶ N) :
    ((restriction R G Γ φ).map f).hom.hom = f.hom.hom := rfl

/-- The actual compact quotient by closed geometric relations. -/
abbrev quotient (M : NoncommCompactRepresentation.Cat R Γ) :=
  NoncommCompactTensor.coinvariants R G (restrict R G Γ φ M)

variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)

include hexact in
/-- Arithmetic translates preserve the closed geometric relation submodule. -/
theorem relations_stable (M : NoncommCompactRepresentation.Cat R Γ) (γ : Γ) :
    NoncommCompactTensor.relations R G (restrict R G Γ φ M) ≤
    (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).comap
      (show _ →L[R] _ from M.obj.ρ γ).toLinearMap := by
  let S := Submodule.span R (Set.range (fun gx : G × M.obj.V.toModule ↦
    (show _ →L[R] _ from M.obj.ρ (φ gx.1)) gx.2 - gx.2))
  change S.topologicalClosure ≤ S.topologicalClosure.comap
    (show _ →L[R] _ from M.obj.ρ γ).toLinearMap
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
    change (show _ →L[R] _ from M.obj.ρ γ)
      ((show _ →L[R] _ from M.obj.ρ (φ g)) x - x) ∈ S.topologicalClosure
    rw [map_sub]
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(h, (show _ →L[R] _ from M.obj.ρ γ) x), ?_⟩
    have hact : M.obj.ρ (φ h) * M.obj.ρ γ = M.obj.ρ γ * M.obj.ρ (φ g) := by
      rw [← map_mul, ← map_mul, heq]
    exact congrArg (fun f ↦
      (show _ →L[R] _ from f) x - (show _ →L[R] _ from M.obj.ρ γ) x) hact
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      (show _ →L[R] _ from M.obj.ρ γ).continuous

/-- Arithmetic translates with the same image in `Q` induce the same closed
quotient map.  The difference is a geometric relation, so this statement is
independent of the chosen lift used below. -/
theorem quotient_map_independent (M : NoncommCompactRepresentation.Cat R Γ)
    {γ δ : Γ} (h : ψ γ = ψ δ) :
    (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mapQ
        (NoncommCompactTensor.relations R G (restrict R G Γ φ M))
        (show _ →L[R] _ from M.obj.ρ γ).toLinearMap
        (relations_stable R G Γ Q φ ψ hexact M γ) =
      (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mapQ
        (NoncommCompactTensor.relations R G (restrict R G Γ φ M))
        (show _ →L[R] _ from M.obj.ρ δ).toLinearMap
        (relations_stable R G Γ Q φ ψ hexact M δ) := by
  have hmem : γ * δ⁻¹ ∈ MonoidHom.range φ.toMonoidHom := by
    rw [hexact]
    change ψ (γ * δ⁻¹) = 1
    simp only [map_mul, map_inv, h, mul_inv_cancel]
  obtain ⟨g, hg⟩ := hmem
  change φ g = γ * δ⁻¹ at hg
  have heq : φ g * δ = γ := by
    rw [hg]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  apply LinearMap.ext
  intro x
  refine Submodule.Quotient.induction_on _ x ?_
  intro y
  change (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQ
      ((show _ →L[R] _ from M.obj.ρ γ) y) =
    (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQ
      ((show _ →L[R] _ from M.obj.ρ δ) y)
  have hmul := congrArg (fun f : End M.obj.V ↦
    (show _ →L[R] _ from f) y) (M.obj.ρ.map_mul (φ g) δ)
  change (show _ →L[R] _ from M.obj.ρ (φ g * δ)) y =
    (show _ →L[R] _ from M.obj.ρ (φ g))
      ((show _ →L[R] _ from M.obj.ρ δ) y) at hmul
  rw [heq] at hmul
  rw [hmul]
  apply (Submodule.Quotient.eq _).2
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨(g, (show _ →L[R] _ from M.obj.ρ δ) y), rfl⟩

/-- The quotient-group action comes from translating representatives. -/
def action (M : NoncommCompactRepresentation.Cat R Γ) : Action (NoncommCompactModule R) Q where
  V := quotient R G Γ φ M
  ρ := { toFun := fun q ↦
          { toLinearMap := (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mapQ
              (NoncommCompactTensor.relations R G (restrict R G Γ φ M))
              (show _ →L[R] _ from M.obj.ρ (Function.surjInv hsurj q)).toLinearMap
              (relations_stable R G Γ Q φ ψ hexact M (Function.surjInv hsurj q))
            cont := continuous_quot_lift _
              ((NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQL.continuous.comp
                (show _ →L[R] _ from M.obj.ρ (Function.surjInv hsurj q)).continuous) }
         map_one' := by
           apply ContinuousLinearMap.ext
           intro x
           change (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mapQ
               (NoncommCompactTensor.relations R G (restrict R G Γ φ M))
               (show _ →L[R] _ from M.obj.ρ (Function.surjInv hsurj (1 : Q))).toLinearMap
               (relations_stable R G Γ Q φ ψ hexact M
                 (Function.surjInv hsurj (1 : Q))) x = x
           rw [quotient_map_independent R G Γ Q φ ψ hexact M
             (γ := Function.surjInv hsurj (1 : Q)) (δ := (1 : Γ))
             (by rw [Function.surjInv_eq hsurj, map_one])]
           refine Submodule.Quotient.induction_on _ x ?_
           intro y
           change (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQ
               ((show _ →L[R] _ from M.obj.ρ (1 : Γ)) y) =
             (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQ y
           rw [M.obj.ρ.map_one]
           rfl
         map_mul' := by
           intro q r
           apply ContinuousLinearMap.ext
           intro x
           refine Submodule.Quotient.induction_on _ x ?_
           intro y
           change (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQ
               ((show _ →L[R] _ from M.obj.ρ
                 (Function.surjInv hsurj (q * r))) y) =
             (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQ
               ((show _ →L[R] _ from M.obj.ρ (Function.surjInv hsurj q))
                 ((show _ →L[R] _ from M.obj.ρ (Function.surjInv hsurj r)) y))
           calc
             _ = (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQ
                 ((show _ →L[R] _ from M.obj.ρ
                   (Function.surjInv hsurj q * Function.surjInv hsurj r)) y) := by
                   have hlin := quotient_map_independent R G Γ Q φ ψ hexact M
                     (γ := Function.surjInv hsurj (q * r))
                     (δ := Function.surjInv hsurj q * Function.surjInv hsurj r)
                     (by
                       rw [Function.surjInv_eq hsurj, map_mul,
                         Function.surjInv_eq hsurj, Function.surjInv_eq hsurj])
                   have hpoint := congrArg (fun f ↦ f (Submodule.Quotient.mk y)) hlin
                   simp only [Submodule.mapQ_apply] at hpoint
                   change (Submodule.Quotient.mk
                       ((show _ →L[R] _ from M.obj.ρ
                         (Function.surjInv hsurj (q * r))) y)) =
                     Submodule.Quotient.mk
                       ((show _ →L[R] _ from M.obj.ρ
                         (Function.surjInv hsurj q * Function.surjInv hsurj r)) y) at hpoint
                   exact hpoint
             _ = _ := congrArg (fun f : End M.obj.V ↦
                 (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mkQ
                   ((show _ →L[R] _ from f) y))
                 (M.obj.ρ.map_mul (Function.surjInv hsurj q)
                   (Function.surjInv hsurj r)) }

/-- Quotient topology and joint continuity give the actual residual compact action. -/
theorem action_continuous (M : NoncommCompactRepresentation.Cat R Γ) :
    NoncommCompactRepresentation.continuousAction R Q (action R G Γ Q φ ψ hexact hsurj M) := by
  let Rrel := NoncommCompactTensor.relations R G (restrict R G Γ φ M)
  let p : Γ × M.obj.V.toModule → Q × (quotient R G Γ φ M).toModule :=
    fun gx ↦ (ψ gx.1, Rrel.mkQ gx.2)
  have hp : Topology.IsQuotientMap p :=
    Topology.IsQuotientMap.of_surjective_continuous (by
      rintro ⟨q, x⟩
      obtain ⟨γ, rfl⟩ := hsurj q
      obtain ⟨y, rfl⟩ := Rrel.mkQ_surjective x
      exact ⟨(γ, y), rfl⟩)
      ((ψ.continuous.comp continuous_fst).prodMk (Rrel.mkQL.continuous.comp continuous_snd))
  apply hp.continuous_iff.mpr
  apply (Rrel.mkQL.continuous.comp M.property).congr
  rintro ⟨γ, x⟩
  change Rrel.mkQ ((show _ →L[R] _ from M.obj.ρ γ) x) =
    Rrel.mapQ Rrel
      (show _ →L[R] _ from M.obj.ρ (Function.surjInv hsurj (ψ γ))).toLinearMap
      (relations_stable R G Γ Q φ ψ hexact M
        (Function.surjInv hsurj (ψ γ))) (Rrel.mkQ x)
  have hlin := quotient_map_independent R G Γ Q φ ψ hexact M
    (γ := γ) (δ := Function.surjInv hsurj (ψ γ))
    (by rw [Function.surjInv_eq hsurj])
  have hpoint := congrArg (fun f ↦ f (Submodule.Quotient.mk x)) hlin
  simp only [Submodule.mapQ_apply] at hpoint
  change (Submodule.Quotient.mk ((show _ →L[R] _ from M.obj.ρ γ) x)) =
    Submodule.Quotient.mk
      ((show _ →L[R] _ from M.obj.ρ (Function.surjInv hsurj (ψ γ))) x) at hpoint
  exact hpoint

/-- Geometric coinvariants retaining the independent arithmetic quotient action. -/
def obj (M : NoncommCompactRepresentation.Cat R Γ) : NoncommCompactRepresentation.Cat R Q :=
  ⟨action R G Γ Q φ ψ hexact hsurj M, action_continuous R G Γ Q φ ψ hexact hsurj M⟩

/-- Equivariant continuous coefficient maps preserve closed relations. -/
theorem map_relations {M N : NoncommCompactRepresentation.Cat R Γ} (f : M ⟶ N) :
    NoncommCompactTensor.relations R G (restrict R G Γ φ M) ≤
    (NoncommCompactTensor.relations R G (restrict R G Γ φ N)).comap
      (show _ →L[R] _ from f.hom.hom).toLinearMap := by
  let SM := Submodule.span R (Set.range (fun gx : G × M.obj.V.toModule ↦
    (show _ →L[R] _ from M.obj.ρ (φ gx.1)) gx.2 - gx.2))
  let SN := Submodule.span R (Set.range (fun gx : G × N.obj.V.toModule ↦
    (show _ →L[R] _ from N.obj.ρ (φ gx.1)) gx.2 - gx.2))
  change SM.topologicalClosure ≤ SN.topologicalClosure.comap
    (show _ →L[R] _ from f.hom.hom).toLinearMap
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.2
    rintro _ ⟨⟨g, x⟩, rfl⟩
    change M.obj.V.toModule at x
    change (show _ →L[R] _ from f.hom.hom)
      ((show _ →L[R] _ from M.obj.ρ (φ g)) x - x) ∈ SN.topologicalClosure
    rw [map_sub]
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(g, (show _ →L[R] _ from f.hom.hom) x), ?_⟩
    have h := congrArg (fun a ↦ (show _ →L[R] _ from a) x) (f.hom.comm (φ g))
    exact congrArg (fun y ↦ y - (show _ →L[R] _ from f.hom.hom) x) h.symm
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      (show _ →L[R] _ from f.hom.hom).continuous

/-- Actual closed-quotient coefficient morphism with residual equivariance. -/
def map {M N : NoncommCompactRepresentation.Cat R Γ} (f : M ⟶ N) :
    obj R G Γ Q φ ψ hexact hsurj M ⟶ obj R G Γ Q φ ψ hexact hsurj N :=
  ObjectProperty.homMk
    { hom :=
        { toLinearMap := (NoncommCompactTensor.relations R G (restrict R G Γ φ M)).mapQ
            (NoncommCompactTensor.relations R G (restrict R G Γ φ N))
            (show _ →L[R] _ from f.hom.hom).toLinearMap (map_relations R G Γ φ f)
          cont := continuous_quot_lift _
            ((NoncommCompactTensor.relations R G (restrict R G Γ φ N)).mkQL.continuous.comp
              (show _ →L[R] _ from f.hom.hom).continuous) }
      comm := fun q ↦ by
        apply ContinuousLinearMap.ext
        intro x
        refine Submodule.Quotient.induction_on
          (NoncommCompactTensor.relations R G (restrict R G Γ φ M)) x ?_
        intro y
        change M.obj.V.toModule at y
        change (NoncommCompactTensor.relations R G (restrict R G Γ φ N)).mkQ
            ((show _ →L[R] _ from f.hom.hom)
              ((show _ →L[R] _ from M.obj.ρ (Function.surjInv hsurj q)) y)) =
          (NoncommCompactTensor.relations R G (restrict R G Γ φ N)).mkQ
            ((show _ →L[R] _ from N.obj.ρ (Function.surjInv hsurj q))
              ((show _ →L[R] _ from f.hom.hom) y))
        exact congrArg (fun a : M.obj.V.toModule →L[R] N.obj.V.toModule ↦
          (NoncommCompactTensor.relations R G (restrict R G Γ φ N)).mkQ
            ((show _ →L[R] _ from a) y))
          (f.hom.comm (Function.surjInv hsurj q)) }

/-- Derivation is performed in all compact arithmetic representations. -/
def functor : NoncommCompactRepresentation.Cat R Γ ⥤ NoncommCompactRepresentation.Cat R Q where
  obj := obj R G Γ Q φ ψ hexact hsurj
  map := map R G Γ Q φ ψ hexact hsurj
  map_id := by
    intro M
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ContinuousLinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on
      (NoncommCompactTensor.relations R G (restrict R G Γ φ M)) x ?_
    intro y
    rfl
  map_comp := by
    intro M N P f g
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ContinuousLinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on
      (NoncommCompactTensor.relations R G (restrict R G Γ φ M)) x ?_
    intro y
    rfl

instance functor_additive : (functor R G Γ Q φ ψ hexact hsurj).Additive where
  map_add := by
    intro X Y f g
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ContinuousLinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on
      (NoncommCompactTensor.relations R G (restrict R G Γ φ X)) x ?_
    intro y
    rfl

end NoncommResidualCoinvariants
