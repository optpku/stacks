module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Power

/-!
# Canonical changes of degree for relative projective quadruples

For `e = a * d`, keep the structure morphism, take the `a`th tensor power of
the line bundle, and restrict the graded map to the `e`th Veronese pieces.
The maps use the existing recursive tensor-power comparison, not a chosen
comparison isomorphism.
-/

@[expose] public section

open CategoryTheory Opposite SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeProjDegreeQuadruple

variable {S T : Scheme.{u}} {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf} {d : ℕ}

/-- Restriction of the graded map to degrees divisible by `a * d`, followed by
the canonical rebracketing into powers of `L^a`. -/
def powerPsi (q : RelativeProjDegreeQuadruple 𝒜 d T) (a n : ℕ) :
    𝒜 (Int.ofNat (n * (a * d))) ⟶
      (Scheme.Modules.pushforward q.morphism).obj
        (RingedSpace.TensorPower.sheaf
          (RingedSpace.TensorPower.sheaf q.lineBundle a) n) :=
  eqToHom (congrArg (fun k : ℕ ↦ 𝒜 (Int.ofNat k)) (Nat.mul_assoc n a d).symm) ≫
    q.psi (n * a) ≫
      (Scheme.Modules.pushforward q.morphism).map
        (RingedSpace.TensorPower.mulIso q.lineBundle a n).inv

/-- The degree-one map of the restricted Veronese family is its actual adjoint. -/
def powerDegreeOneMap (q : RelativeProjDegreeQuadruple 𝒜 d T) (a : ℕ) :
    (Scheme.Modules.pullback q.morphism).obj (𝒜 (Int.ofNat (1 * (a * d)))) ⟶
      RingedSpace.TensorPower.sheaf
        (RingedSpace.TensorPower.sheaf q.lineBundle a) 1 :=
  ((Scheme.Modules.pullbackPushforwardAdjunction q.morphism).homEquiv
    (𝒜 (Int.ofNat (1 * (a * d))))
    (RingedSpace.TensorPower.sheaf
      (RingedSpace.TensorPower.sheaf q.lineBundle a) 1)).symm (powerPsi q a 1)

/-- Multiplicativity and the original degree-one epimorphism imply that the
restricted positive-degree map onto the corresponding tensor power is epi. -/
theorem powerDegreeOneMap_epi (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (a : ℕ) (ha : 1 ≤ a) : Epi (powerDegreeOneMap q a) := sorry

/-- The restricted components preserve the unit and multiplication, and have the stated adjoint. -/
theorem powerPsi_laws (q : RelativeProjDegreeQuadruple 𝒜 d T) (a : ℕ) :
      (∀ U : S.Opens,
        (((powerPsi q a 0).val.app (op U)).hom)
            (Eq.mp (RelativeProjDegreeQuadruple.sourceZeroSectionEq 𝒜 U (a * d))
              (𝒜.one (op U))) =
          TensorPower.oneSection T.sheaf (RingedSpace.TensorPower.sheaf q.lineBundle a) (op (q.morphism ⁻¹ᵁ U))) ∧
      (∀ (U : S.Opens) (i j : ℕ)
        (x : Γ(𝒜 (Int.ofNat (i * (a * d))), U))
        (y : Γ(𝒜 (Int.ofNat (j * (a * d))), U)),
        (((powerPsi q a (i + j)).val.app (op U)).hom
            (Eq.mp (RelativeProjDegreeQuadruple.sourceMulSectionEq 𝒜 U i j (a * d))
              (𝒜.mul (op U) (Int.ofNat (i * (a * d)))
                (Int.ofNat (j * (a * d))) x y))) =
          TensorPower.mulSection T.sheaf (RingedSpace.TensorPower.sheaf q.lineBundle a) (op (q.morphism ⁻¹ᵁ U)) i j
            (((powerPsi q a i).val.app (op U)).hom x)
            (((powerPsi q a j).val.app (op U)).hom y)) ∧
      (((Scheme.Modules.pullbackPushforwardAdjunction q.morphism).homEquiv
          (𝒜 (Int.ofNat (1 * (a * d))))
          (RingedSpace.TensorPower.sheaf (RingedSpace.TensorPower.sheaf q.lineBundle a) 1)).toFun (powerDegreeOneMap q a) = powerPsi q a 1) := sorry

/-- The canonical degree multiplication `(d,f,L,ψ) ↦ (a*d,f,L^a,ψ|)`. -/
def power (q : RelativeProjDegreeQuadruple 𝒜 d T) (a : ℕ) (ha : 1 ≤ a) :
    RelativeProjDegreeQuadruple 𝒜 (a * d) T := by
  let L := RingedSpace.TensorPower.sheaf q.lineBundle a
  let psi := powerPsi q a
  let degreeOneMap := powerDegreeOneMap q a
  have laws := powerPsi_laws q a
  exact {
    morphism := q.morphism
    lineBundle := L
    lineBundle_invertible :=
      Scheme.Modules.Invertible.tensorPower_isInvertible q.lineBundle_invertible a
    psi := psi
    psi_map_one := laws.1
    psi_map_mul := laws.2.1
    degreeOneMap := degreeOneMap
    degreeOneMap_spec := laws.2.2
    degreeOne_surjective := powerDegreeOneMap_epi q a ha }

/-- The degree change does not change the structure morphism. -/
theorem power_morphism (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (a : ℕ) (ha : 1 ≤ a) : (power q a ha).morphism = q.morphism := rfl

/-- The new line bundle is the specified tensor power. -/
theorem power_lineBundle (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (a : ℕ) (ha : 1 ≤ a) :
    (power q a ha).lineBundle = RingedSpace.TensorPower.sheaf q.lineBundle a := rfl

/-- Every new homogeneous component is the explicit restricted component. -/
theorem power_psi (q : RelativeProjDegreeQuadruple 𝒜 d T)
    (a : ℕ) (ha : 1 ≤ a) (n : ℕ) :
    (power q a ha).psi n = powerPsi q a n := rfl

/-- A positive divisible target degree has positive quotient. -/
theorem quotient_positive {e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (h : d ∣ e) :
    1 ≤ e / d := by
  exact Nat.div_pos (Nat.le_of_dvd he h) hd

/-- The canonical degree transition along divisibility, using the determined
quotient `e / d` and transporting only the arithmetic degree equality. -/
def transition (q : RelativeProjDegreeQuadruple 𝒜 d T) {e : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (h : d ∣ e) :
    RelativeProjDegreeQuadruple 𝒜 e T :=
  (Nat.div_mul_cancel h) ▸ power q (e / d) (quotient_positive hd he h)

/-- The explicit Veronese degree change preserves the actual structure morphism. -/
theorem transition_morphism (q : RelativeProjDegreeQuadruple 𝒜 d T) {e : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (h : d ∣ e) :
    (transition q hd he h).morphism = q.morphism := by
  have transport_morphism {i j : ℕ} (hij : i = j)
      (p : RelativeProjDegreeQuadruple 𝒜 i T) :
      (hij ▸ p).morphism = p.morphism := by
    subst j
    rfl
  exact transport_morphism (Nat.div_mul_cancel h)
    (power q (e / d) (quotient_positive hd he h))

/-- Tensor-power degree change preserves strict equivalence of quadruples. -/
theorem power_strictlyEquivalent {q q' : RelativeProjDegreeQuadruple 𝒜 d T}
    (h : StrictlyEquivalent 𝒜 d q q') (a : ℕ) (ha : 1 ≤ a) :
    StrictlyEquivalent 𝒜 (a * d) (power q a ha) (power q' a ha) := sorry

/-- Divisibility degree transitions preserve strict equivalence. -/
theorem transition_strictlyEquivalent {q q' : RelativeProjDegreeQuadruple 𝒜 d T}
    (hqq' : StrictlyEquivalent 𝒜 d q q') {e : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e) (h : d ∣ e) :
    StrictlyEquivalent 𝒜 e (transition q hd he h) (transition q' hd he h) := sorry

/-- Veronese restriction commutes with geometric pullback, including all homogeneous maps. -/
theorem power_canonicalPullback {T' : Scheme.{u}} (g : T' ⟶ T)
    (q : RelativeProjDegreeQuadruple 𝒜 d T) (a : ℕ) (ha : 1 ≤ a) :
    StrictlyEquivalent 𝒜 (a * d) (power (canonicalPullback g q) a ha)
      (canonicalPullback g (power q a ha)) := sorry

end AlgebraicGeometry.RelativeProjDegreeQuadruple

namespace AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.IsAssociatedToQuadruples

variable {S : Scheme.{u}} {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
variable {d e : ℕ} {F_d : Scheme.RelativeProjDegreeFunctor S 𝒜 d}
  {F_e : Scheme.RelativeProjDegreeFunctor S 𝒜 e}

/-- Use the explicit representative from the degreewise classification. The
transition below is independent of this representative by strict equivalence. -/
def representative (h : F_d.IsAssociatedToQuadruples) (T : Scheme.{u})
    (x : F_d.toFunctor.obj (op T)) : RelativeProjDegreeQuadruple 𝒜 d T :=
  h.quadrupleOf T x

/-- The explicit representative satisfies the classification relation. -/
theorem representative_spec (h : F_d.IsAssociatedToQuadruples) (T : Scheme.{u})
    (x : F_d.toFunctor.obj (op T)) : h.associated T x (h.representative T x) :=
  h.quadrupleOf_spec T x

/-- The point classified by an actual quadruple, with uniqueness supplied by
the classification's equality criterion. -/
def pointOf (h : F_d.IsAssociatedToQuadruples) (T : Scheme.{u})
    (q : RelativeProjDegreeQuadruple 𝒜 d T) : F_d.toFunctor.obj (op T) :=
  h.classify T q

/-- The classifying point represents exactly the supplied quadruple. -/
theorem pointOf_spec (h : F_d.IsAssociatedToQuadruples) (T : Scheme.{u})
    (q : RelativeProjDegreeQuadruple 𝒜 d T) : h.associated T (h.pointOf T q) q :=
  h.classify_spec T q

/-- Strictly equivalent representatives determine the same classifying point. -/
theorem pointOf_eq_of_strictlyEquivalent (h : F_d.IsAssociatedToQuadruples)
    (T : Scheme.{u}) (q q' : RelativeProjDegreeQuadruple 𝒜 d T)
    (hqq' : RelativeProjDegreeQuadruple.StrictlyEquivalent 𝒜 d q q') :
    h.pointOf T q = h.pointOf T q' :=
  (h.eq_iff T _ _ q q' (h.pointOf_spec T q) (h.pointOf_spec T q')).mpr hqq'

/-- Degree transition on classified points: tensor-power the representative,
restrict its Veronese map, then take its class in the target degree. -/
def transitionPoint (hD : F_d.IsAssociatedToQuadruples)
    (hE : F_e.IsAssociatedToQuadruples) (hde : d ∣ e)
    (T : Scheme.{u}) (x : F_d.toFunctor.obj (op T)) : F_e.toFunctor.obj (op T) :=
  hE.pointOf T ((hD.representative T x).transition F_d.degree_pos F_e.degree_pos hde)

/-- Any representative, not just the selected one, computes the degree transition. -/
theorem transitionPoint_eq (hD : F_d.IsAssociatedToQuadruples)
    (hE : F_e.IsAssociatedToQuadruples) (hde : d ∣ e)
    (T : Scheme.{u}) (x : F_d.toFunctor.obj (op T))
    (q : RelativeProjDegreeQuadruple 𝒜 d T) (hq : hD.associated T x q) :
    transitionPoint hD hE hde T x =
      hE.pointOf T (q.transition F_d.degree_pos F_e.degree_pos hde) := by
  apply pointOf_eq_of_strictlyEquivalent
  apply RelativeProjDegreeQuadruple.transition_strictlyEquivalent
  exact (hD.eq_iff T x x (hD.representative T x) q
    (hD.representative_spec T x) hq).mp rfl

/-- Canonical tensor/restriction degree transition, natural for geometric pullback. -/
def transition (hD : F_d.IsAssociatedToQuadruples)
    (hE : F_e.IsAssociatedToQuadruples) (hde : d ∣ e) :
    F_d.toFunctor ⟶ F_e.toFunctor where
  app T := TypeCat.ofHom (transitionPoint hD hE hde T.unop)
  naturality := sorry

/-- The transition keeps the structure morphism of its quadruple. -/
theorem transition_baseMap (hD : F_d.IsAssociatedToQuadruples)
    (hE : F_e.IsAssociatedToQuadruples) (hde : d ∣ e) :
    transition hD hE hde ≫ F_e.baseMap = F_d.baseMap := by
  ext T x
  let q := hD.representative T.unop x
  have ht := hE.base_eq T.unop _
    (q.transition F_d.degree_pos F_e.degree_pos hde)
    (hE.pointOf_spec T.unop _)
  exact ht.symm.trans
    ((RelativeProjDegreeQuadruple.transition_morphism q
      F_d.degree_pos F_e.degree_pos hde).trans
        (hD.base_eq T.unop x q (hD.representative_spec T.unop x)))

/-- Changing a positive degree to itself fixes the represented point. -/
theorem transition_self (hD : F_d.IsAssociatedToQuadruples) :
    transition hD hD (dvd_refl d) = 𝟙 F_d.toFunctor := sorry

/-- Iterated restriction and tensor powers agree with the direct degree transition. -/
theorem transition_comp {f : ℕ} {F_f : Scheme.RelativeProjDegreeFunctor S 𝒜 f}
    (hD : F_d.IsAssociatedToQuadruples) (hE : F_e.IsAssociatedToQuadruples)
    (hF : F_f.IsAssociatedToQuadruples) (hde : d ∣ e) (hef : e ∣ f) :
    transition hD hE hde ≫ transition hE hF hef =
      transition hD hF (dvd_trans hde hef) := sorry

end AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.IsAssociatedToQuadruples
