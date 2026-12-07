module

public import Mathlib.CategoryTheory.Endomorphism
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.DualNumber
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
public import ReasLib.RingTheory.DualNumber.Derivation
public import ReasLib.RingTheory.RingHom.SquareZero.Split
public import ReasLib.RingTheory.RingHom.SquareZero.IsoClass

/-!
# Tangent classes and infinitesimal automorphisms of flat algebras

The dual-number fibre of the residue slice classifies first-order flat algebra
extensions. Its tangent classes are parametrized by naive cotangent Ext¹, and
the automorphisms of its trivial object are parametrized by derivations.
-/

@[expose] public section

open CategoryTheory Functor ArtinianLocalAlgCat TrivSqZeroExt
open RingHom.SquareZeroExtension
open scoped TensorProduct

noncomputable section

universe u

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

set_option backward.privateInPublic true

/-- Flat-algebra morphisms are determined by their base and ring maps. -/
private theorem tangent_hom_ext {Q R : FlatAlgebraCat Λ k} (f g : Q ⟶ R)
    (hb : f.baseHom = g.baseHom) (hr : f.toRingHom = g.toRingHom) : f = g := by
  rcases f with ⟨fb, fr, fc⟩
  rcases g with ⟨gb, gr, gc⟩
  cases hb
  cases hr
  have h : fc = gc := Subsingleton.elim _ _
  cases h
  rfl


/-- The derivation-induced endomorphism commutes with the dual-number coefficient map. -/
private theorem idAddEpsilonHom_commutes
    (P : Type u) [CommRing P] [Algebra k P] (D : Derivation k P P) :
    (DualNumber.autOfDerivation D).toRingHom.comp
        (algebraMap (trivialDeformationObj Λ k P).base.carrier (trivialDeformationObj Λ k P).algebra) =
      (algebraMap (trivialDeformationObj Λ k P).base.carrier (trivialDeformationObj Λ k P).algebra).comp
        (ArtinianLocalAlgCat.Hom.hom (𝟙 (dualNumber Λ k))).toRingHom := by
  apply RingHom.ext
  intro x
  change DualNumber.autOfDerivation D (dualNumberRingHom Λ k P x) =
    dualNumberRingHom Λ k P x
  rw [dualNumberRingHom_apply, DualNumber.autOfDerivation_apply]
  ext <;> simp [Derivation.map_algebraMap, Algebra.smul_def, algebraMap_eq_inl]

/-- The derivation-induced endomorphism induces a base-change isomorphism. -/
private theorem idAddEpsilonHom_isIsoTensor
    (P : Type u) [CommRing P] [Algebra k P] (D : Derivation k P P) :
    Function.Bijective (canonicalTensorMap
      (Q := trivialDeformationObj Λ k P) (P := trivialDeformationObj Λ k P)
      (𝟙 (dualNumber Λ k)) (DualNumber.autOfDerivation D).toRingHom
      (idAddEpsilonHom_commutes Λ k P D)) := by
  let f : DualNumber P →ₐ[(dualNumber Λ k).carrier] DualNumber P :=
    { (DualNumber.autOfDerivation D).toRingHom with
      commutes' := fun r ↦ RingHom.congr_fun (idAddEpsilonHom_commutes Λ k P D) r }
  let F := AlgHom.liftEquiv (dualNumber Λ k).carrier (dualNumber Λ k).carrier
    (DualNumber P) (DualNumber P) f
  have h : (F : _ → DualNumber P) =
      f ∘ TensorProduct.lid (dualNumber Λ k).carrier (DualNumber P) := by
    funext t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a q => exact (f.toLinearMap.map_smul a q).symm
    | add x y hx hy =>
      simpa only [_root_.map_add, Function.comp_apply] using congrArg₂ (· + ·) hx hy
  change Function.Bijective F
  rw [h]
  have he : (DualNumber.equivOfDerivation D : DualNumber P → DualNumber P) = f := by
    funext x
    exact AlgHom.congr_fun (DualNumber.equivOfDerivation_toAlgHom D) x
  rw [← he]
  exact (DualNumber.equivOfDerivation D).bijective.comp
    (TensorProduct.lid (dualNumber Λ k).carrier (DualNumber P)).bijective

/-- The endomorphism of the trivial flat algebra induced by a derivation. -/
def idAddEpsilonHom (P : Type u) [CommRing P] [Algebra k P] (D : Derivation k P P) :
    trivialDeformationObj Λ k P ⟶ trivialDeformationObj Λ k P :=
  Hom.of (𝟙 (dualNumber Λ k)) (DualNumber.autOfDerivation D).toRingHom
    (by exact idAddEpsilonHom_commutes Λ k P D) (by exact idAddEpsilonHom_isIsoTensor Λ k P D)

/-- The underlying ring map of the derivation-induced flat algebra endomorphism. -/
theorem idAddEpsilonHom_toRingHom (P : Type u) [CommRing P] [Algebra k P]
    (D : Derivation k P P) :
    (idAddEpsilonHom Λ k P D).toRingHom = (DualNumber.autOfDerivation D).toRingHom := rfl

/-- The derivation-induced endomorphism reduces to the identity on the residue algebra. -/
private theorem infEndOfDerivation_over
    (P : Type u) [CommRing P] [Algebra k P] (D : Derivation k P P) :
    idAddEpsilonHom Λ k P D ≫ trivialDeformationToResidue Λ k P =
      trivialDeformationToResidue Λ k P := by
  apply tangent_hom_ext Λ k
  · rfl
  · apply RingHom.ext
    intro x
    change (DualNumber.autOfDerivation D x).fst = x.fst
    rw [DualNumber.autOfDerivation_apply]
    simp

/-- The derivation-induced endomorphism in the dual-number fibre of the residue slice. -/
private def infEndOfDerivation
    (P : Type u) [CommRing P] [Algebra k P] (D : Derivation k P P) :
    trivialDeformationFiber Λ k P ⟶ trivialDeformationFiber Λ k P :=
  let f : trivialDeformationOver Λ k P ⟶ trivialDeformationOver Λ k P :=
    Over.homMk (idAddEpsilonHom Λ k P D) (infEndOfDerivation_over Λ k P D)
  ⟨f, by
    change (deformationForget Λ k P).IsHomLift ((deformationForget Λ k P).map f) f
    exact IsHomLift.map _ _⟩

/-- Opposite derivations induce mutually inverse endomorphisms in the residue slice fibre. -/
private theorem infEndOfDerivation_comp_neg
    (P : Type u) [CommRing P] [Algebra k P] (D : Derivation k P P) :
    infEndOfDerivation Λ k P D ≫ infEndOfDerivation Λ k P (-D) =
      𝟙 (trivialDeformationFiber Λ k P) := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  apply tangent_hom_ext Λ k
  · rfl
  · change (DualNumber.autOfDerivation (-D)).toRingHom.comp
      (DualNumber.autOfDerivation D).toRingHom = RingHom.id (DualNumber P)
    exact congrArg AlgHom.toRingHom (by
      simpa only [neg_add_cancel, DualNumber.autOfDerivation_zero] using
        DualNumber.autOfDerivation_comp (-D) D)

/-- A derivation gives an automorphism of the trivial dual-number deformation reducing to
identity on the residue algebra, with inverse induced by its negative. -/
def infAutOfDerivation (P : Type u) [CommRing P] [Algebra k P] (D : Derivation k P P) :
    Aut (trivialDeformationFiber Λ k P) where
  hom := by exact infEndOfDerivation Λ k P D
  inv := by exact infEndOfDerivation Λ k P (-D)
  hom_inv_id := by exact infEndOfDerivation_comp_neg Λ k P D
  inv_hom_id := by simpa only [neg_neg] using infEndOfDerivation_comp_neg Λ k P (-D)

/-- Addition of derivations corresponds to composition of infinitesimal automorphisms. -/
theorem infAutOfDerivation_map_add (P : Type u) [CommRing P] [Algebra k P]
    (D E : Derivation k P P) :
    infAutOfDerivation Λ k P (D + E) =
      infAutOfDerivation Λ k P D * infAutOfDerivation Λ k P E := by
  apply Aut.ext
  apply Subtype.ext
  apply Over.OverMorphism.ext
  apply tangent_hom_ext Λ k
  · rfl
  · exact congrArg AlgHom.toRingHom (DualNumber.autOfDerivation_comp D E).symm

/-- The dual-number kernel coefficient is mapped to the coefficient algebra. -/
private def kernelToAlgebra (P : Type u) [CommRing P] [Algebra k P] :
    KernelModule (fstHom k k k).toRingHom →ₗ[k] P :=
  (Algebra.linearMap k P).comp (RingHom.SquareZeroExtension.kernelEquiv_fst k k).toLinearMap

/-- The coefficient map applies the algebra map to the infinitesimal coordinate. -/
private theorem kernelToAlgebra_apply (P : Type u) [CommRing P] [Algebra k P]
    (x : KernelModule (fstHom k k k).toRingHom) :
    kernelToAlgebra k P x = algebraMap k P (val x).snd := rfl

/-- The coefficientwise dual-number map commutes with the first projections. -/
private theorem trivialSolution_comm_right (P : Type u) [CommRing P] [Algebra k P] :
    (fstHom P P P).toRingHom.comp (dualNumberRingHom Λ k P) =
      (structureMap : k →+* P).comp (fstHom k k k).toRingHom := by
  apply RingHom.ext
  intro x
  exact congrArg TrivSqZeroExt.fst (dualNumberRingHom_apply Λ k P x)

/-- The trivial dual-number extension induces the coefficient algebra map on kernels. -/
private theorem trivialSolution_induces (P : Type u) [CommRing P] [Algebra k P] :
    ∀ x : KernelModule (fstHom k k k).toRingHom,
      RingHom.SquareZeroExtension.kernelEquiv_fst P P
        (kerMapOf (fstHom k k k).toRingHom (dualNumberRingHom Λ k P)
          (fstHom P P P).toRingHom (trivialSolution_comm_right Λ k P) x) =
        kernelToAlgebra k P x := by
  intro x
  rw [kernelEquiv_fst_apply, kernelToAlgebra_apply, Solution.kerMapOf_apply]
  exact congrArg TrivSqZeroExt.snd
    (dualNumberRingHom_apply Λ k P _)

/-- The trivial square-zero solution over the dual-number coefficient projection has
middle ring the dual numbers of the coefficient algebra. -/
def trivialSolution (P : Type u) [CommRing P] [Algebra k P] :
    Solution (B := P) (N := P) (fstHom k k k).toRingHom (kernelToAlgebra k P) :=
  Solution.of (fstHom k k k).toRingHom (kernelToAlgebra k P)
    (dualNumberRingHom Λ k P) (fstHom P P P).toRingHom
    (by exact trivialSolution_comm_right Λ k P) (RingHom.SquareZeroExtension.kernelEquiv_fst P P)
    (by exact trivialSolution_induces Λ k P)

/-- The carrier of the trivial square-zero solution is the dual-number ring. -/
theorem trivialSolution_carrier (P : Type u) [CommRing P] [Algebra k P] :
    (trivialSolution Λ k P).carrier = DualNumber P := rfl

/-- A square-zero solution inducing the coefficient algebra map is flat over the dual numbers. -/
private theorem ofSolution_flat (P : Type u) [CommRing P] [Algebra k P]
    (S : Solution (B := P) (N := P) (fstHom k k k).toRingHom (kernelToAlgebra k P)) :
    -- Local instance justification (proof-local temporary data): unpack the stored explicit ring structure of the solution.
    letI := S.commRing
    -- Local instance justification (noncanonical choice): the dual-number algebra on the solution carrier is determined by its structure morphism.
    letI : Algebra (dualNumber Λ k).carrier S.carrier := S.fromA'.toAlgebra
    Module.Flat (dualNumber Λ k).carrier S.carrier := sorry

/-- The projection of a square-zero solution commutes with the residue coefficient map. -/
private theorem ofSolution_commutes (P : Type u) [CommRing P] [Algebra k P]
    (S : Solution (B := P) (N := P) (fstHom k k k).toRingHom (kernelToAlgebra k P)) :
    -- Local instance justification (proof-local temporary data): unpack the stored explicit ring structure of the solution.
    letI := S.commRing
    -- Local instance justification (noncanonical choice): the dual-number algebra on the solution carrier is determined by its structure morphism.
    letI : Algebra (dualNumber Λ k).carrier S.carrier := S.fromA'.toAlgebra
    S.toB.comp (algebraMap (dualNumber Λ k).carrier S.carrier) =
      (algebraMap (ofResidue Λ k P).base.carrier (ofResidue Λ k P).algebra).comp
        (ArtinianLocalAlgCat.dualNumberToResidue Λ k).hom.toRingHom := by
  exact S.comm_right

/-- The residue projection of a square-zero solution induces a base-change isomorphism. -/
private theorem ofSolution_isIsoTensor (P : Type u) [CommRing P] [Algebra k P]
    (S : Solution (B := P) (N := P) (fstHom k k k).toRingHom (kernelToAlgebra k P)) :
    -- Local instance justification (proof-local temporary data): unpack the stored explicit ring structure of the solution.
    letI := S.commRing
    -- Local instance justification (noncanonical choice): the dual-number algebra on the solution carrier is determined by its structure morphism.
    letI : Algebra (dualNumber Λ k).carrier S.carrier := S.fromA'.toAlgebra
    -- Local instance justification (proof-local temporary data): flatness is supplied by the law for this explicit solution.
    letI : Module.Flat (dualNumber Λ k).carrier S.carrier := by exact ofSolution_flat Λ k P S
    Function.Bijective (canonicalTensorMap
      (Q := of (dualNumber Λ k) S.carrier) (P := ofResidue Λ k P)
      (ArtinianLocalAlgCat.dualNumberToResidue Λ k) S.toB
      (ofSolution_commutes Λ k P S)) := by
  letI := S.commRing
  letI := S.isSquareZero
  letI : Algebra (dualNumber Λ k).carrier S.carrier := S.fromA'.toAlgebra
  letI : SMul (dualNumber Λ k).carrier S.carrier := S.fromA'.toAlgebra.toSMul
  letI : Module (dualNumber Λ k).carrier S.carrier := Algebra.toModule
  letI : Module.Flat (dualNumber Λ k).carrier S.carrier := ofSolution_flat Λ k P S
  letI : Algebra (dualNumber Λ k).carrier k :=
    algebraAlong (Q := of (dualNumber Λ k) S.carrier) (P := ofResidue Λ k P)
      (ArtinianLocalAlgCat.dualNumberToResidue Λ k)
  let f : k ⊗[(dualNumber Λ k).carrier] S.carrier →ₐ[k] P := by
    letI : Algebra (dualNumber Λ k).carrier P :=
      compAlgebraAlong (Q := of (dualNumber Λ k) S.carrier) (P := ofResidue Λ k P)
        (ArtinianLocalAlgCat.dualNumberToResidue Λ k)
    letI : IsScalarTower (dualNumber Λ k).carrier k P :=
      IsScalarTower.of_algebraMap_eq' rfl
    exact AlgHom.liftEquiv (dualNumber Λ k).carrier k S.carrier P
      { S.toB with
        commutes' := fun r ↦ RingHom.congr_fun (ofSolution_commutes Λ k P S) r }
  change Function.Bijective f
  have hf (q : S.carrier) : f (1 ⊗ₜ[(dualNumber Λ k).carrier] q) = S.toB q := by
    change (1 : k) • S.toB q = S.toB q
    exact one_smul k _
  have hrep (t : k ⊗[(dualNumber Λ k).carrier] S.carrier) :
      ∃ q : S.carrier, t = 1 ⊗ₜ[(dualNumber Λ k).carrier] q := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul a q =>
      let scalar : (dualNumber Λ k).carrier := inl a
      refine ⟨scalar • q, ?_⟩
      rw [← TensorProduct.smul_tmul]
      have ha : scalar • (1 : k) = a := by
        change a * 1 = a
        exact mul_one a
      rw [ha]
    | add x y hx hy =>
      obtain ⟨q, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := hy
      exact ⟨q + r, (TensorProduct.tmul_add _ _ _).symm⟩
  let e : KernelModule (fstHom k k k).toRingHom :=
    ofMem (show (DualNumber.eps : DualNumber k) ∈ RingHom.ker (fstHom k k k).toRingHom from rfl)
  let z : KernelModule S.toB := kerMapOf (fstHom k k k).toRingHom
    S.fromA' S.toB S.comm_right e
  have hz : S.kernelEquiv z = 1 := by
    exact (S.induces e).trans (by
      change algebraMap k P 1 = 1
      exact map_one _)
  have heps (q : S.carrier) :
      S.kernelEquiv (S.toB q • z) = S.toB q := by
    rw [S.kernelEquiv.map_smul, hz, smul_eq_mul, mul_one]
  let eps : (dualNumber Λ k).carrier := DualNumber.eps
  have hzero (q : S.carrier) (hq : S.toB q = 0) :
      (1 : k) ⊗ₜ[(dualNumber Λ k).carrier] q = 0 := by
    let x : KernelModule S.toB := ofMem hq
    obtain ⟨r, hr⟩ := S.isSquareZero.surjective (S.kernelEquiv x)
    have hx : S.toB r • z = x := S.kernelEquiv.injective ((heps r).trans hr)
    have hq' : q = eps • r := by
      have hv := congrArg (fun y : RingHom.ker S.toB ↦ y.val)
        ((smul_ker_image S.toB r z).symm.trans hx)
      change r * S.fromA' DualNumber.eps = q at hv
      change q = S.fromA' DualNumber.eps * r
      exact hv.symm.trans (mul_comm _ _)
    rw [hq', ← TensorProduct.smul_tmul]
    have hε : eps • (1 : k) = 0 := by
      change (0 : k) * 1 = 0
      exact zero_mul _
    rw [hε, TensorProduct.zero_tmul]
  constructor
  · intro t u htu
    have ht : f (t - u) = 0 := by rw [_root_.map_sub, htu, sub_self]
    obtain ⟨q, hq⟩ := hrep (t - u)
    rw [hq, hf] at ht
    exact sub_eq_zero.mp (hq.trans (hzero q ht))
  · intro p
    obtain ⟨q, rfl⟩ := S.isSquareZero.surjective p
    exact ⟨1 ⊗ₜ[(dualNumber Λ k).carrier] q, hf q⟩

/-- A square-zero solution defines the isomorphism class of a flat dual-number deformation. -/
def ofSolution (P : Type u) [CommRing P] [Algebra k P]
    (S : Solution (B := P) (N := P) (fstHom k k k).toRingHom (kernelToAlgebra k P)) :
    Functor.tangentSpace (deformationForget Λ k P) :=
  -- Local instance justification (proof-local temporary data): unpack the stored explicit ring structure of the solution.
  letI := S.commRing
  -- Local instance justification (noncanonical choice): the dual-number algebra on the solution carrier is determined by its structure morphism.
  letI : Algebra (dualNumber Λ k).carrier S.carrier := S.fromA'.toAlgebra
  -- Local instance justification (proof-local temporary data): flatness is supplied by the law for this explicit solution.
  letI : Module.Flat (dualNumber Λ k).carrier S.carrier := by exact ofSolution_flat Λ k P S
  let hom : of (dualNumber Λ k) S.carrier ⟶ ofResidue Λ k P :=
    Hom.of (ArtinianLocalAlgCat.dualNumberToResidue Λ k) S.toB
      (ofSolution_commutes Λ k P S) (by exact ofSolution_isIsoTensor Λ k P S)
  tangentSpace.mk (deformationForget Λ k P)
    (Fiber.mk (rfl : (deformationForget Λ k P).obj (Over.mk hom) = dualNumber Λ k))

/-- Two solutions determine the same tangent class exactly when they admit a fitting map
of their identity connecting diagram. -/
theorem ofSolution_iso_iff (P : Type u) [CommRing P] [Algebra k P]
    (S T : Solution (B := P) (N := P) (fstHom k k k).toRingHom (kernelToAlgebra k P)) :
    ofSolution Λ k P S = ofSolution Λ k P T ↔ Nonempty (FittingMap (compare S T)) := sorry

/-- The solution-to-deformation map descends to isomorphism classes of solutions. -/
def ofIsoClass (P : Type u) [CommRing P] [Algebra k P] :
    IsoClass (fstHom k k k).toRingHom P (kernelToAlgebra k P) →
      Functor.tangentSpace (deformationForget Λ k P) :=
  Quotient.lift (ofSolution Λ k P) (fun S T h ↦ (ofSolution_iso_iff Λ k P S T).mpr h)

/-- The map on isomorphism classes agrees with the map on solution representatives. -/
theorem ofIsoClass_mk (P : Type u) [CommRing P] [Algebra k P]
    (S : Solution (B := P) (N := P) (fstHom k k k).toRingHom (kernelToAlgebra k P)) :
    ofIsoClass Λ k P (isoClassMk S) = ofSolution Λ k P S := rfl

/-- A naive cotangent Ext¹ class defines a tangent class through the chart based at the
trivial dual-number solution. -/
def ofExtClass (P : Type u) [CommRing P] [Algebra k P]
    (ξ : extOneNaiveCotangent k P P) :
    Functor.tangentSpace (deformationForget Λ k P) :=
  ofIsoClass Λ k P (isoClassEquiv (trivialSolution Λ k P) ξ)

/-- The zero Ext¹ class represents the trivial dual-number deformation. -/
theorem ofExtClass_zero (P : Type u) [CommRing P] [Algebra k P] :
    ofExtClass Λ k P 0 =
      tangentSpace.mk (deformationForget Λ k P) (trivialDeformationFiber Λ k P) := by
  unfold ofExtClass
  rw [isoClassEquiv_zero, ofIsoClass_mk]
  rfl

/-- Naive cotangent Ext¹ classes bijectively parametrize flat dual-number deformation classes. -/
theorem ofExtClass_bijective (P : Type u) [CommRing P] [Algebra k P] :
    Function.Bijective (ofExtClass Λ k P) := sorry

/-- Derivations bijectively parametrize automorphisms of the trivial dual-number deformation
that reduce to the identity on the residue algebra. -/
theorem infAutOfDerivation_bijective (P : Type u) [CommRing P] [Algebra k P] :
    Function.Bijective (infAutOfDerivation Λ k P) := by
  constructor
  · intro D E h
    apply Derivation.ext
    intro p
    have hp := congrArg
      (fun a : Aut (trivialDeformationFiber Λ k P) ↦
        (a.hom.val.left.toRingHom (inl p)).snd) h
    change (DualNumber.autOfDerivation D (inl p)).snd =
      (DualNumber.autOfDerivation E (inl p)).snd at hp
    simpa [DualNumber.autOfDerivation_apply] using hp
  · intro a
    let φ : trivialDeformationObj Λ k P ⟶ trivialDeformationObj Λ k P := a.hom.val.left
    let g : DualNumber P →+* DualNumber P := φ.toRingHom
    have hb : φ.baseHom = 𝟙 (dualNumber Λ k) := by
      exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (deformationForget Λ k P)
        (trivialDeformationOver Λ k P) (trivialDeformationOver Λ k P)
        (𝟙 (dualNumber Λ k)) a.hom.val a.hom.property).symm
    have hfst (q : DualNumber P) : (g q).fst = q.fst := by
      exact congrArg (fun g ↦ g.toRingHom q) (Over.w a.hom.val)
    have hc (x : (dualNumber Λ k).carrier) :
        g (dualNumberRingHom Λ k P x) = dualNumberRingHom Λ k P x := by
      have h := RingHom.congr_fun φ.commutes x
      change g (dualNumberRingHom Λ k P x) =
        dualNumberRingHom Λ k P (φ.baseHom.hom x) at h
      rw [hb] at h
      exact h
    let f : DualNumber P →ₐ[k] DualNumber P :=
      { toRingHom := g
        commutes' := fun r ↦ by
          change g (algebraMap k (DualNumber P) r) = algebraMap k (DualNumber P) r
          have h := hc (inl r)
          rw [dualNumberRingHom_apply] at h
          rw [algebraMap_eq_inl']
          simpa only [fst_inl, snd_inl, map_zero, inl, fst_mk, snd_mk] using h }
    -- The coefficient of ε in the image of a constant is the inverse parameter.
    let D : Derivation k P P :=
      { toLinearMap := ((sndHom P P).restrictScalars k).comp
          (f.toLinearMap.comp (inlAlgHom k P P).toLinearMap)
        map_one_eq_zero' := by
          change (g (inl 1)).snd = 0
          rw [inl_one, map_one]
          rfl
        leibniz' := fun p q ↦ by
          change (g (inl (p * q))).snd =
            p * (g (inl q)).snd + q * (g (inl p)).snd
          rw [← inl_mul_inl, map_mul, DualNumber.snd_mul, hfst, hfst]
          simp [mul_comm] }
    have heps : g DualNumber.eps = DualNumber.eps := by
      have h := hc DualNumber.eps
      rw [dualNumberRingHom_apply] at h
      simpa only [DualNumber.fst_eps, DualNumber.snd_eps, map_zero, map_one,
        DualNumber.eps, inr, fst_mk, snd_mk] using h
    have hinr (p : P) : g (inr p) = inr p := by
      have h : (inr p : DualNumber P) = DualNumber.eps * inl p := by
        ext <;> simp
      rw [h, map_mul, heps]
      ext <;> simp [hfst]
    refine ⟨D, ?_⟩
    apply Aut.ext
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply tangent_hom_ext Λ k
    · exact hb.symm
    · apply RingHom.ext
      change ∀ q : DualNumber P, DualNumber.autOfDerivation D q = g q
      intro q
      have hq : g q = g (inl q.fst) + inr q.snd := by
        conv_lhs => rw [← q.inl_fst_add_inr_snd_eq, _root_.map_add, hinr]
      rw [DualNumber.autOfDerivation_apply, hq]
      ext <;> simp [D, f, hfst, add_comm]

end FlatAlgebraCat
