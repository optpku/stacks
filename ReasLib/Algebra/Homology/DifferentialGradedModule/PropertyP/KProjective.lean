module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Orthogonal
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Limits
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.MappingConeComparison
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Telescope
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category
public import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Property P modules are K-projective
-/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory

noncomputable section

namespace DifferentialGradedModule.PropertyP.OneCell

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}
variable (M : DifferentialGradedModule.{u, v} A)

private theorem zeroModule_id : 𝟙 (zeroModule.{u, v} A) = 0 :=
  (zeroModule_isZero A).eq_of_src _ _

/-- The one-cell filtration starts at the explicit zero module and is then constant. -/
def stage : ℕ → DifferentialGradedModule.{u, v} A
  | 0 => zeroModule A
  | _ + 1 => M

/-- The first inclusion is zero; all subsequent inclusions are identities. -/
def step : ∀ n, stage M n ⟶ stage M (n + 1)
  | 0 => 0
  | _ + 1 => 𝟙 M

set_option backward.isDefEq.respectTransparency false in
/-- The one-cell cocone has identity components at every positive stage. -/
def toCocone : Functor.ofSequence (step M) ⟶ (Functor.const ℕ).obj M :=
  NatTrans.ofSequence (fun n => match n with | 0 => 0 | _ + 1 => 𝟙 M)
    (by intro n; cases n <;> simp [step, stage, Category.id_comp, Category.comp_id])

/-- A cocone on the constant tail is determined by its first positive component. -/
theorem cocone_app_succ (s : Cocone (Functor.ofSequence (step M))) (n : ℕ) :
    s.ι.app (n + 1) = s.ι.app 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := s.w (homOfLE (Nat.le_add_right (n + 1) 1))
    rw [Functor.ofSequence_map_homOfLE_succ] at h
    change (𝟙 M) ≫ s.ι.app (n + 1 + 1) = s.ι.app (n + 1) at h
    rw [Category.id_comp] at h
    exact h.trans ih

/-- Descent is the literal first positive cocone component, with no colimit selection. -/
def isColimit : IsColimit (Cocone.mk M (toCocone M)) where
  desc s := s.ι.app 1
  fac s n := by
    cases n with
    | zero => exact (zeroModule_isZero A).eq_of_src _ _
    | succ n =>
      change (𝟙 M) ≫ s.ι.app 1 = s.ι.app (n + 1)
      rw [Category.id_comp]
      exact (cocone_app_succ M s n).symm
  uniq s f hf := by
    have h := hf 1
    change (𝟙 M) ≫ f = s.ι.app 1 at h
    simpa only [Category.id_comp] using h

/-- The successive pieces are the cell itself, then explicit zero modules. -/
def piece : ℕ → DifferentialGradedModule.{u, v} A
  | 0 => M
  | _ + 1 => zeroModule A

/-- The first quotient projection is the identity, and the remaining projections are zero. -/
def projection : ∀ n, stage M (n + 1) ⟶ piece M n
  | 0 => 𝟙 M
  | _ + 1 => 0

set_option backward.isDefEq.respectTransparency false in
theorem zero_comp (n : ℕ) : step M n ≫ projection M n = 0 := by
  cases n <;> simp [step, projection, stage, piece, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Each one-cell row is split short exact, using only identity and zero splittings. -/
theorem shortExact (n : ℕ) :
    (ShortComplex.mk (step M n) (projection M n) (zero_comp M n)).ShortExact := by
  cases n with
  | zero =>
    exact (show (ShortComplex.mk (step M 0) (projection M 0) (zero_comp M 0)).Splitting from
      { r := 0
        s := 𝟙 M
        f_r := by simp [step, stage, zeroModule_id]
        s_g := by simp [projection, piece, Category.id_comp]
        id := by simp [step, projection, stage, Category.id_comp] }).shortExact
  | succ n =>
    exact (show (ShortComplex.mk (step M (n + 1)) (projection M (n + 1))
        (zero_comp M (n + 1))).Splitting from
      { r := 𝟙 M
        s := 0
        f_r := by simp [step, stage, Category.id_comp]
        s_g := by simp [projection, piece, zeroModule_id]
        id := by simp [step, projection, stage, Category.id_comp] }).shortExact

set_option backward.isDefEq.respectTransparency false in
/-- Zero-source inclusions and identities are split even before forgetting the differential. -/
theorem step_mem (n : ℕ) : admissibleMonomorphisms A (step M n) := by
  cases n with
  | zero =>
    change IsSplitMono ((forgetToGraded A).map (0 : zeroModule A ⟶ M))
    refine ⟨⟨0, ?_⟩⟩
    rw [comp_zero, ← CategoryTheory.Functor.map_id]
    simp [zeroModule_id]
  | succ n =>
    change IsSplitMono ((forgetToGraded A).map (𝟙 M))
    rw [CategoryTheory.Functor.map_id]
    infer_instance

end DifferentialGradedModule.PropertyP.OneCell

namespace DifferentialGradedModule.HasPropertyP

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem coproduct_kProjective {I : Type*}
    (M : I → DifferentialGradedModule.{u, v} A)
    [HasColimit (Discrete.functor M)]
    [PreservesColimit (Discrete.functor M) (toK A)]
    (hM : ∀ i, Homotopy.kProjective A ((toK A).obj (M i))) :
    Homotopy.kProjective A ((toK A).obj (∐ M)) := by
  intro N f hN
  apply (isColimitOfHasCoproductOfPreservesColimit (toK A) M).hom_ext
  intro i
  change (toK A).map (Sigma.ι M i.as) ≫ f =
    (toK A).map (Sigma.ι M i.as) ≫ 0
  rw [comp_zero]
  exact hM i.as ((toK A).map (Sigma.ι M i.as) ≫ f) hN

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem piece_kProjective {M : DifferentialGradedModule.{u, v} A}
    (p : PropertyP.Piece A M) : Homotopy.kProjective A ((toK A).obj M) := by
  have h : Homotopy.kProjective A
      ((toK A).obj (∐ fun i : p.index => shift A.regularModule (p.degree i))) := by
    apply coproduct_kProjective
    intro i N f hN
    letI := ModuleCat.subsingleton_of_isZero (hN (-p.degree i))
    apply (CochainDGAlgebra.RegularModule.homotopyLinearEquivHomology
      A N.obj (p.degree i)).injective
    exact Subsingleton.elim _ _
  intro N f hN
  apply (cancel_epi ((toK A).mapIso p.iso).inv).1
  rw [comp_zero]
  exact h ((toK A).map p.iso.inv ≫ f) hN

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem admissible_triangle_distinguished
    (S : ShortComplex (DifferentialGradedModule.{u, v} A))
    (σ : ShortComplex.GradedSplitting S) :
    ShortComplex.associatedTriangleK S σ ∈
      distTriang
        (K R (DifferentialGradedModule.{u, v} A)) := by
  exact CategoryTheory.Pretriangulated.isomorphic_distinguished _
    (Homotopy.mappingCone_triangleK_distinguished A S.f) _
    (ShortComplex.mappingConeTriangleIso S σ).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A right DG module with property P is K-projective in the intrinsic homotopy category. -/
@[stacks 09KM "property-P modules are K-projective"]
theorem kProjective {P : DifferentialGradedModule.{u, v} A} (hP : HasPropertyP A P) :
    Homotopy.kProjective A ((toK A).obj P) := by
  obtain ⟨F⟩ := hP
  letI : (toK A).Additive := toK_additive A
  letI : (toK A).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive (toK A)
  let KP := (Homotopy.acyclic A).leftOrthogonal
  have hstage : ∀ n, KP ((toK A).obj (F.stage n)) := by
    intro n
    induction n with
    | zero =>
      intro N f hN
      exact ((toK A).map_isZero F.stageZero).eq_of_src _ _
    | succ n ih =>
      obtain ⟨Q, g, hz, ha, _⟩ :=
        ShortComplex.hasAssociatedConeRow_of_admissibleMono (F.step n) (F.step_mem n)
      let S := CategoryTheory.ShortComplex.mk (F.step n) g hz
      let e : Q ≅ F.piece n :=
        ha.shortExact.gIsCokernel.coconePointUniqueUpToIso (F.shortExact n).gIsCokernel
      have hQ : KP ((toK A).obj Q) := by
        intro N f hN
        apply (cancel_epi ((toK A).mapIso e).inv).1
        rw [comp_zero]
        exact piece_kProjective (F.pieceData n) (((toK A).mapIso e).inv ≫ f) hN
      obtain ⟨σ⟩ := ha.nonempty_gradedSplitting
      exact KP.ext_of_isTriangulatedClosed₂ _
        (admissible_triangle_distinguished S σ) ih hQ
  let S := F.telescopeShortComplex
  obtain ⟨σ⟩ := F.telescopeIsAdmissibleShortExact.nonempty_gradedSplitting
  exact KP.ext_of_isTriangulatedClosed₃ _
    (admissible_triangle_distinguished S σ)
    (coproduct_kProjective F.stage hstage) (coproduct_kProjective F.stage hstage)

/-- Lemma 22.20.2 (09KM): every morphism from a property P right DG module to an acyclic right
DG module is zero in the intrinsic homotopy category. -/
@[stacks 09KM]
theorem hom_eq_zero_of_acyclic {P N : DifferentialGradedModule.{u, v} A}
    (hP : HasPropertyP A P) (hN : Homotopy.acyclic A ((toK A).obj N))
    (f : (toK A).obj P ⟶ (toK A).obj N) : f = 0 := by
  exact hP.kProjective f hN

/-- A quasi-isomorphism between property-P modules is already invertible in the homotopy
category. Postcomposition is bijective out of either K-projective object. -/
theorem isIso_of_quasiIso {P Q : DifferentialGradedModule.{u, v} A}
    (hP : HasPropertyP A P) (hQ : HasPropertyP A Q)
    (f : (toK A).obj P ⟶ (toK A).obj Q) (hf : quasiIso A f) : IsIso f := by
  have hP' : (Homotopy.acyclic A).trW.isColocal ((toK A).obj P) := by
    rw [CategoryTheory.ObjectProperty.isColocal_trW]
    exact hP.kProjective
  have hQ' : (Homotopy.acyclic A).trW.isColocal ((toK A).obj Q) := by
    rw [CategoryTheory.ObjectProperty.isColocal_trW]
    exact hQ.kProjective
  rw [QuasiIso.eq_trW] at hf
  obtain ⟨g, hg⟩ := (hQ' f hf).surjective (𝟙 _)
  refine ⟨⟨g, ?_, hg⟩⟩
  apply (hP' f hf).injective
  simp [Category.assoc, hg]

set_option backward.isDefEq.respectTransparency false in
/-- A specified coproduct of regular shifts has the one-cell property-P filtration. -/
theorem of_piece {M : DifferentialGradedModule.{u, v} A}
    (p : PropertyP.Piece A M) : HasPropertyP A M := by
  let emptyPiece : PropertyP.Piece A (zeroModule.{u, v} A) :=
    { index := PEmpty.{v + 1}
      degree := fun i => i.elim
      iso :=
        { hom := 0
          inv := 0
          hom_inv_id := by
            simpa using ((zeroModule_isZero A).eq_of_src
              (0 : zeroModule A ⟶ zeroModule A) (𝟙 _))
          inv_hom_id := by apply Sigma.hom_ext; intro i; exact i.elim } }
  let pieceData : ∀ n, PropertyP.Piece A (PropertyP.OneCell.piece M n)
    | 0 => p
    | _ + 1 => emptyPiece
  exact ⟨{
    stage := PropertyP.OneCell.stage M
    step := PropertyP.OneCell.step M
    toCocone := PropertyP.OneCell.toCocone M
    isColimit := PropertyP.OneCell.isColimit M
    stageZero := zeroModule_isZero A
    piece := PropertyP.OneCell.piece M
    projection := PropertyP.OneCell.projection M
    zero_comp := PropertyP.OneCell.zero_comp M
    shortExact := PropertyP.OneCell.shortExact M
    step_mem := PropertyP.OneCell.step_mem M
    piece_mem := fun n => ⟨pieceData n⟩
    pieceData := pieceData }⟩

/-- The regular module has the explicit one-cell filtration. The singleton piece uses the
zero-shift transport, and the empty tail pieces have both arrows equal to zero. -/
@[stacks 09KK "property P of the regular module"]
theorem regular (A : CochainDGAlgebra.{u, v} R) :
    HasPropertyP A A.regularModule :=
  of_piece
    { index := PUnit.{v + 1}
      degree := fun _ => 0
      iso := (Shift.zeroApp A.regularModule).symm ≪≫
        (coproductUniqueIso (fun _ : PUnit.{v + 1} => shift A.regularModule 0)).symm }

end DifferentialGradedModule.HasPropertyP
