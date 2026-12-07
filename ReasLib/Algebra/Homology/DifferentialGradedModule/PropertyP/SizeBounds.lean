module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Coproduct
public import Mathlib.Logic.Small.Basic
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Independent universe bounds for property P

Smallness here is degreewise, in a universe `s` independent of the coefficient and module
universes. These are size obstructions, with no choice of a resized algebra or module.
The nonzero hypothesis is essential: the zero module has an empty cellular presentation over
any algebra.
-/

@[expose] public section

universe u v s

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : CochainDGAlgebra.{u, v} R}
variable {P : DifferentialGradedModule.{u, v} A}

namespace PropertyP.Piece

/-- An actual regular-cell summand bounds every degree of the algebra. The shifted regular
cell is a retract of the piece; its degree `n - Q.degree i` recovers `A.X n`.
An empty presentation supplies no such index and imposes no bound on the algebra. -/
theorem small_algebra_of_index (Q : Piece A P) (i : Q.index)
    [∀ n : ℤ, Small.{s} (P.X n)] : ∀ n : ℤ, Small.{s} (A.X n) := by
  letI := DifferentialGradedModule.Coproduct.hasColimit (fun j : Q.index ↦ Q.summand j)
  haveI : IsSplitMono (Q.ι i) := by
    dsimp only [Piece.ι]
    infer_instance
  intro n
  let E := forgetToGraded A ⋙ Graded.eval A (n - Q.degree i)
  haveI : Mono (E.map (Q.ι i)) := inferInstance
  have hs : Small.{s} ((Q.summand i).X (n - Q.degree i)) :=
    small_of_injective (f := (Q.ι i).hom (n - Q.degree i))
      ((ModuleCat.mono_iff_injective (E.map (Q.ι i))).1 inferInstance)
  simpa [Piece.summand, shift_X] using hs

end PropertyP.Piece

namespace PropertyP.Filtration

set_option backward.isDefEq.respectTransparency false in
/-- Each successive quotient is degreewise small if the filtered object is. The stage cocone
maps are injective, since the step maps are admissible monomorphisms and the cocone is an
exhaustive sequential colimit. A successor quotient is a degreewise surjective image of its
stage, so inherits the same size bound. -/
theorem small_piece_of_small (F : Filtration A P)
    [∀ k : ℤ, Small.{s} (P.X k)] (n : ℕ) (k : ℤ) :
    Small.{s} ((F.piece n).X k) := by
  let E := forgetToGraded A ⋙ Graded.eval A k
  have hstep (j : ℕ) : Mono (E.map (F.step j)) := by
    obtain ⟨r, hr⟩ := (isAdmissibleMono_iff_exists_retraction (F.step j)).1 (F.step_mem j)
    apply (ModuleCat.mono_iff_injective _).2
    intro x y hxy
    have hleft (z : (F.stage j).X k) : r.hom k ((F.step j).hom k z) = z :=
      congrArg (fun f : Graded.Hom (F.stage j).toGraded (F.stage j).toGraded ↦
        f.hom k z) hr
    exact (hleft x).symm.trans ((congrArg (r.hom k) hxy).trans (hleft y))
  have hmaps (i j : ℕ) (hij : i ≤ j) :
      Mono ((F.diagram ⋙ E).map (homOfLE hij)) := by
    induction j, hij using Nat.le_induction with
    | base =>
        change Mono ((F.diagram ⋙ E).map (𝟙 i))
        rw [CategoryTheory.Functor.map_id]
        infer_instance
    | succ j hij ih =>
        haveI := ih
        haveI : Mono ((F.diagram ⋙ E).map (homOfLE (Nat.le_succ j))) := by
          simpa only [Functor.comp_map, Functor.comp_obj, SequentialFiltration.diagram,
            SequentialColimitFiltration.diagram, Functor.ofSequence_obj,
            Functor.ofSequence_map_homOfLE_succ] using
            hstep j
        rw [show homOfLE (Nat.le_succ_of_le hij) =
          homOfLE hij ≫ homOfLE (Nat.le_succ j) from Subsingleton.elim _ _, Functor.map_comp]
        infer_instance
  letI : ∀ (i j : ℕ) (f : i ⟶ j), Mono ((F.diagram ⋙ E).map f) :=
    fun i j f ↦ hmaps i j (leOfHom f)
  have hc := isColimitOfPreserves E F.isColimit
  -- Keep the base-ring universe independent of the module universe.
  letI : AB5OfSize.{0, 0} AddCommGrpCat.{v} :=
    AB5OfSize_of_univLE.{0, 0, v, v} _
  letI : HasExactColimitsOfShape (Under (n + 1)) (ModuleCat.{v} R) :=
    HasExactColimitsOfShape.domain_of_functor _
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
  haveI : Mono (E.map (F.toCocone.app (n + 1))) :=
    hc.mono_ι_app_of_isFiltered (n + 1)
  letI : Small.{s} ((F.stage (n + 1)).X k) :=
    small_of_injective (β := P.X k) (f := (F.toCocone.app (n + 1)).hom k)
      ((ModuleCat.mono_iff_injective
      (E.map (F.toCocone.app (n + 1)))).1 inferInstance)
  have hs := (DifferentialGradedModule.ShortComplex.shortExact_map_forgetToComplex
    (F.shortExact n)).map_of_exact
    (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) k)
  haveI : Epi (E.map (F.projection n)) := hs.epi_g
  exact small_of_surjective (f := (F.projection n).hom k)
    ((ModuleCat.epi_iff_surjective (E.map (F.projection n))).1 inferInstance)

/-- An exhaustive filtration of a nonzero object starting at zero must attach a cell.
If every index were empty, all successive pieces, hence all stages and their colimit, would
be zero. This is an existence statement, not a choice of a cell as mathematical data. -/
theorem exists_piece_index_of_nonzero (F : Filtration A P) (hP : ¬ IsZero P) :
    ∃ n : ℕ, Nonempty (F.pieceData n).index := by
  by_contra h
  have hpiece (n : ℕ) : IsZero (F.piece n) := by
    let Q := F.pieceData n
    haveI : IsEmpty Q.index := ⟨fun i ↦ h ⟨n, ⟨i⟩⟩⟩
    letI := DifferentialGradedModule.Coproduct.hasColimit (fun i : Q.index ↦ Q.summand i)
    apply IsZero.of_mono Q.iso.hom
    apply (colimit.isColimit (Discrete.functor (fun i : Q.index ↦ Q.summand i))).isZero_pt
    exact (Functor.isZero_iff _).2 (fun j ↦ isEmptyElim j.as)
  have hstage (n : ℕ) : IsZero (F.stage n) := by
    induction n with
    | zero => exact F.stageZero
    | succ n ih =>
        exact (F.shortExact n).exact.isZero_of_both_isZero ih (hpiece n)
  exact hP (F.isColimit.isZero_pt ((Functor.isZero_iff _).2 hstage))

/-- A nonzero degreewise small property-P filtered module bounds the algebra in the same
independent universe. No smallness of the indexing types is assumed. -/
theorem small_algebra_of_nonzero (F : Filtration A P) (hP : ¬ IsZero P)
    [∀ n : ℤ, Small.{s} (P.X n)] : ∀ n : ℤ, Small.{s} (A.X n) := by
  obtain ⟨n, ⟨i⟩⟩ := F.exists_piece_index_of_nonzero hP
  letI : ∀ k : ℤ, Small.{s} ((F.piece n).X k) := F.small_piece_of_small n
  exact (F.pieceData n).small_algebra_of_index i

/-- If the algebra fails the degreewise bound, a degreewise small filtered module is zero. -/
theorem isZero_of_not_small (F : Filtration A P)
    [∀ n : ℤ, Small.{s} (P.X n)] (hA : ¬ ∀ n : ℤ, Small.{s} (A.X n)) :
    IsZero P := by
  by_contra hP
  exact hA (F.small_algebra_of_nonzero hP)

end PropertyP.Filtration

namespace HasPropertyP

/-- Property P on a nonzero degreewise small object forces the same bound on the algebra. -/
theorem small_algebra_of_nonzero (h : HasPropertyP A P) (hP : ¬ IsZero P)
    [∀ n : ℤ, Small.{s} (P.X n)] : ∀ n : ℤ, Small.{s} (A.X n) := by
  obtain ⟨F⟩ := h
  exact F.small_algebra_of_nonzero hP

/-- A degreewise small property-P object is zero when the algebra fails that size bound. -/
theorem isZero_of_not_small (h : HasPropertyP A P)
    [∀ n : ℤ, Small.{s} (P.X n)] (hA : ¬ ∀ n : ℤ, Small.{s} (A.X n)) :
    IsZero P := by
  obtain ⟨F⟩ := h
  exact F.isZero_of_not_small hA

end HasPropertyP

end DifferentialGradedModule
