module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldTraceStalkResolution
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LocalHomTargetComparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldHomCochainComparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison.QuasiIso
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldHomTargetAcyclicity
variable (k : Type u) [Field k] (n : ℕ) [NeZero n]
variable {R : Type (u + 1)} [Ring R]
variable (h : ActualRootsModule.Coeff.{u} n →+* R)
variable (hc : ∀ (a : ActualRootsModule.Coeff.{u} n) (r : R), h a * r = r * h a)
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} Rᵐᵒᵖ)]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))]
variable [∀ Y : Scheme.{u}, EnoughInjectives (Sheaf Y.smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n)))]
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose (NoncommLocalHom.modules h)]
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose
  (ModuleCat.restrictScalars (NoncommLocalHom.opScalarHom h hc))]

section Column
variable (F : Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} R))
variable [Finite ((FieldFiniteHomStalk.stalk k R).obj F)]

/-- The actual field-target augmentation is Hom-acyclic for this finite source.
The proof uses regular-A injectivity at the stalk and a specified contraction;
it does not use exactness of Hom_A(F,-) on arbitrary short exact sequences. -/
theorem column_quasiIso :
    QuasiIso (((FieldFiniteHomStalk.localHom k h hc F).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (ResidualNormalizedRootsTrace.fieldTargetNatMap (k := k) n)) := by
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (FieldFiniteHomStalk.stalkAb k Rᵐᵒᵖ)).1
  apply (FieldFiniteHomStalk.quasiIso_iff k h hc F _).2
  exact FieldTraceStalkResolution.mapped_fieldTargetNatMap_quasiIso k n
    (FieldFiniteHomStalk.moduleHom k h F)
end Column

variable (L : ChainComplex (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology (ModuleCat.{u + 1} R)) ℕ)
variable {J K : CochainComplex (Sheaf (Spec (CommRingCat.of k)).smallEtaleTopology
  (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))) ℕ}
variable (g : J ⟶ K)

set_option backward.isDefEq.respectTransparency false in
/-- Finite-diagonal first-quadrant totalization preserves a map which is a
quasi-isomorphism in every specified target column. The hypothesis is on the
actual Hom columns, not merely on g; no source-flatness claim is hidden here. -/
theorem total_quasiIso
    (columns : ∀ i : ℕ, QuasiIso
      (((FieldFiniteHomStalk.localHom k h hc (L.X i)).mapHomologicalComplex (ComplexShape.up ℕ)).map g)) :
    QuasiIso (LocalHomTargetComparison.map h hc (Spec (CommRingCat.of k)) L g) := by
  let Y := Spec (CommRingCat.of k)
  let e (T : CochainComplex (Sheaf Y.smallEtaleTopology
      (ModuleCat.{u + 1} (ActualRootsModule.Coeff.{u} n))) ℕ) (i : ℕ) :
      NoncommLocalHomComplex.column h hc Y L T i ≅
        ((FieldFiniteHomStalk.localHom k h hc (L.X i)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj T :=
    HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) (by
      intro j j' hj
      change j + 1 = j' at hj
      subst j'
      simp [NoncommLocalHomComplex.column,
        FieldFiniteHomStalk.localHom, Y])
  have hcol (i : ℕ) : QuasiIso (LocalHomTargetComparison.columnMap h hc Y L g i) := by
    apply (quasiIso_iff_of_arrow_mk_iso (LocalHomTargetComparison.columnMap h hc Y L g i)
      (((FieldFiniteHomStalk.localHom k h hc (L.X i)).mapHomologicalComplex
        (ComplexShape.up ℕ)).map g)
      (Arrow.isoMk (e J i) (e K i) (by
        ext j : 1
        simp only [e, HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f,
          Iso.refl_hom, LocalHomTargetComparison.columnMap]
        ext U α
        rfl))).2
    exact columns i
  have hcols (p : ℤ) : QuasiIso ((LocalHomTargetComparison.bicomplexMap h hc Y L g).f p) := by
    by_cases hp : 0 ≤ p
    · rcases (show ∃ i : ℕ, (i : ℤ) = p from ⟨p.toNat, by omega⟩) with ⟨i, rfl⟩
      letI := hcol i
      letI : QuasiIso (HomologicalComplex.extendMap
          (LocalHomTargetComparison.columnMap h hc Y L g i) ComplexShape.embeddingUpNat) :=
        (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance
      haveI : QuasiIso ((LocalHomTargetComparison.bicomplexMap h hc Y L g).f (i : ℤ) ≫
          (NoncommLocalHomComplex.integerColumnIso h hc Y L K i).hom) := by
        rw [LocalHomTargetComparison.integerColumnIso_naturality]
        infer_instance
      exact quasiIso_of_comp_right _
        (NoncommLocalHomComplex.integerColumnIso h hc Y L K i).hom
    · haveI := (NoncommLocalHomComplex.bicomplex_column_negative h hc Y L J p (by omega)).isIso
        (NoncommLocalHomComplex.bicomplex_column_negative h hc Y L K p (by omega))
        ((LocalHomTargetComparison.bicomplexMap h hc Y L g).f p)
      infer_instance
  haveI := HomologicalComplex₂.Total.Map.quasiIso_of_columnwise
    (NoncommLocalHomComplex.bicomplex_finiteSupport h hc Y L J)
    (NoncommLocalHomComplex.bicomplex_finiteSupport h hc Y L K)
    (LocalHomTargetComparison.bicomplexMap h hc Y L g) hcols
  haveI : QuasiIso ((NoncommLocalHomComplex.totalIso h hc Y L J).hom ≫
      LocalHomTargetComparison.integerMap h hc Y L g) := by
    rw [← LocalHomTargetComparison.totalIso_naturality]
    infer_instance
  haveI : QuasiIso (LocalHomTargetComparison.integerMap h hc Y L g) :=
    quasiIso_of_comp_left (NoncommLocalHomComplex.totalIso h hc Y L J).hom _
  apply (HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).1
  change QuasiIso (LocalHomTargetComparison.integerMap h hc Y L g)
  infer_instance

theorem shifted_quasiIso
    (columns : ∀ i : ℕ, QuasiIso
      (((FieldFiniteHomStalk.localHom k h hc (L.X i)).mapHomologicalComplex (ComplexShape.up ℕ)).map g)) :
    QuasiIso (LocalHomTargetComparison.shiftedMap h hc (Spec (CommRingCat.of k)) L g) := by
  -- Local instance justification (proof-local temporary data): totalization uses the proved actual Hom-column quasi-isomorphisms.
  letI := total_quasiIso k n h hc L g columns
  -- Local instance justification (proof-local temporary data): integer extension preserves this particular total map.
  letI : QuasiIso (LocalHomTargetComparison.integerMap h hc (Spec (CommRingCat.of k)) L g) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance
  unfold LocalHomTargetComparison.shiftedMap
  exact (CochainComplex.quasiIso_shift_iff _ _).2 inferInstance

variable (B : ChainComplex (DiscreteModuleCat R Gal(AlgebraicClosure k/k)) ℕ)

/-- The exact augmentation used by characterMap, with all source terms finite.
This is the particular self-injective trace coefficient case, for arbitrary R. -/
theorem traceAugmentation_quasiIso (hB : ∀ i : ℕ, Finite (B.X i).obj.V) :
    QuasiIso (LocalHomTargetComparison.shiftedMap h hc (Spec (CommRingCat.of k))
      (FieldHomCochainComparison.fieldB B)
      (ResidualNormalizedRootsTrace.fieldTargetNatMap (k := k) n)) := by
  apply shifted_quasiIso k n h hc
  intro i
  -- Local instance justification (proof-local temporary data): the specified source chain term is finite.
  letI : Finite (B.X i).obj.V := hB i
  -- Local instance justification (proof-local temporary data): the actual field counit transports that finiteness to its associated-sheaf stalk.
  letI := FieldFiniteHomStalk.inverse_stalk_finite k R (B.X i)
  exact column_quasiIso k n h hc ((FieldModuleDescent.inverse k R).obj (B.X i))

end FieldHomTargetAcyclicity
