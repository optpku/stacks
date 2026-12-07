module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteQuotientCoefficientResolution
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteProjectiveComplexReplacement
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactDegreePlacement
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
noncomputable section
universe u v

namespace FiniteQuotientComplexReplacement
variable (R : Type u) (G : Type v) [Ring R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (K : CochainComplex (DiscreteModuleCat R G) ℤ)
variable [Finite (K.X 0).obj.V] [Finite (K.X 1).obj.V] [Finite (K.X 2).obj.V]
variable [K.IsStrictlyGE 0] [K.IsStrictlyLE 2]

abbrev quotient := G ⧸ (FiniteComplexQuotient.commonKernel R G K).toSubgroup
abbrev algebra := MonoidAlgebra R (quotient R G K)

instance toFunctor_additive : (NoncommGroupAlgebraModule.toFunctor R (quotient R G K)).Additive where
  map_add := by intros; ext x; rfl

/-- Descend the given differential, then apply the actual group-algebra action. -/
def algebraCochain := ((NoncommGroupAlgebraModule.toFunctor R (quotient R G K)).mapHomologicalComplex
  (ComplexShape.up ℤ)).obj (FiniteComplexQuotient.complex R G K)

/-- Reverse the upper-bounded cochain complex using exactly degree 2-n. -/
def algebraChain : ChainComplex (ModuleCat.{max u v} (algebra R G K)) ℕ :=
  ChainComplex.of (fun n ↦ (algebraCochain R G K).X (2 - (n : ℤ)))
    (fun n ↦ (algebraCochain R G K).d (2 - ((n + 1 : ℕ) : ℤ)) (2 - (n : ℤ)))
    (by intro n; exact (algebraCochain R G K).d_comp_d _ _ _)

/-- Fixed finite quotient realization; no ambient projectivity claim. -/
def realization := NoncommGroupAlgebraModule.fromFunctor R (quotient R G K) ⋙
  OpenQuotientInflation.functor R G (FiniteComplexQuotient.commonKernel R G K)

instance realization_additive : (realization R G K).Additive := by
  dsimp only [realization]
  let F := NoncommGroupAlgebraModule.fromFunctor R (quotient R G K)
  let H := OpenQuotientInflation.functor R G (FiniteComplexQuotient.commonKernel R G K)
  letI : H.Additive := by
    constructor
    intro X Y f g
    refine (openStabilizer R G).ι.map_injective ?_
    change (Action.res (ModuleCat.{max u v} R)
      (QuotientGroup.mk' (FiniteComplexQuotient.commonKernel R G K).toSubgroup)).map
        (f + g) = _
    exact (Action.res (ModuleCat.{max u v} R)
      (QuotientGroup.mk' (FiniteComplexQuotient.commonKernel R G K).toSubgroup)).map_add
  letI : F.Additive := by infer_instance
  exact inferInstance

instance realization_preservesHomology : (realization R G K).PreservesHomology := by
  let F := NoncommGroupAlgebraModule.fromFunctor R (quotient R G K)
  let H := OpenQuotientInflation.functor R G (FiniteComplexQuotient.commonKernel R G K)
  letI : F.PreservesHomology := by infer_instance
  letI : H.Additive := by
    constructor
    intro X Y f g
    refine (openStabilizer R G).ι.map_injective ?_
    change (Action.res (ModuleCat.{max u v} R)
      (QuotientGroup.mk' (FiniteComplexQuotient.commonKernel R G K).toSubgroup)).map
        (f + g) = _
    exact (Action.res (ModuleCat.{max u v} R)
      (QuotientGroup.mk' (FiniteComplexQuotient.commonKernel R G K).toSubgroup)).map_add
  letI : H.PreservesHomology := by
    let A := Action.res (ModuleCat.{max u v} R)
      (QuotientGroup.mk' (FiniteComplexQuotient.commonKernel R G K).toSubgroup)
    letI : A.PreservesHomology := by
      letI : PreservesFiniteLimits A := by
        refine ⟨?_⟩
        intro J _ _
        apply Action.preservesLimitsOfShape_of_preserves
        change PreservesLimitsOfShape J
          (Action.forget (ModuleCat.{max u v} R) (G ⧸ (FiniteComplexQuotient.commonKernel R G K).toSubgroup))
        infer_instance
      letI : PreservesFiniteColimits A := by
        refine ⟨?_⟩
        intro J _ _
        apply Action.preservesColimitsOfShape_of_preserves
        change PreservesColimitsOfShape J
          (Action.forget (ModuleCat.{max u v} R) (G ⧸ (FiniteComplexQuotient.commonKernel R G K).toSubgroup))
        infer_instance
      infer_instance
    apply Functor.preservesHomology_of_map_exact
    intro S hS
    apply Functor.reflects_exact_of_faithful (openStabilizer R G).ι
    change (S.map A).Exact
    exact hS.map A
  letI := Functor.preservesFiniteLimits_of_preservesHomology F
  letI := Functor.preservesFiniteColimits_of_preservesHomology F
  letI := Functor.preservesFiniteLimits_of_preservesHomology H
  letI := Functor.preservesFiniteColimits_of_preservesHomology H
  change (F ⋙ H).PreservesHomology
  infer_instance

/-- Actual compatible-pair free replacement, inflated and placed in degree 2-n. -/
def complex := (((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
  (FiniteProjectiveComplexReplacement.complex (algebra R G K) (algebraChain R G K))).extend
    CompactRepresentation.curveDegreeEmbedding

/-- Recover each descended coefficient using the literal group-algebra recovery. -/
def termIso (i : ℤ) : (realization R G K).obj ((algebraCochain R G K).X i) ≅ K.X i :=
  (OpenQuotientInflation.functor R G (FiniteComplexQuotient.commonKernel R G K)).mapIso
    (NoncommGroupAlgebraModule.actionIso R (quotient R G K)
      ((FiniteComplexQuotient.complex R G K).X i)) ≪≫
    ObjectProperty.isoMk _ (Action.mkIso (Iso.refl (K.X i).obj.V) (fun g ↦ by
      change (FiniteComplexQuotient.quotientAction R G K i).ρ
        (QuotientGroup.mk' (FiniteComplexQuotient.commonKernel R G K).toSubgroup g) ≫
          𝟙 _ = 𝟙 _ ≫ (K.X i).obj.ρ g
      simp only [Category.id_comp]
      rfl))

/-- The inverse integer index is in the image exactly below degree two. -/
theorem recovery_index (i : ℤ) (hi : i ≤ 2) :
    CompactRepresentation.curveDegreeEmbedding.f (2 - i).toNat = i := by
  change 2 - ((2 - i).toNat : ℤ) = i
  omega

/-- Degreewise recovery uses only the extension identification and the actual coefficient recovery. -/
def recoveryComponent (i : ℤ) : ((((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (algebraChain R G K)).extend CompactRepresentation.curveDegreeEmbedding).X i ⟶ K.X i :=
  if h : i ≤ 2 then
      ((((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (algebraChain R G K)).extendXIso CompactRepresentation.curveDegreeEmbedding
          (i := (2 - i).toNat) (i' := i) (recovery_index i h)).hom ≫
      (termIso R G K (2 - ((2 - i).toNat : ℤ))).hom ≫
      (K.XIsoOfEq (by omega : 2 - ((2 - i).toNat : ℤ) = i)).hom
    else 0

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem recoveryComponent_degree (n : ℕ) :
    recoveryComponent R G K (2 - (n : ℤ)) =
      ((((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (algebraChain R G K)).extendXIso CompactRepresentation.curveDegreeEmbedding
          (i := n) (i' := 2 - (n : ℤ)) rfl).hom ≫
        (termIso R G K (2 - (n : ℤ))).hom := by
  let L := ((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj (algebraChain R G K)
  have aux (m : ℕ) (hm : m = n) :
      (L.extendXIso CompactRepresentation.curveDegreeEmbedding
        (i := m) (i' := 2 - (n : ℤ)) (by change 2 - (m : ℤ) = 2 - (n : ℤ); omega)).hom ≫
        (termIso R G K (2 - (m : ℤ))).hom ≫
        (K.XIsoOfEq (by omega : 2 - (m : ℤ) = 2 - (n : ℤ))).hom =
      (L.extendXIso CompactRepresentation.curveDegreeEmbedding
        (i := n) (i' := 2 - (n : ℤ)) rfl).hom ≫ (termIso R G K (2 - (n : ℤ))).hom := by
    subst m
    simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]
  dsimp only [recoveryComponent]
  rw [dif_pos (show 2 - (n : ℤ) ≤ 2 by omega)]
  exact aux _ (by omega)

set_option backward.isDefEq.respectTransparency false in
/-- Undo only the degree embedding. All nonzero components are specified identity/recovery maps. -/
def recovery : (((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (algebraChain R G K)).extend CompactRepresentation.curveDegreeEmbedding ⟶ K where
  f := recoveryComponent R G K
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    by_cases hj : j ≤ 2
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = 2 - (n : ℤ) := ⟨(2 - j).toNat, by omega⟩
      have hi' : i = 2 - ((n + 1 : ℕ) : ℤ) := by omega
      subst i
      rw [recoveryComponent_degree, recoveryComponent_degree,
        HomologicalComplex.extend_d_eq _ CompactRepresentation.curveDegreeEmbedding
          (i := n + 1) (j := n) (i' := 2 - ((n + 1 : ℕ) : ℤ)) (j' := 2 - (n : ℤ)) rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      change (termIso R G K (2 - ((n + 1 : ℕ) : ℤ))).hom ≫ K.d _ _ =
        (realization R G K).map ((algebraChain R G K).d (n + 1) n) ≫
          (termIso R G K (2 - (n : ℤ))).hom
      simp only [algebraChain, ChainComplex.of_d]
      ext x
      rfl
    · exact (K.isZero_of_isStrictlyLE 2 j (by omega)).eq_of_tgt _ _

/-- The explicit augmentation, degree transport, and recovery into the original complex. -/
def toOriginal : complex R G K ⟶ K :=
  HomologicalComplex.extendMap
    (((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (FiniteProjectiveComplexReplacement.toOriginal (algebra R G K) (algebraChain R G K)))
    CompactRepresentation.curveDegreeEmbedding ≫ recovery R G K

/-- Recovery is an isomorphism: below degree two its component is an explicit
isomorphism; above degree two both terms are zero. -/
theorem recovery_isIso : IsIso (recovery R G K) := by
  haveI : ∀ i, IsIso ((recovery R G K).f i) := by
    intro i
    by_cases hi : i ≤ 2
    · change IsIso (recoveryComponent R G K i)
      dsimp only [recoveryComponent]
      rw [dif_pos hi]
      infer_instance
    · have hs := (((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (algebraChain R G K)).isZero_extend_X CompactRepresentation.curveDegreeEmbedding i (by
          intro n hn
          change 2 - (n : ℤ) = i at hn
          omega)
      have ht := K.isZero_of_isStrictlyLE 2 i (by omega)
      have he : (recovery R G K).f i = (hs.iso ht).hom := hs.eq_of_src _ _
      rw [he]
      infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

set_option backward.isDefEq.respectTransparency false in
theorem toOriginal_quasiIso : QuasiIso (toOriginal R G K) := by
  letI := FiniteProjectiveComplexReplacement.toOriginal_quasiIso (algebra R G K) (algebraChain R G K)
  letI := recovery_isIso R G K
  letI : QuasiIso (((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (FiniteProjectiveComplexReplacement.toOriginal (algebra R G K) (algebraChain R G K))) := inferInstance
  letI hext : QuasiIso (HomologicalComplex.extendMap
      (((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (FiniteProjectiveComplexReplacement.toOriginal (algebra R G K) (algebraChain R G K)))
      CompactRepresentation.curveDegreeEmbedding) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance
  dsimp only [toOriginal]
  exact quasiIso_comp (hφ := hext) _ _

omit [K.IsStrictlyGE 0] [K.IsStrictlyLE 2] in
/-- Restrict an actual free group-algebra module to its coefficient ring. -/
theorem realization_free_projective (T : Type (max u v)) :
    Module.Projective R ((realization R G K).obj
      (ModuleCat.of (algebra R G K) (T →₀ algebra R G K))).obj.V := by
  let A := algebra R G K
  let e := ActualModuleRestriction.restrictionIso
    (NoncommGroupAlgebraModule.scalarHom R (quotient R G K))
    (ModuleCat.of A (T →₀ A)) (ModuleCat.of R (T →₀ A)) (AddEquiv.refl _) (by
      intro r f
      ext t g
      change (MonoidAlgebra.single 1 r * f t).coeff g = r * (f t).coeff g
      exact MonoidAlgebra.coeff_single_one_mul _ _ _)
  letI : Module.Projective R (T →₀ A) := inferInstance
  exact Module.Projective.of_equiv e.toLinearEquiv.symm

/-- Projectivity is over R, not in the category of all discrete G-modules. -/
theorem term_projective (i : ℤ) : Module.Projective R ((complex R G K).X i).obj.V := by
  let P := FiniteProjectiveComplexReplacement.complex (algebra R G K) (algebraChain R G K)
  let L := ((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj P
  by_cases hi : ∃ n : ℕ, CompactRepresentation.curveDegreeEmbedding.f n = i
  · obtain ⟨n, rfl⟩ := hi
    haveI : Module.Projective R (L.X n).obj.V := by
      cases n with
      | zero => exact realization_free_projective R G K ((algebraChain R G K).X 0)
      | succ n =>
        exact realization_free_projective R G K
          (FiniteProjectiveComplexReplacement.constraint (algebra R G K) (algebraChain R G K) n
            (FiniteProjectiveComplexReplacement.stages (algebra R G K) (algebraChain R G K) n))
    let e : ((complex R G K).X (CompactRepresentation.curveDegreeEmbedding.f n)).obj.V ≃ₗ[R]
        (L.X n).obj.V :=
      ((((openStabilizer R G).ι ⋙ Action.forget (ModuleCat R) G)).mapIso
        (L.extendXIso CompactRepresentation.curveDegreeEmbedding (i := n) rfl)).toLinearEquiv
    exact Module.Projective.of_equiv' e.symm
  · have hz := L.isZero_extend_X CompactRepresentation.curveDegreeEmbedding i (by simpa using hi)
    letI : Subsingleton ((complex R G K).X i).obj.V :=
      ModuleCat.subsingleton_of_isZero ((((openStabilizer R G).ι ⋙ Action.forget (ModuleCat R) G)).map_isZero hz)
    infer_instance

theorem term_finite [Finite R] (i : ℤ) : Finite ((complex R G K).X i).obj.V := by
  let A := algebra R G K
  letI : Finite A := NoncommGroupAlgebraModule.ring_finite R (quotient R G K)
  have hfin (n : ℕ) : Finite ((algebraChain R G K).X n) := by
    change Finite (K.X (2 - (n : ℤ))).obj.V
    by_cases hn : n ≤ 2
    · interval_cases n <;> norm_num <;> infer_instance
    · have hz := K.isZero_of_isStrictlyGE 0 (2 - (n : ℤ)) (by omega)
      letI : Subsingleton (K.X (2 - (n : ℤ))).obj.V :=
        ModuleCat.subsingleton_of_isZero ((((openStabilizer R G).ι ⋙ Action.forget (ModuleCat R) G)).map_isZero hz)
      infer_instance
  let P := FiniteProjectiveComplexReplacement.complex A (algebraChain R G K)
  let L := ((realization R G K).mapHomologicalComplex (ComplexShape.down ℕ)).obj P
  by_cases hi : ∃ n : ℕ, CompactRepresentation.curveDegreeEmbedding.f n = i
  · obtain ⟨n, rfl⟩ := hi
    letI : Finite (P.X n) := FiniteProjectiveComplexReplacement.term_finite A (algebraChain R G K) hfin n
    letI : Finite (L.X n).obj.V := inferInstanceAs (Finite (P.X n))
    exact Finite.of_equiv (L.X n).obj.V
      ((((openStabilizer R G).ι ⋙ Action.forget (ModuleCat R) G)).mapIso
        (L.extendXIso CompactRepresentation.curveDegreeEmbedding (i := n) rfl)).toLinearEquiv.toEquiv.symm
  · have hz := L.isZero_extend_X CompactRepresentation.curveDegreeEmbedding i (by simpa using hi)
    letI : Subsingleton ((complex R G K).X i).obj.V :=
      ModuleCat.subsingleton_of_isZero ((((openStabilizer R G).ι ⋙ Action.forget (ModuleCat R) G)).map_isZero hz)
    infer_instance

end FiniteQuotientComplexReplacement
