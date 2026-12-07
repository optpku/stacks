module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.Map
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Zero
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Nonzero endomorphism parameters

The quotient `ℓ ↦ ℓ(g)` induces a graded map to `Sym(k)`. Applying `Proj` and the
canonical identification `Proj(Sym(k)) ≅ Spec(k)` gives the parameter point.
The nested namespace avoids taking ownership of the existing names in `Action`;
its parameter scheme and product are definitionally the same schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.Parameter

variable {k : Type u} [Field k]
variable {V : Type u} [AddCommGroup V] [Module k V]

/-- The symmetric projective scheme on the dual endomorphism space. -/
abbrev parameterScheme (k : Type u) [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] : Scheme.{u} :=
  scheme k (Module.Dual k (Module.End k V))

/-- Evaluation at the supplied endomorphism, with no projective representative choice. -/
def evaluationQuotient (g : Module.End k V) :
    Module.Dual k (Module.End k V) →ₗ[k] k :=
  Module.Dual.eval k (Module.End k V) g

@[simp] theorem evaluationQuotient_apply (g : Module.End k V)
    (ℓ : Module.Dual k (Module.End k V)) : evaluationQuotient g ℓ = ℓ g := rfl

/-- Nonzero endomorphisms give actual one-dimensional linear quotients. -/
theorem evaluationQuotient_surjective (g : Module.End k V) (hg : g ≠ 0) :
    Function.Surjective (evaluationQuotient g) := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hg
  intro r
  refine ⟨r • ℓ, ?_⟩
  simp [evaluationQuotient, Module.Dual.eval_apply, hℓ]

/-- The symmetric-algebra extension of the actual quotient. -/
def evaluationAlgebraMap (g : Module.End k V) :
    SymmetricAlgebra k (Module.Dual k (Module.End k V)) →ₐ[k] SymmetricAlgebra k k :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι k k).comp (evaluationQuotient g))

@[simp] theorem evaluationAlgebraMap_ι (g : Module.End k V)
    (ℓ : Module.Dual k (Module.End k V)) :
    evaluationAlgebraMap g (SymmetricAlgebra.ι k _ ℓ) = SymmetricAlgebra.ι k k (ℓ g) :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- The quotient extension preserves homogeneous degrees. -/
theorem evaluationAlgebraMap_mem (g : Module.End k V) {d : ℕ}
    {x : SymmetricAlgebra k (Module.Dual k (Module.End k V))}
    (hx : x ∈ grading k (Module.Dual k (Module.End k V)) d) :
    evaluationAlgebraMap g x ∈ grading k k d := by
  change x ∈ LinearMap.range (SymmetricAlgebra.ι k _) ^ d at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    simpa only [AlgHom.commutes] using degreeZero_mem (V := k) r
  | add x y i hx hy ihx ihy =>
    simpa only [map_add] using (grading k k i).add_mem ihx ihy
  | mem_mul ℓ hℓ i x hx ih =>
    obtain ⟨ℓ, rfl⟩ := hℓ
    change evaluationAlgebraMap g (SymmetricAlgebra.ι k _ ℓ * x) ∈ grading k k (i + 1)
    rw [map_mul, evaluationAlgebraMap_ι]
    simpa only [add_comm 1 i] using SetLike.mul_mem_graded
      (show SymmetricAlgebra.ι k k (ℓ g) ∈ grading k k 1 by
        simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k k)
          (ℓ g)) ih

/-- The graded quotient used to construct `[g]`. -/
def evaluationGradedMap (g : Module.End k V) :
    grading k (Module.Dual k (Module.End k V)) →+*ᵍ grading k k where
  toRingHom := (evaluationAlgebraMap g).toRingHom
  map_mem := evaluationAlgebraMap_mem g

@[simp] theorem evaluationGradedMap_ι (g : Module.End k V)
    (ℓ : Module.Dual k (Module.End k V)) :
    evaluationGradedMap g (SymmetricAlgebra.ι k _ ℓ) = SymmetricAlgebra.ι k k (ℓ g) :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- Surjectivity of the linear quotient makes the induced `Proj` map everywhere defined. -/
theorem evaluationGradedMap_domain_eq_top (g : Module.End k V) (hg : g ≠ 0) :
    projMapDomain (evaluationGradedMap g) = ⊤ := by
  let I : Ideal (SymmetricAlgebra k k) :=
    Ideal.span (Set.range (SymmetricAlgebra.ι k k))
  have hI : (HomogeneousIdeal.irrelevant (grading k k)).toIdeal ≤ I := by
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi a ha
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
    change a ∈ LinearMap.range (SymmetricAlgebra.ι k k) ^ (j + 1) at ha
    rw [pow_succ'] at ha
    have hp : LinearMap.range (SymmetricAlgebra.ι k k) *
        LinearMap.range (SymmetricAlgebra.ι k k) ^ j ≤ I.restrictScalars k := by
      refine Submodule.mul_le.mpr ?_
      intro v hv y _
      exact I.mul_mem_right y (Ideal.subset_span hv)
    exact hp ha
  have hcover := Proj.iSup_basicOpen_eq_top (grading k k) (SymmetricAlgebra.ι k k) hI
  apply top_unique
  rw [← hcover]
  refine iSup_le fun r ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := evaluationQuotient_surjective g hg r
  have h := basicOpen_le_projMapDomain (evaluationGradedMap g) Nat.zero_lt_one
    (show SymmetricAlgebra.ι k _ ℓ ∈ grading k (Module.Dual k (Module.End k V)) 1 by
      simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k _) ℓ)
  simpa only [evaluationGradedMap_ι, ← evaluationQuotient_apply, hℓ] using h

/-- The scalar-line structure morphism is the canonical projective zero-space comparison. -/
theorem scalarLine_toSpec_isIso (k : Type u) [Field k] : IsIso (toSpec k k) := by
  let b : Module.Basis (Fin 1) k k := Module.Basis.singleton (Fin 1) k
  letI := basisComparison_isIso 0 b
  haveI : IsIso (basisComparison 0 b ≫ ProjectiveSpace.toSpec k 0) := inferInstance
  rw [basisComparison_toSpec 0 b] at this
  exact this

/-- The specified canonical scalar-line comparison; its inverse is unique. -/
def scalarLineIso (k : Type u) [Field k] : scheme k k ≅ Spec (CommRingCat.of k) :=
  letI := scalarLine_toSpec_isIso k
  asIso (toSpec k k)

/-- The everywhere-defined projective map induced by the evaluation quotient. -/
def quotientProjMap (g : Module.End k V) (hg : g ≠ 0) :
    scheme k k ⟶ parameterScheme k V :=
  Proj.AssociatedModule.GradedMap.fullMap.{u, u, u} (evaluationGradedMap g)
    (evaluationGradedMap_domain_eq_top g hg)

/-- The parameter point obtained from the quotient `ℓ ↦ ℓ(g)` by `Proj`. -/
def parameterPoint (g : Module.End k V) (hg : g ≠ 0) :
    Spec (CommRingCat.of k) ⟶ parameterScheme k V :=
  (scalarLineIso k).inv ≫ quotientProjMap g hg

/-- The quotient-induced projective morphism preserves the actual scalar structure map. -/
theorem quotientProjMap_toSpec (g : Module.End k V) (hg : g ≠ 0) :
    quotientProjMap g hg ≫ toSpec k (Module.Dual k (Module.End k V)) = toSpec k k := by
  have hz := projMapOnTarget_toSpecZero (evaluationGradedMap g)
    (evaluationGradedMap_domain_eq_top g hg)
  have hzero : (degreeZeroRingEquiv k (Module.Dual k (Module.End k V))).toCommRingCatIso.inv ≫
      CommRingCat.ofHom (evaluationGradedMap g).gradedZeroRingHom =
      (degreeZeroRingEquiv k k).toCommRingCatIso.inv := by
    ext r
    change evaluationAlgebraMap g (algebraMap k _ r) = algebraMap k _ r
    exact (evaluationAlgebraMap g).commutes r
  have hz' : quotientProjMap g hg ≫ Proj.toSpecZero (grading k (Module.Dual k (Module.End k V))) =
      Proj.toSpecZero (grading k k) ≫
        Spec.map (CommRingCat.ofHom (evaluationGradedMap g).gradedZeroRingHom) := by
    simpa only [quotientProjMap, Proj.AssociatedModule.GradedMap.fullMap,
      projMapOnTarget, projMapDomainTopInclusion, Category.assoc] using hz
  change quotientProjMap g hg ≫ (Proj.toSpecZero (grading k (Module.Dual k (Module.End k V))) ≫
      Spec.map (degreeZeroRingEquiv k (Module.Dual k (Module.End k V))).toCommRingCatIso.inv) =
    Proj.toSpecZero (grading k k) ≫ Spec.map (degreeZeroRingEquiv k k).toCommRingCatIso.inv
  rw [← Category.assoc, hz', Category.assoc, ← Spec.map_comp, hzero]

/-- The constructed parameter point is a point over the original field. -/
theorem parameterPoint_toSpec (g : Module.End k V) (hg : g ≠ 0) :
    parameterPoint g hg ≫ toSpec k (Module.Dual k (Module.End k V)) =
      𝟙 (Spec (CommRingCat.of k)) := by
  rw [parameterPoint, Category.assoc, quotientProjMap_toSpec]
  exact (scalarLineIso k).inv_hom_id

set_option backward.isDefEq.respectTransparency false in
/-- The degree-one comparison is the canonical adjoint to the actual homogeneous-fraction
map. Its source map is the quotient-induced projective map. -/
def quotientTwistMap (g : Module.End k V) (hg : g ≠ 0) :
    (Scheme.Modules.pullback (quotientProjMap g hg)).obj
        (canonicalTautologicalSheaf (k := k) (V := Module.Dual k (Module.End k V))) ⟶
      canonicalTautologicalSheaf (k := k) (V := k) :=
  Proj.AssociatedModule.GradedMap.hom.{u, u, u} (evaluationGradedMap g)
    (evaluationGradedMap_domain_eq_top g hg) 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Pullback of the parameter O(1) is compared to the scalar-line O(1) by the actual
homogeneous-fraction map induced by `ℓ ↦ ℓ(g)`. -/
def parameterLineMap (g : Module.End k V) (hg : g ≠ 0) :
    (Scheme.Modules.pullback (parameterPoint g hg)).obj
        (canonicalTautologicalSheaf (k := k) (V := Module.Dual k (Module.End k V))) ⟶
      (Scheme.Modules.pullback (scalarLineIso k).inv).obj
        (canonicalTautologicalSheaf (k := k) (V := k)) :=
  ((Scheme.Modules.pullbackComp (scalarLineIso k).inv (quotientProjMap g hg)).app
        (canonicalTautologicalSheaf (k := k) (V := Module.Dual k (Module.End k V)))).inv ≫
    (Scheme.Modules.pullback (scalarLineIso k).inv).map
      (quotientTwistMap g hg)

/-- The section 1 of scalar-line O(1), pulled to the field point, gives the specified
trivialization map. -/
def scalarLineSection (k : Type u) [Field k] :
    SheafOfModules.unit (Spec (CommRingCat.of k)).toRingedSpace.ringCatSheaf ⟶
      (Scheme.Modules.pullback (scalarLineIso k).inv).obj
        (canonicalTautologicalSheaf (k := k) (V := k)) :=
  RingedSpace.topSectionMorphism _
    ((Scheme.Modules.globalSectionsPullback (scalarLineIso k).inv _).hom
      (tautologicalSection (k := k) (1 : k)))

/-- The nonvanishing scalar-line section is a trivialization. -/
theorem scalarLineSection_isIso (k : Type u) [Field k] :
    IsIso (scalarLineSection k) := sorry

/-- The quotient-induced degree-one comparison is an isomorphism. -/
theorem parameterLineMap_isIso (g : Module.End k V) (hg : g ≠ 0) :
    IsIso (parameterLineMap g hg) := sorry

/-- The normalization of the parameter line specified by the actual quotient and the section
1. Only unique inverses of the two displayed canonical morphisms occur. -/
def parameterLineIso (g : Module.End k V) (hg : g ≠ 0) :
    (Scheme.Modules.pullback (parameterPoint g hg)).obj
        (canonicalTautologicalSheaf (k := k) (V := Module.Dual k (Module.End k V))) ≅
      SheafOfModules.unit (Spec (CommRingCat.of k)).toRingedSpace.ringCatSheaf :=
  letI := parameterLineMap_isIso g hg
  letI := scalarLineSection_isIso k
  asIso (parameterLineMap g hg) ≪≫ (asIso (scalarLineSection k)).symm

/-- After the specified trivialization the actual pulled-back degree-one section is `ℓ(g)`.
This states specialization on sheaf sections, in addition to the graded-algebra formula. -/
theorem parameterLineIso_section (g : Module.End k V) (hg : g ≠ 0)
    (ℓ : Module.Dual k (Module.End k V)) :
    (Scheme.Modules.globalSectionsMap (parameterLineIso g hg).hom).hom
      ((Scheme.Modules.globalSectionsPullback (parameterPoint g hg) _).hom
        (tautologicalSection ℓ)) =
      Scheme.Hom.globalSectionsMap (𝟙 (Spec (CommRingCat.of k))) (ℓ g) := sorry

/-- The product over the field; definitionally the ambient scheme used in `Action`. -/
abbrev ambientScheme (k : Type u) [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] : Scheme.{u} :=
  pullback (toSpec k (Module.Dual k (Module.End k V))) (toSpec k V)

/-- Inserting the fixed parameter in the first product coordinate. -/
def fixedParameter (g : Module.End k V) (hg : g ≠ 0) :
    scheme k V ⟶ ambientScheme k V :=
  pullback.lift (toSpec k V ≫ parameterPoint g hg) (𝟙 _) (by
    simp only [Category.assoc, parameterPoint_toSpec, Category.comp_id, Category.id_comp])

@[simp] theorem fixedParameter_fst (g : Module.End k V) (hg : g ≠ 0) :
    fixedParameter g hg ≫ pullback.fst _ _ = toSpec k V ≫ parameterPoint g hg :=
  pullback.lift_fst _ _ _

@[simp] theorem fixedParameter_snd (g : Module.End k V) (hg : g ≠ 0) :
    fixedParameter g hg ≫ pullback.snd _ _ = 𝟙 (scheme k V) :=
  pullback.lift_snd _ _ _

/-- The scheme fibre of the ambient first projection over the fixed parameter. -/
abbrev ambientFiber (g : Module.End k V) (hg : g ≠ 0) : Scheme.{u} :=
  pullback (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V)
    (parameterPoint g hg)

/-- The explicit map from projective space into the product fibre. -/
def toAmbientFiber (g : Module.End k V) (hg : g ≠ 0) :
    scheme k V ⟶ ambientFiber g hg :=
  pullback.lift (fixedParameter g hg) (toSpec k V) (fixedParameter_fst g hg)

/-- The other comparison is the second projection of the ambient product. -/
def fromAmbientFiber (g : Module.End k V) (hg : g ≠ 0) :
    ambientFiber g hg ⟶ scheme k V :=
  pullback.fst _ _ ≫ pullback.snd _ _

theorem toAmbientFiber_fromAmbientFiber (g : Module.End k V) (hg : g ≠ 0) :
    toAmbientFiber g hg ≫ fromAmbientFiber g hg = 𝟙 _ := by
  rw [toAmbientFiber, fromAmbientFiber, pullback.lift_fst_assoc, fixedParameter_snd]

theorem fromAmbientFiber_toAmbientFiber (g : Module.End k V) (hg : g ≠ 0) :
    fromAmbientFiber g hg ≫ toAmbientFiber g hg = 𝟙 _ := by
  have hbase : fromAmbientFiber g hg ≫ toSpec k V =
      (pullback.snd _ _ : ambientFiber g hg ⟶ Spec (CommRingCat.of k)) := by
    dsimp [fromAmbientFiber]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, parameterPoint_toSpec, Category.comp_id]
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, toAmbientFiber, pullback.lift_fst, pullback.lift_fst_assoc,
        fixedParameter_fst, Category.id_comp]
      rw [← Category.assoc, hbase, ← pullback.condition]
    · simp only [toAmbientFiber, fromAmbientFiber, Category.assoc, pullback.lift_fst_assoc,
        fixedParameter_snd, Category.comp_id, Category.id_comp]
  · simpa only [toAmbientFiber, Category.assoc, pullback.lift_snd, Category.id_comp]
      using hbase

/-- The canonical product-fibre identification, with both maps specified explicitly. -/
def ambientFiberIso (g : Module.End k V) (hg : g ≠ 0) :
    ambientFiber g hg ≅ scheme k V where
  hom := fromAmbientFiber g hg
  inv := toAmbientFiber g hg
  hom_inv_id := fromAmbientFiber_toAmbientFiber g hg
  inv_hom_id := toAmbientFiber_fromAmbientFiber g hg

/-- Inserting the fixed parameter is itself the cartesian fibre square of the ambient
projection. This uses the two explicit comparison maps, not an existence-selected isomorphism. -/
theorem fixedParameter_isPullback (g : Module.End k V) (hg : g ≠ 0) :
    IsPullback (fixedParameter g hg) (toSpec k V)
      (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V) (parameterPoint g hg) := by
  refine IsPullback.of_iso_pullback ⟨fixedParameter_fst g hg⟩
    (ambientFiberIso g hg).symm ?_ ?_
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_snd _ _ _

/-- The first line-sheaf factor on a fixed fibre is the pullback of the parameter line. The
comparison uses only the standard composition and equality comparisons of pullback. -/
def firstFactorIso (g : Module.End k V) (hg : g ≠ 0) :
    (Scheme.Modules.pullback (fixedParameter g hg)).obj
        ((Scheme.Modules.pullback
          (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V)).obj
            (canonicalTautologicalSheaf (k := k) (V := Module.Dual k (Module.End k V)))) ≅
      (Scheme.Modules.pullback (toSpec k V)).obj
        (SheafOfModules.unit (Spec (CommRingCat.of k)).toRingedSpace.ringCatSheaf) :=
  (Scheme.Modules.pullbackComp (fixedParameter g hg) (pullback.fst _ _)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (fixedParameter_fst g hg)).app _ ≪≫
      ((Scheme.Modules.pullbackComp (toSpec k V) (parameterPoint g hg)).app _).symm ≪≫
        (Scheme.Modules.pullback (toSpec k V)).mapIso (parameterLineIso g hg)

/-- The second line-sheaf factor on a fixed fibre is the original O(1). -/
def secondFactorIso (g : Module.End k V) (hg : g ≠ 0) :
    (Scheme.Modules.pullback (fixedParameter g hg)).obj
        ((Scheme.Modules.pullback
          (pullback.snd _ _ : ambientScheme k V ⟶ scheme k V)).obj
            (canonicalTautologicalSheaf (k := k) (V := V))) ≅
      canonicalTautologicalSheaf (k := k) (V := V) :=
  (Scheme.Modules.pullbackComp (fixedParameter g hg) (pullback.snd _ _)).app _ ≪≫
    (Scheme.Modules.pullbackCongr (fixedParameter_snd g hg)).app _ ≪≫
      (Scheme.Modules.pullbackId _).app _

/-- The actual bidegree-(1,1) line sheaf on the product, definitionally the sheaf in `Action`. -/
abbrev evaluationSheaf (k : Type u) [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] : (ambientScheme k V).Modules :=
  (Scheme.Modules.pullback
      (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V)).obj
        (canonicalTautologicalSheaf (k := k) (V := Module.Dual k (Module.End k V))) ⊗
    (Scheme.Modules.pullback
      (pullback.snd _ _ : ambientScheme k V ⟶ scheme k V)).obj
        (canonicalTautologicalSheaf (k := k) (V := V))

/-- The fixed-fibre evaluation line is O(1), by the canonical tensor-pullback, parameter-line,
identity-pullback, and unit comparisons. No comparison is supplied as an arbitrary input. -/
def evaluationSheafIso (g : Module.End k V) (hg : g ≠ 0) :
    (Scheme.Modules.pullback (fixedParameter g hg)).obj (evaluationSheaf k V) ≅
      canonicalTautologicalSheaf (k := k) (V := V) :=
  Scheme.Modules.pullbackTensorIso (fixedParameter g hg) _ _ ≪≫
    tensorIso (firstFactorIso g hg ≪≫
      (Scheme.Modules.pullback (toSpec k V)).mapIso
        (RingedSpace.unitIsoTensorUnit (Spec (CommRingCat.of k)).toRingedSpace) ≪≫
      Scheme.Modules.pullbackUnitIso (toSpec k V))
      (secondFactorIso g hg) ≪≫
    (λ_ (canonicalTautologicalSheaf (k := k) (V := V)))

/-- A basis coefficient of universal evaluation. This definition uses only the linear algebra
owners and is definitionally the coefficient used by `Action.evaluationSection`. -/
def coefficient {ι : Type u} (b : Module.Basis ι k V) (v : V) (i : ι) :
    Module.Dual k (Module.End k V) where
  toFun g := b.repr (g v) i
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- Degree-one specialization is the coefficient of the actual vector `g(v)`. -/
@[simp] theorem specialize_coefficient {ι : Type u} (b : Module.Basis ι k V)
    (g : Module.End k V) (v : V) (i : ι) :
    evaluationQuotient g (coefficient b v i) = b.repr (g v) i := rfl

/-- The actual O(1) coefficient sections specialize to the coordinates of `g(v)`. -/
theorem specialize_coefficient_section {ι : Type u} (b : Module.Basis ι k V)
    (g : Module.End k V) (hg : g ≠ 0) (v : V) (i : ι) :
    (Scheme.Modules.globalSectionsMap (parameterLineIso g hg).hom).hom
      ((Scheme.Modules.globalSectionsPullback (parameterPoint g hg) _).hom
        (tautologicalSection (coefficient b v i))) =
      Scheme.Hom.globalSectionsMap (𝟙 (Spec (CommRingCat.of k))) (b.repr (g v) i) :=
  parameterLineIso_section g hg _

/-- The formula also holds in the graded algebra actually used to build the parameter point. -/
@[simp] theorem evaluationGradedMap_coefficient {ι : Type u} (b : Module.Basis ι k V)
    (g : Module.End k V) (v : V) (i : ι) :
    evaluationGradedMap g (SymmetricAlgebra.ι k _ (coefficient b v i)) =
      SymmetricAlgebra.ι k k (b.repr (g v) i) :=
  evaluationGradedMap_ι g _

/-- The specialized coefficients reconstruct the original linear map, without choosing a
projective representative or transposing its matrix. -/
theorem specialize_sum {ι : Type u} [Fintype ι] (b : Module.Basis ι k V)
    (g : Module.End k V) (v : V) :
    ∑ i, evaluationQuotient g (coefficient b v i) • b i = g v := b.sum_repr (g v)

/-- Specialization reuses the existing partial-map domain. -/
abbrev specializedDomain (g : Module.End k V) (hg : g ≠ 0) : (scheme k V).Opens :=
  domain (Projectivization.mk k g hg)

/-- The scheme domain on a fixed parameter is cut out by the actual images `g(v)`. -/
theorem specializedDomain_eq_iSup (g : Module.End k V) (hg : g ≠ 0) :
    specializedDomain g hg = ⨆ v : V, vectorBasicOpen (g v) := by
  rw [specializedDomain, domain_mk, gradedMap_domain_eq_iSup]

/-- A linear quotient induces its actual symmetric graded homomorphism. -/
def linearQuotientGradedMap (q : V →ₗ[k] k) : grading k V →+*ᵍ grading k k where
  toRingHom := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι k k).comp q)).toRingHom
  map_mem := by
    intro d x hx
    change SymmetricAlgebra.lift ((SymmetricAlgebra.ι k k).comp q) x ∈ grading k k d
    change x ∈ LinearMap.range (SymmetricAlgebra.ι k V) ^ d at hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      simpa only [AlgHom.commutes] using degreeZero_mem (V := k) r
    | add x y i hx hy ihx ihy =>
      simpa only [map_add] using (grading k k i).add_mem ihx ihy
    | mem_mul v hv i x hx ih =>
      obtain ⟨v, rfl⟩ := hv
      rw [map_mul, SymmetricAlgebra.lift_ι_apply]
      simpa only [add_comm 1 i, LinearMap.comp_apply] using SetLike.mul_mem_graded
        (show SymmetricAlgebra.ι k k (q v) ∈ grading k k 1 by
          simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k k) (q v)) ih

@[simp] theorem linearQuotientGradedMap_ι (q : V →ₗ[k] k) (v : V) :
    linearQuotientGradedMap q (SymmetricAlgebra.ι k V v) =
      SymmetricAlgebra.ι k k (q v) :=
  SymmetricAlgebra.lift_ι_apply _ _

/-- A surjective linear quotient gives an everywhere-defined projective map. -/
theorem linearQuotientGradedMap_domain_eq_top (q : V →ₗ[k] k) (hq : Function.Surjective q) :
    projMapDomain (linearQuotientGradedMap q) = ⊤ := by
  apply top_unique
  intro x _
  have hb := tautologicalBasis_isBasis (k := k) (V := k)
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at hb
  obtain ⟨U, ⟨r, hU⟩, hx, _⟩ := hb (U := ⊤) (x := x) trivial
  obtain ⟨v, hv⟩ := hq r
  apply basicOpen_le_projMapDomain (linearQuotientGradedMap q) Nat.zero_lt_one
    (show SymmetricAlgebra.ι k V v ∈ grading k V 1 by
      simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v)
  simpa only [linearQuotientGradedMap_ι, hv, vectorBasicOpen] using hU hx

/-- The `k`-rational point defined by the specified one-dimensional quotient `q`. -/
def linearQuotientPoint (q : V →ₗ[k] k) (hq : Function.Surjective q) :
    Spec (CommRingCat.of k) ⟶ scheme k V :=
  (scalarLineIso k).inv ≫ Proj.AssociatedModule.GradedMap.fullMap.{u, u, u}
    (linearQuotientGradedMap q) (linearQuotientGradedMap_domain_eq_top q hq)

/-- On the projectivization of the one-dimensional scalar space, a degree-one section vanishes precisely at zero. -/
theorem scalarLine_mem_vectorBasicOpen (x : scheme k k) (c : k) :
    x ∈ vectorBasicOpen c ↔ c ≠ 0 := by
  constructor
  · intro hx hc
    simpa [hc, vectorBasicOpen] using hx
  · intro hc
    have hb := tautologicalBasis_isBasis (k := k) (V := k)
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at hb
    obtain ⟨U, ⟨r, hU⟩, hx, _⟩ := hb (U := ⊤) (x := x) trivial
    have hr := hU hx
    change SymmetricAlgebra.ι k k r ∉ x.asHomogeneousIdeal.toIdeal at hr
    change SymmetricAlgebra.ι k k c ∉ x.asHomogeneousIdeal.toIdeal
    intro hmem
    apply hr
    have heq : SymmetricAlgebra.ι k k r = (r / c) • SymmetricAlgebra.ι k k c := by
      rw [← map_smul]
      congr 1
      simp [smul_eq_mul, hc]
    rw [heq]
    exact (x.asHomogeneousIdeal.toIdeal.restrictScalars k).smul_mem _ hmem

set_option backward.isDefEq.respectTransparency false in
/-- The constructed quotient point has the required degree-one nonvanishing test. -/
@[simp] theorem linearQuotientPoint_mem_vectorBasicOpen
    (q : V →ₗ[k] k) (hq : Function.Surjective q)
    (x : Spec (CommRingCat.of k)) (v : V) :
    linearQuotientPoint q hq x ∈ vectorBasicOpen v ↔ q v ≠ 0 := by
  have h := Proj.AssociatedModule.GradedMap.fullMap_preimage_basicOpen.{u, u, u}
    (linearQuotientGradedMap q) (linearQuotientGradedMap_domain_eq_top q hq)
    (⟨SymmetricAlgebra.ι k V v, by
      simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v⟩ : grading k V 1)
    Nat.zero_lt_one
  change (scalarLineIso k).inv x ∈
    (Proj.AssociatedModule.GradedMap.fullMap.{u, u, u} (linearQuotientGradedMap q)
      (linearQuotientGradedMap_domain_eq_top q hq) ⁻¹ᵁ vectorBasicOpen v) ↔ _
  rw [show Proj.AssociatedModule.GradedMap.fullMap.{u, u, u} (linearQuotientGradedMap q)
      (linearQuotientGradedMap_domain_eq_top q hq) ⁻¹ᵁ vectorBasicOpen v =
      vectorBasicOpen (q v) by simpa only [vectorBasicOpen, linearQuotientGradedMap_ι] using h]
  exact scalarLine_mem_vectorBasicOpen _ _

/-- The endomorphism parameter is the point of its actual evaluation quotient. -/
theorem parameterPoint_eq_linearQuotientPoint (g : Module.End k V) (hg : g ≠ 0) :
    parameterPoint g hg =
      linearQuotientPoint (evaluationQuotient g) (evaluationQuotient_surjective g hg) := rfl

/-- On standard opens the parameter point is evaluated by the supplied endomorphism. -/
@[simp] theorem parameterPoint_mem_vectorBasicOpen (g : Module.End k V) (hg : g ≠ 0)
    (x : Spec (CommRingCat.of k)) (ℓ : Module.Dual k (Module.End k V)) :
    parameterPoint g hg x ∈ vectorBasicOpen ℓ ↔ ℓ g ≠ 0 := by
  rw [parameterPoint_eq_linearQuotientPoint]
  exact linearQuotientPoint_mem_vectorBasicOpen _ _ _ _

/-- For the quotient point `q`, the map is defined exactly when `q ∘ g` is nonzero. -/
theorem linearQuotientPoint_mem_specializedDomain
    (q : V →ₗ[k] k) (hq : Function.Surjective q)
    (x : Spec (CommRingCat.of k)) (g : Module.End k V) (hg : g ≠ 0) :
    linearQuotientPoint q hq x ∈ specializedDomain g hg ↔ q.comp g ≠ 0 := by
  rw [specializedDomain_eq_iSup, TopologicalSpace.Opens.mem_iSup]
  simp only [linearQuotientPoint_mem_vectorBasicOpen]
  simp only [ne_eq, LinearMap.ext_iff, LinearMap.comp_apply, LinearMap.zero_apply, not_forall]

/-- Specialization reuses the existing projective partial morphism. -/
abbrev specializedHom (g : Module.End k V) (hg : g ≠ 0) :
    (specializedDomain g hg).toScheme ⟶ scheme k V :=
  hom (Projectivization.mk k g hg)

end AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.Parameter
