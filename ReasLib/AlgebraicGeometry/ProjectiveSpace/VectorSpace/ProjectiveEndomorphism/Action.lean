module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism.Parameter
public import ReasLib.AlgebraicGeometry.Scheme.Module.ProjFromSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism

variable (k : Type u) [Field k]
variable (V : Type u) [AddCommGroup V] [Module k V]

/-- The projective scheme parametrizing projective endomorphisms of `V`. -/
abbrev parameterScheme : Scheme.{u} :=
  scheme k (Module.Dual k (Module.End k V))

/-- The product over `Spec(k)` of the endomorphism parameter scheme with `ℙ(V)`. -/
abbrev ambientScheme : Scheme.{u} :=
  pullback (toSpec k (Module.Dual k (Module.End k V))) (toSpec k V)

/-- The fixed bidegree-(1,1) line sheaf on the parameter-space product. -/
noncomputable abbrev evaluationSheaf : (ambientScheme k V).Modules :=
  (Scheme.Modules.pullback (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V)).obj
      (canonicalTautologicalSheaf (k := k) (V := Module.Dual k (Module.End k V))) ⊗
    (Scheme.Modules.pullback (pullback.snd _ _ : ambientScheme k V ⟶ scheme k V)).obj
      (canonicalTautologicalSheaf (k := k) (V := V))

/-- The coefficient of `b i` in the actual vector `g(v)`, as a linear functional of `g`. -/
noncomputable def evaluationCoefficient {ι : Type u} (b : Module.Basis ι k V)
    (v : V) (i : ι) : Module.Dual k (Module.End k V) where
  toFun g := b.repr (g v) i
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- Evaluation coefficients compute the prescribed matrix coefficient, without a transpose. -/
@[simp] theorem evaluationCoefficient_apply {ι : Type u} (b : Module.Basis ι k V)
    (v : V) (i : ι) (g : Module.End k V) :
    evaluationCoefficient k V b v i g = b.repr (g v) i := rfl

/-- The coefficient formula reconstructs the actual universal evaluation `g(v)`. -/
theorem evaluationCoefficient_sum {ι : Type u} [Fintype ι] (b : Module.Basis ι k V)
    (v : V) (g : Module.End k V) :
    ∑ i, evaluationCoefficient k V b v i g • b i = g v :=
  b.sum_repr (g v)

/-- The universal evaluation section is the finite sum of the coefficient sections of `g(v)`
tensored with the actual tautological sections of the basis vectors. No map is selected from
an existence or invertibility theorem. -/
noncomputable def evaluationSection {ι : Type u} [Fintype ι]
    (b : Module.Basis ι k V) (v : V) : Γ(evaluationSheaf k V, ⊤) :=
  ∑ i, SheafOfModules.RingedSite.tensorSection (ambientScheme k V).toRingedSpace.sheaf
    (Opposite.op ⊤)
    ((Scheme.Modules.globalSectionsPullback
      (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V) _).hom
        (tautologicalSection (evaluationCoefficient k V b v i)))
    ((Scheme.Modules.globalSectionsPullback
      (pullback.snd _ _ : ambientScheme k V ⟶ scheme k V) _).hom
        (tautologicalSection (b i)))

/-- Concrete degree-one compatibility with universal evaluation. The explicit line-sheaf
identification allows other presentations, but its image must be the fixed sum for `g(v)`.
This condition concerns sections, rather than assuming any conclusion about the action. -/
def IsUniversalEvaluation {ι : Type u} [Fintype ι] (b : Module.Basis ι k V)
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V) : Prop :=
  ∀ v : V,
    (Scheme.Modules.globalSectionsMap ((RingedSpace.TensorPower.oneIso L).hom ≫ e.hom)).hom
      (Scheme.Modules.projSectionMapDegreeSection (grading k V) L evaluation 1
        ⟨SymmetricAlgebra.ι k V v, by
          simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v⟩) =
      evaluationSection k V b v

variable {ι : Type u} [Fintype ι] (b : Module.Basis ι k V)

/-- The natural domain of an evaluation bound to the fixed universal sections. -/
noncomputable abbrev actionDomain
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e) :
    (ambientScheme k V).Opens :=
  Scheme.Modules.projSectionMapDomain (grading k V) L evaluation

/-- A canonical section map for the specified universal evaluation is over the base field.
Only a property of the supplied morphism is asserted; no morphism is chosen from this lemma. -/
theorem evaluationMap_toSpec
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (P : ProjTwistPresentation (grading k V))
    (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
    (hcanonical : c.IsCanonical) :
    ((actionDomain k V b L evaluation e hevaluation).ι ≫
      (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V)) ≫
        toSpec k (Module.Dual k (Module.End k V)) = c.map ≫ toSpec k V := sorry

/-- The projective-endomorphism action from section data explicitly bound to `g(v)`. -/
noncomputable def action
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (P : ProjTwistPresentation (grading k V))
    (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
    (hcanonical : c.IsCanonical) :
    (actionDomain k V b L evaluation e hevaluation).toScheme ⟶ ambientScheme k V :=
  pullback.lift
    ((actionDomain k V b L evaluation e hevaluation).ι ≫
      (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V))
    c.map
    (evaluationMap_toSpec k V b L evaluation e hevaluation P c hcanonical)

/-- The projective-endomorphism action preserves the parameter coordinate. -/
theorem action_fst
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (P : ProjTwistPresentation (grading k V))
    (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
    (hcanonical : c.IsCanonical) :
    action k V b L evaluation e hevaluation P c hcanonical ≫
        (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V) =
      (actionDomain k V b L evaluation e hevaluation).ι ≫
        (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V) := by
  unfold action
  exact pullback.lift_fst _ _ _

/-- The second component of the projective-endomorphism action is the projective-section map. -/
theorem action_snd
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (P : ProjTwistPresentation (grading k V))
    (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
    (hcanonical : c.IsCanonical) :
    action k V b L evaluation e hevaluation P c hcanonical ≫
        (pullback.snd _ _ : ambientScheme k V ⟶ scheme k V) =
      c.map := by
  unfold action
  exact pullback.lift_snd _ _ _

/-- Degree-one evaluation sections already cut out the entire action domain. This is an
identity of scheme opens: the proof uses the degree-one standard-open cover of the target
and the prescribed inverse images of the canonical section map. -/
theorem actionDomain_eq_iSup_degreeOne
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (P : ProjTwistPresentation (grading k V))
    (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
    (hcanonical : c.IsCanonical) :
    actionDomain k V b L evaluation e hevaluation =
      ⨆ v : V, (inferInstance : Scheme.Modules.Invertible L).nonvanishingOpen
        (Scheme.Modules.projSectionMapDegreeSection (grading k V) L evaluation 1
          ⟨SymmetricAlgebra.ι k V v, by
            simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v⟩) := by
  have hopen (v : V) := hcanonical.preimage_basicOpen Nat.zero_lt_one
    (show SymmetricAlgebra.ι k V v ∈ grading k V 1 by
      simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v)
  ext x
  constructor
  · intro hx
    let y : actionDomain k V b L evaluation e hevaluation := ⟨x, hx⟩
    have hb := tautologicalBasis_isBasis (k := k) (V := V)
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at hb
    obtain ⟨U, ⟨v, hU⟩, hy, _⟩ := hb (U := ⊤) (x := c.map y) trivial
    apply TopologicalSpace.Opens.mem_iSup.mpr
    refine ⟨v, ?_⟩
    rw [← hopen v]
    exact ⟨y, hU hy, rfl⟩
  · intro hx
    obtain ⟨v, hv⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    rw [← hopen v] at hv
    obtain ⟨y, _, rfl⟩ := hv
    exact y.2

/-- The actual domain fibre is the union of the inverse images of the nonvanishing opens
of the degree-one evaluation sections. This describes scheme opens before identifying the
pulled-back sections with the sections of `g(v)`. -/
theorem actionDomain_fiber_eq_iSup_degreeOne
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (P : ProjTwistPresentation (grading k V))
    (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
    (hcanonical : c.IsCanonical)
    (g : Module.End k V) (hg : g ≠ 0) :
    Parameter.fixedParameter g hg ⁻¹ᵁ actionDomain k V b L evaluation e hevaluation =
      ⨆ v : V, Parameter.fixedParameter g hg ⁻¹ᵁ
        (inferInstance : Scheme.Modules.Invertible L).nonvanishingOpen
          (Scheme.Modules.projSectionMapDegreeSection (grading k V) L evaluation 1
            ⟨SymmetricAlgebra.ι k V v, by
              simpa [grading] using LinearMap.mem_range_self (SymmetricAlgebra.ι k V) v⟩) := by
  rw [actionDomain_eq_iSup_degreeOne k V b L evaluation e hevaluation P c hcanonical]
  exact (Parameter.fixedParameter g hg).preimage_iSup _

/-- Specialization of the universal evaluation domain is cut out by the degree-one
sections `g(v)`. This is an equality of scheme opens, over an arbitrary field. -/
theorem actionDomain_fiber_eq_iSup
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (g : Module.End k V) (hg : g ≠ 0) :
    Parameter.fixedParameter g hg ⁻¹ᵁ actionDomain k V b L evaluation e hevaluation =
      ⨆ v : V, vectorBasicOpen (g v) := sorry

/-- Under the specified ambient-fibre identification from `Parameter`, the domain fibre is
exactly the open subobject `U(g)` already used by `Map.hom`. -/
theorem actionDomain_fiber
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (g : Module.End k V) (hg : g ≠ 0) :
    Parameter.fixedParameter g hg ⁻¹ᵁ actionDomain k V b L evaluation e hevaluation =
      Parameter.specializedDomain g hg := by
  rw [actionDomain_fiber_eq_iSup k V b L evaluation e hevaluation g hg,
    Parameter.specializedDomain_eq_iSup]

/-- The actual inverse-image open along the fixed-parameter embedding. Via
`Parameter.ambientFiberIso` this is the open subobject of the ambient scheme fibre. -/
abbrev fiberDomain
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (g : Module.End k V) (hg : g ≠ 0) : (scheme k V).Opens :=
  Parameter.fixedParameter g hg ⁻¹ᵁ actionDomain k V b L evaluation e hevaluation

/-- The quotient-point nonvanishing criterion on the actual universal-domain fibre. -/
theorem linearQuotientPoint_mem_fiberDomain
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (q : V →ₗ[k] k) (hq : Function.Surjective q) (x : Spec (CommRingCat.of k))
    (g : Module.End k V) (hg : g ≠ 0) :
    Parameter.linearQuotientPoint q hq x ∈ fiberDomain k V b L evaluation e hevaluation g hg ↔
      q.comp g ≠ 0 := by
  rw [fiberDomain, actionDomain_fiber, Parameter.linearQuotientPoint_mem_specializedDomain]

/-- Restriction of the actual fixed-parameter embedding to the inverse-image open. Its data
are independent of the theorem identifying that open with `U(g)`. -/
def fiberInclusion
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (g : Module.End k V) (hg : g ≠ 0) :
    (fiberDomain k V b L evaluation e hevaluation g hg).toScheme ⟶
      (actionDomain k V b L evaluation e hevaluation).toScheme :=
  Parameter.fixedParameter g hg ∣_ actionDomain k V b L evaluation e hevaluation

/-- The domain-fibre comparison includes the actual open embeddings. -/
@[reassoc] theorem fiberInclusion_ι
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (g : Module.End k V) (hg : g ≠ 0) :
    fiberInclusion k V b L evaluation e hevaluation g hg ≫
        (actionDomain k V b L evaluation e hevaluation).ι =
      (fiberDomain k V b L evaluation e hevaluation g hg).ι ≫ Parameter.fixedParameter g hg := by
  simp [fiberInclusion]

/-- The open-subscheme square identifying the domain fibre is cartesian. -/
theorem actionDomain_fiber_isPullback
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (g : Module.End k V) (hg : g ≠ 0) :
    IsPullback (fiberInclusion k V b L evaluation e hevaluation g hg)
      (fiberDomain k V b L evaluation e hevaluation g hg).ι
      (actionDomain k V b L evaluation e hevaluation).ι (Parameter.fixedParameter g hg) := by
  exact isPullback_morphismRestrict (Parameter.fixedParameter g hg)
    (actionDomain k V b L evaluation e hevaluation)

/-- The inverse-image open is the actual scheme fibre over `parameterPoint g hg`. -/
theorem fiberDomain_isPullback
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (g : Module.End k V) (hg : g ≠ 0) :
    IsPullback (fiberInclusion k V b L evaluation e hevaluation g hg)
      ((fiberDomain k V b L evaluation e hevaluation g hg).ι ≫ toSpec k V)
      ((actionDomain k V b L evaluation e hevaluation).ι ≫
        (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V))
      (Parameter.parameterPoint g hg) :=
  (actionDomain_fiber_isPullback k V b L evaluation e hevaluation g hg).paste_vert
    (Parameter.fixedParameter_isPullback g hg)

/-- On the domain fibre the first component is the fixed parameter point. -/
theorem action_fiber_fst
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (P : ProjTwistPresentation (grading k V))
    (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
    (hcanonical : c.IsCanonical)
    (g : Module.End k V) (hg : g ≠ 0) :
    fiberInclusion k V b L evaluation e hevaluation g hg ≫
        action k V b L evaluation e hevaluation P c hcanonical ≫
          (pullback.fst _ _ : ambientScheme k V ⟶ parameterScheme k V) =
      (fiberDomain k V b L evaluation e hevaluation g hg).ι ≫
        toSpec k V ≫ Parameter.parameterPoint g hg := by
  rw [action_fst, fiberInclusion_ι_assoc, Parameter.fixedParameter_fst]

/-- The second component of the action on the scheme fibre is the existing partial projective
morphism induced by `[g]`, with its domain compared by `fiberInclusion`. -/
theorem action_fiber_snd
    (L : (ambientScheme k V).Modules) [Scheme.Modules.Invertible L]
    (evaluation : grading k V →+*ᵍ RingedSpace.GradedSections.grading L)
    (e : L ≅ evaluationSheaf k V)
    (hevaluation : IsUniversalEvaluation k V b L evaluation e)
    (P : ProjTwistPresentation (grading k V))
    (c : Scheme.Modules.ProjSectionMap (grading k V) L P evaluation)
    (hcanonical : c.IsCanonical)
    (g : Module.End k V) (hg : g ≠ 0) :
    fiberInclusion k V b L evaluation e hevaluation g hg ≫
        action k V b L evaluation e hevaluation P c hcanonical ≫
          (pullback.snd _ _ : ambientScheme k V ⟶ scheme k V) =
      ((scheme k V).isoOfEq (actionDomain_fiber k V b L evaluation e hevaluation g hg)).hom ≫
        Parameter.specializedHom g hg := sorry

end AlgebraicGeometry.ProjectiveSpace.VectorSpace.ProjectiveEndomorphism
