module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FiniteContinuousSpan
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Single

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open scoped ZeroObject
noncomputable section
universe u v

namespace FiniteThreeTermModel

set_option backward.isDefEq.respectTransparency false in
private theorem moduleCat_quasiIso_of_lifts {R : Type u} [Ring R] (T U : ShortComplex (ModuleCat.{v} R)) (φ : T ⟶ U)
    (hboundary : ∀ x : T.X₂, T.g x = 0 →
      φ.τ₂ x ∈ LinearMap.range U.f.hom → x ∈ LinearMap.range T.f.hom)
    (hrep : ∀ y : U.X₂, U.g y = 0 → ∃ x : T.X₂,
      T.g x = 0 ∧ φ.τ₂ x - y ∈ LinearMap.range U.f.hom) :
    ShortComplex.QuasiIso φ := by
  let γ : ShortComplex.LeftHomologyMapData φ
      T.moduleCatLeftHomologyData U.moduleCatLeftHomologyData := default
  have hK (x : LinearMap.ker T.g.hom) : (γ.φK x).val = φ.τ₂ x.val :=
    congrArg (fun f ↦ f.hom x) γ.commi
  have hπ (x : LinearMap.ker T.g.hom) :
      γ.φH ((LinearMap.range T.moduleCatToCycles).mkQ x) =
        (LinearMap.range U.moduleCatToCycles).mkQ (γ.φK x) :=
    ConcreteCategory.congr_hom γ.commπ x
  rw [γ.quasiIso_iff]
  have hzero : ∀ z, γ.φH z = 0 → z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := (LinearMap.range T.moduleCatToCycles).mkQ_surjective z
    rw [hπ] at hz
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
    have hb : φ.τ₂ x.val ∈ LinearMap.range U.f.hom :=
      ⟨a, by simpa [ShortComplex.moduleCatToCycles, ← hK x] using congrArg Subtype.val ha⟩
    obtain ⟨b, hb⟩ := hboundary x.val x.property hb
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨b, Subtype.ext hb⟩
  letI : Mono γ.φH := (ModuleCat.mono_iff_injective _).2 (by
    intro a b hab
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hab, sub_self])
  letI : Epi γ.φH := (ModuleCat.epi_iff_surjective _).2 (by
    intro z
    obtain ⟨y, rfl⟩ := (LinearMap.range U.moduleCatToCycles).mkQ_surjective z
    obtain ⟨x, hx, a, ha⟩ := hrep y.val y.property
    refine ⟨(LinearMap.range T.moduleCatToCycles).mkQ ⟨x, hx⟩, ?_⟩
    rw [hπ]
    apply (Submodule.Quotient.eq _).2
    refine ⟨a, Subtype.ext ?_⟩
    change U.f.hom a = (γ.φK ⟨x, hx⟩).val - y.val
    rw [hK]
    exact ha)
  exact isIso_of_mono_of_epi _

section Coefficients
variable (R : Type u) [Ring R] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
abbrev coefficients : DiscreteModuleCat R G ⥤ ModuleCat.{max u v} R :=
  (openStabilizer R G).ι ⋙ Action.forget (ModuleCat R) G
instance coefficients_preservesHomology : (coefficients R G).PreservesHomology where
  preservesKernels {_ _} f := by
    letI := (openStabilizer R G).preservesKernels_ι f
    dsimp [coefficients]
    infer_instance
  preservesCokernels {_ _} f := by
    letI := (openStabilizer R G).preservesCokernels_ι f
    dsimp [coefficients]
    infer_instance
instance coefficients_reflectsIsomorphisms : (coefficients R G).ReflectsIsomorphisms where
  reflects f hf := by
    letI : IsIso f.hom.hom := hf
    letI : IsIso f.hom := inferInstance
    letI : IsIso ((openStabilizer R G).ι.map f) := inferInstanceAs (IsIso f.hom)
    exact isIso_of_reflects_iso f (openStabilizer R G).ι

end Coefficients

variable (R : Type u) [Ring R] [Finite R]
variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (S : ShortComplex (DiscreteModuleCat R G))

/-- Concrete bottom cohomology of the three-term truncation. -/
abbrev H0 := LinearMap.ker S.f.hom.hom.hom

/-- Concrete top cohomology of the three-term truncation. -/
abbrev H2 := S.X₃.obj.V ⧸ LinearMap.range S.g.hom.hom.hom

omit [Finite R] [IsTopologicalGroup G] [CompactSpace G] in
/-- The original two differentials compose to zero on coefficient vectors. -/
theorem zero_apply (x : S.X₁.obj.V) :
    S.g.hom.hom.hom (S.f.hom.hom.hom x) = 0 := by
  exact congrArg (fun f : S.X₁ ⟶ S.X₃ ↦ f.hom.hom.hom x) S.zero

/-- The actual first differential with codomain restricted to cycles. -/
def toCycles : S.X₁.obj.V →ₗ[R] LinearMap.ker S.g.hom.hom.hom :=
  LinearMap.codRestrict _ S.f.hom.hom.hom (zero_apply R G S)

/-- Concrete middle cohomology, with quotient representatives available. -/
abbrev H1 := (LinearMap.ker S.g.hom.hom.hom) ⧸ LinearMap.range (toCycles R G S)

/-- Start with actual representatives of all top cohomology classes. -/
def topGenerators : Set S.X₃.obj.V := Set.range (fun z : H2 R G S ↦ Quotient.out z)

/-- The top representative has exactly the prescribed cohomology class. -/
theorem topRepresentative_spec (z : H2 R G S) :
    (LinearMap.range S.g.hom.hom.hom).mkQ (Quotient.out z) = z := Quotient.out_eq z

/-- The top finite stage is its explicit invariant span. -/
abbrev top := FiniteContinuousSpan.span R G S.X₃ (topGenerators R G S)

/-- The finite top stage vectors that are genuine boundaries in S. -/
abbrev TopBoundary := {x : top R G S // x.val ∈ LinearMap.range S.g.hom.hom.hom}

/-- Choose preimages ONLY of specified boundary vectors. -/
def topLift (x : TopBoundary R G S) : S.X₂.obj.V := Classical.choose x.property

/-- This is the specification of the selected boundary preimage. -/
theorem topLift_spec (x : TopBoundary R G S) :
    S.g.hom.hom.hom (topLift R G S x) = x.val.val := Classical.choose_spec x.property

/-- Add middle cohomology representatives and lifts of all top boundary relations. -/
def middleGenerators : Set S.X₂.obj.V :=
  Set.range (topLift R G S) ∪ Set.range (fun z : H1 R G S ↦ (Quotient.out z).val)

/-- The selected middle cycle represents exactly its given quotient class. -/
theorem middleRepresentative_spec (z : H1 R G S) :
    (LinearMap.range (toCycles R G S)).mkQ (Quotient.out z) = z := Quotient.out_eq z

/-- The actual invariant middle stage. -/
abbrev middle := FiniteContinuousSpan.span R G S.X₂ (middleGenerators R G S)

/-- The middle-stage vectors that are genuine boundaries in S. -/
abbrev MiddleBoundary := {x : middle R G S // x.val ∈ LinearMap.range S.f.hom.hom.hom}

/-- Choose preimages of exactly those middle boundary vectors. -/
def middleLift (x : MiddleBoundary R G S) : S.X₁.obj.V := Classical.choose x.property

/-- Specification of the chosen middle boundary lift. -/
theorem middleLift_spec (x : MiddleBoundary R G S) :
    S.f.hom.hom.hom (middleLift R G S x) = x.val.val := Classical.choose_spec x.property

/-- Finish with these boundary lifts and all bottom cohomology vectors. -/
def bottomGenerators : Set S.X₁.obj.V :=
  Set.range (middleLift R G S) ∪ Set.range (fun z : H0 R G S ↦ z.val)

/-- The actual invariant bottom stage. -/
abbrev bottom := FiniteContinuousSpan.span R G S.X₁ (bottomGenerators R G S)

/-- The differentials preserve the specified finite-stage choices by construction. -/
theorem middle_maps_top : middle R G S ≤ (top R G S).comap S.g.hom.hom.hom := by
  apply FiniteContinuousSpan.span_le_comap R G S.X₂ _ S.g _
    (FiniteContinuousSpan.stable R G S.X₃ _)
  rintro _ (⟨x, rfl⟩ | ⟨z, rfl⟩)
  · rw [topLift_spec]
    exact x.val.property
  · change S.g.hom.hom.hom (Quotient.out z).val ∈ top R G S
    rw [(Quotient.out z).property]
    exact (top R G S).zero_mem

/-- Every bottom generator maps to the middle stage. -/
theorem bottom_maps_middle : bottom R G S ≤ (middle R G S).comap S.f.hom.hom.hom := by
  apply FiniteContinuousSpan.span_le_comap R G S.X₁ _ S.f _
    (FiniteContinuousSpan.stable R G S.X₂ _)
  rintro _ (⟨x, rfl⟩ | ⟨z, rfl⟩)
  · rw [middleLift_spec]
    exact x.val.property
  · change S.f.hom.hom.hom z.val ∈ middle R G S
    rw [z.property]
    exact (middle R G S).zero_mem

/-- The actual subcomplex differentials are restrictions of the original maps. -/
def model : ShortComplex (DiscreteModuleCat R G) where
  X₁ := FiniteContinuousSpan.obj R G S.X₁ (bottomGenerators R G S)
  X₂ := FiniteContinuousSpan.obj R G S.X₂ (middleGenerators R G S)
  X₃ := FiniteContinuousSpan.obj R G S.X₃ (topGenerators R G S)
  f := ObjectProperty.homMk
    { hom := ModuleCat.ofHom (LinearMap.codRestrict (middle R G S)
        (S.f.hom.hom.hom.domRestrict (bottom R G S))
        (fun x ↦ bottom_maps_middle R G S x.property))
      comm := fun g ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (S.f.hom.comm g) x.val }
  g := ObjectProperty.homMk
    { hom := ModuleCat.ofHom (LinearMap.codRestrict (top R G S)
        (S.g.hom.hom.hom.domRestrict (middle R G S))
        (fun x ↦ middle_maps_top R G S x.property))
      comm := fun g ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (S.g.hom.comm g) x.val }
  zero := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact zero_apply R G S x.val

/-- Inclusion uses the original subtype maps in each degree. -/
def inclusion : model R G S ⟶ S where
  τ₁ := FiniteContinuousSpan.inclusion R G S.X₁ (bottomGenerators R G S)
  τ₂ := FiniteContinuousSpan.inclusion R G S.X₂ (middleGenerators R G S)
  τ₃ := FiniteContinuousSpan.inclusion R G S.X₃ (topGenerators R G S)
  comm₁₂ := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ModuleCat.hom_ext
    rfl
  comm₂₃ := by
    apply ObjectProperty.hom_ext
    apply Action.Hom.ext
    apply ModuleCat.hom_ext
    rfl

instance top_finite [Finite (H2 R G S)] : Finite (top R G S) :=
  FiniteContinuousSpan.finite R G S.X₃ _ (Set.finite_range _)

instance middle_finite [Finite (H2 R G S)] [Finite (H1 R G S)] : Finite (middle R G S) :=
  FiniteContinuousSpan.finite R G S.X₂ _ ((Set.finite_range _).union (Set.finite_range _))

instance bottom_finite [Finite (H2 R G S)] [Finite (H1 R G S)] [Finite (H0 R G S)] :
    Finite (bottom R G S) :=
  FiniteContinuousSpan.finite R G S.X₁ _ ((Set.finite_range _).union (Set.finite_range _))

/-- Realize this short complex in degrees 0,1,2 with genuine zero extension. -/
def terms : ℕ → DiscreteModuleCat R G
  | 0 => S.X₁
  | 1 => S.X₂
  | 2 => S.X₃
  | _ + 3 => 0

/-- The only nonzero differentials are the original two maps. -/
def differential : ∀ n : ℕ, terms R G S n ⟶ terms R G S (n + 1)
  | 0 => S.f
  | 1 => S.g
  | _ + 2 => 0

/-- The actual differential squares to zero. -/
theorem differential_squared (n : ℕ) :
    differential R G S n ≫ differential R G S (n + 1) = 0 := by
  rcases n with _ | _ | n
  · exact S.zero
  · exact comp_zero
  · exact zero_comp

/-- A concrete nonnegative cochain complex, rather than a cohomology-object substitute. -/
def cochain := CochainComplex.of (terms R G S) (differential R G S) (differential_squared R G S)

/-- The finite-model comparison consists only of the specified inclusions. -/
def cochainInclusion : cochain R G (model R G S) ⟶ cochain R G S :=
  CochainComplex.ofHom
    (fun n ↦ match n with
      | 0 => (inclusion R G S).τ₁
      | 1 => (inclusion R G S).τ₂
      | 2 => (inclusion R G S).τ₃
      | _ + 3 => 0) (by
        intro n
        simp only [cochain, CochainComplex.of_d]
        rcases n with _ | _ | _ | n
        · exact (inclusion R G S).comm₁₂.symm
        · exact (inclusion R G S).comm₂₃.symm
        · simp [differential]
        · simp [differential])

theorem middle_boundary_lift (x : middle R G S) (hx : x.val ∈ LinearMap.range S.f.hom.hom.hom) :
    ∃ b : bottom R G S, S.f.hom.hom.hom b.val = x.val := by
  let z : MiddleBoundary R G S := ⟨x, hx⟩
  refine ⟨⟨middleLift R G S z, ?_⟩, middleLift_spec R G S z⟩
  exact FiniteContinuousSpan.mem R G S.X₁ _ _ (Or.inl ⟨z, rfl⟩)
theorem top_boundary_lift (x : top R G S) (hx : x.val ∈ LinearMap.range S.g.hom.hom.hom) :
    ∃ b : middle R G S, S.g.hom.hom.hom b.val = x.val := by
  let z : TopBoundary R G S := ⟨x, hx⟩
  refine ⟨⟨topLift R G S z, ?_⟩, topLift_spec R G S z⟩
  exact FiniteContinuousSpan.mem R G S.X₂ _ _ (Or.inl ⟨z, rfl⟩)
theorem middle_cycle_representative (y : S.X₂.obj.V) (hy : S.g.hom.hom.hom y = 0) :
    ∃ x : middle R G S, S.g.hom.hom.hom x.val = 0 ∧
      x.val - y ∈ LinearMap.range S.f.hom.hom.hom := by
  let c : LinearMap.ker S.g.hom.hom.hom := ⟨y, hy⟩
  let z : H1 R G S := (LinearMap.range (toCycles R G S)).mkQ c
  refine ⟨⟨(Quotient.out z).val, ?_⟩, (Quotient.out z).property, ?_⟩
  · exact FiniteContinuousSpan.mem R G S.X₂ _ _ (Or.inr ⟨z, rfl⟩)
  · have h := (Submodule.Quotient.eq _).1 (middleRepresentative_spec R G S z)
    obtain ⟨b, hb⟩ := h
    exact ⟨b, congrArg Subtype.val hb⟩
theorem top_representative (y : S.X₃.obj.V) :
    ∃ x : top R G S, x.val - y ∈ LinearMap.range S.g.hom.hom.hom := by
  let z : H2 R G S := (LinearMap.range S.g.hom.hom.hom).mkQ y
  refine ⟨⟨Quotient.out z, ?_⟩, ?_⟩
  · exact FiniteContinuousSpan.mem R G S.X₃ _ _ ⟨z, rfl⟩
  · exact (Submodule.Quotient.eq _).1 (topRepresentative_spec R G S z)

/-- The representatives give surjectivity and the chosen boundary lifts give
injectivity in all three degrees. No projectivity of finite representations is used. -/
theorem cochainInclusion_quasiIso : QuasiIso (cochainInclusion R G S) := by
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    (cochainInclusion R G S) (coefficients R G)]
  rw [quasiIso_iff]
  intro n
  rcases n with _ | _ | _ | n
  · rw [CochainComplex.quasiIsoAt₀_iff]
    apply moduleCat_quasiIso_of_lifts
    · intro x _ hb
      change x.val ∈ LinearMap.range (0 : S.X₁.obj.V →ₗ[R] S.X₁.obj.V) at hb
      have hx : x.val = 0 := by simpa using hb
      refine ⟨0, ?_⟩
      apply Subtype.ext
      exact hx.symm
    · intro y hy
      change S.f.hom.hom.hom y = 0 at hy
      have hm : y ∈ bottom R G S :=
        FiniteContinuousSpan.mem R G S.X₁ _ _ (Or.inr ⟨⟨y, hy⟩, rfl⟩)
      refine ⟨⟨y, hm⟩, ?_, ?_⟩
      · apply Subtype.ext
        exact hy
      · exact ⟨0, (sub_self y).symm⟩
  · rw [quasiIsoAt_iff' _ 0 1 2
      ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
      ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))]
    apply moduleCat_quasiIso_of_lifts
    · intro x _ hb
      change x.val ∈ LinearMap.range S.f.hom.hom.hom at hb
      obtain ⟨b, hb⟩ := middle_boundary_lift R G S x hb
      exact ⟨b, Subtype.ext hb⟩
    · intro y hy
      change S.g.hom.hom.hom y = 0 at hy
      obtain ⟨x, hx, hb⟩ := middle_cycle_representative R G S y hy
      exact ⟨x, Subtype.ext hx, hb⟩
  · rw [quasiIsoAt_iff' _ 1 2 3
      ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))
      ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 2 3 from rfl))]
    apply moduleCat_quasiIso_of_lifts
    · intro x _ hb
      change x.val ∈ LinearMap.range S.g.hom.hom.hom at hb
      obtain ⟨b, hb⟩ := top_boundary_lift R G S x hb
      exact ⟨b, Subtype.ext hb⟩
    · intro y _
      obtain ⟨x, hx⟩ := top_representative R G S y
      exact ⟨x, rfl, hx⟩
  · have hz := (coefficients R G).map_isZero (isZero_zero (DiscreteModuleCat R G))
    apply (quasiIsoAt_iff_exactAt _ _ (HomologicalComplex.ExactAt.of_isZero hz)).2
    exact HomologicalComplex.ExactAt.of_isZero hz

set_option backward.isDefEq.respectTransparency false in
private theorem finite_concrete (a n b : ℕ)
    (ha : (ComplexShape.up ℕ).prev n = a) (hb : (ComplexShape.up ℕ).next n = b)
    [Finite ((cochain R G S).homology n).obj.V] :
    Finite (((cochain R G S).sc' a n b).map (coefficients R G)).moduleCatLeftHomologyData.H := by
  let T := (cochain R G S).sc' a n b
  let e := (T.map (coefficients R G)).moduleCatHomologyIso.symm ≪≫
    T.mapHomologyIso (coefficients R G) ≪≫
    (coefficients R G).mapIso ((cochain R G S).homologyIsoSc' a n b ha hb).symm
  letI : Finite ((coefficients R G).obj ((cochain R G S).homology n)) :=
    inferInstanceAs (Finite ((cochain R G S).homology n).obj.V)
  exact Finite.of_injective e.hom ((ModuleCat.mono_iff_injective e.hom).1 inferInstance)
set_option backward.isDefEq.respectTransparency false in
theorem finite_H0 [Finite ((cochain R G S).homology 0).obj.V] : Finite (H0 R G S) := by
  let T := ((cochain R G S).sc' 0 0 1).map (coefficients R G)
  letI : Finite T.moduleCatLeftHomologyData.H :=
    finite_concrete R G S 0 0 1 (by simp) (by simp)
  let f : H0 R G S → T.moduleCatLeftHomologyData.H :=
    fun x ↦ (LinearMap.range T.moduleCatToCycles).mkQ x
  apply Finite.of_injective f
  intro x y hxy
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).1 hxy
  change (0 : H0 R G S) = x - y at hz
  exact sub_eq_zero.mp hz.symm
set_option backward.isDefEq.respectTransparency false in
theorem finite_H1 [Finite ((cochain R G S).homology 1).obj.V] : Finite (H1 R G S) := by
  exact finite_concrete R G S 0 1 2
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))
set_option backward.isDefEq.respectTransparency false in
theorem finite_H2 [Finite ((cochain R G S).homology 2).obj.V] : Finite (H2 R G S) := by
  letI := finite_concrete R G S 1 2 3
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 2 3 from rfl))
  let T := ((cochain R G S).sc' 1 2 3).map (coefficients R G)
  let f : H2 R G S → T.moduleCatLeftHomologyData.H := fun z ↦
    (LinearMap.range T.moduleCatToCycles).mkQ ⟨Quotient.out z, rfl⟩
  apply Finite.of_injective f
  intro x y hxy
  obtain ⟨a, ha⟩ := (Submodule.Quotient.eq _).1 hxy
  have h : (LinearMap.range S.g.hom.hom.hom).mkQ (Quotient.out x) =
      (LinearMap.range S.g.hom.hom.hom).mkQ (Quotient.out y) :=
    (Submodule.Quotient.eq _).2 ⟨a, congrArg Subtype.val ha⟩
  exact (topRepresentative_spec R G S x).symm.trans (h.trans (topRepresentative_spec R G S y))

/-- Finiteness is conditional on finite cohomology of the given truncation,
not a universal finiteness or projectivity claim about arbitrary representations. -/
theorem finite_model_terms [Finite (H2 R G S)] [Finite (H1 R G S)] [Finite (H0 R G S)]
    (n : ℕ) : Finite ((cochain R G (model R G S)).X n).obj.V := by
  rcases n with _ | _ | _ | n
  · exact bottom_finite R G S
  · exact middle_finite R G S
  · exact top_finite R G S
  · change Finite (0 : DiscreteModuleCat R G).obj.V
    let F := (openStabilizer R G).ι ⋙ Action.forget (ModuleCat R) G
    letI : Subsingleton (0 : DiscreteModuleCat R G).obj.V :=
      ModuleCat.subsingleton_of_isZero (F.map_isZero (isZero_zero _))
    infer_instance

end FiniteThreeTermModel
