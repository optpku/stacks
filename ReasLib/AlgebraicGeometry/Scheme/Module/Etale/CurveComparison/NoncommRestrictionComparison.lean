module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommResidualCoinvariants
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Restricting an arithmetic resolution

A projective resolution in compact Γ-representations computes a relative
Γ-derived functor. Its restriction computes ordinary G-homology provided the
restricted terms are coinvariants-acyclic (in particular, when projective).
The comparison below starts with a supplied G-projective resolution and lifts
its augmentation into the restricted Γ-resolution. No resolution objects are
chosen here. The comparison with ordinary G-homology forgets the residual action;
the residual action on the arithmetic model remains the one in its owner.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u

namespace NoncommRestrictionComparison

/- The lifting construction needs exactness of restriction, but does not need
restriction to preserve projectives. It also works for other exact functors. -/
namespace Mapped
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {M : C} (P : ProjectiveResolution M) (J : ProjectiveResolution (F.obj M))

abbrev complex : ChainComplex D ℕ :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex

/-- The full augmentation of the restricted chain, using the actual mapped
zeroth augmentation component. -/
def augmentation : complex F P ⟶ (ChainComplex.single₀ D).obj (F.obj M) :=
  (ChainComplex.toSingle₀Equiv (complex F P) _).symm
    ⟨F.map (P.π.f 0), by
      change F.map (P.complex.d 1 0) ≫ F.map (P.π.f 0) = 0
      rw [← F.map_comp, P.complex_d_comp_π_f_zero, F.map_zero]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Lift the actual G-augmentation along the mapped Γ-augmentation. -/
def zero : J.complex.X 0 ⟶ (complex F P).X 0 :=
  Projective.factorThru (J.π.f 0) (F.map (P.π.f 0))

/-- Exactness of the mapped augmentation, without a projectivity assertion. -/
theorem exactZero :
    (ShortComplex.mk (F.map (P.complex.d 1 0)) (F.map (P.π.f 0)) (by
      rw [← F.map_comp, P.complex_d_comp_π_f_zero, F.map_zero])).Exact := by
  exact P.exact₀.map F

set_option backward.isDefEq.respectTransparency false in
/-- Lift the first differential through exactness of the restricted resolution. -/
def one : J.complex.X 1 ⟶ (complex F P).X 1 :=
  (exactZero F P).liftFromProjective (J.complex.d 1 0 ≫ zero F P J) (by
    dsimp [zero]
    rw [Category.assoc, Projective.factorThru_comp, J.complex_d_comp_π_f_zero])

theorem one_zero_comm : one F P J ≫ (complex F P).d 1 0 =
    J.complex.d 1 0 ≫ zero F P J := by
  apply (exactZero F P).liftFromProjective_comp

set_option backward.isDefEq.respectTransparency false in
/-- Successive lifts use projectivity of the G-source, not of the restricted terms. -/
def succ (n : ℕ) (g : J.complex.X n ⟶ (complex F P).X n)
    (g' : J.complex.X (n + 1) ⟶ (complex F P).X (n + 1))
    (w : g' ≫ (complex F P).d (n + 1) n = J.complex.d (n + 1) n ≫ g) :
    Σ' g'' : J.complex.X (n + 2) ⟶ (complex F P).X (n + 2),
      g'' ≫ (complex F P).d (n + 2) (n + 1) = J.complex.d (n + 2) (n + 1) ≫ g' :=
  ⟨((P.exact_succ n).map F).liftFromProjective (J.complex.d (n + 2) (n + 1) ≫ g')
    (by
      change (J.complex.d (n + 2) (n + 1) ≫ g') ≫ (complex F P).d (n + 1) n = 0
      rw [Category.assoc, w, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]),
    ((P.exact_succ n).map F).liftFromProjective_comp _ _⟩

/-- Actual recursively constructed chain comparison. -/
def comparison : J.complex ⟶ complex F P :=
  ChainComplex.mkHom _ _ (zero F P J) (one F P J) (one_zero_comm F P J)
    (fun n ⟨g, g', w⟩ ↦ ⟨(succ F P J n g g' w).1, (succ F P J n g g' w).2⟩)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison covers the identity of the coefficient, in augmentation degree. -/
theorem comparison_augmentation :
    (comparison F P J).f 0 ≫ F.map (P.π.f 0) = J.π.f 0 := by
  change zero F P J ≫ F.map (P.π.f 0) = J.π.f 0
  exact Projective.factorThru_comp _ _

set_option backward.isDefEq.respectTransparency false in
/-- The full augmentation square commutes, not just its underlying homology. -/
theorem comparison_comp_augmentation : comparison F P J ≫ augmentation F P = J.π := by
  apply (ChainComplex.toSingle₀Equiv J.complex (F.obj M)).injective
  apply Subtype.ext
  change (comparison F P J).f 0 ≫ (augmentation F P).f 0 = J.π.f 0
  simpa only [augmentation, ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
    using comparison_augmentation F P J

set_option backward.isDefEq.respectTransparency false in
/-- A map from a projective resolution to the restricted resolution which
vanishes on the augmentation is null-homotopic. Only the source terms need
be projective. The homotopy is constructed by successive exactness lifts. -/
def nullHomotopy {X : D} (K : ProjectiveResolution X)
    (f : K.complex ⟶ complex F P)
    (hf : f.f 0 ≫ F.map (P.π.f 0) = 0) : Homotopy f 0 := by
  let z : K.complex.X 0 ⟶ (complex F P).X 1 := (exactZero F P).liftFromProjective (f.f 0) hf
  have hz : z ≫ (complex F P).d 1 0 = f.f 0 :=
    (exactZero F P).liftFromProjective_comp _ _
  let o : K.complex.X 1 ⟶ (complex F P).X 2 := ((P.exact_succ 0).map F).liftFromProjective
    (f.f 1 - K.complex.d 1 0 ≫ z) (by
      change (f.f 1 - K.complex.d 1 0 ≫ z) ≫ (complex F P).d 1 0 = 0
      rw [Preadditive.sub_comp, Category.assoc, hz, f.comm, sub_self])
  have ho : o ≫ (complex F P).d 2 1 = f.f 1 - K.complex.d 1 0 ≫ z :=
    ((P.exact_succ 0).map F).liftFromProjective_comp _ _
  refine Homotopy.mkInductive f z (by simpa using hz.symm) o
    (by rw [ho]; abel) ?_
  intro n h
  rcases h with ⟨g, g', w⟩
  let t : K.complex.X (n + 2) ⟶ (complex F P).X (n + 3) := ((P.exact_succ (n + 1)).map F).liftFromProjective
    (f.f (n + 2) - K.complex.d (n + 2) (n + 1) ≫ g') (by
      change (f.f (n + 2) - K.complex.d (n + 2) (n + 1) ≫ g') ≫
        (complex F P).d (n + 2) (n + 1) = 0
      rw [Preadditive.sub_comp, f.comm, w, Preadditive.comp_add,
        ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp, zero_add,
        Category.assoc, sub_self])
  refine ⟨t, ?_⟩
  have ht : t ≫ (complex F P).d (n + 3) (n + 2) =
      f.f (n + 2) - K.complex.d (n + 2) (n + 1) ≫ g' :=
    ((P.exact_succ (n + 1)).map F).liftFromProjective_comp _ _
  rw [ht]
  abel

/-- Augmentation-compatible lifts agree up to the explicitly constructed
homotopy, without requiring projectivity of the restricted terms. -/
def liftHomotopy {X : D} (K : ProjectiveResolution X)
    (f g : K.complex ⟶ complex F P)
    (h : f.f 0 ≫ F.map (P.π.f 0) = g.f 0 ≫ F.map (P.π.f 0)) : Homotopy f g :=
  Homotopy.equivSubZero.invFun (nullHomotopy F P K (f - g) (by
    change (f.f 0 - g.f 0) ≫ F.map (P.π.f 0) = 0
    rw [Preadditive.sub_comp, h, sub_self]))

end Mapped

section Underived
variable (R G Γ : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable (φ : G →ₜ* Γ)

/-- Forget the continuous action and topology, retaining the coefficient module. -/
def underlying (G : Type u) [Group G] [TopologicalSpace G] :
    NoncommCompactRepresentation.Cat R G ⥤ ModuleCat.{u} R :=
  (NoncommCompactRepresentation.continuousAction R G).ι ⋙
    Action.forget (NoncommCompactModule R) G ⋙ NoncommCompactModule.forget R

instance underlying_additive (G : Type u) [Group G] [TopologicalSpace G] :
    (underlying R G).Additive where
  map_add := by intros; rfl

omit [Finite R] [IsTopologicalGroup G] in
/-- Equivariant maps preserve the closed G-relation submodules. -/
theorem map_relations {M N : NoncommCompactRepresentation.Cat R G} (f : M ⟶ N) :
    NoncommCompactTensor.relations R G M ≤
      (NoncommCompactTensor.relations R G N).comap
        (show _ →L[R] _ from f.hom.hom).toLinearMap := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.2
    rintro _ ⟨⟨g, x⟩, rfl⟩
    change (show _ →L[R] _ from f.hom.hom)
      ((show _ →L[R] _ from M.obj.ρ g) x - x) ∈ NoncommCompactTensor.relations R G N
    rw [map_sub]
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨(g, (show _ →L[R] _ from f.hom.hom) x), ?_⟩
    have h := congrArg (fun a ↦ (show _ →L[R] _ from a) x) (f.hom.comm g)
    exact congrArg (fun y ↦ y - (show _ →L[R] _ from f.hom.hom) x) h.symm
  · exact (Submodule.isClosed_topologicalClosure _).preimage
      (show _ →L[R] _ from f.hom.hom).continuous

/-- Ordinary G-coinvariants, independently defined on all compact G-modules.
The target here forgets topology; the carrier is the actual closed quotient. -/
def coinvariants : NoncommCompactRepresentation.Cat R G ⥤ ModuleCat.{u} R where
  obj M := ModuleCat.of R (M.obj.V.toModule ⧸ NoncommCompactTensor.relations R G M)
  map {M N} f := ModuleCat.ofHom
    ((NoncommCompactTensor.relations R G M).mapQ (NoncommCompactTensor.relations R G N)
      (show _ →L[R] _ from f.hom.hom).toLinearMap (map_relations R G f))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro y
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro y
    rfl

instance coinvariants_additive : (coinvariants R G).Additive where
  map_add := by
    intros M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Submodule.Quotient.induction_on _ x ?_
    intro y
    rfl

variable (Q : Type u) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)

/-- The relative functor forgets to ordinary coinvariants AFTER actual restriction.
The components are identities on the same closed quotient, for arbitrary φ. -/
def factorization :
    NoncommResidualCoinvariants.restriction R G Γ φ ⋙ coinvariants R G ≅
      NoncommResidualCoinvariants.functor R G Γ Q φ ψ hexact hsurj ⋙ underlying R Q :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

/-- The Q-action on the underlying residual chain is the original action in
every degree, not a separately supplied action on a G-resolution. -/
def underlyingChainAction (K : ChainComplex (NoncommCompactRepresentation.Cat R Q) ℕ) :
    Action (ChainComplex (ModuleCat.{u} R) ℕ) Q where
  V := ((underlying R Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  ρ :=
    { toFun := fun q ↦
        { f := fun i ↦ (NoncommCompactModule.forget R).map ((K.X i).obj.ρ q)
          comm' := fun i j _ ↦ by
            change (NoncommCompactModule.forget R).map ((K.X i).obj.ρ q) ≫
                (NoncommCompactModule.forget R).map (K.d i j).hom.hom =
              (NoncommCompactModule.forget R).map (K.d i j).hom.hom ≫
                (NoncommCompactModule.forget R).map ((K.X j).obj.ρ q)
            rw [← Functor.map_comp, (K.d i j).hom.comm, Functor.map_comp] }
      map_one' := by
        apply HomologicalComplex.Hom.ext
        funext i
        change (NoncommCompactModule.forget R).map ((K.X i).obj.ρ 1) = 𝟙 _
        rw [map_one, End.one_def]
        exact (NoncommCompactModule.forget R).map_id _
      map_mul' := fun q q' ↦ by
        apply HomologicalComplex.Hom.ext
        funext i
        change (NoncommCompactModule.forget R).map ((K.X i).obj.ρ (q * q')) =
          (NoncommCompactModule.forget R).map ((K.X i).obj.ρ q') ≫
            (NoncommCompactModule.forget R).map ((K.X i).obj.ρ q)
        rw [map_mul, End.mul_def, Functor.map_comp] }

end Underived

section Derived
variable (R G Γ : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable (φ : G →ₜ* Γ)

-- Exactness is supplied as a property of the actual restriction functor.
-- Keeping these hypotheses explicit avoids using an admitted exactness
-- certificate to choose the recursive projective lifts.
variable [PreservesFiniteLimits (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
variable [PreservesFiniteColimits (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]

variable {M : NoncommCompactRepresentation.Cat Rᵐᵒᵖ Γ} (P : ProjectiveResolution M)
variable (J : ProjectiveResolution ((NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ).obj M))

variable (Q : Type u) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)

/-- The restricted ordinary chain is the underlying relative chain, via the
identity on each actual closed quotient. Exactness and acyclicity are not needed. -/
def residualChainIso :
    ((coinvariants Rᵐᵒᵖ G).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (Mapped.complex (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ) P) ≅
    ((underlying Rᵐᵒᵖ Q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (((NoncommResidualCoinvariants.functor Rᵐᵒᵖ G Γ Q φ ψ hexact hsurj).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj P.complex) :=
  (Functor.mapHomologicalComplexCompIso
    (factorization Rᵐᵒᵖ G Γ φ Q ψ hexact hsurj) (ComplexShape.down ℕ)).app P.complex ≪≫
  ((Functor.mapHomologicalComplexCompIso (Iso.refl
    (NoncommResidualCoinvariants.functor Rᵐᵒᵖ G Γ Q φ ψ hexact hsurj ⋙ underlying Rᵐᵒᵖ Q))
      (ComplexShape.down ℕ)).app P.complex).symm

/-- The independent G-resolution maps to the restricted arithmetic resolution. -/
abbrev comparison := Mapped.comparison
  (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ) P J

/-- Actual coinvariant chain comparison, with no acyclicity needed to define it. -/
def coinvariantComparison := ((coinvariants Rᵐᵒᵖ G).mapHomologicalComplex
  (ComplexShape.down ℕ)).map (comparison R G Γ φ P J)

/-- Augmentation of the restricted coinvariant chain, before homology. -/
def coinvariantAugmentation :=
  ((coinvariants Rᵐᵒᵖ G).mapHomologicalComplex (ComplexShape.down ℕ)).map
    (Mapped.augmentation (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ) P)

/-- The specified lift still covers the actual augmentation after coinvariants. -/
theorem coinvariantComparison_augmentation :
    coinvariantComparison R G Γ φ P J ≫ coinvariantAugmentation R G Γ φ P =
      ((coinvariants Rᵐᵒᵖ G).mapHomologicalComplex (ComplexShape.down ℕ)).map J.π := by
  rw [coinvariantComparison, coinvariantAugmentation, ← Functor.map_comp,
    Mapped.comparison_comp_augmentation]

/-- The residual chain's augmentation, identified by the identity on closed
quotients. Its target is the same mapped single complex as above. -/
def residualAugmentation :=
  (residualChainIso R G Γ φ P Q ψ hexact hsurj).inv ≫
    coinvariantAugmentation R G Γ φ P

/-- Full augmentation compatibility of the bridge to the residual model. -/
theorem residualComparison_augmentation :
    (coinvariantComparison R G Γ φ P J ≫
      (residualChainIso R G Γ φ P Q ψ hexact hsurj).hom) ≫
      residualAugmentation R G Γ φ P Q ψ hexact hsurj =
    ((coinvariants Rᵐᵒᵖ G).mapHomologicalComplex (ComplexShape.down ℕ)).map J.π := by
  simp only [residualAugmentation, Category.assoc, Iso.hom_inv_id_assoc]
  exact coinvariantComparison_augmentation R G Γ φ P J

/-- A sufficient extra condition to compute usual G-derived coinvariants.
It is a property of the restricted TERMS of this Γ-resolution. -/
def RestrictedAcyclic : Prop := ∀ (i n : ℕ), IsZero
  (((coinvariants Rᵐᵒᵖ G).leftDerived (n + 1)).obj
    ((NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ).obj (P.complex.X i)))

omit [CompactSpace Γ]
  [PreservesFiniteLimits (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)]
  [PreservesFiniteColimits (NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ)] in
/-- A stronger, often useful criterion implies the precise acyclicity condition.
No global injectivity assumption on φ is added to the underived interface. -/
theorem restrictedAcyclic_of_projective
    (h : ∀ i, Projective ((NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ).obj
      (P.complex.X i))) : RestrictedAcyclic R G Γ φ P := by
  intro i n
  letI := h i
  exact Functor.isZero_leftDerived_obj_projective_succ _ n _

/-- A bounded-below resolution by coinvariants-acyclic terms computes the
ordinary G-derived functor. The forward map is the displayed recursive lift. -/
theorem coinvariantComparison_quasiIso (h : RestrictedAcyclic R G Γ φ P) :
    QuasiIso (coinvariantComparison R G Γ φ P J) := by sorry

/-- Compare usual G-derived homology with the actual restricted Γ-model. -/
def ordinaryComparison (n : ℕ) :=
  (J.isoLeftDerivedObj (coinvariants Rᵐᵒᵖ G) n).hom ≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).map
      (coinvariantComparison R G Γ φ P J)

/-- Invertibility is conditional on the explicit termwise G-acyclicity. -/
theorem ordinaryComparison_isIso (h : RestrictedAcyclic R G Γ φ P) (n : ℕ) :
    IsIso (ordinaryComparison R G Γ φ P J n) := by
  letI := coinvariantComparison_quasiIso R G Γ φ P J h
  haveI : IsIso ((HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).map
      (coinvariantComparison R G Γ φ P J)) := by
    change IsIso (HomologicalComplex.homologyMap (coinvariantComparison R G Γ φ P J) n)
    infer_instance
  unfold ordinaryComparison
  infer_instance

/-- D1: invert only the specified augmentation-compatible comparison. -/
def ordinaryIso (h : RestrictedAcyclic R G Γ φ P) (n : ℕ) :=
  @asIso _ _ _ _ (ordinaryComparison R G Γ φ P J n)
    (ordinaryComparison_isIso R G Γ φ P J h n)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality on homology for ANY arithmetic resolution map covering f.
Chain lifts themselves need only be natural up to homotopy. -/
theorem ordinaryComparison_naturality
    {N : NoncommCompactRepresentation.Cat Rᵐᵒᵖ Γ} (P' : ProjectiveResolution N)
    (J' : ProjectiveResolution ((NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ).obj N))
    (f : M ⟶ N) (a : P.complex ⟶ P'.complex)
    (ha : a.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ f) (n : ℕ) :
    ((coinvariants Rᵐᵒᵖ G).leftDerived n).map
        ((NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ).map f) ≫
      ordinaryComparison R G Γ φ P' J' n =
    ordinaryComparison R G Γ φ P J n ≫
      (HomologicalComplex.homologyFunctor _ (ComplexShape.down ℕ) n).map
        (((coinvariants Rᵐᵒᵖ G).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (((NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ).mapHomologicalComplex
            (ComplexShape.down ℕ)).map a)) := by
  let F := NoncommResidualCoinvariants.restriction Rᵐᵒᵖ G Γ φ
  let T := coinvariants Rᵐᵒᵖ G
  let b := ProjectiveResolution.lift (F.map f) J J'
  have hb : b.f 0 ≫ J'.π.f 0 = J.π.f 0 ≫ F.map f :=
    ProjectiveResolution.lift_commutes_zero _ _ _
  have haug :
      (b ≫ comparison R G Γ φ P' J').f 0 ≫ F.map (P'.π.f 0) =
      (comparison R G Γ φ P J ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map a).f 0 ≫ F.map (P'.π.f 0) := by
    change b.f 0 ≫ (comparison R G Γ φ P' J').f 0 ≫ F.map (P'.π.f 0) =
      (comparison R G Γ φ P J).f 0 ≫ F.map (a.f 0) ≫ F.map (P'.π.f 0)
    rw [Mapped.comparison_augmentation, ← F.map_comp, ha, F.map_comp,
      ← Category.assoc, Mapped.comparison_augmentation, hb]
  have heq := (T.mapHomotopy (Mapped.liftHomotopy F P' J _ _ haug)).homologyMap_eq n
  unfold ordinaryComparison coinvariantComparison
  rw [← Category.assoc,
    ProjectiveResolution.isoLeftDerivedObj_hom_naturality (F.map f) J J' b hb T n,
    Category.assoc]
  simp only [Functor.comp_map, Category.assoc]
  apply congrArg (fun k ↦ (J.isoLeftDerivedObj T n).hom ≫ k)
  simpa only [Functor.map_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyFunctor] using heq


end Derived
end NoncommRestrictionComparison
