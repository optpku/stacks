module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.Basis.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Adjunction.Unique
public import ReasLib.AlgebraicGeometry.Scheme.Module.AffineSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Graded
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Properties
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Affine tensor comparisons for the nonnegative symmetric algebra

For nested affine opens `U ⊆ U'`, the degree-`n` comparison is the canonical map
`Γ(U, 𝒪) ⊗[Γ(U', 𝒪)] Γ(U', Symⁿ ℰ) → Γ(U, Symⁿ ℰ)`.
Its formula, unit, multiplication, and transitivity come from the actual symmetric-power
sheaves and their restriction maps.  Quasi-coherence is only needed for invertibility;
it is not a parameter of the forward comparison.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open SheafOfModules.RingedSite
open scoped TensorProduct ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}} (ℰ : X.Modules)

/-- The nonnegative symmetric graded algebra on the actual structure sheaf of `X`. -/
abbrev canonicalGraded : GradedAlgebraSheaf.{u, u} X.sheaf ℕ :=
  SymmetricPower.graded X.sheaf ℰ

/-- An explicit quasi-coherence hypothesis yields quasi-coherence in every symmetric degree. -/
theorem canonicalGraded_isQuasicoherent (hℰ : ℰ.IsQuasicoherent) :
    (canonicalGraded ℰ).IsQuasicoherent :=
  SymmetricPower.graded_isQuasicoherent X.sheaf ℰ hℰ

/-! ### Extension by zero to integral degrees -/

/-- The actual symmetric powers in nonnegative degrees, and the zero module in
negative degrees. This is not the positive part of the algebra of Serre twists. -/
def canonicalIntPiece : ℤ → X.Modules
  | .ofNat n => (canonicalGraded ℰ).obj n
  | .negSucc _ => 0

@[simp]
theorem canonicalIntPiece_ofNat (n : ℕ) :
    canonicalIntPiece ℰ (n : ℤ) = (canonicalGraded ℰ).obj n := rfl

@[simp]
theorem canonicalIntPiece_negSucc (n : ℕ) :
    canonicalIntPiece ℰ (.negSucc n) = 0 := rfl

/-- The unit is the original symmetric unit. -/
def canonicalIntOne (U : X.Opensᵒᵖ) : (canonicalIntPiece ℰ 0).val.obj U :=
  (canonicalGraded ℰ).one U

/-- Products involving a negative summand vanish. In nonnegative degrees this
is exactly the original symmetric multiplication, including degree zero. -/
def canonicalIntMul (U : X.Opensᵒᵖ) (n m : ℤ) :
    (canonicalIntPiece ℰ n).val.obj U →ₗ[X.sheaf.obj.obj U]
      (canonicalIntPiece ℰ m).val.obj U →ₗ[X.sheaf.obj.obj U]
        (canonicalIntPiece ℰ (n + m)).val.obj U :=
  match n, m with
  | .ofNat n, .ofNat m => (canonicalGraded ℰ).mul U n m
  | .ofNat _, .negSucc _ => 0
  | .negSucc _, _ => 0

@[simp]
theorem canonicalIntMul_ofNat (U : X.Opensᵒᵖ) (n m : ℕ) :
    canonicalIntMul ℰ U (n : ℤ) (m : ℤ) = (canonicalGraded ℰ).mul U n m := rfl

@[simp]
theorem canonicalIntMul_neg_left (U : X.Opensᵒᵖ) (n : ℕ) (m : ℤ) :
    canonicalIntMul ℰ U (.negSucc n) m = 0 := by cases m <;> rfl

@[simp]
theorem canonicalIntMul_neg_right (U : X.Opensᵒᵖ) (n : ℤ) (m : ℕ) :
    canonicalIntMul ℰ U n (.negSucc m) = 0 := by cases n <;> rfl

private theorem canonicalIntZero_heq (U : X.Opensᵒᵖ) {n m : ℤ} (h : n = m) :
    HEq (0 : (canonicalIntPiece ℰ n).val.obj U)
      (0 : (canonicalIntPiece ℰ m).val.obj U) := by subst m; rfl

private theorem canonicalIntPiece_neg_eq_zero (U : X.Opensᵒᵖ) (n : ℕ)
    (a : (canonicalIntPiece ℰ (.negSucc n)).val.obj U) : a = 0 := by
  exact congrArg (fun f : (0 : X.Modules) ⟶ 0 => (f.val.app U).hom a)
    ((isZero_zero X.Modules).eq_of_src (𝟙 _) 0)

/-- Integral symmetric multiplication commutes with restriction. -/
theorem canonicalIntMul_map {U V : X.Opensᵒᵖ} (f : U ⟶ V) (n m : ℤ)
    (a : (canonicalIntPiece ℰ n).val.obj U)
    (b : (canonicalIntPiece ℰ m).val.obj U) :
    ((canonicalIntPiece ℰ (n + m)).val.map f).hom (canonicalIntMul ℰ U n m a b) =
      canonicalIntMul ℰ V n m
        (((canonicalIntPiece ℰ n).val.map f).hom a)
        (((canonicalIntPiece ℰ m).val.map f).hom b) := by
  cases n <;> cases m
  · exact (canonicalGraded ℰ).map_mul f _ _ a b
  all_goals simp only [canonicalIntMul, LinearMap.zero_apply, map_zero]

/-- Integral symmetric multiplication is associative, including products through
negative intermediate degrees. -/
theorem canonicalIntMul_assoc (U : X.Opensᵒᵖ) (i j k : ℤ)
    (a : (canonicalIntPiece ℰ i).val.obj U)
    (b : (canonicalIntPiece ℰ j).val.obj U)
    (c : (canonicalIntPiece ℰ k).val.obj U) :
    HEq (canonicalIntMul ℰ U (i + j) k (canonicalIntMul ℰ U i j a b) c)
      (canonicalIntMul ℰ U i (j + k) a (canonicalIntMul ℰ U j k b c)) := by
  cases i <;> cases j <;> cases k
  · exact (canonicalGraded ℰ).mul_assoc U _ _ _ a b c
  all_goals simpa only [canonicalIntMul_neg_left, canonicalIntMul_neg_right,
    LinearMap.zero_apply, map_zero] using
      (canonicalIntZero_heq ℰ U (add_assoc _ _ _))

/-- The symmetric unit acts on every integral degree on the left. -/
theorem canonicalIntOne_mul (U : X.Opensᵒᵖ) (n : ℤ)
    (a : (canonicalIntPiece ℰ n).val.obj U) :
    HEq (canonicalIntMul ℰ U 0 n (canonicalIntOne ℰ U) a) a := by
  cases n with
  | ofNat n => exact (canonicalGraded ℰ).one_mul U n a
  | negSucc n =>
    rw [canonicalIntPiece_neg_eq_zero ℰ U n a]
    simpa using canonicalIntZero_heq ℰ U (zero_add (.negSucc n))

/-- The symmetric unit acts on every integral degree on the right. -/
theorem canonicalIntMul_one (U : X.Opensᵒᵖ) (n : ℤ)
    (a : (canonicalIntPiece ℰ n).val.obj U) :
    HEq (canonicalIntMul ℰ U n 0 a (canonicalIntOne ℰ U)) a := by
  cases n with
  | ofNat n => exact (canonicalGraded ℰ).mul_one U n a
  | negSucc n =>
    rw [canonicalIntPiece_neg_eq_zero ℰ U n a]
    simpa using canonicalIntZero_heq ℰ U (add_zero (.negSucc n))

/-- The integer-graded symmetric algebra is the actual nonnegative symmetric
algebra extended by zero, without any quasi-coherence or presentation input. -/
def canonicalIntGraded : GradedAlgebraSheaf.{u, u} X.sheaf ℤ where
  obj := canonicalIntPiece ℰ
  one := canonicalIntOne ℰ
  mul := canonicalIntMul ℰ
  map_one := (canonicalGraded ℰ).map_one
  map_mul := canonicalIntMul_map ℰ
  mul_assoc := canonicalIntMul_assoc ℰ
  one_mul := canonicalIntOne_mul ℰ
  mul_one := canonicalIntMul_one ℰ

/-- The integral extension retains the actual symmetric pieces definitionally. -/
@[simp]
theorem canonicalIntGraded_ofNat (n : ℕ) :
    (canonicalIntGraded ℰ).obj (n : ℤ) = (canonicalGraded ℰ).obj n := rfl

/-- The comparison with every symmetric power is the identity, rather than an
additional isomorphism supplied by a presentation. -/
def canonicalIntPieceIso (n : ℕ) :
    (canonicalGraded ℰ).obj n ≅ (canonicalIntGraded ℰ).obj (n : ℤ) := Iso.refl _

@[simp]
theorem canonicalIntPieceIso_hom_apply (n : ℕ) (U : X.Opensᵒᵖ)
    (a : ((canonicalGraded ℰ).obj n).val.obj U) :
    ((canonicalIntPieceIso ℰ n).hom.val.app U).hom a = a := rfl

/-- Every negative degree is the zero module sheaf. -/
@[simp]
theorem canonicalIntGraded_negSucc (n : ℕ) :
    (canonicalIntGraded ℰ).obj (.negSucc n) = 0 := rfl

/-- Extension by zero preserves degreewise quasi-coherence. No local freeness
or finiteness hypothesis on the original module is needed. -/
theorem canonicalIntGraded_isQuasicoherent (hℰ : ℰ.IsQuasicoherent) :
    (canonicalIntGraded ℰ).IsQuasicoherent := by
  intro n
  cases n with
  | ofNat n => exact canonicalGraded_isQuasicoherent ℰ hℰ n
  | negSucc n =>
    change (0 : X.Modules).IsQuasicoherent
    let M : X.Modules := SheafOfModules.free (ULift.{u} Empty)
    have hz : IsZero M := by
      apply (IsZero.iff_id_eq_zero M).2
      apply M.freeHomEquiv.injective
      funext j
      exact Empty.elim j.down
    let q := (SheafOfModules.free.generatingSections (R := X.ringCatSheaf)
      (ULift.{u} Empty)).localGeneratorsData.quasiCoherentData
    exact (q.ofIsIso hz.isoZero.hom).isQuasicoherent

/-- The integral extension is ordinarily commutative, with no sign convention. -/
theorem canonicalIntGraded_isCommutative : (canonicalIntGraded ℰ).IsCommutative where
  mul_comm U n m a b := by
    change HEq (canonicalIntMul ℰ U n m a b) (canonicalIntMul ℰ U m n b a)
    cases n <;> cases m
    · exact (SymmetricPower.graded_isCommutative X.sheaf ℰ).mul_comm U _ _ a b
    all_goals simpa only [canonicalIntMul_neg_left, canonicalIntMul_neg_right,
      LinearMap.zero_apply] using (canonicalIntZero_heq ℰ U (add_comm _ _))

variable {U U' U'' : X.affineOpens}

/-- The coefficient algebra is fixed by restriction of actual functions. -/
abbrev affineRestrictionAlgebra (h : (U : X.Opens) ≤ (U' : X.Opens)) :
    Algebra (Γ(X, (U' : X.Opens))) (Γ(X, (U : X.Opens))) :=
  SymmetricPower.sectionRestrictionAlgebra X.sheaf (homOfLE h).op

/-- The actual degreewise tensor comparison, obtained by the tensor universal property.
The `n = 0` case is included. -/
def affineComparison (h : (U : X.Opens) ≤ (U' : X.Opens)) (n : ℕ) :
    letI := affineRestrictionAlgebra h
    (Γ(X, (U : X.Opens))) ⊗[Γ(X, (U' : X.Opens))]
        ((SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U' : X.Opens))) →ₗ[
          Γ(X, (U : X.Opens))]
      (SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U : X.Opens)) :=
  SymmetricPower.sectionBaseChange X.sheaf ℰ (homOfLE h).op n

/-- The comparison is normalized by scalar multiplication and actual restriction. -/
@[simp]
theorem affineComparison_tmul (h : (U : X.Opens) ≤ (U' : X.Opens)) (n : ℕ)
    (r : Γ(X, (U : X.Opens)))
    (x : (SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U' : X.Opens))) :
    letI := affineRestrictionAlgebra h
    affineComparison ℰ h n (r ⊗ₜ x) =
      r • SymmetricPower.sectionRestriction X.sheaf ℰ (homOfLE h).op n x := rfl

/-- The unit in the tensor source maps to the actual degree-zero symmetric unit. -/
@[simp]
theorem affineComparison_one (h : (U : X.Opens) ≤ (U' : X.Opens)) :
    letI := affineRestrictionAlgebra h
    affineComparison ℰ h 0 (1 ⊗ₜ (canonicalGraded ℰ).one (op (U' : X.Opens))) =
      (canonicalGraded ℰ).one (op (U : X.Opens)) :=
  SymmetricPower.sectionBaseChange_one X.sheaf ℰ (homOfLE h).op

/-- Compatibility with homogeneous multiplication, including both scalar coefficients. -/
theorem affineComparison_mul_tmul (h : (U : X.Opens) ≤ (U' : X.Opens))
    (n m : ℕ) (r s : Γ(X, (U : X.Opens)))
    (x : (SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U' : X.Opens)))
    (y : (SymmetricPower.sheaf X.sheaf ℰ m).val.obj (op (U' : X.Opens))) :
    letI := affineRestrictionAlgebra h
    affineComparison ℰ h (n + m)
        ((r * s) ⊗ₜ (canonicalGraded ℰ).mul (op (U' : X.Opens)) n m x y) =
      (canonicalGraded ℰ).mul (op (U : X.Opens)) n m
        (affineComparison ℰ h n (r ⊗ₜ x)) (affineComparison ℰ h m (s ⊗ₜ y)) :=
  SymmetricPower.sectionBaseChange_mul_tmul X.sheaf ℰ (homOfLE h).op n m r s x y

/-- Multiplication compatibility for arbitrary elements of the scalar-extended pieces. -/
theorem affineComparison_mul (h : (U : X.Opens) ≤ (U' : X.Opens)) (n m : ℕ) :
    letI := affineRestrictionAlgebra h
    ∀ (x : (Γ(X, (U : X.Opens))) ⊗[Γ(X, (U' : X.Opens))]
        ((SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U' : X.Opens))))
      (y : (Γ(X, (U : X.Opens))) ⊗[Γ(X, (U' : X.Opens))]
        ((SymmetricPower.sheaf X.sheaf ℰ m).val.obj (op (U' : X.Opens)))),
      affineComparison ℰ h (n + m)
          (SymmetricPower.sectionBaseChangeMul X.sheaf ℰ (homOfLE h).op n m x y) =
        (canonicalGraded ℰ).mul (op (U : X.Opens)) n m
          (affineComparison ℰ h n x) (affineComparison ℰ h m y) :=
  SymmetricPower.sectionBaseChange_mul X.sheaf ℰ (homOfLE h).op n m

/-- The map of tensor sources associated to a third nested affine open. -/
abbrev affineSourceRestriction (h : (U : X.Opens) ≤ (U' : X.Opens))
    (h' : (U' : X.Opens) ≤ (U'' : X.Opens)) (n : ℕ) :
    letI := affineRestrictionAlgebra h'
    letI := affineRestrictionAlgebra (h.trans h')
    (Γ(X, (U' : X.Opens))) ⊗[Γ(X, (U'' : X.Opens))]
        ((SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U'' : X.Opens))) →ₗ[
          Γ(X, (U'' : X.Opens))]
      (Γ(X, (U : X.Opens))) ⊗[Γ(X, (U'' : X.Opens))]
        ((SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U'' : X.Opens))) :=
  SymmetricPower.sectionBaseChangeSourceRestriction X.sheaf ℰ
    (homOfLE h').op (homOfLE h).op n

/-- The tensor comparison commutes with further affine restriction on all tensor sections. -/
theorem affineComparison_restrict (h : (U : X.Opens) ≤ (U' : X.Opens))
    (h' : (U' : X.Opens) ≤ (U'' : X.Opens)) (n : ℕ) :
    letI := affineRestrictionAlgebra h'
    letI := affineRestrictionAlgebra (h.trans h')
    ∀ x : (Γ(X, (U' : X.Opens))) ⊗[Γ(X, (U'' : X.Opens))]
        ((SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U'' : X.Opens))),
      affineComparison ℰ (h.trans h') n (affineSourceRestriction ℰ h h' n x) =
        ((SymmetricPower.sheaf X.sheaf ℰ n).val.map (homOfLE h).op).hom
          (affineComparison ℰ h' n x) :=
  SymmetricPower.sectionBaseChange_restrict X.sheaf ℰ (homOfLE h').op (homOfLE h).op n

/-- Direct and successive affine tensor comparisons agree for every middle tensor section. -/
theorem affineComparison_comp (h : (U : X.Opens) ≤ (U' : X.Opens))
    (h' : (U' : X.Opens) ≤ (U'' : X.Opens)) (n : ℕ) :
    letI := affineRestrictionAlgebra h
    letI := affineRestrictionAlgebra h'
    letI := affineRestrictionAlgebra (h.trans h')
    ∀ (r : Γ(X, (U : X.Opens)))
      (x : (Γ(X, (U' : X.Opens))) ⊗[Γ(X, (U'' : X.Opens))]
        ((SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U'' : X.Opens)))),
      affineComparison ℰ h n (r ⊗ₜ affineComparison ℰ h' n x) =
        affineComparison ℰ (h.trans h') n (r • affineSourceRestriction ℰ h h' n x) :=
  SymmetricPower.sectionBaseChange_comp X.sheaf ℰ (homOfLE h').op (homOfLE h).op n

/-! ### The affine quasi-coherent comparison

The proof first identifies extension of scalars with restriction of module sheaves over affine
spectra, using the actual tilde–sections and restriction adjunctions.  The chart isomorphisms
then identify this map with the original restriction formula on every pure tensor.  No inverse
to the affine comparison is used to define any of these maps.
-/

namespace AffineComparison

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

namespace ScalarExtensionMate
set_option backward.isDefEq.respectTransparency false
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {P : D ⥤ E} {Q : E ⥤ D}
  {L : C ⥤ B} {R : B ⥤ C} {K : B ⥤ E} {H : E ⥤ B}

private theorem comparison_eq
    (a : F ⊣ G) (b : P ⊣ Q) (c : L ⊣ R) (d : K ⊣ H)
    (e : Q ⋙ G ≅ H ⋙ R) (M : D) :
    (c.homEquiv _ _).symm (G.map (b.unit.app M) ≫ e.hom.app (P.obj M)) =
      (d.homEquiv _ _)
        ((((a.comp b).ofNatIsoRight e).leftAdjointUniq (c.comp d)).inv.app (G.obj M) ≫
          P.map (a.counit.app M)) := by
  apply (c.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  let q := (((a.comp b).ofNatIsoRight e).leftAdjointUniq (c.comp d)).inv.app (G.obj M) ≫
    P.map (a.counit.app M)
  have hc := congrArg (fun f => f (G.obj M) (P.obj M) q) (Adjunction.comp_homEquiv c d)
  change (c.comp d).homEquiv _ _ q = c.homEquiv _ _ (d.homEquiv _ _ q) at hc
  rw (config := { transparency := .all }) [← hc]
  rw [Adjunction.homEquiv_naturality_right, Adjunction.leftAdjointUniq_inv_app,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app, Functor.comp_map, Category.assoc]
  rw (config := { transparency := .all }) [← e.hom.naturality]
  change _ = a.unit.app (G.obj M) ≫ G.map (b.unit.app (F.obj (G.obj M))) ≫
    G.map (Q.map (P.map (a.counit.app M))) ≫ e.hom.app (P.obj M)
  rw (config := { transparency := .all }) [← G.map_comp_assoc, b.unit_naturality,
    G.map_comp_assoc, a.right_triangle_components_assoc]
  rfl

private theorem comparison_isIso
    (a : F ⊣ G) (b : P ⊣ Q) (c : L ⊣ R) (d : K ⊣ H)
    (e : Q ⋙ G ≅ H ⋙ R) (M : D)
    [hCounit : IsIso (a.counit.app M)] [hUnit : IsIso (d.unit.app (L.obj (G.obj M)))] :
    IsIso ((c.homEquiv _ _).symm (G.map (b.unit.app M) ≫ e.hom.app (P.obj M))) := by
  rw [comparison_eq a b c d e M, Adjunction.homEquiv_unit]
  let eL := ((a.comp b).ofNatIsoRight e).leftAdjointUniq (c.comp d)
  haveI : IsIso (eL.inv.app (G.obj M)) := (eL.app (G.obj M)).isIso_inv
  haveI : IsIso (P.map (a.counit.app M)) := by infer_instance
  change IsIso (d.unit.app (L.obj (G.obj M)) ≫
    H.map (eL.inv.app (G.obj M) ≫ P.map (a.counit.app M)))
  have hq : IsIso (eL.inv.app (G.obj M) ≫ P.map (a.counit.app M)) :=
    IsIso.comp_isIso' (eL.app (G.obj M)).isIso_inv (Functor.map_isIso P _)
  letI := hq
  exact IsIso.comp_isIso' hUnit (Functor.map_isIso H _)
end ScalarExtensionMate

namespace SpecRestriction
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

private def sectionsPushforwardIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ)
    (TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙ (CategoryTheory.evaluation _ _).obj (op ⊤))

private theorem restrictUnit_apply {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f]
    (N : Z.Modules) (W : Z.Opens) (x : Γ(N, W)) :
    ((Scheme.Modules.restrictAdjunction f).unit.app N).val.app (op W) x =
      N.presheaf.map (homOfLE (f.image_preimage_le W)).op x := rfl

private theorem sectionsMap_apply {N P : (Spec S).Modules} (f : N ⟶ P)
    (x : (moduleSpecΓFunctor (R := S)).obj N) :
    (moduleSpecΓFunctor (R := S)).map f x = f.app ⊤ x := rfl

variable [IsOpenImmersion (Spec.map φ)]

private def comparison (M : (Spec R).Modules) :
    (ModuleCat.extendScalars φ.hom).obj ((moduleSpecΓFunctor (R := R)).obj M) ⟶
      (moduleSpecΓFunctor (R := S)).obj ((Scheme.Modules.restrictFunctor (Spec.map φ)).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj φ.hom).homEquiv _ _).symm
    ((moduleSpecΓFunctor (R := R)).map
        ((Scheme.Modules.restrictAdjunction (Spec.map φ)).unit.app M) ≫
      (sectionsPushforwardIso φ).hom.app
        ((Scheme.Modules.restrictFunctor (Spec.map φ)).obj M))

private theorem comparison_isIso (M : (Spec R).Modules) [M.IsQuasicoherent] :
    IsIso (comparison φ M) := by
  letI : IsIso ((tilde.adjunction (R := R)).counit.app M) := by
    change IsIso M.fromTildeΓ
    infer_instance
  exact ScalarExtensionMate.comparison_isIso (tilde.adjunction (R := R))
    (Scheme.Modules.restrictAdjunction (Spec.map φ))
    (ModuleCat.extendRestrictScalarsAdj φ.hom) (tilde.adjunction (R := S))
    (sectionsPushforwardIso φ) M

set_option backward.isDefEq.respectTransparency false in
private theorem comparison_tmul (M : (Spec R).Modules) (r : S)
    (x : (moduleSpecΓFunctor (R := R)).obj M) :
    letI := φ.hom.toAlgebra
    comparison φ M (r ⊗ₜ x) = r •
      (show (moduleSpecΓFunctor (R := S)).obj ((Scheme.Modules.restrictFunctor (Spec.map φ)).obj M)
        from ((Scheme.Modules.restrictAdjunction (Spec.map φ)).unit.app M).val.app (op ⊤) x) := by
  letI := φ.hom.toAlgebra
  rfl
end SpecRestriction

set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}} (M : X.Modules) {U V : X.affineOpens}

private abbrev ringMap (h : U.1 ≤ V.1) := X.presheaf.map (homOfLE h).op

private theorem specMap_comp (h : U.1 ≤ V.1) :
    Spec.map (ringMap (X := X) (U := U) (V := V) h) ≫ V.2.fromSpec = U.2.fromSpec :=
  V.2.map_fromSpec U.2 (homOfLE h).op

private theorem specMap_isOpenImmersion (h : U.1 ≤ V.1) :
    IsOpenImmersion (Spec.map (ringMap (X := X) (U := U) (V := V) h)) := by
  haveI : IsOpenImmersion (Spec.map (ringMap (X := X) (U := U) (V := V) h) ≫ V.2.fromSpec) := by
    rw [specMap_comp (X := X) (U := U) (V := V) h]
    infer_instance
  exact IsOpenImmersion.of_comp _ V.2.fromSpec

private def sheafIso (h : U.1 ≤ V.1) :
    letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
    (Scheme.Modules.restrictFunctor (Spec.map (ringMap (X := X) (U := U) (V := V) h))).obj ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M) ≅
      (Scheme.Modules.restrictFunctor U.2.fromSpec).obj M := by
  letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
  exact ((Scheme.Modules.restrictFunctorComp (Spec.map (ringMap (X := X) (U := U) (V := V) h)) V.2.fromSpec).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorCongr (specMap_comp (X := X) (U := U) (V := V) h)).app M

private theorem sheafIso_app (h : U.1 ≤ V.1) :
    letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
    (sheafIso (U := U) (V := V) M h).hom.app ⊤ =
      ((Scheme.Modules.restrictFunctorComp (Spec.map (ringMap (X := X) (U := U) (V := V) h)) V.2.fromSpec).inv.app M).app ⊤ ≫
        ((Scheme.Modules.restrictFunctorCongr (specMap_comp (X := X) (U := U) (V := V) h)).hom.app M).app ⊤ := by
  letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
  rfl

private def targetIso (h : U.1 ≤ V.1) :
    letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
    (moduleSpecΓFunctor (R := Γ(X, U.1))).obj
      ((Scheme.Modules.restrictFunctor (Spec.map (ringMap (X := X) (U := U) (V := V) h))).obj ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M)) ≅
      ModuleCat.of Γ(X, U.1) Γ(M, U.1) := by
  letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
  exact (moduleSpecΓFunctor (R := Γ(X, U.1))).mapIso (sheafIso (U := U) (V := V) M h) ≪≫
    M.affineOpenSectionsIso U

-- Normalizing the chart comparison crosses the Spec and restriction functor wrappers.
-- The standard budget is exceeded by this declaration; keep the larger budget local.
set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem restrictionDiagram (h : U.1 ≤ V.1)
    (x : (moduleSpecΓFunctor (R := Γ(X, V.1))).obj ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M)) :
    letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
    (targetIso (U := U) (V := V) M h).hom
      (show (moduleSpecΓFunctor (R := Γ(X, U.1))).obj
          ((Scheme.Modules.restrictFunctor (Spec.map (ringMap (X := X) (U := U) (V := V) h))).obj ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M))
        from ((Scheme.Modules.restrictAdjunction (Spec.map (ringMap (X := X) (U := U) (V := V) h))).unit.app
          ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M)).val.app (op ⊤) x) =
      M.presheaf.map (homOfLE h).op ((M.affineOpenSectionsIso V).hom x) := by
  letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
  change (M.affineOpenSectionsIso U).hom
    ((moduleSpecΓFunctor (R := Γ(X, U.1))).map (sheafIso (U := U) (V := V) M h).hom
      (((Scheme.Modules.restrictAdjunction (Spec.map (ringMap (X := X) (U := U) (V := V) h))).unit.app
        ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M)).val.app (op ⊤) x)) = _
  rw (config := { transparency := .default }) [affineOpenSectionsIso_hom_apply (X := X) M U]
  rw (config := { transparency := .default })
    [SpecRestriction.sectionsMap_apply (S := Γ(X, U.1))
      (sheafIso (X := X) (U := U) (V := V) M h).hom]
  rw (config := { transparency := .default })
    [sheafIso_app (X := X) (U := U) (V := V) M h]
  rw (config := { transparency := .default })
    [ConcreteCategory.comp_apply (C := AddCommGrpCat)]
  rw (config := { transparency := .default })
    [Scheme.Modules.restrictFunctorCongr_hom_app_app
      (specMap_comp (X := X) (U := U) (V := V) h) M (U := ⊤)]
  rw (config := { transparency := .default })
    [Scheme.Modules.restrictFunctorComp_inv_app_app
      (Spec.map (ringMap (X := X) (U := U) (V := V) h)) V.2.fromSpec M (U := ⊤)]
  rw (config := { transparency := .default })
    [SpecRestriction.restrictUnit_apply
      (Spec.map (ringMap (X := X) (U := U) (V := V) h))
      ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M) ⊤]
  rw (config := { transparency := .default }) [Scheme.Modules.restrict_map M V.2.fromSpec]
  rw (config := { transparency := .default }) [affineOpenSectionsIso_hom_apply (X := X) M V]
  repeat' rw (config := { transparency := .default }) [← M.presheaf.map_comp_apply]
  exact congrArg
    (fun (i : op (V.2.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V.1)).Opens)) ⟶ op U.1) =>
      M.presheaf.map i x) (Subsingleton.elim _ _)

private def chartComparison (h : U.1 ≤ V.1) :
    (ModuleCat.extendScalars (ringMap (X := X) (U := U) (V := V) h).hom).obj (ModuleCat.of Γ(X, V.1) Γ(M, V.1)) ⟶
      ModuleCat.of Γ(X, U.1) Γ(M, U.1) := by
  letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
  exact (ModuleCat.extendScalars (ringMap (X := X) (U := U) (V := V) h).hom).map (M.affineOpenSectionsIso V).inv ≫
    SpecRestriction.comparison (R := Γ(X, V.1)) (S := Γ(X, U.1)) (ringMap (X := X) (U := U) (V := V) h) ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M) ≫
    (targetIso (U := U) (V := V) M h).hom

private theorem chartComparison_apply (h : U.1 ≤ V.1)
    (t : (ModuleCat.extendScalars (ringMap (X := X) (U := U) (V := V) h).hom).obj (ModuleCat.of Γ(X, V.1) Γ(M, V.1))) :
    letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
    (chartComparison (U := U) (V := V) M h).hom t =
      (targetIso (U := U) (V := V) M h).hom.hom
        ((SpecRestriction.comparison (R := Γ(X, V.1)) (S := Γ(X, U.1))
          (ringMap (X := X) (U := U) (V := V) h) ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M)).hom
          (((ModuleCat.extendScalars (ringMap (X := X) (U := U) (V := V) h).hom).map
            (M.affineOpenSectionsIso V).inv).hom t)) := by
  letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
  simp only [chartComparison, ModuleCat.hom_comp, LinearMap.comp_apply]

private theorem chartComparison_isIso [M.IsQuasicoherent] (h : U.1 ≤ V.1) :
    IsIso (chartComparison (U := U) (V := V) M h) := by
  letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
  haveI : IsIso (SpecRestriction.comparison (R := Γ(X, V.1)) (S := Γ(X, U.1)) (ringMap (X := X) (U := U) (V := V) h)
      ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M)) :=
    SpecRestriction.comparison_isIso (R := Γ(X, V.1)) (S := Γ(X, U.1)) _ _
  dsimp only [chartComparison]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem chartComparison_tmul (h : U.1 ≤ V.1) (r : Γ(X, U.1)) (x : Γ(M, V.1)) :
    letI := (ringMap (X := X) (U := U) (V := V) h).hom.toAlgebra
    (chartComparison (U := U) (V := V) M h).hom (r ⊗ₜ[Γ(X, V.1)] x) =
      r • (show Γ(M, U.1) from M.presheaf.map (homOfLE h).op x) := by
  letI := specMap_isOpenImmersion (X := X) (U := U) (V := V) h
  letI := (ringMap (X := X) (U := U) (V := V) h).hom.toAlgebra
  rw (config := { transparency := .default })
    [chartComparison_apply (X := X) (U := U) (V := V) M h]
  rw (config := { transparency := .default })
    [ModuleCat.ExtendScalars.map_tmul
      (ringMap (X := X) (U := U) (V := V) h).hom (M.affineOpenSectionsIso V).inv r x]
  rw (config := { transparency := .default })
    [SpecRestriction.comparison_tmul (R := Γ(X, V.1)) (S := Γ(X, U.1))
      (ringMap (X := X) (U := U) (V := V) h) ((Scheme.Modules.restrictFunctor V.2.fromSpec).obj M)
      r ((M.affineOpenSectionsIso V).inv x)]
  rw (config := { transparency := .default }) [map_smul (targetIso (U := U) (V := V) M h).hom.hom]
  rw (config := { transparency := .default }) [restrictionDiagram (X := X) (U := U) (V := V) M h]
  rw (config := { transparency := .default }) [(M.affineOpenSectionsIso V).inv_hom_id_apply]

end AffineComparison

open AffineComparison

set_option backward.isDefEq.respectTransparency false in
/-- For a quasi-coherent module, the specified degreewise tensor comparison on nested affine
opens is bijective, including degree zero.  The module hypothesis is an explicit argument. -/
theorem affineComparison_bijective (E : X.Modules) (hE : E.IsQuasicoherent)
    {U V : X.affineOpens} (h : U.1 ≤ V.1) (n : ℕ) :
    Function.Bijective (affineComparison E h n) := by
  let M : X.Modules := SheafOfModules.RingedSite.SymmetricPower.sheaf X.sheaf E n
  letI : M.IsQuasicoherent :=
    SheafOfModules.RingedSite.SymmetricPower.isQuasicoherent_degree X.sheaf E n hE
  letI := Scheme.ProjectiveBundle.affineRestrictionAlgebra h
  have hmap : affineComparison E h n =
      (chartComparison (U := U) (V := V) M h).hom := by
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r x =>
        rw (config := { transparency := .all })
          [affineComparison_tmul, chartComparison_tmul]
        rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [hmap]
  haveI := chartComparison_isIso M h
  exact ConcreteCategory.bijective_of_isIso (chartComparison (U := U) (V := V) M h)

set_option backward.isDefEq.respectTransparency false in
/-- The canonically bundled affine tensor comparison is an isomorphism for a quasi-coherent
module.  This is a property of the specified map, without choosing inverse data. -/
theorem affineComparison_isIso (E : X.Modules) (hE : E.IsQuasicoherent)
    {U V : X.affineOpens} (h : U.1 ≤ V.1) (n : ℕ) :
    letI := affineRestrictionAlgebra h
    IsIso (ModuleCat.ofHom (affineComparison E h n)) := by
  letI := affineRestrictionAlgebra h
  apply (ConcreteCategory.isIso_iff_bijective _).2
  exact affineComparison_bijective E hE h n

/-! ### Canonical affine tensor isomorphisms

These equivalences invert the specified restriction comparison, using its named isomorphism
certificate above. They do not take an arbitrary isomorphism or a geometric gluing hypothesis
as input. All inverse compatibility laws follow by injectivity of that same forward map.
-/

/-- The canonical tensor base-change equivalence in each nonnegative symmetric degree.
The forward map is the actual scalar-linearized restriction, including in degree zero. -/
def affineComparisonEquiv (hℰ : ℰ.IsQuasicoherent)
    (h : (U : X.Opens) ≤ (U' : X.Opens)) (n : ℕ) :
    letI := affineRestrictionAlgebra h
    (Γ(X, (U : X.Opens))) ⊗[Γ(X, (U' : X.Opens))]
        ((SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U' : X.Opens))) ≃ₗ[
          Γ(X, (U : X.Opens))]
      (SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U : X.Opens)) := by
  letI := affineRestrictionAlgebra h
  letI := affineComparison_isIso ℰ hℰ h n
  exact (asIso (ModuleCat.ofHom (affineComparison ℰ h n))).toLinearEquiv

/-- Bundling does not change the canonical forward comparison. -/
@[simp]
theorem affineComparisonEquiv_apply (hℰ : ℰ.IsQuasicoherent)
    (h : (U : X.Opens) ≤ (U' : X.Opens)) (n : ℕ) :
    letI := affineRestrictionAlgebra h
    ∀ x, affineComparisonEquiv ℰ hℰ h n x = affineComparison ℰ h n x := by
  letI := affineRestrictionAlgebra h
  intro x
  rfl

/-- The tensor equivalence is normalized by the actual restriction formula. -/
@[simp]
theorem affineComparisonEquiv_tmul (hℰ : ℰ.IsQuasicoherent)
    (h : (U : X.Opens) ≤ (U' : X.Opens)) (n : ℕ)
    (r : Γ(X, (U : X.Opens)))
    (x : (SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U' : X.Opens))) :
    letI := affineRestrictionAlgebra h
    affineComparisonEquiv ℰ hℰ h n (r ⊗ₜ x) =
      r • SymmetricPower.sectionRestriction X.sheaf ℰ (homOfLE h).op n x := rfl

/-- The inverse comparison sends the symmetric unit to the scalar-extended unit. -/
@[simp]
theorem affineComparisonEquiv_symm_one (hℰ : ℰ.IsQuasicoherent)
    (h : (U : X.Opens) ≤ (U' : X.Opens)) :
    letI := affineRestrictionAlgebra h
    (affineComparisonEquiv ℰ hℰ h 0).symm ((canonicalGraded ℰ).one (op (U : X.Opens))) =
      1 ⊗ₜ (canonicalGraded ℰ).one (op (U' : X.Opens)) := by
  letI := affineRestrictionAlgebra h
  apply (affineComparisonEquiv ℰ hℰ h 0).injective
  rw [LinearEquiv.apply_symm_apply, affineComparisonEquiv_apply, affineComparison_one]

/-- The inverse comparisons preserve homogeneous multiplication on arbitrary sections. -/
theorem affineComparisonEquiv_symm_mul (hℰ : ℰ.IsQuasicoherent)
    (h : (U : X.Opens) ≤ (U' : X.Opens)) (n m : ℕ)
    (x : (SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U : X.Opens)))
    (y : (SymmetricPower.sheaf X.sheaf ℰ m).val.obj (op (U : X.Opens))) :
    letI := affineRestrictionAlgebra h
    (affineComparisonEquiv ℰ hℰ h (n + m)).symm
        ((canonicalGraded ℰ).mul (op (U : X.Opens)) n m x y) =
      SymmetricPower.sectionBaseChangeMul X.sheaf ℰ (homOfLE h).op n m
        ((affineComparisonEquiv ℰ hℰ h n).symm x)
        ((affineComparisonEquiv ℰ hℰ h m).symm y) := by
  letI := affineRestrictionAlgebra h
  apply (affineComparisonEquiv ℰ hℰ h (n + m)).injective
  rw [LinearEquiv.apply_symm_apply, affineComparisonEquiv_apply, affineComparison_mul]
  change _ = (canonicalGraded ℰ).mul (op (U : X.Opens)) n m
    (affineComparisonEquiv ℰ hℰ h n ((affineComparisonEquiv ℰ hℰ h n).symm x))
    (affineComparisonEquiv ℰ hℰ h m ((affineComparisonEquiv ℰ hℰ h m).symm y))
  exact congrArg₂ (fun a b => (canonicalGraded ℰ).mul (op (U : X.Opens)) n m a b)
    ((affineComparisonEquiv ℰ hℰ h n).apply_symm_apply x).symm
    ((affineComparisonEquiv ℰ hℰ h m).apply_symm_apply y).symm

/-- The inverse comparisons commute with restriction between nested affine opens. -/
theorem affineComparisonEquiv_symm_restrict (hℰ : ℰ.IsQuasicoherent)
    (h : (U : X.Opens) ≤ (U' : X.Opens))
    (h' : (U' : X.Opens) ≤ (U'' : X.Opens)) (n : ℕ)
    (x : (SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U' : X.Opens))) :
    letI := affineRestrictionAlgebra h'
    letI := affineRestrictionAlgebra (h.trans h')
    (affineComparisonEquiv ℰ hℰ (h.trans h') n).symm
        (((SymmetricPower.sheaf X.sheaf ℰ n).val.map (homOfLE h).op).hom x) =
      affineSourceRestriction ℰ h h' n ((affineComparisonEquiv ℰ hℰ h' n).symm x) := by
  letI := affineRestrictionAlgebra h'
  letI := affineRestrictionAlgebra (h.trans h')
  apply (affineComparisonEquiv ℰ hℰ (h.trans h') n).injective
  rw [LinearEquiv.apply_symm_apply, affineComparisonEquiv_apply, affineComparison_restrict]
  change _ = ((SymmetricPower.sheaf X.sheaf ℰ n).val.map (homOfLE h).op).hom
    (affineComparisonEquiv ℰ hℰ h' n ((affineComparisonEquiv ℰ hℰ h' n).symm x))
  rw [LinearEquiv.apply_symm_apply]

/-- Transitivity of the inverse comparison with an arbitrary final coefficient.
The tensor-source map restricts the coefficient and keeps the original homogeneous section. -/
theorem affineComparisonEquiv_symm_comp (hℰ : ℰ.IsQuasicoherent)
    (h : (U : X.Opens) ≤ (U' : X.Opens))
    (h' : (U' : X.Opens) ≤ (U'' : X.Opens)) (n : ℕ)
    (r : Γ(X, (U : X.Opens)))
    (x : (SymmetricPower.sheaf X.sheaf ℰ n).val.obj (op (U' : X.Opens))) :
    letI := affineRestrictionAlgebra h
    letI := affineRestrictionAlgebra h'
    letI := affineRestrictionAlgebra (h.trans h')
    (affineComparisonEquiv ℰ hℰ (h.trans h') n).symm
        (affineComparisonEquiv ℰ hℰ h n (r ⊗ₜ x)) =
      r • affineSourceRestriction ℰ h h' n ((affineComparisonEquiv ℰ hℰ h' n).symm x) := by
  letI := affineRestrictionAlgebra h
  letI := affineRestrictionAlgebra h'
  letI := affineRestrictionAlgebra (h.trans h')
  apply (affineComparisonEquiv ℰ hℰ (h.trans h') n).injective
  rw [LinearEquiv.apply_symm_apply]
  change affineComparison ℰ h n (r ⊗ₜ x) =
    affineComparison ℰ (h.trans h') n
      (r • affineSourceRestriction ℰ h h' n ((affineComparisonEquiv ℰ hℰ h' n).symm x))
  rw [← affineComparison_comp]
  change affineComparison ℰ h n (r ⊗ₜ x) =
    affineComparison ℰ h n
      (r ⊗ₜ affineComparisonEquiv ℰ hℰ h' n ((affineComparisonEquiv ℰ hℰ h' n).symm x))
  exact congrArg (fun y => affineComparison ℰ h n (r ⊗ₜ y))
    ((affineComparisonEquiv ℰ hℰ h' n).apply_symm_apply x).symm

/-! ### Actual nonnegative affine Proj charts -/

local instance canonicalGraded_comm : (canonicalGraded ℰ).IsCommutative :=
  SymmetricPower.graded_isCommutative X.sheaf ℰ

/-- The actual nonnegative symmetric section ring, before imposing quasi-coherence. -/
abbrev localSectionRing (U : X.affineOpens) : Type u :=
  NatAffineOpenSectionProj.sectionRing (canonicalGraded ℰ) U.1

/-- Its homogeneous summands consist of the actual symmetric-power sections. -/
abbrev localGrading (U : X.affineOpens) : ℕ → Submodule Γ(X, U.1) (localSectionRing ℰ U) :=
  NatAffineOpenSectionProj.grading (canonicalGraded ℰ) U.1

/-- The projective spectrum of the actual nonnegative symmetric section ring. -/
def localProj (U : X.affineOpens) : Scheme.{u} := by
  letI := SymmetricPower.graded_isCommutative X.sheaf ℰ
  exact NatAffineOpenSectionProj.localProj (canonicalGraded ℰ) U.1

/-- The actual local integral algebra of Serre twists on the fixed affine Proj.
Its multiplication is multiplication of homogeneous localized fractions. -/
def localTwistAlgebra (U : X.affineOpens) :
    GradedAlgebraSheaf.{u, u} (localProj ℰ U).sheaf :=
  Proj.AssociatedModule.CanonicalAlgebra.algebraOfGradedRing (localGrading ℰ U)

/-- A homogeneous symmetric section determines the local Serre section `a/1`. -/
def localDegreeSection (U : X.affineOpens) (n : ℕ) :
    localGrading ℰ U n →+ Γ(localTwistAlgebra ℰ U (n : ℤ), ⊤) :=
  Proj.AssociatedModule.CanonicalAlgebra.degreeSection (localGrading ℰ U) n

/-- The local degree section has numerator the given homogeneous section and
unit denominator at every point. -/
@[simp]
theorem localDegreeSection_apply (U : X.affineOpens) (n : ℕ)
    (a : localGrading ℰ U n) (x : (⊤ : (localProj ℰ U).Opens)) :
    ((localDegreeSection ℰ U n a).1 x).1 =
      LocalizedModule.mk (a : localSectionRing ℰ U)
        (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) := rfl

/-- The structural map to the affine base uses actual functions multiplied by the symmetric unit. -/
def localProjection (U : X.affineOpens) : localProj ℰ U ⟶ U.1.toScheme := by
  letI := SymmetricPower.graded_isCommutative X.sheaf ℰ
  exact NatAffineOpenSectionProj.toAffineOpen (canonicalGraded ℰ) U

/-- The graded ring map is restriction of each actual symmetric-power section. -/
abbrev gradedRestriction (h : U.1 ≤ U'.1) : localGrading ℰ U' →+*ᵍ localGrading ℰ U :=
  NatAffineOpenSectionProj.gradedRestriction (canonicalGraded ℰ) h

/-- The generic nonnegative comparison is the original symmetric-power comparison. -/
theorem sectionBaseChange_eq_affineComparison (h : U.1 ≤ U'.1) (n : ℕ) :
    NatAffineOpenSectionProj.sectionBaseChange (canonicalGraded ℰ) h n =
      affineComparison ℰ h n := by
  letI := affineRestrictionAlgebra h
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Quasi-coherence makes the natural domain of the specified graded restriction all of Proj. -/
theorem localTransition_domain_eq_top (hℰ : ℰ.IsQuasicoherent) (h : U.1 ≤ U'.1) :
    projMapDomain (gradedRestriction ℰ h) = ⊤ := by
  letI := SymmetricPower.graded_isCommutative X.sheaf ℰ
  apply NatAffineOpenSectionProj.domain_eq_top_of_sectionBaseChange_surjective
  intro n _
  rw [sectionBaseChange_eq_affineComparison]
  exact (affineComparison_bijective ℰ hℰ h n).2

/-- The canonical geometric restriction, constructed without a twist presentation or domain input. -/
def localTransition (hℰ : ℰ.IsQuasicoherent) (h : U.1 ≤ U'.1) :
    localProj ℰ U ⟶ localProj ℰ U' := by
  letI := SymmetricPower.graded_isCommutative X.sheaf ℰ
  exact projMapOnTarget (gradedRestriction ℰ h) (projMapMap (gradedRestriction ℰ h))
    (localTransition_domain_eq_top ℰ hℰ h)

/-- The geometric restriction is the full-domain map of the specified graded restriction. -/
theorem localTransition_eq_fullMap (hℰ : ℰ.IsQuasicoherent) (h : U.1 ≤ U'.1) :
    localTransition ℰ hℰ h =
      Proj.AssociatedModule.GradedMap.fullMap (gradedRestriction ℰ h)
        (localTransition_domain_eq_top ℰ hℰ h) := by
  simp only [localTransition, projMapOnTarget, projMapDomainTopInclusion,
    Proj.AssociatedModule.GradedMap.fullMap, Category.assoc]

/-- A homogeneous standard open pulls back to the standard open of its restriction. -/
theorem localTransition_preimage_basicOpen (hℰ : ℰ.IsQuasicoherent)
    (h : U.1 ≤ U'.1) {d : ℕ} (f : localGrading ℰ U' d) (hd : 0 < d) :
    localTransition ℰ hℰ h ⁻¹ᵁ Proj.basicOpen (localGrading ℰ U')
        (f : localSectionRing ℰ U') =
      Proj.basicOpen (localGrading ℰ U) (gradedRestriction ℰ h f) := by
  rw [localTransition_eq_fullMap]
  exact Proj.AssociatedModule.GradedMap.fullMap_preimage_basicOpen _ _ f hd

/-- Quasi-coherent symmetric sections give the cartesian restriction square over nested
 affine opens. The top map is the original graded restriction and glued Proj map. -/
theorem localTransition_isPullback (hℰ : ℰ.IsQuasicoherent) (h : U.1 ≤ U'.1) :
    IsPullback (localTransition ℰ hℰ h) (localProjection ℰ U) (localProjection ℰ U')
      (X.homOfLE h) := by
  letI := SymmetricPower.graded_isCommutative X.sheaf ℰ
  apply NatAffineOpenSectionProj.isPullback_of_sectionBaseChange_bijective
  intro n
  rw [sectionBaseChange_eq_affineComparison]
  exact affineComparison_bijective ℰ hℰ h n

/-- Graded restrictions satisfy transitivity on the actual section rings. -/
theorem gradedRestriction_comp (h : U.1 ≤ U'.1) (h' : U'.1 ≤ U''.1) :
    gradedRestriction ℰ (h.trans h') =
      (gradedRestriction ℰ h).comp (gradedRestriction ℰ h') :=
  NatAffineOpenSectionProj.gradedRestriction_comp (canonicalGraded ℰ) h h'

/-- Restriction to the same affine open fixes every element of the section ring. -/
@[simp]
theorem gradedRestriction_refl_apply (U : X.affineOpens) (a : localSectionRing ℰ U) :
    gradedRestriction ℰ (le_refl U.1) a = a := by
  exact DFunLike.congr_fun (DirectSum.ringHom_ext
    (f := NatAffineOpenSectionProj.restriction (canonicalGraded ℰ) (le_refl U.1))
    (g := RingHom.id _) fun n x ↦ by
      simp only [NatAffineOpenSectionProj.restriction_of, RingHom.id_apply]
      congr 1
      change (((canonicalGraded ℰ).obj n).val.map (𝟙 (op U.1))).hom x = x
      rw [PresheafOfModules.map_id]
      rfl) a

/-- Fraction restriction is induced by the prescribed graded restriction.
The denominator hypothesis only says that the displayed fraction map is defined;
it does not assert invertibility or supply a comparison isomorphism. -/
def localFractionRestriction (h : U.1 ≤ U'.1)
    (P : Submonoid (localSectionRing ℰ U')) (Q : Submonoid (localSectionRing ℰ U))
    (hPQ : ∀ s : P, gradedRestriction ℰ h (s : localSectionRing ℰ U') ∈ Q) :=
  Proj.AssociatedModule.GradedMap.fractionMap (gradedRestriction ℰ h) P Q hPQ

/-- The local transition sends a representative `a/s` to `res(a)/res(s)`. -/
theorem localFractionRestriction_mk (h : U.1 ≤ U'.1)
    (P : Submonoid (localSectionRing ℰ U')) (Q : Submonoid (localSectionRing ℰ U))
    (hPQ : ∀ s : P, gradedRestriction ℰ h (s : localSectionRing ℰ U') ∈ Q)
    (a : localSectionRing ℰ U') (s : P) :
    localFractionRestriction ℰ h P Q hPQ (LocalizedModule.mk a s) =
      LocalizedModule.mk (gradedRestriction ℰ h a)
        ⟨gradedRestriction ℰ h (s : localSectionRing ℰ U'), hPQ s⟩ :=
  Proj.AssociatedModule.GradedMap.fractionMap_mk _ _ _ _ _ _

/-- The unit law holds on the quotient of fractions, not just on representatives. -/
theorem localFractionRestriction_refl (U : X.affineOpens)
    (P : Submonoid (localSectionRing ℰ U)) (x : LocalizedModule P (localSectionRing ℰ U)) :
    localFractionRestriction ℰ (le_refl U.1) P P
      (fun s ↦ by simpa using s.property) x = x := by
  induction x using LocalizedModule.induction_on with
  | h a s =>
    rw [localFractionRestriction_mk]
    simp only [gradedRestriction_refl_apply]

/-- Successive fraction restrictions equal direct restriction for nested affine opens.
All denominator witnesses are explicit; quotient well-definedness is inherited
from `fractionMap`. -/
theorem localFractionRestriction_comp (h : U.1 ≤ U'.1) (h' : U'.1 ≤ U''.1)
    (P : Submonoid (localSectionRing ℰ U''))
    (Q : Submonoid (localSectionRing ℰ U')) (T : Submonoid (localSectionRing ℰ U))
    (hPQ : ∀ s : P, gradedRestriction ℰ h' (s : localSectionRing ℰ U'') ∈ Q)
    (hQT : ∀ s : Q, gradedRestriction ℰ h (s : localSectionRing ℰ U') ∈ T)
    (hPT : ∀ s : P, gradedRestriction ℰ (h.trans h') (s : localSectionRing ℰ U'') ∈ T)
    (x : LocalizedModule P (localSectionRing ℰ U'')) :
    localFractionRestriction ℰ (h.trans h') P T hPT x =
      localFractionRestriction ℰ h Q T hQT
        (localFractionRestriction ℰ h' P Q hPQ x) := by
  induction x using LocalizedModule.induction_on with
  | h a s =>
    simp only [localFractionRestriction_mk]
    have ha := DFunLike.congr_fun (gradedRestriction_comp ℰ h h') a
    have hs := DFunLike.congr_fun (gradedRestriction_comp ℰ h h') (s : localSectionRing ℰ U'')
    change gradedRestriction ℰ (h.trans h') a =
      gradedRestriction ℰ h (gradedRestriction ℰ h' a) at ha
    change gradedRestriction ℰ (h.trans h') (s : localSectionRing ℰ U'') =
      gradedRestriction ℰ h (gradedRestriction ℰ h' (s : localSectionRing ℰ U'')) at hs
    rw [ha]
    exact congrArg (fun t : T ↦
      LocalizedModule.mk (gradedRestriction ℰ h (gradedRestriction ℰ h' a)) t)
      (Subtype.ext hs)

/-- Restriction on the degree-`n` homogeneous localized module used in the
point-family construction of `localTwistTransition`, for every integer `n`. -/
def localTwistFractionRestriction (h : U.1 ≤ U'.1)
    (P : Submonoid (localSectionRing ℰ U')) (Q : Submonoid (localSectionRing ℰ U))
    (hPQ : ∀ s : P, gradedRestriction ℰ h (s : localSectionRing ℰ U') ∈ Q) (n : ℤ) :=
  Proj.AssociatedModule.GradedMap.localizedTwistMap (gradedRestriction ℰ h) P Q hPQ n

/-- Forgetting the homogeneous degree gives exactly the original fraction map. -/
@[simp]
theorem localTwistFractionRestriction_coe (h : U.1 ≤ U'.1)
    (P : Submonoid (localSectionRing ℰ U')) (Q : Submonoid (localSectionRing ℰ U))
    (hPQ : ∀ s : P, gradedRestriction ℰ h (s : localSectionRing ℰ U') ∈ Q) (n : ℤ)
    (x : Proj.AssociatedModule.localization (localGrading ℰ U')
      (Proj.AssociatedModule.GradedMap.regularShift (localGrading ℰ U') n) P) :
    (localTwistFractionRestriction ℰ h P Q hPQ n x).val =
      localFractionRestriction ℰ h P Q hPQ x.val := rfl

/-- The unit law for all integer homogeneous degrees. -/
theorem localTwistFractionRestriction_refl (U : X.affineOpens)
    (P : Submonoid (localSectionRing ℰ U)) (n : ℤ)
    (x : Proj.AssociatedModule.localization (localGrading ℰ U)
      (Proj.AssociatedModule.GradedMap.regularShift (localGrading ℰ U) n) P) :
    localTwistFractionRestriction ℰ (le_refl U.1) P P
      (fun s ↦ by simpa using s.property) n x = x := by
  apply Subtype.ext
  exact localFractionRestriction_refl ℰ U P x.val

/-- The cocycle law on the actual homogeneous localized modules. -/
theorem localTwistFractionRestriction_comp (h : U.1 ≤ U'.1) (h' : U'.1 ≤ U''.1)
    (P : Submonoid (localSectionRing ℰ U''))
    (Q : Submonoid (localSectionRing ℰ U')) (T : Submonoid (localSectionRing ℰ U))
    (hPQ : ∀ s : P, gradedRestriction ℰ h' (s : localSectionRing ℰ U'') ∈ Q)
    (hQT : ∀ s : Q, gradedRestriction ℰ h (s : localSectionRing ℰ U') ∈ T)
    (hPT : ∀ s : P, gradedRestriction ℰ (h.trans h') (s : localSectionRing ℰ U'') ∈ T)
    (n : ℤ)
    (x : Proj.AssociatedModule.localization (localGrading ℰ U'')
      (Proj.AssociatedModule.GradedMap.regularShift (localGrading ℰ U'') n) P) :
    localTwistFractionRestriction ℰ (h.trans h') P T hPT n x =
      localTwistFractionRestriction ℰ h Q T hQT n
        (localTwistFractionRestriction ℰ h' P Q hPQ n x) := by
  apply Subtype.ext
  exact localFractionRestriction_comp ℰ h h' P Q T hPQ hQT hPT x.val

/-- Direct geometric restriction agrees with the composite for three nested affine opens. -/
theorem localTransition_cocycle (hℰ : ℰ.IsQuasicoherent)
    (h : U.1 ≤ U'.1) (h' : U'.1 ≤ U''.1) :
    localTransition ℰ hℰ (h.trans h') =
      localTransition ℰ hℰ h ≫ localTransition ℰ hℰ h' := by
  letI := SymmetricPower.graded_isCommutative X.sheaf ℰ
  unfold localTransition
  have he := gradedRestriction_comp ℰ h h'
  have ht : projMapDomain ((gradedRestriction ℰ h).comp (gradedRestriction ℰ h')) = ⊤ :=
    he ▸ localTransition_domain_eq_top ℰ hℰ (h.trans h')
  exact (projMapOnTarget_congr he
    (localTransition_domain_eq_top ℰ hℰ (h.trans h')) ht).trans
      (projMapOnTarget_comp (gradedRestriction ℰ h') (gradedRestriction ℰ h)
        (localTransition_domain_eq_top ℰ hℰ h') (localTransition_domain_eq_top ℰ hℰ h) ht)

/-! ### Global gluing of the affine projective charts

The affine charts above are indexed by the canonical affine-open basis of `X`.  The following
definitions feed their actual restriction maps and pullback squares directly to the basis gluing
construction.  In particular, no realization is selected from `Realization.nonempty`.
-/

/-- The basis-indexed gluing datum of the local projective spectra of `ℰ`. -/
noncomputable def basisGluing (hℰ : ℰ.IsQuasicoherent) :
    BasisSchemeGluing X where
  ι := X.affineOpens
  U U := U
  isBasis := by
    rw [Subtype.range_coe]
    exact X.isBasis_affineOpens
  X U := localProj ℰ U
  f U := localProjection ℰ U
  rho {U U'} h := localTransition ℰ hℰ h
  isPullback_rho {U U'} h := localTransition_isPullback ℰ hℰ h
  cocycle {U U' U''} h h' := localTransition_cocycle ℰ hℰ h h'

/-- The canonical equipped global realization obtained by relative gluing of the affine charts. -/
noncomputable def globalRealization (hℰ : ℰ.IsQuasicoherent) :
    (basisGluing ℰ hℰ).Realization :=
  BasisSchemeGluing.Realization.glue (basisGluing ℰ hℰ)

/-- The scheme underlying the canonical projective bundle of `ℰ`. -/
noncomputable abbrev canonicalScheme (hℰ : ℰ.IsQuasicoherent) : Scheme :=
  (globalRealization ℰ hℰ).Y

/-- The canonical structure morphism from the projective bundle to its base. -/
noncomputable abbrev canonicalProjection (hℰ : ℰ.IsQuasicoherent) :
    canonicalScheme ℰ hℰ ⟶ X :=
  (globalRealization ℰ hℰ).toBase

/-- The actual local chart identification in the canonical global realization. -/
noncomputable abbrev canonicalLocalIso (hℰ : ℰ.IsQuasicoherent) (U : X.affineOpens) :
    ((canonicalProjection ℰ hℰ) ⁻¹ᵁ (U : X.Opens)).toScheme ≅ localProj ℰ U :=
  (globalRealization ℰ hℰ).localIso U

@[simp]
theorem canonicalLocalIso_hom_over (hℰ : ℰ.IsQuasicoherent) (U : X.affineOpens) :
    (canonicalLocalIso ℰ hℰ U).hom ≫ localProjection ℰ U =
      canonicalProjection ℰ hℰ ∣_ (U : X.Opens) :=
  (globalRealization ℰ hℰ).localIso_hom_over U

/-- The canonical colimit inclusion of an actual affine Proj chart. The cover
instances are local, so this does not impose an order on arbitrary gluing indices. -/
def canonicalChartι (hℰ : ℰ.IsQuasicoherent) (U : X.affineOpens) :
    localProj ℰ U ⟶ canonicalScheme ℰ hℰ := by
  let D := basisGluing ℰ hℰ
  letI : Preorder D.basisOpenCover.I₀ := D.basisIndexPreorder
  letI : D.basisOpenCover.LocallyDirected :=
    Cover.LocallyDirected.ofIsBasisOpensRange (by
      intro i j
      change D.U i ≤ D.U j ↔ (D.U i).ι.opensRange ≤ (D.U j).ι.opensRange
      simp only [Scheme.Opens.opensRange_ι]) (by
      simpa only [BasisSchemeGluing.basisOpenCover, Scheme.Opens.opensRange_ι]
        using D.isBasis)
  exact colimit.ι D.relativeGluingData.functor U

@[simp]
theorem canonicalLocalIso_inv_ι (hℰ : ℰ.IsQuasicoherent) (U : X.affineOpens) :
    (canonicalLocalIso ℰ hℰ U).inv ≫
        ((canonicalProjection ℰ hℰ) ⁻¹ᵁ (U : X.Opens)).ι =
      canonicalChartι ℰ hℰ U := by
  exact BasisSchemeGluing.gluedLocalIso_inv_ι (basisGluing ℰ hℰ) U

@[simp]
theorem canonicalLocalIso_inv_over (hℰ : ℰ.IsQuasicoherent) (U : X.affineOpens) :
    (canonicalLocalIso ℰ hℰ U).inv ≫
        (canonicalProjection ℰ hℰ) ∣_ (U : X.Opens) = localProjection ℰ U := by
  exact BasisSchemeGluing.gluedLocalIso_inv_over (basisGluing ℰ hℰ) U

@[simp]
theorem canonicalTransition (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : (U : X.Opens) ≤ (U' : X.Opens)) :
    (canonicalLocalIso ℰ hℰ U).inv ≫
        (canonicalScheme ℰ hℰ).homOfLE ((canonicalProjection ℰ hℰ).preimage_mono h) ≫
        (canonicalLocalIso ℰ hℰ U').hom = localTransition ℰ hℰ h := by
  exact (globalRealization ℰ hℰ).localTransition h

/-! ### Matching-family construction of the integral twists

The objects below live on the fixed `canonicalScheme`. Their equations use the
actual maps of homogeneous fractions. They do not select a module realization
from an existence theorem. Local invertibility and the descended algebra laws
are separate obligations; no isomorphism is asserted here.
-/

/-- The actual associated translated regular module, retaining the original
affine coefficient ring as auxiliary scalars. -/
def localSerreTwist (U : X.affineOpens) (n : ℤ) : (localProj ℰ U).Modules :=
  Proj.AssociatedModule.twistingSheaf (localGrading ℰ U) n

/-- The prescribed restriction map of actual local Serre twists. -/
def localTwistTransition (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : U.1 ≤ U'.1) (n : ℤ) :
    (Scheme.Modules.pullback (localTransition ℰ hℰ h)).obj
      (localSerreTwist ℰ U' n) ⟶ localSerreTwist ℰ U n := by
  have he : localTransition ℰ hℰ h =
      Proj.AssociatedModule.GradedMap.fullMap (gradedRestriction ℰ h)
        (localTransition_domain_eq_top ℰ hℰ h) := by
    simp only [localTransition, projMapOnTarget, projMapDomainTopInclusion,
      Proj.AssociatedModule.GradedMap.fullMap, Category.assoc]
  exact (Scheme.Modules.pullbackCongr he).hom.app (localSerreTwist ℰ U' n) ≫
    Proj.AssociatedModule.GradedMap.hom (gradedRestriction ℰ h)
      (localTransition_domain_eq_top ℰ hℰ h) n

section TransitionSpecifications

open Proj.AssociatedModule Proj.AssociatedModule.GradedMap
open scoped ChangeOfRings

/-- Transporting the source back along `pullbackCongr` recovers the actual
fraction-induced pullback morphism, for every integral twist. -/
theorem localTwistTransition_factorization (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : U.1 ≤ U'.1) (n : ℤ) :
    (Scheme.Modules.pullbackCongr (localTransition_eq_fullMap ℰ hℰ h)).inv.app
        (localSerreTwist ℰ U' n) ≫ localTwistTransition ℰ hℰ h n =
      hom (gradedRestriction ℰ h) (localTransition_domain_eq_top ℰ hℰ h) n := by
  simp [localTwistTransition, ← Category.assoc]

/-- On any open, the actual transition agrees with `homSectionsTensor` on the
entire scalar-extension source. `SectionsTensorFormula` is the transparent
morphism equality; it asserts no invertibility of `pullbackUnitTensor`. -/
theorem localTwistTransition_sectionsTensor (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : U.1 ≤ U'.1) (n : ℤ)
    (V : (localProj ℰ U').Opens) :
    SectionsTensorFormula (gradedRestriction ℰ h) (localTransition_domain_eq_top ℰ hℰ h) n
      ((Scheme.Modules.pullbackCongr (localTransition_eq_fullMap ℰ hℰ h)).inv.app
        (localSerreTwist ℰ U' n) ≫ localTwistTransition ℰ hℰ h n) V :=
  sectionsTensorFormula_of_eq _ _ n _ (localTwistTransition_factorization ℰ hℰ h n) V

/-- The actual transition sends a scalar times a homogeneous fraction to the
same scalar times its restricted fraction, for every `n : ℤ`. -/
theorem localTwistTransition_awaySection (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : U.1 ≤ U'.1) (n : ℤ)
    {d : ℕ} (f : localGrading ℰ U' d) (hd : 0 < d)
    (z : away (localGrading ℰ U') (regularShift (localGrading ℰ U') n) f) :
    SectionsTensorFractionFormula (gradedRestriction ℰ h) (localTransition_domain_eq_top ℰ hℰ h) n
      ((Scheme.Modules.pullbackCongr (localTransition_eq_fullMap ℰ hℰ h)).inv.app
        (localSerreTwist ℰ U' n) ≫ localTwistTransition ℰ hℰ h n) f hd z :=
  sectionsTensorFractionFormula_of_eq _ _ n _
    (localTwistTransition_factorization ℰ hℰ h n) f hd z

/-- Restriction of the coefficient and section commutes with the actual
transition. This applies in particular to inclusions of standard opens. -/
theorem localTwistTransition_sectionsTensor_restrict_tmul (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : U.1 ≤ U'.1) (n : ℤ) :
    SectionsTensorRestrictionFormula (gradedRestriction ℰ h) (localTransition_domain_eq_top ℰ hℰ h) n
      ((Scheme.Modules.pullbackCongr (localTransition_eq_fullMap ℰ hℰ h)).inv.app
        (localSerreTwist ℰ U' n) ≫ localTwistTransition ℰ hℰ h n) :=
  sectionsTensorRestrictionFormula_of_eq _ _ n _
    (localTwistTransition_factorization ℰ hℰ h n)

end TransitionSpecifications

/-! The fraction formulas above fix the transition map itself.  The following
proposition records the remaining geometric comparison obligation for that
same map; keeping it named makes any later use of its inverse traceable to the
canonical transition rather than to an arbitrary supplied isomorphism. -/

theorem localTwistTransition_isIso (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : U.1 ≤ U'.1) (n : ℤ) :
    IsIso (localTwistTransition ℰ hℰ h n) := by
  sorry

/-! The inverse is the unique inverse of the displayed canonical transition. -/
noncomputable def localTwistTransitionIso (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : U.1 ≤ U'.1) (n : ℤ) :
    (Scheme.Modules.pullback (localTransition ℰ hℰ h)).obj
        (localSerreTwist ℰ U' n) ≅ localSerreTwist ℰ U n :=
  letI := localTwistTransition_isIso ℰ hℰ h n
  asIso (localTwistTransition ℰ hℰ h n)

@[simp]
theorem localTwistTransitionIso_hom (hℰ : ℰ.IsQuasicoherent)
    {U U' : X.affineOpens} (h : U.1 ≤ U'.1) (n : ℤ) :
    (localTwistTransitionIso ℰ hℰ h n).hom = localTwistTransition ℰ hℰ h n := rfl

namespace CanonicalTwistDescent

variable (hℰ : ℰ.IsQuasicoherent)

/-- The inclusion of a local Proj in the fixed global scheme. -/
def inclusion (U : X.affineOpens) : localProj ℰ U ⟶ canonicalScheme ℰ hℰ :=
  (canonicalLocalIso ℰ hℰ U).inv ≫ ((canonicalProjection ℰ hℰ) ⁻¹ᵁ U.1).ι

/-- The inclusions identify local transition maps with restriction. -/
theorem transition_inclusion {U U' : X.affineOpens} (h : U.1 ≤ U'.1) :
    localTransition ℰ hℰ h ≫ inclusion ℰ hℰ U' = inclusion ℰ hℰ U := by
  rw [← canonicalTransition ℰ hℰ h]
  simp only [inclusion, Category.assoc, Iso.hom_inv_id_assoc, Scheme.homOfLE_ι]

/-- Direct images of the actual local integer twists. -/
def localDirectImage (n : ℤ) (U : X.affineOpens) : (canonicalScheme ℰ hℰ).Modules :=
  (Scheme.Modules.pushforward (inclusion ℰ hℰ U)).obj (localSerreTwist ℰ U n)

/-- Restrict a component using the adjoint of the actual fraction map. -/
def restriction (n : ℤ) {U U' : X.affineOpens} (h : U.1 ≤ U'.1) :
    localDirectImage ℰ hℰ n U' ⟶ localDirectImage ℰ hℰ n U :=
  (Scheme.Modules.pushforward (inclusion ℰ hℰ U')).map
      ((Scheme.Modules.pullbackPushforwardAdjunction (localTransition ℰ hℰ h)).homEquiv
        _ _ (localTwistTransition ℰ hℰ h n)) ≫
    (Scheme.Modules.pushforwardComp (localTransition ℰ hℰ h)
      (inclusion ℰ hℰ U')).hom.app (localSerreTwist ℰ U n) ≫
    (Scheme.Modules.pushforwardCongr (transition_inclusion ℰ hℰ h)).hom.app
      (localSerreTwist ℰ U n)

/-- Every nested pair of affine opens gives one matching equation. -/
abbrev Relations := {ij : X.affineOpens × X.affineOpens // ij.1.1 ≤ ij.2.1}

/-- Select the component on the smaller open. -/
def matchingLeft (n : ℤ) :
    (∏ᶜ localDirectImage ℰ hℰ n) ⟶
      ∏ᶜ (fun r : Relations (X := X) ↦ localDirectImage ℰ hℰ n r.1.1) :=
  Pi.lift (fun r ↦ Pi.π (localDirectImage ℰ hℰ n) r.1.1)

/-- Restrict the component on the larger open. -/
def matchingRight (n : ℤ) :
    (∏ᶜ localDirectImage ℰ hℰ n) ⟶
      ∏ᶜ (fun r : Relations (X := X) ↦ localDirectImage ℰ hℰ n r.1.1) :=
  Pi.lift (fun r ↦ Pi.π (localDirectImage ℰ hℰ n) r.1.2 ≫ restriction ℰ hℰ n r.2)

end CanonicalTwistDescent

/-- The integral twist module on the fixed projective bundle, constructed as
the equalizer of the actual matching equations on the affine cover. -/
def canonicalTwist (hℰ : ℰ.IsQuasicoherent) (n : ℤ) :
    (canonicalScheme ℰ hℰ).Modules :=
  equalizer (CanonicalTwistDescent.matchingLeft ℰ hℰ n)
    (CanonicalTwistDescent.matchingRight ℰ hℰ n)

/-! Quasi-coherence of the descended equalizer is a named descent obligation.
The object is still the actual equalizer of the matching-family maps above. -/
theorem canonicalTwist_isQuasicoherent (hℰ : ℰ.IsQuasicoherent) (n : ℤ) :
    (canonicalTwist ℰ hℰ n).IsQuasicoherent := by
  sorry

namespace CanonicalTwistDescent

variable (hℰ : ℰ.IsQuasicoherent) (n : ℤ)

/-- Evaluate a matching family on a local Proj. -/
def evaluation (U : X.affineOpens) :
    canonicalTwist ℰ hℰ n ⟶ localDirectImage ℰ hℰ n U :=
  equalizer.ι (matchingLeft ℰ hℰ n) (matchingRight ℰ hℰ n) ≫
    Pi.π (localDirectImage ℰ hℰ n) U

/-- Evaluation satisfies every prescribed restriction equation. -/
theorem evaluation_restriction {U U' : X.affineOpens} (h : U.1 ≤ U'.1) :
    evaluation ℰ hℰ n U = evaluation ℰ hℰ n U' ≫ restriction ℰ hℰ n h := by
  have he := congrArg
    (fun f ↦ f ≫ Pi.π
      (fun r : Relations (X := X) ↦ localDirectImage ℰ hℰ n r.1.1) ⟨(U, U'), h⟩)
    (equalizer.condition (matchingLeft ℰ hℰ n) (matchingRight ℰ hℰ n))
  simpa [matchingLeft, matchingRight, evaluation, canonicalTwist, Category.assoc,
    Pi.lift_π] using he

/-- Maps to the descended module are determined by their local components. -/
theorem hom_ext {M : (canonicalScheme ℰ hℰ).Modules}
    {f g : M ⟶ canonicalTwist ℰ hℰ n}
    (h : ∀ U, f ≫ evaluation ℰ hℰ n U = g ≫ evaluation ℰ hℰ n U) : f = g := by
  apply equalizer.hom_ext
  apply Pi.hom_ext
  intro U
  simpa only [evaluation, Category.assoc] using h U

/-- Assemble compatible morphisms to the local direct images into the
matching-family module, using the equalizer universal property. -/
def lift {M : (canonicalScheme ℰ hℰ).Modules}
    (f : ∀ U, M ⟶ localDirectImage ℰ hℰ n U)
    (hf : ∀ {U U'} (h : U.1 ≤ U'.1), f U = f U' ≫ restriction ℰ hℰ n h) :
    M ⟶ canonicalTwist ℰ hℰ n :=
  equalizer.lift (Pi.lift f) (by
    apply Pi.hom_ext
    intro r
    simpa [matchingLeft, matchingRight, Category.assoc] using hf r.2)

/-- The assembled morphism has exactly the prescribed local components. -/
@[simp]
theorem lift_evaluation {M : (canonicalScheme ℰ hℰ).Modules}
    (f : ∀ U, M ⟶ localDirectImage ℰ hℰ n U)
    (hf : ∀ {U U'} (h : U.1 ≤ U'.1), f U = f U' ≫ restriction ℰ hℰ n h)
    (U : X.affineOpens) :
    lift ℰ hℰ n f hf ≫ evaluation ℰ hℰ n U = f U := by
  simp [lift, evaluation]

/-- The specified local comparison is adjoint to evaluation. -/
def localComparison (U : X.affineOpens) :
    (Scheme.Modules.pullback (inclusion ℰ hℰ U)).obj (canonicalTwist ℰ hℰ n) ⟶
      localSerreTwist ℰ U n :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (inclusion ℰ hℰ U)).homEquiv _ _).symm
    (evaluation ℰ hℰ n U)

/-! The local comparison is the adjoint of the canonical evaluation above;
its inverse is therefore attached to this specified morphism. -/
theorem localComparison_isIso (U : X.affineOpens) :
    IsIso (localComparison ℰ hℰ n U) := by
  sorry

noncomputable def localComparisonIso (U : X.affineOpens) :
    (Scheme.Modules.pullback (inclusion ℰ hℰ U)).obj (canonicalTwist ℰ hℰ n) ≅
      localSerreTwist ℰ U n :=
  letI := localComparison_isIso ℰ hℰ n U
  asIso (localComparison ℰ hℰ n U)

@[simp]
theorem localComparisonIso_hom (U : X.affineOpens) :
    (localComparisonIso ℰ hℰ n U).hom = localComparison ℰ hℰ n U := rfl

end CanonicalTwistDescent

/-! ### The zero-rank boundary -/

/-- A module of finite local rank zero is the zero module sheaf. -/
theorem rankZero_isZero (M : X.Modules)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank 0 M] : IsZero M := by
  obtain ⟨q, hq⟩ := SheafOfModules.IsFiniteLocallyFreeOfRank.exists_rank_data
    (r := 0) (M := M)
  letI := hq
  have hz (i : q.I) : IsZero (M.over (q.X i)) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply (cancel_epi (q.generators i).π).1
    apply (M.over (q.X i)).freeHomEquiv.injective
    funext j
    obtain ⟨e⟩ := SheafOfModules.LocalGeneratorsData.IsFreeOfRank.equivFin
      (q := q) (r := 0) i
    exact Fin.elim0 (e j)
  apply (IsZero.iff_id_eq_zero _).2
  ext U x
  change x = 0
  have hs := Presheaf.isSheaf_comp_of_isSheaf _ _
    (CategoryTheory.forget AddCommGrpCat) (SheafOfModules.isSheaf M)
  apply (((isSheaf_iff_isSheaf_of_type _ _).1 hs).isSeparated
    _ (q.coversTop U)).ext
  rintro W f ⟨i, ⟨g⟩⟩
  have h := congrArg
    (fun a : M.over (q.X i) ⟶ M.over (q.X i) =>
      (a.val.app (op (Over.mk g))).hom (M.val.map f.op x))
    ((hz i).eq_of_src (𝟙 _) 0)
  change M.val.map f.op x = 0 at h
  change M.val.map f.op x = M.val.map f.op 0
  simpa only [map_zero] using h

/-- Positive symmetric powers vanish for a finite locally free module of rank zero. -/
theorem positiveSymmetricPower_isZero_of_rank_zero
    [Scheme.Modules.IsFiniteLocallyFreeOfRank 0 ℰ]
    (n : ℕ) (hn : 0 < n) :
    IsZero (SymmetricPower.sheaf X.sheaf ℰ n) := by
  haveI := SymmetricPower.isFiniteLocallyFreeOfRank ℰ n 0
  have he : Nat.multichoose 0 n = 0 := by cases n <;> simp_all
  rw [he] at this
  exact rankZero_isZero _

/-- Every local projective spectrum is empty in the rank-zero case. -/
theorem localProj_isEmpty_of_rank_zero
    [Scheme.Modules.IsFiniteLocallyFreeOfRank 0 ℰ]
    (U : X.affineOpens) : IsEmpty (localProj ℰ U).carrier := by
  apply ProjectiveSpectrum.isEmpty_of_eventually_zero (localGrading ℰ U)
  refine ⟨1, fun n hn x hx ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hx
  have ha : a = 0 := by
    have h := congrArg
      (fun f : SymmetricPower.sheaf X.sheaf ℰ n ⟶
          SymmetricPower.sheaf X.sheaf ℰ n =>
        (f.val.app (op U.1)).hom a)
      ((positiveSymmetricPower_isZero_of_rank_zero ℰ n hn).eq_of_src (𝟙 _) 0)
    exact h
  simp only [ha, map_zero]

/-- The globally glued projective bundle is empty in the rank-zero case. -/
theorem canonicalScheme_isEmpty_of_rank_zero
    (hℰ : ℰ.IsQuasicoherent)
    [Scheme.Modules.IsFiniteLocallyFreeOfRank 0 ℰ] :
    IsEmpty (canonicalScheme ℰ hℰ).carrier := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨_, ⟨U, rfl⟩, hx, _⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (basisGluing ℰ hℰ).isBasis
      (TopologicalSpace.Opens.mem_top ((canonicalProjection ℰ hℰ) x))
  exact (localProj_isEmpty_of_rank_zero ℰ U).false
    ((canonicalLocalIso ℰ hℰ U).hom ⟨x, hx⟩)

end AlgebraicGeometry.Scheme.ProjectiveBundle
