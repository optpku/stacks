module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Quotient

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace
open scoped BigOperators

noncomputable section

universe u

namespace ModuleCech.LocalCohomology

variable {X : Scheme.{u}}

/-- The existing degree-zero module realization is canonically the derived single
object. Both factors come from termwise functoriality and extension by zero. -/
def moduleToDerivedSingleIso (ℱ : X.Modules) :
    (ModuleCech.moduleToDerived X).obj ℱ ≅
      (DerivedCategory.singleFunctor X.toRingedSpace.Modules 0).obj
        ((Scheme.Modules.toRingedSpace X).obj ℱ) :=
  DerivedCategory.Q.mapIso
      ((embeddingUpNat.extendFunctor X.toRingedSpace.Modules).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex
          (Scheme.Modules.toRingedSpace X) (up ℕ) 0).app ℱ)) ≪≫
    DerivedCategory.Q.mapIso
      (HomologicalComplex.extendSingleIso embeddingUpNat
        ((Scheme.Modules.toRingedSpace X).obj ℱ) 0 0 rfl) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ X.toRingedSpace.Modules 0).symm.app
      ((Scheme.Modules.toRingedSpace X).obj ℱ)

/-- The degree-`c` cohomology of the principal-open Čech complex after passage to ambient
ringed-space modules. -/
noncomputable def cechCohomologyFunctor {c : ℕ} (f : Fin c → Γ(X, ⊤)) :
    X.Modules ⥤ X.toRingedSpace.Modules :=
  ModuleCech.ofSectionsFunctor f ⋙
    (Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ) ⋙
    HomologicalComplex.homologyFunctor X.toRingedSpace.Modules (up ℕ) c

/-- Evaluation of `cechCohomologyFunctor` is degree-`c` homology of the mapped Čech complex. -/
theorem cechCohomologyFunctor_obj {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) :
    (cechCohomologyFunctor f).obj ℱ =
      (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ)).obj
        (ModuleCech.ofSections f ℱ)).homology c := sorry

/-- The canonical inclusion into `ULift` is strictly monotone. -/
theorem fullTuple_strictMono (n : ℕ) :
    StrictMono (fun i : Fin (n + 1) ↦ ULift.up i) := fun _ _ h ↦ h

/-- The canonical full ordered tuple indexing the top nonzero Čech summand. -/
def fullTuple (n : ℕ) : OrderedCechIndex (ULift.{u} (Fin (n + 1))) n :=
  OrderEmbedding.ofStrictMono (fun i ↦ ULift.up i) (fullTuple_strictMono n)

/-- The full ordered tuple in the unlifted finite index type. -/
def finFullTuple (n : ℕ) : OrderedCechIndex (Fin (n + 1)) n :=
  OrderEmbedding.ofStrictMono id (fun _ _ h ↦ h)

/-- Remove the universe lift from an ordered Čech tuple; the inverse is entrywise
`ULift.up`, so the ordering and the positions (hence the signs) are unchanged. -/
def finTupleEquiv (c n : ℕ) :
    OrderedCechIndex (ULift.{u} (Fin c)) n ≃ OrderedCechIndex (Fin c) n where
  toFun σ := OrderEmbedding.ofStrictMono (fun i ↦ (σ i).down) (fun _ _ h ↦ σ.strictMono h)
  invFun σ := OrderEmbedding.ofStrictMono (fun i ↦ ULift.up (σ i)) (fun _ _ h ↦ σ.strictMono h)
  left_inv σ := by ext i; rfl
  right_inv σ := by ext i; rfl

@[simp]
theorem finTupleEquiv_apply (c n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) n) (i : Fin (n + 1)) :
    finTupleEquiv c n σ i = (σ i).down := rfl

@[simp]
theorem finTupleEquiv_symm_apply (c n : ℕ)
    (σ : OrderedCechIndex (Fin c) n) (i : Fin (n + 1)) :
    (finTupleEquiv c n).symm σ i = ULift.up (σ i) := rfl

/-- Relabelling commutes with deletion without any permutation sign. -/
@[simp]
theorem finTupleEquiv_delete (c n : ℕ)
    (σ : OrderedCechIndex (ULift.{u} (Fin c)) (n + 1)) (j : Fin (n + 2)) :
    finTupleEquiv c n (σ.delete j) = (finTupleEquiv c (n + 1) σ).delete j := by
  ext i
  rfl

/-- The full lifted tuple becomes the identity ordered tuple. -/
@[simp]
theorem finTupleEquiv_fullTuple (n : ℕ) :
    finTupleEquiv (n + 1) n (fullTuple n) = finFullTuple n := by
  ext i
  rfl

/-- The full intersection is unchanged by removing the universe lift. -/
theorem fullIntersection_reindex {n : ℕ} (f : Fin (n + 1) → Γ(X, ⊤)) :
    TopCat.Presheaf.Cech.intersection
        (fun i : ULift.{u} (Fin (n + 1)) ↦ X.basicOpen (f i.down))
        (fullTuple n).toFun =
      TopCat.Presheaf.Cech.intersection (fun i ↦ X.basicOpen (f i))
        (finFullTuple n) := rfl

/-- The open indexing the full top Čech summand. -/
abbrev fullIntersection {n : ℕ} (f : Fin (n + 1) → Γ(X, ⊤)) : X.Opens :=
  TopCat.Presheaf.Cech.intersection
    (fun i : ULift.{u} (Fin (n + 1)) ↦ X.basicOpen (f i.down))
    (fullTuple n).toFun

/-- The product of the equations, restricted to the full intersection. -/
noncomputable def fullDenominator {n : ℕ} (f : Fin (n + 1) → Γ(X, ⊤)) :
    RingedSpace.globalSectionsRing
      (X.toRingedSpace.restrict (fullIntersection f).isOpenEmbedding) :=
  X.presheaf.map (homOfLE (show
    (fullIntersection f).isOpenEmbedding.functor.obj ⊤ ≤ ⊤ from le_top)).op
      (∏ i, f i)

/-- Every equation is invertible on the full intersection, hence so is their product.
This proof supplies the actual unit used for division, without an unproved invertibility claim. -/
theorem fullDenominator_isUnit {n : ℕ} (f : Fin (n + 1) → Γ(X, ⊤)) :
    IsUnit (fullDenominator f) := by
  let U := fullIntersection f
  let W := U.isOpenEmbedding.functor.obj ⊤
  change IsUnit (X.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op (∏ i, f i))
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro i _
  apply X.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  rw [X.presheaf.germ_res_apply]
  apply (X.toRingedSpace.mem_basicOpen (f i) x (by trivial)).mp
  rcases hx with ⟨y, _, rfl⟩
  exact (show U ≤ X.basicOpen (f i) from
    iInf_le (fun j : Fin (n + 1) ↦ X.basicOpen (f j)) i) y.property

/-- Division by the product on the full intersection, pushed forward to the ambient space. -/
noncomputable def fullDenominatorInvMul {n : ℕ}
    (f : Fin (n + 1) → Γ(X, ⊤)) (ℱ : X.Modules) :
    AlgebraicGeometry.Scheme.ModuleCech.Ordered.summand
        (fun i : ULift.{u} (Fin (n + 1)) ↦ X.basicOpen (f i.down)) ℱ n
        (fullTuple n) ⟶
      AlgebraicGeometry.Scheme.ModuleCech.Ordered.summand
        (fun i : ULift.{u} (Fin (n + 1)) ↦ X.basicOpen (f i.down)) ℱ n
        (fullTuple n) :=
  (RingedSpace.modulePushforwardFromOpen (fullIntersection f)).map
    (RingedSpace.globalSectionMul (↑((fullDenominator_isUnit f).unit⁻¹))
      ((RingedSpace.moduleRestrictionToOpen X.toRingedSpace (fullIntersection f)).obj ℱ))

/-- The numerator map sends a section to `s/(∏ i, f i)` on the full intersection, with a
separate degree-zero branch for the empty family. -/
noncomputable def numeratorTerm {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) :
    (Scheme.Modules.toRingedSpace X).obj ℱ ⟶
      (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ)).obj
        (ModuleCech.ofSections f ℱ)).X c :=
  match c, f with
  | 0, f =>
      (Scheme.Modules.toRingedSpace X).map
        (eqToHom (ModuleCech.ofSections_X_zero f ℱ).symm)
  | n + 1, f =>
      (Scheme.Modules.toRingedSpace X).map
        ((RingedSpace.OpenSubspace.Pushforward.adjunction X.toRingedSpace
              (TopCat.Presheaf.Cech.intersection
                (fun i : ULift.{u} (Fin (n + 1)) ↦ X.basicOpen (f i.down))
                (fullTuple n).toFun)).unit.app ℱ ≫
          fullDenominatorInvMul f ℱ ≫
          biproduct.ι
            (fun σ : OrderedCechIndex (ULift.{u} (Fin (n + 1))) n ↦
              AlgebraicGeometry.Scheme.ModuleCech.Ordered.summand
                (fun i : ULift.{u} (Fin (n + 1)) ↦ X.basicOpen (f i.down)) ℱ n σ)
            (fullTuple n) ≫
          eqToHom (ModuleCech.ofSections_X_succ f ℱ n).symm)

/-- The top numerator map is a degree-`c` cycle. -/
theorem numeratorTerm_comp_d {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) :
    numeratorTerm f ℱ ≫
      (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ)).obj
        (ModuleCech.ofSections f ℱ)).d c (c + 1) = 0 := sorry

/-- The canonical cycle represented by the numerator over the full Čech intersection. -/
noncomputable def numeratorCycleApp {c : ℕ} (f : Fin c → Γ(X, ⊤))
    (ℱ : X.Modules) :
    (Scheme.Modules.toRingedSpace X).obj ℱ ⟶
      (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ)).obj
        (ModuleCech.ofSections f ℱ)).cycles c :=
  let K := ((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ)).obj
    (ModuleCech.ofSections f ℱ)
  K.liftCycles (numeratorTerm f ℱ) (c + 1) (CochainComplex.next ℕ c)
    (numeratorTerm_comp_d f ℱ)

/-- The degree-`c` Čech class of the numerator `s/(∏ i, f i)`. -/
noncomputable def numeratorClassApp {c : ℕ} (f : Fin c → Γ(X, ⊤))
    (ℱ : X.Modules) :
    (Scheme.Modules.toRingedSpace X).obj ℱ ⟶ (cechCohomologyFunctor f).obj ℱ :=
  numeratorCycleApp f ℱ ≫
    (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ)).obj
      (ModuleCech.ofSections f ℱ)).homologyπ c

/-- Numerator classes are natural in the coefficient module sheaf. -/
theorem numeratorClass_naturality {c : ℕ} (f : Fin c → Γ(X, ⊤))
    {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) :
    (Scheme.Modules.toRingedSpace X).map φ ≫ numeratorClassApp f 𝒢 =
      numeratorClassApp f ℱ ≫ (cechCohomologyFunctor f).map φ := sorry

/-- The natural top Čech fraction class `s ↦ [s/(∏ i, f i)]`. -/
noncomputable def numeratorClass {c : ℕ} (f : Fin c → Γ(X, ⊤)) :
    Scheme.Modules.toRingedSpace X ⟶ cechCohomologyFunctor f where
  app ℱ := numeratorClassApp f ℱ
  naturality _ _ φ := numeratorClass_naturality f φ

/-- For a nonempty family, the cycle representative of `numeratorClass` is restriction followed by
division by the product in the summand indexed by the full ordered tuple. -/
theorem numeratorClass_fullTuple {n : ℕ} (f : Fin (n + 1) → Γ(X, ⊤))
    (ℱ : X.Modules) :
    numeratorCycleApp f ℱ ≫
        (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ)).obj
          (ModuleCech.ofSections f ℱ)).iCycles (n + 1) =
      numeratorTerm f ℱ := sorry

/-- For the empty family, the numerator class uses the canonical degree-zero cycle. -/
theorem numeratorClass_zero (f : Fin 0 → Γ(X, ⊤)) (ℱ : X.Modules) :
    numeratorCycleApp f ℱ ≫
        (((Scheme.Modules.toRingedSpace X).mapHomologicalComplex (up ℕ)).obj
          (ModuleCech.ofSections f ℱ)).iCycles 0 =
      numeratorTerm f ℱ := sorry

/-- Multiplication by the chosen sections kills the top Čech numerator class. -/
theorem sectionMultiplication_comp_numeratorClass {c : ℕ}
    (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) :
    sectionMultiplication f ℱ ≫ (numeratorClass f).app ℱ = 0 := sorry

/-- The top Čech class descended through the finite-family cokernel. -/
noncomputable def cechClassApp {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) :
    (quotientFunctor f).obj ℱ ⟶ (cechCohomologyFunctor f).obj ℱ :=
  cokernel.desc (sectionMultiplication f ℱ) (numeratorClassApp f ℱ)
    (sectionMultiplication_comp_numeratorClass f ℱ)

/-- The descended top Čech class is natural in the coefficient module sheaf. -/
theorem cechClass_naturality {c : ℕ} (f : Fin c → Γ(X, ⊤))
    {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) :
    (quotientFunctor f).map φ ≫ cechClassApp f 𝒢 =
      cechClassApp f ℱ ≫ (cechCohomologyFunctor f).map φ := sorry

/-- The natural top Čech class on the finite-family quotient. -/
noncomputable def cechClass {c : ℕ} (f : Fin c → Γ(X, ⊤)) :
    quotientFunctor f ⟶ cechCohomologyFunctor f where
  app ℱ := cechClassApp f ℱ
  naturality _ _ φ := cechClass_naturality f φ

/-- The cokernel projection followed by `cechClass` is the numerator fraction class. -/
theorem cechClass_π {c : ℕ} (f : Fin c → Γ(X, ⊤)) (ℱ : X.Modules) :
    (quotientProjection f).app ℱ ≫ (cechClass f).app ℱ =
      (numeratorClass f).app ℱ := sorry

end ModuleCech.LocalCohomology

end
