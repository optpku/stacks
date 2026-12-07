module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.RingTheory.Extension.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison
public import ReasLib.RingTheory.CotangentComplex.Basic
public import ReasLib.RingTheory.CotangentComplex.HomologyZero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent homology of a surjective ring map

For a surjective homomorphism of commutative rings, the cotangent complex has
vanishing degree-zero homology and degree-minus-one homology canonically identified
with the conormal module of its kernel. The comparison is induced by the empty
polynomial presentation. Quotient algebras specialize this module to `I/I²`.
These constructions use commutative algebras in one universe; extension to ringed
sites requires additional derived-functor infrastructure.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open HomologicalComplex
open Algebra
open Algebra.NaiveCotangent
open CommRingCat.Under.CotangentComplex
open CommRingCat.Under.FreeAlgebra
open DerivedCategory.TStructure
open DerivedCategory.TruncGE

universe u

noncomputable section

namespace Algebra.CotangentComplex

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The degree-zero homology of the cotangent complex of a surjective algebra map vanishes. -/
@[stacks 08RA]
theorem homology_zero_isZero_of_surjective
    (h : Function.Surjective (algebraMap A B)) :
    IsZero ((Algebra.cotangentComplex A B).homology 0) := by
  letI := KaehlerDifferential.subsingleton_of_surjective A B h
  exact (ModuleCat.isZero_of_subsingleton
    (ModuleCat.of B (KaehlerDifferential A B))).of_iso (homologyZeroIso A B)

set_option backward.isDefEq.respectTransparency false in
/-- The structure map `A ⟶ A[∅]` of the empty polynomial presentation is an isomorphism. -/
instance ofBaseSource_isIso :
    IsIso ((functor (CommRingCat.of A)).obj PEmpty.{u + 1}).hom := by
  let F := (functor (CommRingCat.of A)).obj PEmpty.{u + 1}
  have hF : IsInitial F := IsInitial.ofUniqueHom
    (fun Y ↦ ((adjunction (CommRingCat.of A)).homEquiv PEmpty.{u + 1} Y).symm
      (TypeCat.ofHom PEmpty.elim))
    (fun Y f ↦ ((adjunction (CommRingCat.of A)).homEquiv PEmpty.{u + 1} Y).injective
      (by
        apply ConcreteCategory.hom_ext
        intro x
        exact PEmpty.elim x))
  haveI : IsIso (Under.mkIdInitial.to F) :=
    isIso_of_isInitial Under.mkIdInitial hF _
  rw [← Under.mkIdInitial_to_right F]
  exact Functor.map_isIso (Under.forget (CommRingCat.of A)) (Under.mkIdInitial.to F)

set_option backward.isDefEq.respectTransparency false in
/-- Kernel of `A[∅] ⟶ B` is contained in the comap of `ker(A ⟶ B)` along the inverse of
`A ⟶ A[∅]`. -/
theorem ofBase_ker_le_comap :
    RingHom.ker (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))).right.hom ≤
      (RingHom.ker (algebraMap A B)).comap
        (RingHom.toIntAlgHom
          (inv ((functor (CommRingCat.of A)).obj PEmpty.{u + 1}).hom).hom) := by
  let S := ((functor (CommRingCat.of A)).obj PEmpty.{u + 1}).hom
  let φ := ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))
  have hw : inv S ≫ CommRingCat.ofHom (algebraMap A B) = φ.right := by
    apply (cancel_epi S).1
    rw [IsIso.hom_inv_id_assoc]
    exact φ.w.symm
  intro x hx
  change algebraMap A B ((inv S).hom x) = 0
  exact (congrArg (fun f : ((functor (CommRingCat.of A)).obj PEmpty.{u + 1}).right ⟶ CommRingCat.of B ↦ f x) hw).trans hx

set_option backward.isDefEq.respectTransparency false in
/-- The `P`-linear map from `J/J²` of `A[∅] ⟶ B` to restricted-scalar `I/I²`. -/
def ofBaseHom_kerCotangentToRestrict
    (h : Function.Surjective (algebraMap A B)) :
    naiveConormalRestrict (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))) ⟶
      (ModuleCat.restrictScalars
          (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))).right.hom).obj
        (ModuleCat.of B (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent) :=
  ConcreteCategory.ofHom
    { toFun := fun x ↦
        Ideal.mapCotangent
          (RingHom.ker (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))).right.hom)
          (RingHom.ker (algebraMap A B))
          (RingHom.toIntAlgHom
            (inv ((functor (CommRingCat.of A)).obj PEmpty.{u + 1}).hom).hom)
          ofBase_ker_le_comap x
      map_add' := by
        intro x y
        exact map_add _ _ _
      map_smul' := by
        intro r x
        let S := ((functor (CommRingCat.of A)).obj PEmpty.{u + 1}).hom
        let φ := ofBaseHom (CommRingCat.of A)
          (Under.mk (CommRingCat.ofHom (algebraMap A B)))
        let f := RingHom.toIntAlgHom (inv S).hom
        let g := Ideal.mapCotangent (RingHom.ker φ.right.hom)
          (RingHom.ker (algebraMap A B)) f ofBase_ker_le_comap
        have hw : inv S ≫ CommRingCat.ofHom (algebraMap A B) = φ.right := by
          apply (cancel_epi S).1
          rw [IsIso.hom_inv_id_assoc]
          exact φ.w.symm
        have hr : algebraMap A B ((inv S).hom r) = φ.right.hom r :=
          congrArg (fun k : ((functor (CommRingCat.of A)).obj PEmpty.{u + 1}).right ⟶
            CommRingCat.of B ↦ k r) hw
        change g (r • x) = Extension.Cotangent.val
          ((φ.right.hom r) •
            (Extension.Cotangent.of (g x) :
              (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent))
        let P := Extension.ofSurjective (Algebra.ofId A B) h
        let σ : B → A := P.σ
        change (RingHom.ker φ.right.hom).Cotangent at x
        change g (r • x) = σ (φ.right.hom r) • g x
        have hσ : algebraMap A B (σ (φ.right.hom r)) = φ.right.hom r :=
          P.algebraMap_σ _
        have hs : σ (φ.right.hom r) - (inv S).hom r ∈
            RingHom.ker (algebraMap A B) := by
          change algebraMap A B (σ (φ.right.hom r) - (inv S).hom r) = 0
          rw [map_sub, hσ, hr, sub_self]
        have he := Ideal.Cotangent.smul_eq_zero_of_mem hs (g x)
        rw [sub_smul, sub_eq_zero] at he
        rw [he]
        obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective (RingHom.ker φ.right.hom) x
        rw [← (Ideal.toCotangent _).map_smul]
        simp only [g, Ideal.mapCotangent_toCotangent]
        rw [← (Ideal.toCotangent _).map_smul]
        congr 1
        apply Subtype.ext
        exact map_mul f r x }

/-- `ofBaseHom_kerCotangentToRestrict` is `Ideal.mapCotangent` along the inverse of
`A ⟶ A[∅]`. -/
theorem ofBaseHom_kerCotangentToRestrict_apply
    (h : Function.Surjective (algebraMap A B))
    (x : naiveConormalRestrict (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))))) :
    ofBaseHom_kerCotangentToRestrict h x =
      Ideal.mapCotangent
        (RingHom.ker (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))).right.hom)
        (RingHom.ker (algebraMap A B))
        (RingHom.toIntAlgHom
          (inv ((functor (CommRingCat.of A)).obj PEmpty.{u + 1}).hom).hom)
        ofBase_ker_le_comap x := by
  rfl

/-- The `B`-module map from the naive conormal of `(A ⟶ B)` to `I/I²`. -/
def ofBaseHom_conormalToCotangent
    (h : Function.Surjective (algebraMap A B)) :
    naiveConormal (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))) ⟶
      ModuleCat.of B (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent :=
  ((ModuleCat.extendRestrictScalarsAdj
        (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))).right.hom).homEquiv _ _).symm
    (ofBaseHom_kerCotangentToRestrict h)

/-- Unfolding of `ofBaseHom_conormalToCotangent` through the extension-restriction adjunction. -/
theorem ofBaseHom_conormalToCotangent_eq
    (h : Function.Surjective (algebraMap A B)) :
    ofBaseHom_conormalToCotangent h =
      ((ModuleCat.extendRestrictScalarsAdj
          (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))).right.hom).homEquiv _ _).symm
        (ofBaseHom_kerCotangentToRestrict h) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension of the kernel map along the empty presentation identifies the
conormal module with the cotangent module of the surjective extension. -/
theorem ofBaseHom_conormalToCotangent_isIso
    (h : Function.Surjective (algebraMap A B)) :
    IsIso (ofBaseHom_conormalToCotangent h) := by
  let F := (functor (CommRingCat.of A)).obj PEmpty.{u + 1}
  let S := F.hom
  let φ := ofBaseHom (CommRingCat.of A)
    (Under.mk (CommRingCat.ofHom (algebraMap A B)))
  let J := RingHom.ker φ.right.hom
  let I := RingHom.ker (algebraMap A B)
  have hS : ∀ x : F.right, S ((inv S) x) = x :=
    fun x ↦ congrArg (fun f : F.right ⟶ F.right ↦ f x) (IsIso.inv_hom_id S)
  have hS' : ∀ x : A, (inv S) (S x) = x :=
    fun x ↦ congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of A ↦ f x)
      (IsIso.hom_inv_id S)
  have hw : ∀ a : A, φ.right (S a) = algebraMap A B a :=
    fun a ↦ congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of B ↦ f a) φ.w
  have hIJ : I ≤ J.comap (RingHom.toIntAlgHom S.hom) := by
    intro a ha
    change φ.right (S a) = 0
    exact (hw a).trans ha
  let k := Ideal.mapCotangent I J (RingHom.toIntAlgHom S.hom) hIJ
  let g := ofBaseHom_kerCotangentToRestrict h
  have hg : Function.Bijective g := by
    have hleft : Function.LeftInverse k g := by
      intro x
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective J x
      change k (Ideal.mapCotangent J I _ ofBase_ker_le_comap
        (Ideal.toCotangent J x)) = _
      simp only [k, Ideal.mapCotangent_toCotangent]
      congr 1
      apply Subtype.ext
      exact hS x
    have hright : Function.RightInverse k g := by
      intro x
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective I x
      change Ideal.mapCotangent J I _ ofBase_ker_le_comap
        (k (Ideal.toCotangent I x)) = _
      simp only [k, Ideal.mapCotangent_toCotangent]
      congr 1
      apply Subtype.ext
      exact hS' x
    exact ⟨hleft.injective, hright.surjective⟩
  have hφ : Function.Surjective φ.right.hom := by
    intro b
    obtain ⟨a, rfl⟩ := h b
    exact ⟨S a, hw a⟩
  let M := naiveConormalRestrict (CommRingCat.of A)
    (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1} φ
  let N := ModuleCat.of B (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent
  let adj := ModuleCat.extendRestrictScalarsAdj φ.right.hom
  have hunit (x : M) : ofBaseHom_conormalToCotangent h (adj.unit.app M x) = g x := by
    change ((adj.homEquiv M N) ((adj.homEquiv M N).symm g)) x = g x
    exact congrArg (fun f : M ⟶ (ModuleCat.restrictScalars φ.right.hom).obj N ↦ f x)
      ((adj.homEquiv M N).apply_symm_apply g)
  have ht : Function.Surjective (adj.unit.app M) := by
    letI : Algebra F.right B := φ.right.hom.toAlgebra
    exact TensorProduct.mk_surjective F.right M B hφ
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := ht x
    obtain ⟨y, rfl⟩ := ht y
    exact congrArg (adj.unit.app M) (hg.1 (by simpa only [hunit] using hxy))
  · intro y
    obtain ⟨x, hx⟩ := hg.2 y
    exact ⟨adj.unit.app M x, (hunit x).trans hx⟩

/-- The degree `-1` component of the map from the naive complex of `(A ⟶ B)` to
`I/I²` placed in cohomological degree `-1`. -/
def ofBaseHom_toCotangent_f
    (h : Function.Surjective (algebraMap A B)) :
    (naiveComplex (CommRingCat.of A)
      (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))))).X (-1) ⟶
      ModuleCat.of B (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent :=
  (naiveComplex_X_negOne (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))))).hom ≫
    ofBaseHom_conormalToCotangent h

/-- Incoming differentials of the naive complex of `(A ⟶ B)` vanish after
`ofBaseHom_toCotangent_f`. -/
theorem ofBaseHom_toCotangent_f_comp
    (h : Function.Surjective (algebraMap A B))
    (i : ℤ) (hi : (ComplexShape.up ℤ).Rel i (-1)) :
    (naiveComplex (CommRingCat.of A)
      (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))))).d i (-1) ≫ ofBaseHom_toCotangent_f h = 0 := by
  have hi' : i = -2 := by
    change i + 1 = -1 at hi
    omega
  subst i
  let K := naiveChain (CommRingCat.of A)
    (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
    (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))))
  have hz : IsZero (K.X 2) :=
    (isZero_zero _).of_iso (ChainComplex.mk'XIso _ _ _ _ 0)
  have hz' : IsZero ((K.extend ComplexShape.embeddingDownNat).X (-2)) :=
    hz.of_iso (extendXIso K ComplexShape.embeddingDownNat
      (rfl : ComplexShape.embeddingDownNat.f 2 = -2))
  exact hz'.eq_of_src _ _

/-- The naive complex of `(A ⟶ B)` mapping to the conormal module in degree `-1`. -/
def ofBaseHom_toCotangent
    (h : Function.Surjective (algebraMap A B)) :
    naiveComplex (CommRingCat.of A)
      (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))) ⟶
      (single (ModuleCat.{u} (CommRingCat.of B)) (ComplexShape.up ℤ) (-1)).obj
        (ModuleCat.of B (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent) :=
  mkHomToSingle (ofBaseHom_toCotangent_f h) (ofBaseHom_toCotangent_f_comp h)

set_option backward.isDefEq.respectTransparency false in
/-- For a surjection, `ofBaseHom_toCotangent` is a quasi-isomorphism in degree `-1`. -/
instance ofBaseHom_toCotangent_quasiIsoAt
    (h : Function.Surjective (algebraMap A B)) :
    QuasiIsoAt (ofBaseHom_toCotangent h) (-1) := by
  haveI := ofBaseHom_conormalToCotangent_isIso h
  let F := (functor (CommRingCat.of A)).obj PEmpty.{u + 1}
  let S := F.hom
  let φ := ofBaseHom (CommRingCat.of A)
    (Under.mk (CommRingCat.ofHom (algebraMap A B)))
  have hS : Function.Surjective S.hom := by
    intro x
    exact ⟨(inv S) x,
      congrArg (fun f : F.right ⟶ F.right ↦ f x) (IsIso.inv_hom_id S)⟩
  have hΩ : IsZero (CommRingCat.KaehlerDifferential S) := by
    letI := S.hom.toAlgebra
    haveI := KaehlerDifferential.subsingleton_of_surjective A F.right hS
    change IsZero (ModuleCat.of F.right (KaehlerDifferential A F.right))
    exact ModuleCat.isZero_of_subsingleton _
  have h₀ : IsZero ((naiveComplex (CommRingCat.of A)
      (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1} φ).X 0) :=
    ((ModuleCat.extendScalars φ.right.hom).map_isZero hΩ).of_iso
      (naiveComplex_X_zero _ _ _ φ)
  haveI : IsIso ((ofBaseHom_toCotangent h).f (-1)) := by
    rw [ofBaseHom_toCotangent, mkHomToSingle_f]
    dsimp only [ofBaseHom_toCotangent_f]
    infer_instance
  haveI : Epi ((ofBaseHom_toCotangent h).f (-2)) :=
    (isZero_single_obj_X _ _ _ _ (by decide : (-2 : ℤ) ≠ -1)).epi _
  haveI : Mono ((ofBaseHom_toCotangent h).f 0) := h₀.mono _
  rw [quasiIsoAt_iff' _ (-2) (-1) 0 (by simp) (by simp)]
  dsimp only [shortComplexFunctor']
  exact ShortComplex.quasiIso_of_epi_of_isIso_of_mono _

/-- Identification of `H^{-1}` of the naive complex of `(A ⟶ B)` with `I/I²`. -/
def naiveComplex_ofBaseHom_homology_negOne_iso
    (h : Function.Surjective (algebraMap A B)) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (CommRingCat.of B)) (-1)).obj
      (DerivedCategory.Q.obj (naiveComplex (CommRingCat.of A)
      (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))))))) ≅
      ModuleCat.of B (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (CommRingCat.of B)) (-1)).app
      (naiveComplex (CommRingCat.of A)
      (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))))) ≪≫
    isoOfQuasiIsoAt (ofBaseHom_toCotangent h) (-1) ≪≫
    singleObjHomologySelfIso (ComplexShape.up ℤ) (-1)
      (ModuleCat.of B (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent)

/-- The forward morphism of `naiveComplex_ofBaseHom_homology_negOne_iso` factors through
`homologyFunctorFactors` and `ofBaseHom_toCotangent`. -/
theorem naiveComplex_ofBaseHom_homology_negOne_iso_hom
    (h : Function.Surjective (algebraMap A B)) :
    (naiveComplex_ofBaseHom_homology_negOne_iso h).hom =
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (CommRingCat.of B)) (-1)).hom.app
          (naiveComplex (CommRingCat.of A)
      (Under.mk (CommRingCat.ofHom (algebraMap A B))) PEmpty.{u + 1}
      (ofBaseHom (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B))))) ≫
        homologyMap (ofBaseHom_toCotangent h) (-1) ≫
          (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1)
            (ModuleCat.of B
              (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent)).hom := by
  rfl

/-- Identification of `H^{-1}` of `τ_{≥ -1} L_{B/A}` with `H^{-1}(L_{B/A})`. -/
def truncGE_homology_negOne_iso :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} (CommRingCat.of B)) (-1)).obj
      ((t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (Algebra.cotangentComplex A B)))) ≅
    (Algebra.cotangentComplex A B).homology (-1) :=
  homologyIso
      (DerivedCategory.Q.obj (Algebra.cotangentComplex A B)) (-1) (-1) le_rfl ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (CommRingCat.of B)) (-1)).app
      (Algebra.cotangentComplex A B)

/-- The inverse of `truncGE_homology_negOne_iso` is homology of `truncGEπ` followed by
`homologyFunctorFactors`. -/
theorem truncGE_homology_negOne_iso_inv :
    truncGE_homology_negOne_iso.inv =
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} (CommRingCat.of B)) (-1)).inv.app
          (Algebra.cotangentComplex A B) ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} (CommRingCat.of B)) (-1)).map
          ((t.truncGEπ (-1)).app
            (DerivedCategory.Q.obj (Algebra.cotangentComplex A B))) := by
  rfl

/-- The comparison morphism `I/I² ⟶ H^{-1}(L_{B/A})` induced by `toTruncGE_ofBase`
for the object `(A ⟶ B)` of `C_{B/A}`. -/
def homology_negOne_conormal_comparison
    (h : Function.Surjective (algebraMap A B)) :
    ModuleCat.of B (Extension.ofSurjective (Algebra.ofId A B) h).Cotangent ⟶
      (Algebra.cotangentComplex A B).homology (-1) :=
  (naiveComplex_ofBaseHom_homology_negOne_iso h).inv ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} (CommRingCat.of B)) (-1)).map
      (toTruncGE_ofBase (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))) ≫
    truncGE_homology_negOne_iso.hom

/-- Unfolding of `homology_negOne_conormal_comparison` as the composite of the naive
conormal identification, `toTruncGE_ofBase`, and the truncated homology identification. -/
theorem homology_negOne_conormal_comparison_eq
    (h : Function.Surjective (algebraMap A B)) :
    homology_negOne_conormal_comparison h =
      (naiveComplex_ofBaseHom_homology_negOne_iso h).inv ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} (CommRingCat.of B)) (-1)).map
          (toTruncGE_ofBase (CommRingCat.of A) (Under.mk (CommRingCat.ofHom (algebraMap A B)))) ≫
        truncGE_homology_negOne_iso.hom := by
  rfl

/-- For a surjective algebra map with kernel `I`, the canonical comparison
`I/I² ⟶ H^{-1}(L_{B/A})` induced by the empty polynomial presentation is an isomorphism. -/
@[stacks 08RA]
theorem homology_negOne_iso_of_surjective
    (h : Function.Surjective (algebraMap A B)) :
    IsIso (homology_negOne_conormal_comparison h) :=
  sorry

end

/-- The quotient map `A ⟶ A ⧸ I` is surjective. -/
theorem algebraMap_quotient_surjective {A : Type u} [CommRing A] (I : Ideal A) :
    Function.Surjective (algebraMap A (A ⧸ I)) := by
  exact Ideal.Quotient.mk_surjective

/-- The kernel of `algebraMap A (A ⧸ I)` is `I`. -/
theorem ker_algebraMap_quotient {A : Type u} [CommRing A] (I : Ideal A) :
    RingHom.ker (algebraMap A (A ⧸ I)) = I := by
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Specialization of the degree-zero vanishing to a quotient algebra `A ⧸ I`. -/
theorem quotient_homology_zero_isZero {A : Type u} [CommRing A] (I : Ideal A) :
    IsZero ((Algebra.cotangentComplex A (A ⧸ I)).homology 0) := by
  exact homology_zero_isZero_of_surjective (algebraMap_quotient_surjective I)

set_option backward.isDefEq.respectTransparency false in
/-- Transport of `Extension.ofSurjective.Cotangent` to `I.Cotangent` for a quotient algebra. -/
def quotient_conormalIso {A : Type u} [CommRing A] (I : Ideal A) :
    ModuleCat.of (A ⧸ I)
      (Extension.ofSurjective (Algebra.ofId A (A ⧸ I))
        (algebraMap_quotient_surjective I)).Cotangent ≅
    ModuleCat.of (A ⧸ I) I.Cotangent where
  hom :=
    ModuleCat.ofHom
      { toFun := fun x ↦
          (Ideal.Cotangent.equivOfEq _ _ (ker_algebraMap_quotient I))
            (Extension.Cotangent.val x)
        map_add' := by
          intro x y
          exact map_add _ _ _
        map_smul' := by
          intro r x
          obtain ⟨r, rfl⟩ := algebraMap_quotient_surjective I r
          rw [algebraMap_smul, Extension.Cotangent.val_smul'', map_smul]
          simp only [RingHom.id_apply, algebraMap_smul] }
  inv :=
    ModuleCat.ofHom
      { toFun := fun x ↦
          Extension.Cotangent.of
            ((Ideal.Cotangent.equivOfEq _ _ (ker_algebraMap_quotient I)).symm x)
        map_add' := by
          intro x y
          exact congrArg Extension.Cotangent.of (map_add _ _ _)
        map_smul' := by
          intro r x
          obtain ⟨r, rfl⟩ := algebraMap_quotient_surjective I r
          apply Extension.Cotangent.ext
          simp only [RingHom.id_apply, algebraMap_smul, Extension.Cotangent.val_of,
            Extension.Cotangent.val_smul'', map_smul] }
  hom_inv_id := by
    ext x
    change Extension.Cotangent.of
      ((Ideal.Cotangent.equivOfEq _ _ (ker_algebraMap_quotient I)).symm
        ((Ideal.Cotangent.equivOfEq _ _ (ker_algebraMap_quotient I))
          (Extension.Cotangent.val x))) = x
    rw [(Ideal.Cotangent.equivOfEq _ _ (ker_algebraMap_quotient I)).symm_apply_apply]
    rfl
  inv_hom_id := by
    ext x
    exact (Ideal.Cotangent.equivOfEq _ _ (ker_algebraMap_quotient I)).apply_symm_apply x

/-- The forward morphism of `quotient_conormalIso` applies `Ideal.Cotangent.equivOfEq` of
`ker_algebraMap_quotient`. -/
theorem quotient_conormalIso_apply {A : Type u} [CommRing A] (I : Ideal A)
    (x : (Extension.ofSurjective (Algebra.ofId A (A ⧸ I))
      (algebraMap_quotient_surjective I)).Cotangent) :
    (quotient_conormalIso I).hom x =
      (Ideal.Cotangent.equivOfEq _ _ (ker_algebraMap_quotient I))
        (Extension.Cotangent.val x) := by
  rfl

/-- Specialization of the conormal comparison of a surjection to a quotient algebra `A ⧸ I`. -/
def quotient_homology_negOne_conormal_comparison {A : Type u} [CommRing A] (I : Ideal A) :
    ModuleCat.of (A ⧸ I) I.Cotangent ⟶
      (Algebra.cotangentComplex A (A ⧸ I)).homology (-1) :=
  (quotient_conormalIso I).inv ≫
    homology_negOne_conormal_comparison (algebraMap_quotient_surjective I)

/-- The quotient conormal comparison is an isomorphism. -/
theorem quotient_homology_negOne_isIso {A : Type u} [CommRing A] (I : Ideal A) :
    IsIso (quotient_homology_negOne_conormal_comparison I) := by
  haveI := homology_negOne_iso_of_surjective (algebraMap_quotient_surjective I)
  unfold quotient_homology_negOne_conormal_comparison
  infer_instance

end Algebra.CotangentComplex
