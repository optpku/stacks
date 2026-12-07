module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Coproducts
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Coproducts and lower truncation

Exact coproducts in the abelian category imply that homology and lower
truncation preserve coproducts in its derived category. For a triangulated
functor with a finite upper cohomological amplitude, this reduces the
coproduct comparison to uniformly bounded-below families.

The amplitude assumption concerns all objects bounded above; no coproduct
preservation for unbounded families is assumed. Establishing this amplitude
from vanishing of higher derived functors is a separate input.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DerivedCategory DerivedCategory.TStructure

noncomputable section

universe w w' v v' u u' uJ

namespace CategoryTheory.DerivedCategory.Coproduct

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
variable {J : Type uJ}

/-- Exact coproducts are preserved by every derived homology functor. -/
instance homology_preservesCoproducts_of_exact
    [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A] (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (homologyFunctor A n) := by
  classical
  constructor
  intro F
  let K : J → CochainComplex A ℤ := fun j ↦ Q.objPreimage (F.obj (Discrete.mk j))
  let H := homologyFunctor A n
  letI : PreservesColimit (Discrete.functor K) (Q ⋙ H) :=
    preservesColimit_of_natIso (Discrete.functor K) (homologyFunctorFactors A n).symm
  let hc := colimit.isColimit (Discrete.functor K)
  letI : PreservesColimit (Discrete.functor K ⋙ Q) H :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves Q hc) (isColimitOfPreserves (Q ⋙ H) hc)
  exact preservesColimit_of_iso_diagram H
    (show Discrete.functor K ⋙ Q ≅ F from
      Discrete.natIso fun j ↦ Q.objObjPreimageIso (F.obj j))

/-- The comparison commutes with a family of maps. -/
theorem sigmaComparison_naturality
    {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y : J → C} [HasCoproduct X] [HasCoproduct Y]
    [HasCoproduct (fun j ↦ F.obj (X j))] [HasCoproduct (fun j ↦ F.obj (Y j))]
    (f : ∀ j, X j ⟶ Y j) :
    sigmaComparison F X ≫ F.map (Limits.Sigma.map f) =
      Limits.Sigma.map (fun j ↦ F.map (f j)) ≫ sigmaComparison F Y := by
  apply Sigma.hom_ext
  intro j
  simp only [ι_comp_sigmaComparison_assoc, Sigma.ι_map_assoc,
    ι_comp_sigmaComparison, ← F.map_comp, Sigma.ι_map]

/-- A coproduct of zero objects is zero, including the empty coproduct. -/
theorem isZero_sigma {C : Type*} [Category* C] [HasZeroMorphisms C]
    (X : J → C) [HasCoproduct X] (hX : ∀ j, IsZero (X j)) : IsZero (∐ X) := by
  apply (IsZero.iff_id_eq_zero _).2
  apply Sigma.hom_ext
  intro j
  exact (hX j).eq_of_src _ _

section Exact

variable [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]

/-- A uniform lower bound is closed under exact coproducts. -/
theorem isGE_sigma (K : J → DerivedCategory A) (a : ℤ)
    (hK : ∀ j, (K j).IsGE a) : (∐ K).IsGE a := by
  rw [isGE_iff]
  intro n hn
  exact (isZero_sigma (fun j ↦ (homologyFunctor A n).obj (K j))
    (fun j ↦ (isGE_iff _ _).mp (hK j) n hn)).of_iso
      (asIso (sigmaComparison (homologyFunctor A n) K)).symm

/-- A uniform upper bound is closed under exact coproducts. -/
theorem isLE_sigma (K : J → DerivedCategory A) (a : ℤ)
    (hK : ∀ j, (K j).IsLE a) : (∐ K).IsLE a := by
  rw [isLE_iff]
  intro n hn
  exact (isZero_sigma (fun j ↦ (homologyFunctor A n).obj (K j))
    (fun j ↦ (isLE_iff _ _).mp (hK j) n hn)).of_iso
      (asIso (sigmaComparison (homologyFunctor A n) K)).symm

/-- Homology detects a coproduct of maps degree by degree. -/
theorem homology_sigmaMap_isIso {K L : J → DerivedCategory A}
    (f : ∀ j, K j ⟶ L j) (n : ℤ)
    (hf : ∀ j, IsIso ((homologyFunctor A n).map (f j))) :
    IsIso ((homologyFunctor A n).map (Limits.Sigma.map f)) := by
  let H := homologyFunctor A n
  letI : ∀ j, IsIso (H.map (f j)) := hf
  haveI : IsIso (Limits.Sigma.map (fun j ↦ H.map (f j))) := by
    change IsIso (Limits.Sigma.mapIso (fun j ↦ asIso (H.map (f j)))).hom
    infer_instance
  haveI : IsIso (sigmaComparison H K ≫ H.map (Limits.Sigma.map f)) := by
    rw [sigmaComparison_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_left (sigmaComparison H K) _

/-- The lower-truncation comparison commutes with the canonical projections. -/
theorem truncGE_sigmaComparison_projection (K : J → DerivedCategory A) (a : ℤ) :
    Limits.Sigma.map (fun j ↦ (t.truncGEπ a).app (K j)) ≫
        sigmaComparison (t.truncGE a) K = (t.truncGEπ a).app (∐ K) := by
  apply Sigma.hom_ext
  intro j
  simp only [Sigma.ι_map_assoc, ι_comp_sigmaComparison]
  exact ((t.truncGEπ a).naturality (Sigma.ι K j)).symm

/-- Lower truncation preserves exact coproducts. The isomorphism is the
specified coproduct comparison, not an arbitrarily chosen isomorphism. -/
theorem truncGE_sigmaComparison_isIso (K : J → DerivedCategory A) (a : ℤ) :
    IsIso (sigmaComparison (t.truncGE a) K) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  by_cases hn : a ≤ n
  · haveI := homology_sigmaMap_isIso
      (fun j ↦ (t.truncGEπ a).app (K j)) n
      (fun j ↦ TruncGE.homologyMap_isIso (K j) a n hn)
    have he := congrArg ((homologyFunctor A n).map)
      (truncGE_sigmaComparison_projection K a)
    rw [Functor.map_comp] at he
    haveI : IsIso ((homologyFunctor A n).map
        (Limits.Sigma.map (fun j ↦ (t.truncGEπ a).app (K j))) ≫
          (homologyFunctor A n).map (sigmaComparison (t.truncGE a) K)) := by
      rw [he]
      exact TruncGE.homologyMap_isIso (∐ K) a n hn
    exact IsIso.of_isIso_comp_left
      ((homologyFunctor A n).map (Limits.Sigma.map (fun j ↦ (t.truncGEπ a).app (K j))))
      ((homologyFunctor A n).map (sigmaComparison (t.truncGE a) K))
  · haveI := isGE_sigma (fun j ↦ (t.truncGE a).obj (K j)) a
      (fun _ ↦ inferInstance)
    exact (DerivedCategory.isZero_of_isGE _ a n (by omega)).isIso
      (DerivedCategory.isZero_of_isGE _ a n (by omega)) _

instance truncGE_preservesCoproducts (a : ℤ) :
    PreservesColimitsOfShape (Discrete J) (t.truncGE (C := DerivedCategory A) a) := by
  letI (K : J → DerivedCategory A) :
      IsIso (sigmaComparison (t.truncGE a) K) := truncGE_sigmaComparison_isIso K a
  letI (K : J → DerivedCategory A) : PreservesColimit (Discrete.functor K) (t.truncGE a) :=
    PreservesCoproduct.of_iso_comparison _ _
  exact preservesColimitsOfShape_of_discrete _

end Exact

section FiniteAmplitude

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
variable (F : DerivedCategory A ⥤ DerivedCategory B)
variable [F.CommShift ℤ] [F.IsTriangulated]

/-- Finite upper amplitude makes the lower truncation projection invisible in
degree `p` as soon as `a + d ≤ p`. This is the `htrunc` needed for unbounded
coproduct reduction; no lower bound on `K` is required. -/
theorem homology_map_truncGEπ_isIso_of_amplitude
    (d : ℤ)
    (hupper : ∀ (L : DerivedCategory A) (b : ℤ), L.IsLE b → (F.obj L).IsLE (b + d))
    (K : DerivedCategory A) (a p : ℤ) (hp : a + d ≤ p) :
    IsIso ((homologyFunctor B p).map (F.map ((t.truncGEπ a).app K))) := by
  let T := F.mapTriangle.obj ((t.triangleLTGE a).obj K)
  have hT : T ∈ distTriang _ :=
    F.map_distinguished _ (t.triangleLTGE_distinguished a K)
  haveI : (F.obj ((t.truncLT a).obj K)).IsLE (a - 1 + d) :=
    hupper _ _ inferInstance
  have h₀ := DerivedCategory.isZero_of_isLE
    (F.obj ((t.truncLT a).obj K)) (a - 1 + d) p (by omega)
  have h₁ := DerivedCategory.isZero_of_isLE
    (F.obj ((t.truncLT a).obj K)) (a - 1 + d) (p + 1) (by omega)
  haveI : Mono ((homologyFunctor B p).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT p).2 (h₀.eq_of_src _ _)
  haveI : Epi ((homologyFunctor B p).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T hT p (p + 1)).2 (h₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi ((homologyFunctor B p).map T.mor₂)

variable [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]
variable [HasCoproductsOfShape J B] [HasExactColimitsOfShape (Discrete J) B]

set_option backward.isDefEq.respectTransparency false in
/-- Under finite upper amplitude, preservation for uniformly bounded-below
families implies preservation for an arbitrary, possibly unbounded family. -/
theorem sigmaComparison_isIso_of_boundedBelow_of_amplitude
    (d : ℤ)
    (hupper : ∀ (L : DerivedCategory A) (b : ℤ), L.IsLE b → (F.obj L).IsLE (b + d))
    (hbelow : ∀ (L : J → DerivedCategory A) (a : ℤ),
      (∀ j, (L j).IsGE a) → IsIso (sigmaComparison F L))
    (K : J → DerivedCategory A) : IsIso (sigmaComparison F K) := by
  rw [DerivedCategory.isIso_iff]
  intro p
  let a := p - d
  let L : J → DerivedCategory A := fun j ↦ (t.truncGE a).obj (K j)
  let π : ∀ j, K j ⟶ L j := fun j ↦ (t.truncGEπ a).app (K j)
  let H := homologyFunctor B p
  have hπ : Limits.Sigma.map π ≫ sigmaComparison (t.truncGE a) K =
      (t.truncGEπ a).app (∐ K) := truncGE_sigmaComparison_projection K a
  haveI : IsIso (sigmaComparison F L) := hbelow L a (fun _ ↦ inferInstance)
  haveI : IsIso (sigmaComparison (t.truncGE a) K) :=
    truncGE_sigmaComparison_isIso K a
  haveI : IsIso (H.map (Limits.Sigma.map (fun j ↦ F.map (π j)))) :=
    homology_sigmaMap_isIso (fun j ↦ F.map (π j)) p
      (fun j ↦ homology_map_truncGEπ_isIso_of_amplitude F d hupper (K j) a p (by dsimp [a]; omega))
  haveI : IsIso (H.map (F.map (Limits.Sigma.map π))) := by
    haveI : IsIso (H.map (F.map (Limits.Sigma.map π)) ≫
        H.map (F.map (sigmaComparison (t.truncGE a) K))) := by
      rw [← H.map_comp, ← F.map_comp, hπ]
      exact homology_map_truncGEπ_isIso_of_amplitude F d hupper (∐ K) a p
        (by dsimp [a]; omega)
    exact IsIso.of_isIso_comp_right _ (H.map (F.map (sigmaComparison (t.truncGE a) K)))
  have he := congrArg H.map (sigmaComparison_naturality F π)
  rw [Functor.map_comp, Functor.map_comp] at he
  haveI : IsIso (H.map (sigmaComparison F K) ≫ H.map (F.map (Limits.Sigma.map π))) := by
    rw [he]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (H.map (F.map (Limits.Sigma.map π)))

/-- The shape-wise version of the finite-amplitude truncation reduction. -/
theorem preservesCoproducts_of_boundedBelow_of_amplitude
    (d : ℤ)
    (hupper : ∀ (L : DerivedCategory A) (b : ℤ), L.IsLE b → (F.obj L).IsLE (b + d))
    (hbelow : ∀ (L : J → DerivedCategory A) (a : ℤ),
      (∀ j, (L j).IsGE a) → IsIso (sigmaComparison F L)) :
    PreservesColimitsOfShape (Discrete J) F := by
  letI (K : J → DerivedCategory A) : IsIso (sigmaComparison F K) :=
    sigmaComparison_isIso_of_boundedBelow_of_amplitude F d hupper hbelow K
  letI (K : J → DerivedCategory A) : PreservesColimit (Discrete.functor K) F :=
    PreservesCoproduct.of_iso_comparison F K
  exact preservesColimitsOfShape_of_discrete F

end FiniteAmplitude

end CategoryTheory.DerivedCategory.Coproduct
