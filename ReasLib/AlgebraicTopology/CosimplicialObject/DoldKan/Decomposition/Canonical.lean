module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.NormalizedComparison
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.MooreComparison
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Decomposition.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Split
public import ReasLib.Algebra.Homology.HomologicalComplex.Biproduct
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical Dold--Kan normalized--degenerate decomposition

This leaf packages the canonical Dold--Kan degenerate and normalized functors into the alternating
coface complex and records their projector identities.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A]

section Data

variable [Preadditive A]
  [hI : HasImages (ChainComplex Aᵒᵖ ℕ)]
  [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]
  [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]
  [hC : HasCokernels (CochainComplex A ℕ)]
  [HasBinaryBiproducts A]

include hI hE hM hC

namespace DoldKan.degenerate.transported.decomposition

/-- The canonical comparison from degenerate and normalized summands. -/
@[stacks 019I "canonical degenerate-normalized comparison"]
def toAlternating :
    (DoldKan.degenerate.functor (A := A)) ⊞ DoldKan.degenerate.normalized.transported.functor (A := A) ⟶
      alternatingCofaceMapComplex A :=
  biprod.desc DoldKan.degenerate.ι.natTrans DoldKan.degenerate.normalized.transported.ι.natTrans

/-- The canonical projection onto the two Dold--Kan summands. -/
@[stacks 019I "canonical degenerate-normalized projection"]
def fromAlternating :
    alternatingCofaceMapComplex A ⟶
      (DoldKan.degenerate.functor (A := A)) ⊞ DoldKan.degenerate.normalized.transported.functor (A := A) :=
  biprod.lift DoldKan.degenerate.ρ.natTrans DoldKan.degenerate.normalized.transported.π.natTrans

/-- The degenerate coordinate of the canonical comparison. -/
@[reassoc, stacks 019I "canonical degenerate coordinate formula"]
theorem toAlternating.inl_app (U : CosimplicialObject A) :
    ((biprod.inl : DoldKan.degenerate.functor (A := A) ⟶
        (DoldKan.degenerate.functor (A := A)) ⊞ DoldKan.degenerate.normalized.transported.functor (A := A)).app U) ≫
      (toAlternating (A := A)).app U = DoldKan.degenerate.ι U := by
  exact congrArg (fun f : DoldKan.degenerate.functor (A := A) ⟶ alternatingCofaceMapComplex A => f.app U) (biprod.inl_desc _ _)

/-- The normalized coordinate of the canonical comparison. -/
@[reassoc, stacks 019I "canonical normalized coordinate formula"]
theorem toAlternating.inr_app (U : CosimplicialObject A) :
    ((biprod.inr : DoldKan.degenerate.normalized.transported.functor (A := A) ⟶
        (DoldKan.degenerate.functor (A := A)) ⊞ DoldKan.degenerate.normalized.transported.functor (A := A)).app U) ≫
      (toAlternating (A := A)).app U = DoldKan.degenerate.normalized.transported.ι U := by
  exact congrArg (fun f : DoldKan.degenerate.normalized.transported.functor (A := A) ⟶ alternatingCofaceMapComplex A => f.app U) (biprod.inr_desc _ _)

/-- The degenerate coordinate of the canonical projection. -/
@[reassoc, stacks 019I "canonical degenerate projection coordinate formula"]
theorem fromAlternating.app_fst (U : CosimplicialObject A) :
    (fromAlternating (A := A)).app U ≫
      ((biprod.fst : (DoldKan.degenerate.functor (A := A)) ⊞
          DoldKan.degenerate.normalized.transported.functor (A := A) ⟶ DoldKan.degenerate.functor (A := A)).app U) =
      DoldKan.degenerate.ρ U := by
  exact congrArg (fun f : alternatingCofaceMapComplex A ⟶ DoldKan.degenerate.functor (A := A) => f.app U) (biprod.lift_fst _ _)

/-- The normalized coordinate of the canonical projection. -/
@[reassoc, stacks 019I "canonical normalized projection coordinate formula"]
theorem fromAlternating.app_snd (U : CosimplicialObject A) :
    (fromAlternating (A := A)).app U ≫
      ((biprod.snd : (DoldKan.degenerate.functor (A := A)) ⊞
          DoldKan.degenerate.normalized.transported.functor (A := A) ⟶ DoldKan.degenerate.normalized.transported.functor (A := A)).app U) =
      DoldKan.degenerate.normalized.transported.π U := by
  exact congrArg (fun f : alternatingCofaceMapComplex A ⟶ DoldKan.degenerate.normalized.transported.functor (A := A) => f.app U) (biprod.lift_snd _ _)

/-- The canonical comparison followed by projection is the identity. -/
@[stacks 019I "canonical degenerate-normalized comparison inverse law"]
theorem to_comp_from : toAlternating (A := A) ≫ fromAlternating (A := A) = 𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  all_goals
    simp only [toAlternating, fromAlternating, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      Category.id_comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd]
    apply NatTrans.ext
    funext U
  · exact DoldKan.degenerate.ι_comp_ρ U
  · exact DoldKan.degenerate.normalized.transported.degenerate_ι_comp_π U
  · change DoldKan.degenerate.normalized.transported.ι U ≫ DoldKan.degenerate.ρ U = 0
    apply (cancel_epi (DoldKan.degenerate.normalized.transported.π U)).mp
    rw [comp_zero, ← Category.assoc, DoldKan.degenerate.normalized.transported.π_comp_ι]
    dsimp [DoldKan.degenerate.normalized.transported.complement]
    rw [Preadditive.sub_comp, Category.id_comp, DoldKan.degenerate.projector_comp_ρ,
      sub_self]
  · exact DoldKan.degenerate.normalized.transported.ι_comp_π U

/-- The canonical projection followed by comparison is the identity. -/
@[stacks 019I "canonical degenerate-normalized projection inverse law"]
theorem from_comp_to : fromAlternating (A := A) ≫ toAlternating (A := A) = 𝟙 _ := by
  rw [fromAlternating, toAlternating, biprod.lift_desc]
  apply NatTrans.ext
  funext U
  change DoldKan.degenerate.projector U +
    DoldKan.degenerate.normalized.transported.π U ≫ DoldKan.degenerate.normalized.transported.ι U = 𝟙 _
  rw [DoldKan.degenerate.normalized.transported.π_comp_ι]
  dsimp only [DoldKan.degenerate.normalized.transported.complement, DoldKan.degenerate.projector]
  rw [sub_eq_add_neg, add_left_comm, add_neg_cancel, add_zero]

/-- The canonical Dold--Kan decomposition is an isomorphism. -/
@[stacks 019I "canonical degenerate-normalized decomposition"]
def iso :
    (DoldKan.degenerate.functor (A := A)) ⊞ DoldKan.degenerate.normalized.transported.functor (A := A) ≅
      alternatingCofaceMapComplex A where
  hom := toAlternating (A := A)
  inv := fromAlternating (A := A)
  hom_inv_id := to_comp_from (A := A)
  inv_hom_id := from_comp_to (A := A)

/-- The forward map of the canonical decomposition. -/
@[simp, stacks 019I "canonical degenerate-normalized decomposition forward map"]
theorem iso.hom_eq : (iso (A := A)).hom = toAlternating (A := A) := by rfl

/-- The inverse map of the canonical decomposition. -/
@[simp, stacks 019I "canonical degenerate-normalized decomposition inverse map"]
theorem iso.inv_eq : (iso (A := A)).inv = fromAlternating (A := A) := by rfl

/-- The source-oriented form of the canonical decomposition. -/
@[stacks 019I "source-oriented canonical degenerate-normalized splitting"]
def splitting : alternatingCofaceMapComplex A ≅
    (DoldKan.degenerate.functor (A := A)) ⊞ DoldKan.degenerate.normalized.transported.functor (A := A) :=
  (iso (A := A)).symm

/-- The forward map of the canonical splitting. -/
@[simp, stacks 019I "canonical splitting forward map"]
theorem splitting.hom_eq : (splitting (A := A)).hom = fromAlternating (A := A) := by rfl

/-- The inverse map of the canonical splitting. -/
@[simp, stacks 019I "canonical splitting inverse map"]
theorem splitting.inv_eq : (splitting (A := A)).inv = toAlternating (A := A) := by rfl

namespace normalized

/-- The canonical degenerate projection annihilates the normalized image. -/
@[reassoc, stacks 019I "canonical degenerate projection annihilates normalized image"]
theorem inclusion_comp_projection (U : CosimplicialObject A) :
    DoldKan.degenerate.normalized.transported.ι (A := A) U ≫ DoldKan.degenerate.ρ (A := A) U = 0 := by
  apply (cancel_epi (DoldKan.degenerate.normalized.transported.π U)).mp
  rw [comp_zero, ← Category.assoc, DoldKan.degenerate.normalized.transported.π_comp_ι]
  dsimp [DoldKan.degenerate.normalized.transported.complement]
  rw [Preadditive.sub_comp, Category.id_comp, DoldKan.degenerate.projector_comp_ρ,
    sub_self]

end normalized

/-- The canonical degenerate and normalized projectors sum to the identity. -/
@[stacks 019I "canonical degenerate-normalized projector decomposition"]
theorem projector_sum (U : CosimplicialObject A) :
    DoldKan.degenerate.ρ (A := A) U ≫ DoldKan.degenerate.ι (A := A) U +
        DoldKan.degenerate.normalized.transported.π (A := A) U ≫ DoldKan.degenerate.normalized.transported.ι (A := A) U =
      𝟙 ((alternatingCofaceMapComplex A).obj U) := by
  rw [DoldKan.degenerate.normalized.transported.π_comp_ι]
  dsimp only [DoldKan.degenerate.normalized.transported.complement, DoldKan.degenerate.projector]
  rw [sub_eq_add_neg, add_left_comm, add_neg_cancel, add_zero]

end DoldKan.degenerate.transported.decomposition

end Data

section QuasiIso

variable [Abelian A]

namespace DoldKan.degenerate.normalized.transported.π

/-- The canonical normalized quotient is a quasi-isomorphism in an Abelian target. -/
@[stacks 019I "canonical normalized quotient quasi-isomorphism"]
instance quasiIso (U : CosimplicialObject A) :
    QuasiIso (DoldKan.degenerate.normalized.transported.π (A := A) U) := by
  let e := DoldKan.degenerate.normalized.transported.comparison.iso U
  haveI : QuasiIso (normalizedCochainComplex.π U) :=
    normalizedCochainComplex.π.quasiIso U
  haveI : QuasiIso e.hom := inferInstance
  rw [← DoldKan.degenerate.normalized.transported.comparison.π_comp_iso U]
  infer_instance

end DoldKan.degenerate.normalized.transported.π

end QuasiIso

end CategoryTheory.CosimplicialObject

namespace CategoryTheory.CosimplicialObject.DoldKan.sourceNormalized.summand

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The actual degenerate summand of the source quotient, as the kernel of its projection. -/
def functor : CosimplicialObject A ⥤ CochainComplex A ℕ :=
  kernel (degenerate.normalized.π.natTrans (A := A))

def ι.natTrans : functor (A := A) ⟶ alternatingCofaceMapComplex A :=
  kernel.ι (degenerate.normalized.π.natTrans (A := A))

/-- The complementary source projector factors through the actual kernel. -/
def ρ.natTrans : alternatingCofaceMapComplex A ⟶ functor (A := A) :=
  kernel.lift (degenerate.normalized.π.natTrans (A := A))
    (𝟙 _ - degenerate.normalized.π.natTrans ≫ degenerate.normalized.ι.natTrans) (by
      simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        degenerate.normalized.ι.natTrans_comp_π, Category.comp_id, sub_self])

def ι (U : CosimplicialObject A) : functor.obj U ⟶ (alternatingCofaceMapComplex A).obj U :=
  (ι.natTrans (A := A)).app U

def ρ (U : CosimplicialObject A) : (alternatingCofaceMapComplex A).obj U ⟶ functor.obj U :=
  (ρ.natTrans (A := A)).app U

@[reassoc] theorem ρ_comp_ι (U : CosimplicialObject A) :
    ρ U ≫ ι U = 𝟙 _ - degenerate.normalized.projector U := by
  have h : ρ.natTrans (A := A) ≫ ι.natTrans =
      𝟙 _ - degenerate.normalized.π.natTrans ≫ degenerate.normalized.ι.natTrans :=
    kernel.lift_ι (degenerate.normalized.π.natTrans (A := A)) _ _
  exact NatTrans.congr_app h U

@[reassoc (attr := simp)] theorem ι_comp_π (U : CosimplicialObject A) :
    ι U ≫ degenerate.normalized.π U = 0 :=
  NatTrans.congr_app (kernel.condition (degenerate.normalized.π.natTrans (A := A))) U

@[reassoc] theorem ι_comp_ρ (U : CosimplicialObject A) : ι U ≫ ρ U = 𝟙 _ := by
  have h : ι.natTrans (A := A) ≫ ρ.natTrans ≫ ι.natTrans = ι.natTrans := by
    change kernel.ι _ ≫ (kernel.lift _ _ _ ≫ kernel.ι _) = kernel.ι _
    rw [kernel.lift_ι]
    simp only [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      kernel.condition, zero_comp, sub_zero]
  have hi : ι.natTrans (A := A) ≫ ρ.natTrans = 𝟙 _ := by
    haveI : Mono (ι.natTrans (A := A)) :=
      inferInstanceAs (Mono (kernel.ι (degenerate.normalized.π.natTrans (A := A))))
    apply (cancel_mono (ι.natTrans (A := A))).1
    simpa only [Category.assoc, Category.id_comp] using h
  exact NatTrans.congr_app hi U

@[reassoc] theorem normalized_ι_comp_ρ (U : CosimplicialObject A) :
    degenerate.normalized.ι U ≫ ρ U = 0 := by
  have h : degenerate.normalized.ι.natTrans (A := A) ≫ ρ.natTrans = 0 := by
    haveI : Mono (ι.natTrans (A := A)) :=
      inferInstanceAs (Mono (kernel.ι (degenerate.normalized.π.natTrans (A := A))))
    apply (cancel_mono (ι.natTrans (A := A))).1
    rw [Category.assoc]
    change degenerate.normalized.ι.natTrans ≫ (kernel.lift _ _ _ ≫ kernel.ι _) = _
    rw [kernel.lift_ι]
    simp only [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      degenerate.normalized.ι.natTrans_comp_π, Category.id_comp, sub_self, zero_comp]
  exact NatTrans.congr_app h U

end CategoryTheory.CosimplicialObject.DoldKan.sourceNormalized.summand

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.decomposition

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The actual source pair uses mathlib's proved pointwise biproduct data. The historical
Preadditive layer above retains its original instance. -/
private theorem sourceFunctorHasBinaryBiproduct :
    HasBinaryBiproduct (sourceNormalized.summand.functor (A := A)) (normalized.functor (A := A)) := by
  letI : HasBinaryBiproducts (CochainComplex A ℕ) :=
    CategoryTheory.Abelian.hasBinaryBiproducts
  exact ⟨⟨CategoryTheory.Limits.pointwiseBinaryBiproductData
    (sourceNormalized.summand.functor (A := A)) (normalized.functor (A := A))⟩⟩

attribute [local instance 2000] sourceFunctorHasBinaryBiproduct

/-- The source degenerate and normalized coordinates give the alternating complex. -/
def toAlternating :
    sourceNormalized.summand.functor (A := A) ⊞ normalized.functor ⟶
      alternatingCofaceMapComplex A :=
  biprod.desc sourceNormalized.summand.ι.natTrans normalized.ι.natTrans

def fromAlternating : alternatingCofaceMapComplex A ⟶
    sourceNormalized.summand.functor (A := A) ⊞ normalized.functor :=
  biprod.lift sourceNormalized.summand.ρ.natTrans normalized.π.natTrans

@[reassoc] theorem toAlternating.inl_app (U : CosimplicialObject A) :
    ((biprod.inl : sourceNormalized.summand.functor (A := A) ⟶
      sourceNormalized.summand.functor ⊞ normalized.functor).app U) ≫
      (toAlternating (A := A)).app U = sourceNormalized.summand.ι U :=
  NatTrans.congr_app (biprod.inl_desc sourceNormalized.summand.ι.natTrans
    normalized.ι.natTrans) U

@[reassoc] theorem toAlternating.inr_app (U : CosimplicialObject A) :
    ((biprod.inr : normalized.functor (A := A) ⟶
      sourceNormalized.summand.functor ⊞ normalized.functor).app U) ≫
      (toAlternating (A := A)).app U = normalized.ι U :=
  NatTrans.congr_app (biprod.inr_desc sourceNormalized.summand.ι.natTrans
    normalized.ι.natTrans) U

@[reassoc] theorem fromAlternating.app_fst (U : CosimplicialObject A) :
    (fromAlternating (A := A)).app U ≫
      ((biprod.fst : sourceNormalized.summand.functor (A := A) ⊞ normalized.functor ⟶
        sourceNormalized.summand.functor).app U) = sourceNormalized.summand.ρ U :=
  NatTrans.congr_app (biprod.lift_fst sourceNormalized.summand.ρ.natTrans
    normalized.π.natTrans) U

/-- The normalized coordinate is the actual source quotient map. -/
@[reassoc] theorem fromAlternating.app_snd (U : CosimplicialObject A) :
    (fromAlternating (A := A)).app U ≫
      ((biprod.snd : sourceNormalized.summand.functor (A := A) ⊞ normalized.functor ⟶
        normalized.functor).app U) = normalized.π U :=
  NatTrans.congr_app (biprod.lift_snd sourceNormalized.summand.ρ.natTrans
    normalized.π.natTrans) U

theorem to_comp_from : toAlternating (A := A) ≫ fromAlternating = 𝟙 _ := by
  apply biprod.hom_ext' <;> apply biprod.hom_ext
  all_goals
    simp only [toAlternating, fromAlternating, biprod.inl_desc_assoc,
      biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, biprod.lift_snd,
      Category.id_comp, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd]
    apply NatTrans.ext
    funext U
  · exact sourceNormalized.summand.ι_comp_ρ U
  · exact sourceNormalized.summand.ι_comp_π U
  · exact sourceNormalized.summand.normalized_ι_comp_ρ U
  · exact normalized.ι_comp_π U

/-- The complementary source projectors sum to the identity. -/
theorem projector_sum (U : CosimplicialObject A) :
    sourceNormalized.summand.ρ U ≫ sourceNormalized.summand.ι U +
      normalized.π U ≫ normalized.ι U = 𝟙 _ := by
  rw [sourceNormalized.summand.ρ_comp_ι, normalized.π_comp_ι, sub_add_cancel]

theorem from_comp_to : fromAlternating (A := A) ≫ toAlternating = 𝟙 _ := by
  rw [fromAlternating, toAlternating, biprod.lift_desc]
  apply NatTrans.ext
  funext U
  exact projector_sum U

def iso : sourceNormalized.summand.functor (A := A) ⊞ normalized.functor ≅
    alternatingCofaceMapComplex A where
  hom := toAlternating
  inv := fromAlternating
  hom_inv_id := to_comp_from
  inv_hom_id := from_comp_to

/-- The source splitting uses its actual kernel and its actual quotient projection. -/
def splitting : alternatingCofaceMapComplex A ≅
    sourceNormalized.summand.functor (A := A) ⊞ normalized.functor := iso.symm

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.decomposition

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.π

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The actual source projection is a quasi-isomorphism, via the signed reversal comparison. -/
instance quasiIso (U : CosimplicialObject A) : QuasiIso (normalized.π U) := by
  have hm (V : CosimplicialObject A) : QuasiIso (normalizedMooreCochainComplex.π V) := by
    rw [← normalizedCochainComplex.comparison.π_comp_toMoore V]
    change QuasiIso (normalizedCochainComplex.π V ≫
      (normalizedCochainComplex.comparison.iso V).inv)
    infer_instance
  haveI := hm (reversal.obj U)
  haveI : QuasiIso (normalized.π U ≫ (moore.iso U).hom) := by
    rw [moore.π_comp_iso_hom]
    infer_instance
  exact _root_.quasiIso_of_comp_right (normalized.π U) (moore.iso U).hom

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized.π
