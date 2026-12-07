module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-isomorphisms and K-flat tensor factors

@stack 06Y0
@stack 06YP
@stack 06YT

This file contains the two tensor invariance statements used by K-flat derived-functor
constructions.  The first fixes a K-flat right factor.  The second uses K-flat resolutions to
allow an arbitrary left factor while varying the right factor between K-flat complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe u v

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CochainComplex.IsKFlat

section TensorSingle

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

open HomologicalComplex

/-- The degree-zero complex used in the termwise tensor comparison. -/
abbrev singleZero (N : C) : CochainComplex C ℤ :=
  (HomologicalComplex.single C (up ℤ) 0).obj N

variable (K : CochainComplex C ℤ) (N : C)
variable [HomologicalComplex.HasTensor K (singleZero N)]

/-- Collapse the tensor totalization onto its summand with right degree zero. -/
def tensorSingleZeroCollapse (n : ℤ) :
    (HomologicalComplex.tensorObj K (singleZero N)).X n ⟶ K.X n ⊗ N :=
  mapBifunctorDesc (fun p q h ↦ if hq : q = 0 then by
    subst q
    have hp : p = n := by simpa [ComplexShape.π] using h
    subst p
    exact K.X n ◁ (singleObjXSelf (up ℤ) 0 N).hom
  else 0)

/-- Include the only surviving summand. This is the explicit inverse component. -/
def tensorSingleZeroInclusion (n : ℤ) :
    K.X n ⊗ N ⟶ (HomologicalComplex.tensorObj K (singleZero N)).X n :=
  K.X n ◁ (singleObjXSelf (up ℤ) 0 N).inv ≫
    ιTensorObj K (singleZero N) n 0 n (add_zero n)

lemma tensorSingleZeroInclusion_collapse (n : ℤ) :
    tensorSingleZeroInclusion K N n ≫ tensorSingleZeroCollapse K N n = 𝟙 _ := by
  simp [tensorSingleZeroInclusion, tensorSingleZeroCollapse, singleZero, ιTensorObj]

lemma tensorSingleZeroCollapse_inclusion (n : ℤ) :
    tensorSingleZeroCollapse K N n ≫ tensorSingleZeroInclusion K N n = 𝟙 _ := by
  apply mapBifunctor.hom_ext
  intro p q h
  by_cases hq : q = 0
  · subst q
    have hp : p = n := by simpa [ComplexShape.π] using h
    subst p
    simp [tensorSingleZeroCollapse, tensorSingleZeroInclusion, singleZero, ιTensorObj]
  · exact ((tensorLeft (K.X p)).map_isZero
      (isZero_single_obj_X (up ℤ) 0 N q hq)).eq_of_src _ _

/-- The right differential contribution vanishes because the single complex has zero
differential; this also applies to unbounded complexes indexed by the integers. -/
lemma tensorSingleZero_d₂ (p q n : ℤ) :
    mapBifunctor.d₂ K (singleZero N) (curriedTensor C) (up ℤ) p q n = 0 := by
  by_cases h₁ : (up ℤ).Rel q ((up ℤ).next q)
  · by_cases h₂ : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (p, (up ℤ).next q) = n
    · rw [mapBifunctor.d₂_eq _ _ _ _ _ h₁ _ h₂]
      simp [singleZero]
    · rw [mapBifunctor.d₂_eq_zero' _ _ _ _ _ h₁ _ h₂]
  · rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h₁]

lemma tensorSingleZeroInclusion_comm (i j : ℤ) (hij : (up ℤ).Rel i j) :
    tensorSingleZeroInclusion K N i ≫ (HomologicalComplex.tensorObj K (singleZero N)).d i j =
      (K.d i j ▷ N) ≫ tensorSingleZeroInclusion K N j := by
  simp only [tensorSingleZeroInclusion, Category.assoc, mapBifunctor.d_eq, Preadditive.comp_add,
    ιTensorObj]
  erw [mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  rw [tensorSingleZero_d₂]
  simp only [comp_zero, add_zero]
  erw [mapBifunctor.d₁_eq _ _ _ _ hij 0 j (by simp [ComplexShape.π])]
  dsimp
  simp [whisker_exchange_assoc]

/-- Totalized tensor with a degree-zero right factor is ordinary termwise tensor.
Both directions are specified by the surviving summand, independently of K-flatness. -/
def tensorSingleZeroIso :
    HomologicalComplex.tensorObj K (singleZero N) ≅
      ((tensorRight N).mapHomologicalComplex (up ℤ)).obj K :=
  (HomologicalComplex.Hom.isoOfComponents (fun n ↦
    { hom := tensorSingleZeroInclusion K N n
      inv := tensorSingleZeroCollapse K N n
      hom_inv_id := tensorSingleZeroInclusion_collapse K N n
      inv_hom_id := tensorSingleZeroCollapse_inclusion K N n })
    (fun i j h ↦ tensorSingleZeroInclusion_comm K N i j h)).symm

@[simp]
theorem tensorSingleZeroIso_hom_f (n : ℤ) :
    (tensorSingleZeroIso K N).hom.f n = tensorSingleZeroCollapse K N n := rfl

@[simp]
theorem tensorSingleZeroIso_inv_f (n : ℤ) :
    (tensorSingleZeroIso K N).inv.f n = tensorSingleZeroInclusion K N n := rfl

/-- The degree-zero tensor comparison is natural in both the complex and the module. -/
theorem tensorSingleZeroIso_naturality
    {K' : CochainComplex C ℤ} {N' : C}
    [HomologicalComplex.HasTensor K' (singleZero N')]
    (f : K ⟶ K') (g : N ⟶ N') :
    HomologicalComplex.tensorHom f ((HomologicalComplex.single C (up ℤ) 0).map g) ≫
        (tensorSingleZeroIso K' N').hom =
      (tensorSingleZeroIso K N).hom ≫
        ((tensorRight N).mapHomologicalComplex _).map f ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight C).map g) _).app K' := by
  apply (cancel_epi (tensorSingleZeroIso K N).inv).1
  apply HomologicalComplex.Hom.ext
  funext n
  simp only [HomologicalComplex.comp_f, tensorSingleZeroIso_inv_f]
  simp [tensorSingleZeroInclusion, tensorSingleZeroIso, tensorSingleZeroCollapse, singleZero,
    HomologicalComplex.tensorHom, ιTensorObj, Category.assoc,
    single_map_f_self, whisker_exchange_assoc, -whiskerLeft_comp, ← whiskerLeft_comp_assoc,
    ← MonoidalCategory.tensorHom_def]
  simpa only [← whiskerLeft_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    (MonoidalCategory.tensorHom_def (f.f n) g).symm

/-- Tensoring two complexes concentrated in degree zero gives the degree-zero complex of
their ordinary tensor product. Both inverse maps come from explicit summand maps. -/
def singleZeroTensorIso (M N : C)
    [HomologicalComplex.HasTensor (singleZero M) (singleZero N)] :
    HomologicalComplex.tensorObj (singleZero M) (singleZero N) ≅ singleZero (M ⊗ N) :=
  tensorSingleZeroIso (singleZero M) N ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (tensorRight N) (up ℤ) 0).app M

end TensorSingle

section FixedRight

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [CategoryWithHomology C] [MonoidalCategory C] [MonoidalPreadditive C]
variable {K : CochainComplex C ℤ}
variable [∀ X : CochainComplex C ℤ,
  CochainComplex.HasMapBifunctor X K (curriedTensor C)]

/-- The acyclic-cone criterion, expressed directly for cochain maps. -/
theorem quasiIso_iff_acyclic_mappingCone {L M : CochainComplex C ℤ} (f : L ⟶ M) :
    QuasiIso f ↔ (CochainComplex.mappingCone f).Acyclic := by
  rw [← HomologicalComplex.mem_quasiIso_iff,
    ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished
    (CochainComplex.mappingCone.triangleh f)
    (HomotopyCategory.mappingCone_triangleh_distinguished f)).trans
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)

/-- The canonical comparison from the cone of the tensor map to the tensor of the cone.
It is induced by the right inclusion and the standard nullhomotopy of the cone. -/
def tensorMappingConeComparison {L M : CochainComplex C ℤ} (f : L ⟶ M) :
    CochainComplex.mappingCone (HomologicalComplex.tensorHom f (𝟙 K)) ⟶
      HomologicalComplex.tensorObj (CochainComplex.mappingCone f) K := by
  let h := HomologicalComplex.homotopyCofiber.inrCompHomotopy f
    (fun n : ℤ ↦ ⟨n - 1, by change n - 1 + 1 = n; omega⟩)
  have ht := HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K)
    (curriedTensor C) (up ℤ)
  have hc :
      HomologicalComplex.tensorHom f (𝟙 K) ≫
        HomologicalComplex.tensorHom (CochainComplex.mappingCone.inr f) (𝟙 K) =
      HomologicalComplex.tensorHom (f ≫ CochainComplex.mappingCone.inr f) (𝟙 K) := by
    ext n p q hpq
    simp [HomologicalComplex.tensorHom, Category.assoc]
  have hz : HomologicalComplex.tensorHom (0 : L ⟶ CochainComplex.mappingCone f) (𝟙 K) = 0 := by
    ext n p q hpq
    simp [HomologicalComplex.tensorHom]
  exact HomologicalComplex.homotopyCofiber.desc _
    (HomologicalComplex.tensorHom (CochainComplex.mappingCone.inr f) (𝟙 K))
    ((Homotopy.ofEq hc).trans (ht.trans (Homotopy.ofEq hz)))

@[reassoc]
lemma inrX_tensorMappingConeComparison {L M : CochainComplex C ℤ} (f : L ⟶ M) (n : ℤ) :
    HomologicalComplex.homotopyCofiber.inrX (HomologicalComplex.tensorHom f (𝟙 K)) n ≫
      (tensorMappingConeComparison (K := K) f).f n =
    (HomologicalComplex.tensorHom (CochainComplex.mappingCone.inr f) (𝟙 K)).f n := by
  simp [tensorMappingConeComparison]

@[reassoc]
lemma ι_inlX_tensorMappingConeComparison {L M : CochainComplex C ℤ} (f : L ⟶ M)
    (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex.ιTensorObj L K (p + 1) q (n + 1) (by change (p + 1) + q = n + 1; omega) ≫
      HomologicalComplex.homotopyCofiber.inlX (HomologicalComplex.tensorHom f (𝟙 K))
        (n + 1) n rfl ≫ (tensorMappingConeComparison (K := K) f).f n =
    HomologicalComplex.homotopyCofiber.inlX f (p + 1) p rfl ▷ K.X q ≫
      HomologicalComplex.ιTensorObj (CochainComplex.mappingCone f) K p q n hpq := by
  simp only [tensorMappingConeComparison,
    HomologicalComplex.homotopyCofiber.inlX_desc_f, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Pi.add_apply, Pi.zero_apply, zero_add, add_zero,
    HomologicalComplex.mapBifunctorMapHomotopy₁, HomologicalComplex.ιTensorObj]
  rw [HomologicalComplex.mapBifunctorMapHomotopy.ιMapBifunctor_hom₁
    _ (𝟙 K) (curriedTensor C) (up ℤ) p (p + 1) q (n + 1) n _ (by simp)]
  rw [HomologicalComplex.ιMapBifunctorOrZero_eq _ _ _ _ _ _ _ hpq]
  simp [HomologicalComplex.homotopyCofiber.inrCompHomotopy_hom f _ (p + 1) p rfl]
  rfl

/-- The inverse of the cone comparison in each degree, given by the two cone projections. -/
def tensorMappingConeComparisonInvX {L M : CochainComplex C ℤ} (f : L ⟶ M) (n : ℤ) :
    (HomologicalComplex.tensorObj (CochainComplex.mappingCone f) K).X n ⟶
      (CochainComplex.mappingCone (HomologicalComplex.tensorHom f (𝟙 K))).X n :=
  HomologicalComplex₂.totalDesc _ (fun p q hpq ↦
    HomologicalComplex.homotopyCofiber.fstX f p (p + 1) rfl ▷ K.X q ≫
      HomologicalComplex.ιTensorObj L K (p + 1) q (n + 1)
        (by change (p + 1) + q = n + 1; change p + q = n at hpq; omega) ≫
      HomologicalComplex.homotopyCofiber.inlX (HomologicalComplex.tensorHom f (𝟙 K))
        (n + 1) n rfl +
    HomologicalComplex.homotopyCofiber.sndX f p ▷ K.X q ≫
      HomologicalComplex.ιTensorObj M K p q n hpq ≫
      HomologicalComplex.homotopyCofiber.inrX (HomologicalComplex.tensorHom f (𝟙 K)) n)

@[reassoc (attr := simp)]
lemma ι_tensorMappingConeComparisonInvX {L M : CochainComplex C ℤ} (f : L ⟶ M)
    (p q n : ℤ) (hpq : p + q = n) :
    HomologicalComplex.ιTensorObj (CochainComplex.mappingCone f) K p q n hpq ≫
      tensorMappingConeComparisonInvX (K := K) f n =
    HomologicalComplex.homotopyCofiber.fstX f p (p + 1) rfl ▷ K.X q ≫
      HomologicalComplex.ιTensorObj L K (p + 1) q (n + 1) (by change (p + 1) + q = n + 1; omega) ≫
      HomologicalComplex.homotopyCofiber.inlX (HomologicalComplex.tensorHom f (𝟙 K)) (n + 1) n rfl +
    HomologicalComplex.homotopyCofiber.sndX f p ▷ K.X q ≫
      HomologicalComplex.ιTensorObj M K p q n hpq ≫
      HomologicalComplex.homotopyCofiber.inrX (HomologicalComplex.tensorHom f (𝟙 K)) n := by
  apply HomologicalComplex₂.ι_totalDesc

lemma tensorMappingConeComparison_hom_inv_id {L M : CochainComplex C ℤ}
    (f : L ⟶ M) (n : ℤ) :
    (tensorMappingConeComparison (K := K) f).f n ≫
      tensorMappingConeComparisonInvX (K := K) f n = 𝟙 _ := by
  apply HomologicalComplex.homotopyCofiber.ext_from_X (HomologicalComplex.tensorHom f (𝟙 K)) (n + 1) n rfl
  · ext p q hpq
    obtain ⟨p, rfl⟩ : ∃ r : ℤ, p = r + 1 := ⟨p - 1, by omega⟩
    have hpq' : p + q = n := by change (p + 1) + q = n + 1 at hpq; omega
    change HomologicalComplex.ιTensorObj L K (p + 1) q (n + 1) _ ≫
      HomologicalComplex.homotopyCofiber.inlX (HomologicalComplex.tensorHom f (𝟙 K))
        (n + 1) n rfl ≫ (tensorMappingConeComparison (K := K) f).f n ≫
          tensorMappingConeComparisonInvX (K := K) f n = _
    rw [ι_inlX_tensorMappingConeComparison_assoc (K := K) f p q n hpq']
    simp [Category.assoc, -comp_whiskerRight, ← comp_whiskerRight_assoc]
    exact congrArg (fun t ↦ HomologicalComplex.ιTensorObj L K (p + 1) q (n + 1) hpq ≫ t)
      (Category.comp_id (HomologicalComplex.homotopyCofiber.inlX
        (HomologicalComplex.tensorHom f (𝟙 K)) (n + 1) n rfl)).symm
  · rw [inrX_tensorMappingConeComparison_assoc]
    ext p q hpq
    simp [Category.assoc, HomologicalComplex.tensorHom, -comp_whiskerRight, ← comp_whiskerRight_assoc,
      CochainComplex.mappingCone.inr]
    exact congrArg (fun t ↦ HomologicalComplex.ιTensorObj M K p q n hpq ≫ t)
      (Category.comp_id (HomologicalComplex.homotopyCofiber.inrX
        (HomologicalComplex.tensorHom f (𝟙 K)) n)).symm

lemma tensorMappingConeComparison_inv_hom_id {L M : CochainComplex C ℤ}
    (f : L ⟶ M) (n : ℤ) :
    tensorMappingConeComparisonInvX (K := K) f n ≫
      (tensorMappingConeComparison (K := K) f).f n = 𝟙 _ := by
  ext p q hpq
  have hs :
      HomologicalComplex.homotopyCofiber.fstX f p (p + 1) rfl ≫
        HomologicalComplex.homotopyCofiber.inlX f (p + 1) p rfl +
      HomologicalComplex.homotopyCofiber.sndX f p ≫
        HomologicalComplex.homotopyCofiber.inrX f p = 𝟙 _ := by
    apply HomologicalComplex.homotopyCofiber.ext_from_X _ (p + 1) p rfl <;> simp
  simp only [ι_tensorMappingConeComparisonInvX_assoc, Preadditive.add_comp, Category.assoc,
    ι_inlX_tensorMappingConeComparison_assoc, inrX_tensorMappingConeComparison]
  rw [ι_inlX_tensorMappingConeComparison (K := K) f p q n hpq]
  simp [HomologicalComplex.tensorHom, CochainComplex.mappingCone.inr,
    -comp_whiskerRight, ← comp_whiskerRight_assoc, ← Preadditive.add_comp, ← MonoidalPreadditive.add_whiskerRight, hs]

/-- Tensor totalization commutes with mapping cones. The inverse is given degreewise by
the cone projections; no K-flatness or quasi-isomorphism hypothesis is needed. -/
theorem isIso_tensorMappingConeComparison {L M : CochainComplex C ℤ} (f : L ⟶ M) :
    IsIso (tensorMappingConeComparison (K := K) f) := by
  letI (n : ℤ) : IsIso ((tensorMappingConeComparison (K := K) f).f n) :=
    ⟨⟨tensorMappingConeComparisonInvX (K := K) f n,
      tensorMappingConeComparison_hom_inv_id f n,
      tensorMappingConeComparison_inv_hom_id f n⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Tensoring a quasi-isomorphism on the right by a fixed K-flat complex preserves
quasi-isomorphisms in an abelian coefficient category.

The abelian hypothesis supplies the kernel/cokernel cone criterion used by the
Stacks argument; `CategoryWithHomology` alone also permits non-abelian coefficient
categories where this implication can fail.  The homology interface remains explicit
because `QuasiIso` is defined from it. -/
@[stacks 06Y0 "fixed K-flat tensor factor preserves quasi-isomorphisms",
  stacks 06YP "K-flat tensor invariance"]
theorem quasiIso_tensorHom_left {L M : CochainComplex C ℤ}
    (hK : K.IsKFlat) (f : L ⟶ M) [QuasiIso f] :
    QuasiIso (HomologicalComplex.tensorHom f (𝟙 K)) := by
  apply (quasiIso_iff_acyclic_mappingCone _).mpr
  have hc : (CochainComplex.mappingCone f).Acyclic :=
    (quasiIso_iff_acyclic_mappingCone f).mp inferInstance
  have ht := hK hc
  letI := isIso_tensorMappingConeComparison (K := K) f
  intro n
  apply (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
  exact ((HomologicalComplex.homologyFunctor C (up ℤ) n).mapIso
    (asIso (tensorMappingConeComparison (K := K) f))).isZero_iff.mpr
      ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (ht n))

end FixedRight

section VaryingRight

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalPreadditive C]
variable [(curriedTensor C).Additive]
variable [∀ X : C, ((curriedTensor C).obj X).Additive]
variable [∀ X Y : CochainComplex C ℤ,
  CochainComplex.HasMapBifunctor X Y (curriedTensor C)]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [∀ X : C,
  PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
variable [∀ X : C,
  PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
/-- A fixed K-flat left factor also preserves quasi-isomorphisms in the right variable.
This is the symmetry form of `quasiIso_tensorHom_left` and needs no resolution choice. -/
theorem quasiIso_tensorHom_fixedLeft
    {F : CochainComplex C ℤ} (hF : F.IsKFlat)
    {P Q : CochainComplex C ℤ} (f : P ⟶ Q) [QuasiIso f] :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 F) f) := by
  haveI := quasiIso_tensorHom_left hF f
  change QuasiIso (F ◁ f)
  rw [← quasiIso_iff_comp_right _
    (HomologicalComplex.Koszul.braiding (up ℤ) F Q).hom,
    HomologicalComplex.Koszul.braiding_natural_right,
    quasiIso_iff_comp_left]
  infer_instance

variable [HomotopyCategory.KFlat.HasResolutions C]

/-- If K-flat resolutions exist, tensoring an arbitrary complex with a quasi-isomorphism
between K-flat complexes preserves quasi-isomorphisms. -/
@[stacks 06YT "quasi-isomorphisms between K-flat complexes"]
theorem quasiIso_tensorHom_right
    (F : CochainComplex C ℤ) {P Q : CochainComplex C ℤ}
    (hP : P.IsKFlat) (hQ : Q.IsKFlat)
    (f : P ⟶ Q) [QuasiIso f] :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 F) f) := by
  -- Resolution witnesses are eliminated only into this proposition.
  obtain ⟨T, g, hg⟩ := HomotopyCategory.KFlat.exists_quasiIso
    ((HomotopyCategory.quotient C (up ℤ)).obj F)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient C (up ℤ)).map_surjective g
  haveI : QuasiIso g := (HomotopyCategory.quotient_map_mem_quasiIso_iff g).mp hg
  have hT : T.obj.as.IsKFlat := T.property
  haveI := quasiIso_tensorHom_left hP g
  haveI := quasiIso_tensorHom_left hQ g
  haveI := quasiIso_tensorHom_left hT f
  haveI : QuasiIso (HomologicalComplex.tensorHom (𝟙 T.obj.as) f) := by
    change QuasiIso (T.obj.as ◁ f)
    rw [← quasiIso_iff_comp_right _
      (HomologicalComplex.Koszul.braiding (up ℤ) T.obj.as Q).hom,
      HomologicalComplex.Koszul.braiding_natural_right,
      quasiIso_iff_comp_left]
    infer_instance
  have hc :
      HomologicalComplex.tensorHom g (𝟙 P) ≫
        HomologicalComplex.tensorHom (𝟙 F) f =
      HomologicalComplex.tensorHom (𝟙 T.obj.as) f ≫
        HomologicalComplex.tensorHom g (𝟙 Q) := by
    exact (((curriedTensor C).map₂CochainComplex.map g).naturality f).symm
  apply (quasiIso_iff_comp_left
    (HomologicalComplex.tensorHom g (𝟙 P)) _).mp
  rw [hc]
  infer_instance

end VaryingRight
end CochainComplex.IsKFlat
