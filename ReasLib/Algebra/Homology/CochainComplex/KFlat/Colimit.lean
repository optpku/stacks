module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.KFlat.TermwiseFlat
public import ReasLib.Algebra.Homology.HomologicalComplex.Acyclic.Colimit
public import ReasLib.CategoryTheory.Monoidal.Flat.Colimit
public import ReasLib.Algebra.Homology.GradedObject.ZeroDifferential
import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of K-flat cochain complexes

@stack 06YR

K-flatness is preserved by a colimit when that colimit is exact and tensoring on the left
preserves it.  Existence of the total tensor product is expressed by the canonical graded-object
owner, independently of how its coproducts are constructed.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v uI vI

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

/-- The degree of a totalized tensor, presented as a coproduct indexed by the second degree. -/
def tensorCofan (M K : CochainComplex C ℤ) [HomologicalComplex.HasTensor M K] (n : ℤ) :
    Cofan (fun q : ℤ ↦ M.X (n - q) ⊗ K.X q) :=
  Cofan.mk _ (fun q ↦ HomologicalComplex.ιMapBifunctor M K (curriedTensor C)
    (ComplexShape.up ℤ) (n - q) q n (by dsimp; omega))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The standard summand inclusions exhibit a tensor degree as a coproduct. -/
def tensorCofanIsColimit (M K : CochainComplex C ℤ)
    [HomologicalComplex.HasTensor M K] (n : ℤ) : IsColimit (tensorCofan M K n) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ HomologicalComplex.mapBifunctorDesc
    (fun p q h ↦ by
      have hp : p = n - q := by change p + q = n at h; omega
      subst p
      exact s.inj q)) ?_ ?_
  · intro s q
    change HomologicalComplex.ιMapBifunctor M K (curriedTensor C) (ComplexShape.up ℤ)
      (n - q) q n _ ≫ _ = _
    rw [HomologicalComplex.ι_mapBifunctorDesc]
  · intro s m hm
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    have hp : p = n - q := by change p + q = n at h; omega
    subst p
    rw [HomologicalComplex.ι_mapBifunctorDesc]
    exact hm q

end CochainComplex

namespace CochainComplex.IsKFlat

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

/-- The canonical map from the colimit of tensor totalizations to tensoring with the colimit.
Its restriction to each stage is the tensor of that stage's colimit inclusion. -/
def tensorColimitComparison (M : CochainComplex C ℤ)
    (F : I ⥤ CochainComplex C ℤ) :
    colimit (F ⋙ (curriedTensor C).map₂CochainComplex.obj M) ⟶
      HomologicalComplex.tensorObj M (colimit F) :=
  colimit.post F ((curriedTensor C).map₂CochainComplex.obj M)

/-- The tensor-colimit comparison commutes with every stage inclusion. -/
@[reassoc (attr := simp)]
theorem ι_tensorColimitComparison (M : CochainComplex C ℤ)
    (F : I ⥤ CochainComplex C ℤ) (i : I) :
    colimit.ι (F ⋙ (curriedTensor C).map₂CochainComplex.obj M) i ≫
        tensorColimitComparison M F =
      HomologicalComplex.tensorHom (𝟙 M) (colimit.ι F i) := by
  exact colimit.ι_post F ((curriedTensor C).map₂CochainComplex.obj M) i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Tensoring commutes with the colimit when tensoring in the varying coefficient factor does.
Only the specified canonical comparison is inverted in the K-flat colimit proof. -/
theorem isIso_tensorColimitComparison
    [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
    (M : CochainComplex C ℤ) (F : I ⥤ CochainComplex C ℤ) :
    IsIso (tensorColimitComparison M F) := by
  let T := F ⋙ (curriedTensor C).map₂CochainComplex.obj M
  let E (q : ℤ) := HomologicalComplex.eval C (ComplexShape.up ℤ) q
  let hc (p q : ℤ) := isColimitOfPreserves (tensorLeft (M.X p))
    (isColimitOfPreserves (E q) (colimit.isColimit F))
  let c (n p q : ℤ) (h : p + q = n) :
      Cocone ((F ⋙ E q) ⋙ tensorLeft (M.X p)) :=
    { pt := (colimit T).X n
      ι :=
        { app := fun i ↦
            HomologicalComplex.ιMapBifunctor M (F.obj i) (curriedTensor C)
              (ComplexShape.up ℤ) p q n h ≫ (colimit.ι T i).f n
          naturality := by
            intro i j f
            dsimp [E]
            simp only [Category.comp_id]
            have ht : (M.X p ◁ (F.map f).f q) ≫
                HomologicalComplex.ιMapBifunctor M (F.obj j) (curriedTensor C)
                  (ComplexShape.up ℤ) p q n h =
                HomologicalComplex.ιMapBifunctor M (F.obj i) (curriedTensor C)
                  (ComplexShape.up ℤ) p q n h ≫ (T.map f).f n := by
              simp [T]
            rw [← Category.assoc, ht, Category.assoc]
            simpa only [HomologicalComplex.comp_f, Category.assoc] using congrArg (fun f ↦
              HomologicalComplex.ιMapBifunctor M (F.obj i) (curriedTensor C)
                (ComplexShape.up ℤ) p q n h ≫ f.f n) (colimit.w T f) } }
  let r (n : ℤ) : (HomologicalComplex.tensorObj M (colimit F)).X n ⟶
      (colimit T).X n :=
    HomologicalComplex.mapBifunctorDesc (fun p q h ↦ (hc p q).desc (c n p q h))
  have hr (n p q : ℤ) (h : p + q = n) (i : I) :
      (M.X p ◁ (colimit.ι F i).f q) ≫
        HomologicalComplex.ιMapBifunctor M (colimit F) (curriedTensor C)
          (ComplexShape.up ℤ) p q n h ≫ r n =
      HomologicalComplex.ιMapBifunctor M (F.obj i) (curriedTensor C)
        (ComplexShape.up ℤ) p q n h ≫ (colimit.ι T i).f n := by
    dsimp [r]
    rw [HomologicalComplex.ι_mapBifunctorDesc]
    exact (hc p q).fac (c n p q h) i
  haveI (n : ℤ) : IsIso ((tensorColimitComparison M F).f n) := by
    refine ⟨⟨r n, ?_, ?_⟩⟩
    · apply (isColimitOfPreserves (E n) (colimit.isColimit T)).hom_ext
      intro i
      change (colimit.ι T i).f n ≫ _ = _
      rw [← HomologicalComplex.comp_f_assoc, ι_tensorColimitComparison]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q h
      simpa [E, T, HomologicalComplex.tensorHom] using hr n p q h i
    · apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q h
      apply (hc p q).hom_ext
      intro i
      change (M.X p ◁ (colimit.ι F i).f q) ≫ _ = _
      have hri := hr n p q h i
      simp only [← Category.assoc] at hri ⊢
      rw [hri]
      rw [Category.assoc, ← HomologicalComplex.comp_f, ι_tensorColimitComparison]
      simp [E, HomologicalComplex.tensorHom]
  exact HomologicalComplex.Hom.isIso_of_components _

end

section ExactColimit

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

/-- The colimit of K-flat cochain complexes is K-flat when colimits of the indexing shape are
exact and are preserved by tensoring on the left. -/
@[stacks 06YR "exact-colimit form"]
theorem colimit_of_exact
    [HasExactColimitsOfShape I C]
    [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
    (F : I ⥤ CochainComplex C ℤ)
    (hF : ∀ i, (F.obj i).IsKFlat) :
    (colimit F).IsKFlat := by
  intro M _ hM
  letI := isIso_tensorColimitComparison M F
  have h := HomologicalComplex.Acyclic.colimit_of_exact
    (F ⋙ (curriedTensor C).map₂CochainComplex.obj M)
    (fun i ↦ hF i hM)
  exact fun n ↦ (h n).of_iso (asIso (tensorColimitComparison M F))

end ExactColimit

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I] [IsFiltered I]
variable [HasFilteredColimitsOfSize.{vI, uI} C] [AB5OfSize.{vI, uI} C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

/-- In an `AB5` setting where tensoring on the left preserves the filtered colimits in question,
a filtered colimit of K-flat cochain complexes is K-flat. -/
@[stacks 06YR "filtered-colimit form"]
theorem colimit_of_isFiltered (F : I ⥤ CochainComplex C ℤ)
    (hF : ∀ i, (F.obj i).IsKFlat) :
    (colimit F).IsKFlat := by
  exact colimit_of_exact F hF

end

section DegreewiseSplit

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
local instance tensor_preservesZeroMorphisms (M : CochainComplex C ℤ) :
    ((curriedTensor C).map₂CochainComplex.obj M).PreservesZeroMorphisms where
  map_zero K L := by
    ext n : 1
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    change HomologicalComplex.ιMapBifunctor M K (curriedTensor C)
        (ComplexShape.up ℤ) p q n h ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 M) (0 : K ⟶ L)
        (curriedTensor C) (ComplexShape.up ℤ)).f n = _
    rw [HomologicalComplex.ι_mapBifunctorMap]
    simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A specified splitting in every degree makes tensor totalization preserve the short exact
sequence. No exactness of coproducts is needed for the split sequence itself. -/
theorem tensor_shortExact_of_degreewiseSplitting
    (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (M : CochainComplex C ℤ) :
    (S.map ((curriedTensor C).map₂CochainComplex.obj M)).ShortExact := by
  let f := HomologicalComplex.tensorHom (𝟙 M) S.f
  let g := HomologicalComplex.tensorHom (𝟙 M) S.g
  have hfg : f ≫ g = 0 := by
    ext n : 1
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    have hz : S.f.f q ≫ S.g.f q = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun a ↦ a.f q) S.zero
    simp [f, g, HomologicalComplex.tensorHom, HomologicalComplex.comp_f, Category.assoc,
      ← whiskerLeft_comp_assoc, -whiskerLeft_comp, hz]
  let T := ShortComplex.mk f g hfg
  have hT : T.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    let r : (HomologicalComplex.tensorObj M S.X₂).X n ⟶
        (HomologicalComplex.tensorObj M S.X₁).X n :=
      HomologicalComplex.mapBifunctorDesc (fun p q h ↦
        (M.X p ◁ (σ q).r) ≫ HomologicalComplex.ιMapBifunctor M S.X₁
          (curriedTensor C) (ComplexShape.up ℤ) p q n h)
    let s : (HomologicalComplex.tensorObj M S.X₃).X n ⟶
        (HomologicalComplex.tensorObj M S.X₂).X n :=
      HomologicalComplex.mapBifunctorDesc (fun p q h ↦
        (M.X p ◁ (σ q).s) ≫ HomologicalComplex.ιMapBifunctor M S.X₂
          (curriedTensor C) (ComplexShape.up ℤ) p q n h)
    have hr (p q : ℤ) (h : p + q = n) :
        HomologicalComplex.ιMapBifunctor M S.X₂ (curriedTensor C)
            (ComplexShape.up ℤ) p q n h ≫ r =
          (M.X p ◁ (σ q).r) ≫ HomologicalComplex.ιMapBifunctor M S.X₁
            (curriedTensor C) (ComplexShape.up ℤ) p q n h := by
      dsimp [r]
      rw [HomologicalComplex.ι_mapBifunctorDesc]
    have hs (p q : ℤ) (h : p + q = n) :
        HomologicalComplex.ιMapBifunctor M S.X₃ (curriedTensor C)
            (ComplexShape.up ℤ) p q n h ≫ s =
          (M.X p ◁ (σ q).s) ≫ HomologicalComplex.ιMapBifunctor M S.X₂
            (curriedTensor C) (ComplexShape.up ℤ) p q n h := by
      dsimp [s]
      rw [HomologicalComplex.ι_mapBifunctorDesc]
    have split : (T.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting :=
      { r := r
        s := s
        f_r := by
          apply HomologicalComplex.mapBifunctor.hom_ext
          intro p q h
          change _ ≫ f.f n ≫ r = _
          have hfr : S.f.f q ≫ (σ q).r = 𝟙 _ := (σ q).f_r
          simp [T, f, HomologicalComplex.tensorHom, Category.assoc, hr,
            ← whiskerLeft_comp_assoc, -whiskerLeft_comp, hfr]
        s_g := by
          apply HomologicalComplex.mapBifunctor.hom_ext
          intro p q h
          rw [← Category.assoc, hs]
          have hsg : (σ q).s ≫ S.g.f q = 𝟙 _ := (σ q).s_g
          simp [T, g, HomologicalComplex.tensorHom, Category.assoc,
            ← whiskerLeft_comp_assoc, -whiskerLeft_comp, hsg]
        id := by
          apply HomologicalComplex.mapBifunctor.hom_ext
          intro p q h
          simp only [Preadditive.comp_add, ← Category.assoc, hr]
          have hid : ((σ q).r ≫ S.f.f q : S.X₂.X q ⟶ S.X₂.X q) +
              (S.g.f q ≫ (σ q).s : S.X₂.X q ⟶ S.X₂.X q) = 𝟙 _ := (σ q).id
          simp [T, f, g, HomologicalComplex.tensorHom, Category.assoc, hs,
            ← whiskerLeft_comp_assoc, -whiskerLeft_comp, ← Preadditive.add_comp,
            ← MonoidalPreadditive.whiskerLeft_add, hid] }
    exact split.shortExact
  exact hT

/-- In a degreewise split sequence, K-flatness of the outer terms implies K-flatness
of the middle term. -/
theorem obj₂_of_degreewiseSplitting (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (h₁ : S.X₁.IsKFlat) (h₃ : S.X₃.IsKFlat) : S.X₂.IsKFlat := by
  intro M _ hM
  exact (tensor_shortExact_of_degreewiseSplitting S σ M).acyclic_X₂ (h₁ hM) (h₃ hM)

/-- In a degreewise split sequence, K-flatness of the first two terms implies K-flatness
of the third term. -/
theorem obj₃_of_degreewiseSplitting (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (h₁ : S.X₁.IsKFlat) (h₂ : S.X₂.IsKFlat) : S.X₃.IsKFlat := by
  intro M _ hM
  exact (tensor_shortExact_of_degreewiseSplitting S σ M).acyclic_X₃
    ⟨fun n ↦ (quasiIsoAt_iff_exactAt _ n (h₁ hM n)).mpr (h₂ hM n)⟩

/-- In a degreewise split sequence, K-flatness of the last two terms implies K-flatness
of the first term. -/
theorem obj₁_of_degreewiseSplitting (S : ShortComplex (CochainComplex C ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting)
    (h₂ : S.X₂.IsKFlat) (h₃ : S.X₃.IsKFlat) : S.X₁.IsKFlat := by
  intro M _ hM
  exact (tensor_shortExact_of_degreewiseSplitting S σ M).acyclic_X₁
    ⟨fun n ↦ (quasiIsoAt_iff_exactAt _ n (h₂ hM n)).mpr (h₃ hM n)⟩

end DegreewiseSplit

section ZeroDifferential

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Tensoring an acyclic complex with a termwise-flat complex whose differential is zero is acyclic.
The tensor is Mathlib's direct-sum totalization, with no comparison chosen from existence.
Exact countable coproducts are the only exactness assumption on totalization. -/
theorem acyclic_tensor_of_d_eq_zero
    [HasCountableCoproducts C] [CountableAB4 C]
    (M Z : CochainComplex C ℤ) [HomologicalComplex.HasTensor M Z]
    (hM : M.Acyclic) (hZ : ∀ i j, Z.d i j = 0) (hG : ∀ n, IsFlat (Z.X n)) :
    (HomologicalComplex.tensorObj M Z).Acyclic := by
  let K := HomologicalComplex.tensorObj M Z
  have hd (p p' q n n' : ℤ) (hp : p + 1 = p') (hn : n + 1 = n')
      (hpq : p + q = n) (hpq' : p' + q = n') :
      HomologicalComplex.ιMapBifunctor M Z (curriedTensor C) (ComplexShape.up ℤ)
          p q n hpq ≫ K.d n n' =
        (M.d p p' ▷ Z.X q) ≫ HomologicalComplex.ιMapBifunctor M Z (curriedTensor C)
          (ComplexShape.up ℤ) p' q n' hpq' := by
    subst p'
    subst n'
    change _ ≫ (HomologicalComplex.mapBifunctor.D₁ _ _ _ _ _ _ +
      HomologicalComplex.mapBifunctor.D₂ _ _ _ _ _ _) = _
    rw [Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
      HomologicalComplex.mapBifunctor.d₁_eq M Z (curriedTensor C) (ComplexShape.up ℤ)
        (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q (n + 1)
        (by change (p + 1) + q = n + 1; omega),
      HomologicalComplex.mapBifunctor.d₂_eq M Z (curriedTensor C) (ComplexShape.up ℤ) p
        (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) (n + 1)
        (by change p + (q + 1) = n + 1; omega)]
    simp [hZ, ComplexShape.ε₁]
  intro n
  let D : Discrete ℤ ⥤ ShortComplex C := Discrete.functor (fun q ↦
    (M.sc' (n - 1 - q) (n - q) (n + 1 - q)).map (tensorRight (Z.X q)))
  let B (m : ℤ) := Discrete.functor (fun q : ℤ ↦ M.X (m - q) ⊗ Z.X q)
  let S : ShortComplex (Discrete ℤ ⥤ C) := ShortComplex.mk
    (show B (n - 1) ⟶ B n from Discrete.natTrans (fun q ↦
      M.d (n - 1 - q.as) (n - q.as) ▷ Z.X q.as))
    (show B n ⟶ B (n + 1) from Discrete.natTrans (fun q ↦
      M.d (n - q.as) (n + 1 - q.as) ▷ Z.X q.as)) (by
        apply NatTrans.ext
        funext q
        change (M.d (n - 1 - q.as) (n - q.as) ▷ Z.X q.as) ≫
          (M.d (n - q.as) (n + 1 - q.as) ▷ Z.X q.as) = 0
        rw [← comp_whiskerRight, M.d_comp_d, MonoidalPreadditive.zero_whiskerRight])
  have hS : S.Exact := by
    rw [S.exact_iff_isZero_homology]
    apply Functor.isZero
    intro q
    letI := hG q.as
    letI : (tensorRight (Z.X q.as)).PreservesHomology := Functor.preservesHomologyOfExact _
    have he : (D.obj q).Exact :=
      ((M.exactAt_iff' (n - 1 - q.as) (n - q.as) (n + 1 - q.as)
        ((ComplexShape.up ℤ).prev_eq' (by change n - 1 - q.as + 1 = n - q.as; omega))
        ((ComplexShape.up ℤ).next_eq' (by change n - q.as + 1 = n + 1 - q.as; omega))).1
          (hM (n - q.as))).map
        (tensorRight (Z.X q.as))
    have e := (ShortComplex.homologyFunctorIso ((evaluation (Discrete ℤ) C).obj q)).app S
    exact IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp he) e.symm
  let c₁ : Cocone S.X₁ := tensorCofan M Z (n - 1)
  let c₂ : Cocone S.X₂ := tensorCofan M Z n
  let c₃ : Cocone S.X₃ := tensorCofan M Z (n + 1)
  have hc₁ : IsColimit c₁ := tensorCofanIsColimit M Z (n - 1)
  have hc₂ : IsColimit c₂ := tensorCofanIsColimit M Z n
  have hc₃ : IsColimit c₃ := tensorCofanIsColimit M Z (n + 1)
  have hf : ∀ q, c₁.ι.app q ≫ K.d (n - 1) n = S.f.app q ≫ c₂.ι.app q := by
    intro q
    simpa [c₁, c₂, S, B, tensorCofan] using
      hd (n - 1 - q.as) (n - q.as) q.as (n - 1) n
        (by omega) (by omega) (by omega) (by omega)
  have hg : ∀ q, c₂.ι.app q ≫ K.d n (n + 1) = S.g.app q ≫ c₃.ι.app q := by
    intro q
    simpa [c₂, c₃, S, B, tensorCofan] using
      hd (n - q.as) (n + 1 - q.as) q.as n (n + 1)
        (by omega) rfl (by omega) (by omega)
  apply (K.exactAt_iff' (n - 1) n (n + 1)
    ((ComplexShape.up ℤ).prev_eq' (by change n - 1 + 1 = n; omega))
    ((ComplexShape.up ℤ).next_eq' rfl)).mpr
  exact Limits.colim.exact_mapShortComplex hS hc₁ hc₂ hc₃
    (K.d (n - 1) n) (K.d n (n + 1)) hf hg

/-- A termwise-flat complex with zero differential is K-flat under exact countable coproducts.
This criterion uses the given complex directly, independently of a graded-object presentation. -/
theorem of_d_eq_zero
    [HasCountableCoproducts C] [CountableAB4 C]
    (Z : CochainComplex C ℤ) (hZ : ∀ i j, Z.d i j = 0)
    (hG : ∀ n, IsFlat (Z.X n)) : Z.IsKFlat := by
  intro M _ hM
  exact acyclic_tensor_of_d_eq_zero M Z hM hZ hG

/-- Tensoring an acyclic complex with a zero-differential graded flat layer is acyclic. -/
theorem acyclic_tensor_zeroDifferential
    [HasCountableCoproducts C] [CountableAB4 C]
    (M : CochainComplex C ℤ) (G : GradedObject ℤ C)
    [HomologicalComplex.HasTensor M (GradedObject.zeroDifferential G)]
    (hM : M.Acyclic) (hG : ∀ n, IsFlat (G n)) :
    (HomologicalComplex.tensorObj M (GradedObject.zeroDifferential G)).Acyclic := by
  apply acyclic_tensor_of_d_eq_zero M (GradedObject.zeroDifferential G) hM _ hG
  intro i j
  by_cases h : i + 1 = j
  · subst j
    exact GradedObject.zeroDifferential_d G i
  · exact (GradedObject.zeroDifferential G).shape i j h

/-- A zero-differential layer with flat graded terms is K-flat under exact countable
coproducts. This uses the canonical tensor totalization for each acyclic test complex. -/
theorem zeroDifferential
    [HasCountableCoproducts C] [CountableAB4 C]
    (G : GradedObject ℤ C) (hG : ∀ n, IsFlat (G n)) :
    (GradedObject.zeroDifferential G).IsKFlat := by
  intro M _ hM
  exact acyclic_tensor_zeroDifferential M G hM hG

end ZeroDifferential

end CochainComplex.IsKFlat

namespace HomologicalComplex.IsTermwiseFlat

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]

/-- An exact colimit of termwise-flat cochain complexes is termwise flat when tensoring in the
other variable preserves the colimit. -/
@[stacks 06YR "termwise-flat exact-colimit companion"]
theorem colimit_of_exact (F : I ⥤ CochainComplex C ℤ)
    (hF : ∀ i, HomologicalComplex.IsTermwiseFlat (F.obj i)) :
    HomologicalComplex.IsTermwiseFlat (colimit F) := by
  intro n
  exact IsFlat.ofIso
    (CategoryTheory.MonoidalCategory.IsFlat.colimit_of_exact
      (F ⋙ HomologicalComplex.eval C (ComplexShape.up ℤ) n) (fun i ↦ hF i n))
    (preservesColimitIso (HomologicalComplex.eval C (ComplexShape.up ℤ) n) F).symm

end

end HomologicalComplex.IsTermwiseFlat

namespace HomologicalComplex.KFlat.termwiseFlat

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I]
variable [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

/-- The exact-colimit closure of K-flat complexes and of termwise-flat complexes combines into
exact-colimit closure of their canonical intersection property. -/
@[stacks 06YR "K-flat termwise-flat exact-colimit form"]
theorem colimit_of_exact (F : I ⥤ CochainComplex C ℤ)
    (hF : ∀ i, HomologicalComplex.KFlat.termwiseFlat (ComplexShape.up ℤ) (F.obj i)) :
    HomologicalComplex.KFlat.termwiseFlat (ComplexShape.up ℤ) (colimit F) := by
  exact ⟨CochainComplex.IsKFlat.colimit_of_exact F (fun i ↦ (hF i).1),
    HomologicalComplex.IsTermwiseFlat.colimit_of_exact F (fun i ↦ (hF i).2)⟩

/-- K-flat termwise-flat cochain complexes are closed under exact colimits preserved by tensoring
in the varying factor. -/
instance isClosedUnderColimitsOfShape
    [HasColimitsOfShape I C] [HasExactColimitsOfShape I C]
    [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
    [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂] :
    (HomologicalComplex.KFlat.termwiseFlat
      (C := C) (ComplexShape.up ℤ)).IsClosedUnderColimitsOfShape I := by
  apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
  rintro _ ⟨F, hF⟩
  exact colimit_of_exact F hF

end

section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {I : Type uI} [Category.{vI} I] [IsFiltered I]
variable [HasFilteredColimitsOfSize.{vI, uI} C] [AB5OfSize.{vI, uI} C]
variable [∀ X : C, PreservesColimitsOfShape I (tensorLeft X)]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]

/-- A filtered colimit of K-flat termwise-flat cochain complexes is again K-flat and termwise
flat in an `AB5` setting where tensoring preserves the colimit. -/
@[stacks 06YR "K-flat termwise-flat filtered-colimit form"]
theorem colimit_of_isFiltered (F : I ⥤ CochainComplex C ℤ)
    (hF : ∀ i, HomologicalComplex.KFlat.termwiseFlat (ComplexShape.up ℤ) (F.obj i)) :
    HomologicalComplex.KFlat.termwiseFlat (ComplexShape.up ℤ) (colimit F) := by
  exact colimit_of_exact F hF

end

end HomologicalComplex.KFlat.termwiseFlat
