module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative.ZeroDifferential
public import ReasLib.Algebra.Homology.HomologicalComplex.Total.Acyclic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Universe
public import Mathlib.CategoryTheory.Monad.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback

/-!
# Relative K-flatness of the displayed cell model

The actual quotient terms are sheafifications of free left presheaf modules.
Their relative flatness tests injections of right modules, with tensor values
in additive sheaves, over an arbitrary ring sheaf. The canonical tensor-colimit
comparison below proves exact-colimit closure for relative K-flatness and
applies it to the actual finite stages and their displayed sequential model.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite.Noncommutative

universe w uC vC

namespace CochainComplex.IsKFlatFor

section Colimit

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [HasZeroMorphisms A] [HasZeroMorphisms B] [Abelian D]
  {G : A ⥤ B ⥤ D} [G.PreservesZeroMorphisms]
  [∀ X, (G.obj X).PreservesZeroMorphisms]
  {I : Type*} [Category I] [HasColimitsOfShape I B] [HasColimitsOfShape I D]
  [∀ (M : CochainComplex A ℤ) (L : CochainComplex B ℤ),
    HomologicalComplex.HasMapBifunctor M L G (ComplexShape.up ℤ)]

/-- The canonical map from the colimit of tensor totalizations to tensoring with the colimit.
Its restriction to each stage is the tensor of that stage's colimit inclusion. -/
def tensorColimitComparison (M : CochainComplex A ℤ)
    (F : I ⥤ CochainComplex B ℤ) :
    colimit (F ⋙ G.map₂CochainComplex.obj M) ⟶
      HomologicalComplex.mapBifunctor M (colimit F) G (ComplexShape.up ℤ) :=
  colimit.post F (G.map₂CochainComplex.obj M)

/-- The tensor-colimit comparison commutes with every stage inclusion. -/
@[reassoc (attr := simp)]
theorem ι_tensorColimitComparison (M : CochainComplex A ℤ)
    (F : I ⥤ CochainComplex B ℤ) (i : I) :
    colimit.ι (F ⋙ G.map₂CochainComplex.obj M) i ≫
        tensorColimitComparison (G := G) M F =
      HomologicalComplex.mapBifunctorMap (𝟙 M) (colimit.ι F i) G (ComplexShape.up ℤ) := by
  exact colimit.ι_post F (G.map₂CochainComplex.obj M) i

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Tensoring commutes with the colimit when tensoring in the varying coefficient factor does.
Only the specified canonical comparison is inverted in the K-flat colimit proof. -/
theorem isIso_tensorColimitComparison
    [∀ X : A, PreservesColimitsOfShape I (G.obj X)]
    (M : CochainComplex A ℤ) (F : I ⥤ CochainComplex B ℤ) :
    IsIso (tensorColimitComparison (G := G) M F) := by
  let T := F ⋙ G.map₂CochainComplex.obj M
  let E (q : ℤ) := HomologicalComplex.eval B (ComplexShape.up ℤ) q
  let hc (p q : ℤ) := isColimitOfPreserves (G.obj (M.X p))
    (isColimitOfPreserves (E q) (colimit.isColimit F))
  let c (n p q : ℤ) (h : p + q = n) :
      Cocone ((F ⋙ E q) ⋙ G.obj (M.X p)) :=
    { pt := (colimit T).X n
      ι :=
        { app := fun i ↦
            HomologicalComplex.ιMapBifunctor M (F.obj i) G
              (ComplexShape.up ℤ) p q n h ≫ (colimit.ι T i).f n
          naturality := by
            intro i j f
            dsimp [E]
            simp only [Category.comp_id]
            have ht : ((G.obj (M.X p)).map ((F.map f).f q)) ≫
                HomologicalComplex.ιMapBifunctor M (F.obj j) G
                  (ComplexShape.up ℤ) p q n h =
                HomologicalComplex.ιMapBifunctor M (F.obj i) G
                  (ComplexShape.up ℤ) p q n h ≫ (T.map f).f n := by
              simp [T]
            rw [← Category.assoc, ht, Category.assoc]
            simpa only [HomologicalComplex.comp_f, Category.assoc] using congrArg (fun f ↦
              HomologicalComplex.ιMapBifunctor M (F.obj i) G
                (ComplexShape.up ℤ) p q n h ≫ f.f n) (colimit.w T f) } }
  let r (n : ℤ) : (HomologicalComplex.mapBifunctor M (colimit F) G (ComplexShape.up ℤ)).X n ⟶
      (colimit T).X n :=
    HomologicalComplex.mapBifunctorDesc (fun p q h ↦ (hc p q).desc (c n p q h))
  have hr (n p q : ℤ) (h : p + q = n) (i : I) :
      ((G.obj (M.X p)).map ((colimit.ι F i).f q)) ≫
        HomologicalComplex.ιMapBifunctor M (colimit F) G
          (ComplexShape.up ℤ) p q n h ≫ r n =
      HomologicalComplex.ιMapBifunctor M (F.obj i) G
        (ComplexShape.up ℤ) p q n h ≫ (colimit.ι T i).f n := by
    dsimp [r]
    rw [HomologicalComplex.ι_mapBifunctorDesc]
    exact (hc p q).fac (c n p q h) i
  haveI (n : ℤ) : IsIso ((tensorColimitComparison (G := G) M F).f n) := by
    refine ⟨⟨r n, ?_, ?_⟩⟩
    · apply (isColimitOfPreserves (HomologicalComplex.eval D (ComplexShape.up ℤ) n) (colimit.isColimit T)).hom_ext
      intro i
      change (colimit.ι T i).f n ≫ _ = _
      rw [← HomologicalComplex.comp_f_assoc, ι_tensorColimitComparison]
      apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q h
      simpa [E, T] using hr n p q h i
    · apply HomologicalComplex.mapBifunctor.hom_ext
      intro p q h
      apply (hc p q).hom_ext
      intro i
      change ((G.obj (M.X p)).map ((colimit.ι F i).f q)) ≫ _ = _
      have hri := hr n p q h i
      simp only [← Category.assoc] at hri ⊢
      rw [hri]
      rw [Category.assoc, ← HomologicalComplex.comp_f, ι_tensorColimitComparison]
      simp [E]
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Exact colimits preserve relative K-flatness when the fixed-first-variable functors
preserve these colimits. The comparison is the canonical `colimit.post`. -/
theorem colimit_of_exact [HasExactColimitsOfShape I D]
    [∀ X : A, PreservesColimitsOfShape I (G.obj X)]
    (F : I ⥤ CochainComplex B ℤ) (hF : ∀ i, (F.obj i).IsKFlatFor G) :
    (colimit F).IsKFlatFor G := by
  intro M _ hM
  letI := isIso_tensorColimitComparison (G := G) M F
  have h := HomologicalComplex.Acyclic.colimit_of_exact
    (F ⋙ G.map₂CochainComplex.obj M) (fun i ↦ hF i hM)
  exact fun n ↦ (h n).of_iso (asIso (tensorColimitComparison (G := G) M F))

end Colimit

end CochainComplex.IsKFlatFor

namespace SheafOfModules.CellReplacement

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (K : CochainComplex (SheafOfModules.{w} R) ℤ)

local instance : HasSheafify J AddCommGrpCat.{w} :=
  SheafOfModules.PullbackExactness.hasSheafify_of_weak J

/-!  The relative tensor complex is kept as an explicit definition.  In
general rings the two inputs have different module categories, so this is
deliberately based on the curried right--left tensor bifunctor. -/

def relativeTensorCurried : RightModule R ⥤ LeftModule R ⥤ Sheaf J AddCommGrpCat.{w} :=
  CategoryTheory.Functor.curry.obj (SheafOfModules.RingedSite.Tensor.Relative.bifunctor R)

instance relativeTensorCurried_obj_additive (M : RightModule R) :
    ((relativeTensorCurried (R := R)).obj M).Additive := by
  change (SheafOfModules.RingedSite.Tensor.Relative.tensorLeft R M).Additive
  infer_instance

instance relativeTensorCurried_additive :
    (relativeTensorCurried (R := R)).Additive where
  map_add := by
    intro M M' f g
    apply NatTrans.ext
    funext N
    exact (SheafOfModules.RingedSite.Tensor.Relative.tensorRight R N).map_add

/-- The actual additive-sheaf tensor bicomplex always has its countable
direct-sum totalization.  The coproduct is supplied by reflective sheafification. -/
instance relativeTensor_hasMapBifunctor
    (M : CochainComplex (RightModule R) ℤ) (N : CochainComplex (LeftModule R) ℤ) :
    HomologicalComplex.HasMapBifunctor M N (relativeTensorCurried (R := R))
      (ComplexShape.up ℤ) := by
  intro n
  letI : HasColimitsOfShape
      (Discrete ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}))
      (Sheaf J AddCommGrpCat.{w}) :=
    hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{w})
  exact HasColimitsOfShape.has_colimit _

def tensorComplex (M : CochainComplex (RightModule R) ℤ)
    (L : CochainComplex (LeftModule R) ℤ)
    [(relativeTensorCurried (R := R)).PreservesZeroMorphisms]
    [∀ X : RightModule R, ((relativeTensorCurried (R := R)).obj X).PreservesZeroMorphisms]
    [HomologicalComplex.HasMapBifunctor M L (relativeTensorCurried (R := R))
      (ComplexShape.up ℤ)] :
    CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ :=
  HomologicalComplex.mapBifunctor M L
    (relativeTensorCurried (R := R)) (ComplexShape.up ℤ)

theorem stageSequence_tensor_shortExact
    (M : CochainComplex (RightModule R) ℤ) (n : ℤ)
    [((relativeTensorCurried (R := R)).obj (M.X n)).PreservesZeroMorphisms] :
    ((stageTermSequence K s n).map
      ((relativeTensorCurried (R := R)).obj (M.X n))).ShortExact := by
  exact ((stageTermSplitting K s n).map
    ((relativeTensorCurried (R := R)).obj (M.X n))).shortExact

set_option backward.isDefEq.respectTransparency false in
/-- The new-cell layer terms are sheafifications of free left presheaf modules. -/
theorem stageLayer_isRelativelyFlat (s : ℕ) (n : ℤ) :
    SheafOfModules.RingedSite.Tensor.Relative.IsRelativelyFlat R ((stageLayer K s).X n) := by
  apply SheafOfModules.RingedSite.Tensor.Relative.sheafification_isRelativelyFlat_of_free
  intro U
  change Module.Free (R.obj.obj U)
    (((PresheafOfModules.CellReplacement.cells
      (PresheafOfModules.CellReplacement.stage (underlying K) s).augmentation n).obj U)
      →₀ R.obj.obj U)
  infer_instance

theorem stageLayer_tensor_exact
    (s : ℕ) (j : ℤ)
    (S : ShortComplex (RightModule R))
    (hS : S.Exact)
    [((relativeTensorCurried (R := R)).flip.obj ((stageLayer K s).X j)).PreservesZeroMorphisms] :
    (S.map ((relativeTensorCurried (R := R)).flip.obj ((stageLayer K s).X j))).Exact := by
  let F := (relativeTensorCurried (R := R)).flip.obj ((stageLayer K s).X j)
  letI : F.PreservesMonomorphisms := ⟨fun f _ => stageLayer_isRelativelyFlat K s j f⟩
  letI : ∀ {P Q : RightModule R} (f : P ⟶ Q),
      PreservesColimit (parallelPair f 0) F := fun f =>
    SheafOfModules.RingedSite.Tensor.Relative.tensorRight_preservesCokernel R
      ((stageLayer K s).X j) f
  letI : F.PreservesHomology :=
    Functor.preservesHomology_of_preservesMonos_and_cokernels F
  exact hS.map F

theorem stageLayer_isKFlatFor (s : ℕ)
    [(relativeTensorCurried (R := R)).PreservesZeroMorphisms]
    [∀ X : RightModule R, ((relativeTensorCurried (R := R)).obj X).PreservesZeroMorphisms] :
    (stageLayer K s).IsKFlatFor (relativeTensorCurried (R := R)) := by
  letI : HasCoproducts.{0} (Sheaf J AddCommGrpCat.{w}) := fun _ ↦
    hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{w})
  letI : AB5OfSize.{w, w} (Sheaf J AddCommGrpCat.{w}) :=
    CategoryTheory.AbelianSheaf.ab5_of_hasSheafify J
  letI : AB5OfSize.{0, 0} (Sheaf J AddCommGrpCat.{w}) :=
    AB5OfSize_shrink.{0, 0, w, w} (Sheaf J AddCommGrpCat.{w})
  letI : HasFiniteBiproducts (Sheaf J AddCommGrpCat.{w}) :=
    CategoryTheory.Abelian.hasFiniteBiproducts
  letI : AB4OfSize.{0} (Sheaf J AddCommGrpCat.{w}) := AB4.of_AB5 _
  apply CochainComplex.IsKFlatFor.of_zeroDifferential
    (relativeTensorCurried (R := R)) (stageLayer K s)
  · intro i j
    change CochainComplex.of.d (stageLayer K s).X (fun _ ↦ 0) i j = 0
    unfold CochainComplex.of.d
    split_ifs <;> simp
  · intro j S hS
    exact stageLayer_tensor_exact K s j S hS

open scoped ZeroObject in
theorem stage_zero_isKFlatFor
    [(relativeTensorCurried (R := R)).PreservesZeroMorphisms]
    [∀ X : RightModule R, ((relativeTensorCurried (R := R)).obj X).PreservesZeroMorphisms] :
    (stage K 0).IsKFlatFor (relativeTensorCurried (R := R)) := by
  have hz (j : ℤ) : CategoryTheory.Limits.IsZero ((stage K 0).X j) := by
    change CategoryTheory.Limits.IsZero
      ((PresheafOfModules.sheafification (𝟙 R.obj)).obj
        ((0 : CochainComplex (PresheafOfModules.{w} R.obj) ℤ).X j))
    exact Functor.map_isZero _ (Functor.map_isZero
      (HomologicalComplex.eval _ (ComplexShape.up ℤ) j)
      (CategoryTheory.Limits.isZero_zero _))
  intro M inst hM n
  apply ShortComplex.exact_of_isZero_X₂
  apply (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i j hij
  exact (Functor.map_isZero ((relativeTensorCurried (R := R)).obj (M.X i))
    (hz j)).eq_of_src _ _

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem stage_succ_isKFlatFor (s : ℕ)
    [(relativeTensorCurried (R := R)).PreservesZeroMorphisms]
    [∀ X : RightModule R, ((relativeTensorCurried (R := R)).obj X).PreservesZeroMorphisms]
    (h : (stage K s).IsKFlatFor (relativeTensorCurried (R := R))) :
    (stage K (s + 1)).IsKFlatFor (relativeTensorCurried (R := R)) := by
  intro M inst hM
  let G := relativeTensorCurried (R := R)
  let T := (G.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)).obj M
  letI : T.PreservesZeroMorphisms := ⟨by
    intro L L'
    ext p q
    simp [T]⟩
  let S := ShortComplex.mk (stageMap K s) (stageProjection K s) (by
    ext n : 1
    exact (stageTermSequence K s n).zero)
  let B := S.map T
  let total (L : CochainComplex (LeftModule R) ℤ) :
      HomologicalComplex.HasMapBifunctor M L G (ComplexShape.up ℤ) := by
    intro n
    letI : HasColimitsOfShape
        (Discrete ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n}))
        (Sheaf J AddCommGrpCat.{w}) :=
      hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{w})
    exact HasColimitsOfShape.has_colimit _
  letI : ∀ L : CochainComplex (LeftModule R) ℤ,
      HomologicalComplex.HasMapBifunctor M L G (ComplexShape.up ℤ) := total
  letI : B.X₁.HasTotal (ComplexShape.up ℤ) := total (stage K s)
  letI : B.X₂.HasTotal (ComplexShape.up ℤ) := total (stage K (s + 1))
  letI : B.X₃.HasTotal (ComplexShape.up ℤ) := total (stageLayer K s)
  have hB := HomologicalComplex₂.FlatTotal.Total.ShortComplex.shortExact B
    (fun p q ↦ (stageTermSplitting K s q).map (G.obj (M.X p)))
  exact hB.acyclic_X₂ (h hM) (stageLayer_isKFlatFor K s hM)

theorem stage_isKFlatFor (s : ℕ)
    [(relativeTensorCurried (R := R)).PreservesZeroMorphisms]
    [∀ X : RightModule R, ((relativeTensorCurried (R := R)).obj X).PreservesZeroMorphisms] :
    (stage K s).IsKFlatFor (relativeTensorCurried (R := R)) := by
  induction s with
  | zero => exact stage_zero_isKFlatFor K
  | succ s ih => exact stage_succ_isKFlatFor K s ih

private def rightPresheaf (X : RightModule R) : RightPresheaf R.obj := by
  change PresheafOfModules (oppositePresheaf R.obj)
  exact X.val

private def presheafTensorLeft (X : RightModule R) :
    PresheafOfModules.{w} R.obj ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w}) where
  obj P := SheafOfModules.RingedSite.Tensor.Relative.presheaf R.obj (rightPresheaf X) P
  map f := SheafOfModules.RingedSite.Tensor.Relative.presheafMap R.obj (𝟙 (rightPresheaf X)) f
  map_id P := SheafOfModules.RingedSite.Tensor.Relative.presheafMap_id R.obj
  map_comp f g := by
    simpa only [Category.id_comp] using SheafOfModules.RingedSite.Tensor.Relative.presheafMap_comp
      R.obj (𝟙 (rightPresheaf X)) f (𝟙 (rightPresheaf X)) g

private def presheafTensorLeftEvaluationIso (X : RightModule R) (U : Cᵒᵖ) :
    presheafTensorLeft X ⋙ (CategoryTheory.evaluation Cᵒᵖ AddCommGrpCat).obj U ≅
      PresheafOfModules.evaluation R.obj U ⋙
        SheafOfModules.RingedSite.Tensor.Relative.moduleTensor (R.obj.obj U)
          ((rightPresheaf X).obj U) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

private instance presheafTensorLeft_preservesColimits (X : RightModule R) :
    PreservesColimitsOfSize.{w, w} (presheafTensorLeft X) where
  preservesColimitsOfShape {K} := by
    intro _
    apply preservesColimitsOfShape_of_evaluation
    intro U
    letI : PreservesColimitsOfShape K
        (PresheafOfModules.evaluation R.obj U) := inferInstance
    let h := (SheafOfModules.RingedSite.Tensor.Relative.moduleTensorAdjunction
      (R.obj.obj U) ((rightPresheaf X).obj U)).leftAdjoint_preservesColimits
    letI : PreservesColimitsOfShape K
        (SheafOfModules.RingedSite.Tensor.Relative.moduleTensor
          (R.obj.obj U) ((rightPresheaf X).obj U)) := h.preservesColimitsOfShape
    exact preservesColimitsOfShape_of_natIso
      (presheafTensorLeftEvaluationIso X U).symm

private def relativeTensorLeft (X : RightModule R) :
    LeftModule R ⥤ Sheaf J AddCommGrpCat.{w} where
  obj N := SheafOfModules.RingedSite.Tensor.Relative.associated R (rightPresheaf X) N.val
  map f := (presheafToSheaf J AddCommGrpCat.{w}).map
    (SheafOfModules.RingedSite.Tensor.Relative.presheafMap R.obj (𝟙 (rightPresheaf X)) f.val)
  map_id N := by
    change (presheafToSheaf J AddCommGrpCat).map
      (SheafOfModules.RingedSite.Tensor.Relative.presheafMap R.obj
        (𝟙 (rightPresheaf X)) (𝟙 N.val)) = _
    rw [SheafOfModules.RingedSite.Tensor.Relative.presheafMap_id]
    exact (presheafToSheaf J AddCommGrpCat).map_id _
  map_comp f g := by
    simp only [SheafOfModules.RingedSite.Tensor.Relative.associated]
    change (presheafToSheaf J AddCommGrpCat).map
        (SheafOfModules.RingedSite.Tensor.Relative.presheafMap R.obj
        (𝟙 (rightPresheaf X)) (f.val ≫ g.val)) = _
    rw [← (presheafToSheaf J AddCommGrpCat).map_comp]
    exact congrArg (presheafToSheaf J AddCommGrpCat).map
      (by simpa only [Category.id_comp] using
        (SheafOfModules.RingedSite.Tensor.Relative.presheafMap_comp R.obj
          (𝟙 (rightPresheaf X)) f.val (𝟙 (rightPresheaf X)) g.val))

private theorem sheafificationUnit_naturality
    {P Q : PresheafOfModules.{w} R.obj} (f : P ⟶ Q) :
    f ≫ SheafOfModules.RingedSite.Tensor.Relative.sheafificationUnit R Q =
      SheafOfModules.RingedSite.Tensor.Relative.sheafificationUnit R P ≫
        ((PresheafOfModules.sheafification (𝟙 R.obj)).map f).val := by
  apply (PresheafOfModules.toPresheaf _).map_injective
  exact toSheafify_naturality J ((PresheafOfModules.toPresheaf _).map f)

private noncomputable def relativeTensorSheafificationRightIso (X : RightModule R)
    (P : PresheafOfModules.{w} R.obj) :
    SheafOfModules.RingedSite.Tensor.Relative.associated R (rightPresheaf X) P ≅
      SheafOfModules.RingedSite.Tensor.Relative.associated R (rightPresheaf X)
        ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P).val := by
  letI := SheafOfModules.RingedSite.Tensor.Relative.relativeTensorSheafificationRightMap_isIso
    R (rightPresheaf X) P
  exact asIso (SheafOfModules.RingedSite.Tensor.Relative.relativeTensorSheafificationRightMap
    R (rightPresheaf X) P)

private def relativeTensorLeftSheafificationIso (X : RightModule R) :
    presheafTensorLeft X ⋙ presheafToSheaf J AddCommGrpCat.{w} ≅
      PresheafOfModules.sheafification (𝟙 R.obj) ⋙ relativeTensorLeft X :=
  NatIso.ofComponents (fun P => relativeTensorSheafificationRightIso X P) (by
      intro P Q f
      change (presheafToSheaf J AddCommGrpCat).map
          (SheafOfModules.RingedSite.Tensor.Relative.presheafMap R.obj
            (𝟙 (rightPresheaf X)) f) ≫
        (presheafToSheaf J AddCommGrpCat).map
          (SheafOfModules.RingedSite.Tensor.Relative.presheafMap R.obj
            (𝟙 (rightPresheaf X))
            (SheafOfModules.RingedSite.Tensor.Relative.sheafificationUnit R Q)) =
        (presheafToSheaf J AddCommGrpCat).map
          (SheafOfModules.RingedSite.Tensor.Relative.presheafMap R.obj
            (𝟙 (rightPresheaf X))
            (SheafOfModules.RingedSite.Tensor.Relative.sheafificationUnit R P)) ≫
          (presheafToSheaf J AddCommGrpCat).map
            (SheafOfModules.RingedSite.Tensor.Relative.presheafMap R.obj (𝟙 (rightPresheaf X))
              ((PresheafOfModules.sheafification (𝟙 R.obj)).map f).val)
      simp only [← Functor.map_comp, ←
        SheafOfModules.RingedSite.Tensor.Relative.presheafMap_comp, Category.id_comp]
      rw [sheafificationUnit_naturality])

private instance relativeTensorLeft_preservesColimits (X : RightModule R) :
    PreservesColimitsOfSize.{w, w} (relativeTensorLeft X) where
  preservesColimitsOfShape {K} := by
    intro _
    let L := PresheafOfModules.sheafification (𝟙 R.obj)
    let I := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
    let H := relativeTensorLeft X
    let Q := presheafTensorLeft X ⋙ presheafToSheaf J AddCommGrpCat.{w}
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
    letI : PreservesColimitsOfSize.{w, w} L := adj.leftAdjoint_preservesColimits
    letI : PreservesColimitsOfSize.{w, w} (presheafToSheaf J AddCommGrpCat) :=
      (CategoryTheory.sheafificationAdjunction J AddCommGrpCat).leftAdjoint_preservesColimits
    letI : PreservesColimitsOfSize.{w, w} Q := by
      dsimp [Q]
      infer_instance
    letI : PreservesColimitsOfSize.{w, w} (L ⋙ H) :=
      preservesColimits_of_natIso (relativeTensorLeftSheafificationIso X)
    exact ⟨fun {F} => by
      let hc := colimit.isColimit (F ⋙ I)
      letI : PreservesColimit ((F ⋙ I) ⋙ L) H :=
        preservesColimit_of_preserves_colimit_cocone
          (isColimitOfPreserves L hc) (isColimitOfPreserves (L ⋙ H) hc)
      exact preservesColimit_of_iso_diagram (K₁ := (F ⋙ I) ⋙ L) H
        (Functor.isoWhiskerLeft F (asIso adj.counit))⟩

set_option maxHeartbeats 1000000 in
theorem relativeTensorCurried_preservesSequentialColimits
    (X : RightModule R) :
    PreservesColimitsOfShape ℕ ((relativeTensorCurried (R := R)).obj X) := by
  change PreservesColimitsOfShape ℕ (relativeTensorLeft X)
  letI := preservesSmallestColimits_of_preservesColimits (relativeTensorLeft X)
  infer_instance

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem presheaf_exactSequentialColimits
    [HasSheafify J AddCommGrpCat.{w}] :
    HasExactColimitsOfShape ℕ (PresheafOfModules.{w} R.obj) := by
  letI : AB5OfSize.{0, 0} AddCommGrpCat.{w} :=
    AB5OfSize_of_univLE.{0, 0, w, w} _
  let F := PresheafOfModules.toPresheaf R.obj
  letI : F.ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_reflectsMonomorphisms_of_reflectsEpimorphisms F
  letI : ReflectsFiniteLimits F := reflectsFiniteLimits_of_reflectsIsomorphisms F
  exact HasExactColimitsOfShape.domain_of_functor ℕ F

private theorem exactSequentialColimits
    [HasSheafify J AddCommGrpCat.{w}] :
    HasExactColimitsOfShape ℕ (LeftModule R) := by
  letI := presheaf_exactSequentialColimits (R := R)
  exact (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).hasExactColimitsOfShape ℕ

set_option backward.isDefEq.respectTransparency false in
/-- The actual displayed cell model is relatively K-flat over an arbitrary ring sheaf.
The stage diagram is the specified sequential colimit, and the fixed-right tensor
functors preserve that colimit by the canonical tensor-left comparison. -/
theorem model_isKFlatFor
    [HasSheafify J AddCommGrpCat.{w}]
    [(relativeTensorCurried (R := R)).PreservesZeroMorphisms]
    [∀ X : RightModule R, ((relativeTensorCurried (R := R)).obj X).PreservesZeroMorphisms] :
    (model K).IsKFlatFor (relativeTensorCurried (R := R)) := by
  let G := relativeTensorCurried (R := R)
  let F := SheafOfModules.CellReplacement.stageDiagram K
  letI : HasExactColimitsOfShape ℕ (Sheaf J AddCommGrpCat.{w}) :=
    CategoryTheory.AbelianSheaf.hasExactSequentialColimits_of_hasSheafify J
  letI : HasExactColimitsOfShape ℕ (LeftModule R) :=
    exactSequentialColimits (R := R)
  letI : ∀ (M : CochainComplex (RightModule R) ℤ)
      (L : CochainComplex (LeftModule R) ℤ),
      HomologicalComplex.HasMapBifunctor M L G (ComplexShape.up ℤ) := by
    intro M L j
    letI : HasColimitsOfShape
        (Discrete ((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {j}))
        (Sheaf J AddCommGrpCat.{w}) :=
      hasColimitsOfShape_of_reflective (sheafToPresheaf J AddCommGrpCat.{w})
    exact HasColimitsOfShape.has_colimit _
  letI : ∀ X : RightModule R, PreservesColimitsOfShape ℕ (G.obj X) := by
    intro X
    exact relativeTensorCurried_preservesSequentialColimits X
  change (model K).IsKFlatFor G
  have hcol : (colimit F).IsKFlatFor G :=
    CochainComplex.IsKFlatFor.colimit_of_exact
      (G := G) F (fun s ↦ stage_isKFlatFor K s)
  exact CochainComplex.IsKFlatFor.of_iso hcol
    (show colimit F ≅ model K from (SheafOfModules.CellReplacement.modelColimitIso K).symm)



/-- Relative K-flatness and flat terms over a possibly noncommutative ring sheaf.
The test complexes consist of right modules and the tensor takes values in additive sheaves. -/
def relativeGood [HasSheafify J AddCommGrpCat.{w}]
    (L : CochainComplex (SheafOfModules.{w} R) ℤ) : Prop :=
  L.IsKFlatFor (relativeTensorCurried (R := R)) ∧
    ∀ n, SheafOfModules.RingedSite.Tensor.Relative.IsRelativelyFlat R (L.X n)

/-- The actual cell model has both relative properties over the original ring sheaf. -/
theorem model_relativeGood [HasSheafify J AddCommGrpCat.{w}] :
    relativeGood (model K) :=
  ⟨model_isKFlatFor K, model_isRelativelyFlat K⟩

end SheafOfModules.CellReplacement
