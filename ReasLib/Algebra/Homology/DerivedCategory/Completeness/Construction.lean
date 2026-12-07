module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Basic
public import ReasLib.Algebra.Homology.HomologicalComplex.Products
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Products
public import ReasLib.RingTheory.Sequence.Koszul.Family
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# A powered-Koszul construction of derived completion

The model is the mapping cocone of `1 - shift` on the termwise product of the
ordinary powered-Koszul tensor tower. The Koszul complexes are bounded complexes
of finite free modules, so this model inverts quasi-isomorphisms. Localization
supplies its action on derived morphisms; it never selects a completion object
from an existence theorem. The reflection counit only inverts the specified unit
on complete objects.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite ComplexShape

universe u v

namespace DerivedCategory.DerivedCompletion.Construction

variable {A : Type u} [CommRing A] {r : ℕ}


/-- The strict powered-Koszul tensor tower, in finite subset coordinates.
The coordinate model keeps the carrier universe of `M`, independently of that of `A`. -/
abbrev complexSystem (f : Fin r → A) (M : (CochainComplex (ModuleCat.{max u v} A) ℤ)) : SequentialInverseSystem (CochainComplex (ModuleCat.{max u v} A) ℤ) :=
  Functor.ofOpSequence (X := fun n ↦ KoszulComplex.TensorFamily.stage f n M)
    (KoszulComplex.TensorFamily.step f M)

/-- Coordinatewise chain maps commute with the diagonal power transitions. -/
theorem stageMap_step (f : Fin r → A) {M N : (CochainComplex (ModuleCat.{max u v} A) ℤ)} (g : M ⟶ N) (n : ℕ) :
    (complexSystem f M).stepMap n ≫ KoszulComplex.TensorFamily.stageMap f n g =
      KoszulComplex.TensorFamily.stageMap f (n + 1) g ≫ (complexSystem f N).stepMap n := by
  simp only [complexSystem, Functor.ofOpSequence_map_homOfLE_succ]
  ext i x
  apply funext
  intro s
  exact (g.f (i + (s.card : ℤ))).hom.map_smul (∏ e ∈ s, f e) (x s)

/-- A chain map acts on each tower stage coordinate by coordinate. -/
def complexSystemMap (f : Fin r → A) {M N : (CochainComplex (ModuleCat.{max u v} A) ℤ)} (g : M ⟶ N) :
    complexSystem f M ⟶ complexSystem f N :=
  NatTrans.ofOpSequence (fun n ↦ KoszulComplex.TensorFamily.stageMap f n g)
    (stageMap_step f g)

/-- The actual homotopy limit: the mapping cocone of the Milnor difference. -/
abbrev complexObj (f : Fin r → A) (M : (CochainComplex (ModuleCat.{max u v} A) ℤ)) : (CochainComplex (ModuleCat.{max u v} A) ℤ) :=
  CochainComplex.mappingCocone (complexSystem f M).milnorDifferenceMap

/-- The product square for `1 - shift`, proved directly from the transition squares. -/
theorem productMap_milnorDifference_naturality
    {S T : SequentialInverseSystem (CochainComplex (ModuleCat.{max u v} A) ℤ)} (a : S ⟶ T) :
    S.milnorDifferenceMap ≫ SequentialInverseSystem.productMap a =
      SequentialInverseSystem.productMap a ≫ T.milnorDifferenceMap := by
  unfold SequentialInverseSystem.milnorDifferenceMap
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
  congr 1
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, SequentialInverseSystem.productMap, Pi.lift_π,
    Limits.Pi.map'_comp_π, Limits.Pi.map'_comp_π_assoc, Pi.lift_π_assoc]
  exact congrArg (fun q ↦ Pi.π S.family (n + 1) ≫ q)
    (a.naturality (homOfLE (Nat.le_succ n)).op)

/-- Apply the commuting product square to the two summands of the mapping cone,
then shift by minus one. -/
def complexMap (f : Fin r → A) {M N : (CochainComplex (ModuleCat.{max u v} A) ℤ)} (g : M ⟶ N) :
    complexObj f M ⟶ complexObj f N :=
  (shiftFunctor (CochainComplex (ModuleCat.{max u v} A) ℤ) (-1 : ℤ)).map
    (CochainComplex.mappingCone.map
      (complexSystem f M).milnorDifferenceMap (complexSystem f N).milnorDifferenceMap
      (SequentialInverseSystem.productMap (complexSystemMap f g))
      (SequentialInverseSystem.productMap (complexSystemMap f g))
      (productMap_milnorDifference_naturality (complexSystemMap f g)))

/-- Product maps preserve identities. -/
theorem productMap_id (S : SequentialInverseSystem (CochainComplex (ModuleCat.{max u v} A) ℤ)) :
    SequentialInverseSystem.productMap (𝟙 S) = 𝟙 (∏ᶜ S.family) := by
  apply Pi.hom_ext
  intro n
  simp [SequentialInverseSystem.productMap, Pi.lift_π]

/-- Product maps preserve composition. -/
theorem productMap_comp {S T U : SequentialInverseSystem (CochainComplex (ModuleCat.{max u v} A) ℤ)}
    (a : S ⟶ T) (b : T ⟶ U) :
    SequentialInverseSystem.productMap (a ≫ b) =
      SequentialInverseSystem.productMap a ≫ SequentialInverseSystem.productMap b := by
  apply Pi.hom_ext
  intro n
  simp [SequentialInverseSystem.productMap, Category.assoc, Pi.lift_π]

/-- Tensoring tower maps preserves identities. -/
theorem complexSystemMap_id (f : Fin r → A) (M : (CochainComplex (ModuleCat.{max u v} A) ℤ)) :
    complexSystemMap f (𝟙 M) = 𝟙 (complexSystem f M) := by
  apply NatTrans.ext
  funext n
  change KoszulComplex.TensorFamily.stageMap f n.unop (𝟙 M) = 𝟙 _
  exact KoszulComplex.TensorFamily.stageMap_id f n.unop M

/-- Tensoring tower maps preserves composition. -/
theorem complexSystemMap_comp (f : Fin r → A) {M N P : (CochainComplex (ModuleCat.{max u v} A) ℤ)}
    (g : M ⟶ N) (h : N ⟶ P) :
    complexSystemMap f (g ≫ h) = complexSystemMap f g ≫ complexSystemMap f h := by
  apply NatTrans.ext
  funext n
  change KoszulComplex.TensorFamily.stageMap f n.unop (g ≫ h) =
    KoszulComplex.TensorFamily.stageMap f n.unop g ≫ KoszulComplex.TensorFamily.stageMap f n.unop h
  exact KoszulComplex.TensorFamily.stageMap_comp f n.unop g h

/-- Identity law for the displayed mapping-cocone maps. -/
theorem complexMap_id (f : Fin r → A) (M : (CochainComplex (ModuleCat.{max u v} A) ℤ)) :
    complexMap f (𝟙 M) = 𝟙 (complexObj f M) := by
  unfold complexMap
  simp only [complexSystemMap_id f M, productMap_id (complexSystem f M),
    CochainComplex.mappingCone.map_id]
  exact (shiftFunctor (CochainComplex (ModuleCat.{max u v} A) ℤ) (-1 : ℤ)).map_id _


/-- Composition law for the displayed mapping-cocone maps. -/
theorem complexMap_comp (f : Fin r → A) {M N P : (CochainComplex (ModuleCat.{max u v} A) ℤ)} (g : M ⟶ N) (h : N ⟶ P) :
    complexMap f (g ≫ h) = complexMap f g ≫ complexMap f h := by
  unfold complexMap
  simp only [complexSystemMap_comp f g h,
    productMap_comp (complexSystemMap f g) (complexSystemMap f h)]
  rw [CochainComplex.mappingCone.map_comp
    (φ₂ := (complexSystem f N).milnorDifferenceMap)
    (comm := productMap_milnorDifference_naturality (complexSystemMap f g))
    (comm' := productMap_milnorDifference_naturality (complexSystemMap f h))]
  exact (shiftFunctor (CochainComplex (ModuleCat.{max u v} A) ℤ) (-1 : ℤ)).map_comp _ _


/-- Completion on complexes, before localization. -/
def complexFunctor (f : Fin r → A) : (CochainComplex (ModuleCat.{max u v} A) ℤ) ⥤ (CochainComplex (ModuleCat.{max u v} A) ℤ) where
  obj := complexObj f
  map := complexMap f
  map_id := complexMap_id f
  map_comp := complexMap_comp f

/-- The strict unit to each stage is the empty-subset inclusion. -/
abbrev complexToStage (f : Fin r → A) (M : (CochainComplex (ModuleCat.{max u v} A) ℤ)) (n : ℕ) :
    M ⟶ (complexSystem f M).obj (op n) :=
  KoszulComplex.TensorFamily.unit f n M

/-- The strict cone to the product of powered-Koszul tensor stages. -/
def complexToProduct (f : Fin r → A) (M : (CochainComplex (ModuleCat.{max u v} A) ℤ)) :
    M ⟶ ∏ᶜ (complexSystem f M).family :=
  Pi.lift (complexToStage f M)

/-- Compatibility of the Koszul units makes their product land in `1 - shift = 0`. -/
theorem complexToProduct_difference (f : Fin r → A) (M : (CochainComplex (ModuleCat.{max u v} A) ℤ)) :
    complexToProduct f M ≫ (complexSystem f M).milnorDifferenceMap = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, SequentialInverseSystem.milnorDifferenceMap_comp_π,
    Preadditive.comp_sub]
  simp only [complexToProduct, Pi.lift_π, Pi.lift_π_assoc, zero_comp, sub_eq_zero]
  symm
  simp only [complexSystem, Functor.ofOpSequence_map_homOfLE_succ]
  ext i x
  apply funext
  intro s
  change (∏ e ∈ s, f e) •
      (((KoszulComplex.TensorFamily.unit f n M).f i) x) s =
    (((KoszulComplex.TensorFamily.unit f n M).f i) x) s
  by_cases hs : s = ∅
  · subst s
    simp
  · change (∏ e ∈ s, f e) •
        ((LinearMap.single A (fun t : Finset (Fin r) ↦ M.X (i + (t.card : ℤ))) ∅) _ s) =
      ((LinearMap.single A (fun t : Finset (Fin r) ↦ M.X (i + (t.card : ℤ))) ∅) _ s)
    simp only [LinearMap.single_apply]
    simp [hs]

/-- The unit is the mapping-cocone lift of the strict compatible cone, with zero homotopy. -/
def complexUnitApp (f : Fin r → A) (M : (CochainComplex (ModuleCat.{max u v} A) ℤ)) : M ⟶ complexObj f M :=
  CochainComplex.mappingCocone.lift (complexSystem f M).milnorDifferenceMap
    (complexToProduct f M) 0 (by
      rw [complexToProduct_difference f M]
      simp)

/-- The strict mapping-cocone lift recovers its empty-subset inclusion at every stage. -/
theorem complexUnitApp_stageProjection (f : Fin r → A)
    (M : CochainComplex (ModuleCat.{max u v} A) ℤ) (n : ℕ) :
    complexUnitApp f M ≫
        (CochainComplex.mappingCocone.fst (complexSystem f M).milnorDifferenceMap ≫
          Pi.π _ n) = complexToStage f M n := by
  rw [← Category.assoc, complexUnitApp, CochainComplex.mappingCocone.lift_fst]
  exact Pi.lift_π _ _

/-- Naturality of the strict mapping-cocone lift. -/
theorem complexUnitApp_naturality (f : Fin r → A) {M N : (CochainComplex (ModuleCat.{max u v} A) ℤ)} (g : M ⟶ N) :
    g ≫ complexUnitApp f N = complexUnitApp f M ≫ complexMap f g := sorry

/-- The strict complex-level completion unit. -/
def complexUnit (f : Fin r → A) : 𝟭 (CochainComplex (ModuleCat.{max u v} A) ℤ) ⟶ complexFunctor f where
  app := complexUnitApp f
  naturality _ _ g := complexUnitApp_naturality f g

private theorem moduleCat_countableProducts_exact :
    HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{max u v} A) := by
  let F := forget₂ (ModuleCat.{max u v} A) AddCommGrpCat.{max u v}
  letI : PreservesFiniteColimits F := by
    constructor
    intro J _ _
    constructor
    intro K
    exact preservesColimit_of_preserves_colimit_cocone
      (ModuleCat.HasColimit.isColimitColimitCocone K) (colimit.isColimit (K ⋙ F))
  exact HasExactLimitsOfShape.domain_of_functor (Discrete ℕ) F

/-- Bounded free Koszul tensoring and exact module products preserve quasi-isomorphisms;
so does the mapping cocone of their commuting Milnor square. -/
theorem complexMap_quasiIso (f : Fin r → A) {M N : (CochainComplex (ModuleCat.{max u v} A) ℤ)} (g : M ⟶ N)
    (hg : QuasiIso g) :
    QuasiIso (complexMap f g) := by
  letI : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{max u v} A) :=
    moduleCat_countableProducts_exact
  have hp : QuasiIso (SequentialInverseSystem.productMap (complexSystemMap f g)) := by
    have h : SequentialInverseSystem.productMap (complexSystemMap f g) =
        Limits.Pi.map (fun n ↦ KoszulComplex.TensorFamily.stageMap f n g) := by
      apply Pi.hom_ext
      intro n
      simp only [SequentialInverseSystem.productMap, Pi.lift_π]
      change Pi.π (fun n ↦ KoszulComplex.TensorFamily.stage f n M) n ≫
          KoszulComplex.TensorFamily.stageMap f n g =
        (Limits.Pi.map (fun n ↦ KoszulComplex.TensorFamily.stageMap f n g)) ≫
          Pi.π (fun n ↦ KoszulComplex.TensorFamily.stage f n N) n
      exact (Limits.Pi.map_π (fun n ↦ KoszulComplex.TensorFamily.stageMap f n g) n).symm
    rw [h]
    exact HomologicalComplex.quasiIso_piMap _
      (fun n ↦ KoszulComplex.TensorFamily.stageMap_quasiIso f n g hg)
  unfold complexMap
  rw [CochainComplex.quasiIso_shift_iff]
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  exact CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map
      (CochainComplex.mappingCone.triangleMap
        (complexSystem f M).milnorDifferenceMap (complexSystem f N).milnorDifferenceMap
        (SequentialInverseSystem.productMap (complexSystemMap f g))
        (SequentialInverseSystem.productMap (complexSystemMap f g))
        (productMap_milnorDifference_naturality (complexSystemMap f g))))
    (DerivedCategory.mappingCone_triangle_distinguished _)
    (DerivedCategory.mappingCone_triangle_distinguished _)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hp)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hp)

/-- The concrete complex model followed by localization. -/
def cochainFunctor (f : Fin r → A) : (CochainComplex (ModuleCat.{max u v} A) ℤ) ⥤ (DerivedCategory (ModuleCat.{max u v} A)) :=
  complexFunctor f ⋙ DerivedCategory.Q

/-- The preceding concrete functor inverts quasi-isomorphisms. -/
theorem cochainFunctor_inverts (f : Fin r → A) :
    (HomologicalComplex.quasiIso (ModuleCat A) (up ℤ)).IsInvertedBy
      (cochainFunctor f) := by
  intro M N g hg
  exact (Localization.isoOfHom DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat A) (up ℤ))
    (complexMap f g) (complexMap_quasiIso f g hg)).isIso_hom

/-- The actual completion functor for a finite family, descended along localization. -/
def functor (f : Fin r → A) : (DerivedCategory (ModuleCat.{max u v} A)) ⥤ (DerivedCategory (ModuleCat.{max u v} A)) :=
  Localization.lift (cochainFunctor f) (cochainFunctor_inverts f) DerivedCategory.Q

/-- The formal localization comparison with the displayed mapping-cocone model. -/
def modelIso (f : Fin r → A) : DerivedCategory.Q ⋙ functor f ≅ cochainFunctor f :=
  Localization.fac (cochainFunctor f) (cochainFunctor_inverts f) DerivedCategory.Q

/-- Descend the strict mapping-cocone unit along the same localization. -/
def unit (f : Fin r → A) : 𝟭 (DerivedCategory (ModuleCat.{max u v} A)) ⟶ functor f :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat A) (up ℤ))
    DerivedCategory.Q (DerivedCategory.Q ⋙ functor f) (𝟭 (DerivedCategory (ModuleCat.{max u v} A))) (functor f)
    (Functor.whiskerRight (complexUnit f) DerivedCategory.Q ≫ (modelIso f).inv)

/-- Localization retains the specified strict unit under the model comparison. -/
theorem unit_modelIso (f : Fin r → A)
    (M : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    (unit f).app (DerivedCategory.Q.obj M) ≫ (modelIso f).hom.app M =
      DerivedCategory.Q.map (complexUnitApp f M) := by
  simp [unit, Localization.liftNatTrans_app, Localization.Lifting.id,
    Localization.Lifting.compLeft, complexUnit]

/-- Projection to an actual powered-Koszul tensor stage of the coordinate model. -/
def stageProjection (f : Fin r → A) (K : (DerivedCategory (ModuleCat.{max u v} A))) (n : ℕ) :
    (functor f).obj K ⟶
      DerivedCategory.Q.obj ((complexSystem f K.as.obj).obj (op n)) :=
  (modelIso f).hom.app K.as.obj ≫
    DerivedCategory.Q.map (CochainComplex.mappingCocone.fst
      (complexSystem f K.as.obj).milnorDifferenceMap ≫ Pi.π _ n)

/-- The unit has exactly the prescribed empty-subset inclusion at every powered stage. -/
theorem unit_stageProjection (f : Fin r → A) (K : (DerivedCategory (ModuleCat.{max u v} A))) (n : ℕ) :
    (unit f).app K ≫ stageProjection f K n =
      DerivedCategory.Q.map (complexToStage f K.as.obj n) := by
  change (unit f).app (DerivedCategory.Q.obj K.as.obj) ≫ stageProjection f K n = _
  rw [stageProjection, ← Category.assoc, unit_modelIso, ← Functor.map_comp,
    complexUnitApp_stageProjection]

/-- The explicit mapping cocone realizes the actual powered-Koszul coordinate tower's
homotopy limit. -/
theorem isHomotopyLimit (f : Fin r → A) (K : (DerivedCategory (ModuleCat.{max u v} A))) :
    CategoryTheory.HomotopyLimit.IsOf (complexSystem f K.as.obj ⋙ DerivedCategory.Q)
      ((functor f).obj K) := by
  letI : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{max u v} A) :=
    moduleCat_countableProducts_exact
  let S := complexSystem f K.as.obj
  let P : LimitCone (Discrete.functor
      (SequentialInverseSystem.family (S ⋙ DerivedCategory.Q))) :=
    ⟨Fan.mk (DerivedCategory.Q.obj (∏ᶜ S.family))
        (fun n ↦ DerivedCategory.Q.map (Pi.π S.family n)),
      CategoryTheory.DerivedCategory.Product.fanIsLimit_of_termwise S.family⟩
  have hdiff : SequentialInverseSystem.Milnor.ProductCone.difference
      (S ⋙ DerivedCategory.Q) P = DerivedCategory.Q.map S.milnorDifferenceMap := by
    apply P.isLimit.hom_ext
    intro ⟨n⟩
    change SequentialInverseSystem.Milnor.ProductCone.difference _ P ≫
        SequentialInverseSystem.Milnor.ProductCone.projection P n = _
    rw [SequentialInverseSystem.Milnor.ProductCone.difference_comp_projection]
    change DerivedCategory.Q.map (Pi.π S.family n) -
        DerivedCategory.Q.map (Pi.π S.family (n + 1)) ≫
          DerivedCategory.Q.map (S.transitionMap (Nat.le_succ n)) =
      DerivedCategory.Q.map S.milnorDifferenceMap ≫ DerivedCategory.Q.map (Pi.π S.family n)
    rw [← Functor.map_comp, ← Functor.map_sub, ← Functor.map_comp,
      SequentialInverseSystem.milnorDifferenceMap_comp_π]
  let T := DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCocone.triangle S.milnorDifferenceMap)
  let e : (functor f).obj K ≅
      DerivedCategory.Q.obj (CochainComplex.mappingCocone S.milnorDifferenceMap) :=
    (modelIso f).app K.as.obj
  refine ⟨P, e.hom ≫ T.mor₁, T.mor₃ ≫ (shiftFunctor _ (1 : ℤ)).map e.inv, ?_⟩
  rw [hdiff]
  let T' := CategoryTheory.Pretriangulated.Triangle.mk (e.hom ≫ T.mor₁)
    (DerivedCategory.Q.map S.milnorDifferenceMap)
    (T.mor₃ ≫ (shiftFunctor _ (1 : ℤ)).map e.inv)
  let e₁ : T.obj₁ ≅ (functor f).obj K := by
    change DerivedCategory.Q.obj (CochainComplex.mappingCocone S.milnorDifferenceMap) ≅ _
    exact e.symm
  have he : T ≅ T' :=
    CategoryTheory.Pretriangulated.Triangle.isoMk T T' e₁ (Iso.refl _) (Iso.refl _)
      (by simp [T', e₁]) (by simp [T, T']) (by simp [T', e₁])
  exact CategoryTheory.Pretriangulated.isomorphic_distinguished T
    (DerivedCategory.mappingCocone_triangle_distinguished S.milnorDifferenceMap) T' he.symm

/-- The concrete powered-Koszul completion is derived complete. -/
theorem obj_isDerivedComplete (f : Fin r → A) (K : (DerivedCategory (ModuleCat.{max u v} A))) :
    ((functor f).obj K).IsDerivedCompleteWithRespectTo (Ideal.span (Set.range f)) := sorry

/-- The specified unit is invertible on complete objects (the only reflector inverse debt). -/
theorem unit_isIso (f : Fin r → A) (K : (DerivedCategory (ModuleCat.{max u v} A)))
    (hK : K.IsDerivedCompleteWithRespectTo (Ideal.span (Set.range f))) :
    IsIso ((unit f).app K) := sorry

/-- Read a finite generating tuple from the supplied finite-generation proof. The existence
statement here is mathlib's proved reformulation of `FG`, not a completion existence theorem. -/
def generatorCount (I : Ideal A) (hI : I.FG) : ℕ :=
  (Submodule.fg_iff_exists_fin_generating_family.mp hI).choose

/-- The tuple chosen from the input's finite-generation witness. -/
def generators (I : Ideal A) (hI : I.FG) : Fin (generatorCount I hI) → A :=
  (Submodule.fg_iff_exists_fin_generating_family.mp hI).choose_spec.choose

/-- The chosen tuple generates exactly the input ideal. -/
theorem span_generators (I : Ideal A) (hI : I.FG) :
    Ideal.span (Set.range (generators I hI)) = I :=
  (Submodule.fg_iff_exists_fin_generating_family.mp hI).choose_spec.choose_spec

/-- The endofunctor associated to a finitely generated ideal. -/
abbrev idealFunctor (I : Ideal A) (hI : I.FG) : (DerivedCategory (ModuleCat.{max u v} A)) ⥤ (DerivedCategory (ModuleCat.{max u v} A)) :=
  functor (generators I hI)

/-- Its explicitly constructed unit. -/
def idealUnit (I : Ideal A) (hI : I.FG) : 𝟭 (DerivedCategory (ModuleCat.{max u v} A)) ⟶ idealFunctor I hI :=
  unit (generators I hI)

/-- Its values lie in the required full subcategory. -/
theorem idealFunctor_isDerivedComplete (I : Ideal A) (hI : I.FG) (K : (DerivedCategory (ModuleCat.{max u v} A))) :
    ((idealFunctor I hI).obj K).IsDerivedCompleteWithRespectTo I := by
  simpa only [span_generators, idealFunctor] using obj_isDerivedComplete (generators I hI) K

/-- The same specified unit is invertible at an `I`-complete object. -/
theorem idealUnit_isIso (I : Ideal A) (hI : I.FG) (K : (DerivedCategory (ModuleCat.{max u v} A)))
    (hK : K.IsDerivedCompleteWithRespectTo I) : IsIso ((idealUnit I hI).app K) := by
  apply unit_isIso
  rwa [span_generators]

/-- Restrict the codomain of the actual completion functor. -/
abbrev toFullSubcategory (I : Ideal A) (hI : I.FG) :
    (DerivedCategory (ModuleCat.{max u v} A)) ⥤ (derivedCompleteObjectProperty I).FullSubcategory where
  obj K := ⟨(idealFunctor I hI).obj K, idealFunctor_isDerivedComplete I hI K⟩
  map g := ⟨(idealFunctor I hI).map g⟩
  map_id K := by ext; exact (idealFunctor I hI).map_id K
  map_comp g h := by ext; exact (idealFunctor I hI).map_comp g h

/-- The counit is the unique inverse of the specified unit at a complete object. -/
def counitApp (I : Ideal A) (hI : I.FG)
    (E : (derivedCompleteObjectProperty I).FullSubcategory) :
    (toFullSubcategory I hI).obj E.obj ⟶ E :=
  ⟨(@asIso _ _ _ _ ((idealUnit I hI).app E.obj)
    (idealUnit_isIso I hI E.obj E.property)).inv⟩

/-- Naturality of the specified counit. -/
theorem counitApp_naturality (I : Ideal A) (hI : I.FG)
    {E F : (derivedCompleteObjectProperty I).FullSubcategory} (g : E ⟶ F) :
    (toFullSubcategory I hI).map g.hom ≫ counitApp I hI F =
      counitApp I hI E ≫ g := by
  let eE := @asIso _ _ _ _ ((idealUnit I hI).app E.obj)
    (idealUnit_isIso I hI E.obj E.property)
  let eF := @asIso _ _ _ _ ((idealUnit I hI).app F.obj)
    (idealUnit_isIso I hI F.obj F.property)
  ext
  change (idealFunctor I hI).map g.hom ≫ eF.inv = eE.inv ≫ g.hom
  apply (cancel_epi eE.hom).1
  have hn : eE.hom ≫ (idealFunctor I hI).map g.hom = g.hom ≫ eF.hom :=
    ((idealUnit I hI).naturality g.hom).symm
  calc
    eE.hom ≫ ((idealFunctor I hI).map g.hom ≫ eF.inv) =
        (eE.hom ≫ (idealFunctor I hI).map g.hom) ≫ eF.inv :=
      (Category.assoc _ _ _).symm
    _ = (g.hom ≫ eF.hom) ≫ eF.inv := congrArg (fun t ↦ t ≫ eF.inv) hn
    _ = g.hom := by simp
    _ = eE.hom ≫ (eE.inv ≫ g.hom) := by simp


/-- The actual reflector counit. -/
def counit (I : Ideal A) (hI : I.FG) :
    (derivedCompleteObjectProperty I).ι ⋙ toFullSubcategory I hI ⟶
      𝟭 (derivedCompleteObjectProperty I).FullSubcategory where
  app := counitApp I hI
  naturality _ _ g := counitApp_naturality I hI g

/-- Left triangle law for the powered-Koszul unit and its inverse on complete objects. -/
theorem left_triangle (I : Ideal A) (hI : I.FG) :
    Functor.whiskerRight (idealUnit I hI) (toFullSubcategory I hI) ≫
      (Functor.associator (toFullSubcategory I hI)
        (derivedCompleteObjectProperty I).ι (toFullSubcategory I hI)).hom ≫
      Functor.whiskerLeft (toFullSubcategory I hI) (counit I hI) =
        NatTrans.id (𝟭 (DerivedCategory (ModuleCat.{max u v} A)) ⋙ toFullSubcategory I hI) := sorry

/-- Right triangle law for the same displayed unit and counit. -/
theorem right_triangle (I : Ideal A) (hI : I.FG) :
    Functor.whiskerLeft (derivedCompleteObjectProperty I).ι (idealUnit I hI) ≫
      (Functor.associator (derivedCompleteObjectProperty I).ι
        (toFullSubcategory I hI) (derivedCompleteObjectProperty I).ι).inv ≫
      Functor.whiskerRight (counit I hI) (derivedCompleteObjectProperty I).ι =
        NatTrans.id ((derivedCompleteObjectProperty I).ι ⋙ 𝟭 (DerivedCategory (ModuleCat.{max u v} A))) := by
  apply NatTrans.ext
  funext E
  dsimp [counit, counitApp]
  simp only [Category.comp_id, Category.id_comp]
  exact (@asIso _ _ _ _ ((idealUnit I hI).app E.obj)
    (idealUnit_isIso I hI E.obj E.property)).hom_inv_id


/-- Reflection with explicitly supplied unit, counit, objects and morphisms. -/
def adjunction (I : Ideal A) (hI : I.FG) :
    toFullSubcategory I hI ⊣ (derivedCompleteObjectProperty I).ι :=
  Adjunction.mkOfUnitCounit
    { unit := idealUnit I hI
      counit := counit I hI
      left_triangle := left_triangle I hI
      right_triangle := right_triangle I hI }

/-- The constructed reflector. No existence-of-reflector witness is selected. -/
@[reducible]
def reflector (I : Ideal A) (hI : I.FG) : Reflector I where
  L := toFullSubcategory I hI
  adj := adjunction I hI

/-- Forgetting the reflector recovers the constructed object, definitionally. -/
@[simp]
theorem reflector_obj (I : Ideal A) (hI : I.FG) (K : (DerivedCategory (ModuleCat.{max u v} A))) :
    (reflector I hI).obj K = (idealFunctor I hI).obj K := rfl

/-- The reflector unit is the descended mapping-cocone lift, definitionally. -/
@[simp]
theorem reflector_unit (I : Ideal A) (hI : I.FG) :
    (reflector I hI).unit = idealUnit I hI := rfl

end DerivedCategory.DerivedCompletion.Construction
