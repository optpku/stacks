module

public import ReasLib.CategoryTheory.Sites.CategoryHomology.Bar.Augmentation
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.ExactComplex
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Coeffaceable
public import ReasLib.CategoryTheory.Homology.HomologicalDeltaFunctor.Universal
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.ShrinkYoneda
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homological delta functor of the bar construction

The explicit bar complex is the resolution-independent root for category homology.  This leaf
packages its coefficient functor as an exact chain-complex construction and exposes the resulting
homological delta functor before any derived-category comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace CategoryTheory.CategoryHomology.Bar

variable {C : Type u} [Category.{v} C]
variable [UnivLE.{max u v, w}]

/-- The additive coefficient structure of the simplicial bar construction. -/
@[stacks 08PG "additivity of the simplicial bar construction"]
instance simplicialObjectFunctor.additive :
    (simplicialObjectFunctor (C := C)).Additive := sorry

/-- The bar chain-complex functor in the coefficient presheaf. -/
@[stacks 08PG "functorial bar chain complex"]
noncomputable abbrev complexFunctor :
    (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ ChainComplex AddCommGrpCat.{w} ℕ :=
  simplicialObjectFunctor (C := C) ⋙
    AlgebraicTopology.alternatingFaceMapComplex AddCommGrpCat.{w}

/-- Evaluation of the bar chain-complex functor on a coefficient presheaf. -/
@[simp, stacks 08PG "bar chain-complex functor object formula"]
theorem complexFunctor_obj (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    (complexFunctor (C := C)).obj F = CategoryHomology.complex F := rfl

/-- Evaluation of the bar chain-complex functor on a coefficient morphism. -/
@[simp, stacks 08PG "bar chain-complex functor map formula"]
theorem complexFunctor_map
    {F G : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (f : F ⟶ G) :
    (complexFunctor (C := C)).map f =
      CategoryHomology.complexMap (𝟭 C) f := rfl

/-- The bar chain-complex functor is additive. -/
@[stacks 08PG "additivity of the bar chain-complex functor"]
instance complexFunctor.additive :
    (complexFunctor (C := C)).Additive := sorry

/-- The bar chain-complex functor preserves finite limits. -/
@[stacks 08PG "finite-limit preservation of the bar chain-complex functor"]
instance complexFunctor.preservesFiniteLimits :
    PreservesFiniteLimits (complexFunctor (C := C)) := sorry

/-- The bar chain-complex functor preserves finite colimits. -/
@[stacks 08PG "finite-colimit preservation of the bar chain-complex functor"]
instance complexFunctor.preservesFiniteColimits :
    PreservesFiniteColimits (complexFunctor (C := C)) := sorry

/-- The bar chain-complex functor is exact in coefficients. -/
@[stacks 08PG "exactness of the bar chain-complex functor"]
theorem complexFunctor_exact :
    exactFunctor (Cᵒᵖ ⥤ AddCommGrpCat.{w})
      (ChainComplex AddCommGrpCat.{w} ℕ) (complexFunctor (C := C)) := sorry

/-- The bar chain-complex functor bundled with its exactness property. -/
@[stacks 08PG "bundled exact bar chain-complex functor"]
noncomputable def complexExactFunctor :
    (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ₑ ChainComplex AddCommGrpCat.{w} ℕ :=
  ⟨complexFunctor (C := C), complexFunctor_exact (C := C)⟩

/-- The homological delta functor of the explicit bar construction. -/
@[stacks 08PG "category homology bar delta functor"]
noncomputable def deltaFunctor :
    HomologicalDeltaFunctor (Cᵒᵖ ⥤ AddCommGrpCat.{w}) AddCommGrpCat.{w} :=
  HomologicalDeltaFunctor.ExactComplex.functorBundled (complexExactFunctor (C := C))

/-- The degree branches of the bar delta functor are the bar coefficient functors. -/
@[simp, stacks 08PG "bar delta functor degree formula"]
theorem deltaFunctor_obj (n : ℕ) :
    ((deltaFunctor (C := C) n).obj) =
      coefficientFunctor (C := C) n := sorry

/-- Objectwise evaluation of a bar delta-functor degree is category homology. -/
@[simp, stacks 08PG "bar delta functor object formula"]
theorem deltaFunctor_obj_obj
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    ((deltaFunctor (C := C) n).obj).obj F = homology (C := C) F n := rfl

/-- The connecting map of the bar delta functor is the boundary map of the bar chain-complex
functor. -/
@[simp, stacks 08PG "bar delta functor connecting formula"]
theorem deltaFunctor_δ
    {S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{w})}
    (hS : S.ShortExact) (n : ℕ) :
    (deltaFunctor (C := C)).δ hS n =
      HomologicalDeltaFunctor.ExactComplex.connecting
        (complexExactFunctor (C := C)).1 hS n := rfl

local instance coverLocallySmall : LocallySmall.{w} C where
  hom_small X Y :=
    (@UnivLE.trans.{v, max u v, w} (univLE_max.{v, u}) inferInstance).small (X ⟶ Y)

/-- The free abelian presheaf on the representable at `U`.  Shrinking only changes the
universe of its basis; the basis remains the set of arrows into `U`. -/
noncomputable def freeRepresentable (U : C) : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  shrinkYoneda.{w}.obj U ⋙ AddCommGrpCat.free

/-- The map from a free representable determined by a section at its representing object. -/
noncomputable def freeRepresentableMap (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})
    (U : C) (s : F.obj (Opposite.op U)) : freeRepresentable U ⟶ F where
  app V := AddCommGrpCat.ofHom (FreeAbelianGroup.lift
    (fun f : (shrinkYoneda.{w}.obj U).obj V =>
      F.map (shrinkYonedaObjObjEquiv.{w} f).op s))
  naturality V W f := by
    apply AddCommGrpCat.hom_ext
    apply FreeAbelianGroup.lift_ext
    intro g
    change FreeAbelianGroup.lift _ (FreeAbelianGroup.map _ (FreeAbelianGroup.of g)) =
      F.map f (FreeAbelianGroup.lift _ (FreeAbelianGroup.of g))
    simp only [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of]
    rw [shrinkYonedaObjObjEquiv_obj_map, op_comp, F.map_comp]
    rfl

local instance coverSmallSections (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    Small.{w} (Σ U : C, F.obj (Opposite.op U)) :=
  @small_sigma C (fun U => F.obj (Opposite.op U))
    ((@UnivLE.trans.{u, max u v, w} (univLE_max.{u, v}) inferInstance).small C)
    (fun _ => small_self _)

/-- Index all coefficient sections, in the coefficient universe. -/
noncomputable abbrev coverIndex (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Type w :=
  Shrink.{w} (Σ U : C, F.obj (Opposite.op U))

/-- The object-section pair indexed by a cover summand. -/
noncomputable def coverSection (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (i : coverIndex F) :
    Σ U : C, F.obj (Opposite.op U) :=
  (equivShrink _).symm i

/-- A concrete coproduct of free representables covering the coefficient presheaf. -/
noncomputable def coverObject (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
  ∐ fun i : coverIndex F =>
    (freeRepresentable (coverSection F i).1 : Cᵒᵖ ⥤ AddCommGrpCat.{w})

/-- The covering map sends the basis arrow `f : V ⟶ U` in the summand `(U,s)` to `s|f`. -/
noncomputable def coverπ (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : coverObject F ⟶ F :=
  Sigma.desc (fun i : coverIndex F =>
    freeRepresentableMap F (coverSection F i).1 (coverSection F i).2)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every section is the image of the identity basis vector in its own summand. -/
theorem coverπ_epi (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Epi (coverπ F) := by
  suffices h : ∀ V, Epi ((coverπ F).app V) from
    @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ h
  intro V
  apply ConcreteCategory.epi_of_surjective
  intro s
  let i : coverIndex F := equivShrink (Σ U : C, F.obj (Opposite.op U)) ⟨V.unop, s⟩
  let e := (equivShrink (Σ U : C, F.obj (Opposite.op U))).symm_apply_apply
    ⟨V.unop, s⟩
  have h : coverSection F i = ⟨V.unop, s⟩ := e
  let a : (freeRepresentable (coverSection F i).1).obj V :=
    FreeAbelianGroup.of (shrinkYonedaObjObjEquiv.symm
      (eqToHom (congrArg Sigma.fst h).symm))
  refine ⟨(Sigma.ι (fun j : coverIndex F =>
    freeRepresentable (coverSection F j).1) i).app V a, ?_⟩
  have he := NatTrans.congr_app (Sigma.ι_desc
    (fun j : coverIndex F =>
      freeRepresentableMap F (coverSection F j).1 (coverSection F j).2) i) V
  change ((Sigma.ι _ i ≫ coverπ F).app V) a = s
  unfold coverπ
  rw [he]
  change (FreeAbelianGroup.lift
    (fun g : (shrinkYoneda.{w}.obj (coverSection F i).1).obj V =>
      F.map (shrinkYonedaObjObjEquiv g).op (coverSection F i).2))
        (FreeAbelianGroup.of (shrinkYonedaObjObjEquiv.symm
          (eqToHom (congrArg Sigma.fst h).symm))) = s
  rw [FreeAbelianGroup.lift_apply_of, Equiv.apply_symm_apply]
  generalize hz : coverSection F i = z at h ⊢
  cases h
  simp

/-- Positive bar homology vanishes on coproducts of free representables.  This is the
contracting-homotopy argument of 08PG, together with commutation with coproducts. -/
theorem freeRepresentableCoproduct_homology_isZero (I : Type w) (U : I → C)
    (n : ℕ) (hn : 0 < n) :
    IsZero (homology (C := C) (∐ fun i => (freeRepresentable (U i) : Cᵒᵖ ⥤ AddCommGrpCat.{w})) n) := sorry

/-- The concrete cover, with its vanishing law transported to the delta-functor degree. -/
noncomputable def deltaFunctorCoeffacingCover (n : ℕ)
    (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    Functor.CoeffacingCover ((deltaFunctor (C := C) (n + 1)).obj) F where
  obj := coverObject F
  π := coverπ F
  epi := coverπ_epi F
  zero := (freeRepresentableCoproduct_homology_isZero (coverIndex F)
    (fun i => (coverSection F i).1) (n + 1) (Nat.succ_pos n)).eq_of_src _ _

/-- Positive bar homology is coeffaceable in the coefficient presheaf. -/
@[stacks 08PG "coeffaceability of positive bar homology"]
theorem coefficientFunctor_isCoeffaceable (n : ℕ) (hn : 0 < n) :
    (coefficientFunctor (C := C) n).IsCoeffaceable := by
  intro F
  exact ⟨coverObject F, coverπ F, coverπ_epi F,
    (freeRepresentableCoproduct_homology_isZero (coverIndex F)
      (fun i => (coverSection F i).1) n hn).eq_of_src _ _⟩

/-- Every positive degree of the Bar delta functor is coeffaceable. -/
@[stacks 08PG "coeffaceability of positive Bar delta-functor degrees"]
theorem deltaFunctor_degree_isCoeffaceable (n : ℕ) (hn : 0 < n) :
    ((deltaFunctor (C := C) n).obj).IsCoeffaceable := by
  cases n with
  | zero => omega
  | succ n =>
    intro F
    exact ⟨(deltaFunctorCoeffacingCover n F).obj, (deltaFunctorCoeffacingCover n F).π,
      (deltaFunctorCoeffacingCover n F).epi, (deltaFunctorCoeffacingCover n F).zero⟩

/-- The bar homological delta functor is universal. -/
@[stacks 08PG "universality of the bar homological delta functor"]
instance deltaFunctor.isUniversal :
    HomologicalDeltaFunctor.IsUniversal (deltaFunctor (C := C)) :=
  HomologicalDeltaFunctor.isUniversal_of_coeffacing (deltaFunctor (C := C))
    deltaFunctorCoeffacingCover

section ColimitComparison

variable [HasColimitsOfShape Cᵒᵖ AddCommGrpCat.{w}]

/-- The degree-zero branch of the bar delta functor is canonically the presheaf colimit. -/
@[stacks 08PG "degree-zero bar delta functor is colimit"]
noncomputable def deltaFunctorZeroIso :
    ((deltaFunctor (C := C) 0).obj) ≅
      (colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}) :=
  eqToIso (deltaFunctor_obj (C := C) 0) ≪≫ zeroIso (C := C)

/-- The canonical comparison from any universal homological delta functor extending colimit to
the bar delta functor.  Its maps are obtained through the reusable universal-extension API from
the explicit degree-zero isomorphism. -/
@[stacks 08PG "universal category-homology comparison with the bar delta functor"]
noncomputable def universalIso
    (T : HomologicalDeltaFunctor (Cᵒᵖ ⥤ AddCommGrpCat.{w}) AddCommGrpCat.{w})
    [T.IsUniversal]
    (e₀ : (T 0).obj ≅
      (colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w})) :
    T ≅ deltaFunctor (C := C) := by
  let e := e₀ ≪≫ (deltaFunctorZeroIso (C := C)).symm
  let τ := HomologicalDeltaFunctor.Coeffacing.extension (deltaFunctor (C := C))
    deltaFunctorCoeffacingCover T e.hom
  have hτ : τ = HomologicalDeltaFunctor.IsUniversal.lift e.hom :=
    HomologicalDeltaFunctor.IsUniversal.lift_unique e.hom τ rfl
  exact
    { hom := τ
      inv := HomologicalDeltaFunctor.IsUniversal.lift e.inv
      hom_inv_id := by rw [hτ]; exact HomologicalDeltaFunctor.IsUniversal.lift_hom_comp_inv e
      inv_hom_id := by rw [hτ]; exact HomologicalDeltaFunctor.IsUniversal.lift_inv_comp_hom e }

/-- The degree-zero component of `universalIso` is the supplied colimit comparison followed by
the explicit inverse of the bar degree-zero comparison. -/
@[simp, stacks 08PG "universal bar comparison degree-zero component"]
theorem universalIso_hom_app_zero
    (T : HomologicalDeltaFunctor (Cᵒᵖ ⥤ AddCommGrpCat.{w}) AddCommGrpCat.{w})
    [T.IsUniversal]
    (e₀ : (T 0).obj ≅
      (colim : (Cᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w})) :
    (universalIso (C := C) T e₀).hom.app 0 =
      (e₀ ≪≫ (deltaFunctorZeroIso (C := C)).symm).hom := rfl

end ColimitComparison

end CategoryTheory.CategoryHomology.Bar
