module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.LocalModel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.StrictlyPerfect.Pullback

@[expose] public section

/-!
# Open-cover criteria for perfect derived modules

This leaf expresses perfectness through canonical restriction functors and strictly perfect local
models.  The cover constructors accept arbitrary index universes; witness extractors return the
canonical universe of the space.
-/

open AlgebraicGeometry
open CategoryTheory
open TopologicalSpace
open scoped ZeroObject

noncomputable section

universe u v

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace CochainComplex

namespace Perfect

/-- `ModelOn E U` means that the restriction of `E` to `U` admits a strictly perfect
quasi-isomorphic model. -/
abbrev ModelOn
    (E : _root_.CochainComplex (Modules X) ℤ) (U : Opens X.carrier) : Prop :=
  _root_.AlgebraicGeometry.RingedSpace.CochainComplex.HasStrictlyPerfectModel
    ((moduleRestrictionComplexToOpen X U).obj E)

/-- The explicit strictly perfect quasi-isomorphic model described by `ModelOn E U`. -/
theorem modelOn_iff
    (E : _root_.CochainComplex (Modules X) ℤ) (U : Opens X.carrier) :
    ModelOn E U ↔
      ∃ P : _root_.CochainComplex (Modules (X.restrict U.isOpenEmbedding)) ℤ,
        ∃ α : P ⟶ (moduleRestrictionComplexToOpen X U).obj E,
          SheafOfModules.CochainComplex.IsStrictlyPerfect P ∧ QuasiIso α := sorry

end Perfect

/-- A complex of `𝒪_X`-modules is perfect exactly when it has strictly perfect models on
the members of an open cover. -/
theorem isPerfect_iff_exists_openCover
    (E : _root_.CochainComplex (Modules X) ℤ) :
    IsPerfect E ↔
      ∃ (I : Type u) (U : I → Opens X.carrier), IsOpenCover U ∧
        ∀ i : I, Perfect.ModelOn E (U i) := sorry

/-- Strictly perfect models on an open cover exhibit a perfect complex. -/
theorem isPerfect_of_isOpenCover
    {I : Type v} {U : I → Opens X.carrier}
    {E : _root_.CochainComplex (Modules X) ℤ}
    (hU : IsOpenCover U) (hE : ∀ i : I, Perfect.ModelOn E (U i)) :
    IsPerfect E := sorry

/-- A perfect complex admits strictly perfect models on a canonical-universe open cover. -/
theorem IsPerfect.exists_openCover
    {E : _root_.CochainComplex (Modules X) ℤ} (hE : IsPerfect E) :
    ∃ (I : Type u) (U : I → Opens X.carrier), IsOpenCover U ∧
      ∀ i : I, Perfect.ModelOn E (U i) := sorry

end CochainComplex

namespace ModuleDerived

namespace Perfect

/-- `ModelOn K U` is the generic local-model property specialized to strictly perfect
complexes. -/
abbrev ModelOn (K : ModuleDerived X) (U : Opens X.carrier) : Prop :=
  LocalModel.on U
    (fun P : LocalModel.ComplexOn X U ↦
      SheafOfModules.CochainComplex.IsStrictlyPerfect P) K

/-- The explicit strictly perfect representative described by `ModelOn K U`. -/
theorem modelOn_iff (K : ModuleDerived X) (U : Opens X.carrier) :
    ModelOn K U ↔
      ∃ P : _root_.CochainComplex (Modules (X.restrict U.isOpenEmbedding)) ℤ,
        ∃ _ : (moduleRestrictionToOpenDerived X U).obj K ≅ DerivedCategory.Q.obj P,
          SheafOfModules.CochainComplex.IsStrictlyPerfect P := Iff.rfl

end Perfect

/-- A derived `𝒪_X`-module is perfect exactly when its restrictions are represented by
strictly perfect complexes on an open cover. -/
theorem isPerfect_iff_exists_openCover (K : ModuleDerived X) :
    IsPerfect K ↔
      ∃ (I : Type u) (U : I → Opens X.carrier), IsOpenCover U ∧
        ∀ i : I, Perfect.ModelOn K (U i) := sorry

/-- Lemma 20.49.2 (1): strictly perfect representatives on an open cover exhibit a perfect
derived `𝒪_X`-module. -/
@[stacks 08CN "(1)"]
theorem isPerfect_of_isOpenCover
    {I : Type v} {U : I → Opens X.carrier} {K : ModuleDerived X}
    (hU : IsOpenCover U) (hK : ∀ i : I, Perfect.ModelOn K (U i)) :
    IsPerfect K := sorry

/-- A perfect derived `𝒪_X`-module admits strictly perfect representatives on a
canonical-universe open cover. -/
theorem IsPerfect.exists_openCover
    {K : ModuleDerived X} (hK : IsPerfect K) :
    ∃ (I : Type u) (U : I → Opens X.carrier), IsOpenCover U ∧
      ∀ i : I, Perfect.ModelOn K (U i) := sorry

set_option backward.isDefEq.respectTransparency false in
/-- A strictly perfect model on an open of an open gives a model on the same
ambient open subset. The transport is along the canonical isomorphism of restrictions. -/
theorem Perfect.ModelOn.of_restriction
    (K : ModuleDerived X) (U : Opens X.carrier)
    (W : Opens (X.restrict U.isOpenEmbedding).carrier)
    (hK : Perfect.ModelOn ((moduleRestrictionToOpenDerived X U).obj K) W) :
    Perfect.ModelOn K ⟨Subtype.val '' (W : Set (X.restrict U.isOpenEmbedding)),
      U.isOpenEmbedding.isOpenMap _ W.isOpen⟩ := by
  let Y : RingedSpace.{u} := X.restrict U.isOpenEmbedding
  let Z : RingedSpace.{u} := Y.restrict W.isOpenEmbedding
  let V : Opens X.carrier := ⟨Subtype.val '' (W : Set (X.restrict U.isOpenEmbedding)),
    U.isOpenEmbedding.isOpenMap _ W.isOpen⟩
  let jU : Y ⟶ X := X.ofRestrict U.isOpenEmbedding
  let jW : Z ⟶ Y := Y.ofRestrict W.isOpenEmbedding
  let jV := X.ofRestrict V.isOpenEmbedding
  have hrange : Set.range jV.hom.base = Set.range (jW ≫ jU).hom.base := by
    change Set.range (fun x : V ↦ x.1) = Set.range (fun x : W ↦ x.1.1)
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨w, hw, he⟩ := v.2
      exact ⟨⟨w, hw⟩, he⟩
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w.1.1, ⟨w.1, w.2, rfl⟩⟩, rfl⟩
  let e : X.restrict V.isOpenEmbedding ≅ Z :=
    SheafedSpace.isoMk (PresheafedSpace.IsOpenImmersion.isoOfRangeEq
      jV.hom (jW ≫ jU).hom hrange)
  have he : e.hom ≫ (jW ≫ jU) = jV := by
    apply InducedCategory.hom_ext
    exact PresheafedSpace.IsOpenImmersion.lift_fac (jW ≫ jU).hom jV.hom
      (le_of_eq hrange)
  let F := RingedSpace.Hom.pullback e.hom
  let G := RingedSpace.Hom.pullback e.inv
  let η : 𝟭 Z.Modules ≅ F ⋙ G :=
    (RingedSpace.Hom.pullbackIdIso Z).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.inv_hom_id.symm) ≪≫
        RingedSpace.Hom.pullbackCompIso e.inv e.hom
  let ε : G ⋙ F ≅ 𝟭 (Modules (X.restrict V.isOpenEmbedding)) :=
    (RingedSpace.Hom.pullbackCompIso e.hom e.inv).symm ≪≫
      eqToIso (congrArg RingedSpace.Hom.pullback e.hom_inv_id) ≪≫
        RingedSpace.Hom.pullbackIdIso _
  haveI : Limits.PreservesFiniteLimits F := by
    let a := (CategoryTheory.Equivalence.mk F G η ε).symm.toAdjunction
    haveI : Limits.PreservesLimitsOfSize.{0, 0} F := a.rightAdjoint_preservesLimits
    exact Limits.PreservesLimitsOfSize.preservesFiniteLimits F
  haveI : Limits.PreservesFiniteColimits F := by
    dsimp only [F]
    infer_instance
  let A := OpenSubspace.Restriction.exact X U
  let B := OpenSubspace.Restriction.exact Y W
  let C : Z.Modules ⥤ₑ (Modules (X.restrict V.isOpenEmbedding)) := ⟨F, (exactFunctor_iff F).mpr ⟨inferInstance, inferInstance⟩⟩
  let d : A.obj ⋙ B.obj ⋙ C.obj ≅ (OpenSubspace.Restriction.exact X V).obj :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (RingedSpace.Hom.pullbackCompIso jW jU).symm F ≪≫
        (RingedSpace.Hom.pullbackCompIso e.hom (jW ≫ jU)).symm ≪≫
          eqToIso (congrArg RingedSpace.Hom.pullback he)
  let d' : A.comp (B.comp C) ≅ OpenSubspace.Restriction.exact X V :=
    ObjectProperty.isoMk (exactFunctor _ _)
      (eqToIso (ExactFunctor.comp_obj A (B.comp C)) ≪≫
        Functor.isoWhiskerLeft A.obj (eqToIso (ExactFunctor.comp_obj B C)) ≪≫ d)
  let δ : A.mapDerivedCategory ⋙ B.mapDerivedCategory ⋙ C.mapDerivedCategory ≅
      moduleRestrictionToOpenDerived X V :=
    Functor.isoWhiskerLeft A.mapDerivedCategory
        (ExactFunctor.MapDerivedCategory.compFunctorIso B C).symm ≪≫
      (ExactFunctor.MapDerivedCategory.compFunctorIso A (B.comp C)).symm ≪≫
        ExactFunctor.MapDerivedCategory.mapIso d'
  obtain ⟨P, eP, hP⟩ := hK
  refine ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P, ?_, ?_⟩
  · exact (δ.app K).symm ≪≫ C.mapDerivedCategory.mapIso eP ≪≫
      C.obj.mapDerivedCategoryFactors.app P
  · exact CochainComplex.isStrictlyPerfect_pullback e.hom P hP

/-- Perfectness can be tested by strictly perfect models on a neighbourhood of each point.
The reverse implication uses the family of all such opens, so no local model is selected. -/
theorem isPerfect_iff_locally_modelOn (K : ModuleDerived X) :
    IsPerfect K ↔ ∀ x : X, ∃ U : Opens X.carrier, x ∈ U ∧ Perfect.ModelOn K U := by
  constructor
  · intro hK x
    obtain ⟨I, U, hU, hmodel⟩ := (isPerfect_iff_exists_openCover K).mp hK
    obtain ⟨i, hi⟩ := hU.exists_mem x
    exact ⟨U i, hi, hmodel i⟩
  · intro hK
    let I := {U : Opens X.carrier // Perfect.ModelOn K U}
    let U : I → Opens X.carrier := Subtype.val
    have hU : IsOpenCover U := by
      apply IsOpenCover.mk
      apply top_unique
      intro x _
      obtain ⟨V, hx, hmodel⟩ := hK x
      rw [Opens.mem_iSup]
      exact ⟨⟨V, hmodel⟩, hx⟩
    exact isPerfect_of_isOpenCover hU (fun i ↦ i.2)

/-- Perfectness is local for arbitrary open covers, allowing further refinement
inside each member of the cover. -/
theorem isPerfect_of_restrict_isPerfect
    {I : Type v} (U : I → Opens X.carrier) (hU : IsOpenCover U)
    (K : ModuleDerived X)
    (hK : ∀ i, IsPerfect ((moduleRestrictionToOpenDerived X (U i)).obj K)) :
    IsPerfect K := by
  apply (isPerfect_iff_locally_modelOn K).mpr
  intro x
  obtain ⟨i, hi⟩ := hU.exists_mem x
  obtain ⟨W, hx, hmodel⟩ :=
    (isPerfect_iff_locally_modelOn _).mp (hK i) (⟨x, hi⟩ : U i)
  exact ⟨⟨Subtype.val '' (W : Set (X.restrict (U i).isOpenEmbedding)),
    (U i).isOpenEmbedding.isOpenMap _ W.isOpen⟩,
    ⟨⟨x, hi⟩, hx, rfl⟩, Perfect.ModelOn.of_restriction K (U i) W hmodel⟩

/- Compatibility form used by the open-pushforward facade. -/
theorem isPerfect_of_restriction_isPerfect
    {I : Type v} {U : I → Opens X.carrier} {K : ModuleDerived X}
    (hU : IsOpenCover U)
    (hK : ∀ i, IsPerfect ((moduleRestrictionToOpenDerived X (U i)).obj K)) :
    IsPerfect K :=
  isPerfect_of_restrict_isPerfect U hU K hK

/- The zero object is represented by the literal zero complex. -/
theorem Perfect.zero_isStrictlyPerfect :
    SheafOfModules.CochainComplex.IsStrictlyPerfect
      (0 : _root_.CochainComplex X.Modules ℤ) := by
  apply SheafOfModules.CochainComplex.isStrictlyPerfect_of_bounds_of_term_retractClosure
  · exact ⟨0, 0, inferInstance, inferInstance⟩
  · intro i
    apply SheafOfModules.finiteFreeRetractModuleProperty_of_retract_free (I := PUnit.{u + 1})
    refine ⟨0, 0, ?_⟩
    exact ((HomologicalComplex.eval X.Modules (ComplexShape.up ℤ) i).map_isZero
      (Limits.isZero_zero _)).eq_of_src _ _

theorem Perfect.modelOn_of_isZero {K : ModuleDerived X} (U : Opens X.carrier)
    (hK : Limits.IsZero ((moduleRestrictionToOpenDerived X U).obj K)) :
    Perfect.ModelOn K U := by
  exact ⟨0, hK.iso (DerivedCategory.Q.map_isZero (Limits.isZero_zero _)),
    Perfect.zero_isStrictlyPerfect⟩

theorem IsPerfect.of_isZero {K : ModuleDerived X} (hK : Limits.IsZero K) :
    IsPerfect K := by
  apply isPerfect_of_isOpenCover (U := fun _ : Unit ↦ (⊤ : Opens X.carrier))
  · simp [IsOpenCover]
  · intro i
    exact Perfect.modelOn_of_isZero ⊤
      ((moduleRestrictionToOpenDerived X ⊤).map_isZero hK)

end ModuleDerived

end AlgebraicGeometry.RingedSpace
