module

public import ReasLib.CategoryTheory.Sites.Simplicial.Cartesian
public import ReasLib.CategoryTheory.Sites.Simplicial.DerivedSystem
public import ReasLib.CategoryTheory.Sites.Topos.Composition

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram.{u, v, w} C J]
variable [UnivLE.{max u v, w}]
variable [HasSheafify (topology C J) AddCommGrpCat.{w}]
variable [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ n, HasWeakSheafify (J n).toGrothendieck AddCommGrpCat.{w}]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ AddCommGrpCat.{w}),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]

namespace AbelianDerived

/-- The family of abelian inverse-image functors is additive. -/
instance inverseImage_additive :
    ∀ {m n : SimplexCategory} (φ : m ⟶ n),
      ((abelianInverseImageExact C J φ).obj).Additive := by
  intro m n φ
  exact ExactFunctor.additive (abelianInverseImageExact C J φ)

/-- The family of abelian inverse-image functors preserves finite limits. -/
instance inverseImage_preservesFiniteLimits :
    ∀ {m n : SimplexCategory} (φ : m ⟶ n),
      PreservesFiniteLimits (abelianInverseImageExact C J φ).obj := by
  intro m n φ
  dsimp only [abelianInverseImageExact, ExactFunctor.of]
  infer_instance

/-- The family of abelian inverse-image functors preserves finite colimits. -/
instance inverseImage_preservesFiniteColimits :
    ∀ {m n : SimplexCategory} (φ : m ⟶ n),
      PreservesFiniteColimits (abelianInverseImageExact C J φ).obj := by
  intro m n φ
  dsimp only [abelianInverseImageExact, ExactFunctor.of]
  infer_instance

/-- Inverse image along a composite is canonically isomorphic to iterated inverse image. -/
def inverseImageCompIso {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) :
    (abelianInverseImageExact C J (ψ ≫ φ)).obj ≅
      (abelianInverseImageExact C J ψ).obj ⋙ (abelianInverseImageExact C J φ).obj :=
  (Functor.sheafPullbackComp' (J l).toGrothendieck (J m).toGrothendieck
    (J n).toGrothendieck (C.map ψ).toFunctor (C.map φ).toFunctor
    (A := AddCommGrpCat.{w}) (map_comp_toFunctor C ψ φ)).symm

omit [UnivLE.{max u v, w}] [HasSheafify (topology C J) AddCommGrpCat.{w}]
    [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}] in
/-- The canonical inverse-image compositor is the mate of the continuous pushforward comparison. -/
theorem conjugate_inverseImageCompIso {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) :
    conjugateEquiv
      (((C.map ψ).toFunctor.sheafAdjunctionContinuous AddCommGrpCat.{w}
        (J l).toGrothendieck (J m).toGrothendieck).comp
        ((C.map φ).toFunctor.sheafAdjunctionContinuous AddCommGrpCat.{w}
          (J m).toGrothendieck (J n).toGrothendieck))
      ((C.map (ψ ≫ φ)).toFunctor.sheafAdjunctionContinuous AddCommGrpCat.{w}
        (J l).toGrothendieck (J n).toGrothendieck)
      (inverseImageCompIso C J ψ φ).hom =
    (sheafPushforwardContinuousComp' (map_comp_toFunctor C ψ φ) AddCommGrpCat.{w}
      (J l).toGrothendieck (J m).toGrothendieck (J n).toGrothendieck).hom := by
  exact Equiv.apply_symm_apply _ _

omit [UnivLE.{max u v, w}] [HasSheafify (topology C J) AddCommGrpCat.{w}]
    [∀ n, HasSheafify (J n).toGrothendieck AddCommGrpCat.{w}] in
/-- Transport along an equality of simplex operators is reversed by the mates equivalence. -/
theorem conjugate_inverseImage_transport {m n : SimplexCategory}
    (a b : m ⟶ n) (h : a = b) :
    conjugateEquiv
      ((C.map a).toFunctor.sheafAdjunctionContinuous AddCommGrpCat.{w}
        (J m).toGrothendieck (J n).toGrothendieck)
      ((C.map b).toFunctor.sheafAdjunctionContinuous AddCommGrpCat.{w}
        (J m).toGrothendieck (J n).toGrothendieck)
      (eqToIso (congrArg (fun φ ↦ (abelianInverseImageExact C J φ).obj) h)).inv =
    (eqToIso (congrArg (fun φ ↦ (C.map φ).toFunctor.sheafPushforwardContinuous
      AddCommGrpCat.{w} (J m).toGrothendieck (J n).toGrothendieck) h)).hom := by
  subst b
  exact conjugateEquiv_id _

omit [UnivLE.{max u v, w}] [HasSheafify (topology C J) AddCommGrpCat.{w}] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical abelian inverse-image comparisons satisfy the associativity equation. -/
theorem inverseImage_isAssociative :
    CategoryTheory.SimplicialSites.IsAssociative (fun n ↦ (J n).toGrothendieck)
      (fun φ ↦ (abelianInverseImageExact C J φ).obj) (inverseImageCompIso C J) := by
  intro k l m n ψ φ χ
  dsimp only [abelianInverseImageExact, ExactFunctor.of]
  conv_lhs => rw [← Category.assoc]
  let adj := fun {m n : SimplexCategory} (φ : m ⟶ n) ↦
    (C.map φ).toFunctor.sheafAdjunctionContinuous AddCommGrpCat.{w}
      (J m).toGrothendieck (J n).toGrothendieck
  apply (conjugateEquiv ((adj ψ).comp ((adj φ).comp (adj χ)))
    (adj ((ψ ≫ φ) ≫ χ))).injective
  rw [← conjugateEquiv_comp _ (((adj ψ).comp (adj φ)).comp (adj χ))
    (adj ((ψ ≫ φ) ≫ χ)) _ _]
  rw [← conjugateEquiv_comp _ ((adj (ψ ≫ φ)).comp (adj χ))
    (adj ((ψ ≫ φ) ≫ χ)) _ _]
  rw [← conjugateEquiv_comp _ (adj (ψ ≫ (φ ≫ χ)))
    (adj ((ψ ≫ φ) ≫ χ)) _ _]
  rw [← conjugateEquiv_comp _ ((adj ψ).comp (adj (φ ≫ χ)))
    (adj (ψ ≫ (φ ≫ χ))) _ _]
  rw [conjugateEquiv_associator_hom (adj ψ) (adj φ) (adj χ)]
  rw [conjugateEquiv_whiskerRight ((adj ψ).comp (adj φ)) (adj (ψ ≫ φ)) (adj χ)
    (inverseImageCompIso C J ψ φ).hom]
  rw [conjugateEquiv_whiskerLeft ((adj φ).comp (adj χ)) (adj (φ ≫ χ)) (adj ψ)
    (inverseImageCompIso C J φ χ).hom]
  erw [conjugate_inverseImageCompIso C J ψ φ,
    conjugate_inverseImageCompIso C J (ψ ≫ φ) χ,
    conjugate_inverseImageCompIso C J φ χ,
    conjugate_inverseImageCompIso C J ψ (φ ≫ χ)]
  erw [conjugate_inverseImage_transport C J _ _ (Category.assoc ψ φ χ).symm]
  apply NatTrans.ext
  funext Q
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  simp [sheafPushforwardContinuousComp', sheafPushforwardContinuousComp,
    sheafPushforwardContinuousIso, sheafPushforwardContinuousNatTrans,
    map_comp_toFunctor, Cat.Hom.toNatIso, eqToHom_map, eqToHom_op]

omit [UnivLE.{max u v, w}] [HasSheafify (topology C J) AddCommGrpCat.{w}] in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The mates of the identity pushforward comparisons satisfy both inverse-image unit laws. -/
theorem inverseImage_isUnital :
    CategoryTheory.SimplicialSites.IsUnital (fun n ↦ (J n).toGrothendieck)
      (fun φ ↦ (abelianInverseImageExact C J φ).obj) (inverseImageCompIso C J) := by
  let adj := fun {m n : SimplexCategory} (φ : m ⟶ n) ↦
    (C.map φ).toFunctor.sheafAdjunctionContinuous AddCommGrpCat.{w}
      (J m).toGrothendieck (J n).toGrothendieck
  let rightUnit := fun n : SimplexCategory ↦
    sheafPushforwardContinuousId'
      (Cat.Hom.toNatIso (eqToIso (C.map_id n))) AddCommGrpCat.{w} (J n).toGrothendieck
  let unit := fun n : SimplexCategory ↦
    (conjugateIsoEquiv Adjunction.id (adj (𝟙 n))).symm (rightUnit n).symm
  have hu (n : SimplexCategory) :
      conjugateEquiv Adjunction.id (adj (𝟙 n)) (unit n).hom = (rightUnit n).inv :=
    Equiv.apply_symm_apply _ _
  refine ⟨unit, ?_, ?_⟩
  · intro m n φ
    dsimp only [abelianInverseImageExact, ExactFunctor.of]
    apply (conjugateEquiv (adj φ) (adj φ)).injective
    rw [conjugateEquiv_id]
    simp only [← Category.assoc]
    rw [← conjugateEquiv_comp _ (Adjunction.id.comp (adj φ)) (adj φ) _ _]
    rw [← conjugateEquiv_comp _ ((adj (𝟙 m)).comp (adj φ)) (adj φ) _ _]
    rw [← conjugateEquiv_comp _ (adj (𝟙 m ≫ φ)) (adj φ) _ _]
    erw [conjugateEquiv_leftUnitor_hom (adj φ),
      conjugateEquiv_whiskerRight Adjunction.id (adj (𝟙 m)) (adj φ),
      hu, conjugate_inverseImageCompIso C J (𝟙 m) φ,
      conjugate_inverseImage_transport C J (𝟙 m ≫ φ) φ (Category.id_comp φ)]
    apply NatTrans.ext
    funext Q
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    simp [rightUnit, sheafPushforwardContinuousId', sheafPushforwardContinuousId,
      sheafPushforwardContinuousComp', sheafPushforwardContinuousComp,
      sheafPushforwardContinuousIso, sheafPushforwardContinuousNatTrans,
      map_comp_toFunctor, Cat.Hom.toNatIso, eqToHom_map, eqToHom_op]
  · intro m n φ
    dsimp only [abelianInverseImageExact, ExactFunctor.of]
    apply (conjugateEquiv (adj φ) (adj φ)).injective
    rw [conjugateEquiv_id]
    simp only [← Category.assoc]
    rw [← conjugateEquiv_comp _ ((adj φ).comp Adjunction.id) (adj φ) _ _]
    rw [← conjugateEquiv_comp _ ((adj φ).comp (adj (𝟙 n))) (adj φ) _ _]
    rw [← conjugateEquiv_comp _ (adj (φ ≫ 𝟙 n)) (adj φ) _ _]
    erw [conjugateEquiv_rightUnitor_hom (adj φ),
      conjugateEquiv_whiskerLeft Adjunction.id (adj (𝟙 n)) (adj φ),
      hu, conjugate_inverseImageCompIso C J φ (𝟙 n),
      conjugate_inverseImage_transport C J (φ ≫ 𝟙 n) φ (Category.comp_id φ)]
    apply NatTrans.ext
    funext Q
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext X
    simp [rightUnit, sheafPushforwardContinuousId', sheafPushforwardContinuousId,
      sheafPushforwardContinuousComp', sheafPushforwardContinuousComp,
      sheafPushforwardContinuousIso, sheafPushforwardContinuousNatTrans,
      map_comp_toFunctor, Cat.Hom.toNatIso, eqToHom_map, eqToHom_op]

/-- The canonical pullbacks of a diagram of site morphisms form an anchored
inverse-image context with coherent unit and composition comparisons. -/
instance inverseImageContext :
    IsInverseImageContext (fun n ↦ (J n).toGrothendieck)
      (fun φ ↦ (abelianInverseImageExact C J φ).obj)
      (inverseImageCompIso C J) where
  anchored := by
    refine Or.inl ⟨(fun {_ _} φ ↦ (C.map φ).toFunctor),
      (fun {_ _} φ ↦ inferInstance), (fun {_ _} φ P ↦ inferInstance), ?_, ?_, ?_, ?_⟩
    · intro n
      exact congrArg Cat.Hom.toFunctor (C.map_id n)
    · intro l m n ψ φ
      exact congrArg Cat.Hom.toFunctor (C.map_comp ψ φ)
    · intro m n φ
      rfl
    · intro m n φ
      exact ⟨inferInstance, inferInstance, inferInstance⟩
  unital := inverseImage_isUnital C J
  associative := inverseImage_isAssociative C J

end AbelianDerived

/-- Canonical derived restriction transitions respect composition of simplex operators. -/
theorem toDerivedSystem_map_comp
    (K : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w}))
    {l m n : SimplexCategory} (ψ : l ⟶ m) (φ : m ⟶ n) :
    derivedTransition C J (ψ ≫ φ) K =
      (derivedInverseImageCompIso (fun n ↦ (J n).toGrothendieck)
        (fun φ ↦ (abelianInverseImageExact C J φ).obj) ψ φ
        (AbelianDerived.inverseImageCompIso C J ψ φ)).hom.app ((derivedRestrict C J l).obj K) ≫
      ((abelianInverseImageExact C J φ).obj).mapDerivedCategory.map
        (derivedTransition C J ψ K) ≫ derivedTransition C J φ K := sorry

/-- An object of the total derived category determines its system of canonical restrictions. -/
def toDerivedSystem (K : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})) :
    DerivedSystem (fun n ↦ (J n).toGrothendieck)
      (fun φ ↦ (abelianInverseImageExact C J φ).obj)
      (AbelianDerived.inverseImageCompIso C J) :=
  DerivedSystem.of inferInstance (fun n ↦ (derivedRestrict C J n).obj K)
    (fun φ ↦ derivedTransition C J φ K) (toDerivedSystem_map_comp C J K)

/-- The degree object of the restriction system is the canonical derived restriction. -/
theorem toDerivedSystem_obj
    (K : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})) (n : SimplexCategory) :
    (toDerivedSystem C J K).obj n = (derivedRestrict C J n).obj K := by
  rfl

/-- The transition of the restriction system is the canonical derived comparison. -/
theorem toDerivedSystem_map
    (K : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w}))
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (toDerivedSystem C J K).map φ = derivedTransition C J φ K := by
  rfl

/-- The restriction system of a cartesian total derived object is cartesian. -/
theorem toDerivedSystem_isCartesian
    (K : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w}))
    [AbelianDerived.IsCartesian C J K] :
    DerivedSystem.IsCartesian (toDerivedSystem C J K) := by
  intro m n φ
  change IsIso (derivedTransition C J φ K)
  infer_instance

/-- Derived restrictions of a total morphism commute with the canonical transitions. -/
theorem toDerivedSystemMap_naturality
    {K K' : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})} (f : K ⟶ K')
    {m n : SimplexCategory} (φ : m ⟶ n) :
    derivedTransition C J φ K ≫ (derivedRestrict C J n).map f =
      ((abelianInverseImageExact C J φ).obj).mapDerivedCategory.map
        ((derivedRestrict C J m).map f) ≫ derivedTransition C J φ K' := by
  dsimp only [derivedTransition, derivedTransitionComposite]
  rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc]
  exact (congrArg (fun g ↦ g ≫ derivedTransitionComposite C J φ K')
    ((derivedTransitionCompIso C J φ).inv.naturality f).symm).trans
      (Category.assoc _ _ _)

/-- A morphism of total derived objects induces the family of its derived restrictions. -/
def toDerivedSystemMap
    {K K' : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})} (f : K ⟶ K') :
    DerivedSystem.Hom (toDerivedSystem C J K) (toDerivedSystem C J K') :=
  DerivedSystem.homMk (fun n ↦ (derivedRestrict C J n).map f)
    (toDerivedSystemMap_naturality C J f)

/-- The components of the induced system morphism are the derived restrictions of the morphism. -/
theorem toDerivedSystemMap_app
    {K K' : DerivedCategory (Sheaf (topology C J) AddCommGrpCat.{w})}
    (f : K ⟶ K') (n : SimplexCategory) :
    (toDerivedSystemMap C J f).app n = (derivedRestrict C J n).map f := by
  rfl

end CategoryTheory.SimplicialSites
