module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallTopos.FppfSheafification

/-! # Small-chart extension and the total fppf–étale comparison -/

set_option backward.privateInPublic true
@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.SimplicialSites CategoryTheory.SimplicialObject
open AlgebraicGeometry.AlgebraicSpace.Fppf.AffineCoverBasis
open scoped Simplicial MorphismOfTopoiIn
noncomputable section
namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallCoefficients
variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

/-- A total étale arrow is determined by its simplex operator and its underlying algebraic-space map. -/
private instance totalEtaleLocallySmall : LocallySmall.{u} (SpacesEtale U) where
  hom_small Y Z := small_of_injective
    (f := fun f : Y ⟶ Z ↦
      (f.simplex, equivShrink.{u} (Y.obj.left ⟶ Z.obj.left) f.hom)) (by
        intro f g e
        cases f with
        | mk φ f w =>
          cases g with
          | mk ψ g v =>
            have e₁ := congrArg Prod.fst e
            have e₂ := (equivShrink (Y.obj.left ⟶ Z.obj.left)).injective (congrArg Prod.snd e)
            cases e₁
            cases e₂
            rfl)

set_option backward.isDefEq.respectTransparency false in
/-- A total slice arrow is determined by its degree map and its underlying algebraic-space map. -/
private instance totalFppfLocallySmall : LocallySmall.{u} (sliceTotalSite U) where
  hom_small Y Z := small_of_injective
    (f := fun f : Y ⟶ Z ↦
      (f.base, equivShrink.{u} (Y.fiber.left ⟶ Z.fiber.left) f.fiber.left)) (by
        intro f g e
        apply Grothendieck.ext _ _ (congrArg Prod.fst e)
        apply Over.OverMorphism.ext
        change (eqToHom _ ≫ f.fiber).left = g.fiber.left
        rw [Over.comp_left, Over.eqToHom_left]
        change 𝟙 _ ≫ f.fiber.left = g.fiber.left
        exact (Category.id_comp _).trans
          ((equivShrink (Y.fiber.left ⟶ Z.fiber.left)).injective (congrArg Prod.snd e)))

/-- The small family of étale charts consists of a simplicial degree and a chart in that degree. -/
private def TotalChartObjects : Type u :=
  Σ n : SimplexCategoryᵒᵖ, SmallEtale.AtlasCharts.Site (U.obj n)

/-- A degree and a small chart determine the corresponding total étale object. -/
private def totalChartObject (c : TotalChartObjects U) : SpacesEtale U :=
  SpacesEtale.ofStage c.1 ((SpacesEtale.AtlasCharts.inclusion (U.obj c.1)).obj c.2)

/-- The full chart category inherits the small Hom bound from total étale arrows. -/
private instance totalChartLocallySmall :
    LocallySmall.{u} (InducedCategory (SpacesEtale U) (totalChartObject U)) :=
  locallySmall_of_faithful (inducedFunctor (totalChartObject U))

/-- The full category of the small total chart family, with small Hom models. -/
private def TotalChartSite : Cat.{u, u} :=
  Cat.of (ShrinkHoms (InducedCategory (SpacesEtale U) (totalChartObject U)))

/-- The total chart inclusion forgets only the small Hom model. -/
private def totalChartInclusion : TotalChartSite U ⥤ SpacesEtale U :=
  ShrinkHoms.inverse (InducedCategory (SpacesEtale U) (totalChartObject U)) ⋙
    inducedFunctor (totalChartObject U)

/-- Every arrow between total charts is represented in their full small category. -/
private instance totalChartInclusionFull : (totalChartInclusion U).Full where
  map_surjective {X Y} f := by
    let g : (ShrinkHoms.inverse.{u} (InducedCategory (SpacesEtale U) (totalChartObject U))).obj X ⟶
        (ShrinkHoms.inverse.{u} (InducedCategory (SpacesEtale U) (totalChartObject U))).obj Y :=
      InducedCategory.homMk f
    exact ⟨equivShrink.{u} _ g, by
      change ((equivShrink.{u} _).symm (equivShrink.{u} _ g)).hom = f
      rw [Equiv.symm_apply_apply]
      rfl⟩

/-- The total chart inclusion into the fppf total category retains the actual chart object. -/
private def totalChartBigInclusion : TotalChartSite U ⥤ sliceTotalSite U :=
  totalChartInclusion U ⋙ toSliceTotal U

/-- Every total étale object is covered by the small charts in its degree. -/
instance totalChartInclusion_dense :
    (totalChartInclusion U).IsCoverDense (spacesEtaleTotalTopology U) := by
  sorry

/-- A left-extension generator records a chart, an actual small-model arrow to it, and a section. -/
private def TotalChartGenerator (P : (SpacesEtale U)ᵒᵖ ⥤ Type u) (V : sliceTotalSite U) : Type u :=
  Σ c : TotalChartSite U,
    Shrink.{u} (V ⟶ (totalChartBigInclusion U).obj c) ×
      P.obj (op ((totalChartInclusion U).obj c))

/-- The coend relation identifies restriction of a section with postcomposition of its chart arrow. -/
private def totalChartRelation (P : (SpacesEtale U)ᵒᵖ ⥤ Type u) (V : sliceTotalSite U)
    (s t : TotalChartGenerator U P V) : Prop :=
  ∃ (c d : TotalChartSite U) (h : c ⟶ d)
    (f : V ⟶ (totalChartBigInclusion U).obj c)
    (x : P.obj (op ((totalChartInclusion U).obj d))),
    s = ⟨c, (equivShrink _ f, P.map ((totalChartInclusion U).map h).op x)⟩ ∧
    t = ⟨d, (equivShrink _ (f ≫ (totalChartBigInclusion U).map h), x)⟩

/-- The left-extension section carrier is the small quotient by the contravariant coend relation. -/
private def totalChartExtensionValue (P : (SpacesEtale U)ᵒᵖ ⥤ Type u) (V : sliceTotalSite U) : Type u :=
  Quot (totalChartRelation U P V)

/-- Restriction of a left-extension generator precomposes its actual chart arrow. -/
private def totalChartGeneratorRestriction (P : (SpacesEtale U)ᵒᵖ ⥤ Type u)
    {V W : sliceTotalSite U} (f : V ⟶ W) (s : TotalChartGenerator U P W) : TotalChartGenerator U P V :=
  ⟨s.1, (equivShrink _ (f ≫ (equivShrink _).symm s.2.1), s.2.2)⟩

/-- Restriction in the small coend is induced by precomposition on its generators. -/
private def totalChartExtensionRestriction (P : (SpacesEtale U)ᵒᵖ ⥤ Type u)
    {V W : sliceTotalSite U} (f : V ⟶ W) : totalChartExtensionValue U P W → totalChartExtensionValue U P V :=
  Quot.map (totalChartGeneratorRestriction U P f) (by
    rintro s t ⟨c, d, h, g, x, rfl, rfl⟩
    refine ⟨c, d, h, f ≫ g, x, ?_, ?_⟩
    · simp only [totalChartGeneratorRestriction, Equiv.symm_apply_apply]
    · simp only [totalChartGeneratorRestriction, Equiv.symm_apply_apply, Category.assoc])

/-- The coend extension is a presheaf; its laws follow from composition of actual chart arrows. -/
private def totalChartExtensionObj (P : (SpacesEtale U)ᵒᵖ ⥤ Type u) : (sliceTotalSite U)ᵒᵖ ⥤ Type u where
  obj V := totalChartExtensionValue U P V.unop
  map f := ↾(totalChartExtensionRestriction U P f.unop)
  map_id V := by
    ext x
    refine Quot.inductionOn x ?_
    intro s
    change Quot.mk _ (totalChartGeneratorRestriction U P (𝟙 V).unop s) = Quot.mk _ s
    congr 1
    cases s with
    | mk c s =>
      rcases s with ⟨g, x⟩
      simp only [totalChartGeneratorRestriction, unop_id, Category.id_comp, Equiv.apply_symm_apply]
  map_comp f g := by
    ext x
    refine Quot.inductionOn x ?_
    intro s
    change Quot.mk _ (totalChartGeneratorRestriction U P (g.unop ≫ f.unop) s) =
      Quot.mk _ (totalChartGeneratorRestriction U P g.unop (totalChartGeneratorRestriction U P f.unop s))
    congr 1
    rcases s with ⟨c, g, x⟩
    dsimp [totalChartGeneratorRestriction]
    simp only [Equiv.symm_apply_apply, Category.assoc]

/-- A map of presheaves acts on coend generators by its section maps. -/
private def totalChartGeneratorMap {P Q : (SpacesEtale U)ᵒᵖ ⥤ Type u} (α : P ⟶ Q)
    (V : sliceTotalSite U) (s : TotalChartGenerator U P V) : TotalChartGenerator U Q V :=
  ⟨s.1, s.2.1, α.app _ s.2.2⟩

/-- The coend map is the quotient of the componentwise map of generators. -/
private def totalChartExtensionMap {P Q : (SpacesEtale U)ᵒᵖ ⥤ Type u} (α : P ⟶ Q) :
    totalChartExtensionObj U P ⟶ totalChartExtensionObj U Q where
  app V := ↾(Quot.map (totalChartGeneratorMap U α V.unop) (by
    rintro s t ⟨c, d, h, f, x, rfl, rfl⟩
    refine ⟨c, d, h, f, α.app _ x, ?_, rfl⟩
    dsimp [totalChartGeneratorMap]
    congr 2
    exact ConcreteCategory.congr_hom (α.naturality
      ((totalChartInclusion U).map h).op) x))
  naturality {V W} f := by
    ext x
    refine Quot.inductionOn x ?_
    intro s
    rfl

/-- The small-chart coend extends presheaves from the étale site to the big slice. -/
private def totalChartExtension : ((SpacesEtale U)ᵒᵖ ⥤ Type u) ⥤ ((sliceTotalSite U)ᵒᵖ ⥤ Type u) where
  obj := totalChartExtensionObj U
  map := totalChartExtensionMap U
  map_id P := by
    ext V x
    refine Quot.inductionOn x ?_
    intro s
    rfl
  map_comp α β := by
    ext V x
    refine Quot.inductionOn x ?_
    intro s
    rfl

/-- Each chart section defines the coend generator with identity structural arrow. -/
private def totalChartUnit (P : (SpacesEtale U)ᵒᵖ ⥤ Type u) :
    (totalChartInclusion U).op ⋙ P ⟶
      (totalChartBigInclusion U).op ⋙ totalChartExtensionObj U P where
  app c := ↾fun x ↦ Quot.mk _ ⟨c.unop, equivShrink _ (𝟙 _), x⟩
  naturality {c d} h := by
    ext x
    apply Quot.sound
    refine ⟨d.unop, c.unop, h.unop, 𝟙 _, x, rfl, ?_⟩
    dsimp [totalChartExtensionObj, totalChartExtensionRestriction, totalChartGeneratorRestriction]
    simp only [Equiv.symm_apply_apply]
    change (⟨c.unop, equivShrink _ ((totalChartBigInclusion U).map h.unop ≫ 𝟙 _), x⟩ :
      TotalChartGenerator U P _) = ⟨c.unop, equivShrink _ (𝟙 _ ≫ (totalChartBigInclusion U).map h.unop), x⟩
    simp only [Category.comp_id, Category.id_comp]

/-- A map into a restricted presheaf evaluates each generator by its chart arrow. -/
private def totalChartHomInv {P : (SpacesEtale U)ᵒᵖ ⥤ Type u}
    {Q : (sliceTotalSite U)ᵒᵖ ⥤ Type u}
    (α : P ⟶ (toSliceTotal U).op ⋙ Q) :
    totalChartExtensionObj U P ⟶ Q where
  app V := ↾(Quot.lift (fun s : TotalChartGenerator U P V.unop ↦
    Q.map ((equivShrink _).symm s.2.1).op (α.app _ s.2.2)) (by
      rintro s t ⟨c, d, h, f, x, rfl, rfl⟩
      simp only [Equiv.symm_apply_apply, op_comp, CategoryTheory.Functor.map_comp]
      have e := ConcreteCategory.congr_hom
        (α.naturality ((totalChartInclusion U).map h).op) x
      exact congrArg (Q.map f.op) e))
  naturality {V W} f := by
    ext x
    refine Quot.inductionOn x ?_
    intro s
    change Q.map ((equivShrink _).symm
      (equivShrink _ (f.unop ≫ (equivShrink _).symm s.2.1))).op (α.app _ s.2.2) =
        Q.map f (Q.map ((equivShrink _).symm s.2.1).op (α.app _ s.2.2))
    rw [Equiv.symm_apply_apply, op_comp, Q.map_comp]
    rfl

/-- Restriction of a big fppf sheaf to étale objects is its comparison direct image. -/
def totalPushforward :
    Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u) ⥤ Sheaf (spacesEtaleTotalTopology U) (Type u) :=
  (toSliceTotal U).sheafPushforwardContinuous (Type u)
    (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U)

/-- The comparison inverse image is the small-chart coend followed by twofold Plus. -/
def totalInverseImage :
    Sheaf (spacesEtaleTotalTopology U) (Type u) ⥤ Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u) :=
  sheafToPresheaf (spacesEtaleTotalTopology U) (Type u) ⋙ totalChartExtension U ⋙ totalFppfSheafification U

/-- The forward adjunction map restricts to charts and then extends uniquely through the dense family. -/
private def totalComparisonHomTo (P : Sheaf (spacesEtaleTotalTopology U) (Type u))
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (α : (totalInverseImage U).obj P ⟶ F) : P ⟶ (totalPushforward U).obj F :=
  ObjectProperty.homMk
    (Functor.IsCoverDense.restrictHomEquivHom
      (G := totalChartInclusion U)
      (ℱ' := (totalPushforward U).obj F)
      (totalChartUnit U P.obj ≫ Functor.whiskerLeft (totalChartBigInclusion U).op
        ((totalFppfSheafificationAdjunction U).homEquiv _ _ α)))

/-- The reverse adjunction map evaluates coend generators and amalgamates twice. -/
private def totalComparisonHomInv (P : Sheaf (spacesEtaleTotalTopology U) (Type u))
    (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u))
    (α : P ⟶ (totalPushforward U).obj F) : (totalInverseImage U).obj P ⟶ F :=
  ((totalFppfSheafificationAdjunction U).homEquiv _ _).symm (totalChartHomInv U α.hom)

/-- Chart evaluation and twofold amalgamation are inverse natural hom correspondences. -/
theorem totalComparison_adjunction_laws :
    (∀ (P : Sheaf (spacesEtaleTotalTopology U) (Type u))
      (F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)),
      (∀ α, totalComparisonHomInv U P F (totalComparisonHomTo U P F α) = α) ∧
      (∀ α, totalComparisonHomTo U P F (totalComparisonHomInv U P F α) = α)) ∧
    (∀ {P Q : Sheaf (spacesEtaleTotalTopology U) (Type u)} (α : P ⟶ Q)
      {F : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)} (β : Q ⟶ (totalPushforward U).obj F),
      totalComparisonHomInv U P F (α ≫ β) =
        (totalInverseImage U).map α ≫ totalComparisonHomInv U Q F β) ∧
    (∀ {P : Sheaf (spacesEtaleTotalTopology U) (Type u)}
      {F G : Sheaf (sliceTotalTopology (fppfTopology S) U) (Type u)}
      (α : (totalInverseImage U).obj P ⟶ F) (β : F ⟶ G),
      totalComparisonHomTo U P G (α ≫ β) =
        totalComparisonHomTo U P F α ≫ (totalPushforward U).map β) := by
  sorry

/-- The small-chart comparison inverse image preserves finite limits. -/
theorem totalComparison_preservesFiniteLimits :
    PreservesFiniteLimits (totalInverseImage U) := by
  sorry

/-- The fppf-to-étale comparison is defined with small coefficients and explicit chartwise inverse image. -/
def fppfEtaleComparison :
    MorphismOfTopoiIn.{u + 1, u + 1, u + 1, u + 1, u}
      (spacesEtaleTotalTopology U) (sliceTotalTopology (fppfTopology S) U) where
  inverseImageFunctor := ⟨totalInverseImage U, totalComparison_preservesFiniteLimits U⟩
  pushforward := totalPushforward U
  adjunction := Adjunction.mkOfHomEquiv
    { homEquiv := fun P F ↦
        { toFun := totalComparisonHomTo U P F
          invFun := totalComparisonHomInv U P F
          left_inv := ((totalComparison_adjunction_laws U).1 P F).1
          right_inv := ((totalComparison_adjunction_laws U).1 P F).2 }
      homEquiv_naturality_left_symm := fun f g ↦ (totalComparison_adjunction_laws U).2.1 f g
      homEquiv_naturality_right := fun f g ↦ (totalComparison_adjunction_laws U).2.2 f g }

end AlgebraicGeometry.AlgebraicSpace.Simplicial.SmallCoefficients

end
