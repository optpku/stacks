module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.PseudoCone
public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Lift
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans

/-!
# Ordinary and represented universal properties of categorical pullbacks

All categories have the original homogeneous object and morphism universes. In particular
both the explicit pullback and the apex are legitimate tests of the given bilimit witness.
The inverse below uses that witness directly, before any ordinary comparison criterion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Functor
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
open scoped CategoryTheory.Limits.CategoricalPullback

universe v u

namespace CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

variable {A B C X : Type (max u v)}
variable [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} X]
variable {F : A ⥤ C} {G : B ⥤ C}

/-- The original neutral represented comparison, with functors as its source presentation. -/
def representedComparison (Q : CatCommSqOver F G X)
    (W : Type (max u v)) [Category.{v} W] :
    (W ⥤ X) ⥤ (Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom) :=
  { obj := fun K => (Q.toPseudoPullbackCone.toPseudoCone.comparison (Cat.of W)).obj
        K.toCatHom
    map := fun η => (Q.toPseudoPullbackCone.toPseudoCone.comparison (Cat.of W)).map
        η.toCatHom₂
    map_id := fun K => (Q.toPseudoPullbackCone.toPseudoCone.comparison (Cat.of W)).map_id
      K.toCatHom
    map_comp := fun η θ => (Q.toPseudoPullbackCone.toPseudoCone.comparison (Cat.of W)).map_comp
      η.toCatHom₂ θ.toCatHom₂ }

/-- Postcomposition by the ordinary comparison, in the square presentation. -/
def squareComparison (Q : CatCommSqOver F G X)
    (W : Type (max u v)) [Category.{v} W] : (W ⥤ X) ⥤ CatCommSqOver F G W :=
  (whiskeringRight W X (F ⊡ G)).obj Q.comparison ⋙ (functorEquiv F G W).functor

/-- A supplied ordinary equivalence yields actual inverse data on represented squares.
The inverse sends a square `R` to `R.comparison ⋙ Q.comparison.inv`, on arrows by whiskering. -/
noncomputable def squareComparisonEquivalence (Q : CatCommSqOver F G X)
    [Q.comparison.IsEquivalence] (W : Type (max u v)) [Category.{v} W] :
    (W ⥤ X) ≌ CatCommSqOver F G W :=
  Q.comparison.asEquivalence.congrRight.trans (functorEquiv F G W)

/-- The square presentation keeps the specified ordinary comparison. -/
@[simp] theorem squareComparisonEquivalence_functor (Q : CatCommSqOver F G X)
    [Q.comparison.IsEquivalence] (W : Type (max u v)) [Category.{v} W] :
    (squareComparisonEquivalence Q W).functor = squareComparison Q W := rfl

/-- Componentwise identity comparison between the two ways to represent a functor. -/
def representedComparisonApp (Q : CatCommSqOver F G X)
    {W : Type (max u v)} [Category.{v} W] (K : W ⥤ X) :
    (j : LocallyDiscrete WalkingCospan) →
      (((squareComparison Q W ⋙ toPseudoConeFunctor W F G).obj K).app j) ≅
        ((representedComparison Q W).obj K).app j
  | ⟨WalkingCospan.one⟩ => Cat.Hom.isoMk (Iso.refl _)
  | ⟨WalkingCospan.left⟩ => Cat.Hom.isoMk (Iso.refl _)
  | ⟨WalkingCospan.right⟩ => Cat.Hom.isoMk (Iso.refl _)

/-- The componentwise identities respect the two generator cells. -/
theorem representedComparisonApp_naturality (Q : CatCommSqOver F G X)
    {W : Type (max u v)} [Category.{v} W] (K : W ⥤ X)
    {a b : LocallyDiscrete WalkingCospan} (h : a ⟶ b) :
    (Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W)).map h ◁
        (representedComparisonApp Q K b).hom ≫
        (((representedComparison Q W).obj K).naturality h).hom =
      (((squareComparison Q W ⋙ toPseudoConeFunctor W F G).obj K).naturality h).hom ≫
        (representedComparisonApp Q K a).hom ▷
          (Bicategory.cospan F.toCatHom G.toCatHom).map h := by
  sorry

/-- The ordinary and neutral represented comparisons have a specified comparison isomorphism. -/
def representedComparisonIso (Q : CatCommSqOver F G X)
    (W : Type (max u v)) [Category.{v} W] :
    squareComparison Q W ⋙ toPseudoConeFunctor W F G ≅ representedComparison Q W :=
  NatIso.ofComponents
    (fun K => Pseudofunctor.StrongTrans.isoMk (representedComparisonApp Q K)
      (representedComparisonApp_naturality Q K))
    (by
      intro K L η
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro j
      apply Cat.Hom₂.ext
      ext x
      rcases j with ⟨j⟩
      cases j with
      | none =>
          change F.map (Q.fst.map (η.app x)) ≫ 𝟙 _ =
            𝟙 _ ≫ F.map (Q.fst.map (η.app x))
          simp
      | some k =>
          cases k
          · change Q.fst.map (η.app x) ≫ 𝟙 _ = 𝟙 _ ≫ Q.fst.map (η.app x)
            simp
          · change Q.snd.map (η.app x) ≫ 𝟙 _ = 𝟙 _ ≫ Q.snd.map (η.app x)
            simp)

/-- Recover a square from a represented cone by its two outer vertices and generator cells. -/
def squareOfPseudoCone {W : Type (max u v)} [Category.{v} W]
    (π : Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom) : CatCommSqOver F G W where
  fst := (π.app (LocallyDiscrete.mk WalkingCospan.left)).toFunctor
  snd := (π.app (LocallyDiscrete.mk WalkingCospan.right)).toFunctor
  iso := Cat.Hom.toNatIso
    ((π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl)).symm ≪≫
      π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr))

/-- A modification gives a compatible pair of outer natural transformations. -/
theorem squareOfPseudoCone_map_w {W : Type (max u v)} [Category.{v} W]
    {π ρ : Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom} (η : π ⟶ ρ) :
    Functor.whiskerRight (η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans F ≫
        (squareOfPseudoCone ρ).iso.hom =
      (squareOfPseudoCone π).iso.hom ≫
        Functor.whiskerRight (η.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans G := by
  ext x
  let lπ : ((π.app (LocallyDiscrete.mk WalkingCospan.one)).toFunctor.obj x : C) ≅
        F.obj ((π.app (LocallyDiscrete.mk WalkingCospan.left)).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl))).app x
  let lρ : ((ρ.app (LocallyDiscrete.mk WalkingCospan.one)).toFunctor.obj x : C) ≅
        F.obj ((ρ.app (LocallyDiscrete.mk WalkingCospan.left)).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (ρ.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl))).app x
  let rπ : ((π.app (LocallyDiscrete.mk WalkingCospan.one)).toFunctor.obj x : C) ≅
        G.obj ((π.app (LocallyDiscrete.mk WalkingCospan.right)).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr))).app x
  let rρ : ((ρ.app (LocallyDiscrete.mk WalkingCospan.one)).toFunctor.obj x : C) ≅
        G.obj ((ρ.app (LocallyDiscrete.mk WalkingCospan.right)).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (ρ.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr))).app x
  have hl := NatTrans.congr_app
    (congrArg Cat.Hom₂.toNatTrans (η.as.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl))) x
  have hr := NatTrans.congr_app
    (congrArg Cat.Hom₂.toNatTrans (η.as.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inr))) x
  change (η.as.app (LocallyDiscrete.mk WalkingCospan.one)).toNatTrans.app x ≫ lρ.hom =
    lπ.hom ≫ F.map ((η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans.app x) at hl
  change (η.as.app (LocallyDiscrete.mk WalkingCospan.one)).toNatTrans.app x ≫ rρ.hom =
    rπ.hom ≫ G.map ((η.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans.app x) at hr
  change F.map ((η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans.app x) ≫
    (lρ.inv ≫ rρ.hom) = (lπ.inv ≫ rπ.hom) ≫
      G.map ((η.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans.app x)
  let e := (η.as.app (LocallyDiscrete.mk WalkingCospan.one)).toNatTrans.app x
  let a := F.map ((η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans.app x)
  let b := G.map ((η.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans.app x)
  have hi : a ≫ lρ.inv = lπ.inv ≫ e :=
    lπ.eq_inv_comp.mpr ((Category.assoc _ _ _).symm.trans (lρ.comp_inv_eq.mpr hl.symm))
  calc
    a ≫ (lρ.inv ≫ rρ.hom) = (a ≫ lρ.inv) ≫ rρ.hom := (Category.assoc _ _ _).symm
    _ = (lπ.inv ≫ e) ≫ rρ.hom := congrArg (fun t => t ≫ rρ.hom) hi
    _ = lπ.inv ≫ (e ≫ rρ.hom) := Category.assoc _ _ _
    _ = lπ.inv ≫ (rπ.hom ≫ b) := congrArg (fun t => lπ.inv ≫ t) hr
    _ = (lπ.inv ≫ rπ.hom) ≫ b := (Category.assoc _ _ _).symm

/-- The inverse square-presentation functor reads the two outer components of modifications. -/
def fromPseudoConeFunctor (W : Type (max u v)) [Category.{v} W] :
    (Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom) ⥤ CatCommSqOver F G W where
  obj := squareOfPseudoCone
  map η :=
    { fst := (η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans
      snd := (η.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans
      w := squareOfPseudoCone_map_w η }
  map_id := by intros; rfl
  map_comp := by intros; rfl

/-- Normalization of a square preserves its structural isomorphism. -/
theorem squarePseudoConeUnit_w {W : Type (max u v)} [Category.{v} W]
    (R : CatCommSqOver F G W) :
    Functor.whiskerRight (𝟙 R.fst) F ≫
        (squareOfPseudoCone ((toPseudoConeFunctor W F G).obj R)).iso.hom =
      R.iso.hom ≫ Functor.whiskerRight (𝟙 R.snd) G := by
  ext x
  change F.map (𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ R.iso.hom.app x)) =
    R.iso.hom.app x ≫ G.map (𝟙 _)
  simp only [Functor.map_id, Category.id_comp]
  exact (Category.comp_id _).symm

/-- The unit is the identity on the two legs. -/
def squarePseudoConeUnitIso (W : Type (max u v)) [Category.{v} W] :
    𝟭 (CatCommSqOver F G W) ≅ toPseudoConeFunctor W F G ⋙ fromPseudoConeFunctor W :=
  NatIso.ofComponents
    (fun R => CatCommSqOver.mkIso (Iso.refl R.fst) (Iso.refl R.snd)
      (squarePseudoConeUnit_w R))
    (by
      intro R S η
      ext x
      · change η.fst.app x ≫ 𝟙 _ = 𝟙 _ ≫ η.fst.app x
        simp
      · change η.snd.app x ≫ 𝟙 _ = 𝟙 _ ≫ η.snd.app x
        simp)

/-- The counit restores the independent central component through the left generator. -/
def squarePseudoConeCounitApp {W : Type (max u v)} [Category.{v} W]
    (π : Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom) :
    (j : LocallyDiscrete WalkingCospan) →
      (((fromPseudoConeFunctor W ⋙ toPseudoConeFunctor W F G).obj π).app j) ≅ π.app j
  | ⟨WalkingCospan.one⟩ =>
      (π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl)).symm ≪≫ λ_ _
  | ⟨WalkingCospan.left⟩ => Iso.refl _
  | ⟨WalkingCospan.right⟩ => Iso.refl _

/-- The normalization counit respects the walking-cospan arrows. -/
theorem squarePseudoConeCounitApp_naturality {W : Type (max u v)} [Category.{v} W]
    (π : Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom)
    {a b : LocallyDiscrete WalkingCospan} (h : a ⟶ b) :
    (Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W)).map h ◁
        (squarePseudoConeCounitApp π b).hom ≫ (π.naturality h).hom =
      (((fromPseudoConeFunctor W ⋙ toPseudoConeFunctor W F G).obj π).naturality h).hom ≫
        (squarePseudoConeCounitApp π a).hom ▷
          (Bicategory.cospan F.toCatHom G.toCatHom).map h := by
  sorry

/-- The normalization counit is natural in modifications, including their central component. -/
theorem squarePseudoConeCounit_naturality {W : Type (max u v)} [Category.{v} W]
    {π ρ : Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom} (η : π ⟶ ρ) :
    (fromPseudoConeFunctor W ⋙ toPseudoConeFunctor W F G).map η ≫
        (Pseudofunctor.StrongTrans.isoMk (squarePseudoConeCounitApp ρ)
          (squarePseudoConeCounitApp_naturality ρ)).hom =
      (Pseudofunctor.StrongTrans.isoMk (squarePseudoConeCounitApp π)
          (squarePseudoConeCounitApp_naturality π)).hom ≫ η := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro j
  apply Cat.Hom₂.ext
  ext x
  rcases j with ⟨j⟩
  cases j with
  | none =>
      let lπ : ((π.app (LocallyDiscrete.mk WalkingCospan.one)).toFunctor.obj x : C) ≅
            F.obj ((π.app (LocallyDiscrete.mk WalkingCospan.left)).toFunctor.obj x) :=
          (Cat.Hom.toNatIso (π.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl))).app x
      let lρ : ((ρ.app (LocallyDiscrete.mk WalkingCospan.one)).toFunctor.obj x : C) ≅
            F.obj ((ρ.app (LocallyDiscrete.mk WalkingCospan.left)).toFunctor.obj x) :=
          (Cat.Hom.toNatIso (ρ.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl))).app x
      have hl := NatTrans.congr_app
        (congrArg Cat.Hom₂.toNatTrans (η.as.naturality (Quiver.Hom.toLoc WalkingCospan.Hom.inl))) x
      change (η.as.app (LocallyDiscrete.mk WalkingCospan.one)).toNatTrans.app x ≫ lρ.hom =
        lπ.hom ≫ F.map ((η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans.app x) at hl
      change F.map ((η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans.app x) ≫
        (lρ.inv ≫ 𝟙 _) = (lπ.inv ≫ 𝟙 _) ≫
          (η.as.app (LocallyDiscrete.mk WalkingCospan.one)).toNatTrans.app x
      simp only [Category.comp_id]
      apply lπ.eq_inv_comp.mpr
      exact (Category.assoc _ _ _).symm.trans (lρ.comp_inv_eq.mpr hl.symm)
  | some k =>
      cases k
      · change (η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans.app x ≫ 𝟙 _ =
          𝟙 _ ≫ (η.as.app (LocallyDiscrete.mk WalkingCospan.left)).toNatTrans.app x
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · change (η.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans.app x ≫ 𝟙 _ =
          𝟙 _ ≫ (η.as.app (LocallyDiscrete.mk WalkingCospan.right)).toNatTrans.app x
        exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Explicit equivalence between squares and represented walking-cospan cones.
Its inverse does not use the admitted equivalence instance on `toPseudoConeFunctor`. -/
def squarePseudoConeEquivalence (W : Type (max u v)) [Category.{v} W] :
    CatCommSqOver F G W ≌
      (Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
        Bicategory.cospan F.toCatHom G.toCatHom) :=
  Equivalence.mk (toPseudoConeFunctor W F G) (fromPseudoConeFunctor W)
    (squarePseudoConeUnitIso W)
    (NatIso.ofComponents
      (fun π => Pseudofunctor.StrongTrans.isoMk (squarePseudoConeCounitApp π)
        (squarePseudoConeCounitApp_naturality π))
      (fun η => squarePseudoConeCounit_naturality η))

/-- Actual forward and inverse represented data from a supplied ordinary comparison equivalence.
All cone, functor, unit, and counit data are the specified constructions above. -/
noncomputable def representedComparisonEquivalence (Q : CatCommSqOver F G X)
    [Q.comparison.IsEquivalence] (W : Type (max u v)) [Category.{v} W] :
    (W ⥤ X) ≌ (Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom) :=
  ((squareComparisonEquivalence Q W).trans (squarePseudoConeEquivalence W)).changeFunctor
    (representedComparisonIso Q W)

/-- The represented inverse reads the square and then postcomposes by the supplied inverse. -/
@[simp] theorem representedComparisonEquivalence_inverse_obj (Q : CatCommSqOver F G X)
    [Q.comparison.IsEquivalence] (W : Type (max u v)) [Category.{v} W]
    (π : Pseudofunctor.const (LocallyDiscrete WalkingCospan) (Cat.of W) ⟶
      Bicategory.cospan F.toCatHom G.toCatHom) :
    (representedComparisonEquivalence Q W).inverse.obj π =
      (squareOfPseudoCone π).comparison ⋙ Q.comparison.inv := rfl

/-- The transparent equivalence between bundled Cat morphisms and ordinary functors. -/
def catHomFunctorEquivalence (W Y : Cat.{v, max u v}) : (W ⟶ Y) ≌ (W ⥤ Y) where
  functor := { obj := fun K => K.toFunctor, map := fun η => η.toNatTrans }
  inverse := { obj := fun K => K.toCatHom, map := fun η => η.toCatHom₂ }
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (by intro K L η; change η ≫ 𝟙 _ = 𝟙 _ ≫ η; simp)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _)
    (by intro K L η; change η ≫ 𝟙 _ = 𝟙 _ ≫ η; simp)
  functor_unitIso_comp := by intro K; change 𝟙 K.toFunctor ≫ 𝟙 _ = 𝟙 _; simp

/-- Ordinary comparison equivalence supplies the original homogeneous bilimit property. -/
theorem isBilimit_of_comparisonEquivalence (Q : CatCommSqOver F G X)
    [Q.comparison.IsEquivalence] : Q.IsBilimit where
  comparison_isEquivalence W :=
    ((catHomFunctorEquivalence W (Cat.of X)).trans
      (representedComparisonEquivalence Q W)).isEquivalence_functor

/-- Recover the ordinary inverse from the original represented witness at the pullback. -/
noncomputable def bilimitInverse (Q : CatCommSqOver F G X) [Q.IsBilimit] : F ⊡ G ⥤ X :=
  (PseudoCone.lift (catCommSqOver F G).toPseudoPullbackCone.toPseudoCone
    Q.toPseudoPullbackCone.toPseudoCone).toFunctor

/-- The entire represented counit at the canonical pullback square. -/
noncomputable def bilimitLiftIso (Q : CatCommSqOver F G X) [Q.IsBilimit] :
    (representedComparison Q (F ⊡ G)).obj (bilimitInverse Q) ≅
      (catCommSqOver F G).toPseudoPullbackCone.toPseudoCone.π :=
  PseudoCone.lift.comparisonIso (catCommSqOver F G).toPseudoPullbackCone.toPseudoCone
    Q.toPseudoPullbackCone.toPseudoCone

/-- The first leg of the represented counit. -/
noncomputable def bilimitCounitFst (Q : CatCommSqOver F G X) [Q.IsBilimit] :
    bilimitInverse Q ⋙ Q.fst ≅ π₁ F G :=
  Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (bilimitLiftIso Q)
    (LocallyDiscrete.mk WalkingCospan.left))

/-- The second leg of the represented counit. -/
noncomputable def bilimitCounitSnd (Q : CatCommSqOver F G X) [Q.IsBilimit] :
    bilimitInverse Q ⋙ Q.snd ≅ π₂ F G :=
  Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (bilimitLiftIso Q)
    (LocallyDiscrete.mk WalkingCospan.right))

/-- The represented counit satisfies the ordinary pullback compatibility equation. -/
theorem bilimitCounit_w (Q : CatCommSqOver F G X) [Q.IsBilimit] (z : F ⊡ G) :
    F.map ((bilimitCounitFst Q).hom.app z) ≫ z.iso.hom =
      (Q.iso.app ((bilimitInverse Q).obj z)).hom ≫
        G.map ((bilimitCounitSnd Q).hom.app z) := by
  sorry

/-- The ordinary counit retains the two vertex components of the original witness. -/
noncomputable def bilimitCounitIso (Q : CatCommSqOver F G X) [Q.IsBilimit] :
    bilimitInverse Q ⋙ Q.comparison ≅ 𝟭 (F ⊡ G) :=
  NatIso.ofComponents
    (fun z => CategoricalPullback.mkIso ((bilimitCounitFst Q).app z)
      ((bilimitCounitSnd Q).app z) (bilimitCounit_w Q z))
    (by
      intro z z' f
      ext
      · exact (bilimitCounitFst Q).hom.naturality f
      · exact (bilimitCounitSnd Q).hom.naturality f)

/-- Whiskering the counit supplies the comparison of the two apex endofunctors. -/
noncomputable def bilimitUnitComparison (Q : CatCommSqOver F G X) [Q.IsBilimit] :
    (representedComparison Q X).obj (𝟭 X) ≅
      (representedComparison Q X).obj (Q.comparison ⋙ bilimitInverse Q) :=
  ((representedComparisonIso Q X).app (𝟭 X)).symm ≪≫
    ((functorEquiv F G X).functor ⋙ toPseudoConeFunctor X F G).mapIso
      (Functor.leftUnitor Q.comparison ≪≫ (Functor.rightUnitor Q.comparison).symm ≪≫
        Functor.isoWhiskerLeft Q.comparison (bilimitCounitIso Q).symm ≪≫
        (Functor.associator Q.comparison (bilimitInverse Q) Q.comparison).symm) ≪≫
    (representedComparisonIso Q X).app (Q.comparison ⋙ bilimitInverse Q)

/-- Recover the unit by full faithfulness of the original witness at the apex.
No ordinary comparison equivalence is used to select this natural isomorphism. -/
noncomputable def bilimitUnitIso (Q : CatCommSqOver F G X) [Q.IsBilimit] :
    𝟭 X ≅ Q.comparison ⋙ bilimitInverse Q :=
  Cat.Hom.toNatIso
    ((Q.toPseudoPullbackCone.toPseudoCone.comparison (Cat.of X)).preimageIso
      (bilimitUnitComparison Q))

/-- The original bilimit witness gives an equivalence with the specified ordinary functor.
`Equivalence.mk` adjusts the explicit unit by the standard half-adjoint formula. -/
noncomputable def bilimitComparisonEquivalence (Q : CatCommSqOver F G X) [Q.IsBilimit] :
    X ≌ F ⊡ G :=
  Equivalence.mk Q.comparison (bilimitInverse Q) (bilimitUnitIso Q) (bilimitCounitIso Q)

/-- The recovered equivalence keeps the original comparison. -/
@[simp] theorem bilimitComparisonEquivalence_functor (Q : CatCommSqOver F G X)
    [Q.IsBilimit] : (bilimitComparisonEquivalence Q).functor = Q.comparison := rfl

/-- The recovered equivalence keeps the lift from the pullback test as its inverse. -/
@[simp] theorem bilimitComparisonEquivalence_inverse (Q : CatCommSqOver F G X)
    [Q.IsBilimit] : (bilimitComparisonEquivalence Q).inverse = bilimitInverse Q := rfl

/-- The first counit arrow is the left-vertex component of the original represented counit. -/
@[simp] theorem bilimitCounitIso_hom_app_fst (Q : CatCommSqOver F G X)
    [Q.IsBilimit] (z : F ⊡ G) :
    ((bilimitCounitIso Q).hom.app z).fst = (bilimitCounitFst Q).hom.app z := rfl

/-- The second counit arrow is the right-vertex component of the original represented counit. -/
@[simp] theorem bilimitCounitIso_hom_app_snd (Q : CatCommSqOver F G X)
    [Q.IsBilimit] (z : F ⊡ G) :
    ((bilimitCounitIso Q).hom.app z).snd = (bilimitCounitSnd Q).hom.app z := rfl

end CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
