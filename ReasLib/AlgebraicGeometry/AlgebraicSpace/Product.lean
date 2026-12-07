module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism

/-!
# Products of algebraic spaces

The binary product of algebraic spaces over a scheme `S` is the algebraic space whose functor of
points is the functor-category product of the functors of points. This is a product in the
category of algebraic spaces over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Functor-of-points binary products exist in the presheaf category on schemes over `S`. -/
instance instHasBinaryProductsFunctorOfPoints {S : Scheme.{u}} :
    HasBinaryProducts ((Over S)ᵒᵖ ⥤ Type u) :=
  inferInstance

/-- A pullback of the product diagonal is represented by the fiber product, over the
test scheme, of the represented pullbacks of the two factor diagonals. -/
theorem product_representableDiagonal {S : Scheme.{u}} (F G : AlgebraicSpace S)
    (hF : yoneda.relativelyRepresentable (Limits.diag F.functorOfPoints))
    (hG : yoneda.relativelyRepresentable (Limits.diag G.functorOfPoints)) :
    yoneda.relativelyRepresentable
      (Limits.diag (F.functorOfPoints ⨯ G.functorOfPoints)) := by
  intro A g
  let gF := prod.lift (g ≫ prod.fst ≫ prod.fst) (g ≫ prod.snd ≫ prod.fst)
  let gG := prod.lift (g ≫ prod.fst ≫ prod.snd) (g ≫ prod.snd ≫ prod.snd)
  let a := hF.snd gF
  let b := hG.snd gG
  let W := Limits.pullback a b
  let fF := yoneda.map (Limits.pullback.fst a b) ≫ hF.fst gF
  let fG := yoneda.map (Limits.pullback.snd a b) ≫ hG.fst gG
  let fst := prod.lift fF fG
  let snd := Limits.pullback.fst a b ≫ a
  have hsnd : yoneda.map (Limits.pullback.snd a b) ≫ yoneda.map b = yoneda.map snd := by
    rw [← yoneda.map_comp, ← Limits.pullback.condition]
  have hF₁ : fF = yoneda.map snd ≫ g ≫ prod.fst ≫ prod.fst := by
    simpa [fF, snd, a, gF, Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.lift_fst_assoc, prod.lift_snd_assoc] using
      congrArg (fun k ↦ yoneda.map (Limits.pullback.fst a b) ≫ k ≫ prod.fst) (hF.w gF)
  have hF₂ : fF = yoneda.map snd ≫ g ≫ prod.snd ≫ prod.fst := by
    simpa [fF, snd, a, gF, Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.lift_fst_assoc, prod.lift_snd_assoc] using
      congrArg (fun k ↦ yoneda.map (Limits.pullback.fst a b) ≫ k ≫ prod.snd) (hF.w gF)
  have hG₁ : fG = yoneda.map snd ≫ g ≫ prod.fst ≫ prod.snd := by
    have hw := congrArg (fun k ↦ yoneda.map (Limits.pullback.snd a b) ≫ k ≫ prod.fst) (hG.w gG)
    have hw' : fG = (yoneda.map (Limits.pullback.snd a b) ≫ yoneda.map b) ≫
        g ≫ prod.fst ≫ prod.snd := by
      simpa [fG, gG, b, Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc] using hw
    rwa [hsnd] at hw'
  have hG₂ : fG = yoneda.map snd ≫ g ≫ prod.snd ≫ prod.snd := by
    have hw := congrArg (fun k ↦ yoneda.map (Limits.pullback.snd a b) ≫ k ≫ prod.snd) (hG.w gG)
    have hw' : fG = (yoneda.map (Limits.pullback.snd a b) ≫ yoneda.map b) ≫
        g ≫ prod.snd ≫ prod.snd := by
      simpa [fG, gG, b, Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc] using hw
    rwa [hsnd] at hw'
  have condition : fst ≫ Limits.diag (F.functorOfPoints ⨯ G.functorOfPoints) =
      yoneda.map snd ≫ g := by
    apply prod.hom_ext <;> apply prod.hom_ext
    · simpa [fst, Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.lift_fst_assoc, prod.lift_snd_assoc] using hF₁
    · simpa [fst, Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.lift_fst_assoc, prod.lift_snd_assoc] using hG₁
    · simpa [fst, Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.lift_fst_assoc, prod.lift_snd_assoc] using hF₂
    · simpa [fst, Category.assoc, prod.lift_fst, prod.lift_snd,
      prod.lift_fst_assoc, prod.lift_snd_assoc] using hG₂
  have cFcond (c : PullbackCone (Limits.diag (F.functorOfPoints ⨯ G.functorOfPoints)) g) :
      (c.fst ≫ prod.fst) ≫ Limits.diag F.functorOfPoints = c.snd ≫ gF := by
    apply prod.hom_ext
    · simpa [gF, Category.assoc, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc] using
        congrArg (fun k ↦ k ≫ prod.fst ≫ prod.fst) c.condition
    · simpa [gF, Category.assoc, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc] using
        congrArg (fun k ↦ k ≫ prod.snd ≫ prod.fst) c.condition
  have cGcond (c : PullbackCone (Limits.diag (F.functorOfPoints ⨯ G.functorOfPoints)) g) :
      (c.fst ≫ prod.snd) ≫ Limits.diag G.functorOfPoints = c.snd ≫ gG := by
    apply prod.hom_ext
    · simpa [gG, Category.assoc, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc] using
        congrArg (fun k ↦ k ≫ prod.fst ≫ prod.snd) c.condition
    · simpa [gG, Category.assoc, prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc] using
        congrArg (fun k ↦ k ≫ prod.snd ≫ prod.snd) c.condition
  let lift : ∀ c : PullbackCone (Limits.diag (F.functorOfPoints ⨯ G.functorOfPoints)) g,
      c.pt ⟶ yoneda.obj W := fun c ↦
    (yoneda.map_isPullback (IsPullback.of_hasPullback a b)).lift
      ((hF.isPullback gF).lift (c.fst ≫ prod.fst) c.snd (cFcond c))
      ((hG.isPullback gG).lift (c.fst ≫ prod.snd) c.snd (cGcond c))
      (by simp [a, b])
  refine ⟨W, snd, fst, IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (fst := fst) (snd := yoneda.map snd) condition lift ?_ ?_ ?_)⟩
  · intro c
    apply prod.hom_ext <;> simp [lift, fst, fF, fG, prod.lift_fst, prod.lift_snd]
  · intro c
    simp [lift, snd, a]
  · intro c m hm₁ hm₂
    apply (yoneda.map_isPullback (IsPullback.of_hasPullback a b)).hom_ext
    · apply (hF.isPullback gF).hom_ext
      · simpa [lift, fst, fF, fG, Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc] using
          congrArg (fun k ↦ k ≫ prod.fst) hm₁
      · simpa [lift, snd, a, Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc] using hm₂
    · apply (hG.isPullback gG).hom_ext
      · simpa [lift, fst, fF, fG, Category.assoc, prod.lift_fst, prod.lift_snd,
        prod.lift_fst_assoc, prod.lift_snd_assoc] using
          congrArg (fun k ↦ k ≫ prod.snd) hm₁
      · have hm : (m ≫ yoneda.map (Limits.pullback.snd a b)) ≫
            yoneda.map (hG.snd gG) = c.snd := by
          change (m ≫ yoneda.map (Limits.pullback.snd a b)) ≫ yoneda.map b = c.snd
          rw [Category.assoc, hsnd]
          exact hm₂
        simpa [lift, Category.assoc] using hm

/-- Étaleness of the specified product atlas can be tested on any represented pullback.
The representing object and both maps are supplied, rather than selected from this law. -/
theorem productAtlas_etale_pullback {S : Scheme.{u}} {F G : AlgebraicSpace S}
    {U V : Over S} (p : yoneda.obj U ⟶ F.functorOfPoints)
    (q : yoneda.obj V ⟶ G.functorOfPoints)
    (hp : MorphismProperty.presheaf (MorphismProperty.over (@Etale)) p)
    (hq : MorphismProperty.presheaf (MorphismProperty.over (@Etale)) q)
    {A W : Over S} (g : yoneda.obj A ⟶ F.functorOfPoints ⨯ G.functorOfPoints)
    (fst : yoneda.obj W ⟶ yoneda.obj (U ⨯ V)) (snd : W ⟶ A)
    (h : IsPullback fst (yoneda.map snd) (prodComparison yoneda U V ≫ prod.map p q) g) :
    Etale snd.left := by
  let P : MorphismProperty ((Over S)ᵒᵖ ⥤ Type u) :=
    (MorphismProperty.over (@Etale)).presheaf
  letI : (MorphismProperty.over (@Etale) (X := S)).IsStableUnderComposition := by
    change (MorphismProperty.inverseImage (@Etale) (Over.forget S)).IsStableUnderComposition
    infer_instance
  letI : P.IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have hp' : P (prod.map p (𝟙 (yoneda.obj V))) :=
    P.of_isPullback (IsPullback.of_prod_fst_with_id p (yoneda.obj V)) hp
  have hq' : P (prod.map (𝟙 F.functorOfPoints) q) := by
    have heq : prod.map (𝟙 F.functorOfPoints) q =
        (prod.braiding F.functorOfPoints (yoneda.obj V)).hom ≫
          prod.map q (𝟙 F.functorOfPoints) ≫
            (prod.braiding G.functorOfPoints F.functorOfPoints).hom := by
      apply prod.hom_ext <;>
        simp [prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc]
    rw [heq, P.cancel_left_of_respectsIso, P.cancel_right_of_respectsIso]
    exact P.of_isPullback (IsPullback.of_prod_fst_with_id q F.functorOfPoints) hq
  have hpq : P (prod.map p q) := by
    have heq : prod.map p q =
        prod.map p (𝟙 (yoneda.obj V)) ≫ prod.map (𝟙 F.functorOfPoints) q := by
      apply prod.hom_ext <;> simp
    rw [heq]
    exact P.comp_mem _ _ hp' hq'
  have hatlas : P (prodComparison yoneda U V ≫ prod.map p q) :=
    (P.cancel_left_of_respectsIso _ _).2 hpq
  exact hatlas.property g fst snd h

/-- The specified product of locally-surjective atlas maps is locally surjective. -/
theorem productAtlas_locallySurjective {S : Scheme.{u}} {F G : AlgebraicSpace S}
    {U V : Over S} (p : yoneda.obj U ⟶ F.functorOfPoints)
    (q : yoneda.obj V ⟶ G.functorOfPoints)
    (hp : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
    (hq : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) q) :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S)
      (prodComparison yoneda U V ≫ prod.map p q) := by
  let J := Scheme.etaleTopology.over S
  letI := hp
  letI := hq
  refine ⟨fun {A} s ↦ ?_⟩
  let sF := (prod.fst : F.functorOfPoints ⨯ G.functorOfPoints ⟶ F.functorOfPoints).app
    (Opposite.op A) s
  let sG := (prod.snd : F.functorOfPoints ⨯ G.functorOfPoints ⟶ G.functorOfPoints).app
    (Opposite.op A) s
  refine J.superset_covering (S := Presheaf.imageSieve p sF ⊓ Presheaf.imageSieve q sG) ?_
    (J.intersection_covering (Presheaf.imageSieve_mem J p sF)
      (Presheaf.imageSieve_mem J q sG))
  intro B f hf
  obtain ⟨a, ha⟩ := hf.1
  obtain ⟨b, hb⟩ := hf.2
  refine ⟨prod.lift a b, ?_⟩
  have ha' : yoneda.map a ≫ p = yoneda.map f ≫ yonedaEquiv.symm s ≫ prod.fst := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality (yonedaEquiv.symm s ≫ prod.fst) f]
    simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map,
      Equiv.apply_symm_apply] using ha
  have hb' : yoneda.map b ≫ q = yoneda.map f ≫ yonedaEquiv.symm s ≫ prod.snd := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality (yonedaEquiv.symm s ≫ prod.snd) f]
    simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map,
      Equiv.apply_symm_apply] using hb
  have heq : yoneda.map (prod.lift a b) ≫ prodComparison yoneda U V ≫ prod.map p q =
      yoneda.map f ≫ yonedaEquiv.symm s := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.map_fst, prodComparison_fst_assoc]
      rw [← Category.assoc, ← yoneda.map_comp, prod.lift_fst]
      exact ha'
    · simp only [Category.assoc, prod.map_snd, prodComparison_snd_assoc]
      rw [← Category.assoc, ← yoneda.map_comp, prod.lift_snd]
      exact hb'
  simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map,
    yonedaEquiv_symm_app_apply] using congrArg yonedaEquiv heq

/-- The product of the stored atlases of two algebraic spaces is an explicit
étale locally-surjective atlas for their functor product. -/
theorem productAtlas_exists {S : Scheme.{u}} (F G : AlgebraicSpace S) :
    ∃ (U : Over S) (p : yoneda.obj U ⟶ (F.functorOfPoints ⨯ G.functorOfPoints)),
      MorphismProperty.presheaf (MorphismProperty.over (@Etale)) p ∧
        Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p := by
  let U := F.atlas.choose
  let V := G.atlas.choose
  let p := F.atlas.choose_spec.choose
  let q := G.atlas.choose_spec.choose
  refine ⟨U ⨯ V, prodComparison yoneda U V ≫ prod.map p q, ?_, ?_⟩
  · refine ⟨Functor.relativelyRepresentable.of_diag
      (product_representableDiagonal F G F.representableDiagonal G.representableDiagonal)
      (prodComparison yoneda U V ≫ prod.map p q), ?_⟩
    intro A W g fst snd h
    exact productAtlas_etale_pullback p q F.atlas.choose_spec.choose_spec.1
      G.atlas.choose_spec.choose_spec.1 g fst snd h
  · exact productAtlas_locallySurjective p q F.atlas.choose_spec.choose_spec.2
      G.atlas.choose_spec.choose_spec.2

/-- The algebraic space `F × G` obtained as the sheaf product of algebraic spaces `F` and `G`
over `S`. -/
def product {S : Scheme.{u}} (F G : AlgebraicSpace S) : AlgebraicSpace S :=
  ofFunctor (F.functorOfPoints ⨯ G.functorOfPoints)
    (ObjectProperty.prop_limit
      (Presheaf.IsSheaf (Scheme.fppfTopology.over S) :
        ObjectProperty ((Over S)ᵒᵖ ⥤ Type u))
      (pair F.functorOfPoints G.functorOfPoints)
      (fun ⟨j⟩ ↦ by cases j; exacts [F.isSheaf, G.isSheaf]))
    (product_representableDiagonal F G F.representableDiagonal G.representableDiagonal)
    (productAtlas_exists F G)

/-- The functor of points of `product F G` is the functor-category product of the functors of
points of `F` and `G`. -/
@[simp]
theorem product_functorOfPoints {S : Scheme.{u}} (F G : AlgebraicSpace S) :
    (product F G).functorOfPoints = (F.functorOfPoints ⨯ G.functorOfPoints) := rfl

/-- The algebraic space `product F G` is an fppf sheaf with representable diagonal and a
representable étale locally-surjective atlas. -/
theorem product_spec {S : Scheme.{u}} (F G : AlgebraicSpace S) :
    let X := product F G
    Presheaf.IsSheaf (Scheme.fppfTopology.over S) X.functorOfPoints ∧
      yoneda.relativelyRepresentable (Limits.diag X.functorOfPoints) ∧
        ∃ (U : Over S) (p : yoneda.obj U ⟶ X.functorOfPoints),
          MorphismProperty.presheaf (MorphismProperty.over (@Etale)) p ∧
            Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p := by
  dsimp
  exact ⟨(product F G).isSheaf, (product F G).representableDiagonal, (product F G).atlas⟩

/-- The first projection `F × G ⟶ F`. -/
def productFst {S : Scheme.{u}} (F G : AlgebraicSpace S) : product F G ⟶ F :=
  (prod.fst : (F.functorOfPoints ⨯ G.functorOfPoints) ⟶ F.functorOfPoints)

/-- The second projection `F × G ⟶ G`. -/
def productSnd {S : Scheme.{u}} (F G : AlgebraicSpace S) : product F G ⟶ G :=
  (prod.snd : (F.functorOfPoints ⨯ G.functorOfPoints) ⟶ G.functorOfPoints)

/-- The morphism `E ⟶ F × G` induced by a pair of morphisms `E ⟶ F` and `E ⟶ G`. -/
def productLift {S : Scheme.{u}} {E F G : AlgebraicSpace S} (f : E ⟶ F) (g : E ⟶ G) :
    E ⟶ product F G :=
  (prod.lift f g : E.functorOfPoints ⟶ (F.functorOfPoints ⨯ G.functorOfPoints))

/-- Postcomposing `productLift f g` with the first projection recovers `f`. -/
theorem productFst_lift {S : Scheme.{u}} {E F G : AlgebraicSpace S} (f : E ⟶ F) (g : E ⟶ G) :
    productLift f g ≫ productFst F G = f := by
  exact prod.lift_fst (C := (Over S)ᵒᵖ ⥤ Type u) f g

/-- Postcomposing `productLift f g` with the second projection recovers `g`. -/
theorem productSnd_lift {S : Scheme.{u}} {E F G : AlgebraicSpace S} (f : E ⟶ F) (g : E ⟶ G) :
    productLift f g ≫ productSnd F G = g := by
  exact prod.lift_snd (C := (Over S)ᵒᵖ ⥤ Type u) f g

/-- A morphism into `product F G` is uniquely determined by its composites with the projections. -/
theorem productLift_uniq {S : Scheme.{u}} {E F G : AlgebraicSpace S} (f : E ⟶ F) (g : E ⟶ G)
    (k : E ⟶ product F G) (h₁ : k ≫ productFst F G = f) (h₂ : k ≫ productSnd F G = g) :
    k = productLift f g := by
  apply prod.hom_ext (C := (Over S)ᵒᵖ ⥤ Type u)
  · exact h₁.trans (prod.lift_fst (C := (Over S)ᵒᵖ ⥤ Type u) f g).symm
  · exact h₂.trans (prod.lift_snd (C := (Over S)ᵒᵖ ⥤ Type u) f g).symm

/-- The atlas morphism `U × V ⟶ F × G` induced by Yoneda sections `p : U ⟶ F` and `q : V ⟶ G`. -/
def productAtlas {S : Scheme.{u}} {F G : AlgebraicSpace S} {U V : Over S}
    (p : yoneda.obj U ⟶ F.functorOfPoints) (q : yoneda.obj V ⟶ G.functorOfPoints) :
    yoneda.obj (U ⨯ V) ⟶ (product F G).functorOfPoints :=
  prodComparison yoneda U V ≫ prod.map p q

/-- If `p : U ⟶ F` and `q : V ⟶ G` are étale and étale-locally surjective, then so is the
atlas map `U × V ⟶ F × G`. -/
theorem productAtlas_spec {S : Scheme.{u}} {F G : AlgebraicSpace S} {U V : Over S}
    (p : yoneda.obj U ⟶ F.functorOfPoints) (q : yoneda.obj V ⟶ G.functorOfPoints)
    (hp_etale : MorphismProperty.presheaf (MorphismProperty.over (@Etale)) p)
    (hp_surj : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) p)
    (hq_etale : MorphismProperty.presheaf (MorphismProperty.over (@Etale)) q)
    (hq_surj : Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) q) :
    MorphismProperty.presheaf (MorphismProperty.over (@Etale)) (productAtlas p q) ∧
      Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (productAtlas p q) := by
  refine ⟨⟨Functor.relativelyRepresentable.of_diag
    (product F G).representableDiagonal (productAtlas p q), ?_⟩, ?_⟩
  · intro A W g fst snd h
    exact productAtlas_etale_pullback p q hp_etale hq_etale g fst snd h
  · exact productAtlas_locallySurjective p q hp_surj hq_surj

/-- The binary fan of the projections of `product F G` is a limit in the category of algebraic
spaces over `S`. -/
def product_isLimit {S : Scheme.{u}} (F G : AlgebraicSpace S) :
    IsLimit (BinaryFan.mk (productFst F G) (productSnd F G)) where
  lift s := productLift (BinaryFan.fst s) (BinaryFan.snd s)
  fac s j := by
    rcases j with ⟨⟨⟩⟩
    · exact productFst_lift _ _
    · exact productSnd_lift _ _
  uniq s m h :=
    productLift_uniq _ _ m (h ⟨WalkingPair.left⟩) (h ⟨WalkingPair.right⟩)

/-- Binary products of algebraic spaces over `S` exist, with product object `product F G`. -/
instance instHasBinaryProduct {S : Scheme.{u}} {F G : AlgebraicSpace S} :
    HasBinaryProduct F G :=
  HasLimit.mk
    { cone := BinaryFan.mk (productFst F G) (productSnd F G)
      isLimit := product_isLimit F G }

/-- The category of algebraic spaces over `S` has all binary products. -/
instance instHasBinaryProducts {S : Scheme.{u}} :
    HasBinaryProducts (AlgebraicSpace S) :=
  hasBinaryProducts_of_hasLimit_pair (AlgebraicSpace S)

end AlgebraicGeometry.AlgebraicSpace
