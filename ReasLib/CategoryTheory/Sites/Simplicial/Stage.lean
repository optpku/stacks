module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Simplicial.MorphismDiagram

/-!
# Stage restriction and lower shriek for a simplicial diagram of sites
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites.StageRightKan

variable (F : SimplexCategory ⥤ Cat.{v, u}) (n : SimplexCategory)
variable (P : F.obj n ⥤ Type w) (X : Grothendieck F)

/-- The initial comma object with a specified simplex operator. -/
def indexObj (b : X.base ⟶ n) : StructuredArrow X (Grothendieck.ι F n) :=
  StructuredArrow.mk (Grothendieck.toTransport X b)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical factorization through the initial object in the same component. -/
def indexMap (c : StructuredArrow X (Grothendieck.ι F n)) :
    indexObj F n X c.hom.base ⟶ c :=
  StructuredArrow.homMk c.hom.fiber (by
    apply Grothendieck.ext _ _ (by simp [indexObj, Grothendieck.ι])
    simp [indexObj, Grothendieck.ι, Grothendieck.toTransport, Grothendieck.transport])

/-- The product indexed by simplex operators; it stays in the coefficient universe. -/
def conePt : Type w := ∀ b : X.base ⟶ n, P.obj ((F.map b).toFunctor.obj X.fiber)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The stage right-Kan cone, evaluated using the fiber part of each arrow. -/
def cone : Cone (StructuredArrow.proj X (Grothendieck.ι F n) ⋙ P) where
  pt := conePt F n P X
  π.app c := ↾fun x => P.map c.hom.fiber (x c.hom.base)
  π.naturality c d f := by
    change (↾fun x : conePt F n P X => P.map d.hom.fiber (x d.hom.base)) =
      (↾fun x : conePt F n P X => P.map f.right (P.map c.hom.fiber (x c.hom.base)))
    have h := StructuredArrow.w f
    have hb := congrArg Grothendieck.Hom.base h
    have hf := Grothendieck.congr h
    dsimp [Grothendieck.ι, Grothendieck.comp] at hb hf
    simp only [Category.comp_id] at hb
    dsimp [conePt]
    apply ConcreteCategory.hom_ext
    intro x
    rcases c with ⟨c₀, U, b, t⟩
    rcases d with ⟨d₀, V, b', t'⟩
    dsimp at hb hf ⊢
    subst b'
    have hF : (F.map (𝟙 n)).toFunctor = 𝟭 (F.obj n) := by
      rw [F.map_id]
      rfl
    have hf' : t ≫ f.right = t' := by
      rw [← NatIso.naturality_2 (eqToIso hF) t] at hf
      simp only [eqToIso.hom, eqToIso.inv, eqToHom_app, Functor.id_map,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hf
      exact (cancel_epi _).mp hf
    exact (ConcreteCategory.congr_hom (congrArg P.map hf') (x b)).symm.trans
      (ConcreteCategory.congr_hom (P.map_comp t f.right) (x b))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every cone factors uniquely through the explicit product cone. -/
def isLimit : IsLimit (cone F n P X) where
  lift s := ↾fun x b => s.π.app (indexObj F n X b) x
  fac s c := by
    have h := s.w (indexMap F n X c)
    change s.π.app (indexObj F n X c.hom.base) ≫ P.map c.hom.fiber = s.π.app c at h
    exact h
  uniq s m h := by
    apply ConcreteCategory.hom_ext
    intro x
    funext b
    have hm := ConcreteCategory.congr_hom (h (indexObj F n X b)) x
    simpa [cone, indexObj, Grothendieck.toTransport] using hm

/-- Stage inclusions in a simplex Grothendieck category admit pointwise right Kan extensions. -/
theorem hasPointwise : (Grothendieck.ι F n).HasPointwiseRightKanExtension P :=
  fun X => ⟨cone F n P X, isLimit F n P X⟩

end CategoryTheory.SimplicialSites.StageRightKan

namespace CategoryTheory.SimplicialSites.StageRightKan

variable (C : SimplexCategory ⥤ Cat.{v, u}) (n : SimplexCategory)
variable (P : (C.obj n)ᵒᵖ ⥤ Type w) (X : (totalSite C)ᵒᵖ)

/-- Remove the double opposite from the stage comma category, on both objects and arrows. -/
def commaEquiv : StructuredArrow X (ofStage C n).op ≌
    StructuredArrow X.unop.unop (Grothendieck.ι (C ⋙ Cat.opFunctor) n) where
  functor :=
    { obj c := StructuredArrow.mk c.hom.unop.unop
      map {c d} f := StructuredArrow.homMk f.right (by
        have h := congrArg (fun k => k.unop.unop) (StructuredArrow.w f)
        change c.hom.unop.unop ≫ (ofStageMap C n f.right.unop).unop = d.hom.unop.unop at h
        rw [ofStageMap_unop] at h
        exact h)
      map_id _ := StructuredArrow.hom_ext _ _ rfl
      map_comp _ _ := StructuredArrow.hom_ext _ _ rfl }
  inverse :=
    { obj c := StructuredArrow.mk c.hom.op.op
      map {c d} f := StructuredArrow.homMk f.right (by
        apply Quiver.Hom.unop_inj
        apply Quiver.Hom.unop_inj
        change c.hom ≫ (ofStageMap C n f.right.unop).unop = d.hom
        rw [ofStageMap_unop]
        exact StructuredArrow.w f)
      map_id _ := StructuredArrow.hom_ext _ _ rfl
      map_comp _ _ := StructuredArrow.hom_ext _ _ rfl }
  unitIso := NatIso.ofComponents
    (fun c => StructuredArrow.isoMk (Iso.refl _) (by
      change c.hom ≫ (ofStage C n).op.map (𝟙 c.right) = c.hom
      rw [CategoryTheory.Functor.map_id, Category.comp_id]))
    (fun f => by
      apply StructuredArrow.hom_ext
      change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right
      rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents
    (fun c => StructuredArrow.isoMk (Iso.refl _) (by
      change c.hom ≫ (Grothendieck.ι (C ⋙ Cat.opFunctor) n).map (𝟙 c.right) = c.hom
      rw [CategoryTheory.Functor.map_id, Category.comp_id]))
    (fun f => by
      apply StructuredArrow.hom_ext
      change f.right ≫ 𝟙 _ = 𝟙 _ ≫ f.right
      rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp c := by
    apply StructuredArrow.hom_ext
    change 𝟙 c.right ≫ 𝟙 c.right = 𝟙 c.right
    exact Category.id_comp _

/-- The explicit product cone over the actual stage-inclusion comma category. -/
def productCone : Cone (StructuredArrow.proj X (ofStage C n).op ⋙ P) :=
  (StageRightKan.cone (C ⋙ Cat.opFunctor) n P X.unop.unop).whisker (commaEquiv C n X).functor
/-- The product cone is a limit by the explicit comma equivalence. -/
def productIsLimit : IsLimit (productCone C n P X) :=
  (StageRightKan.isLimit (C ⋙ Cat.opFunctor) n P X.unop.unop).whiskerEquivalence (commaEquiv C n X)
variable [∀ Q : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseRightKanExtension Q]
/-- Identify any chosen stage right Kan extension with the explicit product. -/
def ranProductIso : ((ofStage C n).op.ran.obj P).obj X ≅ (productCone C n P X).pt :=
  ((ofStage C n).op.isPointwiseRightKanExtensionRanCounit P X).conePointUniqueUpToIso
    (productIsLimit C n P X)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The product coordinates are the right Kan cone legs at identity-fiber arrows. -/
theorem ranProductIso_hom_apply (x : ((ofStage C n).op.ran.obj P).obj X)
    (b : degree X.unop ⟶ n) :
    (ranProductIso C n P X).hom x b =
      (((ofStage C n).op.ran.obj P).map (homMk b (𝟙 _) :
        ofObj C n ((C.map b).toFunctor.obj (obj X.unop)) ⟶ X.unop).op ≫
          ((ofStage C n).op.ranCounit.app P).app (op ((C.map b).toFunctor.obj (obj X.unop)))) x := by
  have h := IsLimit.conePointUniqueUpToIso_hom_comp
    ((ofStage C n).op.isPointwiseRightKanExtensionRanCounit P X)
    (productIsLimit C n P X)
    (StructuredArrow.mk ((homMk b (𝟙 _) :
      ofObj C n ((C.map b).toFunctor.obj (obj X.unop)) ⟶ X.unop).op))
  have hx := ConcreteCategory.congr_hom h x
  change P.map (𝟙 _) ((ranProductIso C n P X).hom x b) = _ at hx
  rw [P.map_id] at hx
  exact hx

end CategoryTheory.SimplicialSites.StageRightKan

namespace CategoryTheory.SimplicialSites

/-- Stage right Kan extensions exist for arbitrary set-valued presheaves.
The explicit product cone proves existence without a smallness assumption on the stage. -/
theorem ofStage_hasPointwiseRightKanExtension (C : SimplexCategory ⥤ Cat.{v, u}) (n : SimplexCategory)
    (P : (C.obj n)ᵒᵖ ⥤ Type w) :
    (CategoryTheory.SimplicialSites.ofStage C n).op.HasPointwiseRightKanExtension P :=
  fun X => ⟨StageRightKan.productCone C n P X, StageRightKan.productIsLimit C n P X⟩

end CategoryTheory.SimplicialSites

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))

/-- Every stage inclusion of a simplicial site diagram is continuous. -/
instance ofStage_isContinuous [IsSiteDiagram C J] (n : SimplexCategory) :
    (ofStage C n).IsContinuous (J n).toGrothendieck (topology C J) :=
  sorry

/-- Every stage inclusion of a simplicial site diagram is cocontinuous. -/
instance ofStage_isCocontinuous [IsSiteDiagram C J] (n : SimplexCategory) :
    (ofStage C n).IsCocontinuous (J n).toGrothendieck (topology C J) :=
  sorry

end CategoryTheory.SimplicialSites

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))

/-- The morphism of topoi `g_n : Sh(C_n) ⟶ Sh(C_total)` associated to the degree-`n`
inclusion `ofStage C n`. -/
def ofStageMorphism (n : SimplexCategory)
    [(ofStage C n).IsCocontinuous (J n).toGrothendieck (topology C J)]
    [HasSheafify (J n).toGrothendieck (Type w)]
    [∀ F : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseRightKanExtension F] :
    MorphismOfTopoiIn (topology C J) (J n).toGrothendieck :=
  (ofStage C n).morphismOfTopoiInOfCocontinuous (J n).toGrothendieck (topology C J)

/-- Inverse image of `g_n` is the sheafified cocontinuous pullback along `ofStage C n`. -/
theorem ofStageMorphism_inverseImage (n : SimplexCategory)
    [(ofStage C n).IsCocontinuous (J n).toGrothendieck (topology C J)]
    [HasSheafify (J n).toGrothendieck (Type w)]
    [∀ F : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseRightKanExtension F] :
    (ofStageMorphism C J n)⁻¹ =
      (ofStage C n).sheafPullbackCocontinuous (Type w)
        (J n).toGrothendieck (topology C J) :=
  rfl

/-- Restriction of sheaves along the degree-`n` inclusion, i.e. `F ↦ F_n`. -/
abbrev stageRestrict (A : Type (w + 1)) [Category.{w} A] (n : SimplexCategory)
    [(ofStage C n).IsContinuous (J n).toGrothendieck (topology C J)] :
    Sheaf (topology C J) A ⥤ Sheaf ((J n).toGrothendieck) A :=
  (ofStage C n).sheafPushforwardContinuous A (J n).toGrothendieck (topology C J)

/-- Type-valued lower shriek `g^{Sh}_{n!}` along the degree-`n` inclusion. -/
abbrev sheafLowerShriek (n : SimplexCategory)
    [(ofStage C n).IsContinuous (J n).toGrothendieck (topology C J)]
    [HasWeakSheafify (topology C J) (Type w)]
    [∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasLeftKanExtension P] :
    Sheaf ((J n).toGrothendieck) (Type w) ⥤ Sheaf (topology C J) (Type w) :=
  (ofStage C n).sheafPullback (Type w) (J n).toGrothendieck (topology C J)

/-- Abelian lower shriek `g_{n!}` along the degree-`n` inclusion. -/
abbrev abelianLowerShriek (n : SimplexCategory)
    [(ofStage C n).IsContinuous (J n).toGrothendieck (topology C J)]
    [HasWeakSheafify (topology C J) AddCommGrpCat.{w}]
    [∀ P : (C.obj n)ᵒᵖ ⥤ AddCommGrpCat.{w}, (ofStage C n).op.HasLeftKanExtension P] :
    Sheaf ((J n).toGrothendieck) AddCommGrpCat.{w} ⥤
      Sheaf (topology C J) AddCommGrpCat.{w} :=
  (ofStage C n).sheafPullback AddCommGrpCat.{w} (J n).toGrothendieck (topology C J)

/-- The canonical cocontinuous-to-continuous comparison along `ofStage C n`. -/
def inverseImageIso (n : SimplexCategory)
    [(ofStage C n).IsContinuous (J n).toGrothendieck (topology C J)]
    [(ofStage C n).IsCocontinuous (J n).toGrothendieck (topology C J)]
    [HasWeakSheafify (J n).toGrothendieck (Type w)]
    [HasWeakSheafify (topology C J) (Type w)]
    [∀ F : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseRightKanExtension F] :
    (ofStage C n).sheafPullbackCocontinuous (Type w)
        (J n).toGrothendieck (topology C J) ≅
      stageRestrict C J (Type w) n :=
  Functor.CocontinuousPullback.comparisonIso (ofStage C n)
    (J n).toGrothendieck (topology C J)

/-- The forward map of `inverseImageIso` is the canonical cocontinuous-to-continuous
comparison. -/
theorem inverseImageIso_hom (n : SimplexCategory)
    [(ofStage C n).IsContinuous (J n).toGrothendieck (topology C J)]
    [(ofStage C n).IsCocontinuous (J n).toGrothendieck (topology C J)]
    [HasWeakSheafify (J n).toGrothendieck (Type w)]
    [HasWeakSheafify (topology C J) (Type w)]
    [∀ F : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseRightKanExtension F] :
    (inverseImageIso C J n).hom =
      Functor.CocontinuousPullback.comparison (ofStage C n)
        (J n).toGrothendieck (topology C J) :=
  rfl

/-- Type-valued lower shriek is left adjoint to restriction along `ofStage C n`. -/
def sheafLowerShriek_adjunction (n : SimplexCategory)
    [(ofStage C n).IsContinuous (J n).toGrothendieck (topology C J)]
    [HasWeakSheafify (topology C J) (Type w)]
    [∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasLeftKanExtension P] :
    sheafLowerShriek C J n ⊣ stageRestrict C J (Type w) n :=
  (ofStage C n).sheafAdjunctionContinuous (Type w)
    (J n).toGrothendieck (topology C J)

/-- Abelian lower shriek is left adjoint to restriction along `ofStage C n`. -/
def abelianLowerShriek_adjunction (n : SimplexCategory)
    [(ofStage C n).IsContinuous (J n).toGrothendieck (topology C J)]
    [HasWeakSheafify (topology C J) AddCommGrpCat.{w}]
    [∀ P : (C.obj n)ᵒᵖ ⥤ AddCommGrpCat.{w}, (ofStage C n).op.HasLeftKanExtension P] :
    abelianLowerShriek C J n ⊣ stageRestrict C J AddCommGrpCat.{w} n :=
  (ofStage C n).sheafAdjunctionContinuous AddCommGrpCat.{w}
    (J n).toGrothendieck (topology C J)

end CategoryTheory.SimplicialSites

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

variable [HasWeakSheafify (topology C J) (Type w)]
variable [∀ n, HasSheafify (J n).toGrothendieck (Type w)]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasLeftKanExtension P]
variable [∀ n, ∀ P : (C.obj n)ᵒᵖ ⥤ Type w, (ofStage C n).op.HasPointwiseRightKanExtension P]
variable [HasSheafify (topology C J) (Type w)]

/-- The inverse image of the canonical stage topos morphism is naturally isomorphic to restriction. -/
def ofStageMorphism_inverseImage_iso_stageRestrict (n : SimplexCategory) :
    (ofStageMorphism C J n)⁻¹ ≅ stageRestrict C J (Type w) n :=
  CategoryTheory.eqToIso (ofStageMorphism_inverseImage C J n) ≪≫ inverseImageIso C J n

end CategoryTheory.SimplicialSites

namespace CategoryTheory.SimplicialSites

variable (C : SimplexCategory ⥤ Cat.{v, u}) (J : ∀ n, Precoverage (C.obj n))
variable [∀ n, HasWeakSheafify (J n).toGrothendieck (Type w)]
variable [∀ (m n : SimplexCategory) (φ : m ⟶ n) (P : (C.obj m)ᵒᵖ ⥤ Type w),
    ((C.map φ).toFunctor).op.HasLeftKanExtension P]
variable [IsMorphismDiagram C J]

/-- The actual abelian inverse image along a structure map, constructed from its
left-exact Type inverse image. No abelian sheafification or abelian Kan hypothesis
is required at any stage. -/
def stageAbelianPullback {n m : SimplexCategory} (φ : n ⟶ m) :
    Sheaf (J n).toGrothendieck AddCommGrpCat.{w} ⥤
      Sheaf (J m).toGrothendieck AddCommGrpCat.{w} :=
  AbelianSheaf.pullback (J n).toGrothendieck (J m).toGrothendieck (C.map φ).toFunctor

/-- The constructed stage abelian inverse image is left adjoint to the ordinary
continuous direct image. -/
def stageAbelianPullbackAdjunction {n m : SimplexCategory} (φ : n ⟶ m) :
    stageAbelianPullback C J φ ⊣
      (C.map φ).toFunctor.sheafPushforwardContinuous AddCommGrpCat.{w}
        (J n).toGrothendieck (J m).toGrothendieck :=
  AbelianSheaf.pullbackAdjunction (J n).toGrothendieck (J m).toGrothendieck
    (C.map φ).toFunctor

/-- Composition of the constructed stage abelian inverse images, using their
actual adjunctions and the canonical composition of continuous direct images. -/
def stageAbelianPullbackCompIso {l m n : SimplexCategory} (φ : l ⟶ m) (ψ : m ⟶ n) :
    stageAbelianPullback C J φ ⋙ stageAbelianPullback C J ψ ≅
      stageAbelianPullback C J (φ ≫ ψ) :=
  Adjunction.leftAdjointUniq
    (((stageAbelianPullbackAdjunction C J φ).comp
      (stageAbelianPullbackAdjunction C J ψ)).ofNatIsoRight
        (Functor.sheafPushforwardContinuousComp' (map_comp_toFunctor C φ ψ)
          AddCommGrpCat.{w} (J l).toGrothendieck (J m).toGrothendieck
          (J n).toGrothendieck))
    (stageAbelianPullbackAdjunction C J (φ ≫ ψ))

end CategoryTheory.SimplicialSites
