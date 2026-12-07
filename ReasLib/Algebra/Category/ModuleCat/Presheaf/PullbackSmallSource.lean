module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension

/-! # Presheaf module pullback with a small source site

The free represented construction needs the source objects and both Hom universes to fit the
coefficient universe. The target object's universe can be independent: each actual source free
representable is sent to the free representable of its given target image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u d

namespace PresheafOfModules.SmallSourcePullback

variable {C : Type u} [SmallCategory C] {D : Type d} [Category.{u} D]
variable {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}}
variable (φ : S ⟶ F.op ⋙ R)

/-- The actual free target representable corepresents pushforward evaluated at the specified
free source representable. Both maps are the original free-Yoneda maps. -/
def freeCorepresentable (X : C) :
    (PresheafOfModules.pushforward φ ⋙
      coyoneda.obj (op ((PresheafOfModules.free S).obj (yoneda.obj X)))).CorepresentableBy
        ((PresheafOfModules.free R).obj (yoneda.obj (F.obj X))) where
  homEquiv {M} := PresheafOfModules.freeYonedaEquiv.trans
    (PresheafOfModules.freeYonedaEquiv (M := (PresheafOfModules.pushforward φ).obj M)).symm
  homEquiv_comp {M N} g f := PresheafOfModules.freeYonedaEquiv.injective (by
    dsimp
    erw [Equiv.apply_symm_apply, PresheafOfModules.freeYonedaEquiv_comp]
    conv_rhs => erw [PresheafOfModules.freeYonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    rfl)

/-- Each genuine free source summand has the specified actual pullback value. -/
theorem pullbackObjIsDefined_free (X : C) :
    PresheafOfModules.pullbackObjIsDefined φ ((PresheafOfModules.free S).obj (yoneda.obj X)) :=
  (freeCorepresentable φ X).isCorepresentable

/-- The original source free presentation constructs the adjoint object using its actual
coproducts and cokernel, with the target representables already supplied above. -/
theorem pullbackObjIsDefined_eq_top : PresheafOfModules.pullbackObjIsDefined.{u} φ = ⊤ := by
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  apply Functor.leftAdjointObjIsDefined_of_isColimit M.isColimitFreeYonedaCoproductsCokernelCofork
  rintro (_ | _)
  all_goals
    apply Functor.leftAdjointObjIsDefined_colimit _ (fun _ ↦ pullbackObjIsDefined_free _ _)

/-- The adjunction certificate contains the native free represented and colimit construction. -/
instance isRightAdjoint : (PresheafOfModules.pushforward.{u} φ).IsRightAdjoint :=
  Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (pullbackObjIsDefined_eq_top φ)

/-- The generator indexed by a source section, in the actual adjoint pullback. -/
def generator (M : PresheafOfModules.{u} S) (X : Cᵒᵖ) (m : M.obj X) :
    ((PresheafOfModules.pullback φ).obj M).obj (F.op.obj X) :=
  (((PresheafOfModules.pullbackPushforwardAdjunction φ).unit.app M).app X).hom m

/-- Source coefficients act through the given map of coefficient presheaves. -/
theorem generator_smul (M : PresheafOfModules.{u} S) (X : Cᵒᵖ)
    (r : S.obj X) (m : M.obj X) :
    generator φ M X (r • m) = (show R.obj (F.op.obj X) from (φ.app X).hom r) • generator φ M X m :=
  (((PresheafOfModules.pullbackPushforwardAdjunction φ).unit.app M).app X).hom.map_smul r m

/-- Generators commute with restriction along source arrows. -/
theorem generator_map (M : PresheafOfModules.{u} S) {X Y : Cᵒᵖ}
    (i : X ⟶ Y) (m : M.obj X) :
    generator φ M Y ((M.map i).hom m) =
      (((PresheafOfModules.pullback φ).obj M).map (F.op.map i)).hom
        (generator φ M X m) := by
  exact PresheafOfModules.naturality_apply
    ((PresheafOfModules.pullbackPushforwardAdjunction φ).unit.app M) i m

/-! The following predicate records the local finite-support statement which is used when the
presheaf pullback is subsequently sheafified.  The covering sieve is part of the statement, so
this does not replace a sheaf epimorphism by surjectivity on global sections. -/

def LocalFiniteGeneratorExpression (K : CategoryTheory.GrothendieckTopology D)
    (M : PresheafOfModules.{u} S) : Prop :=
  ∀ {Y : Dᵒᵖ} (x : ((PresheafOfModules.pullback φ).obj M).obj Y),
    ∃ s : CategoryTheory.Sieve Y.unop, s ∈ K Y.unop ∧
      ∀ (Z : D) (f : Z ⟶ Y.unop), s.arrows f →
        ∃ (t : Finset (Σ X : Cᵒᵖ, M.obj X × (F.op.obj X ⟶ Opposite.op Z))),
          ∃ (a : (Σ X : Cᵒᵖ, M.obj X × (F.op.obj X ⟶ Opposite.op Z)) →
            (R.obj (Opposite.op Z))),
            ((PresheafOfModules.pullback φ).obj M).map f.op x =
              t.sum (fun i ↦ a i •
                (((PresheafOfModules.pullback φ).obj M).map i.2.2).hom
                  (generator φ M i.1 i.2.1))

set_option backward.isDefEq.respectTransparency false in
/-- The coproduct of the free representables indexed by actual source sections maps epically
to pullback: cancellation is detected by the adjunction unit. Objectwise this coproduct is the
free module on the pairs consisting of a source section and a target restriction arrow, so its
elements have finite support. -/
theorem localFiniteGeneratorExpression (K : CategoryTheory.GrothendieckTopology D)
    (M : PresheafOfModules.{u} S) :
    LocalFiniteGeneratorExpression φ K M := by
  classical
  let N := (PresheafOfModules.pullback φ).obj M
  let T : Dᵒᵖ ⥤ Type u :=
    { obj Y := Σ X : Cᵒᵖ, M.obj X × (F.op.obj X ⟶ Y)
      map f := ↾fun i ↦ ⟨i.1, i.2.1, i.2.2 ≫ f⟩
      map_id Y := by
        apply ConcreteCategory.hom_ext
        intro i
        change (⟨i.1, i.2.1, i.2.2 ≫ 𝟙 Y⟩ : Σ X : Cᵒᵖ, M.obj X × (F.op.obj X ⟶ Y)) = i
        simp
      map_comp f g := by
        apply ConcreteCategory.hom_ext
        intro i
        change (⟨i.1, i.2.1, i.2.2 ≫ (f ≫ g)⟩ : Σ X : Cᵒᵖ, M.obj X × (F.op.obj X ⟶ _)) =
          ⟨i.1, i.2.1, (i.2.2 ≫ f) ≫ g⟩
        rw [Category.assoc] }
  let e : T ⟶ N.presheaf ⋙ forget AddCommGrpCat :=
    { app Y := ↾fun i ↦ N.map i.2.2 (generator φ M i.1 i.2.1)
      naturality Y Z f := by
        ext i
        exact N.map_comp_apply i.2.2 f (generator φ M i.1 i.2.1) }
  let p : PresheafOfModules.freeObj (R := R) T ⟶ N :=
    PresheafOfModules.freeObjDesc e
  have hp (X : Cᵒᵖ) (m : M.obj X) :
      (p.app (F.op.obj X)).hom (ModuleCat.freeMk (⟨X, m, 𝟙 _⟩ : T.obj _)) =
        generator φ M X m := by
    change ModuleCat.freeDesc (e.app _) (ModuleCat.freeMk _) = _
    rw [ModuleCat.freeDesc_apply]
    change N.map (𝟙 _) (generator φ M X m) = generator φ M X m
    simp
  haveI : Epi p := by
    constructor
    intro Q f g h
    apply ((PresheafOfModules.pullbackPushforwardAdjunction φ).homEquiv M Q).injective
    ext X m
    have hh := congrArg
      (fun k : PresheafOfModules.freeObj (R := R) T ⟶ Q ↦
        (k.app (F.op.obj X)).hom (ModuleCat.freeMk (⟨X, m, 𝟙 _⟩ : T.obj _))) h
    change (f.app _).hom ((p.app _).hom _) =
      (g.app _).hom ((p.app _).hom _) at hh
    simp only [hp] at hh
    exact hh
  intro Y x
  refine ⟨⊤, K.top_mem _, ?_⟩
  intro Z f hf
  obtain ⟨c, hc⟩ := PresheafOfModules.surjective_of_epi p (op Z) (N.map f.op x)
  let a : T.obj (op Z) →₀ R.obj (op Z) := c
  refine ⟨a.support, fun i ↦ a i, ?_⟩
  change N.map f.op x = _
  refine hc.symm.trans ?_
  change (Finsupp.lift (N.obj (op Z)) (R.obj (op Z)) (T.obj (op Z))
    (fun i ↦ (N.map i.2.2).hom (generator φ M i.1 i.2.1))) a = _
  exact Finsupp.lift_apply (N.obj (op Z)) (R.obj (op Z)) (T.obj (op Z)) _ a

/-- A map out of pullback is determined on its source-section generators. -/
theorem generator_hom_ext {M : PresheafOfModules.{u} S} {N : PresheafOfModules.{u} R}
    {f g : (PresheafOfModules.pullback φ).obj M ⟶ N}
    (h : ∀ X m, (f.app (F.op.obj X)).hom (generator φ M X m) =
      (g.app (F.op.obj X)).hom (generator φ M X m)) : f = g := by
  apply ((PresheafOfModules.pullbackPushforwardAdjunction φ).homEquiv M N).injective
  ext X m
  exact h X m

/-- Extend a compatible family of linear section maps by the original adjunction.
No geometric extension construction is an input to this interface. -/
def desc {M : PresheafOfModules.{u} S} {N : PresheafOfModules.{u} R}
    (s : ∀ X, M.obj X ⟶ ((PresheafOfModules.pushforward φ).obj N).obj X)
    (hs : ∀ {X Y} (i : X ⟶ Y), M.map i ≫
        (ModuleCat.restrictScalars (S.map i).hom).map (s Y) =
      s X ≫ ((PresheafOfModules.pushforward φ).obj N).map i) :
    (PresheafOfModules.pullback φ).obj M ⟶ N :=
  ((PresheafOfModules.pullbackPushforwardAdjunction φ).homEquiv M N).symm
    { app := s, naturality := hs }

/-- The extension has the prescribed value on every generator. -/
@[simp] theorem desc_generator {M : PresheafOfModules.{u} S}
    {N : PresheafOfModules.{u} R}
    (s : ∀ X, M.obj X ⟶ ((PresheafOfModules.pushforward φ).obj N).obj X)
    (hs : ∀ {X Y} (i : X ⟶ Y), M.map i ≫
        (ModuleCat.restrictScalars (S.map i).hom).map (s Y) =
      s X ≫ ((PresheafOfModules.pushforward φ).obj N).map i)
    (X : Cᵒᵖ) (m : M.obj X) :
    ((desc φ s hs).app (F.op.obj X)).hom (generator φ M X m) = (s X).hom m := by
  have h := ((PresheafOfModules.pullbackPushforwardAdjunction φ).homEquiv M N).apply_symm_apply
    (show M ⟶ (PresheafOfModules.pushforward φ).obj N from { app := s, naturality := hs })
  exact congrArg (fun k : M ⟶ (PresheafOfModules.pushforward φ).obj N ↦ (k.app X).hom m) h

end PresheafOfModules.SmallSourcePullback

namespace PresheafOfModules.SiteAdjunctionPullback

open scoped ChangeOfRings

universe c v e t w

variable {C : Type c} [Category.{v} C] {D : Type e} [Category.{t} D]
variable {F : C ⥤ D} {G : D ⥤ C} (h : G ⊣ F)
variable {S : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Dᵒᵖ ⥤ CommRingCat.{w}}
variable (φ : S ⟶ F.op ⋙ R)

/-- Forget commutativity while retaining the parenthesization used by pushforward. -/
def sourceRingMap : (S ⋙ forget₂ CommRingCat RingCat) ⟶
    F.op ⋙ (R ⋙ forget₂ CommRingCat RingCat) where
  app X := RingCat.ofHom (φ.app X).hom
  naturality _ _ i := congrArg (fun k ↦ (forget₂ CommRingCat RingCat).map k)
    (φ.naturality i)

/-- The coefficient map is the mate under the specified site adjunction. -/
def coefficientMap : G.op ⋙ S ⟶ R :=
  ((h.op.whiskerLeft (C := CommRingCat.{w})).homEquiv S R).symm φ

theorem coefficientMap_counit (X : Cᵒᵖ) (r : S.obj X) :
    (coefficientMap h φ).app (F.op.obj X)
        (S.map (h.counit.app X.unop).op r) = φ.app X r := by
  exact congrArg (fun k : S ⟶ F.op ⋙ R ↦ k.app X r)
    (((h.op.whiskerLeft (C := CommRingCat.{w})).homEquiv S R).apply_symm_apply φ)

/-- Precomposition on module presheaves, with the commutative coefficient view. -/
def imageRestriction (G : D ⥤ C) (S : Cᵒᵖ ⥤ CommRingCat.{w}) :
    PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{w} ((G.op ⋙ S) ⋙ forget₂ CommRingCat RingCat) :=
  pushforward₀ G (S ⋙ forget₂ CommRingCat RingCat)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along a transposed site arrow is restriction along the counit
followed by the image arrow. Keeping the adjunction abstract avoids unfolding
the geometric factorization in section calculations. -/
theorem map_transpose
    (M : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat))
    {Y : D} {X : C} (k : Y ⟶ F.obj X) (m : M.obj (op X)) :
    M.map ((h.homEquiv Y X).symm k).op m =
      M.map (G.map k).op (M.map (h.counit.app X).op m) := by
  rw [h.homEquiv_counit]
  exact M.map_comp_apply _ _ m

/-- Pullback before sheafification: restrict to the specified image object and
extend scalars by its coefficient map. Section carriers stay in universe `w`;
there is no bound on either site's object universe. -/
def functor : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat) ⥤
    PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat) :=
  imageRestriction G S ⋙
    SameSiteTensorExtension.functor (coefficientMap h φ)

set_option backward.isDefEq.respectTransparency false in
/-- Tensor generators restrict along the specified image functor. -/
theorem map_one_tmul
    (M : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat))
    {Y Z : Dᵒᵖ} (i : Y ⟶ Z) (m : M.obj (G.op.obj Y)) :
    ((functor h φ).obj M).map i
        ((1 : R.obj Y) ⊗ₜ[S.obj (G.op.obj Y), ((coefficientMap h φ).app Y).hom] m) =
      (1 : R.obj Z) ⊗ₜ[S.obj (G.op.obj Z), ((coefficientMap h φ).app Z).hom]
        (show M.obj (G.op.obj Z) from M.map (G.op.map i) m) :=
  SameSiteTensorExtension.restriction_one_tmul (coefficientMap h φ)
    ((imageRestriction G S).obj M) i m

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary whiskering adjunction restricts to the semilinear maps dictated
by the coefficient mate. Both directions retain their original section formulas. -/
def restrictionHomEquiv
    (M : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat))
    (N : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)) :
    ((imageRestriction G S).obj M ⟶
      (restrictScalars (SameSiteTensorExtension.ringMap (coefficientMap h φ))).obj N) ≃
    (M ⟶ (pushforward (sourceRingMap φ)).obj N) where
  toFun g := homMk
    (((h.op.whiskerLeft (C := AddCommGrpCat.{w})).homEquiv M.presheaf N.presheaf)
      ((toPresheaf _).map g)) (by
        intro X r m
        change g.app (F.op.obj X) (M.map (h.counit.app X.unop).op (r • m)) = _
        rw [M.map_smul, (g.app _).hom.map_smul]
        exact congrArg (fun a : R.obj (F.op.obj X) ↦
          @SMul.smul _ (N.obj (F.op.obj X)) _ a
            (g.app (F.op.obj X) (M.map (h.counit.app X.unop).op m)))
              (coefficientMap_counit h φ X r))
  invFun f := homMk
    (((h.op.whiskerLeft (C := AddCommGrpCat.{w})).homEquiv M.presheaf N.presheaf).symm
      ((toPresheaf _).map f)) (by
        intro Y r m
        change N.map (h.unit.app Y.unop).op (f.app (G.op.obj Y) (r • m)) = _
        rw [(f.app _).hom.map_smul]
        exact N.map_smul (h.unit.app Y.unop).op
          ((φ.app (G.op.obj Y)).hom r) (f.app (G.op.obj Y) m))
  left_inv g := by
    ext Y m
    exact congrArg (fun k : G.op ⋙ M.presheaf ⟶ N.presheaf ↦ k.app Y m)
      (Equiv.symm_apply_apply
        ((h.op.whiskerLeft (C := AddCommGrpCat.{w})).homEquiv M.presheaf N.presheaf)
        ((toPresheaf _).map g))
  right_inv f := by
    ext X m
    exact congrArg (fun k : M.presheaf ⟶ F.op ⋙ N.presheaf ↦ k.app X m)
      (Equiv.apply_symm_apply
        ((h.op.whiskerLeft (C := AddCommGrpCat.{w})).homEquiv M.presheaf N.presheaf)
        ((toPresheaf _).map f))

/-- The tensor adjunction followed by the specified site adjunction. -/
def homEquiv
    (M : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat))
    (N : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)) :
    ((functor h φ).obj M ⟶ N) ≃
      (M ⟶ (pushforward (sourceRingMap φ)).obj N) :=
  ((SameSiteTensorExtension.adjunction (coefficientMap h φ)).homEquiv _ _).trans
    (restrictionHomEquiv h φ M N)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse transpose takes `1 ⊗ m` to restriction along the adjunction unit. -/
theorem homEquiv_symm_one_tmul
    {M : PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat)}
    {N : PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)}
    (f : M ⟶ (pushforward (sourceRingMap φ)).obj N)
    (Y : Dᵒᵖ) (m : M.obj (G.op.obj Y)) :
    ((homEquiv h φ M N).symm f).app Y
        ((1 : R.obj Y) ⊗ₜ[S.obj (G.op.obj Y), ((coefficientMap h φ).app Y).hom] m) =
      N.map (h.unit.app Y.unop).op (f.app (G.op.obj Y) m) := by
  let a := (restrictionHomEquiv h φ M N).symm f
  have hh := ((ModuleCat.extendRestrictScalarsAdj ((coefficientMap h φ).app Y).hom).homEquiv
    (((imageRestriction G S).obj M).obj Y) (N.obj Y)).apply_symm_apply (a.app Y)
  exact CategoryTheory.congr_fun hh m

set_option backward.isDefEq.respectTransparency false in
/-- The implemented tensor functor is left adjoint to the actual module
pushforward, with no chosen object or unproved invertibility certificate. -/
def adjunction : functor h φ ⊣
    pushforward (sourceRingMap φ) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := homEquiv h φ
    homEquiv_naturality_left_symm := by
      intro M' M N f g
      apply PresheafOfModules.hom_ext
      intro Y
      apply ModuleCat.ExtendScalars.hom_ext
      intro m
      change ((homEquiv h φ M' N).symm (f ≫ g)).app Y
          ((1 : R.obj Y) ⊗ₜ[S.obj (G.op.obj Y), ((coefficientMap h φ).app Y).hom] m) =
        ((homEquiv h φ M N).symm g).app Y
          ((ModuleCat.extendScalars ((coefficientMap h φ).app Y).hom).map
            (f.app (G.op.obj Y))
              ((1 : R.obj Y) ⊗ₜ[S.obj (G.op.obj Y), ((coefficientMap h φ).app Y).hom] m))
      erw [ModuleCat.ExtendScalars.map_tmul]
      erw [homEquiv_symm_one_tmul]
    homEquiv_naturality_right := by
      intro M N N' f g
      ext X m
      rfl }

end PresheafOfModules.SiteAdjunctionPullback
