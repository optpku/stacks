module

public import ReasLib.CategoryTheory.Fibered.Presheaf
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Fibered.Presheaf.Projective
public import ReasLib.CategoryTheory.Sites.CategoryHomology.Derived
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived fiber category homology

This leaf keeps the projective-resolution presentation of fiber category homology separate from
the bar-complex owner.  Import `CategoryHomology` for the hypothesis-light bar API; import this
leaf only when a derived-colimit presentation is part of the statement.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v wX vX w

namespace CategoryTheory.FiberedCategoryOver.FiberHomology.Derived

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable (X : FiberedCategoryOver.{u, v, wX, vX} C)
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify (X.p.inheritedTopology J) AddCommGrpCat.{w}]
variable [∀ V : C,
  HasProjectiveResolutions ((X.p.Fiber V)ᵒᵖ ⥤ AddCommGrpCat.{w})]
variable [∀ V : C,
  HasColimitsOfShape (X.p.Fiber V)ᵒᵖ AddCommGrpCat.{w}]
variable [Presheaf.PreservesProjectiveReindex X AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
private theorem leftDerived_additive
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasProjectiveResolutions A] (F : A ⥤ B) [F.Additive] (n : ℕ) :
    (F.leftDerived n).Additive := by
  letI : (projectiveResolutions A).Additive := {
    map_add := by
      intro Y Z f g
      change (HomotopyCategory.quotient A (ComplexShape.down ℕ)).map
          (ProjectiveResolution.lift (f + g) _ _) =
        (HomotopyCategory.quotient A (ComplexShape.down ℕ)).map
          (ProjectiveResolution.lift f _ _) +
        (HomotopyCategory.quotient A (ComplexShape.down ℕ)).map
          (ProjectiveResolution.lift g _ _)
      erw [← (HomotopyCategory.quotient A (ComplexShape.down ℕ)).map_add]
      apply HomotopyCategory.eq_of_homotopy
      apply ProjectiveResolution.liftHomotopy (f + g)
      · exact ProjectiveResolution.lift_commutes _ _ _
      · simp only [Preadditive.add_comp, ProjectiveResolution.lift_commutes,
          Functor.map_add, Preadditive.comp_add] }
  dsimp only [Functor.leftDerived, Functor.leftDerivedToHomotopyCategory]
  infer_instance

/-- The derived-colimit category homology object of the restriction to one fiber. -/
@[stacks 08PI "derived fiber category homology object"]
abbrev homology
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (V : C)
    [HasProjectiveResolutions ((X.p.Fiber V)ᵒᵖ ⥤ AddCommGrpCat.{w})]
    [HasColimitsOfShape (X.p.Fiber V)ᵒᵖ AddCommGrpCat.{w}]
    (n : ℕ) :
    AddCommGrpCat.{w} :=
  CategoryHomology.categoryHomology
    (Presheaf.restrict X AddCommGrpCat.{w} F V) n

/-- The derived-colimit restriction map induced by a cartesian lift over a base arrow. -/
@[stacks 08PI "derived fiber category homology restriction map"]
abbrev restriction
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w})
    {U V : C} (f : V ⟶ U)
    [HasProjectiveResolutions ((X.p.Fiber U)ᵒᵖ ⥤ AddCommGrpCat.{w})]
    [HasProjectiveResolutions ((X.p.Fiber V)ᵒᵖ ⥤ AddCommGrpCat.{w})]
    [HasColimitsOfShape (X.p.Fiber U)ᵒᵖ AddCommGrpCat.{w}]
    [HasColimitsOfShape (X.p.Fiber V)ᵒᵖ AddCommGrpCat.{w}]
    [(Presheaf.reindex X AddCommGrpCat.{w} f).PreservesProjectiveObjects]
    (n : ℕ) :
    homology X F U n ⟶ homology X F V n :=
  CategoryHomology.map
    ((Functor.Cleavage.ofIsFibered X.p).reindex f)
    (Presheaf.cartesianRestriction X AddCommGrpCat.{w} F f) n

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem map_unit
    {D : Type*} [Category* D]
    [HasColimitsOfShape Dᵒᵖ AddCommGrpCat.{w}]
    [HasProjectiveResolutions (Dᵒᵖ ⥤ AddCommGrpCat.{w})]
    (u : D ⥤ D)
    [(Functor.presheafInverseImage u AddCommGrpCat.{w}).PreservesProjectiveObjects]
    (β : 𝟭 (Dᵒᵖ ⥤ AddCommGrpCat.{w}) ⟶
      Functor.presheafInverseImage u AddCommGrpCat.{w})
    (hβ : Functor.whiskerRight β (colim : (Dᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ _) ≫
      colimitPreNat u.op = 𝟙 _) (F : Dᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    CategoryHomology.map u (β.app F) n = 𝟙 _ := by
  let H : (Dᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} := colim
  let R := Functor.presheafInverseImage u AddCommGrpCat.{w}
  let P := projectiveResolution F
  let P' := R.mapProjectiveResolution P
  let φ : P.complex ⟶ P'.complex :=
    (NatTrans.mapHomologicalComplex β (ComplexShape.down ℕ)).app P.complex
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (β.app F) P P' φ (by
      change β.app (P.complex.X 0) ≫ R.map (P.π.f 0) = P.π.f 0 ≫ β.app F
      exact (β.naturality (P.π.f 0)).symm) H n
  have hc : (H.leftDerived n).map (β.app F) ≫
      (CategoryHomology.precompLeftDerivedIso u F n).hom =
        (NatTrans.leftDerived (Functor.whiskerRight β H) n).app F := by
    change (H.leftDerived n).map (β.app F) ≫
      ((P'.isoLeftDerivedObj H n).hom ≫ (P.isoLeftDerivedObj (R ⋙ H) n).inv) = _
    rw [← Category.assoc, h]
    exact (P.leftDerived_app_eq (Functor.whiskerRight β H) n).symm
  rw [CategoryHomology.map_eq_precompLeftDerived]
  change ((H.leftDerived n).map (β.app F) ≫
    (CategoryHomology.precompLeftDerivedIso u F n).hom) ≫
      (NatTrans.leftDerived (colimitPreNat u.op) n).app F = _
  rw [hc, ← NatTrans.comp_app, ← NatTrans.leftDerived_comp, hβ,
    NatTrans.leftDerived_id]
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem map_indexNat
    {D E : Type*} [Category* D] [Category* E]
    [HasColimitsOfShape Dᵒᵖ AddCommGrpCat.{w}]
    [HasColimitsOfShape Eᵒᵖ AddCommGrpCat.{w}]
    [HasProjectiveResolutions (Dᵒᵖ ⥤ AddCommGrpCat.{w})]
    [HasProjectiveResolutions (Eᵒᵖ ⥤ AddCommGrpCat.{w})]
    (u v : D ⥤ E)
    [(Functor.presheafInverseImage u AddCommGrpCat.{w}).PreservesProjectiveObjects]
    [(Functor.presheafInverseImage v AddCommGrpCat.{w}).PreservesProjectiveObjects]
    (β : Functor.presheafInverseImage v AddCommGrpCat.{w} ⟶
      Functor.presheafInverseImage u AddCommGrpCat.{w})
    (hβ : Functor.whiskerRight β (colim : (Dᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ _) ≫
      colimitPreNat u.op = colimitPreNat v.op)
    {F : Eᵒᵖ ⥤ AddCommGrpCat.{w}} {G : Dᵒᵖ ⥤ AddCommGrpCat.{w}}
    (t : G ⟶ v.op ⋙ F) (n : ℕ) :
    CategoryHomology.map u (t ≫ β.app F) n = CategoryHomology.map v t n := by
  let H : (Dᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} := colim
  let R := Functor.presheafInverseImage u AddCommGrpCat.{w}
  let S := Functor.presheafInverseImage v AddCommGrpCat.{w}
  let P := projectiveResolution F
  let P' := R.mapProjectiveResolution P
  let P'' := S.mapProjectiveResolution P
  let φ : P''.complex ⟶ P'.complex :=
    (NatTrans.mapHomologicalComplex β (ComplexShape.down ℕ)).app P.complex
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (β.app F) P'' P' φ (by
      change β.app (P.complex.X 0) ≫ R.map (P.π.f 0) =
        S.map (P.π.f 0) ≫ β.app F
      exact (β.naturality (P.π.f 0)).symm) H n
  have hc : (H.leftDerived n).map (β.app F) ≫
      (CategoryHomology.precompLeftDerivedIso u F n).hom =
        (CategoryHomology.precompLeftDerivedIso v F n).hom ≫
          (NatTrans.leftDerived (Functor.whiskerRight β H) n).app F := by
    rw [P.leftDerived_app_eq (Functor.whiskerRight β H) n]
    change (H.leftDerived n).map (β.app F) ≫
      ((P'.isoLeftDerivedObj H n).hom ≫ (P.isoLeftDerivedObj (R ⋙ H) n).inv) =
      ((P''.isoLeftDerivedObj H n).hom ≫ (P.isoLeftDerivedObj (S ⋙ H) n).inv) ≫
        ((P.isoLeftDerivedObj (S ⋙ H) n).hom ≫ _ ≫
          (P.isoLeftDerivedObj (R ⋙ H) n).inv)
    rw [← Category.assoc, h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hc' : (H.leftDerived n).map (β.app F) ≫
      (CategoryHomology.precompLeftDerivedIso u F n).hom ≫
        (NatTrans.leftDerived (colimitPreNat u.op) n).app F =
      (CategoryHomology.precompLeftDerivedIso v F n).hom ≫
        (NatTrans.leftDerived (colimitPreNat v.op) n).app F := by
    rw [← Category.assoc, hc, Category.assoc,
      ← NatTrans.comp_app, ← NatTrans.leftDerived_comp, hβ]
  rw [CategoryHomology.map_eq_precompLeftDerived, CategoryHomology.map_eq_precompLeftDerived]
  change (H.leftDerived n).map (t ≫ β.app F) ≫ _ ≫ _ =
    (H.leftDerived n).map t ≫ _ ≫ _
  rw [Functor.map_comp]
  simpa only [Category.assoc] using congrArg ((H.leftDerived n).map t ≫ ·) hc'

set_option backward.isDefEq.respectTransparency false in
/-- Identity law for derived-colimit fiber homology restriction. -/
@[simp, stacks 08PI "derived fiber homology identity map"]
theorem restriction_id
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) (U : C) :
    restriction X F (𝟙 U) n = 𝟙 (homology X F U n) := by
  let u := (Functor.Cleavage.ofIsFibered X.p).reindex (𝟙 U)
  let β := (Presheaf.reindexIdIso X AddCommGrpCat.{w} (U := U)).inv
  have hβ : Functor.whiskerRight β
      (colim : ((X.p.Fiber U)ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ _) ≫
        colimitPreNat u.op = 𝟙 _ := by
    apply NatTrans.ext
    funext M
    change colim.map (Functor.whiskerRight
      (NatTrans.op ((Functor.Cleavage.Reindex.idIso
        (Functor.Cleavage.ofIsFibered X.p) U).inv)) M) ≫
        colimit.pre M u.op = 𝟙 _
    rw [← colimit.pre_map']
    change colimit.pre M (𝟭 ((X.p.Fiber U)ᵒᵖ)) = 𝟙 _
    erw [colimit.pre_id]
    exact Functor.map_id _ _
  have ht : Presheaf.cartesianRestriction X AddCommGrpCat.{w} F (𝟙 U) =
      β.app (Presheaf.restrict X AddCommGrpCat.{w} F U) := by
    apply NatTrans.ext
    funext x
    change F.map (op ((Functor.Cleavage.ofIsFibered X.p).cartesianHom (𝟙 U) x.unop)) =
      F.map (Quiver.Hom.op (((Functor.Cleavage.Reindex.idIsoApp
        (Functor.Cleavage.ofIsFibered X.p) U x.unop).inv).1))
    rw [Functor.Cleavage.Reindex.idIsoApp.inv.eq_cartesianHom]
    rfl
  change CategoryHomology.map u _ n = _
  rw [ht]
  exact map_unit u β hβ _ n

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Composition law for derived-colimit fiber homology restriction. -/
@[simp, stacks 08PI "derived fiber homology composition map"]
theorem restriction_comp
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) :
    restriction X F (g ≫ f) n =
      restriction X F f n ≫ restriction X F g n := by
  let χ := Functor.Cleavage.ofIsFibered X.p
  let u := χ.reindex (g ≫ f)
  let v := χ.reindex f ⋙ χ.reindex g
  let β := (Presheaf.reindexCompIso X AddCommGrpCat.{w} f g).hom
  have hβ : Functor.whiskerRight β
      (colim : ((X.p.Fiber U)ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ _) ≫
        colimitPreNat u.op = colimitPreNat v.op := by
    apply NatTrans.ext
    funext M
    change colim.map (Functor.whiskerRight
      (NatTrans.op ((Functor.Cleavage.Reindex.compIso χ f g).hom)) M) ≫
        colimit.pre M u.op = colimit.pre M v.op
    exact (colimit.pre_map' M
      (NatTrans.op ((Functor.Cleavage.Reindex.compIso χ f g).hom))).symm
  have ht : Presheaf.cartesianRestriction X AddCommGrpCat.{w} F (g ≫ f) =
      (Presheaf.cartesianRestriction X AddCommGrpCat.{w} F f ≫
        (Presheaf.reindex X AddCommGrpCat.{w} f).map
          (Presheaf.cartesianRestriction X AddCommGrpCat.{w} F g)) ≫
        β.app (Presheaf.restrict X AddCommGrpCat.{w} F W) := by
    apply NatTrans.ext
    funext x
    change F.map (Quiver.Hom.op (χ.cartesianHom (g ≫ f) x.unop)) =
      (F.map (Quiver.Hom.op (χ.cartesianHom f x.unop)) ≫
        F.map (Quiver.Hom.op (χ.cartesianHom g (χ.reindexObj f x.unop)))) ≫
        F.map (Quiver.Hom.op
          ((Functor.Cleavage.Reindex.compIsoApp χ f g x.unop).hom.1))
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    exact congrArg Quiver.Hom.op
      (Functor.Cleavage.Reindex.compIsoApp.hom.fac χ f g x.unop).symm
  change CategoryHomology.map u _ n =
    CategoryHomology.map (χ.reindex f)
      (Presheaf.cartesianRestriction X AddCommGrpCat.{w} F f) n ≫
        CategoryHomology.map (χ.reindex g)
          (Presheaf.cartesianRestriction X AddCommGrpCat.{w} F g) n
  rw [ht, map_indexNat u v β hβ]
  exact CategoryHomology.map_comp (χ.reindex g) (χ.reindex f)
    (Presheaf.cartesianRestriction X AddCommGrpCat.{w} F g)
    (Presheaf.cartesianRestriction X AddCommGrpCat.{w} F f) n

/-- The presheaf whose value is derived-colimit fiber category homology. -/
@[stacks 08PI "derived fiber category homology presheaf"]
def presheaf
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj V := homology X F V.unop n
  map f := restriction X F f.unop n
  map_id := fun V => restriction_id X F n V.unop
  map_comp := fun f g => restriction_comp X F n f.unop g.unop

/-- The sheafification of the derived-colimit fiber homology presheaf. -/
@[stacks 08PI "derived fiber category homology sheaf"]
abbrev sheaf
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    Sheaf J AddCommGrpCat.{w} :=
  (presheafToSheaf J AddCommGrpCat.{w}).obj (presheaf X F n)

/-- The derived-colimit fiber homology map induced by a coefficient morphism. -/
@[stacks 08PI "derived fiber homology coefficient map component"]
noncomputable abbrev mapApp
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (U : C)
    [HasProjectiveResolutions ((X.p.Fiber U)ᵒᵖ ⥤ AddCommGrpCat.{w})]
    [HasColimitsOfShape (X.p.Fiber U)ᵒᵖ AddCommGrpCat.{w}]
    (n : ℕ) :
    homology X F U n ⟶ homology X G U n :=
  CategoryHomology.map (C := X.p.Fiber U) (C' := X.p.Fiber U)
    (𝟭 (X.p.Fiber U)) (Presheaf.restrictMap X AddCommGrpCat.{w} τ U) n

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem precomp_id_hom {D : Type*} [Category* D]
    [HasColimitsOfShape Dᵒᵖ AddCommGrpCat.{w}]
    [HasProjectiveResolutions (Dᵒᵖ ⥤ AddCommGrpCat.{w})]
    (G : Dᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    (CategoryHomology.precompLeftDerivedIso (𝟭 D) G n).hom = 𝟙 _ := by
  let H : (Dᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} := colim
  let P := projectiveResolution G
  let P' := (Functor.presheafInverseImage (𝟭 D) AddCommGrpCat.{w}).mapProjectiveResolution P
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality
    (𝟙 G) P' P (𝟙 P.complex) (by
      apply NatTrans.ext
      funext x
      simp [P', Functor.mapProjectiveResolution]) H n
  have hi : (P'.isoLeftDerivedObj H n).hom = (P.isoLeftDerivedObj H n).hom := by
    erw [Functor.map_id, Category.id_comp, Functor.map_id, Category.comp_id] at h
    exact h.symm
  change (P'.isoLeftDerivedObj H n).hom ≫ (P.isoLeftDerivedObj H n).inv = 𝟙 _
  erw [hi, Iso.hom_inv_id]

omit [∀ V : C, HasProjectiveResolutions ((X.p.Fiber V)ᵒᵖ ⥤ AddCommGrpCat.{w})]
  [∀ V : C, HasColimitsOfShape (X.p.Fiber V)ᵒᵖ AddCommGrpCat.{w}]
  [Presheaf.PreservesProjectiveReindex X AddCommGrpCat.{w}] in
set_option backward.isDefEq.respectTransparency false in
private theorem mapApp_eq_leftDerived_map
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (U : C)
    [HasProjectiveResolutions ((X.p.Fiber U)ᵒᵖ ⥤ AddCommGrpCat.{w})]
    [HasColimitsOfShape (X.p.Fiber U)ᵒᵖ AddCommGrpCat.{w}]
    (n : ℕ) :
    mapApp X τ U n =
      (CategoryHomology.coefficientFunctor (C := X.p.Fiber U) n).map
        (Presheaf.restrictMap X AddCommGrpCat.{w} τ U) := by
  let H : ((X.p.Fiber U)ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w} := colim
  have h : colimitPreNat (𝟭 (X.p.Fiber U)).op = 𝟙 H := by
    apply NatTrans.ext
    funext M
    change colimit.pre M (𝟭 ((X.p.Fiber U)ᵒᵖ)) = 𝟙 _
    erw [colimit.pre_id]
    change H.map (𝟙 M) = 𝟙 _
    exact H.map_id M
  unfold mapApp
  rw [CategoryHomology.map_eq_precompLeftDerived]
  change (CategoryHomology.coefficientFunctor (C := X.p.Fiber U) n).map _ ≫
    _ ≫ _ = _
  erw [precomp_id_hom, h, NatTrans.leftDerived_id, NatTrans.id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the derived-colimit coefficient map in the base category. -/
@[stacks 08PI "derived fiber homology coefficient map naturality"]
theorem map_naturality
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (n : ℕ)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (presheaf X F n).map f ≫ mapApp X τ V.unop n =
      mapApp X τ U.unop n ≫ (presheaf X G n).map f := by
  let u := (Functor.Cleavage.ofIsFibered X.p).reindex f.unop
  have h := CategoryHomology.map_comp (𝟭 (X.p.Fiber V.unop)) u
    (ℱ := Presheaf.restrict X AddCommGrpCat.{w} G V.unop)
    (ℱ' := Presheaf.restrict X AddCommGrpCat.{w} F V.unop)
    (ℱ'' := Presheaf.restrict X AddCommGrpCat.{w} F U.unop)
    (Presheaf.restrictMap X AddCommGrpCat.{w} τ V.unop)
    (Presheaf.cartesianRestriction X AddCommGrpCat.{w} F f.unop) n
  have h' := CategoryHomology.map_comp u (𝟭 (X.p.Fiber U.unop))
    (ℱ := Presheaf.restrict X AddCommGrpCat.{w} G V.unop)
    (ℱ' := Presheaf.restrict X AddCommGrpCat.{w} G U.unop)
    (ℱ'' := Presheaf.restrict X AddCommGrpCat.{w} F U.unop)
    (Presheaf.cartesianRestriction X AddCommGrpCat.{w} G f.unop)
    (Presheaf.restrictMap X AddCommGrpCat.{w} τ U.unop) n
  change CategoryHomology.map u _ n ≫ CategoryHomology.map (𝟭 _) _ n =
    CategoryHomology.map (𝟭 _) _ n ≫ CategoryHomology.map u _ n
  erw [← h, ← h']
  congr 1
  apply NatTrans.ext
  funext x
  exact τ.naturality
    (X := op ((Functor.Fiber.fiberInclusion (p := X.p) (S := U.unop)).obj x.unop))
    (Y := op ((Functor.Fiber.fiberInclusion (p := X.p) (S := V.unop)).obj (u.obj x.unop)))
    (op ((Functor.Cleavage.ofIsFibered X.p).cartesianHom f.unop x.unop))

/-- The presheaf map on derived-colimit fiber homology induced by a coefficient morphism. -/
@[stacks 08PI "derived fiber homology coefficient map"]
noncomputable abbrev map
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (n : ℕ) :
    presheaf X F n ⟶ presheaf X G n where
  app U := mapApp X τ U.unop n
  naturality := fun {_ _} f ↦ map_naturality X τ n f

/-- The component formula for a derived-colimit coefficient map. -/
@[simp, stacks 08PI "derived fiber homology coefficient map component formula"]
theorem map_app
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (n : ℕ) (U : Cᵒᵖ) :
    (map X τ n).app U = mapApp X τ U.unop n := rfl

/-- Derived-colimit fiber homology maps preserve identity coefficient morphisms. -/
@[simp, stacks 08PI "derived fiber homology coefficient identity"]
theorem map_id (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    map X (𝟙 F) n = 𝟙 (presheaf X F n) := by
  apply NatTrans.ext
  funext U
  change mapApp X (𝟙 F) U.unop n = 𝟙 _
  rw [mapApp_eq_leftDerived_map]
  exact Functor.map_id _ _

/-- Derived-colimit fiber homology maps compose coefficient morphisms. -/
@[simp, stacks 08PI "derived fiber homology coefficient composition"]
theorem map_comp
    {F G H : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (σ : G ⟶ H) (n : ℕ) :
    map X (τ ≫ σ) n = map X τ n ≫ map X σ n := by
  apply NatTrans.ext
  funext U
  change mapApp X (τ ≫ σ) U.unop n = mapApp X τ U.unop n ≫ mapApp X σ U.unop n
  rw [mapApp_eq_leftDerived_map, mapApp_eq_leftDerived_map, mapApp_eq_leftDerived_map]
  exact (CategoryHomology.coefficientFunctor (C := X.p.Fiber U.unop) n).map_comp
    (Presheaf.restrictMap X AddCommGrpCat.{w} τ U.unop)
    (Presheaf.restrictMap X AddCommGrpCat.{w} σ U.unop)

/-- Derived fiber homology as a functor from total coefficient presheaves to base presheaves. -/
@[stacks 08PI "derived fiber homology coefficient functor"]
noncomputable def presheafFunctor (n : ℕ) :
    (X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{w}) where
  obj F := presheaf X F n
  map τ := map X τ n
  map_id F := map_id X F n
  map_comp τ σ := map_comp X τ σ n

/-- The derived fiber-homology coefficient functor is additive. -/
@[stacks 08PI "additivity of derived fiber homology coefficient functor"]
instance presheafFunctor.additive (n : ℕ) : (presheafFunctor X n).Additive where
  map_add {F G τ σ} := by
    apply NatTrans.ext
    funext U
    letI : (CategoryHomology.coefficientFunctor (C := X.p.Fiber U.unop) n).Additive :=
      leftDerived_additive
        (colim : ((X.p.Fiber U.unop)ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ AddCommGrpCat.{w}) n
    change mapApp X (τ + σ) U.unop n = mapApp X τ U.unop n + mapApp X σ U.unop n
    rw [mapApp_eq_leftDerived_map, mapApp_eq_leftDerived_map, mapApp_eq_leftDerived_map]
    exact (CategoryHomology.coefficientFunctor (C := X.p.Fiber U.unop) n).map_add
      (f := Presheaf.restrictMap X AddCommGrpCat.{w} τ U.unop)
      (g := Presheaf.restrictMap X AddCommGrpCat.{w} σ U.unop)

/-- Evaluation of the derived fiber-homology coefficient functor on objects. -/
@[simp, stacks 08PI "derived fiber homology coefficient functor object formula"]
theorem presheafFunctor_obj (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    (presheafFunctor X n).obj F = presheaf X F n := rfl

/-- Evaluation of the derived fiber-homology coefficient functor on morphisms. -/
@[simp, stacks 08PI "derived fiber homology coefficient functor map formula"]
theorem presheafFunctor_map
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (n : ℕ) :
    (presheafFunctor X n).map τ = map X τ n := rfl

/-- Derived fiber homology followed by sheafification, functorially in total coefficients. -/
@[stacks 08PI "derived fiber homology sheaf coefficient functor"]
noncomputable abbrev sheafFunctor (n : ℕ) :
    (X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ Sheaf J AddCommGrpCat.{w} :=
  presheafFunctor X n ⋙ presheafToSheaf J AddCommGrpCat.{w}

omit [HasWeakSheafify (X.p.inheritedTopology J) AddCommGrpCat.{w}] in
/-- Evaluation of the sheaf-valued derived fiber-homology functor on objects. -/
@[simp, stacks 08PI "derived fiber homology sheaf functor object formula"]
theorem sheafFunctor_obj (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    (sheafFunctor J X n).obj F = sheaf J X F n := rfl

/-- The sheaf-valued derived fiber-homology coefficient functor is additive. -/
@[stacks 08PI "additivity of derived fiber homology sheaf functor"]
instance sheafFunctor.additive (n : ℕ) : (sheafFunctor J X n).Additive := by
  letI := (sheafificationAdjunction J AddCommGrpCat.{w}).left_adjoint_additive
  dsimp only [sheafFunctor]
  infer_instance

/-- The sheaf-level derived-colimit coefficient map. -/
@[stacks 08PI "derived fiber homology sheaf coefficient map"]
noncomputable abbrev sheafMap
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (n : ℕ) :
    sheaf J X F n ⟶ sheaf J X G n :=
  (sheafFunctor J X n).map τ

omit [HasWeakSheafify (X.p.inheritedTopology J) AddCommGrpCat.{w}] in
/-- Evaluation of the sheaf-valued derived fiber-homology functor on morphisms. -/
@[simp, stacks 08PI "derived fiber homology sheaf functor map formula"]
theorem sheafFunctor_map
    {F G : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}} (τ : F ⟶ G) (n : ℕ) :
    (sheafFunctor J X n).map τ = sheafMap J X τ n := rfl

/-- Derived fiber homology on sheaves of coefficients on the inherited total topology. -/
@[stacks 08PI "derived fiber homology functor on sheaves"]
noncomputable abbrev sheafOfSheafFunctor (n : ℕ) :
    Sheaf (X.p.inheritedTopology J) AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w} :=
  sheafToPresheaf (X.p.inheritedTopology J) AddCommGrpCat.{w} ⋙ sheafFunctor J X n

/-- The derived fiber-homology functor on sheaves is additive. -/
@[stacks 08PI "additivity of derived fiber homology sheaf-of-sheaves functor"]
instance sheafOfSheafFunctor.additive (n : ℕ) :
    (sheafOfSheafFunctor J X n).Additive := by
  dsimp only [sheafOfSheafFunctor]
  infer_instance

/-- The derived fiber-homology sheaf attached to a sheaf on the inherited total topology. -/
@[stacks 08PI "derived fiber homology sheaf of a sheaf"]
abbrev sheafOfSheaf
    (F : Sheaf (X.p.inheritedTopology J) AddCommGrpCat.{w}) (n : ℕ) :
    Sheaf J AddCommGrpCat.{w} :=
  (sheafOfSheafFunctor J X n).obj F

/-- The fiberwise derived-homology component induced by the sheafification unit on the total
presheaf. -/
@[stacks 08PI "derived fiber homology associated-sheaf component"]
abbrev associatedMapApp
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (V : Cᵒᵖ) (n : ℕ) :
    (presheaf X F n).obj V ⟶
      (presheaf X ((presheafToSheaf (X.p.inheritedTopology J)
        AddCommGrpCat.{w}).obj F).1 n).obj V :=
  mapApp X (toSheafify (X.p.inheritedTopology J) F) V.unop n

omit [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- Naturality of the derived-homology comparison induced by sheafification. -/
@[stacks 08PI "derived fiber homology associated-sheaf naturality"]
theorem associatedMap_naturality
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ)
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    (presheaf X F n).map f ≫ associatedMapApp J X F V n =
      associatedMapApp J X F U n ≫
        (presheaf X ((presheafToSheaf (X.p.inheritedTopology J)
          AddCommGrpCat.{w}).obj F).1 n).map f :=
  map_naturality X (toSheafify (X.p.inheritedTopology J) F) n f

/-- The presheaf map on derived fiber homology induced by sheafification. -/
@[stacks 08PI "derived fiber homology associated-sheaf map"]
abbrev associatedMap
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    presheaf X F n ⟶
      presheaf X ((presheafToSheaf (X.p.inheritedTopology J)
        AddCommGrpCat.{w}).obj F).1 n :=
  map X (toSheafify (X.p.inheritedTopology J) F) n

/-- The sheaf-level derived-homology comparison induced by sheafification. -/
@[stacks 08PI "derived fiber homology associated-sheaf morphism"]
abbrev sheafAssociatedHom
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    sheaf J X F n ⟶
      sheafOfSheaf J X
        ((presheafToSheaf (X.p.inheritedTopology J) AddCommGrpCat.{w}).obj F) n :=
  sheafMap J X (toSheafify (X.p.inheritedTopology J) F) n

/-- Sheafification does not change the sheafified derived fiber-homology presheaf. -/
@[stacks 08PI "derived fiber homology sheafification invariance"]
theorem sheafAssociatedHom_isIso
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    IsIso (sheafAssociatedHom J X F n) := sorry

/-- Canonical invertibility instance for the derived fiber-homology sheafification comparison. -/
instance sheafAssociatedHom.instIsIso
    (F : X.totalᵒᵖ ⥤ AddCommGrpCat.{w}) (n : ℕ) :
    IsIso (sheafAssociatedHom J X F n) :=
  sheafAssociatedHom_isIso J X F n

end CategoryTheory.FiberedCategoryOver.FiberHomology.Derived
