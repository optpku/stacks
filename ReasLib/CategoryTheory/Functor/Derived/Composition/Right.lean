module

public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

@[expose] public section

/-!
# Composition Comparisons for Right Derived Functors

This file constructs the comparison from a chosen right derived model of a composite to the
composite of two chosen models. The construction is neutral in both localization functors and
does not require the two intermediate models themselves to satisfy a universal property.
-/

/-! Fiberwise derived comparisons need the left Kan extensions along opposite fiber
inclusions. These exist from base-indexed coproducts, independently of the sizes of the fibers.
The product cones below give the dual right Kan construction before passing to opposites. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uIndex vIndex uFiber vFiber uCoeff vCoeff

namespace CategoryTheory.Grothendieck.FiberKan

variable {I : Type uIndex} [Category.{vIndex} I] (F : I ⥤ Cat.{vFiber, uFiber}) (n : I)
variable {A : Type uCoeff} [Category.{vCoeff} A] (P : F.obj n ⥤ A) (X : Grothendieck F)

/-- The identity-fiber comma object attached to a base arrow. -/
def indexObj (b : X.base ⟶ n) : StructuredArrow X (Grothendieck.ι F n) :=
  StructuredArrow.mk (Grothendieck.toTransport X b)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Every comma arrow factors through the identity-fiber object in its component. -/
def indexMap (c : StructuredArrow X (Grothendieck.ι F n)) :
    indexObj F n X c.hom.base ⟶ c :=
  StructuredArrow.homMk c.hom.fiber (by
    apply Grothendieck.ext _ _ (by simp [indexObj, Grothendieck.ι])
    simp [indexObj, Grothendieck.ι, Grothendieck.toTransport, Grothendieck.transport])

variable [HasProducts.{vIndex} A]

/-- The family over the base arrows. -/
def family (b : X.base ⟶ n) : A := P.obj ((F.map b).toFunctor.obj X.fiber)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The product cone computes the right Kan value at a Grothendieck object. -/
def cone : Cone (StructuredArrow.proj X (Grothendieck.ι F n) ⋙ P) where
  pt := ∏ᶜ family F n P X
  π.app c := Pi.π (family F n P X) c.hom.base ≫ P.map c.hom.fiber
  π.naturality c d f := by
    have h := StructuredArrow.w f
    have hb := congrArg Grothendieck.Hom.base h
    have hf := Grothendieck.congr h
    dsimp [Grothendieck.ι, Grothendieck.comp] at hb hf
    simp only [Category.comp_id] at hb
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
    simp only [← P.map_comp, Category.assoc, hf', Category.id_comp]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Cone maps are the product lifts of the identity-fiber coordinates. -/
def isLimit : IsLimit (cone F n P X) where
  lift s := Pi.lift fun b => s.π.app (indexObj F n X b)
  fac s c := by
    have h := s.w (indexMap F n X c)
    change s.π.app (indexObj F n X c.hom.base) ≫ P.map c.hom.fiber = s.π.app c at h
    simpa [cone, Category.assoc] using h
  uniq s m h := by
    apply Pi.hom_ext
    intro b
    have hm := h (indexObj F n X b)
    change m ≫ (Pi.π (family F n P X) b ≫ P.map (𝟙 _)) =
      s.π.app (indexObj F n X b) at hm
    erw [P.map_id, Category.comp_id] at hm
    exact hm.trans (Pi.lift_π (f := family F n P X)
      (fun b => s.π.app (indexObj F n X b)) b).symm

/-- Fiber inclusions admit pointwise right Kan extension in categories with products. -/
instance hasPointwiseRight : (Grothendieck.ι F n).HasPointwiseRightKanExtension P :=
  fun X => ⟨cone F n P X, isLimit F n P X⟩

end CategoryTheory.Grothendieck.FiberKan

namespace CategoryTheory.Grothendieck

variable {I : Type uIndex} [Category.{vIndex} I] (F : I ⥤ Cat.{vFiber, uFiber}) (n : I)
variable {A : Type uCoeff} [Category.{vCoeff} A] [HasCoproducts.{vIndex} A]

/-- Opposite fiber inclusions admit pointwise left Kan extensions. -/
instance fiberOp_hasPointwiseLeftKanExtension (P : (F.obj n)ᵒᵖ ⥤ A) :
    (Grothendieck.ι F n).op.HasPointwiseLeftKanExtension P := by
  intro X
  let e := structuredArrowOpEquivalence (Grothendieck.ι F n) X.unop
  let D := StructuredArrow.proj X.unop (Grothendieck.ι F n) ⋙ P.rightOp
  letI : HasLimit D := FiberKan.hasPointwiseRight F n P.rightOp X.unop
  let eD : e.functor ⋙ (CostructuredArrow.proj (Grothendieck.ι F n).op X ⋙ P) ≅ D.leftOp :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro c d f
      change P.map f.unop.right.op ≫ 𝟙 _ = 𝟙 _ ≫ P.map f.unop.right.op
      simp only [Category.comp_id, Category.id_comp])
  letI : HasColimit (e.functor ⋙ (CostructuredArrow.proj (Grothendieck.ι F n).op X ⋙ P)) :=
    hasColimit_of_iso eD
  exact hasColimit_of_equivalence_comp e

end CategoryTheory.Grothendieck

end

universe vA vB vC vDA vDB uA uB uC uDA uDB

namespace CategoryTheory

namespace Functor

namespace RightDerived.Composition

variable {A : Type uA} {B : Type uB} {C : Type uC}
  {DA : Type uDA} {DB : Type uDB}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
  [Category.{vDA} DA] [Category.{vDB} DB]
  {F : A ⥤ B} {G : B ⥤ C} {L : A ⥤ DA} {L' : B ⥤ DB}
  {RF : DA ⥤ DB} {RG : DB ⥤ C} {RGF : DA ⥤ C}

/-- The unit obtained by composing chosen right-derived model data for F and G. -/
def iteratedUnit
    (αF : F ⋙ L' ⟶ L ⋙ RF)
    (αG : G ⟶ L' ⋙ RG) :
    F ⋙ G ⟶ L ⋙ (RF ⋙ RG) :=
  whiskerLeft F αG ≫
    (associator F L' RG).hom ≫
    whiskerRight αF RG ≫
    (associator L RF RG).hom

set_option backward.isDefEq.respectTransparency false in
/-- The component of the iterated right-derived unit is the composite of the two unit
components. -/
@[simp]
theorem iteratedUnit_app
    (αF : F ⋙ L' ⟶ L ⋙ RF)
    (αG : G ⟶ L' ⋙ RG)
    (X : A) :
    (iteratedUnit αF αG).app X =
      αG.app (F.obj X) ≫ RG.map (αF.app X) := by
  simp [iteratedUnit]
  erw [← Category.assoc, Category.comp_id]

/-- The comparison from a chosen right-derived model of F ⋙ G to the composite of chosen
models of F and G. Only the model of F ⋙ G must satisfy the universal property. -/
@[stacks 05T2]
noncomputable def comparisonOfModels
    (S : MorphismProperty A)
    (αF : F ⋙ L' ⟶ L ⋙ RF)
    (αG : G ⟶ L' ⋙ RG)
    (αGF : F ⋙ G ⟶ L ⋙ RGF)
    [L.IsLocalization S]
    [RGF.IsRightDerivedFunctor αGF S] :
    RGF ⟶ RF ⋙ RG :=
  RGF.rightDerivedDesc αGF S (RF ⋙ RG) (iteratedUnit αF αG)

/-- The right-derived model comparison factors the composite unit through the iterated unit. -/
@[reassoc (attr := simp)]
theorem comparisonOfModels_fac
    (S : MorphismProperty A)
    (αF : F ⋙ L' ⟶ L ⋙ RF)
    (αG : G ⟶ L' ⋙ RG)
    (αGF : F ⋙ G ⟶ L ⋙ RGF)
    [L.IsLocalization S]
    [RGF.IsRightDerivedFunctor αGF S] :
    αGF ≫ whiskerLeft L (comparisonOfModels S αF αG αGF) =
      iteratedUnit αF αG := by
  exact RGF.rightDerived_fac αGF S (RF ⋙ RG) (iteratedUnit αF αG)

/-- The componentwise factorization equation for the right-derived model comparison. -/
theorem comparisonOfModels_fac_app
    (S : MorphismProperty A)
    (αF : F ⋙ L' ⟶ L ⋙ RF)
    (αG : G ⟶ L' ⋙ RG)
    (αGF : F ⋙ G ⟶ L ⋙ RGF)
    [L.IsLocalization S]
    [RGF.IsRightDerivedFunctor αGF S]
    (X : A) :
    αGF.app X ≫ (comparisonOfModels S αF αG αGF).app (L.obj X) =
      (iteratedUnit αF αG).app X := by
  exact RGF.rightDerived_fac_app αGF S (RF ⋙ RG) (iteratedUnit αF αG) X

set_option backward.isDefEq.respectTransparency false in
/-- At an object represented by the localization functor, invertibility of the comparison is
equivalent to invertibility of the iterated unit when the direct unit is invertible. -/
theorem comparisonOfModels_app_isIso_iff
    (S : MorphismProperty A)
    (αF : F ⋙ L' ⟶ L ⋙ RF)
    (αG : G ⟶ L' ⋙ RG)
    (αGF : F ⋙ G ⟶ L ⋙ RGF)
    [L.IsLocalization S]
    [RGF.IsRightDerivedFunctor αGF S]
    (X : A)
    [IsIso (αGF.app X)] :
    IsIso ((comparisonOfModels S αF αG αGF).app (L.obj X)) ↔
      IsIso ((iteratedUnit αF αG).app X) := by
  rw [← comparisonOfModels_fac_app S αF αG αGF X]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Invertible component units make the right-derived model comparison invertible at the
corresponding localized object. -/
instance comparisonOfModels_app_isIso
    (S : MorphismProperty A)
    (αF : F ⋙ L' ⟶ L ⋙ RF)
    (αG : G ⟶ L' ⋙ RG)
    (αGF : F ⋙ G ⟶ L ⋙ RGF)
    [L.IsLocalization S]
    [RGF.IsRightDerivedFunctor αGF S]
    (X : A)
    [IsIso (αF.app X)]
    [IsIso (αG.app (F.obj X))]
    [IsIso (αGF.app X)] :
    IsIso ((comparisonOfModels S αF αG αGF).app (L.obj X)) := by
  rw [comparisonOfModels_app_isIso_iff S αF αG αGF X, iteratedUnit_app]
  infer_instance

end RightDerived.Composition

end Functor

end CategoryTheory

namespace CategoryTheory.Functor.RightDerived.Composition

open CategoryTheory.Limits

universe u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃

/-- Change the presentation of a localization without changing the derived model. -/
theorem isRightDerivedFunctor_of_iso_localization
    {A : Type u₀} {D : Type u₂} {H : Type u₃}
    [Category.{v₀} A] [Category.{v₂} D] [Category.{v₃} H]
    {L L' : A ⥤ D} (W : MorphismProperty A)
    [L.IsLocalization W] [L'.IsLocalization W]
    (e : L ≅ L') (F : A ⥤ H) (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α W] :
    RF.IsRightDerivedFunctor (α ≫ whiskerRight e.hom RF) W := by
  letI := Functor.IsRightDerivedFunctor.isLeftKanExtension RF α W
  let Ψ := leftExtensionEquivalenceOfIso₁ e F
  have h := (IsInitial.isInitialIffObj Ψ.functor (LeftExtension.mk RF α)).toFun
    (isUniversalOfIsLeftKanExtension RF α)
  exact ⟨⟨⟨h⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing both the source and the localization by a localization preserves the
right-derived universal property. The extension maps descend along the first localization. -/
theorem isRightDerivedFunctor_precomp
    {A : Type u₀} {B : Type u₁} {D : Type u₂} {H : Type u₃}
    [Category.{v₀} A] [Category.{v₁} B] [Category.{v₂} D] [Category.{v₃} H]
    (q : A ⥤ B) (V : MorphismProperty A) [q.IsLocalization V]
    (L : B ⥤ D) (W : MorphismProperty B) [L.IsLocalization W]
    (U : MorphismProperty A) [(q ⋙ L).IsLocalization U]
    (F : B ⥤ H) (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α W] :
    RF.IsRightDerivedFunctor
      (whiskerLeft q α ≫ (associator q L RF).inv) U := by
  let β (E : LeftExtension (q ⋙ L) (q ⋙ F)) : F ⟶ L ⋙ E.right :=
    Localization.liftNatTrans q V (q ⋙ F) (q ⋙ (L ⋙ E.right)) F (L ⋙ E.right)
      (E.hom ≫ (associator q L E.right).hom)
  let desc (E : LeftExtension (q ⋙ L) (q ⋙ F)) : RF ⟶ E.right :=
    RF.rightDerivedDesc α W E.right (β E)
  have fac (E : LeftExtension (q ⋙ L) (q ⋙ F)) :
      (whiskerLeft q α ≫ (associator q L RF).inv) ≫
        whiskerLeft (q ⋙ L) (desc E) = E.hom := by
    ext X
    have h := RF.rightDerived_fac_app α W E.right (β E) (q.obj X)
    simp only [β, Localization.liftNatTrans_app, Localization.Lifting.iso,
      NatTrans.comp_app, associator_hom_app] at h
    change α.app (q.obj X) ≫ (desc E).app (L.obj (q.obj X)) =
      𝟙 _ ≫ (E.hom.app X ≫ 𝟙 _) ≫ 𝟙 _ at h
    change (α.app (q.obj X) ≫ 𝟙 _) ≫ (desc E).app (L.obj (q.obj X)) = E.hom.app X
    simpa only [Category.comp_id, Category.id_comp] using h
  refine ⟨⟨⟨IsInitial.ofUniqueHom
    (fun E ↦ StructuredArrow.homMk (desc E) (fac E)) ?_⟩⟩⟩
  intro E m
  apply StructuredArrow.hom_ext
  apply RF.rightDerived_ext α W E.right
  apply Localization.natTrans_ext q V
  intro X
  have hm := NatTrans.congr_app (StructuredArrow.w m) X
  have hd := NatTrans.congr_app (fac E) X
  change (α.app (q.obj X) ≫ 𝟙 _) ≫ m.right.app (L.obj (q.obj X)) = E.hom.app X at hm
  change (α.app (q.obj X) ≫ 𝟙 _) ≫ (desc E).app (L.obj (q.obj X)) = E.hom.app X at hd
  change α.app (q.obj X) ≫ m.right.app (L.obj (q.obj X)) =
    α.app (q.obj X) ≫ (desc E).app (L.obj (q.obj X))
  simpa only [Category.comp_id] using hm.trans hd.symm


end CategoryTheory.Functor.RightDerived.Composition

/-! The square helper uses independent universes for the four source/target categories. -/

namespace CategoryTheory

namespace Functor.RightDerived.Composition

universe uA' uB' uC' uD' uLA' uLB' uLC' uLD'
  vA' vB' vC' vD' vLA' vLB' vLC' vLD'

variable {A : Type uA'} {B : Type uB'} {C : Type uC'} {D : Type uD'}
  {LAObj : Type uLA'} {LBObj : Type uLB'} {LCObj : Type uLC'} {LDObj : Type uLD'}
  [Category.{vA'} A] [Category.{vB'} B] [Category.{vC'} C] [Category.{vD'} D]
  [Category.{vLA'} LAObj] [Category.{vLB'} LBObj]
  [Category.{vLC'} LCObj] [Category.{vLD'} LDObj]
  {P : A ⥤ B} {UC : B ⥤ C} {UD : A ⥤ D} {Q : D ⥤ C}
  {L_A : A ⥤ LAObj} {L_B : B ⥤ LBObj} {L_C : C ⥤ LCObj} {L_D : D ⥤ LDObj}
  {RP : LAObj ⥤ LBObj} {RUC : LBObj ⥤ LCObj}
  {RUD : LAObj ⥤ LDObj} {RQ : LDObj ⥤ LCObj}

/- An underived square isomorphism can be transported through the two right-derived units and
the derived model of the composite.  The composite model is the only one that needs a universal
property, so intermediate derived functors remain freely reusable. -/

/-- The right-derived comparison induced by an underived square isomorphism. -/
@[stacks 05T2 "right-derived square from an underived isomorphism"]
noncomputable def squareOfIso
    (S : MorphismProperty A)
    (e : P ⋙ UC ≅ UD ⋙ Q)
    (αP : P ⋙ L_B ⟶ L_A ⋙ RP)
    (αUC : UC ⋙ L_C ⟶ L_B ⋙ RUC)
    (αUD : UD ⋙ L_D ⟶ L_A ⋙ RUD)
    (αQ : Q ⋙ L_C ⟶ L_D ⋙ RQ)
    [L_A.IsLocalization S]
    [hαGF : (RP ⋙ RUC).IsRightDerivedFunctor
      ((associator UD Q L_C).inv ≫ Functor.whiskerRight e.inv L_C ≫
        (associator P UC L_C).hom ≫
        iteratedUnit (F := P) (G := UC ⋙ L_C) (L := L_A) (L' := L_B)
          (RF := RP) (RG := RUC) αP αUC) S] :
    RP ⋙ RUC ⟶ RUD ⋙ RQ :=
  comparisonOfModels (F := UD) (G := Q ⋙ L_C) (L := L_A) (L' := L_D)
    (RF := RUD) (RG := RQ) (RGF := RP ⋙ RUC) S αUD αQ
    ((associator UD Q L_C).inv ≫ Functor.whiskerRight e.inv L_C ≫
      (associator P UC L_C).hom ≫
      iteratedUnit (F := P) (G := UC ⋙ L_C) (L := L_A) (L' := L_B)
        (RF := RP) (RG := RUC) αP αUC)

end Functor.RightDerived.Composition

end CategoryTheory
