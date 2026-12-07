module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module.DifferentialGraded

/-!
# The underlying cochain homotopy functor

This leaf compares the homotopy category of differential graded module sheaves with the
ordinary homotopy category of their underlying cochain complexes.  It is independent of
homology and of any triangulated structure.
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open DifferentialGradedCategory
open scoped DifferentialGradedCategory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe u v u' v'

namespace SheafOfModules.RingedSite.DifferentialGradedModule

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}

-- Local declaration justification (parser conflict): this alias only shortens the canonical
-- module-sheaf category and avoids another public notation beside `Mod(𝒜, d)`.
local notation "ModO" => ringedSiteModuleCategory J 𝒪

namespace Homotopy

set_option backward.isDefEq.respectTransparency false in
/-- A DG-module homotopy forgets to an ordinary homotopy between the underlying cochain
maps. -/
theorem underlying_homotopy
    {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} {f g : CompHom L M}
    (h : Homotopic L M f g) :
    Nonempty
      (_root_.Homotopy
        (compHomToHom f).toCochainMap
        (compHomToHom g).toCochainMap) := by
  classical
  obtain ⟨s, hs⟩ := h
  let t : ∀ i j, L.toComplex.X i ⟶ M.toComplex.X j := fun i j ↦
    if hij : i + (-1) = j then
      s.hom i ≫ eqToHom (congrArg M.toComplex.X hij)
    else 0
  refine ⟨{ hom := t, zero := ?_, comm := ?_ }⟩
  · intro i j hij
    dsimp [t]
    split_ifs with h
    · exact (hij (by change j + 1 = i; omega)).elim
    · rfl
  · intro i
    have hs' := congrArg (fun q : GradedHom 𝒜 L M 0 ↦
      q.hom i ≫ eqToHom (congrArg M.toComplex.X (add_zero i))) hs
    change (f.val.hom i - g.val.hom i) ≫ _ =
      (gradedHomDifferential (-1) s).hom i ≫ _ at hs'
    simp only [gradedHomDifferential_apply,
      Preadditive.sub_comp,
      Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def,
      Units.val_neg, Units.val_one, neg_smul, one_zsmul, sub_neg_eq_add] at hs'
    rw [_root_.dNext_eq _ (show (up ℤ).Rel i (i + 1) from rfl),
      _root_.prevD_eq _ (show (up ℤ).Rel (i + (-1)) i by change i + -1 + 1 = i; omega)]
    dsimp only [t]
    simp only [show i + 1 + (-1) = i by omega, dif_pos, eqToHom_refl,
      Category.comp_id]
    rw [compHomToHom_f, compHomToHom_f]
    apply sub_eq_iff_eq_add.mp
    simp only [Preadditive.add_comp, Category.assoc, eqToHom_trans] at hs'
    rw [M.toComplex.d_comp_eqToHom
      (show (up ℤ).Rel (i + (-1)) i by change i + -1 + 1 = i; omega)
      (show (up ℤ).Rel (i + (-1)) (i + (-1) + 1) from rfl)] at hs'
    simpa only [Category.assoc, add_comm] using hs'

/-- Homotopic closed DG-module maps induce the same morphism between their underlying
cochain complexes in the ordinary homotopy category. -/
theorem forget_map_sound
    {𝒜 : DGA(𝒪)} {L M : Mod(𝒜, d)} {f g : CompHom L M}
    (h : Homotopic L M f g) :
    (HomotopyCategory.quotient ModO (up ℤ)).map
        (compHomToHom f).toCochainMap =
      (HomotopyCategory.quotient ModO (up ℤ)).map
        (compHomToHom g).toCochainMap := by
  obtain ⟨h⟩ := underlying_homotopy h
  exact HomotopyCategory.eq_of_homotopy _ _ h

/-- Forget the DG-algebra action on the homotopy category and retain the underlying cochain
complex up to ordinary cochain homotopy. -/
def forget (𝒜 : DGA(𝒪)) :
    K ℤ Mod(𝒜, d) ⥤
      HomotopyCategory
        (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) (up ℤ) where
  obj X :=
    (HomotopyCategory.quotient
      (ringedSiteModuleCategory.{u, v, max u v, max u v} J 𝒪) (up ℤ)).obj
      X.obj.toComplex
  map {X Y} f :=
    _root_.Quotient.lift
      (fun g : CompHom X.obj Y.obj ↦
        (HomotopyCategory.quotient ModO (up ℤ)).map
          (compHomToHom g).toCochainMap)
      (fun _ _ h ↦ forget_map_sound h)
      f
  map_id X := (fromComp 𝒜 ⋙ forgetToComplex 𝒜 ⋙
    HomotopyCategory.quotient ModO (up ℤ)).map_id ⟨X.obj⟩
  map_comp {X Y Z} f g := by
    refine Quotient.inductionOn₂ f g ?_
    intro a b
    exact (fromComp 𝒜 ⋙ forgetToComplex 𝒜 ⋙
      HomotopyCategory.quotient ModO (up ℤ)).map_comp
      (X := (⟨X.obj⟩ : Comp ℤ Mod(𝒜, d)))
      (Y := (⟨Y.obj⟩ : Comp ℤ Mod(𝒜, d)))
      (Z := (⟨Z.obj⟩ : Comp ℤ Mod(𝒜, d))) a b

/-- The underlying homotopy functor sends a DG-module object to its underlying cochain
complex in the ordinary homotopy category. -/
@[simp]
theorem forget_obj (𝒜 : DGA(𝒪)) (X : K ℤ Mod(𝒜, d)) :
    (forget 𝒜).obj X =
      (HomotopyCategory.quotient ModO (up ℤ)).obj X.obj.toComplex := rfl

/-- The underlying homotopy functor maps a represented DG homotopy class by forgetting the
action and taking the ordinary cochain-homotopy class. -/
@[simp]
theorem forget_map_rep
    (𝒜 : DGA(𝒪)) {L M : Mod(𝒜, d)} (f : CompHom L M) :
    (forget 𝒜).map f.toHomotopyClass =
      (HomotopyCategory.quotient ModO (up ℤ)).map
        (compHomToHom f).toCochainMap := rfl

/-- Forgetting from the DG homotopy category to the ordinary cochain homotopy category is
additive. -/
instance forget_additive (𝒜 : DGA(𝒪)) :
    (forget 𝒜).Additive where
  map_add := by
    intro X Y f g
    refine Quotient.inductionOn₂ f g ?_
    intro a b
    change (HomotopyCategory.quotient ModO (up ℤ)).map
        (compHomToHom (a + b)).toCochainMap =
      (HomotopyCategory.quotient ModO (up ℤ)).map (compHomToHom a).toCochainMap +
        (HomotopyCategory.quotient ModO (up ℤ)).map (compHomToHom b).toCochainMap
    rw [← (HomotopyCategory.quotient ModO (up ℤ)).map_add
      (f := (compHomToHom a).toCochainMap) (g := (compHomToHom b).toCochainMap)]
    congr 1
    apply HomologicalComplex.Hom.ext
    funext n
    change (a.val.hom n + b.val.hom n) ≫ _ =
      a.val.hom n ≫ _ + b.val.hom n ≫ _
    simp only [Preadditive.add_comp]

/-- The underlying homotopy functor factors the ordinary forgetful functor through the
closed degree-zero presentation and the DG homotopy quotient. -/
noncomputable def forgetFactors (𝒜 : DGA(𝒪)) :
    toK 𝒜 ⋙ forget 𝒜 ≅
      forgetToComplex 𝒜 ⋙ HomotopyCategory.quotient ModO (up ℤ) where
  hom :=
    { app := fun M ↦ 𝟙 ((HomotopyCategory.quotient ModO (up ℤ)).obj M.toComplex)
      naturality := by
        intro X Y f
        change (HomotopyCategory.quotient ModO (up ℤ)).map
            (compHomToHom (homToCompHom f)).toCochainMap ≫ 𝟙 _ =
          𝟙 _ ≫ (HomotopyCategory.quotient ModO (up ℤ)).map f.toCochainMap
        rw [Category.comp_id, Category.id_comp,
          show compHomToHom (homToCompHom f) = f by
            apply Hom.ext
            apply HomologicalComplex.Hom.ext
            funext n
            dsimp only [compHomToHom, homToCompHom]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]] }
  inv :=
    { app := fun M ↦ 𝟙 ((HomotopyCategory.quotient ModO (up ℤ)).obj M.toComplex)
      naturality := by
        intro X Y f
        change (HomotopyCategory.quotient ModO (up ℤ)).map f.toCochainMap ≫ 𝟙 _ =
          𝟙 _ ≫ (HomotopyCategory.quotient ModO (up ℤ)).map
            (compHomToHom (homToCompHom f)).toCochainMap
        rw [Category.comp_id, Category.id_comp,
          show compHomToHom (homToCompHom f) = f by
            apply Hom.ext
            apply HomologicalComplex.Hom.ext
            funext n
            dsimp only [compHomToHom, homToCompHom]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]] }
  hom_inv_id := by ext X; exact Category.id_comp _
  inv_hom_id := by ext X; exact Category.id_comp _

/-- The forward component of `forgetFactors` is the identity. -/
@[simp]
theorem forgetFactors_hom_app
    (𝒜 : DGA(𝒪)) (M : Mod(𝒜, d)) :
    (forgetFactors 𝒜).hom.app M =
      𝟙 ((HomotopyCategory.quotient ModO (up ℤ)).obj M.toComplex) := rfl

end Homotopy

end

section Lift

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {𝒪 : Sheaf J CommRingCat.{max u v}}
variable {D : Type u'} [Category.{v'} D] {J' : GrothendieckTopology D}
variable [J'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J' AddCommGrpCat.{max u' v'}]
variable [J'.WEqualsLocallyBijective AddCommGrpCat.{max u' v'}]
variable {𝒪' : Sheaf J' CommRingCat.{max u' v'}}
variable {A : DGA(𝒪)} {B : DGA(𝒪')}

namespace Homotopy

/-- The precise relation needed to descend a module functor to DG homotopy classes.
This is a property of a specified functor, with no choice of object or morphism data. -/
def RespectsHomotopy (H : Mod(A, d) ⥤ Mod(B, d)) : Prop :=
  ∀ {X Y : Mod(A, d)} {f g : CompHom X Y}, Homotopic X Y f g →
    (toK B).map (H.map (compHomToHom f)) =
      (toK B).map (H.map (compHomToHom g))

/-- Descend a specified DG-module functor by applying it to closed representatives.
Objects remain the images of the original objects; morphisms use `Quotient.lift`,
so no representative is selected. -/
def lift (H : Mod(A, d) ⥤ Mod(B, d)) (h : RespectsHomotopy H) :
    K ℤ Mod(A, d) ⥤ K ℤ Mod(B, d) where
  obj X := (toK B).obj (H.obj X.obj)
  map {X Y} f := Quotient.lift
    (fun g : CompHom X.obj Y.obj ↦ (toK B).map (H.map (compHomToHom g)))
    (fun _ _ hfg ↦ h hfg) f
  map_id X := (fromComp A ⋙ H ⋙ toK B).map_id ⟨X.obj⟩
  map_comp {X Y Z} f g := by
    refine Quotient.inductionOn₂ f g ?_
    intro a b
    exact (fromComp A ⋙ H ⋙ toK B).map_comp
      (X := (⟨X.obj⟩ : Comp ℤ Mod(A, d)))
      (Y := (⟨Y.obj⟩ : Comp ℤ Mod(A, d)))
      (Z := (⟨Z.obj⟩ : Comp ℤ Mod(A, d))) a b

/-- The descended functor acts on a represented class by the original module functor. -/
@[simp]
theorem lift_map_rep (H : Mod(A, d) ⥤ Mod(B, d)) (h : RespectsHomotopy H)
    {X Y : Mod(A, d)} (f : CompHom X Y) :
    (lift H h).map f.toHomotopyClass =
      (toK B).map (H.map (compHomToHom f)) := rfl

/-- Descent commutes with `toK`; both comparison maps are identities on the actual
image module, rather than an isomorphism supplied by a caller. -/
def liftFactors (H : Mod(A, d) ⥤ Mod(B, d)) (h : RespectsHomotopy H) :
    toK A ⋙ lift H h ≅ H ⋙ toK B :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro X Y f
    change (toK B).map (H.map (compHomToHom (homToCompHom f))) ≫ 𝟙 _ =
      𝟙 _ ≫ (toK B).map (H.map f)
    rw [Category.comp_id, Category.id_comp]
    exact congrArg (fun g ↦ (toK B).map (H.map g)) ((Hom.compEquiv X Y).left_inv f))

end Homotopy

end Lift

end SheafOfModules.RingedSite.DifferentialGradedModule
