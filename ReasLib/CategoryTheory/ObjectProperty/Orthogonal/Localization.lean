module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.Local.Preadditive
public import ReasLib.CategoryTheory.MorphismProperty.Localization.LeftFractionColimit.Comparison

/-!
# Orthogonal Objects and Triangulated Localization

For a triangulated object property `P`, its right orthogonal consists exactly of the objects local
with respect to `P.trW`; its left orthogonal is the corresponding colocal class.  This file turns
those characterizations into directly usable Hom equivalences and canonical extension/lifting
operations.
-/

@[expose] public section

universe v u vD uD

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {P : ObjectProperty C} [P.IsTriangulated]

namespace rightOrthogonal

/-- A right-orthogonal object is local with respect to the morphisms whose cone belongs to `P`. -/
theorem isLocal (Z : C) (hZ : P.rightOrthogonal Z) : P.trW.isLocal Z := by
  simpa only [isLocal_trW] using hZ

/-- Precomposition by a morphism whose cone belongs to `P`, with a right-orthogonal target, as a
Hom equivalence. -/
@[simps! apply]
noncomputable def homEquiv {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) : (Y ⟶ Z) ≃ (X ⟶ Z) :=
  MorphismProperty.isLocal.homEquiv hf Z
    (Eq.mpr (congrArg (fun Q : ObjectProperty C ↦ Q Z) (isLocal_trW P)) hZ)

/-- Precomposition by a morphism whose cone belongs to `P`, with a right-orthogonal target, as an
additive Hom equivalence. -/
@[stacks 0A8E "additive Hom equivalence for a right-orthogonal object"]
noncomputable def homAddEquiv {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) : (Y ⟶ Z) ≃+ (X ⟶ Z) :=
  MorphismProperty.isLocal.homAddEquiv hf Z
    (Eq.mpr (congrArg (fun Q : ObjectProperty C ↦ Q Z) (isLocal_trW P)) hZ)

/-- The additive right-orthogonal Hom equivalence has the same forward map as `homEquiv`. -/
@[simp]
theorem homAddEquiv_apply {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (g : Y ⟶ Z) :
    homAddEquiv hf hZ g = homEquiv hf hZ g := rfl

/-- Extend a morphism into a right-orthogonal object across a morphism whose cone belongs to
`P`. -/
noncomputable def extension {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (g : X ⟶ Z) : Y ⟶ Z :=
  (homEquiv hf hZ).symm g

/-- The inverse additive right-orthogonal Hom equivalence is the canonical extension. -/
@[simp]
theorem homAddEquiv_symm_apply {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (g : X ⟶ Z) :
    (homAddEquiv hf hZ).symm g = extension hf hZ g := rfl

/-- The canonical right-orthogonal extension restricts to the original morphism. -/
@[reassoc]
theorem extension_fac {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (g : X ⟶ Z) :
    f ≫ extension hf hZ g = g := by
  exact (homEquiv hf hZ).apply_symm_apply g

/-- A morphism with the defining restriction property is the canonical right-orthogonal
extension. -/
theorem extension_unique {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (g : X ⟶ Z) {h : Y ⟶ Z} (hh : f ≫ h = g) :
    h = extension hf hZ g := by
  exact (homEquiv hf hZ).apply_eq_iff_eq_symm_apply.mp hh

/-- Right-orthogonal extension is natural under postcomposition between right-orthogonal
targets. -/
theorem extension_comp {X Y Z Z' : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (hZ' : P.rightOrthogonal Z')
    (g : X ⟶ Z) (k : Z ⟶ Z') :
    extension hf hZ' (g ≫ k) = extension hf hZ g ≫ k := by
  symm
  apply extension_unique hf hZ' (g ≫ k)
  rw [← Category.assoc, extension_fac]

/-- The canonical right-orthogonal extension of zero is zero. -/
@[simp]
theorem extension_zero {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) :
    extension hf hZ (0 : X ⟶ Z) = 0 := by
  symm
  apply extension_unique hf hZ 0
  simp only [comp_zero]

/-- Canonical right-orthogonal extension commutes with addition. -/
@[simp]
theorem extension_add {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (g k : X ⟶ Z) :
    extension hf hZ (g + k) = extension hf hZ g + extension hf hZ k := by
  symm
  apply extension_unique hf hZ (g + k)
  simp only [Preadditive.comp_add, extension_fac]

/-- Canonical right-orthogonal extension commutes with negation. -/
@[simp]
theorem extension_neg {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (g : X ⟶ Z) :
    extension hf hZ (-g) = -extension hf hZ g := by
  symm
  apply extension_unique hf hZ (-g)
  simp only [Preadditive.comp_neg, extension_fac]

/-- Canonical right-orthogonal extension commutes with subtraction. -/
@[simp]
theorem extension_sub {X Y Z : C} {f : X ⟶ Y} (hf : P.trW f)
    (hZ : P.rightOrthogonal Z) (g k : X ⟶ Z) :
    extension hf hZ (g - k) = extension hf hZ g - extension hf hZ k := by
  symm
  apply extension_unique hf hZ (g - k)
  simp only [Preadditive.comp_sub, extension_fac]

end rightOrthogonal

namespace leftOrthogonal

/-- A left-orthogonal object is colocal with respect to the morphisms whose cone belongs to
`P`. -/
theorem isColocal (X : C) (hX : P.leftOrthogonal X) : P.trW.isColocal X := by
  simpa only [isColocal_trW] using hX

/-- Postcomposition by a morphism whose cone belongs to `P`, with a left-orthogonal source, as a
Hom equivalence. -/
@[simps! apply]
noncomputable def homEquiv {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) : (X ⟶ Y) ≃ (X ⟶ Z) :=
  MorphismProperty.isColocal.homEquiv hg X
    (Eq.mpr (congrArg (fun Q : ObjectProperty C ↦ Q X) (isColocal_trW P)) hX)

/-- Postcomposition by a morphism whose cone belongs to `P`, with a left-orthogonal source, as an
additive Hom equivalence. -/
@[stacks 0A8E "additive Hom equivalence for a left-orthogonal object"]
noncomputable def homAddEquiv {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) : (X ⟶ Y) ≃+ (X ⟶ Z) :=
  MorphismProperty.isColocal.homAddEquiv hg X
    (Eq.mpr (congrArg (fun Q : ObjectProperty C ↦ Q X) (isColocal_trW P)) hX)

/-- The additive left-orthogonal Hom equivalence has the same forward map as `homEquiv`. -/
@[simp]
theorem homAddEquiv_apply {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) (f : X ⟶ Y) :
    homAddEquiv hg hX f = homEquiv hg hX f := rfl

/-- Lift a morphism from a left-orthogonal object through a morphism whose cone belongs to
`P`. -/
noncomputable def lift {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) (f : X ⟶ Z) : X ⟶ Y :=
  (homEquiv hg hX).symm f

/-- The inverse additive left-orthogonal Hom equivalence is the canonical lift. -/
@[simp]
theorem homAddEquiv_symm_apply {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) (f : X ⟶ Z) :
    (homAddEquiv hg hX).symm f = lift hg hX f := rfl

/-- The canonical left-orthogonal lift composes to the original morphism. -/
@[reassoc]
theorem lift_fac {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) (f : X ⟶ Z) :
    lift hg hX f ≫ g = f := by
  exact (homEquiv hg hX).apply_symm_apply f

/-- A morphism with the defining factorization property is the canonical left-orthogonal lift. -/
theorem lift_unique {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) (f : X ⟶ Z) {h : X ⟶ Y} (hh : h ≫ g = f) :
    h = lift hg hX f := by
  exact (homEquiv hg hX).apply_eq_iff_eq_symm_apply.mp hh

/-- Left-orthogonal lifting is natural under precomposition between left-orthogonal sources. -/
theorem comp_lift {X' X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX' : P.leftOrthogonal X') (hX : P.leftOrthogonal X)
    (k : X' ⟶ X) (f : X ⟶ Z) :
    lift hg hX' (k ≫ f) = k ≫ lift hg hX f := by
  symm
  apply lift_unique hg hX' (k ≫ f)
  rw [Category.assoc, lift_fac]

/-- The canonical left-orthogonal lift of zero is zero. -/
@[simp]
theorem lift_zero {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) :
    lift hg hX (0 : X ⟶ Z) = 0 := by
  symm
  apply lift_unique hg hX 0
  simp only [zero_comp]

/-- Canonical left-orthogonal lifting commutes with addition. -/
@[simp]
theorem lift_add {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) (f k : X ⟶ Z) :
    lift hg hX (f + k) = lift hg hX f + lift hg hX k := by
  symm
  apply lift_unique hg hX (f + k)
  simp only [Preadditive.add_comp, lift_fac]

/-- Canonical left-orthogonal lifting commutes with negation. -/
@[simp]
theorem lift_neg {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) (f : X ⟶ Z) :
    lift hg hX (-f) = -lift hg hX f := by
  symm
  apply lift_unique hg hX (-f)
  simp only [Preadditive.neg_comp, lift_fac]

/-- Canonical left-orthogonal lifting commutes with subtraction. -/
@[simp]
theorem lift_sub {X Y Z : C} {g : Y ⟶ Z} (hg : P.trW g)
    (hX : P.leftOrthogonal X) (f k : X ⟶ Z) :
    lift hg hX (f - k) = lift hg hX f - lift hg hX k := by
  symm
  apply lift_unique hg hX (f - k)
  simp only [Preadditive.sub_comp, lift_fac]

section Localization

set_option backward.isDefEq.respectTransparency false

open MorphismProperty.LeftFraction.Localization

variable {D : Type uD} [Category.{vD} D] (L : C ⥤ D)
  [L.IsLocalization P.trW] [P.trW.HasLeftCalculusOfFractions]

/-- A localized numerator out of a left-orthogonal object is lifted through its
actual denominator. -/
noncomputable def localizationHomInv.cocone (X Y : C) (hX : P.leftOrthogonal X) :
    (homDiagram P.trW X Y).CoconeTypes where
  pt := X ⟶ Y
  ι s φ := lift s.prop hX φ.down
  ι_naturality := by
    intro s s' a
    funext φ
    change lift s'.prop hX (φ.down ≫ a.right) = lift s.prop hX φ.down
    symm
    apply lift_unique s'.prop hX
    calc
      lift s.prop hX φ.down ≫ s'.hom =
          lift s.prop hX φ.down ≫ (s.hom ≫ a.right) :=
        congrArg (fun k => lift s.prop hX φ.down ≫ k) (MorphismProperty.Under.w a).symm
      _ = (lift s.prop hX φ.down ≫ s.hom) ≫ a.right := (Category.assoc _ _ _).symm
      _ = φ.down ≫ a.right := congrArg (fun k => k ≫ a.right) (lift_fac s.prop hX φ.down)

/-- Explicit inversion of localization on Hom out of a left-orthogonal source:
represent a morphism by a fraction and lift its numerator through its denominator.
No inverse function is chosen from a bijectivity assertion. -/
noncomputable def localizationHomInv {X Y : C} (hX : P.leftOrthogonal X)
    (g : L.obj X ⟶ L.obj Y) : X ⟶ Y :=
  (homDiagram P.trW X Y).descColimitType (localizationHomInv.cocone X Y hX)
    ((homColimit.typeEquivTo L P.trW X Y).symm g)

/-- On a fraction, the inverse of localization is the orthogonal lift of its
numerator through the specified denominator. -/
@[simp]
theorem localizationHomInv_fraction {X Y : C} (hX : P.leftOrthogonal X)
    (s : MorphismProperty.Under P.trW ⊤ Y) (φ : (homDiagram P.trW X Y).obj s) :
    localizationHomInv L hX
      ((fraction P.trW X Y s φ).map L (CategoryTheory.Localization.inverts L P.trW)) =
      lift s.prop hX φ.down := by
  rw [localizationHomInv, ← homColimit.typeEquivTo.apply_ιColimitType L P.trW X Y s φ,
    Equiv.symm_apply_apply]
  rfl

/-- Localizing the orthogonal lift recovers the localized morphism. -/
@[simp]
theorem map_localizationHomInv {X Y : C} (hX : P.leftOrthogonal X)
    (g : L.obj X ⟶ L.obj Y) : L.map (localizationHomInv L hX g) = g := by
  obtain ⟨s, φ, h⟩ := (homDiagram P.trW X Y).ιColimitType_jointly_surjective
    ((homColimit.typeEquivTo L P.trW X Y).symm g)
  have hg : (fraction P.trW X Y s φ).map L
      (CategoryTheory.Localization.inverts L P.trW) = g := by
    rw [← homColimit.typeEquivTo.apply_ιColimitType L P.trW X Y s φ, h,
      Equiv.apply_symm_apply]
  rw [← hg, localizationHomInv_fraction]
  letI := CategoryTheory.Localization.inverts L P.trW s.hom s.prop
  apply (cancel_mono (L.map s.hom)).mp
  rw [← L.map_comp, lift_fac]
  simpa only [fraction, eqToHom_refl, Category.id_comp] using
    ((fraction P.trW X Y s φ).map_comp_map_s L
      (CategoryTheory.Localization.inverts L P.trW)).symm

/-- The inverse of localization recovers an ordinary morphism. -/
@[simp]
theorem localizationHomInv_map {X Y : C} (hX : P.leftOrthogonal X) (g : X ⟶ Y) :
    localizationHomInv L hX (L.map g) = g := by
  let s : MorphismProperty.Under P.trW ⊤ Y :=
    MorphismProperty.Under.mk ⊤ (𝟙 Y) (P.trW.id_mem Y)
  have hg : (fraction P.trW X Y s (ULift.up g)).map L
      (CategoryTheory.Localization.inverts L P.trW) = L.map g := by
    change (MorphismProperty.LeftFraction.ofHom P.trW (𝟙 X ≫ g)).map L
      (CategoryTheory.Localization.inverts L P.trW) = L.map g
    rw [MorphismProperty.LeftFraction.map_ofHom, Category.id_comp]
  rw [← hg, localizationHomInv_fraction]
  symm
  apply lift_unique s.prop hX
  exact Category.comp_id g

/-- Localization is fully faithful on Hom with a left-orthogonal source, even
when the target is arbitrary. Both maps are the concrete localization/lifting maps. -/
noncomputable def localizationHomEquiv {X Y : C} (hX : P.leftOrthogonal X) :
    (X ⟶ Y) ≃ (L.obj X ⟶ L.obj Y) where
  toFun := L.map
  invFun := localizationHomInv L hX
  left_inv := localizationHomInv_map L hX
  right_inv := map_localizationHomInv L hX

@[simp]
theorem localizationHomEquiv_apply {X Y : C} (hX : P.leftOrthogonal X) (g : X ⟶ Y) :
    localizationHomEquiv L hX g = L.map g := rfl

@[simp]
theorem localizationHomEquiv_symm_apply {X Y : C} (hX : P.leftOrthogonal X)
    (g : L.obj X ⟶ L.obj Y) :
    (localizationHomEquiv L hX).symm g = localizationHomInv L hX g := rfl

/-- The localized Hom correspondence is contravariantly natural in its
left-orthogonal source. -/
theorem localizationHomEquiv_naturality_left {X' X Y : C}
    (hX' : P.leftOrthogonal X') (hX : P.leftOrthogonal X)
    (a : X' ⟶ X) (g : X ⟶ Y) :
    localizationHomEquiv L hX' (a ≫ g) = L.map a ≫ localizationHomEquiv L hX g :=
  L.map_comp a g

/-- The localized Hom correspondence is covariantly natural in its target. -/
theorem localizationHomEquiv_naturality_right {X Y Y' : C}
    (hX : P.leftOrthogonal X) (g : X ⟶ Y) (b : Y ⟶ Y') :
    localizationHomEquiv L hX (g ≫ b) = localizationHomEquiv L hX g ≫ L.map b :=
  L.map_comp g b

/-- Inverse naturality in the left-orthogonal source. -/
theorem localizationHomInv_naturality_left {X' X Y : C}
    (hX' : P.leftOrthogonal X') (hX : P.leftOrthogonal X)
    (a : X' ⟶ X) (g : L.obj X ⟶ L.obj Y) :
    localizationHomInv L hX' (L.map a ≫ g) = a ≫ localizationHomInv L hX g := by
  apply (localizationHomEquiv L hX').injective
  simp only [localizationHomEquiv_apply, map_localizationHomInv, L.map_comp]

/-- Inverse naturality in the arbitrary target. -/
theorem localizationHomInv_naturality_right {X Y Y' : C}
    (hX : P.leftOrthogonal X) (g : L.obj X ⟶ L.obj Y) (b : Y ⟶ Y') :
    localizationHomInv L hX (g ≫ L.map b) = localizationHomInv L hX g ≫ b := by
  apply (localizationHomEquiv L hX).injective
  simp only [localizationHomEquiv_apply, map_localizationHomInv, L.map_comp]

end Localization

end leftOrthogonal

end CategoryTheory.ObjectProperty


