module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.MorphismProperty.Localization.RightFraction

/-!
# The right-fraction quotient localization

This module gives the right-oriented quotient model associated to a right calculus of fractions.
Its Hom quotient is directly formed from `RightFractionRel`; composition is implemented through
mathlib's left-fraction quotient for `W.op`, while the public API stays entirely right-oriented.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty.RightFraction

variable {C : Type u} [Category.{v} C]

/-- The category whose objects are those of `C` and whose morphisms are right-fraction classes.

The quotient representation is directly right-oriented. Its composition operation is transported
through mathlib's left-fraction construction on the opposite category. -/
@[nolint unusedArguments]
def Localization (_ : MorphismProperty C) := C

/-- The explicit composite of two right fractions after choosing a common source square.

The compatibility equation says that the numerator of the first fraction and the denominator of
the second fraction agree after the two comparison maps. -/
@[simp]
def comp₀ {W : MorphismProperty C} {X Y Z : C}
    [W.HasRightCalculusOfFractions]
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X') : W.RightFraction X Z :=
  RightFraction.mk (z₃.s ≫ z₁.s) (W.comp_mem _ _ z₃.hs z₁.hs) (z₃.f ≫ z₂.f)

namespace Localization

variable {W : MorphismProperty C} {X Y Z : C}

/-- Morphisms of the right-fraction quotient localization, represented by classes of right
fractions from `X` to `Y`. -/
def Hom (W : MorphismProperty C) (X Y : C) : Type (max u v) :=
  Quot (RightFractionRel : W.RightFraction X Y → W.RightFraction X Y → Prop)

namespace Hom

/-- The right-fraction quotient class represented by a concrete right fraction. -/
def mk (z : W.RightFraction X Y) : Localization.Hom W X Y :=
  Quot.mk _ z

/-- Every morphism of the right-fraction quotient has a right-fraction representative. -/
theorem mk_surjective (f : Localization.Hom W X Y) :
    ∃ z : W.RightFraction X Y, f = mk z := by
  obtain ⟨z⟩ := f
  exact ⟨z, rfl⟩

/-- Two right-fraction representatives define the same quotient morphism exactly when they are
related by the standard right-fraction relation. -/
theorem mk_eq_iff [W.HasRightCalculusOfFractions] (z₁ z₂ : W.RightFraction X Y) :
    mk z₁ = mk z₂ ↔ RightFractionRel z₁ z₂ :=
  @Equivalence.quot_mk_eq_iff _ _ (equivalenceRightFractionRel X Y) _ _

/-- Opposing representatives identifies right-fraction classes with left-fraction classes. -/
def opEquiv : Localization.Hom W X Y ≃
    LeftFraction.Localization.Hom W.op (Opposite.op Y) (Opposite.op X) where
  toFun := Quot.map (fun z ↦ z.op) (fun _ _ h ↦ h.op)
  invFun := Quot.map (fun z ↦ z.unop) (fun _ _ h ↦ h.unop)
  left_inv f := by
    induction f using Quot.inductionOn with
    | h z => rfl
  right_inv f := by
    induction f using Quot.inductionOn with
    | h z => rfl

/-- Composition of right-fraction quotient morphisms.

The arguments occur in categorical order: `z₁ : X ⟶ Y` is followed by `z₂ : Y ⟶ Z`.
The implementation reverses their order only internally when using the left-fraction quotient of
`W.op`. -/
@[stacks 04VH "composition on equivalence classes of right fractions"]
noncomputable def comp [W.HasRightCalculusOfFractions]
    (z₁ : Localization.Hom W X Y) (z₂ : Localization.Hom W Y Z) :
    Localization.Hom W X Z :=
  Quot.map
    (fun f : W.op.LeftFraction (Opposite.op Z) (Opposite.op X) ↦ f.unop)
    (fun _ _ h ↦ h.unop)
    (LeftFraction.Localization.Hom.comp
      (Quot.map (fun f : W.RightFraction Y Z ↦ f.op) (fun _ _ h ↦ h.op) z₂)
      (Quot.map (fun f : W.RightFraction X Y ↦ f.op) (fun _ _ h ↦ h.op) z₁))

end Hom

/-- The quotient class of the composite of two explicit right fractions.

The auxiliary right fraction is the canonical right-fraction replacement of the left fraction
with numerator `z₁.f` and denominator `z₂.s`. Consumers should use `comp_eq` when they have a
more convenient explicit common-source square. -/
noncomputable def _root_.CategoryTheory.MorphismProperty.RightFraction.comp
    [W.HasRightCalculusOfFractions]
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z) :
    RightFraction.Localization.Hom W X Z :=
  Hom.mk (RightFraction.comp₀ z₁ z₂
    (LeftFraction.rightFraction (LeftFraction.mk z₁.f z₂.s z₂.hs)))

/-- Any explicit common-source square computes the quotient composite of two right fractions. -/
theorem _root_.CategoryTheory.MorphismProperty.RightFraction.comp_eq
    [W.HasRightCalculusOfFractions]
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X')
    (h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s) :
    RightFraction.comp z₁ z₂ = Hom.mk (RightFraction.comp₀ z₁ z₂ z₃) := by
  apply Quot.sound
  exact (LeftFraction.comp₀_rel z₂.op z₁.op
    (LeftFraction.rightFraction (LeftFraction.mk z₁.f z₂.s z₂.hs)).op z₃.op
    (Quiver.Hom.unop_inj
      (LeftFraction.rightFraction_fac (LeftFraction.mk z₁.f z₂.s z₂.hs)))
    (Quiver.Hom.unop_inj h₃)).unop

/-- Quotient composition of representative classes is the named right-fraction composition. -/
theorem Hom.comp_eq [W.HasRightCalculusOfFractions]
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z) :
    Hom.comp (Hom.mk z₁) (Hom.mk z₂) = RightFraction.comp z₁ z₂ := by
  unfold Hom.comp
  change Quot.map _ _ (LeftFraction.comp z₂.op z₁.op) = _
  rw [LeftFraction.comp_eq z₂.op z₁.op
    (LeftFraction.rightFraction (LeftFraction.mk z₁.f z₂.s z₂.hs)).op
    (Quiver.Hom.unop_inj
      (LeftFraction.rightFraction_fac (LeftFraction.mk z₁.f z₂.s z₂.hs)))]
  rfl

/-- Opposing quotient composition reverses its factors. -/
theorem Hom.opEquiv_comp [W.HasRightCalculusOfFractions]
    (f : Hom W X Y) (g : Hom W Y Z) :
    Hom.opEquiv (Hom.comp f g) =
      LeftFraction.Localization.Hom.comp (Hom.opEquiv g) (Hom.opEquiv f) := by
  change Hom.opEquiv (Hom.opEquiv.symm _) = _
  exact Hom.opEquiv.apply_symm_apply _

/-- The category structure on the right-fraction quotient localization. -/
@[stacks 04VH "category structure on the right-fraction localization"]
noncomputable instance instCategory (W : MorphismProperty C)
    [W.HasRightCalculusOfFractions] : Category.{max u v} (RightFraction.Localization W) where
  Hom (X : C) (Y : C) := Hom W X Y
  id (X : C) := Hom.mk (RightFraction.ofHom W (𝟙 X))
  comp f g := Hom.comp f g
  comp_id := by
    intro X Y f
    apply Hom.opEquiv.injective
    rw [Hom.opEquiv_comp]
    exact Category.id_comp (obj := LeftFraction.Localization W.op) _
  id_comp := by
    intro X Y f
    apply Hom.opEquiv.injective
    rw [Hom.opEquiv_comp]
    exact Category.comp_id (obj := LeftFraction.Localization W.op) _
  assoc := by
    intro X Y Z T f g h
    apply Hom.opEquiv.injective
    simp only [Hom.opEquiv_comp]
    exact (Category.assoc (obj := LeftFraction.Localization W.op) _ _ _).symm

/-- The quotient localization functor sending a morphism to its identity-denominator right
fraction class. -/
@[simps obj]
noncomputable def Q (W : MorphismProperty C) [W.HasRightCalculusOfFractions] :
    C ⥤ RightFraction.Localization W where
  obj X := X
  map f := Hom.mk (RightFraction.ofHom W f)
  map_id _ := rfl
  map_comp f g := by
    change _ = Hom.comp _ _
    rw [Hom.comp_eq, RightFraction.comp_eq (RightFraction.ofHom W f)
      (RightFraction.ofHom W g) (RightFraction.ofHom W f)
        (by simp [RightFraction.ofHom])]
    simp only [RightFraction.ofHom, RightFraction.comp₀, Category.id_comp]

/-- The quotient-localization morphism represented by a right fraction. -/
noncomputable abbrev homMk [W.HasRightCalculusOfFractions]
    (z : W.RightFraction X Y) :
    (Q W).obj X ⟶ (Q W).obj Y :=
  Hom.mk z

/-- The categorical-hom spelling of a right fraction is its quotient class. -/
theorem homMk_eq_hom_mk [W.HasRightCalculusOfFractions]
    (z : W.RightFraction X Y) :
    homMk z = Hom.mk z := rfl

/-- The quotient functor maps an ordinary morphism to its identity-denominator right fraction. -/
theorem Q_map (W : MorphismProperty C) [W.HasRightCalculusOfFractions] (f : X ⟶ Y) :
    (Q W).map f = homMk (RightFraction.ofHom W f) := rfl

/-- Equality of right-fraction quotient morphisms is the standard right-fraction relation. -/
theorem homMk_eq_iff_rightFractionRel [W.HasRightCalculusOfFractions]
    (z₁ z₂ : W.RightFraction X Y) :
    homMk z₁ = homMk z₂ ↔ RightFractionRel z₁ z₂ := Hom.mk_eq_iff z₁ z₂

/-- Right-fraction-related representatives induce the same quotient-localization morphism. -/
theorem homMk_eq_of_rightFractionRel [W.HasRightCalculusOfFractions]
    (z₁ z₂ : W.RightFraction X Y) (h : RightFractionRel z₁ z₂) :
    homMk z₁ = homMk z₂ := Quot.sound h

/-- An explicit common-source square computes composition of the corresponding localization
morphisms. -/
theorem homMk_comp_homMk [W.HasRightCalculusOfFractions]
    (z₁ : W.RightFraction X Y) (z₂ : W.RightFraction Y Z)
    (z₃ : W.RightFraction z₁.X' z₂.X')
    (h₃ : z₃.s ≫ z₁.f = z₃.f ≫ z₂.s) :
    homMk z₁ ≫ homMk z₂ = homMk (RightFraction.comp₀ z₁ z₂ z₃) := by
  change Hom.comp (Hom.mk z₁) (Hom.mk z₂) = Hom.mk (RightFraction.comp₀ z₁ z₂ z₃)
  rw [Hom.comp_eq, RightFraction.comp_eq z₁ z₂ z₃ h₃]

/-- The right-fraction quotient functor is a localization at `W`. -/
instance instIsLocalization (W : MorphismProperty C) [W.HasRightCalculusOfFractions] :
    (Q W).IsLocalization W := by
  let F : LeftFraction.Localization W.op ⥤ (RightFraction.Localization W)ᵒᵖ :=
    { obj := fun X ↦ Opposite.op (Opposite.unop X)
      map := fun {X Y} f ↦
        Quiver.Hom.op (V := RightFraction.Localization W) (Hom.opEquiv.symm f)
      map_id := fun _ ↦ rfl
      map_comp := by
        intro X Y Z f g
        apply Quiver.Hom.unop_inj
        apply Hom.opEquiv.injective
        change Hom.opEquiv (Hom.opEquiv.symm (LeftFraction.Localization.Hom.comp f g)) =
          Hom.opEquiv (Hom.comp (Hom.opEquiv.symm g) (Hom.opEquiv.symm f))
        calc
          _ = LeftFraction.Localization.Hom.comp f g := Hom.opEquiv.apply_symm_apply _
          _ = LeftFraction.Localization.Hom.comp
              (Hom.opEquiv (Hom.opEquiv.symm f))
              (Hom.opEquiv (Hom.opEquiv.symm g)) :=
            congrArg₂ LeftFraction.Localization.Hom.comp
              (Hom.opEquiv.apply_symm_apply f).symm (Hom.opEquiv.apply_symm_apply g).symm
          _ = _ := (Hom.opEquiv_comp _ _).symm }
  let G : (RightFraction.Localization W)ᵒᵖ ⥤ LeftFraction.Localization W.op :=
    { obj := fun X ↦ Opposite.op (Opposite.unop X)
      map := fun f ↦ Hom.opEquiv f.unop
      map_id := fun _ ↦ rfl
      map_comp := fun f g ↦ Hom.opEquiv_comp g.unop f.unop }
  let e : LeftFraction.Localization W.op ≌ (RightFraction.Localization W)ᵒᵖ :=
    CategoryTheory.Equivalence.mk F G
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
        intro X Y f
        change f ≫ 𝟙 _ = 𝟙 _ ≫ Hom.opEquiv (Hom.opEquiv.symm f)
        simp only [Category.comp_id, Category.id_comp]
        exact (Hom.opEquiv.apply_symm_apply f).symm))
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
        intro X Y f
        change Quiver.Hom.op (V := RightFraction.Localization W)
          (Hom.opEquiv.symm (Hom.opEquiv f.unop)) ≫ 𝟙 _ = 𝟙 _ ≫ f
        simp only [Category.comp_id, Category.id_comp]
        apply Quiver.Hom.unop_inj
        exact Hom.opEquiv.symm_apply_apply f.unop))
  have : (Q W).op.IsLocalization W.op :=
    Functor.IsLocalization.of_equivalence_target (LeftFraction.Localization.Q W.op) W.op
      (Q W).op e (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
        intro X Y f
        change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
        simp only [Category.comp_id, Category.id_comp]
        rfl))
  exact (Functor.IsLocalization.op_iff (Q W) W).mp this


end Localization

end CategoryTheory.MorphismProperty.RightFraction
