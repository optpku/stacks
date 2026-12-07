module

public import ReasLib.CategoryTheory.MorphismProperty.Local

/-!
# Canonical Comparisons Between Local and Colocal Models

Two local targets reached from the same object by morphisms in a fixed morphism property are
canonically isomorphic.  Dually, two colocal sources mapping to the same object are canonically
isomorphic.  The comparison maps are the canonical extension and lifting operations.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

namespace isLocal

/-- A morphism is the canonical extension exactly when it has the prescribed restriction. -/
theorem extension_eq_iff {X Y Z : C} {f : X ⟶ Y} (hf : W f)
    (hZ : W.isLocal Z) (g : X ⟶ Z) (h : Y ⟶ Z) :
    extension hf hZ g = h ↔ f ≫ h = g := by
  constructor
  · intro e
    rw [← e]
    exact extension_fac hf hZ g
  · intro e
    exact (extension_unique hf hZ g e).symm

/-- The two canonical comparisons between local models compose to the identity on the first
model. -/
theorem comparison_hom_inv_id {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : W f) (hg : W g) (hY : W.isLocal Y) (hZ : W.isLocal Z) :
    extension hf hZ g ≫ extension hg hY f = 𝟙 Y := by
  calc
    extension hf hZ g ≫ extension hg hY f = extension hf hY f := by
      apply extension_unique hf hY f
      rw [← Category.assoc, extension_fac hf hZ g, extension_fac hg hY f]
    _ = 𝟙 Y := by
      apply (extension_eq_iff hf hY f (𝟙 Y)).2
      simp

/-- The two canonical comparisons between local models compose to the identity on the second
model. -/
theorem comparison_inv_hom_id {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : W f) (hg : W g) (hY : W.isLocal Y) (hZ : W.isLocal Z) :
    extension hg hY f ≫ extension hf hZ g = 𝟙 Z := by
  calc
    extension hg hY f ≫ extension hf hZ g = extension hg hZ g := by
      apply extension_unique hg hZ g
      rw [← Category.assoc, extension_fac hg hY f, extension_fac hf hZ g]
    _ = 𝟙 Z := by
      apply (extension_eq_iff hg hZ g (𝟙 Z)).2
      simp

/-- The canonical isomorphism between two local models of the same object. -/
@[stacks 0A8E "canonical comparison of local models"]
noncomputable def comparisonIso {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : W f) (hg : W g) (hY : W.isLocal Y) (hZ : W.isLocal Z) : Y ≅ Z where
  hom := extension hf hZ g
  inv := extension hg hY f
  hom_inv_id := comparison_hom_inv_id hf hg hY hZ
  inv_hom_id := comparison_inv_hom_id hf hg hY hZ

namespace comparisonIso

/-- The forward canonical comparison of local models is the canonical extension. -/
@[simp]
theorem hom {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : W f) (hg : W g) (hY : W.isLocal Y) (hZ : W.isLocal Z) :
    (comparisonIso hf hg hY hZ).hom = extension hf hZ g := by
  rfl

/-- The inverse canonical comparison of local models is the reverse canonical extension. -/
@[simp]
theorem inv {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : W f) (hg : W g) (hY : W.isLocal Y) (hZ : W.isLocal Z) :
    (comparisonIso hf hg hY hZ).inv = extension hg hY f := by
  rfl

/-- The forward canonical comparison restricts to the second local-model map. -/
@[reassoc]
theorem hom_fac {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : W f) (hg : W g) (hY : W.isLocal Y) (hZ : W.isLocal Z) :
    f ≫ (comparisonIso hf hg hY hZ).hom = g := by
  change f ≫ extension hf hZ g = g
  exact extension_fac hf hZ g

/-- The inverse canonical comparison restricts to the first local-model map. -/
@[reassoc]
theorem inv_fac {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : W f) (hg : W g) (hY : W.isLocal Y) (hZ : W.isLocal Z) :
    g ≫ (comparisonIso hf hg hY hZ).inv = f := by
  change g ≫ extension hg hY f = f
  exact extension_fac hg hY f

/-- The canonical comparison of a local model with itself is the identity isomorphism. -/
@[simp]
theorem refl {X Y : C} {f : X ⟶ Y} (hf : W f) (hY : W.isLocal Y) :
    comparisonIso hf hf hY hY = Iso.refl Y := by
  apply Iso.ext
  change extension hf hY f = 𝟙 Y
  exact (extension_eq_iff hf hY f (𝟙 Y)).2 (by simp)

/-- Reversing the two local models reverses the canonical comparison isomorphism. -/
@[simp]
theorem symm {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : W f) (hg : W g) (hY : W.isLocal Y) (hZ : W.isLocal Z) :
    (comparisonIso hf hg hY hZ).symm = comparisonIso hg hf hZ hY := by
  apply Iso.ext
  rfl

/-- Canonical comparisons of local models compose transitively. -/
@[simp]
theorem trans {X Y Z T : C} {f : X ⟶ Y} {g : X ⟶ Z} {h : X ⟶ T}
    (hf : W f) (hg : W g) (hh : W h)
    (hY : W.isLocal Y) (hZ : W.isLocal Z) (hT : W.isLocal T) :
    (comparisonIso hf hg hY hZ).trans (comparisonIso hg hh hZ hT) =
      comparisonIso hf hh hY hT := by
  apply Iso.ext
  change extension hf hZ g ≫ extension hg hT h = extension hf hT h
  apply extension_unique hf hT h
  rw [← Category.assoc, extension_fac hf hZ g, extension_fac hg hT h]

end comparisonIso

end isLocal

namespace isColocal

/-- A morphism is the canonical lift exactly when it has the prescribed composite. -/
theorem lift_eq_iff {X Y Z : C} {g : Y ⟶ Z} (hg : W g)
    (hX : W.isColocal X) (f : X ⟶ Z) (h : X ⟶ Y) :
    lift hg hX f = h ↔ h ≫ g = f := by
  constructor
  · intro e
    rw [← e]
    exact lift_fac hg hX f
  · intro e
    exact (lift_unique hg hX f e).symm

/-- The two canonical comparisons between colocal models compose to the identity on the first
model. -/
theorem comparison_hom_inv_id {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) (hX : W.isColocal X) (hY : W.isColocal Y) :
    lift hg hX f ≫ lift hf hY g = 𝟙 X := by
  calc
    lift hg hX f ≫ lift hf hY g = lift hf hX f := by
      apply lift_unique hf hX f
      rw [Category.assoc, lift_fac hf hY g, lift_fac hg hX f]
    _ = 𝟙 X := by
      apply (lift_eq_iff hf hX f (𝟙 X)).2
      simp

/-- The two canonical comparisons between colocal models compose to the identity on the second
model. -/
theorem comparison_inv_hom_id {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) (hX : W.isColocal X) (hY : W.isColocal Y) :
    lift hf hY g ≫ lift hg hX f = 𝟙 Y := by
  calc
    lift hf hY g ≫ lift hg hX f = lift hg hY g := by
      apply lift_unique hg hY g
      rw [Category.assoc, lift_fac hg hX f, lift_fac hf hY g]
    _ = 𝟙 Y := by
      apply (lift_eq_iff hg hY g (𝟙 Y)).2
      simp

/-- The canonical isomorphism between two colocal models of the same object. -/
@[stacks 0A8E "canonical comparison of colocal models"]
noncomputable def comparisonIso {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) (hX : W.isColocal X) (hY : W.isColocal Y) : X ≅ Y where
  hom := lift hg hX f
  inv := lift hf hY g
  hom_inv_id := comparison_hom_inv_id hf hg hX hY
  inv_hom_id := comparison_inv_hom_id hf hg hX hY

namespace comparisonIso

/-- The forward canonical comparison of colocal models is the canonical lift. -/
@[simp]
theorem hom {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) (hX : W.isColocal X) (hY : W.isColocal Y) :
    (comparisonIso hf hg hX hY).hom = lift hg hX f := by
  rfl

/-- The inverse canonical comparison of colocal models is the reverse canonical lift. -/
@[simp]
theorem inv {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) (hX : W.isColocal X) (hY : W.isColocal Y) :
    (comparisonIso hf hg hX hY).inv = lift hf hY g := by
  rfl

/-- The forward canonical comparison composes to the first colocal-model map. -/
@[reassoc]
theorem hom_fac {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) (hX : W.isColocal X) (hY : W.isColocal Y) :
    (comparisonIso hf hg hX hY).hom ≫ g = f := by
  change lift hg hX f ≫ g = f
  exact lift_fac hg hX f

/-- The inverse canonical comparison composes to the second colocal-model map. -/
@[reassoc]
theorem inv_fac {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) (hX : W.isColocal X) (hY : W.isColocal Y) :
    (comparisonIso hf hg hX hY).inv ≫ f = g := by
  change lift hf hY g ≫ f = g
  exact lift_fac hf hY g

/-- The canonical comparison of a colocal model with itself is the identity isomorphism. -/
@[simp]
theorem refl {X Z : C} {f : X ⟶ Z} (hf : W f) (hX : W.isColocal X) :
    comparisonIso hf hf hX hX = Iso.refl X := by
  apply Iso.ext
  change lift hf hX f = 𝟙 X
  exact (lift_eq_iff hf hX f (𝟙 X)).2 (by simp)

/-- Reversing the two colocal models reverses the canonical comparison isomorphism. -/
@[simp]
theorem symm {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : W f) (hg : W g) (hX : W.isColocal X) (hY : W.isColocal Y) :
    (comparisonIso hf hg hX hY).symm = comparisonIso hg hf hY hX := by
  apply Iso.ext
  rfl

/-- Canonical comparisons of colocal models compose transitively. -/
@[simp]
theorem trans {X Y T Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} {h : T ⟶ Z}
    (hf : W f) (hg : W g) (hh : W h)
    (hX : W.isColocal X) (hY : W.isColocal Y) (hT : W.isColocal T) :
    (comparisonIso hf hg hX hY).trans (comparisonIso hg hh hY hT) =
      comparisonIso hf hh hX hT := by
  apply Iso.ext
  change lift hg hX f ≫ lift hh hY g = lift hh hX f
  apply lift_unique hh hX f
  rw [Category.assoc, lift_fac hh hY g, lift_fac hg hX f]

end comparisonIso

end isColocal

end CategoryTheory.MorphismProperty
