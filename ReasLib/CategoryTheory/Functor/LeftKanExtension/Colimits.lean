module

public import ReasLib.CategoryTheory.Functor.LeftKanExtension.Map
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Colimits of individually chosen left Kan extensions

Left Kan extension is usually exposed as a functor only after every object in the source
functor category is known to admit an extension. This file supplies the objectwise layer: for a
single diagram, it only asks for the extensions of the objects occurring in that diagram and of
its colimit.

The colimit witness is constructed explicitly. A cocone over the chosen left Kan extensions is
restricted along the original functor and composed with the extension units; its source colimit
then descends through the universal property of the chosen left Kan extension. Thus no global
left-Kan-extension functor or family-wide extension hypothesis is required.

Source use: this is the colimit-side dual of the generic Kan-extension machinery used for
the coskeleton product and fibre-product comparisons in Stacks Tags 018C and 018D. Those
tags describe coskeleta and do not assert these generic colimit constructions.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

namespace CategoryTheory.Functor.LeftKanExtension

variable {J : Type u₀} [Category.{v₀} J]
variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable {C : Type u₃} [Category.{v₃} C]
variable (L : A ⥤ B)

-- Use the universal property directly, independently of the map API's proof debt.
private theorem map_unit {F G : A ⥤ C}
    [L.HasLeftKanExtension F] [L.HasLeftKanExtension G] (f : F ⟶ G) :
    L.leftKanExtensionUnit F ≫ L.whiskerLeft (map L f) =
      f ≫ L.leftKanExtensionUnit G :=
  (L.leftKanExtension F).descOfIsLeftKanExtension_fac
    (L.leftKanExtensionUnit F) _ _

private theorem map_unit_comp {F G : A ⥤ C} {T : B ⥤ C}
    [L.HasLeftKanExtension F] [L.HasLeftKanExtension G]
    (f : F ⟶ G) (m : L.leftKanExtension G ⟶ T) :
    L.leftKanExtensionUnit F ≫ L.whiskerLeft (map L f ≫ m) =
      f ≫ (L.leftKanExtensionUnit G ≫ L.whiskerLeft m) := by
  rw [whiskerLeft_comp, ← Category.assoc, map_unit, Category.assoc]

private theorem map_id_universal (F : A ⥤ C) [L.HasLeftKanExtension F] :
    map L (𝟙 F) = 𝟙 (L.leftKanExtension F) := by
  apply (L.leftKanExtension F).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit F)
  simp only [map_unit, whiskerLeft_id', Category.id_comp, Category.comp_id]

private theorem map_comp_universal {F G H : A ⥤ C}
    [L.HasLeftKanExtension F] [L.HasLeftKanExtension G]
    [L.HasLeftKanExtension H] (f : F ⟶ G) (g : G ⟶ H) :
    map L (f ≫ g) = map L f ≫ map L g := by
  apply (L.leftKanExtension F).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit F)
  rw [map_unit, map_unit_comp, map_unit, Category.assoc]

namespace diagram

variable (K : J ⥤ (A ⥤ C)) [∀ j, L.HasLeftKanExtension (K.obj j)]

/-- The objectwise chosen left Kan extension assignment preserves identity maps. -/
theorem map_id (j : J) :
    map L (K.map (𝟙 j)) = 𝟙 (L.leftKanExtension (K.obj j)) := by
  simpa only [K.map_id] using map_id_universal L (K.obj j)

/-- The objectwise chosen left Kan extension assignment preserves composition. -/
theorem map_comp {i j k : J} (f : i ⟶ j) (g : j ⟶ k) :
    map L (K.map (f ≫ g)) = map L (K.map f) ≫ map L (K.map g) := by
  simpa only [K.map_comp] using map_comp_universal L (K.map f) (K.map g)

end diagram

/-- The diagram formed by individually choosing a left Kan extension at every object of `K`.
No left Kan extensions away from the objects of `K` are required. -/
noncomputable def diagram (K : J ⥤ (A ⥤ C))
    [∀ j, L.HasLeftKanExtension (K.obj j)] : J ⥤ (B ⥤ C) where
  obj j := L.leftKanExtension (K.obj j)
  map f := map L (K.map f)
  map_id j := diagram.map_id L K j
  map_comp f g := diagram.map_comp L K f g

namespace diagram

variable {K K' : J ⥤ (A ⥤ C)}
variable [∀ j, L.HasLeftKanExtension (K.obj j)]
variable [∀ j, L.HasLeftKanExtension (K'.obj j)]

/-- The componentwise maps of chosen left Kan extensions satisfy naturality over the diagram
index. -/
theorem map_naturality (η : K ⟶ K') {i j : J} (f : i ⟶ j) :
    (diagram L K).map f ≫ Functor.LeftKanExtension.map L (η.app j) =
      Functor.LeftKanExtension.map L (η.app i) ≫ (diagram L K').map f := by
  change map L (K.map f) ≫ map L (η.app j) =
    map L (η.app i) ≫ map L (K'.map f)
  calc
    map L (K.map f) ≫ map L (η.app j) = map L (K.map f ≫ η.app j) :=
      (map_comp_universal L (K.map f) (η.app j)).symm
    _ = map L (η.app i ≫ K'.map f) := by rw [η.naturality f]
    _ = map L (η.app i) ≫ map L (K'.map f) :=
      map_comp_universal L (η.app i) (K'.map f)

/-- A natural transformation of source diagrams induces the componentwise natural
transformation between their diagrams of chosen left Kan extensions. -/
noncomputable def map (η : K ⟶ K') : diagram L K ⟶ diagram L K' where
  app j := Functor.LeftKanExtension.map L (η.app j)
  naturality _ _ f := map_naturality L η f

/-- The component of the induced map of chosen-left-Kan-extension diagrams is the chosen left
Kan extension map of the corresponding source component. -/
@[simp]
theorem map_app (η : K ⟶ K') (j : J) :
    (map L η).app j = Functor.LeftKanExtension.map L (η.app j) := rfl

namespace map

/-- The diagram map induced by an identity natural transformation is the identity. -/
@[simp]
theorem id (K₁ : J ⥤ (A ⥤ C)) [∀ j, L.HasLeftKanExtension (K₁.obj j)] :
    diagram.map L (𝟙 K₁) = 𝟙 (diagram L K₁) := by
  apply NatTrans.ext
  funext j
  exact map_id_universal L (K₁.obj j)

/-- Maps of chosen-left-Kan-extension diagrams preserve composition. -/
theorem comp {K'' : J ⥤ (A ⥤ C)}
    [∀ j, L.HasLeftKanExtension (K''.obj j)]
    (η : K ⟶ K') (θ : K' ⟶ K'') :
    diagram.map L (η ≫ θ) = diagram.map L η ≫ diagram.map L θ := by
  apply NatTrans.ext
  funext j
  exact map_comp_universal L (η.app j) (θ.app j)

end map
end diagram

namespace colimit

variable (K : J ⥤ (A ⥤ C)) [HasColimit K]
variable [∀ j, L.HasLeftKanExtension (K.obj j)]
variable [L.HasLeftKanExtension (Limits.colimit K)]

namespace cocone

/-- Naturality of the injections into the left Kan extension of the source colimit. -/
theorem naturality {j j' : J} (f : j ⟶ j') :
    (diagram L K).map f ≫ map L (Limits.colimit.ι K j') =
      map L (Limits.colimit.ι K j) ≫
        ((Functor.const J).obj (L.leftKanExtension (Limits.colimit K))).map f := by
  change map L (K.map f) ≫ map L (Limits.colimit.ι K j') =
    map L (Limits.colimit.ι K j) ≫ 𝟙 _
  rw [Category.comp_id, ← map_comp_universal, Limits.colimit.w]

end cocone

/-- The canonical cocone from the diagram of chosen left Kan extensions to the left Kan
extension of the source colimit. -/
noncomputable def cocone : Cocone (diagram L K) where
  pt := L.leftKanExtension (Limits.colimit K)
  ι :=
    { app := fun j ↦ map L (Limits.colimit.ι K j)
      naturality := fun _ _ f ↦ cocone.naturality L K f }

namespace sourceCocone

variable (s : Cocone (diagram L K))

/-- Naturality of the cocone over `K` obtained from a cocone over the chosen left Kan
extensions by composing their units with its legs. -/
theorem naturality {j j' : J} (f : j ⟶ j') :
    K.map f ≫
        (L.leftKanExtensionUnit (K.obj j') ≫ L.whiskerLeft (s.ι.app j')) =
      (L.leftKanExtensionUnit (K.obj j) ≫ L.whiskerLeft (s.ι.app j)) ≫
        ((Functor.const J).obj (L ⋙ s.pt)).map f := by
  change K.map f ≫
    (L.leftKanExtensionUnit (K.obj j') ≫ L.whiskerLeft (s.ι.app j')) =
    (L.leftKanExtensionUnit (K.obj j) ≫ L.whiskerLeft (s.ι.app j)) ≫ 𝟙 _
  rw [Category.comp_id, ← map_unit_comp]
  rw [show map L (K.map f) ≫ s.ι.app j' = s.ι.app j from s.w f]
  rfl

end sourceCocone

/-- Restrict a cocone over the diagram of chosen left Kan extensions along `L` and compose its
legs with the left Kan extension units. -/
noncomputable def sourceCocone (s : Cocone (diagram L K)) : Cocone K where
  pt := L ⋙ s.pt
  ι :=
    { app := fun j ↦
        L.leftKanExtensionUnit (K.obj j) ≫ L.whiskerLeft (s.ι.app j)
      naturality := fun _ _ f ↦ sourceCocone.naturality L K s f }

/-- The universal descent from the left Kan extension of the source colimit to a cocone over
the individually chosen left Kan extensions. -/
noncomputable def desc (s : Cocone (diagram L K)) :
    L.leftKanExtension (Limits.colimit K) ⟶ s.pt :=
  (L.leftKanExtension (Limits.colimit K)).descOfIsLeftKanExtension
    (L.leftKanExtensionUnit (Limits.colimit K)) s.pt
    (Limits.colimit.desc K (sourceCocone L K s))

/-- The universal descent from the left Kan extension colimit cocone has the prescribed
components. -/
theorem desc_fac (s : Cocone (diagram L K)) (j : J) :
    (cocone L K).ι.app j ≫ desc L K s = s.ι.app j := by
  change map L (Limits.colimit.ι K j) ≫ desc L K s = s.ι.app j
  apply (L.leftKanExtension (K.obj j)).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit (K.obj j))
  rw [map_unit_comp, desc, Functor.descOfIsLeftKanExtension_fac]
  exact Limits.colimit.ι_desc (sourceCocone L K s) j

/-- A morphism out of the left Kan extension colimit cocone is determined by its components. -/
theorem desc_uniq (s : Cocone (diagram L K))
    (m : (cocone L K).pt ⟶ s.pt)
    (h : ∀ j, (cocone L K).ι.app j ≫ m = s.ι.app j) :
    m = desc L K s := by
  apply (L.leftKanExtension (Limits.colimit K)).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit (Limits.colimit K))
  rw [desc, Functor.descOfIsLeftKanExtension_fac]
  apply Limits.colimit.hom_ext
  intro j
  rw [← map_unit_comp]
  exact (congrArg (fun t ↦ L.leftKanExtensionUnit (K.obj j) ≫ L.whiskerLeft t)
    (h j)).trans (Limits.colimit.ι_desc (sourceCocone L K s) j).symm

/-- An individually chosen left Kan extension of a source colimit is a colimit of the
individually chosen left Kan extensions. -/
noncomputable def isColimit : IsColimit (cocone L K) where
  desc := desc L K
  fac := desc_fac L K
  uniq := desc_uniq L K

/-- The canonical comparison from the chosen colimit of individually chosen left Kan
extensions to the left Kan extension of the source colimit. -/
noncomputable def iso [HasColimit (diagram L K)] :
    Limits.colimit (diagram L K) ≅ L.leftKanExtension (Limits.colimit K) :=
  IsColimit.coconePointUniqueUpToIso
    (CategoryTheory.Limits.colimit.isColimit (diagram L K)) (isColimit L K)

/-- A target-diagram colimit injection followed by the forward comparison is the map induced by
the corresponding source colimit injection. -/
@[reassoc (attr := simp)]
theorem ι_iso_hom [HasColimit (diagram L K)] (j : J) :
    Limits.colimit.ι (diagram L K) j ≫ (iso L K).hom =
      map L (Limits.colimit.ι K j) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (Limits.colimit.isColimit (diagram L K)) (isColimit L K) j

/-- A map induced by a source colimit injection followed by the inverse comparison recovers the
corresponding target-diagram colimit injection. -/
@[reassoc (attr := simp)]
theorem map_ι_iso_inv [HasColimit (diagram L K)] (j : J) :
    map L (Limits.colimit.ι K j) ≫ (iso L K).inv =
      Limits.colimit.ι (diagram L K) j := by
  exact (Iso.comp_inv_eq (iso L K)).2 (ι_iso_hom L K j).symm

section Naturality

variable {K₁ K₂ : J ⥤ (A ⥤ C)} [HasColimit K₁] [HasColimit K₂]
variable [∀ j, L.HasLeftKanExtension (K₁.obj j)]
variable [∀ j, L.HasLeftKanExtension (K₂.obj j)]
variable [L.HasLeftKanExtension (Limits.colimit K₁)]
variable [L.HasLeftKanExtension (Limits.colimit K₂)]
variable [HasColimit (diagram L K₁)] [HasColimit (diagram L K₂)]

/-- The forward left Kan extension colimit comparison is natural in the source diagram. -/
@[reassoc]
theorem iso_hom_naturality (η : K₁ ⟶ K₂) :
    Limits.colimMap (diagram.map L η) ≫ (iso L K₂).hom =
      (iso L K₁).hom ≫ map L (Limits.colimMap η) := by
  apply Limits.colimit.hom_ext
  intro j
  simp only [Limits.ι_colimMap_assoc, ι_iso_hom, ι_iso_hom_assoc, diagram.map_app]
  calc
    map L (η.app j) ≫ map L (Limits.colimit.ι K₂ j) =
        map L (η.app j ≫ Limits.colimit.ι K₂ j) :=
      (map_comp_universal L _ _).symm
    _ = map L (Limits.colimit.ι K₁ j ≫ Limits.colimMap η) :=
      congrArg (map L) (Limits.ι_colimMap η j).symm
    _ = map L (Limits.colimit.ι K₁ j) ≫ map L (Limits.colimMap η) :=
      map_comp_universal L _ _

/-- The inverse left Kan extension colimit comparison is natural in the source diagram. -/
@[reassoc]
theorem iso_inv_naturality (η : K₁ ⟶ K₂) :
    map L (Limits.colimMap η) ≫ (iso L K₂).inv =
      (iso L K₁).inv ≫ Limits.colimMap (diagram.map L η) := by
  apply (cancel_mono (iso L K₂).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [iso_hom_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end Naturality

end colimit

namespace coprod

variable (F G : A ⥤ C) [HasBinaryCoproduct F G]
variable [L.HasLeftKanExtension F] [L.HasLeftKanExtension G]
variable [L.HasLeftKanExtension (F ⨿ G)]

/-- The binary cofan whose point is the chosen left Kan extension of `F ⨿ G` and whose legs
are induced by the two coproduct injections. -/
noncomputable def cocone :
    BinaryCofan (L.leftKanExtension F) (L.leftKanExtension G) :=
  BinaryCofan.mk
    (map L (F := F) (G := F ⨿ G) (Limits.coprod.inl : F ⟶ F ⨿ G))
    (map L (F := G) (G := F ⨿ G) (Limits.coprod.inr : G ⟶ F ⨿ G))

/-- The source-coproduct morphism associated to two morphisms out of chosen left Kan
extensions. Its components use the two units before restriction along `L`. -/
noncomputable def sourceDesc {T : B ⥤ C}
    (f : L.leftKanExtension F ⟶ T) (g : L.leftKanExtension G ⟶ T) :
    F ⨿ G ⟶ L ⋙ T :=
  Limits.coprod.desc
    (L.leftKanExtensionUnit F ≫ L.whiskerLeft f)
    (L.leftKanExtensionUnit G ≫ L.whiskerLeft g)

/-- The universal descent from the left Kan extension of a coproduct to a common target. -/
noncomputable def desc {T : B ⥤ C}
    (f : L.leftKanExtension F ⟶ T) (g : L.leftKanExtension G ⟶ T) :
    L.leftKanExtension (F ⨿ G) ⟶ T :=
  (L.leftKanExtension (F ⨿ G)).descOfIsLeftKanExtension
    (L.leftKanExtensionUnit (F ⨿ G)) T (sourceDesc L F G f g)

/-- The left coproduct injection followed by the universal descent is its first prescribed
component. -/
theorem inl_desc {T : B ⥤ C}
    (f : L.leftKanExtension F ⟶ T) (g : L.leftKanExtension G ⟶ T) :
    (cocone L F G).inl ≫ desc L F G f g = f := by
  change map L (Limits.coprod.inl : F ⟶ F ⨿ G) ≫ desc L F G f g = f
  apply (L.leftKanExtension F).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit F)
  rw [map_unit_comp, desc, Functor.descOfIsLeftKanExtension_fac]
  exact Limits.coprod.inl_desc _ _

/-- The right coproduct injection followed by the universal descent is its second prescribed
component. -/
theorem inr_desc {T : B ⥤ C}
    (f : L.leftKanExtension F ⟶ T) (g : L.leftKanExtension G ⟶ T) :
    (cocone L F G).inr ≫ desc L F G f g = g := by
  change map L (Limits.coprod.inr : G ⟶ F ⨿ G) ≫ desc L F G f g = g
  apply (L.leftKanExtension G).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit G)
  rw [map_unit_comp, desc, Functor.descOfIsLeftKanExtension_fac]
  exact Limits.coprod.inr_desc _ _

/-- A morphism out of the left Kan extension of a coproduct is determined by its two
components. -/
theorem desc_uniq {T : B ⥤ C}
    (f : L.leftKanExtension F ⟶ T) (g : L.leftKanExtension G ⟶ T)
    (m : (cocone L F G).pt ⟶ T)
    (h_inl : (cocone L F G).inl ≫ m = f)
    (h_inr : (cocone L F G).inr ≫ m = g) :
    m = desc L F G f g := by
  apply (L.leftKanExtension (F ⨿ G)).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit (F ⨿ G))
  rw [desc, Functor.descOfIsLeftKanExtension_fac]
  apply Limits.coprod.hom_ext
  · rw [← map_unit_comp]
    exact (congrArg (fun t ↦ L.leftKanExtensionUnit F ≫ L.whiskerLeft t)
      h_inl).trans (Limits.coprod.inl_desc _ _).symm
  · rw [← map_unit_comp]
    exact (congrArg (fun t ↦ L.leftKanExtensionUnit G ≫ L.whiskerLeft t)
      h_inr).trans (Limits.coprod.inr_desc _ _).symm

/-- The left Kan extension of a source coproduct is a coproduct of the individually chosen left
Kan extensions. -/
noncomputable def isColimit : IsColimit (cocone L F G) :=
  BinaryCofan.IsColimit.mk (cocone L F G) (desc L F G)
    (inl_desc L F G) (inr_desc L F G) (desc_uniq L F G)

/-- The canonical binary-coproduct comparison for individually chosen left Kan extensions. -/
noncomputable def iso
    [HasBinaryCoproduct (L.leftKanExtension F) (L.leftKanExtension G)] :
    L.leftKanExtension F ⨿ L.leftKanExtension G ≅
      L.leftKanExtension (F ⨿ G) :=
  IsColimit.coconePointUniqueUpToIso
    (CategoryTheory.Limits.colimit.isColimit
      (Limits.pair (L.leftKanExtension F) (L.leftKanExtension G)))
    (isColimit L F G)

/-- The target left coproduct injection followed by the comparison is the map induced by the
source left injection. -/
@[reassoc (attr := simp)]
theorem inl_iso_hom
    [HasBinaryCoproduct (L.leftKanExtension F) (L.leftKanExtension G)] :
    (Limits.coprod.inl : L.leftKanExtension F ⟶
      L.leftKanExtension F ⨿ L.leftKanExtension G) ≫ (iso L F G).hom =
      map L (Limits.coprod.inl : F ⟶ F ⨿ G) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (Limits.colimit.isColimit _) (isColimit L F G) ⟨WalkingPair.left⟩

/-- The target right coproduct injection followed by the comparison is the map induced by the
source right injection. -/
@[reassoc (attr := simp)]
theorem inr_iso_hom
    [HasBinaryCoproduct (L.leftKanExtension F) (L.leftKanExtension G)] :
    (Limits.coprod.inr : L.leftKanExtension G ⟶
      L.leftKanExtension F ⨿ L.leftKanExtension G) ≫ (iso L F G).hom =
      map L (Limits.coprod.inr : G ⟶ F ⨿ G) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (Limits.colimit.isColimit _) (isColimit L F G) ⟨WalkingPair.right⟩

/-- The map induced by the source left injection followed by the inverse coproduct comparison
recovers the chosen target left injection. -/
@[reassoc (attr := simp)]
theorem map_inl_iso_inv
    [HasBinaryCoproduct (L.leftKanExtension F) (L.leftKanExtension G)] :
    map L (Limits.coprod.inl : F ⟶ F ⨿ G) ≫ (iso L F G).inv =
      Limits.coprod.inl := by
  rw [← inl_iso_hom L F G, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The map induced by the source right injection followed by the inverse coproduct comparison
recovers the chosen target right injection. -/
@[reassoc (attr := simp)]
theorem map_inr_iso_inv
    [HasBinaryCoproduct (L.leftKanExtension F) (L.leftKanExtension G)] :
    map L (Limits.coprod.inr : G ⟶ F ⨿ G) ≫ (iso L F G).inv =
      Limits.coprod.inr := by
  rw [← inr_iso_hom L F G, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end coprod

namespace pushout

variable {X Y Z : A ⥤ C} (f : Z ⟶ X) (g : Z ⟶ Y)
variable [HasPushout f g]
variable [L.HasLeftKanExtension X] [L.HasLeftKanExtension Y]
variable [L.HasLeftKanExtension Z]
variable [L.HasLeftKanExtension (Limits.pushout f g)]

/-- The maps induced by the two source pushout injections satisfy the target pushout
condition. -/
theorem condition :
    map L f ≫ map L (Limits.pushout.inl f g) =
      map L g ≫ map L (Limits.pushout.inr f g) := by
  rw [← map_comp_universal, ← map_comp_universal, Limits.pushout.condition]

/-- The pushout cocone whose point is the chosen left Kan extension of the source pushout. -/
noncomputable def cocone : PushoutCocone (map L f) (map L g) :=
  PushoutCocone.mk
    (map L (Limits.pushout.inl f g))
    (map L (Limits.pushout.inr f g)) (condition L f g)

namespace sourceDesc

/-- Composing a target pushout cocone with the chosen left Kan extension units gives a
compatible pair of maps from the source span. -/
theorem condition (s : PushoutCocone (map L f) (map L g)) :
    f ≫ (L.leftKanExtensionUnit X ≫ L.whiskerLeft s.inl) =
      g ≫ (L.leftKanExtensionUnit Y ≫ L.whiskerLeft s.inr) := by
  rw [← map_unit_comp, ← map_unit_comp, s.condition]

end sourceDesc

/-- The map from the source pushout obtained by composing a target pushout cocone with the
chosen left Kan extension units. -/
noncomputable def sourceDesc (s : PushoutCocone (map L f) (map L g)) :
    Limits.pushout f g ⟶ L ⋙ s.pt :=
  Limits.pushout.desc
    (L.leftKanExtensionUnit X ≫ L.whiskerLeft s.inl)
    (L.leftKanExtensionUnit Y ≫ L.whiskerLeft s.inr)
    (sourceDesc.condition L f g s)

/-- The universal descent from the left Kan extension of a pushout to a target pushout
cocone. -/
noncomputable def desc (s : PushoutCocone (map L f) (map L g)) :
    L.leftKanExtension (Limits.pushout f g) ⟶ s.pt :=
  (L.leftKanExtension (Limits.pushout f g)).descOfIsLeftKanExtension
    (L.leftKanExtensionUnit (Limits.pushout f g)) s.pt
    (sourceDesc L f g s)

/-- The left pushout injection followed by the universal descent is its prescribed component. -/
theorem inl_desc (s : PushoutCocone (map L f) (map L g)) :
    (cocone L f g).inl ≫ desc L f g s = s.inl := by
  change map L (Limits.pushout.inl f g) ≫ desc L f g s = s.inl
  apply (L.leftKanExtension X).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit X)
  rw [map_unit_comp, desc, Functor.descOfIsLeftKanExtension_fac]
  exact Limits.pushout.inl_desc _ _ _

/-- The right pushout injection followed by the universal descent is its prescribed
component. -/
theorem inr_desc (s : PushoutCocone (map L f) (map L g)) :
    (cocone L f g).inr ≫ desc L f g s = s.inr := by
  change map L (Limits.pushout.inr f g) ≫ desc L f g s = s.inr
  apply (L.leftKanExtension Y).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit Y)
  rw [map_unit_comp, desc, Functor.descOfIsLeftKanExtension_fac]
  exact Limits.pushout.inr_desc _ _ _

/-- A morphism out of the left Kan extension of a pushout is determined by its two
components. -/
theorem desc_uniq (s : PushoutCocone (map L f) (map L g))
    (m : (cocone L f g).pt ⟶ s.pt)
    (h_inl : (cocone L f g).inl ≫ m = s.inl)
    (h_inr : (cocone L f g).inr ≫ m = s.inr) :
    m = desc L f g s := by
  apply (L.leftKanExtension (Limits.pushout f g)).hom_ext_of_isLeftKanExtension
    (L.leftKanExtensionUnit (Limits.pushout f g))
  rw [desc, Functor.descOfIsLeftKanExtension_fac]
  apply Limits.pushout.hom_ext
  · rw [← map_unit_comp]
    change L.leftKanExtensionUnit X ≫
      L.whiskerLeft ((cocone L f g).inl ≫ m) = _
    rw [h_inl]
    exact (Limits.pushout.inl_desc _ _ _).symm
  · rw [← map_unit_comp]
    change L.leftKanExtensionUnit Y ≫
      L.whiskerLeft ((cocone L f g).inr ≫ m) = _
    rw [h_inr]
    exact (Limits.pushout.inr_desc _ _ _).symm

/-- The left Kan extension of a source pushout is a pushout of the three individually chosen
left Kan extensions. -/
noncomputable def isColimit : IsColimit (cocone L f g) :=
  PushoutCocone.IsColimit.mk (condition L f g) (desc L f g)
    (inl_desc L f g) (inr_desc L f g) (desc_uniq L f g)

/-- The canonical pushout comparison for individually chosen left Kan extensions. -/
noncomputable def iso [HasPushout (map L f) (map L g)] :
    Limits.pushout (map L f) (map L g) ≅
      L.leftKanExtension (Limits.pushout f g) :=
  IsColimit.coconePointUniqueUpToIso
    (Limits.pushout.isColimit (map L f) (map L g)) (isColimit L f g)

/-- The target left pushout injection followed by the comparison is the map induced by the
source left pushout injection. -/
@[reassoc (attr := simp)]
theorem inl_iso_hom [HasPushout (map L f) (map L g)] :
    Limits.pushout.inl (map L f) (map L g) ≫ (iso L f g).hom =
      map L (Limits.pushout.inl f g) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (Limits.pushout.isColimit _ _) (isColimit L f g) WalkingSpan.left

/-- The target right pushout injection followed by the comparison is the map induced by the
source right pushout injection. -/
@[reassoc (attr := simp)]
theorem inr_iso_hom [HasPushout (map L f) (map L g)] :
    Limits.pushout.inr (map L f) (map L g) ≫ (iso L f g).hom =
      map L (Limits.pushout.inr f g) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (Limits.pushout.isColimit _ _) (isColimit L f g) WalkingSpan.right

/-- The map induced by the source left pushout injection followed by the inverse comparison
recovers the chosen target left injection. -/
@[reassoc (attr := simp)]
theorem map_inl_iso_inv [HasPushout (map L f) (map L g)] :
    map L (Limits.pushout.inl f g) ≫ (iso L f g).inv =
      Limits.pushout.inl (map L f) (map L g) := by
  rw [← inl_iso_hom L f g, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The map induced by the source right pushout injection followed by the inverse comparison
recovers the chosen target right injection. -/
@[reassoc (attr := simp)]
theorem map_inr_iso_inv [HasPushout (map L f) (map L g)] :
    map L (Limits.pushout.inr f g) ≫ (iso L f g).inv =
      Limits.pushout.inr (map L f) (map L g) := by
  rw [← inr_iso_hom L f g, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end pushout

end CategoryTheory.Functor.LeftKanExtension
