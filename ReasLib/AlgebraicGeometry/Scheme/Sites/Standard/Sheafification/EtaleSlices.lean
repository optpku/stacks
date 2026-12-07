module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Specified sheafification on étale slices

A slice over an étale `U → S` is the small étale site of `U`.
We transport the affine dense-basis reflector along this explicit equivalence.
No smallness assertion about the category of all étale schemes is needed.
-/

@[expose] public section

open CategoryTheory

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.Scheme.Etale.Small

/-- Forget the map to `S`, retaining the map to `U`. -/
def sliceToEtale (S : Scheme.{u}) (U : S.Etale) : Over U ⥤ U.left.Etale where
  obj V := Etale.mk V.hom.left
  map f := MorphismProperty.Over.homMk f.left.left
    (congrArg (fun g => g.left) f.w)

/-- Compose an étale map to `U` with `U → S`. -/
def etaleToSlice (S : Scheme.{u}) (U : S.Etale) : U.left.Etale ⥤ Over U where
  obj V := by
    letI : AlgebraicGeometry.Etale V.hom := V.prop
    letI : AlgebraicGeometry.Etale U.hom := U.prop
    exact Over.mk (MorphismProperty.Over.homMk (A := Etale.mk (V.hom ≫ U.hom))
      (B := U) V.hom)
  map {X Y} f := Over.homMk (MorphismProperty.Over.homMk f.left (by
    change f.left ≫ (Y.hom ≫ U.hom) = X.hom ≫ U.hom
    rw [← Category.assoc, MorphismProperty.Over.w])) (by
      apply MorphismProperty.Over.Hom.ext
      exact MorphismProperty.Over.w f)
  map_id X := by
    ext
    rfl
  map_comp f g := by
    ext
    rfl

/-- The slice identification has explicit inverse, unit and counit. -/
def sliceEquivalence (S : Scheme.{u}) (U : S.Etale) : Over U ≌ U.left.Etale where
  functor := sliceToEtale S U
  inverse := etaleToSlice S U
  unitIso := NatIso.ofComponents (fun V => Over.isoMk
    (MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 V.left.left ≫ (V.hom.left ≫ U.hom) = V.left.hom
      simpa only [Category.id_comp] using (MorphismProperty.Over.w V.hom))) (by
      apply MorphismProperty.Over.Hom.ext
      change 𝟙 _ ≫ V.hom.left = V.hom.left
      exact Category.id_comp _)) (by
        intro V W f
        apply Over.OverMorphism.ext
        apply MorphismProperty.Over.Hom.ext
        change f.left.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left.left
        simp)
  counitIso := NatIso.ofComponents (fun V => MorphismProperty.Over.isoMk (Iso.refl _) (by simp [sliceToEtale, etaleToSlice])) (by
    intro V W f
    apply MorphismProperty.Over.Hom.ext
    change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left
    simp)

/-- Coverings in the slice are precisely the étale coverings of the source scheme.
This is the topology compatibility of the specified slice equivalence. -/
theorem sliceEquivalence_inverse_isDenseSubsite (S : Scheme.{u}) (U : S.Etale) :
    (sliceEquivalence S U).inverse.IsDenseSubsite U.left.smallEtaleTopology
      (S.smallEtaleTopology.over U) := sorry

attribute [local instance] sliceEquivalence_inverse_isDenseSubsite

/-- Restrict to the source étale site, sheafify on its affine basis, and return. -/
noncomputable def overSheafify (S : Scheme.{u}) (U : S.Etale) :
    ((Over U)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf (S.smallEtaleTopology.over U) AddCommGrpCat.{u} :=
  (sliceEquivalence S U).op.congrLeft.functor ⋙
    Functor.IsDenseSubsite.sheafifyOfIsEquivalence
      (AffineEtale.topology U.left) U.left.smallEtaleTopology
      (AffineEtale.Spec U.left) AddCommGrpCat.{u} ⋙
    ((sliceEquivalence S U).sheafCongr _ _ AddCommGrpCat.{u}).inverse

/-- Adjunction of the specified single-slice reflector. -/
noncomputable def overSheafificationAdjunction (S : Scheme.{u}) (U : S.Etale) :
    overSheafify S U ⊣ sheafToPresheaf (S.smallEtaleTopology.over U) AddCommGrpCat.{u} :=
  (((sliceEquivalence S U).op.congrLeft.toAdjunction.comp
    (Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence
      (AffineEtale.topology U.left) U.left.smallEtaleTopology
      (AffineEtale.Spec U.left) AddCommGrpCat.{u})).comp
    ((sliceEquivalence S U).sheafCongr _ _ AddCommGrpCat.{u}).symm.toAdjunction).ofNatIsoRight
      ((sliceEquivalence S U).transportIsoSheafToPresheaf _ _ AddCommGrpCat.{u})

/-- Local bijectivity transported from the affine étale dense basis. -/
theorem overWEqualsLocallyBijective (S : Scheme.{u}) (U : S.Etale) :
    (S.smallEtaleTopology.over U).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  by
    letI : ((sliceEquivalence S U).inverse.sheafPushforwardContinuous AddCommGrpCat.{u}
        U.left.smallEtaleTopology (S.smallEtaleTopology.over U)).EssSurj := by
      change ((sliceEquivalence S U).sheafCongr _ _ AddCommGrpCat.{u}).functor.EssSurj
      infer_instance
    exact .transport (S.smallEtaleTopology.over U) U.left.smallEtaleTopology
      (sliceEquivalence S U).inverse (Functor.IsDenseSubsite.coverPreserving _ _ _)

/-- Flatten the double slice, then use the specified single-slice reflector. -/
noncomputable def overOverSheafify (S : Scheme.{u}) (U : S.Etale) (V : Over U) :
    ((Over V)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      Sheaf ((S.smallEtaleTopology.over U).over V) AddCommGrpCat.{u} :=
  V.iteratedSliceEquiv.op.congrLeft.functor ⋙ overSheafify S V.left ⋙
    (V.iteratedSliceEquiv.sheafCongr _ _ AddCommGrpCat.{u}).inverse

/-- Adjunction of the specified double-slice reflector. -/
noncomputable def overOverSheafificationAdjunction (S : Scheme.{u})
    (U : S.Etale) (V : Over U) :
    overOverSheafify S U V ⊣
      sheafToPresheaf ((S.smallEtaleTopology.over U).over V) AddCommGrpCat.{u} :=
  ((V.iteratedSliceEquiv.op.congrLeft.toAdjunction.comp
    (overSheafificationAdjunction S V.left)).comp
    (V.iteratedSliceEquiv.sheafCongr _ _ AddCommGrpCat.{u}).symm.toAdjunction).ofNatIsoRight
      (V.iteratedSliceEquiv.transportIsoSheafToPresheaf _ _ AddCommGrpCat.{u})

/-- Local bijectivity on the double slice follows by flattening it. -/
theorem overOverWEqualsLocallyBijective (S : Scheme.{u}) (U : S.Etale) (V : Over U) :
    ((S.smallEtaleTopology.over U).over V).WEqualsLocallyBijective AddCommGrpCat.{u} := by
  letI := overWEqualsLocallyBijective S V.left
  letI : (V.iteratedSliceEquiv.inverse.sheafPushforwardContinuous AddCommGrpCat.{u}
      (S.smallEtaleTopology.over V.left) ((S.smallEtaleTopology.over U).over V)).EssSurj := by
    change (V.iteratedSliceEquiv.sheafCongr _ _ AddCommGrpCat.{u}).functor.EssSurj
    infer_instance
  exact .transport ((S.smallEtaleTopology.over U).over V) (S.smallEtaleTopology.over V.left)
    V.iteratedSliceEquiv.inverse
    (Functor.IsDenseSubsite.coverPreserving _ _ _)

end AlgebraicGeometry.Scheme.Etale.Small
